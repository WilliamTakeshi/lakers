use super::psk::{i_parse_message_2_psk, i_prepare_message_3_psk, i_verify_message_2_psk};
use super::sig::{i_parse_message_2_sig, i_prepare_message_3_sig, i_verify_message_2_sig};
use super::stat::{i_parse_message_2_stat, i_prepare_message_3_stat, i_verify_message_2_stat};
use super::{
    compute_prk_2e, compute_th_2, decrypt_message_4, encode_message_1,
    encrypt_decrypt_ciphertext_2, lake_kdf,
};
use crate::state::{
    Completed, InitiatorStart, ParsedMessage2Details, ProcessedM2, ProcessedM2MethodSpecifics,
    ProcessingM2, ProcessingM2MethodSpecifics, WaitM2, WaitM4,
};
use crate::{credential_check_or_fetch, generate_connection_identifier_cbor, InitiatorIdentity};
use defmt_or_log::trace;
use lakers_shared::crypto::{
    p256_ecdh, p256_generate_key_pair, sha256_digest, supported_suites, Cal, TryCryptoRng,
};
use lakers_shared::{
    decode_plaintext_4, parse_message_2, prepare_suites_i, BufferMessage1, BufferMessage2,
    BufferMessage3, BufferMessage4, BytesHashLen, BytesP256ElemLen, ConnId, Credential,
    CredentialTransfer, EadItems, LAKEError, LAKEMethod, LAKESuite,
};

#[hax_lib::attributes]
impl InitiatorStart {
    /// Starts a session in the role of the Initiator, with a new ephemeral key pair.
    #[hax_lib::ensures(|res| res.invariant())]
    pub fn new<C: Cal>(crypto: &mut C, method: LAKEMethod, selected_suite: LAKESuite) -> Self {
        trace!("Initializing InitiatorStart");
        let suites_i = prepare_suites_i(&supported_suites(), selected_suite.into()).unwrap();
        let (x, g_x) = p256_generate_key_pair(crypto);

        Self {
            suites_i,
            method,
            x,
            g_x,
        }
    }

    #[hax_lib::ensures(|_| true)]
    pub fn compute_ephemeral_secret<C: Cal>(
        &self,
        crypto: &mut C,
        g_a: &BytesP256ElemLen,
    ) -> Result<BytesP256ElemLen, LAKEError> {
        p256_ecdh(crypto, &self.x, g_a)
    }

    #[hax_lib::requires(self.invariant())]
    #[hax_lib::ensures(|_| true)]
    pub fn selected_cipher_suite(&self) -> u8 {
        self.suites_i[self.suites_i.len() - 1]
    }

    /// Generates message_1.
    ///
    /// A `C_I` is generated if none is given.
    #[hax_lib::requires(self.invariant() && ead_1.invariant() && match &c_i {
        Some(c_i) => c_i.invariant(),
        None => false,
    })]
    #[hax_lib::ensures(|res| match res {
        Ok((_, message_1)) => message_1.invariant(),
        Err(_) => true,
    })]
    pub fn prepare_message_1<C: Cal + TryCryptoRng>(
        self,
        crypto: &mut C,
        c_i: Option<ConnId>,
        ead_1: &EadItems,
    ) -> Result<(WaitM2, BufferMessage1), LAKEError> {
        trace!("Enter prepare_message_1");
        let c_i = match c_i {
            Some(c_i) => c_i,
            None => generate_connection_identifier_cbor(crypto),
        };

        // Encode message_1 as a sequence of CBOR encoded data items as specified in Section 5.2.1
        let message_1 = encode_message_1(self.method, &self.suites_i, &self.g_x, c_i, &ead_1)?;

        // hash message_1 here to avoid saving the whole message in the state
        let h_message_1 = sha256_digest(crypto, message_1.as_slice());

        Ok((
            WaitM2 {
                method: self.method,
                x: self.x,
                h_message_1,
            },
            message_1,
        ))
    }
}

#[hax_lib::attributes]
impl WaitM2 {
    #[hax_lib::requires(message_2.invariant())]
    #[hax_lib::ensures(|res| match res {
        Ok((state, c_r, details, ead_2)) => state.invariant() && c_r.invariant() && details.invariant() && ead_2.invariant(),
        Err(_) => true,
    })]
    pub fn parse_message_2<C: Cal>(
        self,
        crypto: &mut C,
        message_2: &BufferMessage2,
    ) -> Result<(ProcessingM2, ConnId, ParsedMessage2Details, EadItems), LAKEError> {
        trace!("Enter parse_message_2");
        let (g_y, ciphertext_2) = parse_message_2(message_2)?;
        let th_2 = compute_th_2(crypto, &g_y, &self.h_message_1);
        let prk_2e = compute_prk_2e(crypto, &self.x, &g_y, &th_2)?;
        let plaintext_2 = encrypt_decrypt_ciphertext_2(crypto, &prk_2e, &th_2, &ciphertext_2);

        let decoded = match self.method {
            LAKEMethod::SigSig => i_parse_message_2_sig(&plaintext_2),
            LAKEMethod::StatStat => i_parse_message_2_stat(&plaintext_2),
            LAKEMethod::PSK => i_parse_message_2_psk(&plaintext_2),
            _ => Err(LAKEError::UnsupportedMethod),
        }?;

        Ok((
            ProcessingM2 {
                method_specifics: decoded.method_specifics,
                prk_2e,
                th_2,
                x: self.x,
                g_y,
                plaintext_2,
                c_r: decoded.c_r,
                ead_2: decoded.ead_2.clone(),
            },
            decoded.c_r,
            decoded.parsed_details,
            decoded.ead_2,
        ))
    }
}

#[hax_lib::attributes]
impl ProcessingM2 {
    #[hax_lib::requires(self.invariant() && match &cred_expected {
        Some(cred_expected) => cred_expected.invariant(),
        None => true,
    })]
    #[hax_lib::ensures(|res| match res {
        Ok(state) => state.invariant(),
        Err(_) => true,
    })]
    pub fn verify_message_2<C: Cal>(
        self,
        crypto: &mut C,
        cred_expected: Option<Credential>,
        i: InitiatorIdentity<C>, // I's private authentication key when required by method
    ) -> Result<ProcessedM2<C>, LAKEError> {
        trace!("Enter verify_message_2");
        let valid_cred_r = match &self.method_specifics {
            ProcessingM2MethodSpecifics::StatStat { id_cred_r, .. }
            | ProcessingM2MethodSpecifics::SigSig { id_cred_r, .. } => {
                credential_check_or_fetch(cred_expected, id_cred_r.clone())?
            }
            ProcessingM2MethodSpecifics::Psk {} => {
                cred_expected.ok_or(LAKEError::MissingIdentity)?
            }
        };

        // The overall verification flow is shared across methods, but `prk_3e2m`,
        // `th_3`, and `prk_4e3m` still depend on the LAKE method, so the match keeps
        // the method-specific derivation in the child modules and only shares the final
        // `ProcessedM2` assembly here.
        let verified = match (&self.method_specifics, i) {
            (ProcessingM2MethodSpecifics::StatStat { .. }, InitiatorIdentity::StatStat { i }) => {
                i_verify_message_2_stat(&self, crypto, valid_cred_r, &i)?
            }
            (ProcessingM2MethodSpecifics::SigSig { .. }, InitiatorIdentity::SigSig { i }) => {
                i_verify_message_2_sig(&self, crypto, valid_cred_r, i)?
            }
            (ProcessingM2MethodSpecifics::Psk { .. }, InitiatorIdentity::Psk) => {
                i_verify_message_2_psk(&self, crypto, valid_cred_r)?
            }
            // FIXME: it is not an error, but more a lack of agreement between peers.
            _ => return Err(LAKEError::MissingIdentity), // or UnsupportedMethod
        };

        Ok(ProcessedM2 {
            method_specifics: verified.method_specifics,
            prk_3e2m: verified.prk_3e2m,
            prk_4e3m: verified.prk_4e3m,
            th_3: verified.th_3,
        })
    }
}

#[hax_lib::attributes]
impl<C: Cal> ProcessedM2<C> {
    #[hax_lib::requires(self.invariant() && cred_i.invariant() && ead_3.invariant())]
    #[hax_lib::ensures(|res| match res {
        Ok((_, message_3, _)) => message_3.invariant(),
        Err(_) => true,
    })]
    pub fn prepare_message_3(
        self,
        crypto: &mut C,
        cred_i: Credential,
        cred_transfer: CredentialTransfer,
        ead_3: &EadItems,
    ) -> Result<(WaitM4, BufferMessage3, BytesHashLen), LAKEError> {
        trace!("Enter prepare_message_3");
        let prepared = match self.method_specifics {
            ProcessedM2MethodSpecifics::StatStat { .. } => {
                i_prepare_message_3_stat(&self, crypto, cred_i, cred_transfer, ead_3)?
            }
            ProcessedM2MethodSpecifics::SigSig { .. } => {
                i_prepare_message_3_sig(&self, crypto, cred_i, cred_transfer, ead_3)?
            }
            ProcessedM2MethodSpecifics::Psk { .. } => {
                i_prepare_message_3_psk(&self, crypto, cred_i, cred_transfer, ead_3)?
            }
        };

        let mut prk_out: BytesHashLen = Default::default();
        lake_kdf(crypto, &self.prk_4e3m, 7u8, &prepared.th_4, &mut prk_out);

        let mut prk_exporter: BytesHashLen = Default::default();
        lake_kdf(crypto, &prk_out, 10u8, &[], &mut prk_exporter);

        Ok((
            WaitM4 {
                prk_4e3m: self.prk_4e3m,
                th_4: prepared.th_4,
                prk_out,
                prk_exporter,
            },
            prepared.message_3,
            prk_out,
        ))
    }
}

#[hax_lib::attributes]
impl WaitM4 {
    #[hax_lib::requires(message_4.invariant())]
    #[hax_lib::ensures(|res| match res {
        Ok((_, ead_4)) => ead_4.invariant(),
        Err(_) => true,
    })]
    pub fn process_message_4<C: Cal>(
        self,
        crypto: &mut C,
        message_4: &BufferMessage4,
    ) -> Result<(Completed, EadItems), LAKEError> {
        trace!("Enter process_message_4");
        let plaintext_4 = decrypt_message_4(crypto, &self.prk_4e3m, &self.th_4, &message_4)?;
        let ead_4 = decode_plaintext_4(&plaintext_4)?;

        Ok((
            Completed {
                prk_out: self.prk_out,
                prk_exporter: self.prk_exporter,
            },
            ead_4,
        ))
    }

    #[hax_lib::ensures(|_| true)]
    pub fn completed_without_message_4(self) -> Result<Completed, LAKEError> {
        trace!("Enter completed_without_message_4");
        Ok(Completed {
            prk_out: self.prk_out,
            prk_exporter: self.prk_exporter,
        })
    }
}
