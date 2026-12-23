use super::psk::{
    r_decrypt_message_3_psk, r_parse_message_3_psk, r_prepare_message_2_psk, r_verify_message_3_psk,
};
use super::sig::{r_parse_message_3_sig, r_prepare_message_2_sig, r_verify_message_3_sig};
use super::stat::{r_parse_message_3_stat, r_prepare_message_2_stat, r_verify_message_3_stat};
use super::{
    compute_prk_2e, compute_salt_4e3m, compute_th_2, encode_message_2, encode_plaintext_4,
    encrypt_decrypt_ciphertext_2, encrypt_message_4, lake_kdf,
};
#[cfg(doc)]
use crate::credential_lookup_or_fetch;
use crate::state::{
    Completed, ParsedM3Psk, ProcessedM3, ProcessingM1, ProcessingM3, ProcessingM3MethodSpecifics,
    ResponderStart, WaitM3, WaitM3MethodSpecifics,
};
use crate::{generate_connection_identifier_cbor, ResponderIdentity};
use defmt_or_log::trace;
use lakers_shared::crypto::{p256_generate_key_pair, sha256_digest, Cal, TryCryptoRng};
use lakers_shared::{
    parse_message_1, BufferCiphertext2, BufferMessage1, BufferMessage2, BufferMessage3,
    BufferMessage4, BytesHashLen, ConnId, Credential, CredentialTransfer, EadItems, IdCred,
    LAKEError, LAKEMethod, LAKE_SUPPORTED_SUITES,
};

#[hax_lib::attributes]
impl ResponderStart {
    /// Starts a session in the role of the Responder, with a new ephemeral key pair.
    #[hax_lib::ensures(|_| true)]
    pub fn new<C: Cal>(crypto: &mut C) -> Self {
        trace!("Initializing ResponderStart");
        let (y, g_y) = p256_generate_key_pair(crypto);

        Self { y, g_y }
    }

    #[hax_lib::requires(message_1.invariant())]
    #[hax_lib::ensures(|res| match res {
        Ok((state, c_i, ead_1)) => state.invariant() && c_i.invariant() && ead_1.invariant(),
        Err(_) => true,
    })]
    pub fn process_message_1<C: Cal>(
        self,
        crypto: &mut C,
        message_1: &BufferMessage1,
    ) -> Result<(ProcessingM1, ConnId, EadItems), LAKEError> {
        trace!("Enter process_message_1");
        // Step 1: decode message_1
        // g_x will be saved to the state
        if let Ok((method, suites_i, g_x, c_i, ead_1)) = parse_message_1(message_1) {
            // verify that the method is supported
            let method = LAKEMethod::try_from(method)?;

            match method {
                LAKEMethod::SigSig | LAKEMethod::StatStat | LAKEMethod::PSK => {
                    // Step 2: verify that the selected cipher suite is supported
                    if suites_i[suites_i.len() - 1] == LAKE_SUPPORTED_SUITES[0] {
                        // hash message_1 and save the hash to the state to avoid saving the whole message
                        let h_message_1 = sha256_digest(crypto, message_1.as_slice());
                        Ok((
                            ProcessingM1 {
                                method: method,
                                y: self.y,
                                g_y: self.g_y,
                                c_i,
                                g_x,
                                h_message_1,
                            },
                            c_i,
                            ead_1,
                        ))
                    } else {
                        Err(LAKEError::UnsupportedCipherSuite)
                    }
                }
                // If lakers-shared gets merged into lakers, this can be removed:
                _ => Err(LAKEError::UnsupportedMethod),
            }
        } else {
            Err(LAKEError::ParsingError)
        }
    }
}

#[hax_lib::attributes]
impl ProcessingM1 {
    /// Generates message_2.
    ///
    /// A `C_R` is generated if none is given.
    #[hax_lib::requires(cred_r.invariant() && ead_2.invariant() && match &c_r {
        Some(c_r) => c_r.invariant(),
        None => true,
    })]
    #[hax_lib::ensures(|res| match res {
        Ok((state, message_2)) => state.invariant() && message_2.invariant(),
        Err(_) => true,
    })]
    pub fn prepare_message_2<C: Cal + TryCryptoRng>(
        self,
        crypto: &mut C,
        identity: &ResponderIdentity<C>,
        cred_r: Credential,
        cred_transfer: CredentialTransfer,
        c_r: Option<ConnId>,
        ead_2: &EadItems,
    ) -> Result<(WaitM3, BufferMessage2), LAKEError> {
        trace!("Enter prepare_message_2");
        let c_r = match c_r {
            Some(c_r) => c_r,
            None => generate_connection_identifier_cbor(crypto),
        };

        let th_2 = compute_th_2(crypto, &self.g_y, &self.h_message_1);
        let prk_2e = compute_prk_2e(crypto, &self.y, &self.g_x, &th_2)?;

        let prepared = match (self.method, identity) {
            (LAKEMethod::StatStat, ResponderIdentity::StatStat { r }) => r_prepare_message_2_stat(
                &self,
                crypto,
                cred_r,
                r,
                c_r,
                cred_transfer,
                ead_2,
                &th_2,
                &prk_2e,
            )?,
            (LAKEMethod::SigSig, ResponderIdentity::SigSig { r }) => r_prepare_message_2_sig(
                crypto,
                cred_r,
                r,
                c_r,
                cred_transfer,
                ead_2,
                &th_2,
                &prk_2e,
            )?,
            (LAKEMethod::PSK, ResponderIdentity::Psk) => {
                r_prepare_message_2_psk(crypto, cred_r, c_r, ead_2, &th_2, &prk_2e)?
            }
            // FIXME: Distinguish `MissingIdentity` from `MethodIdentityMismatch` here;
            _ => return Err(LAKEError::MissingIdentity), // or UnsupportedMethod
        };

        let mut ct: BufferCiphertext2 = BufferCiphertext2::new();
        ct.fill_with_slice(prepared.plaintext_2.as_slice()).unwrap(); // TODO(hax): can we prove with hax that this won't panic since they use the same underlying buffer length?

        let ciphertext_2 = encrypt_decrypt_ciphertext_2(crypto, &prk_2e, &th_2, &ct);

        ct.fill_with_slice(ciphertext_2.as_slice()).unwrap(); // TODO(hax): same as just above.

        let message_2 = encode_message_2(&self.g_y, &ct)?;

        Ok((
            WaitM3 {
                method_specifics: prepared.method_specifics,
                y: self.y,
                prk_3e2m: prepared.prk_3e2m,
                th_3: prepared.th_3,
            },
            message_2,
        ))
    }
}

#[hax_lib::attributes]
impl WaitM3 {
    /// Parse message 3, recovering `ID_CRED_I` without any credential lookup.
    ///
    /// Not supported for the PSK method, where it fails with `UnsupportedMethod`: resolving
    /// `ID_CRED_PSK` requires a lookup against locally stored credentials, which this entry point
    /// has no way to perform. Use [`Self::parse_message_3_psk`] instead.
    #[hax_lib::requires(self.invariant() && message_3.invariant())]
    #[hax_lib::ensures(|res| match res {
        Ok((state, id_cred_i, ead_3)) => state.invariant() && id_cred_i.invariant() && ead_3.invariant(),
        Err(_) => true,
    })]
    pub fn parse_message_3<C: Cal>(
        self,
        crypto: &mut C,
        message_3: &BufferMessage3,
    ) -> Result<(ProcessingM3, IdCred, EadItems), LAKEError> {
        trace!("Enter parse_message_3");
        let parsed = match &self.method_specifics {
            WaitM3MethodSpecifics::StatStat { .. } => {
                r_parse_message_3_stat(&self, crypto, message_3)?
            }
            WaitM3MethodSpecifics::SigSig { .. } => {
                r_parse_message_3_sig(&self, crypto, message_3)?
            }
            WaitM3MethodSpecifics::Psk { .. } => return Err(LAKEError::UnsupportedMethod),
        };

        Ok((
            ProcessingM3 {
                method_specifics: parsed.method_specifics,
                y: self.y,
                prk_3e2m: self.prk_3e2m,
                th_3: self.th_3,
                plaintext_3: parsed.plaintext_3,
                ead_3: parsed.ead_3.clone(),
            },
            parsed.id_cred,
            parsed.ead_3,
        ))
    }

    /// Parse message 3 of the PSK method, recovering `ID_CRED_PSK`.
    ///
    /// The application looks up the credential that belongs to it, and passes it to
    /// [`ParsedM3Psk::decrypt_message_3`]. [`credential_lookup_or_fetch`] does the lookup for a list
    /// of known credentials.
    ///
    /// Fails with `UnsupportedMethod` for the other methods, which use [`Self::parse_message_3`].
    #[hax_lib::requires(self.invariant() && message_3.invariant())]
    #[hax_lib::ensures(|res| match res {
        Ok((state, id_cred_psk)) => state.invariant() && id_cred_psk.invariant(),
        Err(_) => true,
    })]
    pub fn parse_message_3_psk<C: Cal>(
        self,
        crypto: &mut C,
        message_3: &BufferMessage3,
    ) -> Result<(ParsedM3Psk, IdCred), LAKEError> {
        trace!("Enter parse_message_3_psk");
        let parsed = match &self.method_specifics {
            WaitM3MethodSpecifics::Psk { cred_r } => {
                r_parse_message_3_psk(&self, crypto, message_3, cred_r)?
            }
            _ => return Err(LAKEError::UnsupportedMethod),
        };
        let id_cred_psk = parsed.id_cred_psk.clone();

        Ok((parsed, id_cred_psk))
    }

    /// Parse message 3, using `resolve_cred_i` to find the credential of an `ID_CRED_PSK`.
    ///
    /// For the PSK method, this is [`Self::parse_message_3_psk`] and
    /// [`ParsedM3Psk::decrypt_message_3`] in one call, for a single candidate credential.
    pub fn parse_message_3_with_credential_lookup<F>(
        self,
        crypto: &mut impl Cal,
        message_3: &BufferMessage3,
        resolve_cred_i: F,
    ) -> Result<(ProcessingM3, IdCred, EadItems), LAKEError>
    where
        F: Fn(&IdCred) -> Result<Credential, LAKEError>,
    {
        trace!("Enter parse_message_3_with_credential_lookup");
        let parsed = match &self.method_specifics {
            WaitM3MethodSpecifics::StatStat { .. } => {
                r_parse_message_3_stat(&self, crypto, message_3)?
            }
            WaitM3MethodSpecifics::SigSig { .. } => {
                r_parse_message_3_sig(&self, crypto, message_3)?
            }
            WaitM3MethodSpecifics::Psk { cred_r } => {
                let parsed = r_parse_message_3_psk(&self, crypto, message_3, cred_r)?;
                let cred_i = resolve_cred_i(&parsed.id_cred_psk)?;
                r_decrypt_message_3_psk(&parsed, crypto, &cred_i)?
            }
        };

        Ok((
            ProcessingM3 {
                method_specifics: parsed.method_specifics,
                y: self.y,
                prk_3e2m: self.prk_3e2m,
                th_3: self.th_3,
                plaintext_3: parsed.plaintext_3,
                ead_3: parsed.ead_3.clone(),
            },
            parsed.id_cred,
            parsed.ead_3,
        ))
    }
}

#[hax_lib::attributes]
impl ParsedM3Psk {
    /// Decrypts the rest of message 3 with the PSK in `cred_i`.
    ///
    /// Fails if `cred_i` is not the credential that the Initiator used. The state is not consumed, so
    /// that another candidate can be tried when `ID_CRED_PSK` belongs to more than one credential.
    #[hax_lib::requires(self.invariant() && cred_i.invariant())]
    #[hax_lib::ensures(|res| match res {
        Ok((state, ead_3)) => state.invariant() && ead_3.invariant(),
        Err(_) => true,
    })]
    pub fn decrypt_message_3<C: Cal>(
        &self,
        crypto: &mut C,
        cred_i: &Credential,
    ) -> Result<(ProcessingM3, EadItems), LAKEError> {
        trace!("Enter decrypt_message_3");
        let parsed = r_decrypt_message_3_psk(self, crypto, cred_i)?;

        Ok((
            ProcessingM3 {
                method_specifics: parsed.method_specifics,
                y: self.y,
                prk_3e2m: self.prk_3e2m,
                th_3: self.th_3,
                plaintext_3: parsed.plaintext_3,
                ead_3: parsed.ead_3.clone(),
            },
            parsed.ead_3,
        ))
    }
}

#[hax_lib::attributes]
impl ProcessingM3 {
    #[hax_lib::requires(self.invariant() && valid_cred_i.invariant())]
    #[hax_lib::ensures(|_| true)]
    pub fn verify_message_3<C: Cal>(
        self,
        crypto: &mut C,
        valid_cred_i: Credential,
    ) -> Result<(ProcessedM3, BytesHashLen), LAKEError> {
        trace!("Enter verify_message_3");
        let salt_4e3m = compute_salt_4e3m(crypto, &self.prk_3e2m, &self.th_3);

        let verified = match &self.method_specifics {
            ProcessingM3MethodSpecifics::StatStat { mac_3, id_cred_i } => {
                r_verify_message_3_stat(&self, crypto, valid_cred_i, *mac_3, id_cred_i, &salt_4e3m)?
            }
            ProcessingM3MethodSpecifics::SigSig {
                signature_3,
                id_cred_i,
            } => r_verify_message_3_sig(&self, crypto, valid_cred_i, signature_3, id_cred_i)?,
            ProcessingM3MethodSpecifics::Psk {
                id_cred_psk,
                cred_r,
            } => r_verify_message_3_psk(
                &self,
                crypto,
                valid_cred_i,
                id_cred_psk,
                cred_r,
                &salt_4e3m,
            )?,
        };

        let mut prk_out: BytesHashLen = Default::default();
        lake_kdf(
            crypto,
            &verified.prk_4e3m,
            7u8,
            &verified.th_4,
            &mut prk_out,
        );

        let mut prk_exporter = BytesHashLen::default();
        lake_kdf(crypto, &prk_out, 10u8, &[], &mut prk_exporter);

        Ok((
            ProcessedM3 {
                prk_4e3m: verified.prk_4e3m,
                th_4: verified.th_4,
                prk_out,
                prk_exporter,
            },
            prk_out,
        ))
    }
}

#[hax_lib::attributes]
impl ProcessedM3 {
    #[hax_lib::requires(ead_4.invariant())]
    #[hax_lib::ensures(|res| match res {
        Ok((_, message_4)) => message_4.invariant(),
        Err(_) => true,
    })]
    pub fn prepare_message_4<C: Cal>(
        self,
        crypto: &mut C,
        ead_4: &EadItems,
    ) -> Result<(Completed, BufferMessage4), LAKEError> {
        trace!("Enter prepare_message_4");
        // compute ciphertext_4
        let plaintext_4 = encode_plaintext_4(&ead_4)?;
        let message_4 = encrypt_message_4(crypto, &self.prk_4e3m, &self.th_4, &plaintext_4)?;

        Ok((
            Completed {
                prk_out: self.prk_out,
                prk_exporter: self.prk_exporter,
            },
            message_4,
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
