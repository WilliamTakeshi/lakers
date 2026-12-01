//! Implementation of [LAKE] (Lightweight Authenticated Key Exchange, RFC9528), a lightweight authenticated key
//! exchange for the Internet of Things.
//!
//! The crate provides a high-level interface through the [LakeInitiator] and the [LakeResponder]
//! structs. Both these wrap the lower level [State] struct that is mainly used through internal
//! functions in the `lake` module. This separation is relevant because the lower level tools are
//! subject of ongoing formal verification, whereas the high-level interfaces aim for good
//! usability.
//!
//! Both [LakeInitiator] and [LakeResponder] are used in a type stated way. Following the LAKE
//! protocol, they generate (or process) messages, progressively provide more information about
//! their peer, and on eventually devolve into an [LakeInitiatorDone] and [LakeResponderDone],
//! respectively, through which the LAKE key material can be obtained.
//!
//! [LAKE]: https://datatracker.ietf.org/doc/html/rfc9528
#![cfg_attr(not(test), no_std)]

use defmt_or_log::trace;
use lakers_shared::crypto::{
    get_random_byte, p256_ecdh, p256_generate_key_pair, supported_suites, Cal, SignSecretKeyOf,
    TryCryptoRng,
};
#[cfg(not(hax))]
pub use lakers_shared::Crypto as CryptoTrait;
pub use lakers_shared::*;

mod lake;
pub use lake::*;
#[cfg(not(hax))]
mod deprecated;
#[cfg(not(hax))]
pub use deprecated::*;

/// Starting point for performing LAKE in the role of the Initiator.
pub struct LakeInitiator<Crypto: Cal> {
    state: InitiatorStart,                                 // opaque state
    i: Option<InitiatorIdentity<SignSecretKeyOf<Crypto>>>, // static authentication identity of I when required by method
    cred_i: Option<Credential>,
    crypto: Crypto,
}

pub struct LakeInitiatorWaitM2<Crypto: Cal> {
    state: WaitM2, // opaque state
    i: Option<InitiatorIdentity<SignSecretKeyOf<Crypto>>>,
    cred_i: Option<Credential>,
    crypto: Crypto,
}

pub struct LakeInitiatorProcessingM2<Crypto: Cal> {
    state: ProcessingM2, // opaque state
    i: Option<InitiatorIdentity<SignSecretKeyOf<Crypto>>>,
    cred_i: Option<Credential>,
    crypto: Crypto,
}

pub struct LakeInitiatorProcessedM2<Crypto: Cal> {
    state: ProcessedM2, // opaque state
    i: Option<InitiatorIdentity<SignSecretKeyOf<Crypto>>>,
    cred_i: Option<Credential>,
    crypto: Crypto,
}

pub struct LakeInitiatorWaitM4<Crypto: Cal> {
    state: WaitM4, // opaque state
    crypto: Crypto,
}

pub struct LakeInitiatorDone<Crypto: Cal> {
    state: Completed,
    crypto: Crypto,
}

/// Starting point for performing LAKE in the role of the Responder.
pub struct LakeResponder<Crypto: Cal> {
    state: ResponderStart,                         // opaque state
    r: ResponderIdentity<SignSecretKeyOf<Crypto>>, // private authentication key of R when required by method
    cred_r: Credential,                            // R's full credential
    crypto: Crypto,
}

pub struct LakeResponderProcessedM1<Crypto: Cal> {
    state: ProcessingM1,                           // opaque state
    r: ResponderIdentity<SignSecretKeyOf<Crypto>>, // private authentication key of R when required by method
    cred_r: Credential,                            // R's full credential
    crypto: Crypto,
}

pub struct LakeResponderWaitM3<Crypto: Cal> {
    state: WaitM3, // opaque state
    crypto: Crypto,
}

pub struct LakeResponderProcessingM3<Crypto: Cal> {
    state: ProcessingM3, // opaque state
    crypto: Crypto,
}

pub struct LakeResponderProcessedM3<Crypto: Cal> {
    state: ProcessedM3, // opaque state
    crypto: Crypto,
}

pub struct LakeResponderDone<Crypto: Cal> {
    state: Completed,
    crypto: Crypto,
}

/// The randomness the post-quantum methods need beyond the [`Cal`]: ML-KEM encapsulation and
/// ML-DSA signing are randomised, and a `Cal` has no random number generator.
///
/// Required on the protocol steps that encapsulate or sign. Without `pq` it is implemented for
/// every type, so it adds no bound to the classical API.
#[cfg(feature = "pq")]
pub trait PqRng: TryCryptoRng {}
#[cfg(feature = "pq")]
impl<T: TryCryptoRng> PqRng for T {}
/// The randomness the post-quantum methods need beyond the [`Cal`].
///
/// Without `pq` it is implemented for every type, so it adds no bound to the classical API.
#[cfg(not(feature = "pq"))]
pub trait PqRng {}
#[cfg(not(feature = "pq"))]
impl<T> PqRng for T {}

/// The post-quantum private keys of one role.
///
/// Which keys are present *is* the [`PqAuthMode`], exactly as it is for the public side in
/// [`CredentialKey`]: there is no separate mode field to disagree with the key material, so a
/// "signs but holds no signing key" identity cannot be constructed.
///
/// Note the size: an ML-KEM-512 decapsulation key is 1632 bytes and an ML-DSA-44 signing key
/// 2560, so the `KemSign` case is a ~4.2 kB value that the typestate chain moves around.
/// Acceptable for a host-side prototype, not for the embedded targets.
#[cfg(feature = "pq")]
#[derive(Debug)]
pub enum PqIdentity {
    Kem {
        kem_dk: BytesKemDecapsKey,
    },
    Sign {
        dsa_sk: BytesPqSignKey,
    },
    KemSign {
        kem_dk: BytesKemDecapsKey,
        dsa_sk: BytesPqSignKey,
    },
}

#[cfg(feature = "pq")]
impl PqIdentity {
    pub fn mode(&self) -> PqAuthMode {
        match self {
            PqIdentity::Kem { .. } => PqAuthMode::Kem,
            PqIdentity::Sign { .. } => PqAuthMode::Sign,
            PqIdentity::KemSign { .. } => PqAuthMode::KemSign,
        }
    }

    pub fn kem_dk(&self) -> Option<&BytesKemDecapsKey> {
        match self {
            PqIdentity::Kem { kem_dk } | PqIdentity::KemSign { kem_dk, .. } => Some(kem_dk),
            PqIdentity::Sign { .. } => None,
        }
    }

    pub fn dsa_sk(&self) -> Option<&BytesPqSignKey> {
        match self {
            PqIdentity::Sign { dsa_sk } | PqIdentity::KemSign { dsa_sk, .. } => Some(dsa_sk),
            PqIdentity::Kem { .. } => None,
        }
    }
}

pub enum ResponderIdentity<K> {
    StatStat {
        r: BytesP256ElemLen,
    },
    SigSig {
        r: K,
    },
    Psk,
    #[cfg(feature = "pq")]
    Pq(PqIdentity),
}

pub enum InitiatorIdentity<K> {
    StatStat {
        i: BytesP256ElemLen,
    },
    SigSig {
        i: K,
    },
    Psk,
    #[cfg(feature = "pq")]
    Pq(PqIdentity),
}

#[cfg(not(hax))]
impl<K> core::fmt::Debug for ResponderIdentity<K> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::StatStat { .. } => f.debug_struct("StatStat").finish_non_exhaustive(),
            Self::SigSig { .. } => f.debug_struct("SigSig").finish_non_exhaustive(),
            Self::Psk => f.write_str("Psk"),
            #[cfg(feature = "pq")]
            Self::Pq(identity) => f.debug_tuple("Pq").field(&identity.mode()).finish(),
        }
    }
}

#[cfg(not(hax))]
impl<K> core::fmt::Debug for InitiatorIdentity<K> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::StatStat { .. } => f.debug_struct("StatStat").finish_non_exhaustive(),
            Self::SigSig { .. } => f.debug_struct("SigSig").finish_non_exhaustive(),
            Self::Psk => f.write_str("Psk"),
            #[cfg(feature = "pq")]
            Self::Pq(identity) => f.debug_tuple("Pq").field(&identity.mode()).finish(),
        }
    }
}

#[cfg(not(hax))]
macro_rules! impl_debug {
    ($($name:ident),* $(,)?) => {
        $(
            impl<Crypto: Cal> core::fmt::Debug for $name<Crypto> {
                fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                    f.debug_struct(stringify!($name))
                        .field("state", &self.state)
                        .finish_non_exhaustive()
                }
            }
        )*
    };
}

#[cfg(not(hax))]
impl_debug!(
    LakeInitiator,
    LakeInitiatorWaitM2,
    LakeInitiatorProcessingM2,
    LakeInitiatorProcessedM2,
    LakeInitiatorWaitM4,
    LakeInitiatorDone,
    LakeResponder,
    LakeResponderProcessedM1,
    LakeResponderWaitM3,
    LakeResponderProcessingM3,
    LakeResponderProcessedM3,
    LakeResponderDone,
);

/// Rejects a Responder identity whose authentication method disagrees with the method
/// announced in message_1, and on success produces the per-method details
/// `r_prepare_message_2` needs.
fn check_responder_identity<'a, K>(
    method: LAKEMethod,
    identity: &'a ResponderIdentity<K>,
    cred_transfer: CredentialTransfer,
) -> Result<PrepareMessage2Details<'a, K>, LAKEError> {
    // A post-quantum method fixes the Responder's mode, so the check is that the identity
    // supplies exactly the key material that mode needs. Handled before the classical table so
    // that a PQ method paired with a classical identity, or the reverse, falls through to the
    // error.
    #[cfg(feature = "pq")]
    if let Some((_, responder_mode)) = method.pq_modes() {
        return match identity {
            ResponderIdentity::Pq(pq) if pq.mode() == responder_mode => {
                Ok(PrepareMessage2Details::Pq {
                    mode: responder_mode,
                    kem_dk: pq.kem_dk(),
                    dsa_sk: pq.dsa_sk(),
                    cred_transfer,
                })
            }
            _ => Err(LAKEError::MissingIdentity),
        };
    }

    match (method, identity) {
        (LAKEMethod::StatStat, ResponderIdentity::StatStat { r }) => {
            Ok(PrepareMessage2Details::StatStat { r, cred_transfer })
        }
        (LAKEMethod::SigSig, ResponderIdentity::SigSig { r }) => {
            Ok(PrepareMessage2Details::SigSig { r, cred_transfer })
        }
        (LAKEMethod::PSK, ResponderIdentity::Psk) => Ok(PrepareMessage2Details::Psk {}),
        // FIXME: Distinguish `MissingIdentity` from `MethodIdentityMismatch` here;
        _ => Err(LAKEError::MissingIdentity), // or UnsupportedMethod
    }
}

impl<Crypto: Cal> LakeResponder<Crypto> {
    pub fn new(
        mut crypto: Crypto,
        identity: ResponderIdentity<SignSecretKeyOf<Crypto>>,
        cred_r: Credential,
    ) -> Self {
        trace!("Initializing LakeResponder");
        let (y, g_y) = p256_generate_key_pair(&mut crypto);

        LakeResponder {
            state: ResponderStart { y, g_y },
            r: identity,
            cred_r,
            crypto,
        }
    }

    pub fn process_message_1(
        mut self,
        message_1: &BufferMessage1,
    ) -> Result<(LakeResponderProcessedM1<Crypto>, ConnId, EadItems), LAKEError> {
        trace!("Enter process_message_1");
        let (state, c_i, ead_1) = r_process_message_1(&self.state, &mut self.crypto, message_1)?;

        Ok((
            LakeResponderProcessedM1 {
                state,
                r: self.r,
                cred_r: self.cred_r,
                crypto: self.crypto,
            },
            c_i,
            ead_1,
        ))
    }
}

impl<Crypto: Cal> LakeResponderProcessedM1<Crypto> {
    pub fn prepare_message_2(
        mut self,
        cred_transfer: CredentialTransfer,
        c_r: Option<ConnId>,
        ead_2: &EadItems,
    ) -> Result<(LakeResponderWaitM3<Crypto>, BufferMessage2), LAKEError>
    where
        Crypto: TryCryptoRng,
    {
        trace!("Enter prepare_message_2");
        let c_r = match c_r {
            Some(c_r) => c_r,
            None => generate_connection_identifier_cbor(&mut self.crypto),
        };

        let method_details = check_responder_identity(self.state.method, &self.r, cred_transfer)?;

        #[cfg(feature = "pq")]
        let prepared = if self.state.method.pq_modes().is_some() {
            r_prepare_message_2_pq(
                &self.state,
                &mut self.crypto,
                self.cred_r,
                method_details,
                c_r,
                ead_2,
            )
        } else {
            r_prepare_message_2(
                &self.state,
                &mut self.crypto,
                self.cred_r,
                method_details,
                c_r,
                ead_2,
            )
        };
        #[cfg(not(feature = "pq"))]
        let prepared = r_prepare_message_2(
            &self.state,
            &mut self.crypto,
            self.cred_r,
            method_details,
            c_r,
            ead_2,
        );

        match prepared {
            Ok((state, message_2)) => Ok((
                LakeResponderWaitM3 {
                    state,
                    crypto: self.crypto,
                },
                message_2,
            )),
            Err(error) => Err(error),
        }
    }
}

impl<'a, Crypto: Cal> LakeResponderWaitM3<Crypto> {
    /// Parse message 3, recovering `ID_CRED_I` without any credential lookup.
    ///
    /// Not supported for the PSK method, where it fails with `UnsupportedMethod`: resolving
    /// `ID_CRED_PSK` requires a lookup against locally stored credentials, which this entry point
    /// has no way to perform. Use [`Self::parse_message_3_with_credential_lookup`] instead.
    pub fn parse_message_3(
        mut self,
        message_3: &'a BufferMessage3,
    ) -> Result<(LakeResponderProcessingM3<Crypto>, IdCred, EadItems), LAKEError> {
        trace!("Enter parse_message_3");
        match r_parse_message_3(&mut self.state, &mut self.crypto, message_3) {
            Ok((state, id_cred_i, ead_3)) => Ok((
                LakeResponderProcessingM3 {
                    state,
                    crypto: self.crypto,
                },
                id_cred_i,
                ead_3,
            )),
            Err(error) => Err(error),
        }
    }

    // Example of application of lookup
    // let cred_table = [cred_i_1.clone(), cred_i_2.clone()];
    // let (responder, id_cred_i, ead_3) =
    // responder_wait_m3.parse_message_3_with_credential_lookup(&message_3, |id| {
    // credential_lookup_or_fetch(&cred_table, id.clone())
    // })?;

    pub fn parse_message_3_with_credential_lookup<F>(
        mut self,
        message_3: &'a BufferMessage3,
        resolve_cred_i: F, // we pass a function to look up for the credential: credential_lookup_or_fetch
    ) -> Result<(LakeResponderProcessingM3<Crypto>, IdCred, EadItems), LAKEError>
    where
        F: Fn(&IdCred) -> Result<Credential, LAKEError>,
    {
        trace!("Enter parse_message_3_with_credential_lookup");
        match r_parse_message_3_with_cred_resolver(
            &mut self.state,
            &mut self.crypto,
            message_3,
            resolve_cred_i,
        ) {
            Ok((state, id_cred_i, ead_3)) => Ok((
                LakeResponderProcessingM3 {
                    state,
                    crypto: self.crypto,
                },
                id_cred_i,
                ead_3,
            )),
            Err(error) => Err(error),
        }
    }
}

impl<'a, Crypto: Cal> LakeResponderProcessingM3<Crypto> {
    /// `PRK_out` is `None` for a method that only derives it at message_4 -- see
    /// [`PrkOutTiming`].
    pub fn verify_message_3(
        mut self,
        cred_i: Credential,
    ) -> Result<
        (
            LakeResponderProcessedM3<Crypto>,
            Option<[u8; SHA256_DIGEST_LEN]>,
        ),
        LAKEError,
    > {
        trace!("Enter verify_message_3");
        match r_verify_message_3(&mut self.state, &mut self.crypto, cred_i) {
            Ok((state, prk_out)) => Ok((
                LakeResponderProcessedM3 {
                    state,
                    crypto: self.crypto,
                },
                prk_out,
            )),
            Err(error) => Err(error),
        }
    }
}

impl<Crypto: Cal> LakeResponderProcessedM3<Crypto> {
    pub fn prepare_message_4(
        mut self,
        ead_4: &EadItems,
    ) -> Result<(LakeResponderDone<Crypto>, BufferMessage4), LAKEError>
    where
        Crypto: PqRng,
    {
        trace!("Enter prepare_message_4");
        #[cfg(feature = "pq")]
        let prepared = r_prepare_message_4_pq(&self.state, &mut self.crypto, ead_4);
        #[cfg(not(feature = "pq"))]
        let prepared = r_prepare_message_4(&self.state, &mut self.crypto, ead_4);

        match prepared {
            Ok((state, message_4)) => Ok((
                LakeResponderDone {
                    state,
                    crypto: self.crypto,
                },
                message_4,
            )),
            Err(error) => Err(error),
        }
    }

    pub fn completed_without_message_4(self) -> Result<LakeResponderDone<Crypto>, LAKEError> {
        trace!("Enter completed");
        match r_complete_without_message_4(&self.state) {
            Ok(state) => Ok(LakeResponderDone {
                state,
                crypto: self.crypto,
            }),
            Err(error) => Err(error),
        }
    }
}

impl<Crypto: Cal> LakeResponderDone<Crypto> {
    pub fn lake_exporter(&mut self, label: u8, context: &[u8], result: &mut [u8]) {
        lake_exporter(&self.state, &mut self.crypto, label, context, result);
    }

    pub fn lake_key_update(&mut self, context: &[u8]) -> [u8; SHA256_DIGEST_LEN] {
        lake_key_update(&mut self.state, &mut self.crypto, context)
    }
}

impl<'a, Crypto: Cal> LakeInitiator<Crypto> {
    pub fn new(mut crypto: Crypto, method: LAKEMethod, selected_suite: LAKESuite) -> Self {
        trace!("Initializing LakeInitiator");
        let suites_i = prepare_suites_i(&supported_suites(), selected_suite.into()).unwrap();
        let (x, g_x) = p256_generate_key_pair(&mut crypto);

        LakeInitiator {
            state: InitiatorStart {
                x,
                g_x,
                method: method.into(),
                suites_i,
            },
            i: None,
            cred_i: None,
            crypto,
        }
    }

    pub fn set_identity(
        &mut self,
        identity: InitiatorIdentity<SignSecretKeyOf<Crypto>>,
        cred_i: Credential,
    ) -> Result<(), LAKEError> {
        if self.i.is_some() || self.cred_i.is_some() {
            return Err(LAKEError::IdentityAlreadySet);
        }
        self.i = Some(identity);
        self.cred_i = Some(cred_i);
        Ok(())
    }

    pub fn prepare_message_1(
        mut self,
        c_i: Option<ConnId>,
        ead_1: &EadItems,
    ) -> Result<(LakeInitiatorWaitM2<Crypto>, BufferMessage1), LAKEError>
    where
        Crypto: TryCryptoRng,
    {
        trace!("Enter prepare_message_1");
        let c_i = match c_i {
            Some(c_i) => c_i,
            None => generate_connection_identifier_cbor(&mut self.crypto),
        };

        #[cfg(feature = "pq")]
        let prepared = if self.state.method.pq_modes().is_some() {
            i_prepare_message_1_pq(&self.state, &mut self.crypto, c_i, ead_1)
        } else {
            i_prepare_message_1(&self.state, &mut self.crypto, c_i, ead_1)
        };
        #[cfg(not(feature = "pq"))]
        let prepared = i_prepare_message_1(&self.state, &mut self.crypto, c_i, ead_1);

        match prepared {
            Ok((state, message_1)) => Ok((
                LakeInitiatorWaitM2 {
                    state,
                    i: self.i,
                    cred_i: self.cred_i,
                    crypto: self.crypto,
                },
                message_1,
            )),
            Err(error) => Err(error),
        }
    }

    pub fn compute_ephemeral_secret(&mut self, g_a: &BytesP256ElemLen) -> BytesP256ElemLen {
        p256_ecdh(&mut self.crypto, &self.state.x, g_a)
    }

    pub fn selected_cipher_suite(&self) -> u8 {
        self.state.suites_i[self.state.suites_i.len() - 1]
    }
}

impl<'a, Crypto: Cal> LakeInitiatorWaitM2<Crypto> {
    pub fn parse_message_2(
        mut self,
        message_2: &'a BufferMessage2,
    ) -> Result<(LakeInitiatorProcessingM2<Crypto>, ConnId, EadItems), LAKEError> {
        trace!("Enter parse_message_2");
        match i_parse_message_2(&self.state, &mut self.crypto, message_2) {
            Ok((state, c_r, _details, ead_2)) => Ok((
                LakeInitiatorProcessingM2 {
                    state,
                    i: self.i,
                    cred_i: self.cred_i,
                    crypto: self.crypto,
                },
                c_r,
                ead_2,
            )),
            Err(error) => Err(error),
        }
    }
}

impl<'a, Crypto: Cal> LakeInitiatorProcessingM2<Crypto> {
    pub fn set_identity(
        &mut self,
        identity: InitiatorIdentity<SignSecretKeyOf<Crypto>>,
        cred_i: Credential,
    ) -> Result<(), LAKEError> {
        if self.i.is_some() || self.cred_i.is_some() {
            return Err(LAKEError::IdentityAlreadySet);
        }
        self.i = Some(identity);
        self.cred_i = Some(cred_i);
        Ok(())
    }

    pub fn verify_message_2(
        mut self,
        cred_expected: Option<Credential>,
    ) -> Result<LakeInitiatorProcessedM2<Crypto>, LAKEError>
    where
        Crypto: PqRng,
    {
        trace!("Enter verify_message_2");
        let i = self.i.as_ref().ok_or(LAKEError::MissingIdentity)?;
        let valid_cred_r = match &self.state.method_specifics {
            ProcessingM2MethodSpecifics::StatStat { id_cred_r, .. }
            | ProcessingM2MethodSpecifics::SigSig { id_cred_r, .. } => {
                credential_check_or_fetch(cred_expected, id_cred_r.clone())?
            }
            ProcessingM2MethodSpecifics::Psk {} => {
                cred_expected.ok_or(LAKEError::MissingIdentity)?
            }
            #[cfg(feature = "pq")]
            ProcessingM2MethodSpecifics::Pq { id_cred_r, .. } => {
                credential_check_or_fetch(cred_expected, id_cred_r.clone())?
            }
        };

        #[cfg(feature = "pq")]
        let verified = match self.state.method_specifics {
            ProcessingM2MethodSpecifics::Pq { .. } => {
                i_verify_message_2_pq(&self.state, &mut self.crypto, valid_cred_r, i)
            }
            _ => i_verify_message_2(&self.state, &mut self.crypto, valid_cred_r, i),
        };
        #[cfg(not(feature = "pq"))]
        let verified = i_verify_message_2(&self.state, &mut self.crypto, valid_cred_r, i);

        match verified {
            Ok(state) => Ok(LakeInitiatorProcessedM2 {
                state,
                i: self.i,
                cred_i: self.cred_i,
                crypto: self.crypto,
            }),
            Err(error) => Err(error),
        }
    }
}

impl<'a, Crypto: Cal> LakeInitiatorProcessedM2<Crypto> {
    pub fn prepare_message_3(
        mut self,
        cred_transfer: CredentialTransfer,
        ead_3: &EadItems,
    ) -> Result<
        (
            LakeInitiatorWaitM4<Crypto>,
            BufferMessage3,
            Option<[u8; SHA256_DIGEST_LEN]>,
        ),
        LAKEError,
    >
    where
        Crypto: PqRng,
    {
        trace!("Enter prepare_message_3");
        let Some(cred_i) = self.cred_i else {
            return Err(LAKEError::MissingIdentity);
        };

        #[cfg(feature = "pq")]
        if let ProcessedM2MethodSpecifics::Pq { .. } = self.state.method_specifics {
            let Some(InitiatorIdentity::Pq(identity)) = &self.i else {
                return Err(LAKEError::MissingIdentity);
            };
            let dsa_sk = identity.dsa_sk().ok_or(LAKEError::MissingIdentity)?;
            let (state, message_3, prk_out) = i_prepare_message_3_pq(
                &self.state,
                &mut self.crypto,
                cred_i,
                cred_transfer,
                dsa_sk,
                identity.kem_dk(),
                ead_3,
            )?;
            return Ok((
                LakeInitiatorWaitM4 {
                    state,
                    crypto: self.crypto,
                },
                message_3,
                prk_out,
            ));
        }

        let signing_key = match &self.i {
            Some(InitiatorIdentity::SigSig { i }) => Some(i),
            _ => None,
        };
        match i_prepare_message_3(
            &mut self.state,
            &mut self.crypto,
            cred_i,
            cred_transfer,
            signing_key,
            ead_3,
        ) {
            Ok((state, message_3, prk_out)) => Ok((
                LakeInitiatorWaitM4 {
                    state,
                    crypto: self.crypto,
                },
                message_3,
                prk_out,
            )),
            Err(error) => Err(error),
        }
    }
}

impl<'a, Crypto: Cal> LakeInitiatorWaitM4<Crypto> {
    pub fn process_message_4(
        mut self,
        message_4: &'a BufferMessage4,
    ) -> Result<(LakeInitiatorDone<Crypto>, EadItems), LAKEError> {
        trace!("Enter parse_message_4");
        match i_process_message_4(&mut self.state, &mut self.crypto, message_4) {
            Ok((state, ead_4)) => Ok((
                LakeInitiatorDone {
                    state: state,
                    crypto: self.crypto,
                },
                ead_4,
            )),
            Err(error) => Err(error),
        }
    }

    /// Finish without message_4.
    ///
    /// Refused by a method that only derives `PRK_out` at message_4; there, message_4 is
    /// mandatory rather than optional.
    pub fn completed_without_message_4(self) -> Result<LakeInitiatorDone<Crypto>, LAKEError> {
        trace!("Enter completed");
        match i_complete_without_message_4(&self.state) {
            Ok(state) => Ok(LakeInitiatorDone {
                state,
                crypto: self.crypto,
            }),
            Err(error) => Err(error),
        }
    }
}

impl<Crypto: Cal> LakeInitiatorDone<Crypto> {
    pub fn lake_exporter(&mut self, label: u8, context: &[u8], result: &mut [u8]) {
        lake_exporter(&self.state, &mut self.crypto, label, context, result);
    }

    pub fn lake_key_update(&mut self, context: &[u8]) -> [u8; SHA256_DIGEST_LEN] {
        lake_key_update(&mut self.state, &mut self.crypto, context)
    }
}

pub fn generate_connection_identifier_cbor<Crypto: TryCryptoRng>(crypto: &mut Crypto) -> ConnId {
    let c_i = generate_connection_identifier(crypto);
    #[allow(deprecated)]
    ConnId::from_int_raw(if c_i >= 0 && c_i <= 23 {
        c_i as u8 // verbatim encoding of single byte integer
    } else if c_i < 0 && c_i >= -24 {
        // negative single byte integer encoding
        CBOR_NEG_INT_1BYTE_START - 1 + c_i.unsigned_abs()
    } else {
        0
    })
}

/// generates an identifier that can be serialized as a single CBOR integer, i.e. -24 <= x <= 23
pub fn generate_connection_identifier<Crypto: TryCryptoRng>(crypto: &mut Crypto) -> i8 {
    let mut conn_id = get_random_byte(crypto) as i8;
    while conn_id < -24 || conn_id > 23 {
        conn_id = get_random_byte(crypto) as i8;
    }
    conn_id
}

// Implements auth credential checking according to draft-tiloca-lake-implem-cons
pub fn credential_check_or_fetch(
    cred_expected: Option<Credential>,
    id_cred_received: IdCred,
) -> Result<Credential, LAKEError> {
    trace!("Enter credential_check_or_fetch");
    // Processing of auth credentials according to draft-tiloca-lake-implem-cons
    // Comments tagged with a number refer to steps in Section 4.3.1. of draft-tiloca-lake-implem-cons
    if let Some(cred_expected) = cred_expected {
        // 1. Does ID_CRED_X point to a stored authentication credential? YES
        // IMPL: compare cred_i_expected with id_cred
        //   IMPL: assume cred_i_expected is well formed
        let credentials_match = if id_cred_received.reference_only()? {
            id_cred_received.as_full_value() == cred_expected.by_kid()?.as_full_value()
        } else {
            id_cred_received.as_full_value() == cred_expected.by_value()?.as_full_value()
        };

        // 2. Is this authentication credential still valid?
        // IMPL,TODO: check cred_r_expected is still valid

        // Continue by considering CRED_X as the authentication credential of the other peer.
        // IMPL: ready to proceed, including process ead_2

        if credentials_match {
            Ok(cred_expected)
        } else {
            Err(LAKEError::UnexpectedCredential)
        }
    } else {
        // 1. Does ID_CRED_X point to a stored authentication credential? NO
        // IMPL: cred_i_expected provided by application is None
        //       id_cred must be a full credential
        // 3. Is the trust model Pre-knowledge-only? NO (hardcoded to NO for now)
        // 4. Is the trust model Pre-knowledge + TOFU? YES (hardcoded to YES for now)
        // 6. Validate CRED_X. Generally a CCS has to be validated only syntactically and semantically, unlike a certificate or a CWT.
        //    Is the validation successful?
        // 5. Is the authentication credential authorized for use in the context of this LAKE session?
        // IMPL,TODO: we just skip this step for now
        // 7. Store CRED_X as valid and trusted.
        //   Pair it with consistent credential identifiers, for each supported type of credential identifier.

        id_cred_received.get_ccs()
    }

    // 8. Is this authentication credential good to use in the context of this LAKE session?
    // IMPL,TODO: we just skip this step for now
}

/// Resolve an authentication credential from a local table of trusted credentials.
///
/// This is useful when receiving ID_CRED by reference (for example `kid`): each candidate
/// credential is converted to the matching ID_CRED form and compared against `id_cred_received`.
/// If no entry matches and `id_cred_received` carries a full CCS by value, that CCS is returned.
pub fn credential_lookup_or_fetch(
    credentials: &[Credential],
    id_cred_received: IdCred,
) -> Result<Credential, LAKEError> {
    for cred in credentials {
        let candidate = if id_cred_received.reference_only()? {
            cred.by_kid()
        } else {
            cred.by_value()
        };

        if let Ok(candidate) = candidate {
            if candidate.as_full_value() == id_cred_received.as_full_value() {
                return Ok(cred.clone());
            }
        }
    }

    id_cred_received.get_ccs()
}

#[cfg(test)]
mod test_vectors_common {
    use hexlit::hex;
    use lakers_shared::BufferMessage1;

    pub const CRED_I: &[u8] = &hex!("A2027734322D35302D33312D46462D45462D33372D33322D333908A101A5010202412B2001215820AC75E9ECE3E50BFC8ED60399889522405C47BF16DF96660A41298CB4307F7EB62258206E5DE611388A4B8A8211334AC7D37ECB52A387D257E6DB3C2A93DF21FF3AFFC8");
    pub const I: &[u8] = &hex!("fb13adeb6518cee5f88417660841142e830a81fe334380a953406a1305e8706b");
    pub const R: &[u8] = &hex!("72cc4761dbd4c78f758931aa589d348d1ef874a7e303ede2f140dcf3e6aa4aac");
    pub const _G_I_Y_COORD: &[u8] =
        &hex!("6e5de611388a4b8a8211334ac7d37ecb52a387d257e6db3c2a93df21ff3affc8"); // not used
    pub const CRED_R: &[u8] = &hex!("A2026008A101A5010202410A2001215820BBC34960526EA4D32E940CAD2A234148DDC21791A12AFBCBAC93622046DD44F02258204519E257236B2A0CE2023F0931F1F386CA7AFDA64FCDE0108C224C51EABF6072");

    pub const MESSAGE_1_TV_FIRST_TIME: BufferMessage1 = BufferMessage1::new_from_array(&hex!(
        "03065820741a13d7ba048fbb615e94386aa3b61bea5b3d8f65f32620b749bee8d278efa90e"
    ));
    pub const MESSAGE_1_TV: BufferMessage1 = BufferMessage1::new_from_array(&hex!(
        "0382060258208af6f430ebe18d34184017a9a11bf511c8dff8f834730b96c1b7c8dbca2fc3b637"
    ));
}

#[cfg(test)]
mod test {
    use super::*;
    use hexlit::hex;
    use lakers_crypto::default_crypto;
    #[cfg(feature = "pq")]
    use lakers_shared::crypto::{kem_generate_key_pair, mldsa_generate_key_pair};
    use test_vectors_common::*;
    const CRED_I_PSK: &[u8] =
        &hex!("A20269696E69746961746F7208A101A30104024110205050930FF462A77A3540CF546325DEA214");
    const CRED_R_PSK: &[u8] =
        &hex!("A20269726573706F6E64657208A101A30104024110205050930FF462A77A3540CF546325DEA214");
    const CRED_I_PSK_FORGED: &[u8] =
        &hex!("A20269696E69746961746F7208A101A301040241102050AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA");

    #[test]
    fn test_new_initiator() {
        let _initiator = LakeInitiator::new(
            default_crypto(),
            LAKEMethod::StatStat,
            LAKESuite::CipherSuite2,
        );
    }

    #[test]
    fn test_new_responder() {
        let _responder = LakeResponder::new(
            default_crypto(),
            ResponderIdentity::StatStat {
                r: R.try_into().expect("Wrong length of responder private key"),
            },
            Credential::parse_ccs(CRED_R.try_into().unwrap()).unwrap(),
        );
    }

    #[test]
    fn test_prepare_message_1() {
        let initiator = LakeInitiator::new(
            default_crypto(),
            LAKEMethod::StatStat,
            LAKESuite::CipherSuite2,
        );

        let c_i = generate_connection_identifier_cbor(&mut default_crypto());
        let result = initiator.prepare_message_1(Some(c_i), &EadItems::new());
        assert!(result.is_ok());
    }

    #[test]
    fn test_process_message_1() {
        let responder = LakeResponder::new(
            default_crypto(),
            ResponderIdentity::StatStat {
                r: R.try_into().expect("Wrong length of responder private key"),
            },
            Credential::parse_ccs(CRED_R.try_into().unwrap()).unwrap(),
        );

        // process message_1 first time, when unsupported suite is selected
        let error = responder.process_message_1(&MESSAGE_1_TV_FIRST_TIME);
        assert!(error.is_err());
        assert_eq!(error.unwrap_err(), LAKEError::UnsupportedCipherSuite);

        // We need to create a new responder -- no message is supposed to be processed twice by a
        // responder or initiator
        let responder = LakeResponder::new(
            default_crypto(),
            ResponderIdentity::StatStat {
                r: R.try_into().expect("Wrong length of responder private key"),
            },
            Credential::parse_ccs(CRED_R.try_into().unwrap()).unwrap(),
        );

        // process message_1 second time
        let error = responder.process_message_1(&MESSAGE_1_TV);
        assert!(error.is_ok());
    }

    #[test]
    fn test_generate_connection_identifier() {
        let conn_id = generate_connection_identifier(&mut default_crypto());
        assert!(conn_id >= -24 && conn_id <= 23);
    }

    #[cfg(feature = "test-ead-none")]
    #[test]
    fn test_handshake() {
        let cred_i = Credential::parse_ccs(CRED_I.try_into().unwrap()).unwrap();
        let cred_r = Credential::parse_ccs(CRED_R.try_into().unwrap()).unwrap();

        let initiator = LakeInitiator::new(
            default_crypto(),
            LAKEMethod::StatStat,
            LAKESuite::CipherSuite2,
        );

        let responder = LakeResponder::new(
            default_crypto(),
            ResponderIdentity::StatStat {
                r: R.try_into().expect("Wrong length of responder private key"),
            },
            cred_r.clone(),
        ); // has to select an identity before learning who is I

        // ---- begin initiator handling
        // if needed: prepare ead_1
        let (initiator, message_1) = initiator.prepare_message_1(None, &EadItems::new()).unwrap();
        // ---- end initiator handling

        // ---- begin responder handling
        let (responder, _c_i, _ead_1) = responder.process_message_1(&message_1).unwrap();
        // if ead_1: process ead_1
        // if needed: prepare ead_2
        let (responder, message_2) = responder
            .prepare_message_2(CredentialTransfer::ByReference, None, &EadItems::new())
            .unwrap();
        // ---- end responder handling

        // ---- being initiator handling
        let (mut initiator, _c_r, _ead_2) = initiator.parse_message_2(&message_2).unwrap();
        initiator
            .set_identity(
                InitiatorIdentity::StatStat {
                    i: I.try_into().expect("Wrong length of initiator private key"),
                },
                cred_i.clone(),
            )
            .unwrap(); // exposing own identity only after validating cred_r
        let initiator = initiator.verify_message_2(Some(cred_r)).unwrap();

        // if needed: prepare ead_3
        let (initiator, message_3, i_prk_out) = initiator
            .prepare_message_3(CredentialTransfer::ByReference, &EadItems::new())
            .unwrap();
        // ---- end initiator handling

        // ---- begin responder handling
        let (responder, id_cred_i, _ead_3) = responder.parse_message_3(&message_3).unwrap();
        let valid_cred_i = credential_check_or_fetch(Some(cred_i), id_cred_i).unwrap();
        let (responder, r_prk_out) = responder.verify_message_3(valid_cred_i).unwrap();

        // Send message_4
        let (mut responder, message_4) = responder.prepare_message_4(&EadItems::new()).unwrap();
        // ---- end responder handling

        let (mut initiator, _ead_4) = initiator.process_message_4(&message_4).unwrap();
        // ---- end initiator handling

        // check that prk_out is equal at initiator and responder side
        assert_eq!(i_prk_out, r_prk_out);

        // derive OSCORE secret and salt at both sides and compare
        let mut i_oscore_secret = [0; 16];
        initiator.lake_exporter(0u8, &[], &mut i_oscore_secret); // label is 0
        let mut i_oscore_salt = [0; 8];
        initiator.lake_exporter(1u8, &[], &mut i_oscore_salt); // label is 1

        let mut r_oscore_secret = [0; 16];
        responder.lake_exporter(0u8, &[], &mut r_oscore_secret); // label is 0
        let mut r_oscore_salt = [0; 8];
        responder.lake_exporter(1u8, &[], &mut r_oscore_salt); // label is 1

        assert_eq!(i_oscore_secret, r_oscore_secret);
        assert_eq!(i_oscore_salt, r_oscore_salt);

        // test key update with context from draft-ietf-lake-traces
        let context = &[
            0xa0, 0x11, 0x58, 0xfd, 0xb8, 0x20, 0x89, 0x0c, 0xd6, 0xbe, 0x16, 0x96, 0x02, 0xb8,
            0xbc, 0xea,
        ];
        let i_prk_out_new = initiator.lake_key_update(context);
        let r_prk_out_new = responder.lake_key_update(context);

        assert_eq!(i_prk_out_new, r_prk_out_new);
    }

    #[cfg(feature = "test-ead-none")]
    #[test]
    fn test_handshake_psk() {
        let cred_i = Credential::parse_ccs_symmetric(CRED_I_PSK.try_into().unwrap()).unwrap();
        let cred_r = Credential::parse_ccs_symmetric(CRED_R_PSK.try_into().unwrap()).unwrap();

        let initiator =
            LakeInitiator::new(default_crypto(), LAKEMethod::PSK, LAKESuite::CipherSuite2);

        let responder =
            LakeResponder::new(default_crypto(), ResponderIdentity::Psk, cred_r.clone());

        let (initiator, message_1) = initiator.prepare_message_1(None, &EadItems::new()).unwrap();

        let (responder, _c_i, _ead_1) = responder.process_message_1(&message_1).unwrap();
        let (responder, message_2) = responder
            .prepare_message_2(CredentialTransfer::ByReference, None, &EadItems::new())
            .unwrap();

        let (mut initiator, _c_r, _ead_2) = initiator.parse_message_2(&message_2).unwrap();
        initiator
            .set_identity(InitiatorIdentity::Psk, cred_i.clone())
            .unwrap();
        let initiator = initiator.verify_message_2(Some(cred_r)).unwrap();

        let (initiator, message_3, i_prk_out) = initiator
            .prepare_message_3(CredentialTransfer::ByReference, &EadItems::new())
            .unwrap();

        let (responder, id_cred_i, _ead_3) = responder
            .parse_message_3_with_credential_lookup(&message_3, |id| {
                credential_check_or_fetch(Some(cred_i.clone()), id.clone())
            })
            .unwrap();
        assert!(id_cred_i.reference_only().unwrap());
        let (responder, r_prk_out) = responder.verify_message_3(cred_i.clone()).unwrap();

        let (mut responder, message_4) = responder.prepare_message_4(&EadItems::new()).unwrap();
        let (mut initiator, _ead_4) = initiator.process_message_4(&message_4).unwrap();

        assert_eq!(i_prk_out, r_prk_out);

        let mut i_oscore_secret = [0; 16];
        initiator.lake_exporter(0u8, &[], &mut i_oscore_secret);
        let mut i_oscore_salt = [0; 8];
        initiator.lake_exporter(1u8, &[], &mut i_oscore_salt);

        let mut r_oscore_secret = [0; 16];
        responder.lake_exporter(0u8, &[], &mut r_oscore_secret);
        let mut r_oscore_salt = [0; 8];
        responder.lake_exporter(1u8, &[], &mut r_oscore_salt);

        assert_eq!(i_oscore_secret, r_oscore_secret);
        assert_eq!(i_oscore_salt, r_oscore_salt);
    }

    #[test]
    fn test_forged_cred_i_psk_credential_lookup_or_fetch() {
        let cred_i = Credential::parse_ccs_symmetric(CRED_I_PSK.try_into().unwrap()).unwrap();

        let mut id_cred_attacker = IdCred::new();
        id_cred_attacker
            .bytes
            .extend_from_slice(&[CBOR_MAJOR_MAP + 1, KCCS_LABEL])
            .map_err(|_| LAKEError::CredentialTooLongError)
            .unwrap();
        id_cred_attacker
            .bytes
            .extend_from_slice(CRED_I_PSK_FORGED)
            .unwrap();

        let cred_fetch = credential_lookup_or_fetch(&[cred_i], id_cred_attacker);
        assert!(matches!(cred_fetch, Err(LAKEError::WrongCredentialType)))
    }

    #[test]
    fn test_forged_cred_i_psk_credential_check_or_fetch() {
        let cred_i = Credential::parse_ccs_symmetric(CRED_I_PSK.try_into().unwrap()).unwrap();

        let mut id_cred_attacker = IdCred::new();
        id_cred_attacker
            .bytes
            .extend_from_slice(&[CBOR_MAJOR_MAP + 1, KCCS_LABEL])
            .map_err(|_| LAKEError::CredentialTooLongError)
            .unwrap();
        id_cred_attacker
            .bytes
            .extend_from_slice(CRED_I_PSK_FORGED)
            .unwrap();

        let cred_fetch = credential_check_or_fetch(Some(cred_i), id_cred_attacker);
        assert!(matches!(cred_fetch, Err(LAKEError::UnexpectedCredential)))
    }

    #[test]
    fn test_forged_cred_i_psk_credential_check_or_fetch_none() {
        let mut id_cred_attacker = IdCred::new();
        id_cred_attacker
            .bytes
            .extend_from_slice(&[CBOR_MAJOR_MAP + 1, KCCS_LABEL])
            .map_err(|_| LAKEError::CredentialTooLongError)
            .unwrap();
        id_cred_attacker
            .bytes
            .extend_from_slice(CRED_I_PSK_FORGED)
            .unwrap();

        let cred_fetch = credential_check_or_fetch(None, id_cred_attacker);
        assert!(matches!(cred_fetch, Err(LAKEError::WrongCredentialType)))
    }

    #[test]
    fn test_parse_message_3_empty_returns_error() {
        let cred_r = Credential::parse_ccs_symmetric(CRED_R_PSK.try_into().unwrap()).unwrap();

        let initiator =
            LakeInitiator::new(default_crypto(), LAKEMethod::PSK, LAKESuite::CipherSuite2);
        let responder =
            LakeResponder::new(default_crypto(), ResponderIdentity::Psk, cred_r.clone());

        let (_initiator, message_1) = initiator.prepare_message_1(None, &EadItems::new()).unwrap();
        let (responder, _c_i, _ead_1) = responder.process_message_1(&message_1).unwrap();
        let (responder, _message_2) = responder
            .prepare_message_2(CredentialTransfer::ByReference, None, &EadItems::new())
            .unwrap();

        let empty_message_3 = BufferMessage3::new();
        let err = responder
            .parse_message_3_with_credential_lookup(&empty_message_3, |_| unreachable!())
            .unwrap_err();
        assert_eq!(err, LAKEError::ParsingError);
    }

    #[test]
    fn test_parse_message_3_statstat_truncated_returns_error() {
        let cred_r = Credential::parse_ccs(CRED_R.try_into().unwrap()).unwrap();

        let initiator = LakeInitiator::new(
            default_crypto(),
            LAKEMethod::StatStat,
            LAKESuite::CipherSuite2,
        );
        let responder = LakeResponder::new(
            default_crypto(),
            ResponderIdentity::StatStat {
                r: R.try_into().expect("Wrong length of responder private key"),
            },
            cred_r,
        );

        let (_initiator, message_1) = initiator.prepare_message_1(None, &EadItems::new()).unwrap();
        let (responder, _c_i, _ead_1) = responder.process_message_1(&message_1).unwrap();
        let (responder, _message_2) = responder
            .prepare_message_2(CredentialTransfer::ByReference, None, &EadItems::new())
            .unwrap();

        // message_3 declares a 1-byte payload but carries none (#454)
        let truncated_message_3 = BufferMessage3::new_from_slice(&[0x41]).unwrap();
        let err = responder.parse_message_3(&truncated_message_3).unwrap_err();
        assert_eq!(err, LAKEError::ParsingError);
    }

    /// The Responder's method/identity agreement check must accept exactly the mode the method
    /// names for that role, and reject every other pairing -- including a PQ method with a
    /// classical identity and the reverse.
    #[cfg(feature = "pq")]
    #[test]
    fn test_pq_responder_identity_must_match_the_method() {
        fn identity(mode: PqAuthMode) -> ResponderIdentity<()> {
            ResponderIdentity::Pq(match mode {
                PqAuthMode::Kem => PqIdentity::Kem {
                    kem_dk: [0u8; ML_KEM_DECAPS_KEY_LEN],
                },
                PqAuthMode::Sign => PqIdentity::Sign {
                    dsa_sk: [0u8; ML_DSA_SIGN_KEY_LEN],
                },
                PqAuthMode::KemSign => PqIdentity::KemSign {
                    kem_dk: [0u8; ML_KEM_DECAPS_KEY_LEN],
                    dsa_sk: [0u8; ML_DSA_SIGN_KEY_LEN],
                },
            })
        }
        let check = |method, identity: &ResponderIdentity<()>| {
            check_responder_identity(method, identity, CredentialTransfer::ByReference).is_ok()
        };

        for method in [
            LAKEMethod::PqSigKemsig,
            LAKEMethod::PqKemsigSig,
            LAKEMethod::PqKemsigKem,
            LAKEMethod::PqKemsigKemsig,
        ] {
            let (_, want) = method.pq_modes().unwrap();
            for mode in [PqAuthMode::Sign, PqAuthMode::Kem, PqAuthMode::KemSign] {
                assert_eq!(
                    check(method, &identity(mode)),
                    mode == want,
                    "{method:?} / {mode:?}"
                );
            }
            assert!(!check(method, &ResponderIdentity::Psk));
        }

        for method in [LAKEMethod::SigSig, LAKEMethod::StatStat, LAKEMethod::PSK] {
            assert!(!check(method, &identity(PqAuthMode::KemSign)));
        }
    }

    /// Which keys a `PqIdentity` holds is its mode; there is no separate field to disagree.
    #[cfg(feature = "pq")]
    #[test]
    fn test_pq_identity_mode_follows_its_keys() {
        let kem = PqIdentity::Kem {
            kem_dk: [1u8; ML_KEM_DECAPS_KEY_LEN],
        };
        assert_eq!(kem.mode(), PqAuthMode::Kem);
        assert!(kem.kem_dk().is_some() && kem.dsa_sk().is_none());

        let sign = PqIdentity::Sign {
            dsa_sk: [2u8; ML_DSA_SIGN_KEY_LEN],
        };
        assert_eq!(sign.mode(), PqAuthMode::Sign);
        assert!(sign.kem_dk().is_none() && sign.dsa_sk().is_some());

        let both = PqIdentity::KemSign {
            kem_dk: [1u8; ML_KEM_DECAPS_KEY_LEN],
            dsa_sk: [2u8; ML_DSA_SIGN_KEY_LEN],
        };
        assert_eq!(both.mode(), PqAuthMode::KemSign);
        assert!(both.kem_dk().is_some() && both.dsa_sk().is_some());
    }

    /// The Initiator sends an ML-KEM ephemeral `kem.pk_eph` instead of `G_X`, and the Responder
    /// accepts it while processing message_1.
    #[cfg(feature = "pq")]
    #[test]
    fn test_pq_ephemeral_reaches_the_responder() {
        let cred_r = Credential::parse_ccs(CRED_R.try_into().unwrap()).unwrap();

        let initiator = LakeInitiator::new(
            default_crypto(),
            LAKEMethod::PqSigKemsig,
            LAKESuite::PqCipherSuite,
        );
        let (_initiator, message_1) = initiator.prepare_message_1(None, &EadItems::new()).unwrap();

        // METHOD 40 needs the one-byte-uint form, then SUITES_I 60, then an 800-byte bstr.
        assert_eq!(
            &message_1.as_slice()[..7],
            &[0x18, 40, 0x18, 60, 0x59, 0x03, 0x20]
        );

        let responder = LakeResponder::new(
            default_crypto(),
            ResponderIdentity::Pq(PqIdentity::KemSign {
                kem_dk: [0u8; ML_KEM_DECAPS_KEY_LEN],
                dsa_sk: [0u8; ML_DSA_SIGN_KEY_LEN],
            }),
            cred_r,
        );
        responder
            .process_message_1(&message_1)
            .expect("the responder accepts kem.pk_eph here");
    }

    /// Builds a post-quantum CCS:
    /// `{ 8: { 1: { 1: 7, 2: h'<kid>', ? -1: <ML-DSA pk>, ? -2: <ML-KEM ek> } } }`.
    #[cfg(feature = "pq")]
    fn pq_ccs(
        kid: u8,
        dsa_pk: Option<&BytesPqVerifyKey>,
        kem_ek: Option<&BytesKemEncapsKey>,
    ) -> Credential {
        let entries = 0xa2 + u8::from(dsa_pk.is_some()) + u8::from(kem_ek.is_some());
        let mut ccs = BufferCred::new();
        ccs.extend_from_slice(&[0xa1, 0x08, 0xa1, 0x01, entries, 0x01, 0x07, 0x02, 0x41, kid])
            .unwrap();
        if let Some(dsa_pk) = dsa_pk {
            ccs.extend_from_slice(&[0x20, 0x59, 0x05, 0x20]).unwrap();
            ccs.extend_from_slice(dsa_pk).unwrap();
        }
        if let Some(kem_ek) = kem_ek {
            ccs.extend_from_slice(&[0x21, 0x59, 0x03, 0x20]).unwrap();
            ccs.extend_from_slice(kem_ek).unwrap();
        }

        Credential::parse_ccs(ccs.as_slice()).unwrap()
    }

    /// Credential and identity for one role, from its [`PqAuthMode`] alone.
    ///
    /// Which keys the credential carries *is* the mode, so this is the only place a test has to
    /// know the difference between the §3 variants.
    #[cfg(feature = "pq")]
    fn pq_material(mode: PqAuthMode, kid: u8) -> (Credential, PqIdentity) {
        let mut crypto = default_crypto();
        let (dsa_sk, dsa_pk) = mldsa_generate_key_pair(&mut crypto);
        let (kem_dk, kem_ek) = kem_generate_key_pair(&mut crypto);

        match mode {
            PqAuthMode::Sign => (
                pq_ccs(kid, Some(&dsa_pk), None),
                PqIdentity::Sign { dsa_sk },
            ),
            PqAuthMode::Kem => (pq_ccs(kid, None, Some(&kem_ek)), PqIdentity::Kem { kem_dk }),
            PqAuthMode::KemSign => (
                pq_ccs(kid, Some(&dsa_pk), Some(&kem_ek)),
                PqIdentity::KemSign { kem_dk, dsa_sk },
            ),
        }
    }

    /// §3.2's message_2, end to end: the Responder signs a MAC_2 keyed by PRK_2e with ML-DSA,
    /// and the Initiator verifies it and encapsulates to the Responder's static KEM key.
    ///
    /// PRK_2e rather than PRK_3e2m is the whole point -- the Responder authenticates by KEM
    /// here, so ss_R does not exist yet and PRK_3e2m is not computable at message_2.
    #[cfg(feature = "pq")]
    #[test]
    fn test_pq_message_2_sig_kemsig() {
        let (cred_r, r_identity) = pq_material(PqAuthMode::KemSign, 0x32);
        let (cred_i, i_identity) = pq_material(PqAuthMode::Sign, 0x2b);

        let initiator = LakeInitiator::new(
            default_crypto(),
            LAKEMethod::PqSigKemsig,
            LAKESuite::PqCipherSuite,
        );
        let responder = LakeResponder::new(
            default_crypto(),
            ResponderIdentity::Pq(r_identity),
            cred_r.clone(),
        );

        let (initiator, message_1) = initiator.prepare_message_1(None, &EadItems::new()).unwrap();
        let (responder, _c_i, _ead_1) = responder.process_message_1(&message_1).unwrap();
        let (_responder, message_2) = responder
            .prepare_message_2(CredentialTransfer::ByReference, None, &EadItems::new())
            .expect("responder signs MAC_2 with ML-DSA");

        // kem.ct_eph (768) + C_R + ID_CRED_R + a 2420-byte ML-DSA signature.
        assert!(
            message_2.len() > ML_KEM_CIPHERTEXT_LEN + ML_DSA_SIGNATURE_LEN,
            "message_2 was {} bytes",
            message_2.len()
        );

        let (mut initiator, _c_r, _ead_2) = initiator.parse_message_2(&message_2).unwrap();
        initiator
            .set_identity(InitiatorIdentity::Pq(i_identity), cred_i)
            .unwrap();
        initiator
            .verify_message_2(Some(cred_r))
            .expect("initiator verifies SIGNATURE_2 and encapsulates to kem.pk_R");
    }

    /// A tampered SIGNATURE_2 must be rejected, not merely produce a different key.
    #[cfg(feature = "pq")]
    #[test]
    fn test_pq_message_2_rejects_tampered_signature() {
        let (cred_r, r_identity) = pq_material(PqAuthMode::KemSign, 0x32);
        let (cred_i, i_identity) = pq_material(PqAuthMode::Sign, 0x2b);

        let initiator = LakeInitiator::new(
            default_crypto(),
            LAKEMethod::PqSigKemsig,
            LAKESuite::PqCipherSuite,
        );
        let responder = LakeResponder::new(
            default_crypto(),
            ResponderIdentity::Pq(r_identity),
            cred_r.clone(),
        );

        let (initiator, message_1) = initiator.prepare_message_1(None, &EadItems::new()).unwrap();
        let (responder, _c_i, _ead_1) = responder.process_message_1(&message_1).unwrap();
        let (_responder, message_2) = responder
            .prepare_message_2(CredentialTransfer::ByReference, None, &EadItems::new())
            .unwrap();

        // Flip a bit in the last byte of CIPHERTEXT_2, inside SIGNATURE_2.
        let mut tampered = BufferMessage2::new_from_slice(message_2.as_slice()).unwrap();
        let last = tampered.len() - 1;
        #[allow(deprecated)]
        {
            tampered.content[last] ^= 0x01;
        }

        let (mut initiator, _c_r, _ead_2) = initiator.parse_message_2(&tampered).unwrap();
        initiator
            .set_identity(InitiatorIdentity::Pq(i_identity), cred_i)
            .unwrap();
        assert_eq!(
            initiator
                .verify_message_2(Some(cred_r))
                .map(|_| ())
                .unwrap_err(),
            LAKEError::SignatureVerificationFailed
        );
    }

    /// A §3 variant up to the point where message_3 has been built but not yet parsed.
    #[cfg(feature = "pq")]
    struct PqAtMessage3 {
        initiator: LakeInitiatorWaitM4<lakers_crypto::Crypto>,
        i_prk_out: Option<BytesHashLen>,
        message_1_len: usize,
        message_2_len: usize,
        message_3: BufferMessage3,
        cred_i: Credential,
        responder: LakeResponderWaitM3<lakers_crypto::Crypto>,
    }

    /// Drive any §3 variant to the point where message_3 has been built but not yet parsed.
    ///
    /// A function of its own so that its intermediate states are off the stack again before
    /// the caller goes on: with `pq_buffers`, a whole handshake in one test frame overflows the
    /// test thread's stack.
    #[cfg(feature = "pq")]
    fn pq_to_message_3(method: LAKEMethod) -> PqAtMessage3 {
        let (i_mode, r_mode) = method.pq_modes().expect("a post-quantum method");
        let (cred_r, r_identity) = pq_material(r_mode, 0x32);
        let (cred_i, i_identity) = pq_material(i_mode, 0x2b);

        let initiator = LakeInitiator::new(default_crypto(), method, LAKESuite::PqCipherSuite);
        let responder = LakeResponder::new(
            default_crypto(),
            ResponderIdentity::Pq(r_identity),
            cred_r.clone(),
        );

        let (initiator, message_1) = initiator.prepare_message_1(None, &EadItems::new()).unwrap();
        let (responder, _c_i, _ead_1) = responder.process_message_1(&message_1).unwrap();
        let (responder, message_2) = responder
            .prepare_message_2(CredentialTransfer::ByReference, None, &EadItems::new())
            .unwrap();

        let (mut initiator, _c_r, _ead_2) = initiator.parse_message_2(&message_2).unwrap();
        initiator
            .set_identity(InitiatorIdentity::Pq(i_identity), cred_i.clone())
            .unwrap();
        let initiator = initiator.verify_message_2(Some(cred_r)).unwrap();

        let (initiator, message_3, i_prk_out) = initiator
            .prepare_message_3(CredentialTransfer::ByReference, &EadItems::new())
            .expect("the initiator signs MAC_3 with ML-DSA");

        PqAtMessage3 {
            initiator,
            i_prk_out,
            message_1_len: message_1.len(),
            message_2_len: message_2.len(),
            message_3,
            cred_i,
            responder,
        }
    }

    /// §3.2 end to end, the post-quantum twin of [`test_handshake_sigsig_by_reference`]. Both
    /// roles reach the same `PRK_out` despite deriving `PRK_3e2m` one message apart, which is
    /// the whole point of the variant, and then agree on everything derived from it.
    #[cfg(feature = "pq")]
    #[test]
    fn test_pq_handshake_sig_kemsig() {
        let PqAtMessage3 {
            initiator,
            i_prk_out,
            message_3,
            cred_i,
            responder,
            ..
        } = pq_to_message_3(LAKEMethod::PqSigKemsig);

        // bstr(kem.ct_R) with the two-byte length header, then bstr(CIPHERTEXT_3).
        assert_eq!(&message_3.as_slice()[..3], &[0x59, 0x03, 0x00]);
        assert!(
            message_3.len() > ML_KEM_CIPHERTEXT_LEN + ML_DSA_SIGNATURE_LEN,
            "message_3 was {} bytes",
            message_3.len()
        );

        let (responder, id_cred_i, _ead_3) = responder
            .parse_message_3(&message_3)
            .expect("the responder decapsulates kem.ct_R and only then decrypts CIPHERTEXT_3");
        assert_eq!(
            id_cred_i.as_encoded_value(),
            cred_i.by_kid().unwrap().as_encoded_value()
        );

        let (responder, r_prk_out) = responder
            .verify_message_3(cred_i)
            .expect("the responder verifies SIGNATURE_3 with ML-DSA");
        assert_eq!(i_prk_out, r_prk_out);
        assert!(
            r_prk_out.is_some(),
            "§3.2's initiator only signs, so PRK_out lands at message_3"
        );
        assert_eq!(Some(initiator.state.prk_out), r_prk_out);

        // §3.2's message_4 is optional and carries no key material, so it is RFC 9528's
        // message_4 unchanged.
        let (mut responder, message_4) = responder.prepare_message_4(&EadItems::new()).unwrap();
        let (mut initiator, _ead_4) = initiator.process_message_4(&message_4).unwrap();

        let mut i_oscore_secret = [0; 16];
        initiator.lake_exporter(0u8, &[], &mut i_oscore_secret);
        let mut i_oscore_salt = [0; 8];
        initiator.lake_exporter(1u8, &[], &mut i_oscore_salt);

        let mut r_oscore_secret = [0; 16];
        responder.lake_exporter(0u8, &[], &mut r_oscore_secret);
        let mut r_oscore_salt = [0; 8];
        responder.lake_exporter(1u8, &[], &mut r_oscore_salt);

        assert_eq!(i_oscore_secret, r_oscore_secret);
        assert_eq!(i_oscore_salt, r_oscore_salt);

        // LAKE-KeyUpdate has to keep the two sides in step too.
        let context = b"e6bf4b7f83f9436c";
        assert_eq!(
            initiator.lake_key_update(context),
            responder.lake_key_update(context)
        );

        let mut i_updated = [0; 16];
        initiator.lake_exporter(0u8, &[], &mut i_updated);
        let mut r_updated = [0; 16];
        responder.lake_exporter(0u8, &[], &mut r_updated);

        assert_eq!(i_updated, r_updated);
        assert_ne!(i_updated, i_oscore_secret, "key update must change the key");
    }

    /// Run any §3 variant end to end and return the four message sizes.
    ///
    /// Asserts along the way that both roles agree on `PRK_out` and on what they export from
    /// it, and that `PRK_out` becomes available exactly when the method says it should: at
    /// message_3 when the Initiator only signs, at message_4 when it authenticates by KEM.
    #[cfg(feature = "pq")]
    fn pq_handshake(method: LAKEMethod) -> [usize; 4] {
        let PqAtMessage3 {
            initiator,
            i_prk_out,
            message_1_len,
            message_2_len,
            message_3,
            cred_i,
            responder,
        } = pq_to_message_3(method);

        let (responder, _id_cred_i, _ead_3) = responder.parse_message_3(&message_3).unwrap();
        let (responder, r_prk_out) = responder.verify_message_3(cred_i).unwrap();

        assert_eq!(i_prk_out, r_prk_out);
        assert_eq!(
            i_prk_out.is_none(),
            method.requires_message_4(),
            "PRK_out must be withheld at message_3 exactly when ss_I is still to come"
        );

        let (mut responder, message_4) = responder.prepare_message_4(&EadItems::new()).unwrap();
        let (mut initiator, _ead_4) = initiator.process_message_4(&message_4).unwrap();

        let mut i_secret = [0; 16];
        initiator.lake_exporter(0u8, &[], &mut i_secret);
        let mut r_secret = [0; 16];
        responder.lake_exporter(0u8, &[], &mut r_secret);
        assert_eq!(i_secret, r_secret);

        [
            message_1_len,
            message_2_len,
            message_3.len(),
            message_4.len(),
        ]
    }

    /// The classical SigSig message_2 and message_3 sizes, by reference and without EAD.
    #[cfg(feature = "pq")]
    fn sigsig_wire_sizes() -> (usize, usize) {
        let cred_i = Credential::parse_ccs(CRED_I.try_into().unwrap()).unwrap();
        let cred_r = Credential::parse_ccs(CRED_R.try_into().unwrap()).unwrap();
        let mut crypto_r = default_crypto();
        let r = crypto::import_signing_key(&mut crypto_r, LAKESuite::CipherSuite2, R).unwrap();

        let initiator = LakeInitiator::new(
            default_crypto(),
            LAKEMethod::SigSig,
            LAKESuite::CipherSuite2,
        );
        let responder =
            LakeResponder::new(crypto_r, ResponderIdentity::SigSig { r }, cred_r.clone());

        let (initiator, message_1) = initiator.prepare_message_1(None, &EadItems::new()).unwrap();
        let (responder, _c_i, _ead_1) = responder.process_message_1(&message_1).unwrap();
        let (_responder, message_2) = responder
            .prepare_message_2(CredentialTransfer::ByReference, None, &EadItems::new())
            .unwrap();
        let (mut initiator, _c_r, _ead_2) = initiator.parse_message_2(&message_2).unwrap();
        let i =
            crypto::import_signing_key(&mut initiator.crypto, LAKESuite::CipherSuite2, I).unwrap();
        initiator
            .set_identity(InitiatorIdentity::SigSig { i }, cred_i)
            .unwrap();
        let initiator = initiator.verify_message_2(Some(cred_r)).unwrap();
        let (_initiator, message_3, _prk_out) = initiator
            .prepare_message_3(CredentialTransfer::ByReference, &EadItems::new())
            .unwrap();

        (message_2.len(), message_3.len())
    }

    /// The measured cost of §3.2, against the classical SigSig baseline. Pinned so that an
    /// encoding change has to be a deliberate edit to these numbers -- they are the wire sizes
    /// reported to the WG.
    #[cfg(feature = "pq")]
    #[test]
    fn test_pq_wire_sizes() {
        let [message_1, message_2, message_3, message_4] = pq_handshake(LAKEMethod::PqSigKemsig);

        // METHOD(2) + SUITES_I(2) + bstr header(3) + kem.pk_eph(800) + C_I(1)
        assert_eq!(message_1, 808);
        // bstr header(3) + kem.ct_eph(768) + CIPHERTEXT_2(2425), where PLAINTEXT_2 is
        // C_R(1) + ID_CRED_R(1) + bstr header(3) + SIGNATURE_2(2420)
        assert_eq!(message_2, 3196);
        // bstr header(3) + kem.ct_R(768) + bstr header(3) + CIPHERTEXT_3(2440), where
        // PLAINTEXT_3 is ID_CRED_I(1) + bstr header(3) + SIGNATURE_3(2420) and the tag is 16
        assert_eq!(message_3, 3214);
        // bstr header(1) + empty PLAINTEXT_4 + the PQ suite's 16-byte tag
        assert_eq!(message_4, 17);

        let (sigsig_message_2, sigsig_message_3) = sigsig_wire_sizes();
        assert_eq!((sigsig_message_2, sigsig_message_3), (102, 77));

        // Roughly 31x and 42x. Both messages are far past any single 802.15.4 frame, which is
        // the point worth reporting: §3.2 needs fragmentation at every hop.
        assert!(message_2 > 30 * sigsig_message_2);
        assert!(message_3 > 40 * sigsig_message_3);
    }

    /// A tampered SIGNATURE_3 must be rejected. The bit is flipped inside PLAINTEXT_3 rather
    /// than on the wire, since CIPHERTEXT_3's AEAD tag would otherwise catch it first and the
    /// ML-DSA verification would never run.
    #[cfg(feature = "pq")]
    #[test]
    fn test_pq_handshake_rejects_tampered_signature_3() {
        let PqAtMessage3 {
            message_3,
            cred_i,
            responder,
            ..
        } = pq_to_message_3(LAKEMethod::PqSigKemsig);

        let (mut responder, _id_cred_i, _ead_3) = responder.parse_message_3(&message_3).unwrap();
        let ProcessingM3MethodSpecifics::Pq { signature_3, .. } =
            &mut responder.state.method_specifics
        else {
            panic!("method 40 is a post-quantum method");
        };
        #[allow(deprecated)]
        {
            signature_3.content[0] ^= 0x01;
        }

        assert_eq!(
            responder.verify_message_3(cred_i).map(|_| ()).unwrap_err(),
            LAKEError::SignatureVerificationFailed
        );
    }

    /// §3.3 end to end: the Initiator authenticates with a KEM *and* a signature, the
    /// Responder with a signature alone.
    ///
    /// This is the first variant where `PRK_out` cannot exist at message_3 -- `PRK_4e3m` needs
    /// `ss_I`, which the Responder only produces when it encapsulates into message_4 -- so
    /// message_4 is mandatory rather than optional. It is also the mirror image of §3.2 on the
    /// wire: no `kem.ct_R` on message_3, a `kem.ct_I` on message_4.
    #[cfg(feature = "pq")]
    #[test]
    fn test_pq_handshake_kemsig_sig() {
        let [m1, m2, m3, m4] = pq_handshake(LAKEMethod::PqKemsigSig);

        assert_eq!(m1, 808);
        // The Responder only signs, so message_2 is 768 + CIPHERTEXT_2 with no static KEM
        // material -- the same size as §3.2's, which also has a 2420-byte SIGNATURE_2.
        assert_eq!(m2, 3196);
        // No kem.ct_R prefix here: message_3 is one bstr, 771 bytes shorter than §3.2's.
        assert_eq!(m3, 2443);
        // message_4 is where this variant pays: bstr header(3) + kem.ct_I(768) + bstr
        // header(1) + an empty PLAINTEXT_4 + the 16-byte tag.
        assert_eq!(m4, 788);
    }

    /// §3.5 end to end: both roles authenticate with a KEM *and* a signature.
    ///
    /// Nothing here is new -- it is §3.2's Responder half composed with §3.3's Initiator half,
    /// `kem.ct_R` on message_3 and `kem.ct_I` on message_4 at once. The sizes are the
    /// arithmetic that follows, and are the largest of the four variants.
    #[cfg(feature = "pq")]
    #[test]
    fn test_pq_handshake_kemsig_kemsig() {
        let [m1, m2, m3, m4] = pq_handshake(LAKEMethod::PqKemsigKemsig);

        let [s1, s2, s3, _] = pq_handshake(LAKEMethod::PqSigKemsig);
        let [k1, _, k3, k4] = pq_handshake(LAKEMethod::PqKemsigSig);

        assert_eq!(
            (m1, m2),
            (s1, s2),
            "message_1 and message_2 follow R's mode"
        );
        assert_eq!(m1, k1);
        // message_3 is §3.2's: the kem.ct_R prefix plus a signed PLAINTEXT_3.
        assert_eq!(m3, s3);
        assert_eq!(m3, k3 + 771, "the kem.ct_R prefix and its bstr header");
        // message_4 is §3.3's, for the same reason from the other side.
        assert_eq!(m4, k4);

        assert_eq!((m1, m2, m3, m4), (808, 3196, 3214, 788));
    }

    /// §3.4 end to end: the Responder authenticates by KEM *alone*, with no signature at any
    /// point, and the Initiator with a KEM and a signature.
    ///
    /// The most unusual of the four. PLAINTEXT_2 carries `ID_CRED_R` and no authenticator --
    /// there is nothing to key one with, since `ss_R` does not exist until the Initiator
    /// encapsulates. The Responder's `MAC_2` is keyed by `PRK_4e3m` and travels *inside*
    /// message_4, so it is not authenticated to the Initiator until the last message. See D11.
    #[cfg(feature = "pq")]
    #[test]
    fn test_pq_handshake_kemsig_kem() {
        let [m1, m2, m3, m4] = pq_handshake(LAKEMethod::PqKemsigKem);

        assert_eq!(m1, 808);
        // No SIGNATURE_2 at all: bstr header(3) + kem.ct_eph(768) + a CIPHERTEXT_2 that is
        // just C_R and ID_CRED_R. The one message in all of §3 that stays under a kilobyte.
        assert_eq!(m2, 773);
        // message_3 is §3.2's: kem.ct_R in front of a signed PLAINTEXT_3.
        assert_eq!(m3, 3214);
        // message_4 is §3.3's 788 plus the 10 bytes of bstr(MAC_2) -- 8 bytes of MAC, its
        // one-byte header, and one more because CIPHERTEXT_4 crosses 23 bytes and its own bstr
        // header widens.
        assert_eq!(m4, 798);
    }

    /// §3.4's `MAC_2` is the *only* thing binding the Responder to its credential, so the
    /// check has to be real rather than incidental.
    ///
    /// Flipping a bit on the wire proves nothing: CIPHERTEXT_4's AEAD tag catches it first and
    /// the MAC is never reached. This test instead rebuilds message_4 with a valid tag and a
    /// wrong `MAC_2`, by recovering `PRK_4e3m` the way the Initiator does -- decapsulating the
    /// real `kem.ct_I` with the Initiator's own key -- and re-encrypting under it.
    #[cfg(feature = "pq")]
    #[test]
    fn test_pq_kem_only_responder_rejects_forged_mac_2() {
        use lakers_shared::crypto::{hkdf_extract, kem_decapsulate};

        let PqAtMessage3 {
            initiator,
            message_3,
            cred_i,
            responder,
            ..
        } = pq_to_message_3(LAKEMethod::PqKemsigKem);
        let (responder, _id_cred_i, _ead_3) = responder.parse_message_3(&message_3).unwrap();
        let (responder, _) = responder.verify_message_3(cred_i).unwrap();
        let (_responder, message_4) = responder.prepare_message_4(&EadItems::new()).unwrap();

        let mut crypto = default_crypto();
        let pq = initiator.state.pq_message_4.clone().unwrap();
        let th_4 = initiator.state.th_4;
        let (kem_ct_i, _) = crate::lake::strip_kem_ct(&message_4).unwrap();
        let ss_i = kem_decapsulate(&pq.kem_dk, &kem_ct_i);
        let prk_4e3m = hkdf_extract(&mut crypto, &pq.salt_4e3m, &ss_i);

        // PLAINTEXT_4 for §3.4 with no EAD is exactly bstr(MAC_2); an all-zero MAC will do.
        let mut plaintext_4 = BufferPlaintext4::new();
        plaintext_4.extend_from_slice(&[0x40 + 8]).unwrap();
        plaintext_4.extend_from_slice(&[0u8; 8]).unwrap();
        let forged = crate::lake::encrypt_message_4_pq(
            &mut crypto,
            &prk_4e3m,
            &th_4,
            &plaintext_4,
            Some(&kem_ct_i),
        )
        .unwrap();
        assert_eq!(forged.len(), message_4.len(), "same shape, different MAC_2");

        // The genuine message_4 is accepted by the same path in test_pq_handshake_kemsig_kem,
        // so this rejection is the MAC_2 check and not a malformed message.
        assert_eq!(
            initiator
                .process_message_4(&forged)
                .map(|_| ())
                .unwrap_err(),
            LAKEError::MacVerificationFailed
        );
    }

    /// Regenerate `test_vectors_pq.md` from live exchanges of all four §3 variants.
    ///
    /// `#[ignore]`d on purpose: it writes into the working tree, so it runs on demand
    /// (`cargo test ... -- --ignored generate_pq_test_vectors`) rather than in CI, and the
    /// committed file is the artefact.
    ///
    /// The result is a *sample trace*, not a reproducible test vector in RFC 9529's sense.
    /// ML-DSA signing is randomised, so even fixing every key and the ephemeral KEM pair does
    /// not pin SIGNATURE_2/SIGNATURE_3, and therefore does not pin CIPHERTEXT_2, TH_3 or
    /// anything below them. What a verifier can do with this file is check every signature and
    /// re-derive the whole schedule; what it cannot do is regenerate the bytes. That is a
    /// property of the algorithm choice, and the draft should say so. See D15.
    #[cfg(feature = "pq")]
    #[test]
    #[ignore]
    fn generate_pq_test_vectors() {
        let mut out = String::from(concat!(
            "# Sample traces: draft-papon-lake-pq-edhoc §3\n",
            "\n",
            "One complete exchange per variant, from the lakers prototype. Generated by\n",
            "`generate_pq_test_vectors` in `lib/src/lib.rs`; regenerate with\n",
            "\n",
            "```\n",
            "RUST_MIN_STACK=16777216 cargo test -p lakers --no-default-features \\\n",
            "  --features \"lakers-crypto/rustcrypto, test-ead-none, lakers/pq, lakers/pq_buffers\" \\\n",
            "  -- --ignored generate_pq_test_vectors\n",
            "```\n",
            "\n",
            "## What this is, and what it is not\n",
            "\n",
            "These are **sample traces**, not reproducible test vectors in the sense of RFC 9529.\n",
            "ML-DSA signing is randomised (hedged), so `SIGNATURE_2` and `SIGNATURE_3` differ on\n",
            "every run even with every key and the ephemeral KEM pair held fixed -- and with them\n",
            "`CIPHERTEXT_2`, `TH_3`, `TH_4`, `PRK_out` and everything exported from it. Only\n",
            "`message_1`, `H(message_1)`, `TH_2` and `PRK_2e` follow from the inputs.\n",
            "\n",
            "A verifier can therefore *check* each trace end to end -- every signature verifies,\n",
            "every hash and KDF step recomputes -- but cannot *regenerate* its bytes. Producing\n",
            "byte-reproducible vectors would need the draft to mandate deterministic ML-DSA\n",
            "signing. See D15 in `pq_edhoc_section3.md`.\n",
            "\n",
            "## Common parameters\n",
            "\n",
            "| Field | Value |\n",
            "| --- | --- |\n",
            "| SUITES_I | 60 (provisional; see D6) |\n",
            "| Ephemeral KEM | ML-KEM-512 |\n",
            "| Static KEM | ML-KEM-512 |\n",
            "| Signature | ML-DSA-44 |\n",
            "| Hash | SHA-256 (the draft's suites select SHAKE256; both are 32-byte) |\n",
            "| AEAD | AES-CCM-16-128-128, 16-byte tag on message_3 and message_4 |\n",
            "| Credentials | by reference (`ID_CRED` = `kid`) |\n",
            "| EAD | absent in all messages |\n",
            "\n",
            "## Message sizes\n",
            "\n",
            "| § | METHOD | message_1 | message_2 | message_3 | message_4 |\n",
            "| --- | --- | --- | --- | --- | --- |\n",
        ));

        let variants = [
            (
                LAKEMethod::PqSigKemsig,
                "3.2",
                "I ML-DSA; R ML-KEM + ML-DSA",
            ),
            (
                LAKEMethod::PqKemsigSig,
                "3.3",
                "I ML-KEM + ML-DSA; R ML-DSA",
            ),
            (
                LAKEMethod::PqKemsigKem,
                "3.4",
                "I ML-KEM + ML-DSA; R ML-KEM only",
            ),
            (
                LAKEMethod::PqKemsigKemsig,
                "3.5",
                "I and R both ML-KEM + ML-DSA",
            ),
        ];

        let mut bodies = String::new();
        for (method, section, summary) in variants {
            pq_trace(method, section, summary, &mut out, &mut bodies);
        }
        out.push_str(&bodies);

        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../test_vectors_pq.md");
        std::fs::write(path, out).expect("writing test_vectors_pq.md");
    }

    /// Run one §3 variant and append its size row to `sizes` and its full trace to `body`.
    #[cfg(feature = "pq")]
    fn pq_trace(
        method: LAKEMethod,
        section: &str,
        summary: &str,
        sizes: &mut String,
        body: &mut String,
    ) {
        use lakers_shared::crypto::kem_decapsulate;
        use std::fmt::Write as _;

        fn hex(out: &mut String, label: &str, bytes: &[u8]) {
            let _ = writeln!(out, "\n#### {} ({} bytes)\n\n```", label, bytes.len());
            for chunk in bytes.chunks(32) {
                for b in chunk {
                    let _ = write!(out, "{:02x}", b);
                }
                out.push('\n');
            }
            out.push_str("```\n");
        }

        let (i_mode, r_mode) = method.pq_modes().unwrap();
        let (cred_i, i_identity) = pq_material(i_mode, 0x2b);
        let (cred_r, r_identity) = pq_material(r_mode, 0x32);

        let initiator = LakeInitiator::new(default_crypto(), method, LAKESuite::PqCipherSuite);
        let responder = LakeResponder::new(
            default_crypto(),
            ResponderIdentity::Pq(r_identity),
            cred_r.clone(),
        );

        let (initiator, message_1) = initiator.prepare_message_1(None, &EadItems::new()).unwrap();
        let sk_eph = initiator
            .state
            .kem_sk_eph
            .expect("§3 uses an ephemeral KEM");
        let (_, _, pk_eph, _, _) =
            parse_message_1_sized::<ML_KEM_ENCAPS_KEY_LEN>(&message_1).unwrap();
        let (responder, _c_i, _ead_1) = responder.process_message_1(&message_1).unwrap();
        let h_message_1 = responder.state.h_message_1;

        let (responder, message_2) = responder
            .prepare_message_2(CredentialTransfer::ByReference, None, &EadItems::new())
            .unwrap();
        let (ct_eph, _) = parse_message_2_sized::<ML_KEM_CIPHERTEXT_LEN>(&message_2).unwrap();
        let ss_eph = kem_decapsulate(&sk_eph, &ct_eph);

        let (mut initiator, _c_r, _ead_2) = initiator.parse_message_2(&message_2).unwrap();
        let (prk_2e, th_2) = (initiator.state.prk_2e, initiator.state.th_2);
        initiator
            .set_identity(InitiatorIdentity::Pq(i_identity), cred_i.clone())
            .unwrap();
        let initiator = initiator.verify_message_2(Some(cred_r.clone())).unwrap();
        let (prk_3e2m, th_3) = (initiator.state.prk_3e2m, initiator.state.th_3);
        let ProcessedM2MethodSpecifics::Pq { kem_ct_r, .. } = &initiator.state.method_specifics
        else {
            panic!("a post-quantum method");
        };
        let kem_ct_r = *kem_ct_r;

        let (initiator, message_3, _) = initiator
            .prepare_message_3(CredentialTransfer::ByReference, &EadItems::new())
            .unwrap();
        let th_4 = initiator.state.th_4;

        let (responder, _id_cred_i, _ead_3) = responder.parse_message_3(&message_3).unwrap();
        let (responder, _) = responder.verify_message_3(cred_i.clone()).unwrap();
        let (mut responder, message_4) = responder.prepare_message_4(&EadItems::new()).unwrap();
        let kem_ct_i = method
            .requires_message_4()
            .then(|| crate::lake::strip_kem_ct(&message_4).unwrap().0);
        let (mut initiator, _ead_4) = initiator.process_message_4(&message_4).unwrap();

        let (prk_out, prk_exporter) = (initiator.state.prk_out, initiator.state.prk_exporter);
        let mut oscore_secret = [0; 16];
        initiator.lake_exporter(0u8, &[], &mut oscore_secret);
        let mut oscore_salt = [0; 8];
        initiator.lake_exporter(1u8, &[], &mut oscore_salt);
        let mut r_oscore_secret = [0; 16];
        responder.lake_exporter(0u8, &[], &mut r_oscore_secret);
        assert_eq!(
            oscore_secret, r_oscore_secret,
            "the trace must be a real one"
        );

        let _ = writeln!(
            sizes,
            "| §{} | {} | {} | {} | {} | {} |",
            section,
            u8::from(method),
            message_1.len(),
            message_2.len(),
            message_3.len(),
            message_4.len()
        );

        let _ = writeln!(
            body,
            "\n---\n\n## §{} — {}\n\nMETHOD {}. message_4 is {}.\n",
            section,
            summary,
            u8::from(method),
            if method.requires_message_4() {
                "mandatory: PRK_out is not derivable until kem.ct_I arrives"
            } else {
                "optional"
            }
        );

        body.push_str("\n### Long-term keys and credentials\n");
        hex(body, "CRED_I (CCS, kid 0x2b)", cred_i.bytes.as_slice());
        hex(body, "CRED_R (CCS, kid 0x32)", cred_r.bytes.as_slice());

        body.push_str("\n### Ephemeral KEM\n");
        hex(body, "kem.sk_eph (I)", &sk_eph);
        hex(body, "kem.pk_eph (I, sent in message_1)", &pk_eph);
        hex(body, "kem.ct_eph (R, sent in message_2)", &ct_eph);
        hex(body, "ss_eph", &ss_eph);

        if let Some(kem_ct_r) = kem_ct_r.as_ref() {
            body.push_str("\n### Static KEM, Responder\n");
            hex(body, "kem.ct_R (I, sent in message_3)", kem_ct_r);
        }
        if let Some(kem_ct_i) = kem_ct_i.as_ref() {
            body.push_str("\n### Static KEM, Initiator\n");
            hex(body, "kem.ct_I (R, sent in message_4)", kem_ct_i);
        }

        body.push_str("\n### Messages\n");
        hex(body, "message_1", message_1.as_slice());
        hex(body, "message_2", message_2.as_slice());
        hex(body, "message_3", message_3.as_slice());
        hex(body, "message_4", message_4.as_slice());

        body.push_str("\n### Key schedule\n");
        hex(body, "H(message_1)", &h_message_1);
        hex(body, "TH_2", &th_2);
        hex(body, "PRK_2e", &prk_2e);
        hex(body, "TH_3", &th_3);
        hex(body, "PRK_3e2m", &prk_3e2m);
        hex(body, "TH_4", &th_4);
        hex(body, "PRK_out", &prk_out);
        hex(body, "PRK_exporter", &prk_exporter);
        hex(body, "OSCORE Master Secret", &oscore_secret);
        hex(body, "OSCORE Master Salt", &oscore_salt);
    }

    /// The methods that defer `PRK_out` to message_4 must refuse to finish without it: there
    /// would be no output key at all. §3.2 is unaffected and still allows it.
    #[cfg(feature = "pq")]
    #[test]
    fn test_pq_message_4_is_mandatory_when_prk_out_is_deferred() {
        let PqAtMessage3 {
            initiator,
            message_3,
            cred_i,
            responder,
            ..
        } = pq_to_message_3(LAKEMethod::PqKemsigSig);
        let (responder, _id_cred_i, _ead_3) = responder.parse_message_3(&message_3).unwrap();
        let (responder, _) = responder.verify_message_3(cred_i).unwrap();

        assert_eq!(
            initiator
                .completed_without_message_4()
                .map(|_| ())
                .unwrap_err(),
            LAKEError::UnsupportedMethod
        );
        assert_eq!(
            responder
                .completed_without_message_4()
                .map(|_| ())
                .unwrap_err(),
            LAKEError::UnsupportedMethod
        );
    }

    /// ML-KEM's implicit rejection applies to `kem.ct_I` exactly as it does to `kem.ct_R`: a
    /// tampered ciphertext yields an unpredictable `ss_I`, so it is caught by CIPHERTEXT_4's
    /// AEAD tag rather than by decapsulation.
    #[cfg(feature = "pq")]
    #[test]
    fn test_pq_message_4_tampered_kem_ct_i_fails_at_the_aead() {
        let PqAtMessage3 {
            initiator,
            message_3,
            cred_i,
            responder,
            ..
        } = pq_to_message_3(LAKEMethod::PqKemsigSig);
        let (responder, _id_cred_i, _ead_3) = responder.parse_message_3(&message_3).unwrap();
        let (responder, _) = responder.verify_message_3(cred_i).unwrap();
        let (_responder, mut message_4) = responder.prepare_message_4(&EadItems::new()).unwrap();

        // bstr(kem.ct_I) starts at index 3, past its two-byte length header.
        assert_eq!(&message_4.as_slice()[..3], &[0x59, 0x03, 0x00]);
        #[allow(deprecated)]
        {
            message_4.content[3] ^= 0x01;
        }

        assert_eq!(
            initiator
                .process_message_4(&message_4)
                .map(|_| ())
                .unwrap_err(),
            LAKEError::MacVerificationFailed
        );
    }

    /// ML-KEM decapsulation never reports failure -- implicit rejection returns an
    /// unpredictable shared secret instead. So a tampered `kem.ct_R` cannot be caught where it
    /// is read; it surfaces one step later, as an AEAD tag failure on CIPHERTEXT_3.
    #[cfg(feature = "pq")]
    #[test]
    fn test_pq_message_3_tampered_kem_ct_r_fails_at_the_aead() {
        let PqAtMessage3 {
            mut message_3,
            responder,
            ..
        } = pq_to_message_3(LAKEMethod::PqSigKemsig);

        #[allow(deprecated)]
        {
            message_3.content[3] ^= 0x01;
        }

        assert_eq!(
            responder
                .parse_message_3(&message_3)
                .map(|_| ())
                .unwrap_err(),
            LAKEError::MacVerificationFailed
        );
    }

    /// The prefix is length-checked before it is used as a ciphertext: a message_3 whose first
    /// byte string is not an ML-KEM ciphertext is a parsing error, not a decapsulation of
    /// whatever happened to be there.
    #[cfg(feature = "pq")]
    #[test]
    fn test_pq_message_3_rejects_a_wrong_sized_prefix() {
        let PqAtMessage3 { responder, .. } = pq_to_message_3(LAKEMethod::PqSigKemsig);

        let mut message_3 = BufferMessage3::new();
        message_3.extend_from_slice(&[0x58, 0x20]).unwrap();
        message_3.extend_from_slice(&[0u8; 32]).unwrap();
        message_3.extend_from_slice(&[0x48]).unwrap();
        message_3.extend_from_slice(&[0u8; 8]).unwrap();

        assert_eq!(
            responder
                .parse_message_3(&message_3)
                .map(|_| ())
                .unwrap_err(),
            LAKEError::ParsingError
        );
    }

    /// A PQ method cannot run under a classical suite: neither the Initiator nor the Responder
    /// accepts that combination.
    #[cfg(feature = "pq")]
    #[test]
    fn test_pq_method_rejects_classical_suite() {
        let initiator = LakeInitiator::new(
            default_crypto(),
            LAKEMethod::PqSigKemsig,
            LAKESuite::CipherSuite2,
        );
        assert_eq!(
            initiator
                .prepare_message_1(None, &EadItems::new())
                .unwrap_err(),
            LAKEError::UnsupportedCipherSuite
        );

        let initiator = LakeInitiator::new(
            default_crypto(),
            LAKEMethod::PqSigKemsig,
            LAKESuite::PqCipherSuite,
        );
        let (_initiator, message_1) = initiator.prepare_message_1(None, &EadItems::new()).unwrap();
        assert_eq!(&message_1.as_slice()[2..4], &[0x18, 60]);
        let mut on_suite_2 = BufferMessage1::new_from_slice(&message_1.as_slice()[..2]).unwrap();
        on_suite_2.push(LAKESuite::CipherSuite2 as u8).unwrap();
        on_suite_2
            .extend_from_slice(&message_1.as_slice()[4..])
            .unwrap();

        let cred_r = Credential::parse_ccs(CRED_R.try_into().unwrap()).unwrap();
        let responder = LakeResponder::new(
            default_crypto(),
            ResponderIdentity::Pq(PqIdentity::KemSign {
                kem_dk: [0u8; ML_KEM_DECAPS_KEY_LEN],
                dsa_sk: [0u8; ML_DSA_SIGN_KEY_LEN],
            }),
            cred_r,
        );
        assert_eq!(
            responder.process_message_1(&on_suite_2).unwrap_err(),
            LAKEError::UnsupportedCipherSuite
        );
    }

    /// `completed_without_message_4` hands each role its own `Done` type. The Initiator's used
    /// to return `LakeResponderDone` -- both wrap `Completed`, so it compiled, and only an
    /// explicit annotation like the one here catches it.
    ///
    /// It also has to keep working for the methods that derive `PRK_out` at message_3, which
    /// is every classical one and §3.2; only the deferred ones may refuse.
    #[cfg(feature = "test-ead-none")]
    #[test]
    fn test_completed_without_message_4_is_per_role() {
        let cred_i = Credential::parse_ccs(CRED_I.try_into().unwrap()).unwrap();
        let cred_r = Credential::parse_ccs(CRED_R.try_into().unwrap()).unwrap();
        let i: BytesP256ElemLen = I.try_into().unwrap();
        let r: BytesP256ElemLen = R.try_into().unwrap();

        let initiator = LakeInitiator::new(
            default_crypto(),
            LAKEMethod::StatStat,
            LAKESuite::CipherSuite2,
        );
        let responder = LakeResponder::new(
            default_crypto(),
            ResponderIdentity::StatStat { r },
            cred_r.clone(),
        );

        let (initiator, message_1) = initiator.prepare_message_1(None, &EadItems::new()).unwrap();
        let (responder, _c_i, _ead_1) = responder.process_message_1(&message_1).unwrap();
        let (responder, message_2) = responder
            .prepare_message_2(CredentialTransfer::ByReference, None, &EadItems::new())
            .unwrap();
        let (mut initiator, _c_r, _ead_2) = initiator.parse_message_2(&message_2).unwrap();
        initiator
            .set_identity(InitiatorIdentity::StatStat { i }, cred_i.clone())
            .unwrap();
        let initiator = initiator.verify_message_2(Some(cred_r)).unwrap();
        let (initiator, message_3, i_prk_out) = initiator
            .prepare_message_3(CredentialTransfer::ByReference, &EadItems::new())
            .unwrap();
        let (responder, _id_cred_i, _ead_3) = responder.parse_message_3(&message_3).unwrap();
        let (responder, r_prk_out) = responder.verify_message_3(cred_i).unwrap();

        assert_eq!(i_prk_out, r_prk_out);
        assert!(i_prk_out.is_some(), "StatStat derives PRK_out at message_3");

        let mut initiator: LakeInitiatorDone<_> = initiator.completed_without_message_4().unwrap();
        let mut responder: LakeResponderDone<_> = responder.completed_without_message_4().unwrap();

        let mut i_secret = [0; 16];
        initiator.lake_exporter(0u8, &[], &mut i_secret);
        let mut r_secret = [0; 16];
        responder.lake_exporter(0u8, &[], &mut r_secret);
        assert_eq!(i_secret, r_secret);
    }

    /// A classical method cannot run under the PQ suite: neither the Initiator nor the
    /// Responder accepts that combination.
    #[cfg(feature = "pq")]
    #[test]
    fn test_classical_method_rejects_pq_suite() {
        let initiator = LakeInitiator::new(
            default_crypto(),
            LAKEMethod::StatStat,
            LAKESuite::PqCipherSuite,
        );
        assert_eq!(
            initiator
                .prepare_message_1(None, &EadItems::new())
                .unwrap_err(),
            LAKEError::UnsupportedCipherSuite
        );

        let initiator = LakeInitiator::new(
            default_crypto(),
            LAKEMethod::StatStat,
            LAKESuite::CipherSuite2,
        );
        let (_initiator, message_1) = initiator.prepare_message_1(None, &EadItems::new()).unwrap();
        assert_eq!(&message_1.as_slice()[..2], &[0x03, 0x02]);
        let mut on_pq_suite = BufferMessage1::new_from_slice(&[0x03, 0x18, 0x3c]).unwrap();
        on_pq_suite
            .extend_from_slice(&message_1.as_slice()[2..])
            .unwrap();

        let cred_r = Credential::parse_ccs(CRED_R.try_into().unwrap()).unwrap();
        let responder = LakeResponder::new(
            default_crypto(),
            ResponderIdentity::StatStat {
                r: R.try_into().expect("Wrong length of responder private key"),
            },
            cred_r,
        );
        assert_eq!(
            responder.process_message_1(&on_pq_suite).unwrap_err(),
            LAKEError::UnsupportedCipherSuite
        );
    }

    #[test]
    fn test_responder_sigsig_identity_with_statstat_is_missing_identity() {
        let cred_r = Credential::parse_ccs(CRED_R.try_into().unwrap()).unwrap();
        let mut crypto_r = default_crypto();
        let r = crypto::import_signing_key(&mut crypto_r, LAKESuite::CipherSuite2, R).unwrap();

        let initiator = LakeInitiator::new(
            default_crypto(),
            LAKEMethod::StatStat,
            LAKESuite::CipherSuite2,
        );
        let responder = LakeResponder::new(crypto_r, ResponderIdentity::SigSig { r }, cred_r);

        let (_initiator, message_1) = initiator.prepare_message_1(None, &EadItems::new()).unwrap();
        let (responder, _c_i, _ead_1) = responder.process_message_1(&message_1).unwrap();
        let result =
            responder.prepare_message_2(CredentialTransfer::ByReference, None, &EadItems::new());
        assert_eq!(result.err(), Some(LAKEError::MissingIdentity));
    }

    #[test]
    fn test_initiator_sigsig_identity_with_statstat_is_missing_identity() {
        let cred_i = Credential::parse_ccs(CRED_I.try_into().unwrap()).unwrap();
        let cred_r = Credential::parse_ccs(CRED_R.try_into().unwrap()).unwrap();
        let mut crypto_i = default_crypto();
        let i = crypto::import_signing_key(&mut crypto_i, LAKESuite::CipherSuite2, I).unwrap();

        let initiator = LakeInitiator::new(crypto_i, LAKEMethod::StatStat, LAKESuite::CipherSuite2);
        let responder = LakeResponder::new(
            default_crypto(),
            ResponderIdentity::StatStat {
                r: R.try_into().unwrap(),
            },
            cred_r.clone(),
        );

        let (initiator, message_1) = initiator.prepare_message_1(None, &EadItems::new()).unwrap();
        let (responder, _c_i, _ead_1) = responder.process_message_1(&message_1).unwrap();
        let (_responder, message_2) = responder
            .prepare_message_2(CredentialTransfer::ByReference, None, &EadItems::new())
            .unwrap();
        let (mut initiator, _c_r, _ead_2) = initiator.parse_message_2(&message_2).unwrap();
        initiator
            .set_identity(InitiatorIdentity::SigSig { i }, cred_i)
            .unwrap();
        let result = initiator.verify_message_2(Some(cred_r));
        assert_eq!(result.err(), Some(LAKEError::MissingIdentity));
    }

    #[test]
    fn test_identity_debug_hides_keys() {
        let key = [0xab; P256_ELEM_LEN];
        let r_stat = ResponderIdentity::<BytesP256ElemLen>::StatStat { r: key };
        let r_sig = ResponderIdentity::SigSig { r: key };
        let i_stat = InitiatorIdentity::<BytesP256ElemLen>::StatStat { i: key };
        let i_sig = InitiatorIdentity::SigSig { i: key };

        assert_eq!(format!("{r_stat:?}"), "StatStat { .. }");
        assert_eq!(format!("{r_sig:?}"), "SigSig { .. }");
        assert_eq!(format!("{i_stat:?}"), "StatStat { .. }");
        assert_eq!(format!("{i_sig:?}"), "SigSig { .. }");
    }
}

#[cfg(feature = "test-ead-none")]
#[cfg(test)]
mod test_sigsig {
    use super::*;
    use lakers_crypto::default_crypto;
    use test_vectors_common::*;

    type TestCrypto = lakers_crypto::Crypto;

    fn signing_key(crypto: &mut TestCrypto, key: &[u8]) -> SignSecretKeyOf<TestCrypto> {
        crypto::import_signing_key(crypto, LAKESuite::CipherSuite2, key).unwrap()
    }

    fn flip_last_bit(message: &LakeMessageBuffer) -> LakeMessageBuffer {
        let mut bytes = message.as_slice().to_vec();
        *bytes.last_mut().unwrap() ^= 1;
        LakeMessageBuffer::new_from_slice(&bytes).unwrap()
    }

    fn sigsig_parties(
        r_key: &[u8],
    ) -> (
        LakeInitiatorWaitM2<TestCrypto>,
        LakeResponderProcessedM1<TestCrypto>,
        BufferMessage1,
    ) {
        let cred_r = Credential::parse_ccs(CRED_R.try_into().unwrap()).unwrap();
        let mut crypto_r = default_crypto();
        let r = signing_key(&mut crypto_r, r_key);

        let initiator = LakeInitiator::new(
            default_crypto(),
            LAKEMethod::SigSig,
            LAKESuite::CipherSuite2,
        );
        let responder = LakeResponder::new(crypto_r, ResponderIdentity::SigSig { r }, cred_r);

        let (initiator, message_1) = initiator.prepare_message_1(None, &EadItems::new()).unwrap();
        let (responder, _c_i, _ead_1) = responder.process_message_1(&message_1).unwrap();
        (initiator, responder, message_1)
    }

    fn handshake(
        r_key: &[u8],
        i_key: &[u8],
        cred_transfer: CredentialTransfer,
    ) -> Result<(BytesHashLen, BytesHashLen), LAKEError> {
        let cred_i = Credential::parse_ccs(CRED_I.try_into().unwrap()).unwrap();
        let cred_r = Credential::parse_ccs(CRED_R.try_into().unwrap()).unwrap();
        let (initiator, responder, _message_1) = sigsig_parties(r_key);

        let (responder, message_2) =
            responder.prepare_message_2(cred_transfer, None, &EadItems::new())?;

        let (mut initiator, _c_r, _ead_2) = initiator.parse_message_2(&message_2)?;
        let i = signing_key(&mut initiator.crypto, i_key);
        initiator.set_identity(InitiatorIdentity::SigSig { i }, cred_i.clone())?;
        let initiator = initiator.verify_message_2(Some(cred_r))?;
        let (initiator, message_3, i_prk_out) =
            initiator.prepare_message_3(cred_transfer, &EadItems::new())?;

        let (responder, id_cred_i, _ead_3) = responder.parse_message_3(&message_3)?;
        let valid_cred_i = credential_check_or_fetch(Some(cred_i), id_cred_i)?;
        let (responder, r_prk_out) = responder.verify_message_3(valid_cred_i)?;

        let (_responder, message_4) = responder.prepare_message_4(&EadItems::new())?;
        initiator.process_message_4(&message_4)?;

        Ok((
            i_prk_out.ok_or(LAKEError::UnsupportedMethod)?,
            r_prk_out.ok_or(LAKEError::UnsupportedMethod)?,
        ))
    }

    #[test]
    fn test_handshake_sigsig_by_reference() {
        let (i_prk_out, r_prk_out) = handshake(R, I, CredentialTransfer::ByReference).unwrap();
        assert_eq!(i_prk_out, r_prk_out);
    }

    #[test]
    fn test_handshake_sigsig_by_value() {
        let (i_prk_out, r_prk_out) = handshake(R, I, CredentialTransfer::ByValue).unwrap();
        assert_eq!(i_prk_out, r_prk_out);
    }

    #[test]
    fn test_sigsig_signature_2_from_wrong_key_is_rejected() {
        assert_eq!(
            handshake(I, I, CredentialTransfer::ByReference),
            Err(LAKEError::SignatureVerificationFailed)
        );
    }

    #[test]
    fn test_sigsig_signature_3_from_wrong_key_is_rejected() {
        assert_eq!(
            handshake(R, R, CredentialTransfer::ByReference),
            Err(LAKEError::SignatureVerificationFailed)
        );
    }

    #[test]
    fn test_sigsig_tampered_signature_2_is_rejected() {
        let cred_i = Credential::parse_ccs(CRED_I.try_into().unwrap()).unwrap();
        let cred_r = Credential::parse_ccs(CRED_R.try_into().unwrap()).unwrap();
        let (initiator, responder, _message_1) = sigsig_parties(R);
        let (_responder, message_2) = responder
            .prepare_message_2(CredentialTransfer::ByReference, None, &EadItems::new())
            .unwrap();

        let message_2 = flip_last_bit(&message_2);

        let (mut initiator, _c_r, _ead_2) = initiator.parse_message_2(&message_2).unwrap();
        let i = signing_key(&mut initiator.crypto, I);
        initiator
            .set_identity(InitiatorIdentity::SigSig { i }, cred_i)
            .unwrap();
        assert_eq!(
            initiator.verify_message_2(Some(cred_r)).err(),
            Some(LAKEError::SignatureVerificationFailed)
        );
    }

    #[test]
    fn test_sigsig_tampered_message_3_is_rejected() {
        let cred_i = Credential::parse_ccs(CRED_I.try_into().unwrap()).unwrap();
        let cred_r = Credential::parse_ccs(CRED_R.try_into().unwrap()).unwrap();
        let (initiator, responder, _message_1) = sigsig_parties(R);
        let (responder, message_2) = responder
            .prepare_message_2(CredentialTransfer::ByReference, None, &EadItems::new())
            .unwrap();

        let (mut initiator, _c_r, _ead_2) = initiator.parse_message_2(&message_2).unwrap();
        let i = signing_key(&mut initiator.crypto, I);
        initiator
            .set_identity(InitiatorIdentity::SigSig { i }, cred_i)
            .unwrap();
        let initiator = initiator.verify_message_2(Some(cred_r)).unwrap();
        let (_initiator, message_3, _prk_out) = initiator
            .prepare_message_3(CredentialTransfer::ByReference, &EadItems::new())
            .unwrap();

        let message_3 = flip_last_bit(&message_3);

        assert_eq!(
            responder.parse_message_3(&message_3).err(),
            Some(LAKEError::MacVerificationFailed)
        );
    }

    #[test]
    fn test_sigsig_wrong_cred_r_is_rejected() {
        let cred_i = Credential::parse_ccs(CRED_I.try_into().unwrap()).unwrap();
        let (initiator, responder, _message_1) = sigsig_parties(R);
        let (_responder, message_2) = responder
            .prepare_message_2(CredentialTransfer::ByReference, None, &EadItems::new())
            .unwrap();

        let (mut initiator, _c_r, _ead_2) = initiator.parse_message_2(&message_2).unwrap();
        let i = signing_key(&mut initiator.crypto, I);
        initiator
            .set_identity(InitiatorIdentity::SigSig { i }, cred_i.clone())
            .unwrap();
        assert_eq!(
            initiator.verify_message_2(Some(cred_i)).err(),
            Some(LAKEError::UnexpectedCredential)
        );
    }

    #[test]
    fn test_sigsig_wrong_cred_i_is_rejected() {
        let cred_i = Credential::parse_ccs(CRED_I.try_into().unwrap()).unwrap();
        let cred_r = Credential::parse_ccs(CRED_R.try_into().unwrap()).unwrap();
        let (initiator, responder, _message_1) = sigsig_parties(R);
        let (responder, message_2) = responder
            .prepare_message_2(CredentialTransfer::ByReference, None, &EadItems::new())
            .unwrap();

        let (mut initiator, _c_r, _ead_2) = initiator.parse_message_2(&message_2).unwrap();
        let i = signing_key(&mut initiator.crypto, I);
        initiator
            .set_identity(InitiatorIdentity::SigSig { i }, cred_i)
            .unwrap();
        let initiator = initiator.verify_message_2(Some(cred_r.clone())).unwrap();
        let (_initiator, message_3, _prk_out) = initiator
            .prepare_message_3(CredentialTransfer::ByReference, &EadItems::new())
            .unwrap();

        let (responder, _id_cred_i, _ead_3) = responder.parse_message_3(&message_3).unwrap();
        assert_eq!(
            responder.verify_message_3(cred_r).err(),
            Some(LAKEError::SignatureVerificationFailed)
        );
    }

    #[test]
    fn test_sigsig_method_with_statstat_responder_identity_is_missing_identity() {
        let cred_r = Credential::parse_ccs(CRED_R.try_into().unwrap()).unwrap();
        let initiator = LakeInitiator::new(
            default_crypto(),
            LAKEMethod::SigSig,
            LAKESuite::CipherSuite2,
        );
        let responder = LakeResponder::new(
            default_crypto(),
            ResponderIdentity::StatStat {
                r: R.try_into().unwrap(),
            },
            cred_r,
        );

        let (_initiator, message_1) = initiator.prepare_message_1(None, &EadItems::new()).unwrap();
        let (responder, _c_i, _ead_1) = responder.process_message_1(&message_1).unwrap();
        assert_eq!(
            responder
                .prepare_message_2(CredentialTransfer::ByReference, None, &EadItems::new())
                .err(),
            Some(LAKEError::MissingIdentity)
        );
    }

    #[test]
    fn test_sigsig_method_with_statstat_initiator_identity_is_missing_identity() {
        let cred_i = Credential::parse_ccs(CRED_I.try_into().unwrap()).unwrap();
        let cred_r = Credential::parse_ccs(CRED_R.try_into().unwrap()).unwrap();
        let (initiator, responder, _message_1) = sigsig_parties(R);
        let (_responder, message_2) = responder
            .prepare_message_2(CredentialTransfer::ByReference, None, &EadItems::new())
            .unwrap();

        let (mut initiator, _c_r, _ead_2) = initiator.parse_message_2(&message_2).unwrap();
        initiator
            .set_identity(
                InitiatorIdentity::StatStat {
                    i: I.try_into().unwrap(),
                },
                cred_i,
            )
            .unwrap();
        assert_eq!(
            initiator.verify_message_2(Some(cred_r)).err(),
            Some(LAKEError::MissingIdentity)
        );
    }
}

#[cfg(feature = "test-ead-authz")]
#[cfg(test)]
mod test_authz {
    use super::*;
    use hexlit::hex;
    use lakers_crypto::default_crypto;
    use lakers_ead_authz::*;
    use test_vectors_common::*;

    // U
    const ID_U_TV: &[u8] = &hex!("a104412b");

    // V -- nothing to do, will reuse CRED_R from above to act as CRED_V

    // W
    pub const W_TV: &[u8] =
        &hex!("4E5E15AB35008C15B89E91F9F329164D4AACD53D9923672CE0019F9ACD98573F");
    const G_W_TV: &[u8] = &hex!("FFA4F102134029B3B156890B88C9D9619501196574174DCB68A07DB0588E4D41");
    const LOC_W_TV: &[u8] = &hex!("636F61703A2F2F656E726F6C6C6D656E742E736572766572");

    // TODO: have a setup_test function that prepares the common objects for the ead tests
    #[test]
    fn test_handshake_authz() {
        let cred_i = Credential::parse_ccs(CRED_I.try_into().unwrap()).unwrap();
        let cred_r = Credential::parse_ccs(CRED_R.try_into().unwrap()).unwrap();

        let mock_fetch_cred_i = |id_cred_i: IdCred| -> Result<Credential, LAKEError> {
            if id_cred_i.as_full_value() == cred_i.by_kid()?.as_full_value() {
                Ok(cred_i.clone())
            } else {
                Err(LAKEError::UnexpectedCredential)
            }
        };

        // ==== initialize lake ====
        let mut initiator = LakeInitiator::new(
            default_crypto(),
            LAKEMethod::StatStat,
            LAKESuite::CipherSuite2,
        );
        let responder = LakeResponder::new(
            default_crypto(),
            ResponderIdentity::StatStat {
                r: R.try_into().expect("Wrong length of responder private key"),
            },
            cred_r.clone(),
        );

        // ==== initialize ead-authz ====
        let device = ZeroTouchDevice::new(
            ID_U_TV.try_into().unwrap(),
            G_W_TV.try_into().unwrap(),
            LOC_W_TV.try_into().unwrap(),
        );
        let authenticator = ZeroTouchAuthenticator::default();

        let single_byte_kid = cred_i.kid.as_ref().unwrap()[0]; // FIXME: add longer kid support in ACL
        let acl = LakeMessageBuffer::new_from_array(&[single_byte_kid]);
        let server = ZeroTouchServer::new(
            W_TV.try_into().unwrap(),
            CRED_R.try_into().unwrap(),
            Some(acl),
        );

        // ==== begin lake with ead-authz ====

        let (mut device, ead_item) = device.prepare_ead_1(
            &mut default_crypto(),
            initiator.compute_ephemeral_secret(&device.g_w),
            initiator.selected_cipher_suite(),
        );
        let mut ead_1 = EadItems::new();
        ead_1.try_push(ead_item).unwrap();
        let (initiator, message_1) = initiator.prepare_message_1(None, &ead_1).unwrap();
        device.set_h_message_1(initiator.state.h_message_1.clone());

        let (responder, _c_i, ead_1) = responder.process_message_1(&message_1).unwrap();
        let ead_2 = if let Some(ead_item) = ead_1.iter().next() {
            let (authenticator, _loc_w, voucher_request) =
                authenticator.process_ead_1(&ead_item, &message_1).unwrap();

            // the line below mocks a request to the server: let voucher_response = auth_client.post(loc_w, voucher_request)?
            let voucher_response = server
                .handle_voucher_request(&mut default_crypto(), &voucher_request)
                .unwrap();

            let res = authenticator.prepare_ead_2(&voucher_response);
            assert!(res.is_ok());
            let mut eads_2 = EadItems::new();
            eads_2
                .try_push(authenticator.prepare_ead_2(&voucher_response).unwrap())
                .unwrap();

            eads_2
        } else {
            EadItems::new()
        };
        let (responder, message_2) = responder
            .prepare_message_2(CredentialTransfer::ByValue, None, &ead_2)
            .unwrap();

        let (mut initiator, _c_r, ead_2) = initiator.parse_message_2(&message_2).unwrap();
        let result =
            device.process_ead_2(&mut default_crypto(), ead_2.iter().next().unwrap(), CRED_R);
        assert!(result.is_ok());
        initiator
            .set_identity(
                InitiatorIdentity::StatStat {
                    i: I.try_into().expect("Wrong length of initiator private key"),
                },
                cred_i.clone(),
            )
            .unwrap();
        let initiator = initiator.verify_message_2(None).unwrap();

        let (initiator, message_3, i_prk_out) = initiator
            .prepare_message_3(CredentialTransfer::ByReference, &EadItems::new())
            .unwrap();
        let _initiator = initiator.completed_without_message_4();
        let (responder, id_cred_i, _ead_3) = responder.parse_message_3(&message_3).unwrap();
        let valid_cred_i = if id_cred_i.reference_only().unwrap() {
            mock_fetch_cred_i(id_cred_i).unwrap()
        } else {
            id_cred_i.get_ccs().unwrap()
        };
        let (responder, r_prk_out) = responder.verify_message_3(valid_cred_i).unwrap();

        let mut _responder = responder.completed_without_message_4();
        // check that prk_out is equal at initiator and responder side
        assert_eq!(i_prk_out, r_prk_out);
    }
}
