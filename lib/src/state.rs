use lakers_shared::crypto::{Cal, SignSecretKeyOf};
use lakers_shared::*;

#[derive(Debug)]
#[repr(C)]
pub struct InitiatorStart {
    pub suites_i: BufferSuites,
    pub method: LAKEMethod,
    pub x: BytesP256ElemLen,   // ephemeral private key of myself
    pub g_x: BytesP256ElemLen, // ephemeral public key of myself
}

#[derive(Debug)]
pub struct ResponderStart {
    pub y: BytesP256ElemLen,   // ephemeral private key of myself
    pub g_y: BytesP256ElemLen, // ephemeral public key of myself
}

#[derive(Debug)]
pub struct ProcessingM1 {
    pub method: LAKEMethod,
    pub y: BytesP256ElemLen,
    pub g_y: BytesP256ElemLen,
    pub c_i: ConnId,
    pub g_x: BytesP256ElemLen, // ephemeral public key of the initiator
    pub h_message_1: BytesHashLen,
}

#[derive(Clone, Debug)]
#[repr(C)]
pub struct WaitM2 {
    pub method: LAKEMethod,
    pub x: BytesP256ElemLen, // ephemeral private key of the initiator
    pub h_message_1: BytesHashLen,
}
#[derive(Debug)]
pub enum WaitM3MethodSpecifics {
    StatStat {},
    SigSig {},
    Psk { cred_r: Credential },
}
#[derive(Debug)]
pub struct WaitM3 {
    pub method_specifics: WaitM3MethodSpecifics,
    pub y: BytesP256ElemLen, // ephemeral private key of the responder
    pub prk_3e2m: BytesHashLen,
    pub th_3: BytesHashLen,
}

/// Method-specific details required to prepare LAKE message_2.
pub enum PrepareMessage2Details<'a, Crypto: Cal> {
    StatStat {
        r: &'a BytesP256ElemLen,
        cred_transfer: CredentialTransfer,
    },
    SigSig {
        r: &'a SignSecretKeyOf<Crypto>,
        cred_transfer: CredentialTransfer,
    },
    Psk,
}

// Can't be derived: #[derive] would require `Crypto: Clone`/`Crypto: Copy`, although the variants
// only hold references and are always `Copy`.
// Replace with a derive once minimal derives land.
impl<Crypto: Cal> Clone for PrepareMessage2Details<'_, Crypto> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<Crypto: Cal> Copy for PrepareMessage2Details<'_, Crypto> {}

// Hand-written so that the private key `r` is not printed.
#[cfg(not(hax))]
impl<Crypto: Cal> core::fmt::Debug for PrepareMessage2Details<'_, Crypto> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::StatStat { cred_transfer, .. } => f
                .debug_struct("StatStat")
                .field("cred_transfer", cred_transfer)
                .finish_non_exhaustive(),
            Self::SigSig { cred_transfer, .. } => f
                .debug_struct("SigSig")
                .field("cred_transfer", cred_transfer)
                .finish_non_exhaustive(),
            Self::Psk => f.write_str("Psk"),
        }
    }
}

#[derive(Debug)]
#[repr(C)]
pub enum ProcessingM2MethodSpecifics {
    StatStat {
        mac_2: BytesMac2,
        id_cred_r: IdCred,
    },
    SigSig {
        signature_2: BufferSignature,
        id_cred_r: IdCred,
    },
    Psk {},
}
#[derive(Debug)]
#[repr(C)]
pub struct ProcessingM2 {
    pub method_specifics: ProcessingM2MethodSpecifics,
    pub prk_2e: BytesHashLen,
    pub th_2: BytesHashLen,
    pub x: BytesP256ElemLen,
    pub g_y: BytesP256ElemLen,
    pub plaintext_2: BufferPlaintext2,
    pub c_r: ConnId,
    pub ead_2: EadItems,
}

#[derive(Debug)]
pub enum ParsedMessage2Details {
    StatStat { id_cred_r: IdCred },
    SigSig { id_cred_r: IdCred },
    Psk {},
}

#[repr(C)]
pub enum ProcessedM2MethodSpecifics<Crypto: Cal> {
    StatStat {},
    SigSig { i: SignSecretKeyOf<Crypto> },
    Psk { cred_r: Credential },
}

// Hand-written so that the private key `i` is not printed.
#[cfg(not(hax))]
impl<Crypto: Cal> core::fmt::Debug for ProcessedM2MethodSpecifics<Crypto> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::StatStat {} => f.debug_struct("StatStat").finish(),
            Self::SigSig { .. } => f.debug_struct("SigSig").finish_non_exhaustive(),
            Self::Psk { cred_r } => f.debug_struct("Psk").field("cred_r", cred_r).finish(),
        }
    }
}

#[repr(C)]
pub struct ProcessedM2<Crypto: Cal> {
    pub method_specifics: ProcessedM2MethodSpecifics<Crypto>,
    pub prk_3e2m: BytesHashLen,
    pub prk_4e3m: BytesHashLen,
    pub th_3: BytesHashLen,
}

// Can't be derived: #[derive] would require `Crypto: Debug`, although `ProcessedM2MethodSpecifics<Crypto>`
// is `Debug` for any `Crypto`. Replace with a derive once minimal derives land.
#[cfg(not(hax))]
impl<Crypto: Cal> core::fmt::Debug for ProcessedM2<Crypto> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ProcessedM2")
            .field("method_specifics", &self.method_specifics)
            .field("prk_3e2m", &self.prk_3e2m)
            .field("prk_4e3m", &self.prk_4e3m)
            .field("th_3", &self.th_3)
            .finish()
    }
}
#[derive(Debug)]
pub enum ProcessingM3MethodSpecifics {
    StatStat {
        mac_3: BytesMac3,
        id_cred_i: IdCred,
    },
    SigSig {
        signature_3: BufferSignature,
        id_cred_i: IdCred,
    },
    Psk {
        id_cred_psk: IdCred,
        cred_r: Credential,
    },
}
#[derive(Debug)]
pub struct ProcessingM3 {
    pub method_specifics: ProcessingM3MethodSpecifics,
    pub y: BytesP256ElemLen, // ephemeral private key of the responder
    pub prk_3e2m: BytesHashLen,
    pub th_3: BytesHashLen,
    pub plaintext_3: BufferPlaintext3,
    pub ead_3: EadItems,
}

#[derive(Debug)]
pub struct ProcessedM3 {
    pub prk_4e3m: BytesHashLen,
    pub th_4: BytesHashLen,
    pub prk_out: BytesHashLen,
    pub prk_exporter: BytesHashLen,
}

#[derive(Debug)]
#[repr(C)]
pub struct WaitM4 {
    pub prk_4e3m: BytesHashLen,
    pub th_4: BytesHashLen,
    pub prk_out: BytesHashLen,
    pub prk_exporter: BytesHashLen,
}

#[derive(Debug)]
#[repr(C)]
pub struct Completed {
    pub prk_out: BytesHashLen,
    pub prk_exporter: BytesHashLen,
}
