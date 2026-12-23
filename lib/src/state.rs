use lakers_shared::crypto::{Cal, SignSecretKeyOf};
use lakers_shared::*;

#[derive(Clone, Debug)]
#[repr(C)]
pub struct InitiatorStart {
    pub(crate) suites_i: BufferSuites,
    pub method: LAKEMethod,
    pub x: BytesP256ElemLen,   // ephemeral private key of myself
    pub g_x: BytesP256ElemLen, // ephemeral public key of myself
}

#[cfg(hax)]
#[hax_lib::attributes]
impl InitiatorStart {
    #[hax_lib::ensures(|_| true)]
    pub fn invariant(&self) -> bool {
        self.suites_i.invariant() && self.suites_i.len() > 0
    }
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

#[cfg(hax)]
#[hax_lib::attributes]
impl ProcessingM1 {
    #[hax_lib::ensures(|_| true)]
    pub fn invariant(&self) -> bool {
        self.c_i.invariant()
    }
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

#[cfg(hax)]
#[hax_lib::attributes]
impl WaitM3MethodSpecifics {
    #[hax_lib::ensures(|_| true)]
    pub fn invariant(&self) -> bool {
        match self {
            WaitM3MethodSpecifics::StatStat {} => true,
            WaitM3MethodSpecifics::SigSig {} => true,
            WaitM3MethodSpecifics::Psk { cred_r } => cred_r.invariant(),
        }
    }
}
#[derive(Debug)]
pub struct WaitM3 {
    pub method_specifics: WaitM3MethodSpecifics,
    pub y: BytesP256ElemLen, // ephemeral private key of the responder
    pub prk_3e2m: BytesHashLen,
    pub th_3: BytesHashLen,
}

#[cfg(hax)]
#[hax_lib::attributes]
impl WaitM3 {
    #[hax_lib::ensures(|_| true)]
    pub fn invariant(&self) -> bool {
        self.method_specifics.invariant()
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

#[cfg(hax)]
#[hax_lib::attributes]
impl ProcessingM2MethodSpecifics {
    #[hax_lib::ensures(|_| true)]
    pub fn invariant(&self) -> bool {
        match self {
            ProcessingM2MethodSpecifics::StatStat { id_cred_r, .. } => id_cred_r.invariant(),
            ProcessingM2MethodSpecifics::SigSig {
                signature_2,
                id_cred_r,
            } => signature_2.invariant() && id_cred_r.invariant(),
            ProcessingM2MethodSpecifics::Psk {} => true,
        }
    }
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

#[cfg(hax)]
#[hax_lib::attributes]
impl ProcessingM2 {
    #[hax_lib::ensures(|_| true)]
    pub fn invariant(&self) -> bool {
        self.method_specifics.invariant()
            && self.plaintext_2.invariant()
            && self.c_r.invariant()
            && self.ead_2.invariant()
    }
}

#[derive(Debug)]
pub enum ParsedMessage2Details {
    StatStat { id_cred_r: IdCred },
    SigSig { id_cred_r: IdCred },
    Psk {},
}

#[cfg(hax)]
#[hax_lib::attributes]
impl ParsedMessage2Details {
    #[hax_lib::ensures(|_| true)]
    pub fn invariant(&self) -> bool {
        match self {
            ParsedMessage2Details::StatStat { id_cred_r } => id_cred_r.invariant(),
            ParsedMessage2Details::SigSig { id_cred_r } => id_cred_r.invariant(),
            ParsedMessage2Details::Psk {} => true,
        }
    }
}

#[repr(C)]
pub enum ProcessedM2MethodSpecifics<Crypto: Cal> {
    StatStat {},
    SigSig { i: SignSecretKeyOf<Crypto> },
    Psk { cred_r: Credential },
}

#[cfg(hax)]
#[hax_lib::attributes]
impl<Crypto: Cal> ProcessedM2MethodSpecifics<Crypto> {
    #[hax_lib::ensures(|_| true)]
    pub fn invariant(&self) -> bool {
        match self {
            ProcessedM2MethodSpecifics::StatStat {} => true,
            ProcessedM2MethodSpecifics::SigSig { .. } => true,
            ProcessedM2MethodSpecifics::Psk { cred_r } => cred_r.invariant(),
        }
    }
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

#[cfg(hax)]
#[hax_lib::attributes]
impl<Crypto: Cal> ProcessedM2<Crypto> {
    #[hax_lib::ensures(|_| true)]
    pub fn invariant(&self) -> bool {
        self.method_specifics.invariant()
    }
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
/// The Responder knows the identifier of the PSK, but doesn't have the PSK yet.
///
/// Only used by the PSK method.
#[derive(Debug)]
pub struct ParsedM3Psk {
    pub y: BytesP256ElemLen, // ephemeral private key of the responder
    pub prk_3e2m: BytesHashLen,
    pub th_3: BytesHashLen,
    pub cred_r: Credential,
    pub id_cred_psk: IdCred,
    pub ciphertext_3b: BufferCiphertext3,
}

#[cfg(hax)]
#[hax_lib::attributes]
impl ParsedM3Psk {
    #[hax_lib::ensures(|_| true)]
    pub fn invariant(&self) -> bool {
        self.cred_r.invariant() && self.id_cred_psk.invariant() && self.ciphertext_3b.invariant()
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

#[cfg(hax)]
#[hax_lib::attributes]
impl ProcessingM3MethodSpecifics {
    #[hax_lib::ensures(|_| true)]
    pub fn invariant(&self) -> bool {
        match self {
            ProcessingM3MethodSpecifics::StatStat { id_cred_i, .. } => id_cred_i.invariant(),
            ProcessingM3MethodSpecifics::SigSig {
                signature_3,
                id_cred_i,
            } => signature_3.invariant() && id_cred_i.invariant(),
            ProcessingM3MethodSpecifics::Psk {
                id_cred_psk,
                cred_r,
            } => id_cred_psk.invariant() && cred_r.invariant(),
        }
    }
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

#[cfg(hax)]
#[hax_lib::attributes]
impl ProcessingM3 {
    #[hax_lib::ensures(|_| true)]
    pub fn invariant(&self) -> bool {
        self.method_specifics.invariant() && self.plaintext_3.invariant() && self.ead_3.invariant()
    }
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
