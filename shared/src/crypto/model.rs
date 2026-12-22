//! What hax sees instead of `cal.rs`, because Aeneas can't translate embedded-cal's traits
//!
//! The signatures must match those of `cal.rs`. The bodies are modelled in Lean, in
//! `proofs/lean/LakersShared/Assumptions/FunsExternal.lean`.

use crate::{
    BytesCcmIvLen, BytesCcmKeyLen, BytesHashLen, BytesP256ElemLen, LAKEError, LAKESuite, LakeBuffer,
};

pub trait Cal {
    type SignKey;
}
pub trait TryCryptoRng {}

pub type SignSecretKeyOf<C> = <C as Cal>::SignKey;

#[hax_lib::opaque]
pub fn sha256_digest<C: Cal>(_crypto: &mut C, _message: &[u8]) -> BytesHashLen {
    unimplemented!()
}

pub struct Sha256<'a, C: Cal> {
    crypto: &'a mut C,
}

impl<'a, C: Cal> Sha256<'a, C> {
    pub fn new(crypto: &'a mut C) -> Self {
        Self { crypto }
    }

    pub fn update(&mut self, data: &[u8]) {
        sha256_absorb(self.crypto, data)
    }

    pub fn finalize(self) -> BytesHashLen {
        sha256_squeeze(self.crypto)
    }
}

#[hax_lib::opaque]
fn sha256_absorb<C: Cal>(_crypto: &mut C, _data: &[u8]) {
    unimplemented!()
}

#[hax_lib::opaque]
fn sha256_squeeze<C: Cal>(_crypto: &mut C) -> BytesHashLen {
    unimplemented!()
}

#[hax_lib::opaque]
pub fn hkdf_expand<C: Cal>(_crypto: &mut C, _prk: &BytesHashLen, _info: &[u8], _result: &mut [u8]) {
    unimplemented!()
}

#[hax_lib::opaque]
pub fn hkdf_extract<C: Cal>(_crypto: &mut C, _salt: &BytesHashLen, _ikm: &[u8]) -> BytesHashLen {
    unimplemented!()
}

#[hax_lib::opaque]
pub fn aes_ccm_encrypt<C: Cal, const N: usize>(
    _crypto: &mut C,
    _key: &BytesCcmKeyLen,
    _iv: &BytesCcmIvLen,
    _ad: &[u8],
    _plaintext: &[u8],
) -> Result<LakeBuffer<N>, LAKEError> {
    unimplemented!()
}

#[hax_lib::opaque]
pub fn aes_ccm_decrypt<C: Cal, const N: usize>(
    _crypto: &mut C,
    _key: &BytesCcmKeyLen,
    _iv: &BytesCcmIvLen,
    _ad: &[u8],
    _ciphertext: &[u8],
) -> Result<LakeBuffer<N>, LAKEError> {
    unimplemented!()
}

#[hax_lib::opaque]
pub fn p256_ecdh<C: Cal>(
    _crypto: &mut C,
    _private_key: &BytesP256ElemLen,
    _public_key: &BytesP256ElemLen,
) -> Result<BytesP256ElemLen, LAKEError> {
    unimplemented!()
}

#[hax_lib::opaque]
pub fn p256_generate_key_pair<C: Cal>(_crypto: &mut C) -> (BytesP256ElemLen, BytesP256ElemLen) {
    unimplemented!()
}

#[hax_lib::opaque]
pub fn import_signing_key<C: Cal>(
    _crypto: &mut C,
    _suite: LAKESuite,
    _private_key: &[u8],
) -> Result<SignSecretKeyOf<C>, LAKEError> {
    unimplemented!()
}

#[hax_lib::opaque]
pub fn sign<C: Cal, const N: usize>(
    _crypto: &mut C,
    _private_key: &SignSecretKeyOf<C>,
    _message: &[u8],
) -> Result<LakeBuffer<N>, LAKEError> {
    unimplemented!()
}

#[hax_lib::opaque]
pub fn verify_signature<C: Cal>(
    _crypto: &mut C,
    _suite: LAKESuite,
    _public_key: &[u8],
    _message: &[u8],
    _signature: &[u8],
) -> Result<(), LAKEError> {
    unimplemented!()
}

#[hax_lib::opaque]
pub fn get_random_byte<R: TryCryptoRng>(_crypto: &mut R) -> u8 {
    unimplemented!()
}
