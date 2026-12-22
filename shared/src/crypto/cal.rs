//! The cryptographic operations of LAKE, as performed by a [`Cal`]

#![deny(
    clippy::expect_used,
    clippy::indexing_slicing,
    clippy::panic,
    clippy::unwrap_used
)]

pub use embedded_cal::accessor::SignSecretKeyOf;
use embedded_cal::accessor::{
    AeadAlgorithmOf, DhAlgorithmOf, DhSecretKeyOf, HashAlgorithmOf, HashProviderOf, HashStateOf,
    HmacAlgorithmOf, SignAlgorithmOf, SignProviderOf,
};
pub use embedded_cal::Cal;
use embedded_cal::{
    AeadAlgorithm, AeadProvider, DhAlgorithm, DhProvider, HashAlgorithm, HashProvider,
    HkdfProvider, HmacAlgorithm, SignAlgorithm, SignProvider,
};
pub use rand_core::TryCryptoRng;

use crate::{
    BytesCcmIvLen, BytesCcmKeyLen, BytesHashLen, BytesP256ElemLen, LAKEError, LAKESuite,
    LakeBuffer, AES_CCM_TAG_LEN, P256_ELEM_LEN,
};

/// P-256 identifier from the IANA COSE Elliptic Curves registry
/// <https://www.iana.org/assignments/cose/cose.xhtml#elliptic-curves>
const COSE_CRV_P256: i128 = 1;

/// ES256 identifier from the IANA COSE Algorithms registry
/// <https://www.iana.org/assignments/cose/cose.xhtml#algorithms>
const COSE_ALG_ES256: i128 = -7;

/// Calculates a SHA-256 hash from a slice.
///
/// Use [`Sha256`] when the message is not already available in a single slice.
#[hax_lib::exclude]
pub fn sha256_digest(crypto: &mut impl Cal, message: &[u8]) -> BytesHashLen {
    let mut hash = Sha256::new(crypto);
    hash.update(message);
    hash.finalize()
}

/// A SHA-256 hash calculation that is fed incrementally.
#[hax_lib::exclude]
pub struct Sha256<'a, C: Cal> {
    hash: &'a mut HashProviderOf<C>,
    state: HashStateOf<C>,
}

#[hax_lib::exclude]
impl<'a, C: Cal> Sha256<'a, C> {
    #[expect(clippy::expect_used, reason = "a `Cal` has to support cipher suite 2")]
    pub fn new(crypto: &'a mut C) -> Self {
        let alg = HashAlgorithmOf::<C>::from_ni_id(1).expect("cal must support sha-256");
        let hash = crypto.hash();
        let state = hash.init(alg);
        Self { hash, state }
    }

    pub fn update(&mut self, data: &[u8]) {
        self.hash.update(&mut self.state, data);
    }

    #[expect(clippy::expect_used, reason = "the algorithm fixes the length")]
    pub fn finalize(self) -> BytesHashLen {
        self.hash
            .finalize(self.state)
            .as_ref()
            .try_into()
            .expect("sha-256 output is exactly 32 bytes")
    }
}

#[hax_lib::exclude]
#[expect(clippy::expect_used, reason = "a `Cal` has to support cipher suite 2")]
fn hmac_sha256_algorithm<C: Cal>() -> HmacAlgorithmOf<C> {
    HmacAlgorithmOf::<C>::from_cose_number(5).expect("cal must support hmac-sha-256")
}

/// Fills `result` with key material derived from `prk` and `info`.
///
/// # Panics
///
/// … if `result` is longer than 255 * [`SHA256_DIGEST_LEN`](crate::SHA256_DIGEST_LEN) bytes, the
/// most that HKDF can produce.
#[hax_lib::exclude]
#[expect(clippy::expect_used, reason = "documented as a panic")]
pub fn hkdf_expand<C: Cal>(crypto: &mut C, prk: &BytesHashLen, info: &[u8], result: &mut [u8]) {
    crypto
        .hmac()
        .hkdf_expand(hmac_sha256_algorithm::<C>(), prk, info, result)
        .expect("output length fits within 255 * hashlen");
}

#[hax_lib::exclude]
#[expect(
    clippy::expect_used,
    reason = "the salt is present, and the algorithm fixes the length"
)]
pub fn hkdf_extract<C: Cal>(crypto: &mut C, salt: &BytesHashLen, ikm: &[u8]) -> BytesHashLen {
    crypto
        .hmac()
        .hkdf_extract(hmac_sha256_algorithm::<C>(), Some(salt), ikm)
        .expect("hkdf-extract over a present salt is infallible")
        .as_ref()
        .try_into()
        .expect("hmac-sha-256 output is exactly 32 bytes")
}

#[hax_lib::exclude]
#[expect(clippy::expect_used, reason = "a `Cal` has to support cipher suite 2")]
fn aes_ccm_16_64_128_algorithm<C: Cal>() -> AeadAlgorithmOf<C> {
    AeadAlgorithmOf::<C>::from_cose_number(10).expect("cal must support aes-ccm-16-64-128")
}

/// Encrypts `plaintext` with AES-CCM-16-64-128, and returns it followed by the authentication tag.
///
/// Returns [`LAKEError::EncodingError`] if `plaintext` and the [`AES_CCM_TAG_LEN`] byte tag do not
/// fit the output buffer `N`.
///
/// # Panics
///
/// … if the [`Cal`] does not support inputs of that length. It has to support `ad` up to
/// [`MAX_BUFFER_LEN`](crate::MAX_BUFFER_LEN) and `plaintext` up to
/// [`MAX_MESSAGE_SIZE_LEN`](crate::MAX_MESSAGE_SIZE_LEN) bytes.
#[hax_lib::exclude]
pub fn aes_ccm_encrypt<C: Cal, const N: usize>(
    crypto: &mut C,
    key: &BytesCcmKeyLen,
    iv: &BytesCcmIvLen,
    ad: &[u8],
    plaintext: &[u8],
) -> Result<LakeBuffer<N>, LAKEError> {
    let mut outbuffer =
        LakeBuffer::<N>::new_from_slice(plaintext).map_err(|_| LAKEError::EncodingError)?;
    let aead = crypto.aead();
    let key = aead.load_from_keydata(aes_ccm_16_64_128_algorithm::<C>(), key);

    #[allow(
        deprecated,
        reason = "LakeBuffer has no non-deprecated mutable-slice accessor"
    )]
    let tag = aead.encrypt_in_place(&key, iv, &mut outbuffer.content[..plaintext.len()], ad);
    outbuffer
        .extend_from_slice(tag.as_ref())
        .map_err(|_| LAKEError::EncodingError)?;
    Ok(outbuffer)
}

/// Decrypts `ciphertext`, which carries the trailing [`AES_CCM_TAG_LEN`] byte authentication tag,
/// with AES-CCM-16-64-128, and verifies that tag.
///
/// Returns an error if `ciphertext` is shorter than the tag, or if the plaintext exceeds the
/// output buffer `N`.
///
/// # Panics
///
/// … if the [`Cal`] does not support inputs of that length. It has to support `ad` up to
/// [`MAX_BUFFER_LEN`](crate::MAX_BUFFER_LEN) and `ciphertext` up to
/// [`MAX_MESSAGE_SIZE_LEN`](crate::MAX_MESSAGE_SIZE_LEN) bytes.
#[hax_lib::exclude]
pub fn aes_ccm_decrypt<C: Cal, const N: usize>(
    crypto: &mut C,
    key: &BytesCcmKeyLen,
    iv: &BytesCcmIvLen,
    ad: &[u8],
    ciphertext: &[u8],
) -> Result<LakeBuffer<N>, LAKEError> {
    let plaintext_len = ciphertext
        .len()
        .checked_sub(AES_CCM_TAG_LEN)
        .ok_or(LAKEError::ParsingError)?;
    let (plaintext, tag) = ciphertext.split_at(plaintext_len);
    let mut buffer =
        LakeBuffer::<N>::new_from_slice(plaintext).map_err(|_| LAKEError::ParsingError)?;
    let aead = crypto.aead();
    let key = aead.load_from_keydata(aes_ccm_16_64_128_algorithm::<C>(), key);

    #[allow(
        deprecated,
        reason = "LakeBuffer has no non-deprecated mutable-slice accessor"
    )]
    aead.decrypt_in_place(&key, iv, &mut buffer.content[..plaintext_len], tag, ad)
        .map_err(|_| LAKEError::MacVerificationFailed)?;
    Ok(buffer)
}

#[hax_lib::exclude]
#[expect(clippy::expect_used, reason = "a `Cal` has to support cipher suite 2")]
fn p256_algorithm<C: Cal>() -> DhAlgorithmOf<C> {
    DhAlgorithmOf::<C>::from_cose_ecdh(COSE_CRV_P256).expect("cal must support ecdh p-256")
}

/// Computes the ECDH shared secret of `private_key` and `public_key`, the x coordinate of a P-256
/// public key.
///
/// Returns [`LAKEError::ParsingError`] if no point of the curve has that x coordinate: the key
/// usually comes from the peer, so that is not a programming error. The same error is returned if
/// `private_key` is not a valid P-256 scalar.
#[hax_lib::exclude]
#[expect(
    clippy::expect_used,
    reason = "both keys are imported for p-256, and the algorithm fixes the length"
)]
pub fn p256_ecdh<C: Cal>(
    crypto: &mut C,
    private_key: &BytesP256ElemLen,
    public_key: &BytesP256ElemLen,
) -> Result<BytesP256ElemLen, LAKEError> {
    let dh = crypto.dh();
    let secret: DhSecretKeyOf<C> = dh
        .import_secretkey_bytes(p256_algorithm::<C>(), private_key)
        .map_err(|_| LAKEError::ParsingError)?
        .into();
    let public = dh
        .import_publickey_bytes(p256_algorithm::<C>(), public_key)
        .map_err(|_| LAKEError::ParsingError)?;
    let shared = dh
        .shared_secret(&secret, &public)
        .expect("both keys are for p-256");
    let secret_bytes = dh
        .raw_secret_bytes(&shared)
        .as_ref()
        .try_into()
        .expect("p-256 shared secret is exactly 32 bytes");
    Ok(secret_bytes)
}

/// Generates a P-256 key pair, and returns the private key and the x coordinate of the public key.
#[hax_lib::exclude]
#[expect(clippy::expect_used, reason = "the algorithm fixes the length")]
pub fn p256_generate_key_pair<C: Cal>(crypto: &mut C) -> (BytesP256ElemLen, BytesP256ElemLen) {
    let dh = crypto.dh();
    let visible_secret = dh.generate_visible(p256_algorithm::<C>());
    let private_key = dh
        .export_secretkey_bytes(&visible_secret)
        .as_ref()
        .try_into()
        .expect("p-256 scalar is exactly 32 bytes");
    let secret: DhSecretKeyOf<C> = visible_secret.into();
    let public = dh.public_key(&secret);
    let public_key = dh
        .export_publickey_bytes(&public)
        .as_ref()
        .try_into()
        .expect("compact p-256 public key is exactly 32 bytes");
    (private_key, public_key)
}

#[hax_lib::exclude]
fn signature_algorithm<C: Cal>(suite: LAKESuite) -> Result<SignAlgorithmOf<C>, LAKEError> {
    let cose_alg = match suite {
        LAKESuite::CipherSuite2 => COSE_ALG_ES256,
    };
    SignAlgorithmOf::<C>::from_cose_number(cose_alg).ok_or(LAKEError::UnsupportedCipherSuite)
}

/// Imports a private key for the signature algorithm of `suite`, for signing with [`sign`].
///
/// Returns [`LAKEError::UnsupportedCipherSuite`] if the [`Cal`] does not implement that
/// algorithm, and [`LAKEError::SigningFailed`] if `private_key` is not a valid key for it.
#[hax_lib::exclude]
pub fn import_signing_key<C: Cal>(
    crypto: &mut C,
    suite: LAKESuite,
    private_key: &[u8],
) -> Result<SignSecretKeyOf<C>, LAKEError> {
    let alg = signature_algorithm::<C>(suite)?;
    let key = crypto
        .sign()
        .import_secretkey_bytes(alg, private_key)
        .map_err(|_| LAKEError::SigningFailed)?;
    Ok(key.into())
}

/// Signs `message` with the algorithm that `private_key` was imported for.
///
/// Returns [`LAKEError::SigningFailed`] if the signature does not fit `N` bytes.
#[hax_lib::exclude]
pub fn sign<C: Cal, const N: usize>(
    crypto: &mut C,
    private_key: &SignSecretKeyOf<C>,
    message: &[u8],
) -> Result<LakeBuffer<N>, LAKEError> {
    let sign = crypto.sign();
    let signature = sign.sign(private_key, message);
    let signature_bytes =
        LakeBuffer::<N>::new_from_slice(sign.export_signature_bytes(&signature).as_ref())
            .map_err(|_| LAKEError::SigningFailed);
    signature_bytes
}

/// Verifies `signature` over `message` with the signature algorithm of `suite`.
///
/// `public_key` is the key as a credential holds it: for the EC2 keys of ES256 that is the x
/// coordinate only, so the signature is accepted if it verifies for either of the two points with
/// that x coordinate.
///
/// Returns [`LAKEError::UnsupportedCipherSuite`] if the [`Cal`] does not implement that
/// algorithm, and [`LAKEError::SignatureVerificationFailed`] if the signature does not verify, or
/// if the signature or the public key are not well formed.
#[hax_lib::exclude]
pub fn verify_signature<C: Cal>(
    crypto: &mut C,
    suite: LAKESuite,
    public_key: &[u8],
    message: &[u8],
    signature: &[u8],
) -> Result<(), LAKEError> {
    let alg = signature_algorithm::<C>(suite)?;
    match suite {
        LAKESuite::CipherSuite2 => verify_ec2_x_only::<C, { P256_ELEM_LEN + 1 }>(
            crypto.sign(),
            alg,
            public_key,
            message,
            signature,
        ),
    }
}

#[hax_lib::exclude]
fn verify_ec2_x_only<C: Cal, const COMPRESSED_LEN: usize>(
    sign: &mut SignProviderOf<C>,
    alg: SignAlgorithmOf<C>,
    x: &[u8],
    message: &[u8],
    signature: &[u8],
) -> Result<(), LAKEError> {
    if x.len() + 1 != COMPRESSED_LEN {
        return Err(LAKEError::SignatureVerificationFailed);
    }
    let signature = sign
        .import_signature_bytes(alg.clone(), signature)
        .map_err(|_| LAKEError::SignatureVerificationFailed)?;

    let mut compressed = [0u8; COMPRESSED_LEN];
    compressed[1..].copy_from_slice(x);
    for prefix in [0x02, 0x03] {
        compressed[0] = prefix;
        if let Ok(public) = sign.import_publickey_bytes(alg.clone(), &compressed) {
            if sign.verify(&public, message, &signature).is_ok() {
                return Ok(());
            }
        }
    }
    Err(LAKEError::SignatureVerificationFailed)
}

#[hax_lib::exclude]
#[expect(
    clippy::expect_used,
    reason = "a `Cal` has to have a random number generator that does not fail"
)]
pub fn get_random_byte(crypto: &mut impl TryCryptoRng) -> u8 {
    let mut byte = [0u8; 1];
    crypto
        .try_fill_bytes(&mut byte)
        .expect("cal random number generation must not fail");
    byte[0]
}
