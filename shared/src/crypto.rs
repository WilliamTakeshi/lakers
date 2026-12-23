//! Cryptographic operations of LAKE, performed through a [`Cal`]

#[cfg_attr(not(hax), path = "crypto/cal.rs")]
#[cfg_attr(hax, path = "crypto/model.rs")]
mod cal;
pub use cal::*;

#[cfg(not(hax))]
use crate::BytesP256ElemLen;
use crate::{LAKEError, LAKESuite, LakeBuffer, MAX_SUITES_LEN};

/// Returns the SUITES_I array, or an error if selected_suite is not supported.
///
/// The SUITES_I list will contain:
/// - the selected suite at the last position
/// - an ordered list of preferred suites in the first positions
#[hax_lib::requires(supported_suites.invariant())]
#[hax_lib::ensures(|r| match r {
    Ok(b) => b.invariant() && b.len() > 0,
    Err(_) => true,
})]
pub fn prepare_suites_i(
    supported_suites: &LakeBuffer<MAX_SUITES_LEN>,
    selected_suite: u8,
) -> Result<LakeBuffer<MAX_SUITES_LEN>, LAKEError> {
    // TODO: implement a re-positioning algorithm, considering preferred and selected suites (see Section 5.2.2 of RFC 9528)
    //       for now, we only support a single suite so we just return it
    // NOTE: should we assume that supported_suites == preferred_suites?
    if supported_suites.contains(&(selected_suite)) {
        LakeBuffer::<MAX_SUITES_LEN>::new_from_slice(&[selected_suite.into()])
            .map_err(|_| LAKEError::UnsupportedCipherSuite)
    } else {
        Err(LAKEError::UnsupportedCipherSuite)
    }
}

/// Returns the list of cryptographic suites supported by this crate.
#[hax_lib::ensures(|r| r.invariant())]
pub fn supported_suites() -> LakeBuffer<MAX_SUITES_LEN> {
    LakeBuffer::<MAX_SUITES_LEN>::new_from_slice(&[LAKESuite::CipherSuite2 as u8])
        .expect("the slice is of a length that always fits")
}

/// Convenience methods on any [`Cal`] that is also a random number generator.
///
/// This is implemented for all such types, and can not be implemented manually.
#[cfg(not(hax))]
pub trait Crypto: Cal + TryCryptoRng + Sized {
    fn supported_suites(&self) -> LakeBuffer<MAX_SUITES_LEN> {
        supported_suites()
    }

    fn get_random_byte(&mut self) -> u8 {
        get_random_byte(self)
    }

    fn p256_ecdh(
        &mut self,
        private_key: &BytesP256ElemLen,
        public_key: &BytesP256ElemLen,
    ) -> Result<BytesP256ElemLen, LAKEError> {
        p256_ecdh(self, private_key, public_key)
    }

    fn p256_generate_key_pair(&mut self) -> (BytesP256ElemLen, BytesP256ElemLen) {
        p256_generate_key_pair(self)
    }
}

#[cfg(not(hax))]
impl<C: Cal + TryCryptoRng> Crypto for C {}

#[cfg(test)]
mod model;

#[cfg(test)]
mod tests {
    use embedded_cal_rustcrypto::Standalone;
    use hexlit::hex;
    use rstest::rstest;

    use super::*;
    use crate::{
        BufferSignature, BytesCcmIvLen, BytesCcmKeyLen, BytesHashLen, AES_CCM_IV_LEN,
        AES_CCM_KEY_LEN, AES_CCM_TAG_LEN, MAX_BUFFER_LEN, MAX_INFO_LEN, MAX_KDF_CONTEXT_LEN,
        MAX_MESSAGE_SIZE_LEN, P256_ELEM_LEN, SHA256_DIGEST_LEN,
    };

    const ES256_SIGNATURE_LEN: usize = LAKESuite::CipherSuite2.signature_length();

    #[test]
    fn test_aes_ccm_roundtrip() {
        let key: BytesCcmKeyLen = [
            0x26, 0x51, 0x1f, 0xb5, 0x1f, 0xcf, 0xa7, 0x5c, 0xb4, 0xb4, 0x4d, 0xa7, 0x5a, 0x6e,
            0x5a, 0x0e,
        ];

        let iv: BytesCcmIvLen = [
            0x5a, 0x8a, 0xa4, 0x85, 0xc3, 0x16, 0xe9, 0x40, 0x3a, 0xff, 0x85, 0x9f, 0xbb,
        ];

        let ad = [
            0xa1, 0x6a, 0x2e, 0x74, 0x1f, 0x1c, 0xd9, 0x71, 0x72, 0x85, 0xb6, 0xd8, 0x82, 0xc1,
            0xfc, 0x53, 0x65, 0x5e, 0x97, 0x73, 0x76, 0x1a, 0xd6, 0x97, 0xa7, 0xee, 0x64, 0x10,
            0x18, 0x4c, 0x79, 0x82,
        ];
        let plaintext = [
            0x87, 0x39, 0xb4, 0xbe, 0xa1, 0xa0, 0x99, 0xfe, 0x54, 0x74, 0x99, 0xcb, 0xc6, 0xd1,
            0xb1, 0x3d, 0x84, 0x9b, 0x80, 0x84, 0xc9, 0xb6, 0xac, 0xc5,
        ];

        let mut crypto = Standalone::standalone();
        let ciphertext: LakeBuffer<64> =
            aes_ccm_encrypt(&mut crypto, &key, &iv, &ad, &plaintext).unwrap();
        assert_eq!(ciphertext.len(), plaintext.len() + AES_CCM_TAG_LEN);

        let decrypted: LakeBuffer<64> =
            aes_ccm_decrypt(&mut crypto, &key, &iv, &ad, ciphertext.as_slice())
                .expect("decryption should succeed");

        assert_eq!(decrypted.as_slice(), &plaintext);
    }

    #[test]
    fn test_aes_ccm_tag_8() {
        let key: BytesCcmKeyLen = [
            0x36, 0x8f, 0x35, 0xa1, 0xf8, 0x0e, 0xaa, 0xac, 0xd6, 0xbb, 0x13, 0x66, 0x09, 0x38,
            0x97, 0x27,
        ];

        let iv: BytesCcmIvLen = [
            0x84, 0x2a, 0x84, 0x45, 0x84, 0x75, 0x02, 0xea, 0x77, 0x36, 0x3a, 0x16, 0xb6,
        ];

        let ad = [
            0x34, 0x39, 0x6d, 0xfc, 0xfa, 0x6f, 0x74, 0x2a, 0xea, 0x70, 0x40, 0x97, 0x6b, 0xd5,
            0x96, 0x49, 0x7a, 0x7a, 0x6f, 0xa4, 0xfb, 0x85, 0xee, 0x8e, 0x4c, 0xa3, 0x94, 0xd0,
            0x20, 0x95, 0xb7, 0xbf,
        ];
        let plaintext = [
            0x1c, 0xcc, 0xd5, 0x58, 0x25, 0x31, 0x6a, 0x94, 0xc5, 0x97, 0x9e, 0x04, 0x93, 0x10,
            0xd1, 0xd7, 0x17, 0xcd, 0xfb, 0x76, 0x24, 0x28, 0x9d, 0xac,
        ];

        let expected_ct: [u8; 32] = [
            0x1a, 0x58, 0x09, 0x4f, 0x0e, 0x8c, 0x60, 0x35, 0xa5, 0x58, 0x4b, 0xfa, 0x8d, 0x10,
            0x09, 0xc5, 0xf7, 0x8f, 0xd2, 0xca, 0x48, 0x7f, 0xf2, 0x22, 0xf6, 0xd1, 0xd8, 0x97,
            0xd6, 0x05, 0x16, 0x18,
        ];

        let mut crypto = Standalone::standalone();
        let ciphertext: LakeBuffer<64> =
            aes_ccm_encrypt(&mut crypto, &key, &iv, &ad, &plaintext).unwrap();
        assert_eq!(ciphertext.as_slice(), &expected_ct);

        let decrypted: LakeBuffer<64> =
            aes_ccm_decrypt(&mut crypto, &key, &iv, &ad, ciphertext.as_slice())
                .expect("decryption should succeed");

        assert_eq!(decrypted.as_slice(), &plaintext);
    }

    #[test]
    fn test_aes_ccm_rejects_bad_ciphertext() {
        let mut crypto = Standalone::standalone();
        let key = [0; AES_CCM_KEY_LEN];
        let iv = [0; AES_CCM_IV_LEN];

        let ciphertext: LakeBuffer<64> =
            aes_ccm_encrypt(&mut crypto, &key, &iv, &[], b"plaintext").unwrap();
        assert_eq!(
            aes_ccm_decrypt::<_, 4>(&mut crypto, &key, &iv, &[], ciphertext.as_slice()),
            Err(LAKEError::ParsingError)
        );
        assert_eq!(
            aes_ccm_decrypt::<_, 64>(&mut crypto, &key, &iv, &[], &[0; AES_CCM_TAG_LEN - 1]),
            Err(LAKEError::ParsingError)
        );
        assert_eq!(
            aes_ccm_decrypt::<_, 64>(&mut crypto, &key, &iv, b"other", ciphertext.as_slice()),
            Err(LAKEError::MacVerificationFailed)
        );
    }

    #[test]
    fn test_aes_ccm_encrypt_rejects_too_small_output() {
        let mut crypto = Standalone::standalone();
        let key = [0; AES_CCM_KEY_LEN];
        let iv = [0; AES_CCM_IV_LEN];

        assert!(aes_ccm_encrypt::<_, 12>(&mut crypto, &key, &iv, &[], &[0; 4]).is_ok());
        for too_long in [5, 12, 13] {
            assert_eq!(
                aes_ccm_encrypt::<_, 12>(&mut crypto, &key, &iv, &[], &[0; 13][..too_long]),
                Err(LAKEError::EncodingError)
            );
        }
    }

    #[rstest]
    #[case::empty(0, 0)]
    #[case::longest_ad(MAX_BUFFER_LEN, 1)]
    #[case::longest_plaintext(1, MAX_MESSAGE_SIZE_LEN - AES_CCM_TAG_LEN)]
    #[case::longest_both(MAX_BUFFER_LEN, MAX_MESSAGE_SIZE_LEN - AES_CCM_TAG_LEN)]
    fn test_aes_ccm_supports_lengths(#[case] ad_len: usize, #[case] plaintext_len: usize) {
        let mut crypto = Standalone::standalone();
        let key = [0; AES_CCM_KEY_LEN];
        let iv = [0; AES_CCM_IV_LEN];
        let ad = &[0xaa; MAX_BUFFER_LEN][..ad_len];
        let plaintext = &[0xbb; MAX_MESSAGE_SIZE_LEN][..plaintext_len];

        let ciphertext: LakeBuffer<MAX_MESSAGE_SIZE_LEN> =
            aes_ccm_encrypt(&mut crypto, &key, &iv, ad, plaintext).unwrap();
        assert_eq!(ciphertext.len(), plaintext_len + AES_CCM_TAG_LEN);
        let decrypted: LakeBuffer<MAX_MESSAGE_SIZE_LEN> =
            aes_ccm_decrypt(&mut crypto, &key, &iv, ad, ciphertext.as_slice()).unwrap();
        assert_eq!(decrypted.as_slice(), plaintext);
    }

    #[test]
    fn test_aes_ccm_decrypt_exact_output() {
        let mut crypto = Standalone::standalone();
        let key = [0; AES_CCM_KEY_LEN];
        let iv = [0; AES_CCM_IV_LEN];

        let ciphertext: LakeBuffer<12> =
            aes_ccm_encrypt(&mut crypto, &key, &iv, &[], &[1; 4]).unwrap();
        assert_eq!(
            aes_ccm_decrypt::<_, 4>(&mut crypto, &key, &iv, &[], ciphertext.as_slice())
                .unwrap()
                .as_slice(),
            &[1; 4]
        );
        assert_eq!(
            aes_ccm_decrypt::<_, 3>(&mut crypto, &key, &iv, &[], ciphertext.as_slice()),
            Err(LAKEError::ParsingError)
        );
    }

    #[rstest]
    #[case::empty(0)]
    #[case::one_block(64)]
    #[case::longest(MAX_KDF_CONTEXT_LEN)]
    fn test_sha256_incremental_matches_digest(#[case] len: usize) {
        let mut crypto = Standalone::standalone();
        let message = &[0xcc; MAX_KDF_CONTEXT_LEN][..len];

        let mut hash = Sha256::new(&mut crypto);
        for chunk in message.chunks(7) {
            hash.update(chunk);
        }
        let incremental = hash.finalize();
        assert_eq!(incremental, sha256_digest(&mut crypto, message));
    }

    const MAX_HKDF_LEN: usize = 255 * SHA256_DIGEST_LEN;

    #[test]
    fn test_hkdf_expand_longest_output() {
        let mut crypto = Standalone::standalone();
        let prk = [0; SHA256_DIGEST_LEN];

        hkdf_expand(&mut crypto, &prk, &[], &mut []);
        hkdf_expand(&mut crypto, &prk, &[], &mut [0; MAX_HKDF_LEN]);
    }

    #[test]
    #[should_panic(expected = "output length fits within 255 * hashlen")]
    fn test_hkdf_expand_too_long_output() {
        let mut crypto = Standalone::standalone();
        let prk = [0; SHA256_DIGEST_LEN];

        hkdf_expand(&mut crypto, &prk, &[], &mut [0; MAX_HKDF_LEN + 1]);
    }

    #[rstest]
    #[case::zero([0; P256_ELEM_LEN])]
    #[case::not_below_n([0xff; P256_ELEM_LEN])]
    fn test_p256_ecdh_rejects_invalid_private_key(#[case] private_key: BytesP256ElemLen) {
        let mut crypto = Standalone::standalone();
        let (_, public_key) = p256_generate_key_pair(&mut crypto);

        assert_eq!(
            p256_ecdh(&mut crypto, &private_key, &public_key),
            Err(LAKEError::ParsingError)
        );
    }

    #[test]
    fn test_p256_ecdh_agrees() {
        let mut crypto = Standalone::standalone();
        let (x, g_x) = p256_generate_key_pair(&mut crypto);
        let (y, g_y) = p256_generate_key_pair(&mut crypto);

        assert_eq!(
            p256_ecdh(&mut crypto, &x, &g_y).unwrap(),
            p256_ecdh(&mut crypto, &y, &g_x).unwrap()
        );
    }

    #[rstest]
    #[case::not_on_curve(hex!("0000000000000000000000000000000000000000000000000000000000000001"))]
    #[case::not_a_field_element([0xff; P256_ELEM_LEN])]
    fn test_p256_ecdh_rejects_invalid_public_key(#[case] public_key: BytesP256ElemLen) {
        let mut crypto = Standalone::standalone();
        let (private_key, _) = p256_generate_key_pair(&mut crypto);

        assert_eq!(
            p256_ecdh(&mut crypto, &private_key, &public_key),
            Err(LAKEError::ParsingError)
        );
    }

    const RFC6979_D: BytesP256ElemLen =
        hex!("c9afa9d845ba75166b5c215767b1d6934e50c3db36e89b127b8a622b120f6721");
    const RFC6979_X: BytesP256ElemLen =
        hex!("60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6");
    const RFC6979_SIGNATURE: [u8; ES256_SIGNATURE_LEN] = hex!(
        "efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716"
        "f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8"
    );

    // Known answers from embedded-cal-testvectors: RFC 6979 A.2.5 and NIST CAVP 186-4 SigGen.txt
    // (odd y), and SigVer.rsp valid cases (even and odd y)
    #[rstest]
    #[case(&RFC6979_X, b"sample", &RFC6979_SIGNATURE)]
    #[case(
        &hex!("1ccbe91c075fc7f4f033bfa248db8fccd3565de94bbfb12f3c59ff46c271bf83"),
        &hex!("5905238877c77421f73e43ee3da6f2d9e2ccad5fc942dcec0cbd25482935faaf416983fe165b1a045ee2bcd2e6dca3bdf46c4310a7461f9a37960ca672d3feb5473e253605fb1ddfd28065b53cb5858a8ad28175bf9bd386a5e471ea7a65c17cc934a9d791e91491eb3754d03799790fe2d308d16146d5c9b0d0debd97d79ce8"),
        &hex!("f3ac8061b514795b8843e3d6629527ed2afd6b1f6a555a7acabb5e6f79c8c2ac8bf77819ca05a6b2786c76262bf7371cef97b218e96f175a3ccdda2acc058903")
    )]
    #[case(
        &hex!("e0fc6a6f50e1c57475673ee54e3a57f9a49f3328e743bf52f335e3eeaa3d2864"),
        &hex!("73c5f6a67456ae48209b5f85d1e7de7758bf235300c6ae2bdceb1dcb27a7730fb68c950b7fcada0ecc4661d3578230f225a875e69aaa17f1e71c6be5c831f22663bac63d0c7a9635edb0043ff8c6f26470f02a7bc56556f1437f06dfa27b487a6c4290d8bad38d4879b334e341ba092dde4e4ae694a9c09302e2dbf443581c08"),
        &hex!("1d75830cd36f4c9aa181b2c4221e87f176b7f05b7c87824e82e396c88315c407cb2acb01dac96efc53a32d4a0d85d0c2e48955214783ecf50a4f0414a319c05a")
    )]
    #[case(
        &hex!("2d98ea01f754d34bbc3003df5050200abf445ec728556d7ed7d5c54c55552b6d"),
        &hex!("60cd64b2cd2be6c33859b94875120361a24085f3765cb8b2bf11e026fa9d8855dbe435acf7882e84f3c7857f96e2baab4d9afe4588e4a82e17a78827bfdb5ddbd1c211fbc2e6d884cddd7cb9d90d5bf4a7311b83f352508033812c776a0e00c003c7e0d628e50736c7512df0acfa9f2320bd102229f46495ae6d0857cc452a84"),
        &hex!("06108e525f845d0155bf60193222b3219c98e3d49424c2fb2a0987f825c1795962b5cdd591e5b507e560167ba8f6f7cda74673eb315680cb89ccbc4eec477dce")
    )]
    #[case(
        &hex!("e424dc61d4bb3cb7ef4344a7f8957a0c5134e16f7a67c074f82e6e12f49abf3c"),
        &hex!("e1130af6a38ccb412a9c8d13e15dbfc9e69a16385af3c3f1e5da954fd5e7c45fd75e2b8c36699228e92840c0562fbf3772f07e17f1add56588dd45f7450e1217ad239922dd9c32695dc71ff2424ca0dec1321aa47064a044b7fe3c2b97d03ce470a592304c5ef21eed9f93da56bb232d1eeb0035f9bf0dfafdcc4606272b20a3"),
        &hex!("bf96b99aa49c705c910be33142017c642ff540c76349b9dab72f981fd9347f4f17c55095819089c2e03b9cd415abdf12444e323075d98f31920b9e0f57ec871c")
    )]
    fn test_ecdsa_verify_known_answer(
        #[case] public_key: &[u8],
        #[case] message: &[u8],
        #[case] signature: &[u8],
    ) {
        let mut crypto = Standalone::standalone();
        assert_eq!(
            verify_signature(
                &mut crypto,
                LAKESuite::CipherSuite2,
                public_key,
                message,
                signature
            ),
            Ok(())
        );
    }

    #[test]
    fn test_ecdsa_sign_then_verify() {
        let mut crypto = Standalone::standalone();
        let key = import_signing_key(&mut crypto, LAKESuite::CipherSuite2, &RFC6979_D).unwrap();
        let signature: BufferSignature = sign(&mut crypto, &key, b"message").unwrap();
        assert_eq!(signature.len(), ES256_SIGNATURE_LEN);
        assert_eq!(
            verify_signature(
                &mut crypto,
                LAKESuite::CipherSuite2,
                &RFC6979_X,
                b"message",
                signature.as_slice()
            ),
            Ok(())
        );
        assert_eq!(
            verify_signature(
                &mut crypto,
                LAKESuite::CipherSuite2,
                &RFC6979_X,
                b"other message",
                signature.as_slice()
            ),
            Err(LAKEError::SignatureVerificationFailed)
        );
    }

    #[test]
    fn test_ecdsa_sign_rejects_short_buffer() {
        let mut crypto = Standalone::standalone();
        let key = import_signing_key(&mut crypto, LAKESuite::CipherSuite2, &RFC6979_D).unwrap();
        assert_eq!(
            sign::<_, { ES256_SIGNATURE_LEN - 1 }>(&mut crypto, &key, b"message"),
            Err(LAKEError::SigningFailed)
        );
    }

    #[rstest]
    #[case::flipped_bit_in_r(&RFC6979_X, b"sample", &{
        let mut signature = RFC6979_SIGNATURE;
        signature[0] ^= 1;
        signature
    })]
    #[case::flipped_bit_in_s(&RFC6979_X, b"sample", &{
        let mut signature = RFC6979_SIGNATURE;
        signature[ES256_SIGNATURE_LEN - 1] ^= 1;
        signature
    })]
    #[case::wrong_message(&RFC6979_X, b"test", &RFC6979_SIGNATURE)]
    #[case::wrong_key(
        &hex!("1ccbe91c075fc7f4f033bfa248db8fccd3565de94bbfb12f3c59ff46c271bf83"),
        b"sample",
        &RFC6979_SIGNATURE
    )]
    #[case::zero_signature(&RFC6979_X, b"sample", &[0x00; ES256_SIGNATURE_LEN])]
    #[case::all_ff_signature(&RFC6979_X, b"sample", &[0xff; ES256_SIGNATURE_LEN])]
    #[case::x_not_below_p(&[0xff; P256_ELEM_LEN], b"sample", &RFC6979_SIGNATURE)]
    #[case::compressed_public_key(&[&[0x03][..], &RFC6979_X[..]].concat(), b"sample", &RFC6979_SIGNATURE)]
    #[case::short_public_key(&RFC6979_X[1..], b"sample", &RFC6979_SIGNATURE)]
    #[case::short_signature(&RFC6979_X, b"sample", &RFC6979_SIGNATURE[1..])]
    // NIST CAVP 186-4 SigVer.rsp, from embedded-cal-testvectors: S changed
    #[case::cavp_s_changed(
        &hex!("87f8f2b218f49845f6f10eec3877136269f5c1a54736dbdf69f89940cad41555"),
        &hex!("e4796db5f785f207aa30d311693b3702821dff1168fd2e04c0836825aefd850d9aa60326d88cde1a23c7745351392ca2288d632c264f197d05cd424a30336c19fd09bb229654f0222fcb881a4b35c290a093ac159ce13409111ff0358411133c24f5b8e2090d6db6558afc36f06ca1f6ef779785adba68db27a409859fc4c4a0"),
        &hex!("d19ff48b324915576416097d2544f7cbdf8768b1454ad20e0baac50e211f23b0a3e81e59311cdfff2d4784949f7a2cb50ba6c3a91fa54710568e61aca3e847c6")
    )]
    fn test_ecdsa_verify_rejects(
        #[case] public_key: &[u8],
        #[case] message: &[u8],
        #[case] signature: &[u8],
    ) {
        let mut crypto = Standalone::standalone();
        assert_eq!(
            verify_signature(
                &mut crypto,
                LAKESuite::CipherSuite2,
                public_key,
                message,
                signature
            ),
            Err(LAKEError::SignatureVerificationFailed)
        );
    }

    #[rstest]
    #[case::zero(&[0x00; P256_ELEM_LEN])]
    #[case::not_below_n(&[0xff; P256_ELEM_LEN])]
    fn test_ecdsa_import_rejects_invalid_key(#[case] private_key: &BytesP256ElemLen) {
        let mut crypto = Standalone::standalone();
        assert!(matches!(
            import_signing_key(&mut crypto, LAKESuite::CipherSuite2, private_key),
            Err(LAKEError::SigningFailed)
        ));
    }

    #[test]
    fn test_ecdsa_unsupported_without_es256() {
        let mut crypto = embedded_cal::empty::EmptyCal;
        assert!(matches!(
            import_signing_key(&mut crypto, LAKESuite::CipherSuite2, &RFC6979_D),
            Err(LAKEError::UnsupportedCipherSuite)
        ));
        assert_eq!(
            verify_signature(
                &mut crypto,
                LAKESuite::CipherSuite2,
                &RFC6979_X,
                b"sample",
                &RFC6979_SIGNATURE
            ),
            Err(LAKEError::UnsupportedCipherSuite)
        );
    }

    // Test vectors from RFC 5869, covering Test Cases 1 and 2
    #[rstest]
    #[case(
        &hex!("077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5"),
        &hex!("f0f1f2f3f4f5f6f7f8f9"),
        42,
        &hex!("3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865")
    )]
    #[case(
        &hex!("06a6b88c5853361a06104c9ceb35b45cef760014904671014a193f40c15fc244"),
        &hex!("b0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3c4c5c6c7c8c9cacbcccdcecfd0d1d2d3d4d5d6d7d8d9dadbdcdddedfe0e1e2e3e4e5e6e7e8e9eaebecedeeeff0f1f2f3f4f5f6f7f8f9fafbfcfdfeff"),
        82,
        &hex!("b11e398dc80327a1c8e7f78c596a49344f012eda2d4efad8a050cc4c19afa97c59045a99cac7827271cb41c65e590e09da3275600c2f09b8367793a9aca3db71cc30c58179ec3e87c14c01d5c1f3434f1d87")
    )]
    fn test_hkdf_expand(
        #[case] prk_slice: &[u8],
        #[case] info_slice: &[u8],
        #[case] output_length: usize,
        #[case] expected_okm_slice: &[u8],
    ) {
        let mut crypto = Standalone::standalone();

        let mut prk = [0; SHA256_DIGEST_LEN];
        prk[..prk_slice.len()].copy_from_slice(prk_slice);
        let mut info = [0; MAX_INFO_LEN];
        info[..info_slice.len()].copy_from_slice(info_slice);

        let mut output = [0; 82];
        let output = &mut output[..output_length];
        hkdf_expand(&mut crypto, &prk, &info[..info_slice.len()], output);
        assert_eq!(output, expected_okm_slice);
    }

    impl model::Cal for Standalone {
        type SignKey = SignSecretKeyOf<Standalone>;
    }
    impl model::TryCryptoRng for Standalone {}

    /// Fails to compile if a function of `model.rs`, which the proofs are about, has a different
    /// signature than the one of `cal.rs`.
    #[test]
    fn test_model_signatures() {
        type C = Standalone;

        fn same_signature<F>(_: [F; 2]) {}

        same_signature([sha256_digest, model::sha256_digest::<C>]);
        same_signature([hkdf_expand::<C>, model::hkdf_expand::<C>]);
        same_signature([hkdf_extract::<C>, model::hkdf_extract::<C>]);
        same_signature([aes_ccm_encrypt::<C, 64>, model::aes_ccm_encrypt::<C, 64>]);
        same_signature([aes_ccm_decrypt::<C, 64>, model::aes_ccm_decrypt::<C, 64>]);
        same_signature([p256_ecdh::<C>, model::p256_ecdh::<C>]);
        same_signature([
            p256_generate_key_pair::<C>,
            model::p256_generate_key_pair::<C>,
        ]);
        same_signature([import_signing_key::<C>, model::import_signing_key::<C>]);
        same_signature([sign::<C, 64>, model::sign::<C, 64>]);
        same_signature([verify_signature::<C>, model::verify_signature::<C>]);
        same_signature([get_random_byte, model::get_random_byte::<C>]);

        macro_rules! same_sha256 {
            ($($sha256:ty),*) => {$(
                let _: fn(&'static mut C) -> $sha256 = <$sha256>::new;
                let _: fn(&mut $sha256, &[u8]) = <$sha256>::update;
                let _: fn($sha256) -> BytesHashLen = <$sha256>::finalize;
            )*};
        }
        same_sha256!(Sha256<'static, C>, model::Sha256<'static, C>);
    }
}
