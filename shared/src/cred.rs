use super::*;

pub type BufferCred = LakeBuffer<MAX_CRED_LEN>;
pub type BufferKid = LakeBuffer<16>; // variable size, up to 16 bytes
pub type BufferIdCred = LakeBuffer<MAX_CRED_LEN>; // variable size, can contain either the contents of a BufferCred or a BufferKid
pub type BytesKeyEC2 = [u8; 32];

/// `AKP` (Algorithm Key Pair), from draft-ietf-cose-post-quantum-signatures.
///
/// **Locally extended, and not AKP-conformant.** AKP carries one algorithm's key per
/// COSE_Key, with the public key at label -1. A draft-papon-lake-pq-edhoc role that
/// authenticates with "KEM & signature" needs *two* public keys under one `ID_CRED`, and the
/// draft does not say how (gap D8 in `pq_edhoc_section3.md`). This implementation keeps the
/// AKP key type and its -1 label for the signature key, and adds -2 for the KEM key. See that
/// document for the rationale and the alternatives considered.
#[cfg(feature = "pq")]
const COSE_KTY_AKP: u8 = 7;

#[derive(Clone, Debug)]
#[repr(C)]
pub enum CredentialKey {
    Symmetric(BufferPsk),
    EC2Compact(BytesKeyEC2),
    /// An ML-KEM-512 encapsulation key, for a role that authenticates by KEM alone (§3.4's
    /// Responder).
    #[cfg(feature = "pq")]
    MlKem(BytesKemEncapsKey),
    /// An ML-DSA-44 verification key, for a role that authenticates by signature alone
    /// (§3.2's Initiator, §3.3's Responder).
    #[cfg(feature = "pq")]
    MlDsa(BytesPqVerifyKey),
    /// Both, for a role that authenticates with "KEM & signature".
    #[cfg(feature = "pq")]
    MlKemMlDsa {
        kem: BytesKemEncapsKey,
        dsa: BytesPqVerifyKey,
    },
    // Add other key types as needed
}

#[derive(Clone, Copy, Debug, PartialEq)]
#[repr(C)]
pub enum CredentialType {
    CCS,
    #[allow(non_camel_case_types)]
    CCS_PSK,
    // Add other credential types as needed
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum IdCredType {
    KID = 4,
    KCCS = 14,
}

impl TryFrom<u8> for IdCredType {
    type Error = LAKEError;
    fn try_from(value: u8) -> Result<Self, LAKEError> {
        match value {
            4 => Ok(IdCredType::KID),
            14 => Ok(IdCredType::KCCS),
            _ => Err(LAKEError::ParsingError),
        }
    }
}

/// A value of ID_CRED_x: a credential identifier.
///
/// Possible values include key IDs, credentials by value and others.
///
/// ```rust
/// # use hexlit::hex;
/// # use lakers_shared::IdCred;
/// let short_kid = IdCred::from_encoded_value(&hex!("17")).unwrap(); // 23
/// assert_eq!(short_kid.as_full_value(), &hex!("a1044117")); // {4: h'17'}
/// let long_kid = IdCred::from_encoded_value(&hex!("43616263")).unwrap(); // 'abc'
/// assert_eq!(long_kid.as_full_value(), &hex!("a10443616263")); // {4: 'abc'}
/// ```
#[derive(Clone, Debug, Default, PartialEq)]
#[repr(C)]
pub struct IdCred {
    /// The value is always stored in the ID_CRED_x form as a serialized one-element dictionary;
    /// while this technically wastes two bytes, it has the convenient property of having the full
    /// value available as a slice.
    pub bytes: BufferIdCred, // variable size, can contain either the contents of a BufferCred or a BufferKid
}

impl IdCred {
    pub fn new() -> Self {
        Self {
            bytes: BufferIdCred::new(),
        }
    }

    pub fn from_full_value(value: &[u8]) -> Result<Self, LAKEError> {
        Ok(Self {
            bytes: BufferIdCred::new_from_slice(value)
                .map_err(|_| LAKEError::CredentialTooLongError)?,
        })
    }

    /// Instantiate an IdCred from an encoded value.
    pub fn from_encoded_value(value: &[u8]) -> Result<Self, LAKEError> {
        // This would be idiomatic as a match statement.
        // Workaround-For: https://github.com/hacspec/hax/issues/804

        let bytes = if value.len() == 1 && Self::bstr_representable_as_int(value[0]) {
            // kid that has been encoded as CBOR integer
            BufferIdCred::new_from_slice(&[0xa1, KID_LABEL, 0x41, value[0]])
                .map_err(|_| LAKEError::CredentialTooLongError)? // TODO: how to avoid map_err overuse?
        } else if value.len() >= 1 && value[0] >= 0x40 && value[0] <= 0x57 {
            // kid that has been encoded as CBOR byte string; supporting up to 23 long because
            // those are easy
            let tail = &value[1..];
            if tail.len() == 1 && Self::bstr_representable_as_int(tail[0]) {
                // We require precise encoding
                return Err(LAKEError::ParsingError);
            }
            if usize::from(value[0] - 0x40) != tail.len() {
                // Missing or trailing bytes. This is impossible when called from within Lakers
                // where the value is a `.any_as_encoded()`.
                return Err(LAKEError::ParsingError);
            }
            let mut bytes = BufferIdCred::new_from_slice(&[0xa1, KID_LABEL])
                .map_err(|_| LAKEError::CredentialTooLongError)?;
            bytes
                .extend_from_slice(value)
                .map_err(|_| LAKEError::CredentialTooLongError)?;
            bytes
        } else if value.len() > 2 && value[..2] == [0xa1, KCCS_LABEL] {
            // CCS by value
            BufferIdCred::new_from_slice(value).map_err(|_| LAKEError::CredentialTooLongError)?
        } else {
            return Err(LAKEError::ParsingError);
        };

        Ok(Self { bytes })
    }

    /// View the full value of the ID_CRED_x: the CBOR encoding of a 1-element CBOR map
    ///
    /// This is the value that is used when ID_CRED_x has no impact on message size, see RFC 9528 Section 3.5.3.2.
    pub fn as_full_value(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    /// View the value as encoded in the ID_CRED_x position of plaintext_2 and plaintext_3.
    ///
    /// Note that this is NOT doing CBOR encoding, it is rather performing (when applicable)
    /// the compact encoding of ID_CRED fields.
    /// This style of encoding is used when ID_CRED_x has an impact on message size.
    pub fn as_encoded_value(&self) -> &[u8] {
        // This would be idiomatic as a match statement.
        // Workaround-For: https://github.com/hacspec/hax/issues/804
        if self.bytes.len() == 4
            && self.bytes.as_slice()[..3] == [0xa1, KID_LABEL, 0x41]
            && (self.bytes[3] >> 5) < 2
            && (self.bytes[3] & 0x1f) < 24
        {
            &self.bytes.as_slice()[3..]
        } else if self.bytes.len() > 2 && self.bytes.as_slice()[..2] == [0xa1, KID_LABEL] {
            &self.bytes.as_slice()[2..]
        } else {
            self.bytes.as_slice()
        }
    }

    pub fn reference_only(&self) -> Result<bool, LAKEError> {
        Ok(self.item_type()? == IdCredType::KID)
    }

    fn item_type(&self) -> Result<IdCredType, LAKEError> {
        if self.bytes.len() < 2 {
            return Err(LAKEError::ParsingError);
        }
        self.bytes[1].try_into()
    }

    /// Extract the credential this ID_CRED carries by value.
    ///
    /// A credential carrying a symmetric key (`CCS_PSK`) is never returned. Doing so would take
    /// key material from the peer's own message instead of from local storage, letting the peer
    /// choose the PSK that the handshake then "authenticates" with. This is the receive-side half
    /// of the rule that [`Credential::by_value`] already enforces when sending.
    ///
    /// Errors with `MissingIdentity` if the ID_CRED is a reference (such as a `kid`) and so
    /// carries no credential at all, `ParsingError` if the CCS is malformed, and
    /// `WrongCredentialType` if it carries a symmetric key.
    ///
    /// Note that for the PSK method the same rule is enforced earlier, in
    /// `r_parse_message_3_psk_with_cred_resolver`, which rejects a by-value `ID_CRED_PSK` before
    /// any resolver runs. Neither check subsumes the other: that one protects handshakes that use
    /// an application-supplied resolver, this one protects direct callers of
    /// `credential_lookup_or_fetch` and `credential_check_or_fetch`.
    pub fn get_ccs(&self) -> Result<Credential, LAKEError> {
        if self.item_type() == Ok(IdCredType::KCCS) {
            let cred = Credential::parse_ccs(&self.bytes.as_slice()[2..])?;
            match cred.cred_type {
                CredentialType::CCS => Ok(cred),
                _ => Err(LAKEError::WrongCredentialType),
            }
        } else {
            Err(LAKEError::MissingIdentity)
        }
    }

    fn bstr_representable_as_int(value: u8) -> bool {
        (0x0..=0x17).contains(&value) || (0x20..=0x37).contains(&value)
    }
}

/// A credential for use in LAKE.
///
/// For now supports CCS credentials only.
/// Experimental support for CCS_PSK credentials is also available.
// TODO: add back support for C and Python bindings
#[cfg_attr(feature = "python-bindings", pyclass(from_py_object))]
#[derive(Clone, Debug)]
#[repr(C)]
pub struct Credential {
    /// Original bytes of the credential, CBOR-encoded
    ///
    /// If the credential is a CCS, it contains an encoded CBOR map containnig
    /// a COSE_Key in a cnf claim, see RFC 9528 Section 3.5.2.
    pub bytes: BufferCred,
    pub key: CredentialKey,
    pub kid: Option<BufferKid>, // other types of identifiers can be added, such as `pub x5t: Option<BytesX5T>`
    pub cred_type: CredentialType,
}

impl Credential {
    /// Creates a new CCS credential with the given bytes and public key
    pub fn new_ccs(bytes: BufferCred, public_key: BytesKeyEC2) -> Self {
        Self {
            bytes,
            key: CredentialKey::EC2Compact(public_key),
            kid: None,
            cred_type: CredentialType::CCS,
        }
    }

    /// Creates a new CCS credential with the given bytes and a pre-shared key
    ///
    /// NOTE: For now this is only useful for the experimental PSK method.
    pub fn new_ccs_symmetric(bytes: BufferCred, symmetric_key: BufferPsk) -> Self {
        Self {
            bytes,
            key: CredentialKey::Symmetric(symmetric_key),
            kid: None,
            cred_type: CredentialType::CCS_PSK,
        }
    }

    pub fn with_kid(self, kid: BufferKid) -> Self {
        Self {
            kid: Some(kid),
            ..self
        }
    }

    /// Creates a new CCS credential holding post-quantum public keys.
    ///
    /// At least one of the two must be present; a credential with neither authenticates
    /// nothing.
    #[cfg(feature = "pq")]
    pub fn new_ccs_pq(
        bytes: BufferCred,
        kem: Option<BytesKemEncapsKey>,
        dsa: Option<BytesPqVerifyKey>,
    ) -> Result<Self, LAKEError> {
        let key = match (kem, dsa) {
            (Some(kem), Some(dsa)) => CredentialKey::MlKemMlDsa { kem, dsa },
            (Some(kem), None) => CredentialKey::MlKem(kem),
            (None, Some(dsa)) => CredentialKey::MlDsa(dsa),
            (None, None) => return Err(LAKEError::UnexpectedCredential),
        };

        Ok(Self {
            bytes,
            key,
            kid: None,
            cred_type: CredentialType::CCS,
        })
    }

    pub fn public_key(&self) -> Option<BytesKeyEC2> {
        match self.key {
            CredentialKey::EC2Compact(key) => Some(key),
            _ => None,
        }
    }

    /// The ML-KEM-512 encapsulation key, for a peer that authenticates by KEM.
    #[cfg(feature = "pq")]
    pub fn kem_public_key(&self) -> Option<BytesKemEncapsKey> {
        match self.key {
            CredentialKey::MlKem(kem) | CredentialKey::MlKemMlDsa { kem, .. } => Some(kem),
            _ => None,
        }
    }

    /// The ML-DSA-44 verification key, for a peer that authenticates by signature.
    #[cfg(feature = "pq")]
    pub fn dsa_public_key(&self) -> Option<BytesPqVerifyKey> {
        match self.key {
            CredentialKey::MlDsa(dsa) | CredentialKey::MlKemMlDsa { dsa, .. } => Some(dsa),
            _ => None,
        }
    }

    /// Parse a CCS style credential.
    ///
    /// If the given value matches the shape lakers expects of a CCS, i.e. credentials from RFC9529,
    /// its public key and key ID are extracted into a full credential.
    pub fn parse_ccs(value: &[u8]) -> Result<Self, LAKEError> {
        let mut decoder = CBORDecoder::new(value);
        let mut x_kid = None;
        for _ in 0..decoder.map()? {
            match decoder.u8()? {
                // subject: ignored
                2 => {
                    let _subject = decoder.str()?;
                }
                // cnf
                8 => {
                    if decoder.map()? != 1 {
                        // cnf is always single-item'd
                        return Err(LAKEError::ParsingError);
                    }

                    if decoder.u8()? != 1 {
                        // Unexpected cnf
                        return Err(LAKEError::ParsingError);
                    }

                    x_kid = Some(Self::parse_cosekey(&mut decoder)?);
                }
                _ => {
                    return Err(LAKEError::ParsingError);
                }
            }
        }

        let Some((x, kid)) = x_kid else {
            // Missing critical component
            return Err(LAKEError::ParsingError);
        };

        if !decoder.finished() {
            return Err(LAKEError::ParsingError);
        }

        let cred_type = match x {
            CredentialKey::EC2Compact(_) => CredentialType::CCS,
            CredentialKey::Symmetric(_) => CredentialType::CCS_PSK,
            #[cfg(feature = "pq")]
            CredentialKey::MlKem(_)
            | CredentialKey::MlDsa(_)
            | CredentialKey::MlKemMlDsa { .. } => CredentialType::CCS,
        };

        Ok(Self {
            bytes: BufferCred::new_from_slice(value).map_err(|_| LAKEError::ParsingError)?,
            key: x,
            kid,
            cred_type,
        })
    }

    /// Parse a CCS style credential, but the key is a symmetric key.
    pub fn parse_ccs_symmetric(value: &[u8]) -> Result<Self, LAKEError> {
        // This function  checks whether the parsed credential actually contains a symmetric key
        let cred = Self::parse_ccs(value)?;
        match cred.cred_type {
            CredentialType::CCS_PSK => Ok(cred),
            // Anything that is not CCS_PSK is not a symmetric credential
            _ => Err(LAKEError::UnexpectedCredential),
        }
    }

    /// Parse a COSE Key, accepting only understood fields.
    ///
    /// This takes a decoder rather than a slice because this enables a naked decoder to assert that
    /// the decoder is done, and others to continue.
    ///
    /// This function requires deterministic encoding, since kty has to appear before
    /// -1 in order to decode adequately
    fn parse_cosekey<'data>(
        decoder: &mut CBORDecoder<'data>,
    ) -> Result<(CredentialKey, Option<BufferKid>), LAKEError> {
        let items = decoder.map()?;
        let mut x = None;
        let mut kid = None;
        let mut kty = None;
        let mut k = None;
        #[cfg(feature = "pq")]
        let mut pq_dsa: Option<BytesPqVerifyKey> = None;
        #[cfg(feature = "pq")]
        let mut pq_kem: Option<BytesKemEncapsKey> = None;
        for _ in 0..items {
            match decoder.i8()? {
                // kty: EC2, Symmetric, or AKP
                1 => {
                    let temp = decoder.u8()?;
                    match temp {
                        2 | 4 => kty = Some(temp),
                        #[cfg(feature = "pq")]
                        COSE_KTY_AKP => kty = Some(temp),
                        _ => return Err(LAKEError::ParsingError),
                    }
                }
                // kid: bytes. Note that this is always a byte string, even if in other places it's used
                // with integer compression.
                2 => {
                    kid = Some(
                        BufferKid::new_from_slice(decoder.bytes()?)
                            // Could be too long
                            .map_err(|_| LAKEError::ParsingError)?,
                    );
                }
                // Label -1 depends on kty: `crv` for EC2 keys, `k` (the key material
                // itself) for symmetric keys. This is why kty has to be known by now.
                -1 => match kty {
                    Some(2) => {
                        if decoder.u8()? != 1 {
                            return Err(LAKEError::ParsingError);
                        }
                    }
                    Some(4) => {
                        k = Some(
                            BufferPsk::new_from_slice(decoder.bytes()?)
                                .map_err(|_| LAKEError::ParsingError)?,
                        );
                    }
                    // AKP pub: the ML-DSA-44 verification key
                    #[cfg(feature = "pq")]
                    Some(COSE_KTY_AKP) => {
                        pq_dsa = Some(
                            decoder
                                .bytes()?
                                .try_into()
                                .map_err(|_| LAKEError::ParsingError)?,
                        );
                    }
                    _ => return Err(LAKEError::ParsingError),
                },
                -2 => match kty {
                    // Local extension: the ML-KEM-512 encapsulation key
                    #[cfg(feature = "pq")]
                    Some(COSE_KTY_AKP) => {
                        pq_kem = Some(
                            decoder
                                .bytes()?
                                .try_into()
                                .map_err(|_| LAKEError::ParsingError)?,
                        );
                    }
                    // x
                    _ => {
                        x = Some(CredentialKey::EC2Compact(
                            decoder
                                .bytes()?
                                // Wrong length
                                .try_into()
                                .map_err(|_| LAKEError::ParsingError)?,
                        ));
                    }
                },
                // y
                -3 => {
                    let _ = decoder.bytes()?;
                }
                _ => {
                    return Err(LAKEError::ParsingError);
                }
            }
        }
        #[cfg(feature = "pq")]
        if kty == Some(COSE_KTY_AKP) {
            let key = match (pq_kem, pq_dsa) {
                (Some(kem), Some(dsa)) => CredentialKey::MlKemMlDsa { kem, dsa },
                (Some(kem), None) => CredentialKey::MlKem(kem),
                (None, Some(dsa)) => CredentialKey::MlDsa(dsa),
                // A PQ credential carrying neither key authenticates nothing.
                (None, None) => return Err(LAKEError::ParsingError),
            };
            return Ok((key, kid));
        }

        match (kty, x, k) {
            (Some(2), Some(x), None) => Ok((x, kid)),
            (Some(4), None, Some(k)) => Ok((CredentialKey::Symmetric(k), kid)),
            _ => Err(LAKEError::ParsingError),
        }
    }

    /// Dress a naked COSE_Key as a CCS by prepending 0xA108A101 as specified in Section 3.5.2 of
    /// RFC9528
    ///
    ///
    /// # Usage example
    ///
    /// ```
    /// # use hexlit::hex;
    /// let key = hex!("a301022001215820bac5b11cad8f99f9c72b05cf4b9e26d244dc189f745228255a219a86d6a09eff");
    /// let ccs = lakers_shared::Credential::parse_and_dress_naked_cosekey(&key).unwrap();
    /// // The key bytes that are part of the input
    /// assert!(ccs.public_key().unwrap().as_slice().starts_with(&hex!("bac5b1")));
    /// // This particular key does not contain a KID
    /// assert!(ccs.kid.is_none());
    /// // This is true for all dressed naked COSE keys
    /// assert!(ccs.bytes.as_slice().starts_with(&hex!("a108a101")));
    /// ```
    pub fn parse_and_dress_naked_cosekey(cosekey: &[u8]) -> Result<Self, LAKEError> {
        let mut decoder = CBORDecoder::new(cosekey);
        let (key, kid) = Self::parse_cosekey(&mut decoder)?;
        let CredentialKey::EC2Compact(key) = key else {
            return Err(LAKEError::UnexpectedCredential);
        };

        if !decoder.finished() {
            return Err(LAKEError::ParsingError);
        }
        let mut bytes = BufferCred::new();
        bytes
            .extend_from_slice(&[0xa1, 0x08, 0xa1, 0x01])
            .expect("Minimal size fits in the buffer");
        bytes
            .extend_from_slice(cosekey)
            .map_err(|_| LAKEError::CredentialTooLongError)?;
        Ok(Self {
            bytes,
            key: CredentialKey::EC2Compact(key),
            kid,
            cred_type: CredentialType::CCS,
        })
    }

    /// Returns a COSE_Header map with a single entry representing a credential by value.
    ///
    /// For example, if the credential is a CCS:
    ///   { /kccs/ 14: bytes }
    pub fn by_value(&self) -> Result<IdCred, LAKEError> {
        match self.cred_type {
            CredentialType::CCS => {
                let mut id_cred = IdCred::new();
                id_cred
                    .bytes
                    .extend_from_slice(&[CBOR_MAJOR_MAP + 1, KCCS_LABEL])
                    .map_err(|_| LAKEError::CredentialTooLongError)?;
                id_cred
                    .bytes
                    .extend_from_slice(self.bytes.as_slice())
                    .map_err(|_| LAKEError::CredentialTooLongError)?;
                Ok(id_cred)
            }
            // if we could encode a message along the error below,
            // it would be this: "Symmetric keys cannot be sent by value"
            CredentialType::CCS_PSK => Err(LAKEError::UnexpectedCredential),
        }
    }

    /// Returns a COSE_Header map with a single entry representing a credential by reference.
    ///
    /// For example, if the reference is a kid:
    ///   { /kid/ 4: kid }
    ///
    /// TODO: accept a parameter to specify the type of reference, e.g. kid, x5t, etc.
    pub fn by_kid(&self) -> Result<IdCred, LAKEError> {
        let Some(kid) = self.kid.as_ref() else {
            return Err(LAKEError::MissingIdentity);
        };
        let mut id_cred = IdCred::new();
        id_cred
            .bytes
            .extend_from_slice(&[
                CBOR_MAJOR_MAP + 1,
                KID_LABEL,
                CBOR_MAJOR_BYTE_STRING | kid.len() as u8,
            ])
            .map_err(|_| LAKEError::CredentialTooLongError)?;
        id_cred.bytes.extend_from_slice(kid.as_slice()).unwrap();
        Ok(id_cred)
    }
}

#[cfg(test)]
mod test {
    use super::*;
    use hexlit::hex;
    use rstest::rstest;

    const CRED_TV: &[u8] = &hex!("a2026b6578616d706c652e65647508a101a501020241322001215820bbc34960526ea4d32e940cad2a234148ddc21791a12afbcbac93622046dd44f02258204519e257236b2a0ce2023f0931f1f386ca7afda64fcde0108c224c51eabf6072");
    const G_A_TV: &[u8] = &hex!("BBC34960526EA4D32E940CAD2A234148DDC21791A12AFBCBAC93622046DD44F0");
    const ID_CRED_BY_REF_TV: &[u8] = &hex!("a1044132");
    const ID_CRED_BY_VALUE_TV: &[u8] = &hex!("A10EA2026B6578616D706C652E65647508A101A501020241322001215820BBC34960526EA4D32E940CAD2A234148DDC21791A12AFBCBAC93622046DD44F02258204519E257236B2A0CE2023F0931F1F386CA7AFDA64FCDE0108C224C51EABF6072");
    const KID_VALUE_TV: &[u8] = &hex!("32");
    #[test]
    fn test_new_cred_ccs() {
        let cred = Credential::new_ccs(CRED_TV.try_into().unwrap(), G_A_TV.try_into().unwrap());
        assert_eq!(cred.bytes.as_slice(), CRED_TV);
    }

    #[test]
    fn test_cred_ccs_by_value_or_reference() {
        let cred = Credential::new_ccs(CRED_TV.try_into().unwrap(), G_A_TV.try_into().unwrap())
            .with_kid(KID_VALUE_TV.try_into().unwrap());
        let id_cred = cred.by_value().unwrap();
        assert_eq!(id_cred.bytes.as_slice(), ID_CRED_BY_VALUE_TV);
        assert_eq!(id_cred.item_type(), Ok(IdCredType::KCCS));
        let id_cred = cred.by_kid().unwrap();
        assert_eq!(id_cred.bytes.as_slice(), ID_CRED_BY_REF_TV);
        assert_eq!(id_cred.item_type(), Ok(IdCredType::KID));
    }

    #[test]
    fn test_parse_ccs() {
        let cred = Credential::parse_ccs(CRED_TV).unwrap();
        assert_eq!(cred.bytes.as_slice(), CRED_TV);
        let CredentialKey::EC2Compact(key) = cred.key else {
            panic!("Expected EC2Compact credential");
        };
        assert_eq!(key.as_slice(), G_A_TV);
        assert_eq!(cred.kid.unwrap().as_slice(), KID_VALUE_TV);
        assert_eq!(cred.cred_type, CredentialType::CCS);

        // A CCS without a subject.
        let cred_no_sub = hex!("a108a101a401022001215820f5aeba08b599754ba16f5db80feafdf91e90a5a7ccb2e83178adb51b8c68ea9522582097e7a3fdd70a3a7c0a5f9578c6e4e96d8bc55f6edd0ff64f1caeaac19d37b67d");
        // A CCS without a KID.
        let cred_no_kid = hex!("a20263666f6f08a101a401022001215820f5aeba08b599754ba16f5db80feafdf91e90a5a7ccb2e83178adb51b8c68ea9522582097e7a3fdd70a3a7c0a5f9578c6e4e96d8bc55f6edd0ff64f1caeaac19d37b67d");
        for cred in [cred_no_sub.as_slice(), cred_no_kid.as_slice()] {
            let CredentialKey::EC2Compact(key) = Credential::parse_ccs(&cred).unwrap().key else {
                panic!("CCS contains unexpected key type.");
            };
            assert!(key.as_slice().starts_with(&hex!("f5aeba08b59975")));
        }

        // A CCS with an issuer.
        // It's OK if this starts working in future, but then its public key needs to start with
        // F5AEBA08B599754 (it'd be clearly wrong if this produced an Ok value with a different
        // public key).
        let cred_exotic = hex!("a2016008a101a401022001215820f5aeba08b599754ba16f5db80feafdf91e90a5a7ccb2e83178adb51b8c68ea9522582097e7a3fdd70a3a7c0a5f9578c6e4e96d8bc55f6edd0ff64f1caeaac19d37b67d");
        Credential::parse_ccs(&cred_exotic).unwrap_err();
    }

    #[rstest]
    #[case(&[0x0D], &[0xa1, 0x04, 0x41, 0x0D]
    )] // two optimizations: omit kid label and encode as CBOR integer
    #[case(&[0x41, 0x18], &[0xa1, 0x04, 0x41, 0x18])] // one optimization: omit kid label
    #[case(ID_CRED_BY_VALUE_TV, ID_CRED_BY_VALUE_TV)] // regular credential by value
    fn test_id_cred_from_encoded_plaintext(#[case] input: &[u8], #[case] expected: &[u8]) {
        assert_eq!(
            IdCred::from_encoded_value(input).unwrap().as_full_value(),
            expected
        );
    }
}

#[cfg(test)]
mod test_experimental {
    use super::*;
    use hexlit::hex;

    const CRED_PSK_16: &[u8] =
        &hex!("A202686D79646F74626F7408A101A30104024132205050930FF462A77A3540CF546325DEA214");
    const K_16: &[u8] = &hex!("50930FF462A77A3540CF546325DEA214");
    const KID_VALUE_PSK: &[u8] = &hex!("32");
    const K_32: &[u8] = &hex!("50930FF462A77A3540CF546325DEA21450930FF462A77A3540CF546325DEA214");
    const CRED_PSK_32: &[u8] =
        &hex!("A202686D79646F74626F7408A101A3010402413220582050930FF462A77A3540CF546325DEA21450930FF462A77A3540CF546325DEA214");

    #[test]
    fn test_cred_ccs_symmetric_by_value_or_reference() {
        // TODO
    }

    #[test]
    fn test_parse_ccs_psk_via_parse_ccs() {
        let cred = Credential::parse_ccs(CRED_PSK_16).unwrap();
        assert_eq!(cred.bytes.as_slice(), CRED_PSK_16);
        let CredentialKey::Symmetric(key) = cred.key else {
            panic!("Expected symmetric key")
        };
        assert_eq!(key.as_slice(), K_16);
        assert_eq!(cred.kid.unwrap().as_slice(), KID_VALUE_PSK);
        assert_eq!(cred.cred_type, CredentialType::CCS_PSK);
    }

    #[test]
    fn test_new_cred_ccs_symmetric_16() {
        let k = BufferPsk::new_from_slice(&K_16)
            .map_err(|_| LAKEError::ParsingError)
            .unwrap();
        let cred = Credential::new_ccs_symmetric(CRED_PSK_16.try_into().unwrap(), k.clone());
        assert_eq!(cred.bytes.as_slice(), CRED_PSK_16);
        let CredentialKey::Symmetric(key) = cred.key else {
            panic!("Expected symmetric key")
        };
        assert_eq!(key.as_slice(), k.as_slice());
    }

    #[test]
    fn test_new_cred_ccs_symmetric_32() {
        let k = BufferPsk::new_from_slice(&K_32)
            .map_err(|_| LAKEError::ParsingError)
            .unwrap();
        let cred = Credential::new_ccs_symmetric(CRED_PSK_32.try_into().unwrap(), k.clone());
        assert_eq!(cred.bytes.as_slice(), CRED_PSK_32);
        let CredentialKey::Symmetric(key) = cred.key else {
            panic!("Expected symmetric key")
        };
        assert_eq!(key.as_slice(), k.as_slice());
    }

    #[test]
    fn test_parse_ccs_symmetric_16() {
        let k = BufferPsk::new_from_slice(&K_16)
            .map_err(|_| LAKEError::ParsingError)
            .unwrap();
        let cred = Credential::parse_ccs_symmetric(CRED_PSK_16).unwrap();
        assert_eq!(cred.bytes.as_slice(), CRED_PSK_16);
        let CredentialKey::Symmetric(key) = cred.key else {
            panic!("Expected symmetric key")
        };
        assert_eq!(key.as_slice(), k.as_slice());
        assert_eq!(cred.kid.unwrap().as_slice(), KID_VALUE_PSK);
        assert_eq!(cred.cred_type, CredentialType::CCS_PSK);
    }

    #[test]
    fn test_parse_ccs_symmetric_32() {
        let k = BufferPsk::new_from_slice(&K_32)
            .map_err(|_| LAKEError::ParsingError)
            .unwrap();
        let cred = Credential::parse_ccs_symmetric(CRED_PSK_32).unwrap();
        assert_eq!(cred.bytes.as_slice(), CRED_PSK_32);
        let CredentialKey::Symmetric(key) = cred.key else {
            panic!("Expected symmetric key")
        };
        assert_eq!(key.as_slice(), k.as_slice());
        assert_eq!(cred.kid.unwrap().as_slice(), KID_VALUE_PSK);
        assert_eq!(cred.cred_type, CredentialType::CCS_PSK);
    }

    /// `CRED_PSK_16` with four trailing bytes that are not part of the CBOR item.
    ///
    /// The credential itself is well-formed; only the trailing data makes it invalid.
    const CRED_PSK_16_TRAILING_GARBAGE: &[u8] = &hex!(
        "A202686D79646F74626F7408A101A30104024132205050930FF462A77A3540CF546325DEA214DEADBEEF"
    );

    /// `CRED_PSK_16` with the COSE_Key entries reordered so that `-1` (k) precedes `1` (kty).
    ///
    /// This is valid CBOR, but not deterministically encoded: RFC 8949 orders map keys by their
    /// encoded bytes, which puts `0x01` (kty) before `0x20` (-1).
    const CRED_PSK_16_KTY_LAST: &[u8] =
        &hex!("A202686D79646F74626F7408A101A3205050930FF462A77A3540CF546325DEA2140104024132");

    /// `CRED_PSK_16` whose PSK is an empty byte string (`0x40`).
    const CRED_PSK_EMPTY: &[u8] = &hex!("A202686D79646F74626F7408A101A301040241322040");

    #[test]
    fn test_parse_ccs_symmetric_rejects_trailing_garbage() {
        Credential::parse_ccs_symmetric(CRED_PSK_16_TRAILING_GARBAGE).unwrap_err();
    }

    #[test]
    fn test_parse_ccs_symmetric_rejects_kty_after_k() {
        Credential::parse_ccs_symmetric(CRED_PSK_16_KTY_LAST).unwrap_err();
    }

    #[test]
    fn test_parse_ccs_symmetric_rejects_empty_psk() {
        Credential::parse_ccs_symmetric(CRED_PSK_EMPTY).unwrap_err();
    }
}

/// The CCS encoding this implementation defines for post-quantum credentials.
///
/// The draft does not specify one (gap D8); this is our proposal, and these tests are what
/// pin it. See `pq_edhoc_section3.md` for the rationale and the alternatives considered.
#[cfg(feature = "pq")]
#[cfg(test)]
mod test_pq {
    use super::*;
    use hexlit::hex;

    /// Builds
    ///
    /// ```text
    /// { 8 (cnf): { 1: { 1 (kty): 7 (AKP), 2 (kid): h'2b',
    ///                  -1 (pub): bstr .size 1312,   ; ML-DSA-44 verification key
    ///                  -2:       bstr .size 800 } } } ; ML-KEM-512 encapsulation key
    /// ```
    fn build_pq_ccs(kem: Option<&[u8]>, dsa: Option<&[u8]>) -> BufferCred {
        let entries = 2 + u8::from(dsa.is_some()) + u8::from(kem.is_some());

        let mut out = BufferCred::new();
        out.extend_from_slice(&[0xa1, 0x08, 0xa1, 0x01]).unwrap();
        out.push(0xa0 | entries).unwrap();
        out.extend_from_slice(&[0x01, COSE_KTY_AKP]).unwrap();
        out.extend_from_slice(&[0x02, 0x41, 0x2b]).unwrap();
        for (label, key) in [(0x20u8, dsa), (0x21u8, kem)] {
            if let Some(key) = key {
                out.push(label).unwrap();
                out.extend_from_slice(&[0x59, (key.len() >> 8) as u8, key.len() as u8])
                    .unwrap();
                out.extend_from_slice(key).unwrap();
            }
        }
        out
    }

    /// The whole CCS is ~2.1 kB, so it needs `max_cred_len_4096`.
    fn buffers_are_big_enough() -> bool {
        MAX_CRED_LEN >= 4096
    }

    fn sample_dsa() -> BytesPqVerifyKey {
        core::array::from_fn(|i| (i % 251) as u8)
    }

    fn sample_kem() -> BytesKemEncapsKey {
        core::array::from_fn(|i| (i % 241) as u8)
    }

    #[test]
    fn test_parse_pq_ccs_both_keys() {
        if !buffers_are_big_enough() {
            return;
        }
        let (kem, dsa) = (sample_kem(), sample_dsa());
        let ccs = build_pq_ccs(Some(&kem), Some(&dsa));

        let cred = Credential::parse_ccs(ccs.as_slice()).unwrap();
        assert!(
            matches!(cred.key, CredentialKey::MlKemMlDsa { kem: k, dsa: d } if k == kem && d == dsa)
        );
        assert_eq!(cred.kem_public_key().unwrap(), kem);
        assert_eq!(cred.dsa_public_key().unwrap(), dsa);
        assert_eq!(cred.public_key(), None);
        assert_eq!(cred.kid.unwrap().as_slice(), &[0x2b]);
    }

    #[test]
    fn test_parse_pq_ccs_single_key() {
        if !buffers_are_big_enough() {
            return;
        }
        let (kem, dsa) = (sample_kem(), sample_dsa());

        let cred = Credential::parse_ccs(build_pq_ccs(None, Some(&dsa)).as_slice()).unwrap();
        assert!(matches!(cred.key, CredentialKey::MlDsa(d) if d == dsa));
        assert_eq!(cred.dsa_public_key().unwrap(), dsa);
        assert_eq!(cred.kem_public_key(), None);

        let cred = Credential::parse_ccs(build_pq_ccs(Some(&kem), None).as_slice()).unwrap();
        assert!(matches!(cred.key, CredentialKey::MlKem(k) if k == kem));
        assert_eq!(cred.kem_public_key().unwrap(), kem);
        assert_eq!(cred.dsa_public_key(), None);
    }

    #[test]
    fn test_parse_pq_ccs_rejects_keyless_and_malformed() {
        if !buffers_are_big_enough() {
            return;
        }
        // Neither key present: authenticates nothing.
        assert!(Credential::parse_ccs(build_pq_ccs(None, None).as_slice()).is_err());

        // Wrong length for the ML-DSA key.
        let short = [0u8; 64];
        assert!(Credential::parse_ccs(build_pq_ccs(None, Some(&short)).as_slice()).is_err());

        // A key parameter before kty cannot be interpreted, and must not be guessed at.
        let mut no_kty = BufferCred::new();
        no_kty
            .extend_from_slice(&[0xa1, 0x08, 0xa1, 0x01, 0xa1, 0x20])
            .unwrap();
        let dsa = sample_dsa();
        no_kty.extend_from_slice(&[0x59, 0x05, 0x20]).unwrap();
        no_kty.extend_from_slice(&dsa).unwrap();
        assert!(Credential::parse_ccs(no_kty.as_slice()).is_err());
    }

    #[test]
    fn test_new_ccs_pq_requires_a_key() {
        assert!(Credential::new_ccs_pq(BufferCred::new(), None, None).is_err());
    }

    /// Classical EC2 credentials must keep parsing exactly as before.
    #[test]
    fn test_ec2_unaffected() {
        // Same RFC 9529 credential as `test::CRED_TV`.
        const EC2_CCS: &[u8] = &hex!("a2026b6578616d706c652e65647508a101a501020241322001215820bbc34960526ea4d32e940cad2a234148ddc21791a12afbcbac93622046dd44f02258204519e257236b2a0ce2023f0931f1f386ca7afda64fcde0108c224c51eabf6072");
        let cred = Credential::parse_ccs(EC2_CCS).unwrap();
        assert!(cred.public_key().is_some());
        assert_eq!(cred.kem_public_key(), None);
        assert_eq!(cred.dsa_public_key(), None);
    }
}
