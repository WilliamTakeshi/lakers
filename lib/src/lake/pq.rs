//! Post-quantum authentication, per draft-papon-lake-pq-edhoc §3.
//!
//! A fourth sibling to [`sig`](super::sig), [`stat`](super::stat) and [`psk`](super::psk),
//! exposing the same protocol-step functions and returning the same intermediate structs.
//!
//! Unlike those three, one module covers all four §3 variants. The draft's variants are
//! exactly the four useful points in the cross product of
//! [`PqAuthMode`]`{ Sign, Kem, KemSign }` per role, so each function takes the mode of the
//! role it is acting for rather than there being a module per variant.
//!
//! # Which PRK keys the MAC
//!
//! The draft signs different things in different variants -- `PLAINTEXT_2` raw in §3.2/§3.5, a
//! `MAC_2` in §3.3 -- and that is forced rather than arbitrary. A Responder authenticating by
//! KEM cannot key `MAC_2` with `PRK_3e2m` at message_2, because `ss_R` does not exist until
//! the Initiator encapsulates and sends `kem.ct_R` in message_3.
//!
//! This implementation keeps RFC 9528's COSE `Sig_structure` over a hash-length MAC in every
//! variant, and varies only *which* PRK keys that MAC: the most-derived one actually available
//! to the signer at that point. For message_2 that is `PRK_2e` when the Responder uses a KEM
//! and `PRK_3e2m` otherwise. See `pq_edhoc_section3.md` §4.
//!
//! # Randomness
//!
//! ML-KEM encapsulation and ML-DSA signing are randomised, and a [`Cal`] has no random number
//! generator, so the functions that perform them also take a [`TryCryptoRng`].

use super::{
    compute_mac_2, compute_mac_3, compute_salt_3e2m, compute_salt_4e3m, compute_th_3, compute_th_4,
    decrypt_message_3, decrypt_message_4, encode_plaintext_2, encode_plaintext_3,
    encode_plaintext_4, encode_sig_structure, encrypt_message_3_pq, encrypt_message_4_pq,
    strip_kem_ct, DecodedMessage2, ParsedMessage3, PreparedMessage2, PreparedMessage3, Th4Input,
    VerifiedMessage2, VerifiedMessage3,
};
use lakers_shared::crypto::{
    hkdf_extract, kem_decapsulate, kem_encapsulate, mldsa_sign, verify_signature, Cal, TryCryptoRng,
};
use lakers_shared::{
    decode_plaintext_2_sig, decode_plaintext_3_sig, decode_plaintext_4, BufferMessage3,
    BufferMessage4, BufferPlaintext2, BufferSignature, BytesHashLen, BytesKemDecapsKey,
    BytesKemEncapsKey, BytesMacSig, BytesPqSignKey, BytesPqVerifyKey, ConnId, Credential,
    CredentialKey, CredentialTransfer, EadItems, LAKEError, LAKESuite, ParsedMessage2Details,
    PqAuthMode, PqMessage4I, PqMessage4R, ProcessedM2, ProcessedM2MethodSpecifics, ProcessedM3,
    ProcessingM2, ProcessingM2MethodSpecifics, ProcessingM3, ProcessingM3MethodSpecifics, WaitM3,
    WaitM3MethodSpecifics, WaitM4,
};

const SUITE: LAKESuite = LAKESuite::PqCipherSuite;

/// A peer's public key material, split out of its credential according to its mode.
///
/// A mode/credential disagreement is caught here rather than deeper in: a peer that is
/// supposed to sign but whose credential carries no ML-DSA key cannot authenticate at all.
/// Both roles use this -- nothing about it is role-specific.
fn credential_keys(
    cred: &Credential,
    mode: PqAuthMode,
) -> Result<(Option<BytesKemEncapsKey>, Option<BytesPqVerifyKey>), LAKEError> {
    let (kem, dsa) = match cred.key {
        CredentialKey::MlKem(kem) => (Some(kem), None),
        CredentialKey::MlDsa(dsa) => (None, Some(dsa)),
        CredentialKey::MlKemMlDsa { kem, dsa } => (Some(kem), Some(dsa)),
        // FIXME: not an error so much as a lack of agreement between peers.
        _ => return Err(LAKEError::UnsupportedMethod),
    };

    if (mode.uses_kem() && kem.is_none()) || (mode.signs() && dsa.is_none()) {
        return Err(LAKEError::UnsupportedMethod);
    }

    Ok((kem, dsa))
}

/// Build the Responder's message_2 plaintext.
///
/// `prk_2e` is both the keying material for `MAC_2` and what the Responder carries forward:
/// when it authenticates by KEM it has nothing more derived yet.
#[allow(clippy::too_many_arguments)]
pub(crate) fn r_prepare_message_2_pq(
    crypto: &mut (impl Cal + TryCryptoRng),
    cred_r: Credential,
    dsa_sk: Option<&BytesPqSignKey>,
    kem_dk: Option<&BytesKemDecapsKey>,
    c_r: ConnId,
    cred_transfer: CredentialTransfer,
    ead_2: &EadItems,
    th_2: &BytesHashLen,
    prk_2e: &BytesHashLen,
    i_mode: PqAuthMode,
    r_mode: PqAuthMode,
) -> Result<PreparedMessage2, LAKEError> {
    credential_keys(&cred_r, r_mode)?;

    // A Responder that authenticates by KEM alone (§3.4) sends no signature here.
    if !r_mode.signs() {
        return Err(LAKEError::UnsupportedMethod);
    }
    let dsa_sk = dsa_sk.ok_or(LAKEError::MissingIdentity)?;

    let id_cred_r = match cred_transfer {
        CredentialTransfer::ByValue => cred_r.by_value()?,
        CredentialTransfer::ByReference => cred_r.by_kid()?,
    };

    let mac_2: BytesMacSig = compute_mac_2(
        crypto,
        prk_2e,
        c_r,
        id_cred_r.as_full_value(),
        cred_r.bytes.as_slice(),
        th_2,
        ead_2,
    )?;

    let sig_structure = encode_sig_structure(
        id_cred_r.as_full_value(),
        th_2,
        cred_r.bytes.as_slice(),
        ead_2,
        &mac_2,
    )?;
    let signature_2: BufferSignature = mldsa_sign(crypto, dsa_sk, sig_structure.as_slice())?;

    let plaintext_2 = encode_plaintext_2(
        c_r,
        Some((id_cred_r.as_encoded_value(), &signature_2.into())),
        ead_2,
    )?;
    let th_3 = compute_th_3(crypto, th_2, &plaintext_2, Some(cred_r.bytes.as_slice()));

    Ok(PreparedMessage2 {
        plaintext_2,
        // Not PRK_3e2m: when the Responder uses a KEM that does not exist yet. The Pq
        // method-specifics below carry PRK_2e explicitly for message_3 to derive from.
        prk_3e2m: *prk_2e,
        th_3,
        method_specifics: WaitM3MethodSpecifics::Pq {
            i_mode,
            r_mode,
            prk_2e: *prk_2e,
            th_2: *th_2,
            kem_dk: kem_dk.copied(),
        },
    })
}

/// Decrypt and decode message_3, deriving `PRK_3e2m` from its `kem.ct_R` prefix first, and
/// return that `PRK_3e2m` alongside: `WaitM3` held `PRK_2e` in its place.
///
/// This is the Responder's half of the step the Initiator took in
/// [`i_verify_message_2_pq`]: it is only now, one message later, that `ss_R` reaches the role
/// whose static key defines it.
///
/// Note what ML-KEM's implicit rejection means here: decapsulation never reports failure, it
/// returns an unpredictable shared secret for a bad ciphertext. A tampered `kem.ct_R` is
/// therefore caught by the AEAD tag on CIPHERTEXT_3, not by decapsulation, and surfaces as
/// [`LAKEError::MacVerificationFailed`].
pub(crate) fn r_parse_message_3_pq(
    state: &WaitM3,
    crypto: &mut impl Cal,
    message_3: &BufferMessage3,
) -> Result<(ParsedMessage3, BytesHashLen), LAKEError> {
    let WaitM3MethodSpecifics::Pq {
        i_mode,
        r_mode,
        prk_2e,
        th_2,
        kem_dk,
    } = &state.method_specifics
    else {
        // FIXME: not an error so much as a lack of agreement between peers.
        return Err(LAKEError::UnsupportedMethod);
    };

    let (prk_3e2m, ciphertext_part) = if r_mode.uses_kem() {
        let kem_dk = kem_dk.as_ref().ok_or(LAKEError::MissingIdentity)?;
        let (kem_ct_r, rest) = strip_kem_ct(message_3)?;
        let ss_r = kem_decapsulate(kem_dk, &kem_ct_r);
        let salt_3e2m = compute_salt_3e2m(crypto, prk_2e, th_2);
        (hkdf_extract(crypto, &salt_3e2m, &ss_r), rest)
    } else {
        // §3.3: the Responder only signs, so the ladder passed through at message_2 and
        // message_3 has RFC 9528's shape.
        (*prk_2e, message_3.clone())
    };

    let plaintext_3 = decrypt_message_3(crypto, &prk_3e2m, &state.th_3, &ciphertext_part, None)?;

    // Every §3 variant has the Initiator sign message_3, whether or not it also uses a KEM.
    let (id_cred_i, signature_3, ead_3) = decode_plaintext_3_sig(&plaintext_3, SUITE)?;

    Ok((
        ParsedMessage3 {
            method_specifics: ProcessingM3MethodSpecifics::Pq {
                i_mode: *i_mode,
                signature_3,
                id_cred_i: id_cred_i.clone(),
            },
            id_cred: id_cred_i,
            plaintext_3,
            ead_3,
        },
        prk_3e2m,
    ))
}

pub(crate) fn i_parse_message_2_pq(
    plaintext_2: &BufferPlaintext2,
    i_mode: PqAuthMode,
    r_mode: PqAuthMode,
) -> Result<DecodedMessage2, LAKEError> {
    if !r_mode.signs() {
        return Err(LAKEError::UnsupportedMethod);
    }

    let (c_r, id_cred_r, signature_2, ead_2) = decode_plaintext_2_sig(plaintext_2, SUITE)?;
    Ok(DecodedMessage2 {
        method_specifics: ProcessingM2MethodSpecifics::Pq {
            i_mode,
            r_mode,
            signature_2,
            id_cred_r: id_cred_r.clone(),
        },
        c_r,
        parsed_details: ParsedMessage2Details::Pq { id_cred_r },
        ead_2,
    })
}

/// Verify the Responder and take the Initiator's half of the static KEM step.
///
/// The encapsulation happens here rather than at message_3 because this is the first moment
/// the Initiator knows `ID_CRED_R`, and therefore the Responder's static KEM key. The
/// resulting ciphertext has to be carried forward and sent in message_3.
pub(crate) fn i_verify_message_2_pq(
    state: &ProcessingM2,
    crypto: &mut (impl Cal + TryCryptoRng),
    valid_cred_r: Credential,
    identity_mode: PqAuthMode,
) -> Result<VerifiedMessage2, LAKEError> {
    let (i_mode, r_mode, signature_2, id_cred_r) = match &state.method_specifics {
        ProcessingM2MethodSpecifics::Pq {
            i_mode,
            r_mode,
            signature_2,
            id_cred_r,
        } => (*i_mode, *r_mode, signature_2, id_cred_r),
        // FIXME: the error is not accurate. It is a lack of agreement between peers.
        _ => return Err(LAKEError::UnsupportedMethod),
    };

    // The Initiator's own identity has to supply exactly the mode the method names for it.
    if identity_mode != i_mode {
        return Err(LAKEError::MissingIdentity);
    }

    let (kem_pk, dsa_pk) = credential_keys(&valid_cred_r, r_mode)?;

    if let Some(dsa_pk) = dsa_pk.filter(|_| r_mode.signs()) {
        // Keyed by PRK_2e, not PRK_3e2m: see the module comment.
        let mac_2: BytesMacSig = compute_mac_2(
            crypto,
            &state.prk_2e,
            state.c_r,
            id_cred_r.as_full_value(),
            valid_cred_r.bytes.as_slice(),
            &state.th_2,
            &state.ead_2,
        )?;

        let sig_structure = encode_sig_structure(
            id_cred_r.as_full_value(),
            &state.th_2,
            valid_cred_r.bytes.as_slice(),
            &state.ead_2,
            &mac_2,
        )?;
        verify_signature(
            crypto,
            SUITE,
            &dsa_pk,
            sig_structure.as_slice(),
            signature_2.as_slice(),
        )?;
    }

    let (prk_3e2m, kem_ct_r) = match kem_pk.filter(|_| r_mode.uses_kem()) {
        Some(kem_pk) => {
            let (ss_r, ct_r) = kem_encapsulate(crypto, &kem_pk);
            let salt_3e2m = compute_salt_3e2m(crypto, &state.prk_2e, &state.th_2);
            (hkdf_extract(crypto, &salt_3e2m, &ss_r), Some(ct_r))
        }
        // The Responder only signs, so the ladder passes through, as in RFC 9528.
        None => (state.prk_2e, None),
    };

    let th_3 = compute_th_3(
        crypto,
        &state.th_2,
        &state.plaintext_2,
        Some(valid_cred_r.bytes.as_slice()),
    );

    Ok(VerifiedMessage2 {
        method_specifics: ProcessedM2MethodSpecifics::Pq { i_mode, kem_ct_r },
        prk_3e2m,
        // PRK_3e2m either way, but for two different reasons. §3.2's Initiator signs, so
        // PRK_4e3m *equals* PRK_3e2m exactly as in RFC 9528's signature methods. An Initiator
        // that uses a KEM has no PRK_4e3m at all until message_4 delivers ss_I, and PRK_3e2m is
        // simply the most-derived PRK it has for keying MAC_3.
        prk_4e3m: prk_3e2m,
        th_3,
    })
}

/// Sign `MAC_3` with ML-DSA and send it, with `kem.ct_R` in front when the Responder
/// authenticates by KEM.
///
/// The MAC is keyed by `state.prk_4e3m`, which holds the most-derived PRK the Initiator has.
/// That is the real `PRK_4e3m` when the Initiator only signs (§3.2), and `PRK_3e2m` when it
/// also uses a KEM, because `ss_I` is still a message away. In that case everything message_4
/// will need to finish the ladder is returned as well.
pub(crate) fn i_prepare_message_3_pq(
    state: &ProcessedM2,
    crypto: &mut (impl Cal + TryCryptoRng),
    cred_i: Credential,
    cred_transfer: CredentialTransfer,
    dsa_sk: &BytesPqSignKey,
    kem_dk: Option<&BytesKemDecapsKey>,
    ead_3: &EadItems,
) -> Result<(PreparedMessage3, Option<PqMessage4I>), LAKEError> {
    let ProcessedM2MethodSpecifics::Pq { i_mode, kem_ct_r } = &state.method_specifics else {
        // FIXME: not an error so much as a lack of agreement between peers.
        return Err(LAKEError::UnsupportedMethod);
    };

    // An Initiator that authenticates by KEM cannot finish its ladder here: PRK_4e3m needs
    // ss_I, which arrives in message_4's kem.ct_I. SALT_4e3m, computable now, and the
    // decapsulation key are packed up and carried.
    let pq_message_4 = if i_mode.uses_kem() {
        Some(PqMessage4I {
            salt_4e3m: compute_salt_4e3m(crypto, &state.prk_3e2m, &state.th_3),
            kem_dk: *kem_dk.ok_or(LAKEError::MissingIdentity)?,
        })
    } else {
        None
    };

    let id_cred_i = match cred_transfer {
        CredentialTransfer::ByValue => cred_i.by_value()?,
        CredentialTransfer::ByReference => cred_i.by_kid()?,
    };

    let mac_3: BytesMacSig = compute_mac_3(
        crypto,
        &state.prk_4e3m,
        &state.th_3,
        id_cred_i.as_full_value(),
        cred_i.bytes.as_slice(),
        ead_3,
    )?;

    let sig_structure = encode_sig_structure(
        id_cred_i.as_full_value(),
        &state.th_3,
        cred_i.bytes.as_slice(),
        ead_3,
        &mac_3,
    )?;
    let signature_3: BufferSignature = mldsa_sign(crypto, dsa_sk, sig_structure.as_slice())?;

    let plaintext_3 = encode_plaintext_3(
        Some((id_cred_i.as_encoded_value(), &signature_3.into())),
        ead_3,
    )?;
    let message_3 = encrypt_message_3_pq(
        crypto,
        &state.prk_3e2m,
        &state.th_3,
        &plaintext_3,
        kem_ct_r.as_ref(),
    )?;

    let th_4 = compute_th_4(
        crypto,
        &state.th_3,
        cred_i.bytes.as_slice(),
        Th4Input::Stat {
            plaintext_3: &plaintext_3,
        },
    );

    Ok((PreparedMessage3 { message_3, th_4 }, pq_message_4))
}

/// Verify `SIGNATURE_3` and close the transcript.
///
/// `TH_4` is `H(TH_3, PLAINTEXT_3, CRED_I)`, reused verbatim from the classical signature
/// path: `CRED_I` rather than `ID_CRED_I`, which is divergence D4 in `pq_edhoc_section3.md`.
pub(crate) fn r_verify_message_3_pq(
    state: &ProcessingM3,
    crypto: &mut impl Cal,
    valid_cred_i: Credential,
) -> Result<(VerifiedMessage3, Option<PqMessage4R>), LAKEError> {
    let ProcessingM3MethodSpecifics::Pq {
        i_mode,
        signature_3,
        id_cred_i,
    } = &state.method_specifics
    else {
        // FIXME: not an error so much as a lack of agreement between peers.
        return Err(LAKEError::UnsupportedMethod);
    };

    // The mirror of the Initiator's position: with a KEM in play PRK_4e3m is not derivable
    // until message_4 has carried kem.ct_I, so MAC_3 is keyed by PRK_3e2m -- which is also
    // what the field holds for §3.2, where the two are equal anyway.
    let prk_4e3m = state.prk_3e2m;

    let (kem_pk, dsa_pk) = credential_keys(&valid_cred_i, *i_mode)?;
    let dsa_pk = dsa_pk.ok_or(LAKEError::UnsupportedMethod)?;

    // CRED_I is only known now, so this is the first point the Responder can know which key
    // to encapsulate to in message_4.
    let pq_message_4 = if i_mode.uses_kem() {
        Some(PqMessage4R {
            salt_4e3m: compute_salt_4e3m(crypto, &state.prk_3e2m, &state.th_3),
            kem_ek: kem_pk.ok_or(LAKEError::UnsupportedMethod)?,
        })
    } else {
        None
    };

    let mac_3: BytesMacSig = compute_mac_3(
        crypto,
        &prk_4e3m,
        &state.th_3,
        id_cred_i.as_full_value(),
        valid_cred_i.bytes.as_slice(),
        &state.ead_3,
    )?;

    let sig_structure = encode_sig_structure(
        id_cred_i.as_full_value(),
        &state.th_3,
        valid_cred_i.bytes.as_slice(),
        &state.ead_3,
        &mac_3,
    )?;
    verify_signature(
        crypto,
        SUITE,
        &dsa_pk,
        sig_structure.as_slice(),
        signature_3.as_slice(),
    )?;

    let th_4 = compute_th_4(
        crypto,
        &state.th_3,
        valid_cred_i.bytes.as_slice(),
        Th4Input::Stat {
            plaintext_3: &state.plaintext_3,
        },
    );

    Ok((VerifiedMessage3 { prk_4e3m, th_4 }, pq_message_4))
}

/// Encapsulate to the Initiator's static KEM key, finish the ladder, and send `kem.ct_I`.
///
/// This is the Responder's last act and the mirror of what the Initiator did for `kem.ct_R` at
/// message_2: `PRK_4e3m = Extract(SALT_4e3m, ss_I)`, and only then is `PRK_out` derivable by
/// either side.
pub(crate) fn r_prepare_message_4_pq(
    state: &ProcessedM3,
    crypto: &mut (impl Cal + TryCryptoRng),
    pq: &PqMessage4R,
    ead_4: &EadItems,
) -> Result<(BytesHashLen, BufferMessage4), LAKEError> {
    let (ss_i, kem_ct_i) = kem_encapsulate(crypto, &pq.kem_ek);
    let prk_4e3m = hkdf_extract(crypto, &pq.salt_4e3m, &ss_i);

    let plaintext_4 = encode_plaintext_4(ead_4)?;
    let message_4 = encrypt_message_4_pq(
        crypto,
        &prk_4e3m,
        &state.th_4,
        &plaintext_4,
        Some(&kem_ct_i),
    )?;

    Ok((prk_4e3m, message_4))
}

/// Decapsulate `kem.ct_I`, finish the ladder, and only then decrypt CIPHERTEXT_4.
///
/// As at message_3, ML-KEM's implicit rejection means a tampered `kem.ct_I` is caught by the
/// AEAD tag rather than by decapsulation.
pub(crate) fn i_process_message_4_pq(
    state: &WaitM4,
    crypto: &mut impl Cal,
    pq: &PqMessage4I,
    message_4: &BufferMessage4,
) -> Result<(BytesHashLen, EadItems), LAKEError> {
    let (kem_ct_i, ciphertext_part) = strip_kem_ct(message_4)?;
    let ss_i = kem_decapsulate(&pq.kem_dk, &kem_ct_i);
    let prk_4e3m = hkdf_extract(crypto, &pq.salt_4e3m, &ss_i);

    let plaintext_4 = decrypt_message_4(crypto, &prk_4e3m, &state.th_4, &ciphertext_part)?;
    let ead_4 = decode_plaintext_4(&plaintext_4)?;

    Ok((prk_4e3m, ead_4))
}
