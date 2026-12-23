use super::{
    compute_prk_4e3m_psk, compute_salt_4e3m, compute_th_3, compute_th_4, decrypt_message_3,
    encode_ciphertext_3a, encode_plaintext_2, encode_plaintext_3, encrypt_decrypt_ciphertext_3a,
    encrypt_message_3, DecodedMessage2, ParsedMessage3, PreparedMessage2, PreparedMessage3,
    Th4Input, VerifiedMessage2, VerifiedMessage3,
};
use crate::state::{
    ParsedM3Psk, ParsedMessage2Details, ProcessedM2, ProcessedM2MethodSpecifics, ProcessingM2,
    ProcessingM2MethodSpecifics, ProcessingM3, ProcessingM3MethodSpecifics, WaitM3,
    WaitM3MethodSpecifics,
};
use lakers_shared::crypto::Cal;
use lakers_shared::{
    decode_plaintext_2_psk, decode_plaintext_3_psk, parse_message_3, BufferCiphertext3,
    BufferMessage3, BufferPlaintext2, BytesHashLen, CBORDecoder, ConnId, Credential, CredentialKey,
    CredentialTransfer, EadItems, IdCred, LAKEError,
};

#[hax_lib::requires(cred_r.invariant() && c_r.invariant() && ead_2.invariant())]
#[hax_lib::ensures(|res| match res {
    Ok(prepared) => prepared.invariant(),
    Err(_) => true,
})]
pub(crate) fn r_prepare_message_2_psk<C: Cal>(
    crypto: &mut C,
    cred_r: Credential,
    c_r: ConnId,
    ead_2: &EadItems,
    th_2: &BytesHashLen,
    prk_2e: &BytesHashLen,
) -> Result<PreparedMessage2, LAKEError> {
    // compute ciphertext_2
    let plaintext_2 = encode_plaintext_2(c_r, None, &ead_2)?;

    // step is actually from processing of message_3
    // but we do it here to avoid storing plaintext_2 in State
    let th_3 = compute_th_3(crypto, &th_2, &plaintext_2, None);

    Ok(PreparedMessage2 {
        plaintext_2,
        prk_3e2m: *prk_2e,
        th_3,
        method_specifics: WaitM3MethodSpecifics::Psk { cred_r },
    })
}

/// Decrypts the outer layer of a PSK message_3, which has the identifier of the PSK.
#[hax_lib::requires(state.invariant() && message_3.invariant() && cred_r.invariant())]
#[hax_lib::ensures(|res| match res {
    Ok(parsed) => parsed.invariant(),
    Err(_) => true,
})]
pub(crate) fn r_parse_message_3_psk<C: Cal>(
    state: &WaitM3,
    crypto: &mut C,
    message_3: &BufferMessage3,
    cred_r: &Credential,
) -> Result<ParsedM3Psk, LAKEError> {
    let res = parse_message_3(message_3)?;
    let plaintext_3a = encrypt_decrypt_ciphertext_3a(crypto, &state.prk_3e2m, &state.th_3, &res);
    let mut decoder = CBORDecoder::new(plaintext_3a.as_slice());
    let id_cred_psk_encoded = decoder
        .any_as_encoded()
        .map_err(|_| LAKEError::ParsingError)?;
    let id_cred_psk = IdCred::from_encoded_value(id_cred_psk_encoded)?;
    // ID_CRED_PSK must merely *identify* a PSK we already hold; it may never carry the credential
    // by value. Such a message would put the shared secret itself on the wire, and accepting it
    // would let the peer pick the key this handshake authenticates with. Checked here, before the
    // application looks up the credential, so that its lookup cannot reintroduce the problem;
    // `IdCred::get_ccs` enforces the same rule for direct callers of the credential lookup helpers.
    if !id_cred_psk.reference_only()? {
        return Err(LAKEError::WrongCredentialType);
    }
    let ciphertext_3b_bytes = decoder
        .remaining_buffer()
        .map_err(|_| LAKEError::ParsingError)?;

    let mut ciphertext_3b = BufferCiphertext3::new();
    ciphertext_3b
        .fill_with_slice(ciphertext_3b_bytes)
        .map_err(|_| LAKEError::ParsingError)?;

    Ok(ParsedM3Psk {
        y: state.y,
        prk_3e2m: state.prk_3e2m,
        th_3: state.th_3,
        cred_r: cred_r.clone(),
        id_cred_psk,
        ciphertext_3b,
    })
}

/// Decrypts the inner layer of a PSK message_3, with the PSK in `cred_i`.
#[hax_lib::requires(state.invariant() && cred_i.invariant())]
#[hax_lib::ensures(|res| match res {
    Ok(parsed) => parsed.invariant(),
    Err(_) => true,
})]
pub(crate) fn r_decrypt_message_3_psk<C: Cal>(
    state: &ParsedM3Psk,
    crypto: &mut C,
    cred_i: &Credential,
) -> Result<ParsedMessage3, LAKEError> {
    let salt_4e3m = compute_salt_4e3m(crypto, &state.prk_3e2m, &state.th_3);
    let prk_4e3m = match &cred_i.key {
        CredentialKey::Symmetric(psk) => compute_prk_4e3m_psk(crypto, &salt_4e3m, psk),
        _ => return Err(LAKEError::UnsupportedMethod),
    };

    let plaintext_3b = decrypt_message_3(
        crypto,
        &prk_4e3m,
        &state.th_3,
        &state.ciphertext_3b,
        Some((
            state.id_cred_psk.as_encoded_value(),
            cred_i.bytes.as_slice(),
            state.cred_r.bytes.as_slice(),
        )),
    )?;

    let ead_3 = decode_plaintext_3_psk(&plaintext_3b)?;

    Ok(ParsedMessage3 {
        method_specifics: ProcessingM3MethodSpecifics::Psk {
            id_cred_psk: state.id_cred_psk.clone(),
            cred_r: state.cred_r.clone(),
        },
        id_cred: state.id_cred_psk.clone(),
        plaintext_3: plaintext_3b, // NOTE: this is needed for th_4, which needs valid_cred_i, which is only available at the 'verify' step
        ead_3,
    })
}

#[hax_lib::requires(state.invariant() && valid_cred_i.invariant() && id_cred_psk.invariant() && cred_r.invariant())]
#[hax_lib::ensures(|_| true)]
pub(crate) fn r_verify_message_3_psk<C: Cal>(
    state: &ProcessingM3,
    crypto: &mut C,
    valid_cred_i: Credential,
    id_cred_psk: &IdCred,
    cred_r: &Credential,
    salt_4e3m: &BytesHashLen,
) -> Result<VerifiedMessage3, LAKEError> {
    let prk_4e3m = match valid_cred_i.key {
        CredentialKey::Symmetric(psk) => compute_prk_4e3m_psk(crypto, &salt_4e3m, &psk),
        // FIXME: find a good definition of error
        _ => return Err(LAKEError::UnsupportedMethod),
    };

    let th_4 = compute_th_4(
        crypto,
        &state.th_3,
        valid_cred_i.bytes.as_slice(),
        Th4Input::Psk {
            id_cred: id_cred_psk.as_encoded_value(),
            cred_r: cred_r.bytes.as_slice(),
            plaintext_3b: &state.plaintext_3,
        },
    );
    Ok(VerifiedMessage3 { prk_4e3m, th_4 })
}

#[hax_lib::requires(plaintext_2.invariant())]
#[hax_lib::ensures(|res| match res {
    Ok(decoded) => decoded.invariant(),
    Err(_) => true,
})]
pub(crate) fn i_parse_message_2_psk(
    plaintext_2: &BufferPlaintext2,
) -> Result<DecodedMessage2, LAKEError> {
    let (c_r, ead_2) = decode_plaintext_2_psk(plaintext_2)?;

    Ok(DecodedMessage2 {
        method_specifics: ProcessingM2MethodSpecifics::Psk {},
        c_r,
        parsed_details: ParsedMessage2Details::Psk {},
        ead_2,
    })
}

#[hax_lib::requires(state.invariant() && valid_cred_r.invariant())]
#[hax_lib::ensures(|res| match res {
    Ok(verified) => verified.invariant(),
    Err(_) => true,
})]
pub(crate) fn i_verify_message_2_psk<C: Cal>(
    state: &ProcessingM2,
    crypto: &mut C,
    valid_cred_r: Credential,
) -> Result<VerifiedMessage2<C>, LAKEError> {
    let prk_3e2m = state.prk_2e;

    let th_3 = compute_th_3(crypto, &state.th_2, &state.plaintext_2, None);
    // message 3 processing
    let salt_4e3m = compute_salt_4e3m(crypto, &prk_3e2m, &th_3);

    let psk = match &valid_cred_r.key {
        CredentialKey::Symmetric(psk) => psk,
        // FIXME: find a good definition of error
        _ => return Err(LAKEError::UnsupportedMethod),
    };

    let prk_4e3m = compute_prk_4e3m_psk(crypto, &salt_4e3m, &psk);

    Ok(VerifiedMessage2 {
        method_specifics: ProcessedM2MethodSpecifics::Psk {
            cred_r: valid_cred_r,
        },
        prk_3e2m,
        prk_4e3m,
        th_3,
    })
}

#[hax_lib::requires(state.invariant() && cred_i.invariant() && ead_3.invariant())]
#[hax_lib::ensures(|res| match res {
    Ok(prepared) => prepared.invariant(),
    Err(_) => true,
})]
pub(crate) fn i_prepare_message_3_psk<C: Cal>(
    state: &ProcessedM2<C>,
    crypto: &mut C,
    cred_i: Credential,
    cred_transfer: CredentialTransfer,
    ead_3: &EadItems,
) -> Result<PreparedMessage3, LAKEError> {
    let id_cred_psk = match cred_transfer {
        CredentialTransfer::ByValue => cred_i.by_value()?,
        CredentialTransfer::ByReference => cred_i.by_kid()?,
    };

    let cred_r = match &state.method_specifics {
        ProcessedM2MethodSpecifics::Psk { cred_r } => cred_r,
        // FIXME: find a good definition of error
        _ => return Err(LAKEError::UnsupportedMethod),
    };

    let mut message_3: BufferMessage3 = BufferMessage3::new();

    let plaintext_3 = encode_plaintext_3(None, &ead_3)?;
    let ciphertext_3b = encrypt_message_3(
        crypto,
        &state.prk_4e3m,
        &state.th_3,
        &plaintext_3,
        Some((
            id_cred_psk.as_encoded_value(),
            cred_i.bytes.as_slice(),
            cred_r.bytes.as_slice(),
        )),
    )?;
    // compute ciphertext_3a
    let pt_3a = id_cred_psk.as_encoded_value();
    let mut ct_3a: BufferCiphertext3 = BufferCiphertext3::new();
    ct_3a
        .extend_from_slice(pt_3a)
        .map_err(|_| LAKEError::EncodingError)?;
    ct_3a
        .extend_from_slice(ciphertext_3b.as_slice())
        .map_err(|_| LAKEError::EncodingError)?;
    let ciphertext_3a = encrypt_decrypt_ciphertext_3a(crypto, &state.prk_3e2m, &state.th_3, &ct_3a);
    // CBOR encoding of ct_3a
    let encoded_ciphertext_3a = encode_ciphertext_3a(ciphertext_3a)?;
    //compute message_3
    message_3
        .extend_from_slice(encoded_ciphertext_3a.as_slice())
        .map_err(|_| LAKEError::EncodingError)?;
    let th_4 = compute_th_4(
        crypto,
        &state.th_3,
        cred_i.bytes.as_slice(),
        Th4Input::Psk {
            id_cred: id_cred_psk.as_encoded_value(),
            cred_r: cred_r.bytes.as_slice(),
            plaintext_3b: &plaintext_3,
        },
    );
    Ok(PreparedMessage3 { message_3, th_4 })
}
