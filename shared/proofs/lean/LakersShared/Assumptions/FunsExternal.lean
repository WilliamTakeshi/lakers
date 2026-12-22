-- [lakers_shared]: external functions.
-- Seeded by hax from Extraction/FunsExternal_Template.lean: fill the holes.
-- hax never modifies this file; after re-extraction, compare it against the
-- regenerated template to see what changed.
module
public import Aeneas
public import CoreModels
public import LakersShared.Extraction.Types
@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048
open lakers_shared

/-- [lakers_shared::buffer::{impl core::fmt::Debug for lakers_shared::buffer::LakeBufferError}::fmt] -/
def buffer.LakeBufferError.Insts.CoreFmtDebug.fmt
  (_ : buffer.LakeBufferError) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::buffer::{impl core::fmt::Debug for lakers_shared::buffer::LakeBuffer<N>}::fmt] -/
def buffer.LakeBuffer.Insts.CoreFmtDebug.fmt {N : Std.Usize}
  (_ : (buffer.LakeBuffer N)) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::conn_id::{impl core::fmt::Debug for lakers_shared::conn_id::ConnId}::fmt] -/
def conn_id.ConnId.Insts.CoreFmtDebug.fmt
  (_ : conn_id.ConnId) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::error::{impl core::fmt::Debug for lakers_shared::error::LAKEError}::fmt] -/
def error.LAKEError.Insts.CoreFmtDebug.fmt
  (_ : error.LAKEError) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::cbor_decoder::{impl core::fmt::Debug for lakers_shared::cbor_decoder::CBORError}::fmt] -/
def cbor_decoder.CBORError.Insts.CoreFmtDebug.fmt
  (_ : cbor_decoder.CBORError) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::cbor_decoder::{impl core::fmt::Debug for lakers_shared::cbor_decoder::CBORDecoder<'a>}::fmt] -/
def cbor_decoder.CBORDecoder.Insts.CoreFmtDebug.fmt
  (_ : cbor_decoder.CBORDecoder) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::psk::{impl core::fmt::Debug for lakers_shared::psk::BufferPsk}::fmt] -/
def psk.BufferPsk.Insts.CoreFmtDebug.fmt
  (_ : psk.BufferPsk) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::ead::{impl core::fmt::Debug for lakers_shared::ead::EADItem}::fmt] -/
def ead.EADItem.Insts.CoreFmtDebug.fmt
  (_ : ead.EADItem) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::ead::{impl core::fmt::Debug for lakers_shared::ead::EadItems}::fmt] -/
def ead.EadItems.Insts.CoreFmtDebug.fmt
  (_ : ead.EadItems) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::cred::{impl core::fmt::Debug for lakers_shared::cred::CredentialKey}::fmt] -/
def cred.CredentialKey.Insts.CoreFmtDebug.fmt
  (_ : cred.CredentialKey) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::cred::{impl core::fmt::Debug for lakers_shared::cred::CredentialType}::fmt] -/
def cred.CredentialType.Insts.CoreFmtDebug.fmt
  (_ : cred.CredentialType) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::cred::{impl core::fmt::Debug for lakers_shared::cred::IdCredType}::fmt] -/
def cred.IdCredType.Insts.CoreFmtDebug.fmt
  (_ : cred.IdCredType) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::cred::{impl core::fmt::Debug for lakers_shared::cred::IdCred}::fmt] -/
def cred.IdCred.Insts.CoreFmtDebug.fmt
  (_ : cred.IdCred) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::cred::{impl core::fmt::Debug for lakers_shared::cred::Credential}::fmt] -/
def cred.Credential.Insts.CoreFmtDebug.fmt
  (_ : cred.Credential) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::{impl core::fmt::Debug for lakers_shared::LAKEMethod}::fmt] -/
def LAKEMethod.Insts.CoreFmtDebug.fmt
  (_ : LAKEMethod) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::{impl core::fmt::Debug for lakers_shared::LAKESuite}::fmt] -/
def LAKESuite.Insts.CoreFmtDebug.fmt
  (_ : LAKESuite) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::{impl core::fmt::Debug for lakers_shared::InitiatorStart}::fmt] -/
def InitiatorStart.Insts.CoreFmtDebug.fmt
  (_ : InitiatorStart) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::{impl core::fmt::Debug for lakers_shared::ResponderStart}::fmt] -/
def ResponderStart.Insts.CoreFmtDebug.fmt
  (_ : ResponderStart) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::{impl core::fmt::Debug for lakers_shared::ProcessingM1}::fmt] -/
def ProcessingM1.Insts.CoreFmtDebug.fmt
  (_ : ProcessingM1) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::{impl core::fmt::Debug for lakers_shared::WaitM2}::fmt] -/
def WaitM2.Insts.CoreFmtDebug.fmt
  (_ : WaitM2) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::{impl core::fmt::Debug for lakers_shared::WaitM3MethodSpecifics}::fmt] -/
def WaitM3MethodSpecifics.Insts.CoreFmtDebug.fmt
  (_ : WaitM3MethodSpecifics) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::{impl core::fmt::Debug for lakers_shared::WaitM3}::fmt] -/
def WaitM3.Insts.CoreFmtDebug.fmt
  (_ : WaitM3) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::{impl core::fmt::Debug for lakers_shared::ProcessingM2MethodSpecifics}::fmt] -/
def ProcessingM2MethodSpecifics.Insts.CoreFmtDebug.fmt
  (_ : ProcessingM2MethodSpecifics) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::{impl core::fmt::Debug for lakers_shared::ProcessingM2}::fmt] -/
def ProcessingM2.Insts.CoreFmtDebug.fmt
  (_ : ProcessingM2) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::{impl core::fmt::Debug for lakers_shared::ParsedMessage2Details}::fmt] -/
def ParsedMessage2Details.Insts.CoreFmtDebug.fmt
  (_ : ParsedMessage2Details) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::{impl core::fmt::Debug for lakers_shared::ProcessingM3MethodSpecifics}::fmt] -/
def ProcessingM3MethodSpecifics.Insts.CoreFmtDebug.fmt
  (_ : ProcessingM3MethodSpecifics) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::{impl core::fmt::Debug for lakers_shared::ProcessingM3}::fmt] -/
def ProcessingM3.Insts.CoreFmtDebug.fmt
  (_ : ProcessingM3) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::{impl core::fmt::Debug for lakers_shared::ProcessedM3}::fmt] -/
def ProcessedM3.Insts.CoreFmtDebug.fmt
  (_ : ProcessedM3) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::{impl core::fmt::Debug for lakers_shared::WaitM4}::fmt] -/
def WaitM4.Insts.CoreFmtDebug.fmt
  (_ : WaitM4) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::{impl core::fmt::Debug for lakers_shared::Completed}::fmt] -/
def Completed.Insts.CoreFmtDebug.fmt
  (_ : Completed) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers_shared::{impl core::fmt::Debug for lakers_shared::CredentialTransfer}::fmt] -/
def CredentialTransfer.Insts.CoreFmtDebug.fmt
  (_ : CredentialTransfer) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

namespace lakers_shared

/-- Checked against `consts` in `Verification/Cal.lean`. -/
abbrev crypto.model.tag_len : Nat := 8
/-- Checked against `consts` in `Verification/Cal.lean`. -/
abbrev crypto.model.hkdf_max_len : Nat := 8160
/-- Checked against `consts` in `Verification/Cal.lean`. -/
abbrev crypto.model.max_ad_len : Nat := 320
/-- Checked against `consts` in `Verification/Cal.lean`. -/
abbrev crypto.model.max_text_len : Nat := 192
abbrev crypto.model.Hash := Array Std.U8 32#usize

/-- An unknown result whose `Ok` buffers satisfy `P`. -/
abbrev crypto.model.BufferResult (N : Std.Usize) (P : buffer.LakeBuffer N → Prop) :=
  { r : core.result.Result (buffer.LakeBuffer N) error.LAKEError //
    ∀ b, r = core.result.Result.Ok b → b.length.val ≤ N.val ∧ P b }

instance {N : Std.Usize} {P : buffer.LakeBuffer N → Prop} :
    Inhabited (crypto.model.BufferResult N P) :=
  ⟨⟨core.result.Result.Err error.LAKEError.EncodingError, by intro b h; cases h⟩⟩

instance {α : Type _} : Inhabited (core.result.Result α error.LAKEError) :=
  ⟨core.result.Result.Err error.LAKEError.EncodingError⟩

/-- The state of the backend after an operation on `input`: unknown. -/
opaque crypto.model.next {C : Type _} {I : Type _} (c : C) (input : I) : C := c

opaque crypto.model.sha256_digest {C : Type _} (c : C) (m : Slice Std.U8) : crypto.model.Hash :=
  Std.Array.repeat 32#usize 0#u8
opaque crypto.model.sha256_squeeze {C : Type _} (c : C) : crypto.model.Hash :=
  Std.Array.repeat 32#usize 0#u8
opaque crypto.model.hkdf_extract {C : Type _} (c : C) (salt : crypto.model.Hash)
  (ikm : Slice Std.U8) : crypto.model.Hash := Std.Array.repeat 32#usize 0#u8
opaque crypto.model.hkdf_expand {C : Type _} (c : C) (prk : crypto.model.Hash)
  (info result : Slice Std.U8) : { s : Slice Std.U8 // s.val.length = result.val.length } :=
  ⟨result, rfl⟩
opaque crypto.model.aes_ccm_encrypt {C : Type _} (N : Std.Usize) (c : C)
  (key : Array Std.U8 16#usize) (iv : Array Std.U8 13#usize) (ad plaintext : Slice Std.U8) :
  crypto.model.BufferResult N
    (fun b => b.length.val = plaintext.val.length + crypto.model.tag_len)
opaque crypto.model.aes_ccm_decrypt {C : Type _} (N : Std.Usize) (c : C)
  (key : Array Std.U8 16#usize) (iv : Array Std.U8 13#usize) (ad ciphertext : Slice Std.U8) :
  crypto.model.BufferResult N
    (fun b => b.length.val + crypto.model.tag_len = ciphertext.val.length)
opaque crypto.model.p256_ecdh {C : Type _} (c : C) (sk pk : crypto.model.Hash) :
  core.result.Result crypto.model.Hash error.LAKEError
opaque crypto.model.p256_generate_key_pair {C : Type _} (c : C) :
  crypto.model.Hash × crypto.model.Hash :=
  (Std.Array.repeat 32#usize 0#u8, Std.Array.repeat 32#usize 0#u8)
opaque crypto.model.import_signing_key {C K : Type _} (c : C) (suite : LAKESuite)
  (key : Slice Std.U8) : core.result.Result K error.LAKEError
opaque crypto.model.sign {C K : Type _} (N : Std.Usize) (c : C) (key : K)
  (message : Slice Std.U8) : crypto.model.BufferResult N (fun _ => True)
opaque crypto.model.verify_signature {C : Type _} (c : C) (suite : LAKESuite)
  (pk message signature : Slice Std.U8) : core.result.Result Unit error.LAKEError
opaque crypto.model.random_byte {R : Type _} (r : R) : Std.U8 := 0#u8

def crypto.cal.sha256_digest {C K : Type _} (_ : crypto.cal.Cal C K) (c : C)
  (m : Slice Std.U8) : RustM (Array Std.U8 32#usize × C) :=
  ok (crypto.model.sha256_digest c m, crypto.model.next c m)
def crypto.cal.sha256_absorb {C K : Type _} (_ : crypto.cal.Cal C K) (c : C)
  (data : Slice Std.U8) : RustM C := ok (crypto.model.next c data)
def crypto.cal.sha256_squeeze {C K : Type _} (_ : crypto.cal.Cal C K) (c : C) :
  RustM (Array Std.U8 32#usize × C) :=
  ok (crypto.model.sha256_squeeze c, crypto.model.next c ())
/-- Panics above the longest output of HKDF, like the real function. -/
def crypto.cal.hkdf_expand {C K : Type _} (_ : crypto.cal.Cal C K) (c : C)
  (prk : Array Std.U8 32#usize) (info result : Slice Std.U8) : RustM (C × Slice Std.U8) :=
  if result.val.length ≤ crypto.model.hkdf_max_len then
    ok (crypto.model.next c (prk, info, result), (crypto.model.hkdf_expand c prk info result).val)
  else fail panic
def crypto.cal.hkdf_extract {C K : Type _} (_ : crypto.cal.Cal C K) (c : C)
  (salt : Array Std.U8 32#usize) (ikm : Slice Std.U8) : RustM (Array Std.U8 32#usize × C) :=
  ok (crypto.model.hkdf_extract c salt ikm, crypto.model.next c (salt, ikm))
/-- Panics on inputs longer than those a `Cal` has to support. -/
def crypto.cal.aes_ccm_encrypt {C K : Type _} (N : Std.Usize) (_ : crypto.cal.Cal C K) (c : C)
  (key : Array Std.U8 16#usize) (iv : Array Std.U8 13#usize) (ad plaintext : Slice Std.U8) :
  RustM (core.result.Result (buffer.LakeBuffer N) error.LAKEError × C) :=
  if ad.val.length ≤ crypto.model.max_ad_len ∧ plaintext.val.length ≤ crypto.model.max_text_len then
    ok ((crypto.model.aes_ccm_encrypt N c key iv ad plaintext).val,
      crypto.model.next c (key, iv, ad, plaintext))
  else fail panic
/-- Panics on inputs longer than those a `Cal` has to support. -/
def crypto.cal.aes_ccm_decrypt {C K : Type _} (N : Std.Usize) (_ : crypto.cal.Cal C K) (c : C)
  (key : Array Std.U8 16#usize) (iv : Array Std.U8 13#usize) (ad ciphertext : Slice Std.U8) :
  RustM (core.result.Result (buffer.LakeBuffer N) error.LAKEError × C) :=
  if ad.val.length ≤ crypto.model.max_ad_len ∧ ciphertext.val.length ≤ crypto.model.max_text_len then
    ok ((crypto.model.aes_ccm_decrypt N c key iv ad ciphertext).val,
      crypto.model.next c (key, iv, ad, ciphertext))
  else fail panic
def crypto.cal.p256_ecdh {C K : Type _} (_ : crypto.cal.Cal C K) (c : C)
  (sk pk : Array Std.U8 32#usize) :
  RustM (core.result.Result (Array Std.U8 32#usize) error.LAKEError × C) :=
  ok (crypto.model.p256_ecdh c sk pk, crypto.model.next c (sk, pk))
def crypto.cal.p256_generate_key_pair {C K : Type _} (_ : crypto.cal.Cal C K) (c : C) :
  RustM ((Array Std.U8 32#usize × Array Std.U8 32#usize) × C) :=
  ok (crypto.model.p256_generate_key_pair c, crypto.model.next c ())
def crypto.cal.import_signing_key {C K : Type _} (_ : crypto.cal.Cal C K) (c : C)
  (suite : LAKESuite) (key : Slice Std.U8) :
  RustM (core.result.Result K error.LAKEError × C) :=
  ok (crypto.model.import_signing_key c suite key, crypto.model.next c (suite, key))
def crypto.cal.sign {C K : Type _} (N : Std.Usize) (_ : crypto.cal.Cal C K) (c : C) (key : K)
  (message : Slice Std.U8) :
  RustM (core.result.Result (buffer.LakeBuffer N) error.LAKEError × C) :=
  ok ((crypto.model.sign N c key message).val, crypto.model.next c (key, message))
def crypto.cal.verify_signature {C K : Type _} (_ : crypto.cal.Cal C K) (c : C)
  (suite : LAKESuite) (pk message signature : Slice Std.U8) :
  RustM (core.result.Result Unit error.LAKEError × C) :=
  ok (crypto.model.verify_signature c suite pk message signature,
    crypto.model.next c (suite, pk, message, signature))
def crypto.cal.get_random_byte {R : Type _} (_ : crypto.cal.TryCryptoRng R) (r : R) :
  RustM (Std.U8 × R) :=
  ok (crypto.model.random_byte r, crypto.model.next r ())

end lakers_shared
