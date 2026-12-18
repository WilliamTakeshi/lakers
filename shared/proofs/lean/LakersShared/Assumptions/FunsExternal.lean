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
