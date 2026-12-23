-- [lakers]: external functions.
-- Seeded by hax from Extraction/FunsExternal_Template.lean: fill the holes.
-- hax never modifies this file; after re-extraction, compare it against the
-- regenerated template to see what changed.
module
public import Aeneas
public import CoreModels
public import Lakers.Extraction.Types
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
open lakers

/-- [lakers::lake::{impl core::fmt::Debug for lakers::lake::PreparedMessage2}::fmt] -/
def lake.PreparedMessage2.Insts.CoreFmtDebug.fmt
  (_ : lake.PreparedMessage2) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers::lake::{impl core::fmt::Debug for lakers::lake::ParsedMessage3}::fmt] -/
def lake.ParsedMessage3.Insts.CoreFmtDebug.fmt
  (_ : lake.ParsedMessage3) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers::lake::{impl core::fmt::Debug for lakers::lake::DecodedMessage2}::fmt] -/
def lake.DecodedMessage2.Insts.CoreFmtDebug.fmt
  (_ : lake.DecodedMessage2) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers::lake::{impl core::fmt::Debug for lakers::lake::PreparedMessage3}::fmt] -/
def lake.PreparedMessage3.Insts.CoreFmtDebug.fmt
  (_ : lake.PreparedMessage3) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers::lake::{impl core::fmt::Debug for lakers::lake::VerifiedMessage3}::fmt] -/
def lake.VerifiedMessage3.Insts.CoreFmtDebug.fmt
  (_ : lake.VerifiedMessage3) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers::lake::{impl core::fmt::Debug for lakers::lake::SignatureOrMac}::fmt] -/
def lake.SignatureOrMac.Insts.CoreFmtDebug.fmt
  (_ : lake.SignatureOrMac) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers::state::{impl core::fmt::Debug for lakers::state::InitiatorStart}::fmt] -/
def state.InitiatorStart.Insts.CoreFmtDebug.fmt
  (_ : state.InitiatorStart) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers::state::{impl core::fmt::Debug for lakers::state::ResponderStart}::fmt] -/
def state.ResponderStart.Insts.CoreFmtDebug.fmt
  (_ : state.ResponderStart) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers::state::{impl core::fmt::Debug for lakers::state::ProcessingM1}::fmt] -/
def state.ProcessingM1.Insts.CoreFmtDebug.fmt
  (_ : state.ProcessingM1) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers::state::{impl core::fmt::Debug for lakers::state::WaitM2}::fmt] -/
def state.WaitM2.Insts.CoreFmtDebug.fmt
  (_ : state.WaitM2) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers::state::{impl core::fmt::Debug for lakers::state::WaitM3MethodSpecifics}::fmt] -/
def state.WaitM3MethodSpecifics.Insts.CoreFmtDebug.fmt
  (_ : state.WaitM3MethodSpecifics) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers::state::{impl core::fmt::Debug for lakers::state::WaitM3}::fmt] -/
def state.WaitM3.Insts.CoreFmtDebug.fmt
  (_ : state.WaitM3) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers::state::{impl core::fmt::Debug for lakers::state::ProcessingM2MethodSpecifics}::fmt] -/
def state.ProcessingM2MethodSpecifics.Insts.CoreFmtDebug.fmt
  (_ : state.ProcessingM2MethodSpecifics) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers::state::{impl core::fmt::Debug for lakers::state::ProcessingM2}::fmt] -/
def state.ProcessingM2.Insts.CoreFmtDebug.fmt
  (_ : state.ProcessingM2) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers::state::{impl core::fmt::Debug for lakers::state::ParsedMessage2Details}::fmt] -/
def state.ParsedMessage2Details.Insts.CoreFmtDebug.fmt
  (_ : state.ParsedMessage2Details) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers::state::{impl core::fmt::Debug for lakers::state::ProcessingM3MethodSpecifics}::fmt] -/
def state.ProcessingM3MethodSpecifics.Insts.CoreFmtDebug.fmt
  (_ : state.ProcessingM3MethodSpecifics) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers::state::{impl core::fmt::Debug for lakers::state::ParsedM3Psk}::fmt] -/
def state.ParsedM3Psk.Insts.CoreFmtDebug.fmt
  (_ : state.ParsedM3Psk) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers::state::{impl core::fmt::Debug for lakers::state::ProcessingM3}::fmt] -/
def state.ProcessingM3.Insts.CoreFmtDebug.fmt
  (_ : state.ProcessingM3) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers::state::{impl core::fmt::Debug for lakers::state::ProcessedM3}::fmt] -/
def state.ProcessedM3.Insts.CoreFmtDebug.fmt
  (_ : state.ProcessedM3) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers::state::{impl core::fmt::Debug for lakers::state::WaitM4}::fmt] -/
def state.WaitM4.Insts.CoreFmtDebug.fmt
  (_ : state.WaitM4) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)

/-- [lakers::state::{impl core::fmt::Debug for lakers::state::Completed}::fmt] -/
def state.Completed.Insts.CoreFmtDebug.fmt
  (_ : state.Completed) (fmt : core.fmt.Formatter) :
  RustM (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), fmt)
