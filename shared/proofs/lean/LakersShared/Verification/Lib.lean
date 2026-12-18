module
public import Aeneas
public import CoreModels
public import LakersShared.Extraction.Types
public import LakersShared.Extraction.Funs
public import LakersShared.Extraction.Specs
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

/- You can remove the following line by using the CLI option `-all-computable`: -/
noncomputable section

namespace lakers_shared

theorem LAKEMethod.Insts.CoreConvertTryFromU8LAKEError.try_from.spec.proof
   (value : Std.U8) :
  LAKEMethod.Insts.CoreConvertTryFromU8LAKEError.try_from.spec value
  := by
  unfold LAKEMethod.Insts.CoreConvertTryFromU8LAKEError.try_from.spec LAKEMethod.Insts.CoreConvertTryFromU8LAKEError.try_from
  hax_mvcgen

theorem U8.Insts.CoreConvertFromLAKEMethod.from.spec.proof
  (method : LAKEMethod) : U8.Insts.CoreConvertFromLAKEMethod.from.spec method
  := by
  unfold U8.Insts.CoreConvertFromLAKEMethod.from.spec U8.Insts.CoreConvertFromLAKEMethod.from
  hax_mvcgen

theorem LAKESuite.signature_length.spec.proof (self : LAKESuite) :
  LAKESuite.signature_length.spec self
  := by
  unfold LAKESuite.signature_length.spec LAKESuite.signature_length
  hax_mvcgen

theorem U8.Insts.CoreConvertFromLAKESuite.from.spec.proof (suite : LAKESuite) :
  U8.Insts.CoreConvertFromLAKESuite.from.spec suite
  := by
  unfold U8.Insts.CoreConvertFromLAKESuite.from.spec U8.Insts.CoreConvertFromLAKESuite.from
  hax_mvcgen

end lakers_shared
