module
public import Aeneas
public import CoreModels
public import LakersShared.Extraction.Types
public import LakersShared.Extraction.Funs
public import LakersShared.Extraction.Specs
public import LakersShared.Verification.Buffer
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

theorem crypto.supported_suites.spec.proof : crypto.supported_suites.spec
  := by
  unfold crypto.supported_suites.spec crypto.supported_suites
  hax_mvcgen [buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice,
    core.slice.Slice.len, buffer.LakeBuffer.new, core.array.Array.as_mut_slice,
    buffer.copy_into_longer, core.result.Result.is_ok, buffer.LakeBuffer.invariant,
    core.array.Array.as_slice, core.result.Result.unwrap, core.result.Result.expect]
  all_goals grind

theorem crypto.prepare_suites_i.spec.proof
  (supported_suites : buffer.LakeBuffer 9#usize) (selected_suite : Std.U8) :
  crypto.prepare_suites_i.spec supported_suites selected_suite
  := by
  unfold crypto.prepare_suites_i.spec crypto.prepare_suites_i
  intro hpre
  hax_mvcgen [buffer.LakeBuffer.contains, core.slice.Slice.contains,
    core.U8.Insts.CoreCmpPartialEqU8, buffer.LakeBuffer.new_from_slice,
    buffer.LakeBuffer.fill_with_slice, core.slice.Slice.len, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.invariant, core.array.Array.as_slice, core.result.Result.map_err,
    core.convert.Into.Blanket.into, core.convert.From.Blanket.from,
    crypto.prepare_suites_i.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once]
  grind

end lakers_shared
