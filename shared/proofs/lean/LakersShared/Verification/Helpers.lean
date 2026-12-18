module
public import Aeneas
public import CoreModels
public import LakersShared.Extraction.Types
public import LakersShared.Extraction.Funs
public import LakersShared.Extraction.Specs
public import LakersShared.Verification.Ead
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

theorem helpers.encode_info.spec.proof (label : Std.U8)
  (context : Slice Std.U8) (length : Std.Usize) :
  helpers.encode_info.spec label context length
  := by
  unfold helpers.encode_info.spec helpers.encode_info
  intro hpre
  hax_mvcgen [buffer.LakeBuffer.new, buffer.LakeBuffer.push.len_triple,
    buffer.LakeBuffer.extend_from_slice.len_triple, core.result.Result.unwrap, core.result.Result.expect, core.slice.Slice.len,
    consts.MAX_KDF_CONTEXT_LEN, consts.MAX_INFO_LEN, core.num.U8.MAX, core.num.U16.to_be_bytes,
    core.array.Array.as_slice, consts.CBOR_MAJOR_BYTE_STRING, consts.CBOR_BYTE_STRING,
    consts.CBOR_BYTE_STRING_2BYTE_LEN, consts.CBOR_UINT_1BYTE, core.num.Usize.MAX,
    buffer.LakeBuffer.impl.len, consts.SHA256_DIGEST_LEN, consts.MAX_KDF_LABEL_LEN]
  all_goals grind

end lakers_shared
