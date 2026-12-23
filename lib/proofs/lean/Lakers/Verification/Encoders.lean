module
public import Aeneas
public import CoreModels
public import Lakers.Verification.Buffers
public import Lakers.Extraction.Types
public import Lakers.Extraction.Funs
public import Lakers.Extraction.Specs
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
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

noncomputable section

namespace lakers

open lakers_shared

/-- `hax_mvcgen` with the lemmas that every encoder needs. -/
local macro "encoder_mvcgen" "[" ls:term,* "]" : tactic =>
  `(tactic| hax_mvcgen [
    -buffer.LakeBuffer.new_from_slice.triple, conn_id.ConnId.invariant.iff_triple,
    lakers_shared.ead.EadItems.invariant.iff_triple, as_cbor_triple, ead_encode_triple,
    new_triple, as_slice_triple, encode_bstr_header_triple, buffer.LakeBuffer.invariant,
    buffer.LakeBuffer.push.len_triple, buffer.LakeBuffer.extend_from_slice.len_triple,
    core.result.Result.map_err, core.result.Result.or,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.array.Array.as_slice, core.slice.Slice.len,
    buffer.LakeBuffer.len, sig_or_mac_as_slice_triple, consts.CBOR_MAJOR_BYTE_STRING,
    consts.CBOR_MAJOR_ARRAY, consts.CBOR_MAJOR_TEXT_STRING, consts.SHA256_DIGEST_LEN,
    consts.P256_ELEM_LEN, consts.CBOR_BYTE_STRING, lake.SIGNATURE1,
    lake.SignatureOrMac.invariant, new_from_slice_triple, core.num.U8.MAX, core.num.U16.MAX,
    core.num.U16.to_be_bytes,
    $[$ls:term],*])

theorem lake.encode_message_1.spec.proof (method : lakers_shared.LAKEMethod)
  (suites : lakers_shared.buffer.LakeBuffer 9#usize)
  (g_x : Array Std.U8 32#usize) (c_i : lakers_shared.conn_id.ConnId)
  (ead_1 : lakers_shared.ead.EadItems) :
  lake.encode_message_1.spec method suites g_x c_i ead_1 := by
  unfold lake.encode_message_1.spec lake.encode_message_1
  intro hpre
  encoder_mvcgen [
    encode_message_1_loop_triple, U8.Insts.CoreConvertFromLAKEMethod.from,
    core.convert.Into.Blanket.into, core.result.Result.unwrap, core.result.Result.expect,
    iter_u8_triple, consts.CBOR_UINT_1BYTE,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.Array.Insts.CoreOpsIndexIndex.index, core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeFull.Insts.CoreSliceIndexSliceIndexSliceSlice.get]
  all_goals first
    | grind
    | (exfalso
       rename_i h
       have hs : suites.length.val ≤ 9 := by simp_all
       have : suites.length.val % 256 = suites.length.val := Nat.mod_eq_of_lt (by omega)
       simp [UScalar.cast_val_eq, this] at h
       scalar_tac)

theorem lake.encode_message_2.spec.proof (g_y : Array Std.U8 32#usize)
  (ciphertext_2 : lakers_shared.buffer.LakeBuffer 192#usize) :
  lake.encode_message_2.spec g_y ciphertext_2 := by
  unfold lake.encode_message_2.spec lake.encode_message_2
  intro hpre
  encoder_mvcgen [
    lake.encode_message_2.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_message_2.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once]
  all_goals grind

theorem
  lake.compute_th_3.spec.proof {C : Type} {Clause0_SignKey : Type}
                              (lakers_sharedcryptocalCalInst :
                              lakers_shared.crypto.cal.Cal C Clause0_SignKey)
  (crypto : C) (th_2 : Array Std.U8 32#usize)
  (plaintext_2 : lakers_shared.buffer.LakeBuffer 192#usize)
  (cred_r : core.option.Option (Slice Std.U8)) :
  lake.compute_th_3.spec lakers_sharedcryptocalCalInst crypto th_2 plaintext_2
  cred_r := by
  unfold lake.compute_th_3.spec lake.compute_th_3
  intro hpre
  encoder_mvcgen [
    lakers_shared.crypto.cal.Sha256.new, lakers_shared.crypto.cal.Sha256.update,
    lakers_shared.crypto.cal.Sha256.finalize]
  grind

theorem
  lake.compute_th_4.spec.proof {C : Type} {Clause0_SignKey : Type}
                              (lakers_sharedcryptocalCalInst :
                              lakers_shared.crypto.cal.Cal C Clause0_SignKey)
  (crypto : C) (th_3 : Array Std.U8 32#usize) (cred_i : Slice Std.U8)
  (input : lake.Th4Input) :
  lake.compute_th_4.spec lakers_sharedcryptocalCalInst crypto th_3 cred_i input := by
  unfold lake.compute_th_4.spec lake.compute_th_4
  rcases input with p | ⟨a, b, p⟩
  all_goals intro hpre
  all_goals simp only [lake.compute_th_4.pre] at hpre ⊢
  all_goals encoder_mvcgen [
    lakers_shared.crypto.cal.Sha256.new, lakers_shared.crypto.cal.Sha256.update,
    lakers_shared.crypto.cal.Sha256.finalize]
  all_goals grind

theorem lake.encode_plaintext_3.spec.proof
  (stat_fields : core.option.Option ((Slice Std.U8) × lake.SignatureOrMac))
  (ead_3 : lakers_shared.ead.EadItems) :
  lake.encode_plaintext_3.spec stat_fields ead_3 := by
  unfold lake.encode_plaintext_3.spec lake.encode_plaintext_3
  rcases stat_fields with _ | ⟨i, m | g⟩
  all_goals intro hpre
  all_goals simp only [lake.encode_plaintext_3.pre] at hpre ⊢
  all_goals encoder_mvcgen []
  all_goals grind

theorem lake.encode_plaintext_4.spec.proof (ead_4 : lakers_shared.ead.EadItems)
  : lake.encode_plaintext_4.spec ead_4 := by
  unfold lake.encode_plaintext_4.spec lake.encode_plaintext_4
  intro hpre
  encoder_mvcgen []
  all_goals grind

theorem lake.build_external_aad.spec.proof (th_3 : Slice Std.U8)
  (psk_fields : core.option.Option ((Slice Std.U8) × (Slice Std.U8) × (Slice
  Std.U8))) : lake.build_external_aad.spec th_3 psk_fields := by
  unfold lake.build_external_aad.spec lake.build_external_aad
  encoder_mvcgen [
    lake.build_external_aad.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.build_external_aad.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.build_external_aad.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.build_external_aad.closure_3.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.build_external_aad.closure_4.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once]
  all_goals grind

theorem lake.encode_enc_structure.spec.proof (external_aad : Slice Std.U8) :
  lake.encode_enc_structure.spec external_aad := by
  unfold lake.encode_enc_structure.spec lake.encode_enc_structure
  encoder_mvcgen [
    lake.encode_enc_structure.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_enc_structure.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_enc_structure.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_enc_structure.closure_3.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_enc_structure.closure_4.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once]
  all_goals grind

theorem lake.encode_sig_structure.spec.proof (id_cred : Slice Std.U8)
  (th : Array Std.U8 32#usize) (cred : Slice Std.U8)
  (ead : lakers_shared.ead.EadItems) (mac : Slice Std.U8) :
  lake.encode_sig_structure.spec id_cred th cred ead mac := by
  unfold lake.encode_sig_structure.spec lake.encode_sig_structure
  intro hpre
  encoder_mvcgen [
    lake.encode_sig_structure.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_sig_structure.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_sig_structure.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_sig_structure.closure_3.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_sig_structure.closure_4.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_sig_structure.closure_5.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    encode_kdf_context_triple]
  all_goals grind

theorem lake.encode_bstr_header.spec.proof {N : Std.Usize}
  (buf : lakers_shared.buffer.LakeBuffer N) (len : Std.Usize) :
  lake.encode_bstr_header.spec buf len := by
  unfold lake.encode_bstr_header.spec lake.encode_bstr_header
  intro hpre
  encoder_mvcgen [
    lake.encode_bstr_header.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_bstr_header.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_bstr_header.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_bstr_header.closure_3.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_bstr_header.closure_4.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once]
  all_goals grind

theorem lake.encode_kdf_context.spec.proof
  (c_r : core.option.Option lakers_shared.conn_id.ConnId)
  (id_cred : Slice Std.U8) (th : Array Std.U8 32#usize) (cred : Slice Std.U8)
  (ead : lakers_shared.ead.EadItems) :
  lake.encode_kdf_context.spec c_r id_cred th cred ead := by
  unfold lake.encode_kdf_context.spec lake.encode_kdf_context
  rcases c_r with _ | c
  all_goals intro hpre
  all_goals simp only [lake.encode_kdf_context.pre] at hpre ⊢
  all_goals encoder_mvcgen [
    lake.encode_kdf_context.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_kdf_context.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_kdf_context.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_kdf_context.closure_3.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_kdf_context.closure_4.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_kdf_context.closure_5.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once]
  all_goals grind

theorem lake.encode_plaintext_2.spec.proof (c_r : lakers_shared.conn_id.ConnId)
  (stat_fields : core.option.Option ((Slice Std.U8) × lake.SignatureOrMac))
  (ead_2 : lakers_shared.ead.EadItems) :
  lake.encode_plaintext_2.spec c_r stat_fields ead_2 := by
  unfold lake.encode_plaintext_2.spec lake.encode_plaintext_2
  rcases stat_fields with _ | ⟨i, m | g⟩
  all_goals intro hpre
  all_goals simp only [lake.encode_plaintext_2.pre] at hpre ⊢
  all_goals encoder_mvcgen []
  all_goals grind

theorem lake.encode_ciphertext_3a.spec.proof
  (ciphertext : lakers_shared.buffer.LakeBuffer 192#usize) :
  lake.encode_ciphertext_3a.spec ciphertext := by
  unfold lake.encode_ciphertext_3a.spec lake.encode_ciphertext_3a
  intro hpre
  encoder_mvcgen [
    lake.encode_ciphertext_3a.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once]
  all_goals grind

theorem lake.SignatureOrMac.invariant.spec.proof (self : lake.SignatureOrMac) :
  lake.SignatureOrMac.invariant.spec self := by
  unfold lake.SignatureOrMac.invariant.spec lake.SignatureOrMac.invariant
  encoder_mvcgen []
  all_goals grind

theorem lake.SignatureOrMac.as_slice.spec.proof (self : lake.SignatureOrMac) :
  lake.SignatureOrMac.as_slice.spec self := by
  unfold lake.SignatureOrMac.as_slice.spec lake.SignatureOrMac.as_slice
  rcases self with m | b
  all_goals intro hpre
  all_goals simp only [lake.SignatureOrMac.as_slice.pre] at hpre ⊢
  all_goals encoder_mvcgen []
  grind

end lakers
