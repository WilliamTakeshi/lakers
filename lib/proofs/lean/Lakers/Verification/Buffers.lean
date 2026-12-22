module
public import Aeneas
public import CoreModels
public import LakersShared.Verification.Buffer
public import LakersShared.Verification.Psk
public import LakersShared.Verification.Cal
public import LakersShared.Verification.Helpers
public import LakersShared.Verification.ConnId
public import LakersShared.Verification.CborDecoder
public import LakersShared.Verification.Ead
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

theorem invariant_iff_holds {m : RustM Bool} (h : ⦃ ⌜ True ⌝ ⦄ m ⦃ ⇓ _ => ⌜ True ⌝ ⦄) :
    ⦃ ⌜ True ⌝ ⦄ m ⦃ ⇓ r => ⌜ r = true ↔ m.holds ⌝ ⦄ := by
  obtain ⟨v, hv⟩ := Hax.triple_noThrow_exists_ok h
  rw [hv]
  simp [Triple, WP.wp, PredTrans.apply, RustM.holds, Functor.map]

/-- `hax_mvcgen` unpacks every hypothesis of the form `(..).holds`; the name hides it. -/
@[irreducible]
def ConnIdValid (c : conn_id.ConnId) : Prop := (conn_id.ConnId.invariant c).holds

theorem conn_id_invariant_triple (c : conn_id.ConnId) :
    ⦃ ⌜ True ⌝ ⦄ conn_id.ConnId.invariant c
    ⦃ ⇓ r => ⌜ r = true ↔ ConnIdValid c ⌝ ⦄ := by
  unfold ConnIdValid
  apply invariant_iff_holds
  hax_mvcgen [conn_id.ConnId.invariant.spec.proof]

theorem as_cbor_triple (c : conn_id.ConnId) (h : ConnIdValid c) :
    ⦃ ⌜ True ⌝ ⦄ conn_id.ConnId.as_cbor c ⦃ ⇓ s => ⌜ s.val.length ≤ 8 ⌝ ⦄ := by
  unfold ConnIdValid at h
  unfold conn_id.ConnId.as_cbor conn_id.ConnId.classify
  obtain ⟨b, hb⟩ := conn_id.ConnId.index_zero_ok c
  have hp := conn_id.ConnId.invariant.byte c b h hb
  unfold conn_id.ConnId.valid_first_byte at hp
  clear h
  rw [hb]
  hax_mvcgen [conn_id.ConnIdType.classify, conn_id.ConnIdType.length,
    core.Array.Insts.CoreOpsIndexIndex.index, core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get]
  all_goals first | grind | scalar_tac

theorem ead_encode_triple {N : Std.Usize} (e : ead.EadItems) (o : buffer.LakeBuffer N)
    (he : ead.EadItems.valid e) (ho : o.length.val ≤ N.val) :
    ⦃ ⌜ True ⌝ ⦄ ead.EadItems.encode e o ⦃ ⇓ r => ⌜ r.2.length.val ≤ N.val ⌝ ⦄ := by
  unfold ead.EadItems.encode consts.MAX_EAD_ITEMS
  exact ead.EadItems.encode_loop.spec e 0#usize o (by simp) he ho

theorem new_triple (N : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ buffer.LakeBuffer.new N ⦃ ⇓ b => ⌜ b.length.val = 0 ⌝ ⦄ := by
  hax_mvcgen [buffer.LakeBuffer.new]

theorem new_from_slice_triple (N : Std.Usize) (s : Slice Std.U8) :
    ⦃ ⌜ True ⌝ ⦄ buffer.LakeBuffer.new_from_slice N s
    ⦃ ⇓ r => ⌜ ∀ b, r = core.result.Result.Ok b → b.length.val ≤ N.val ⌝ ⦄ := by
  unfold buffer.LakeBuffer.new_from_slice
  hax_mvcgen [buffer.LakeBuffer.fill_with_slice,
    core.slice.Slice.len, buffer.LakeBuffer.new, core.array.Array.as_mut_slice,
    buffer.copy_into_longer, core.result.Result.is_ok]
  all_goals grind

theorem as_slice_triple {N : Std.Usize} (b : buffer.LakeBuffer N) (h : b.length.val ≤ N.val) :
    ⦃ ⌜ True ⌝ ⦄ buffer.LakeBuffer.as_slice b ⦃ ⇓ s => ⌜ s.val.length = b.length.val ⌝ ⦄ := by
  hax_mvcgen [buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get]
  grind

theorem encode_bstr_header_triple {N : Std.Usize} (b : buffer.LakeBuffer N) (len : Std.Usize)
    (h : b.length.val ≤ N.val) :
    ⦃ ⌜ True ⌝ ⦄ lake.encode_bstr_header b len ⦃ ⇓ r => ⌜ r.2.length.val ≤ N.val ⌝ ⦄ := by
  unfold lake.encode_bstr_header
  hax_mvcgen [buffer.LakeBuffer.push.len_triple, buffer.LakeBuffer.extend_from_slice.len_triple,
    core.result.Result.map_err, core.result.Result.or,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.array.Array.as_slice, core.slice.Slice.len,
    buffer.LakeBuffer.len,
    core.num.U8.MAX, core.num.U16.MAX, core.num.U16.to_be_bytes, consts.CBOR_MAJOR_BYTE_STRING,
    lake.encode_bstr_header.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_bstr_header.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_bstr_header.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_bstr_header.closure_3.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_bstr_header.closure_4.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once]
  all_goals grind

theorem encode_kdf_context_triple (c_r : core.option.Option conn_id.ConnId) (id_cred : Slice Std.U8)
    (th : Array Std.U8 32#usize) (cred : Slice Std.U8) (e : ead.EadItems)
    (hc : ∀ c, c_r = core.option.Option.Some c → ConnIdValid c)
    (he : ead.EadItems.valid e) :
    ⦃ ⌜ True ⌝ ⦄ lake.encode_kdf_context c_r id_cred th cred e
    ⦃ ⇓ r => ⌜ ∀ b, r = core.result.Result.Ok b → b.length.val ≤ 256 ⌝ ⦄ := by
  unfold lake.encode_kdf_context
  rcases c_r with _ | c
  all_goals simp only
  all_goals hax_mvcgen [as_cbor_triple, ead_encode_triple, new_triple, as_slice_triple, buffer.LakeBuffer.push.len_triple, buffer.LakeBuffer.extend_from_slice.len_triple,
    core.result.Result.map_err, core.result.Result.or,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.array.Array.as_slice, core.slice.Slice.len,
    buffer.LakeBuffer.len,
    consts.CBOR_BYTE_STRING, consts.SHA256_DIGEST_LEN,
    lake.encode_kdf_context.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_kdf_context.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_kdf_context.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_kdf_context.closure_3.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_kdf_context.closure_4.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.encode_kdf_context.closure_5.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once]
  all_goals grind

theorem iter_u8_triple (s : Slice Std.U8) :
    ⦃ ⌜ True ⌝ ⦄ core.slice.Slice.iter s ⦃ ⇓ it => ⌜ it.val.length = s.val.length ⌝ ⦄ := by
  have h : core.slice.Slice.iter s = ok s := by
    simp [core.slice.Slice.iter, rust_primitives.sequence.seq_from_slice]
    rfl
  have hs : ⦃ ⌜ True ⌝ ⦄ (ok s : RustM (Slice Std.U8))
      ⦃ ⇓ it => ⌜ it.val.length = s.val.length ⌝ ⦄ := by
    hax_mvcgen
  rw [h]
  exact hs

theorem encode_message_1_loop_triple (iter : core.slice.iter.Iter Std.U8)
    (o : buffer.LakeBuffer 192#usize) (h : o.length.val + 2 * iter.val.length ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake.encode_message_1_loop iter o
    ⦃ ⇓ r => ⌜ r.length.val ≤ o.length.val + 2 * iter.val.length ⌝ ⦄ := by
  unfold lake.encode_message_1_loop
  apply loop_spec
    (inv := fun (p : core.slice.iter.Iter Std.U8 × buffer.LakeBuffer 192#usize) =>
      p.2.length.val + 2 * p.1.val.length ≤ o.length.val + 2 * iter.val.length)
    (rel := (· < ·)) (termination := fun p => p.1.val.length)
    (hwf := wellFounded_lt)
  · exact le_refl _
  · intro x hx
    obtain ⟨it, out⟩ := x
    simp only at hx
    unfold lake.encode_message_1_loop.body
    hax_mvcgen [iter_u8_next_spec, buffer.LakeBuffer.push.len_triple,
      core.result.Result.unwrap, core.result.Result.expect, consts.CBOR_UINT_1BYTE]
    all_goals grind

theorem sig_or_mac_as_slice_triple (s : lake.SignatureOrMac)
    (h : ∀ b, s = lake.SignatureOrMac.Signature b → b.length.val ≤ 64) :
    ⦃ ⌜ True ⌝ ⦄ lake.SignatureOrMac.as_slice s ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold lake.SignatureOrMac.as_slice
  rcases s with m | b
  all_goals simp only
  all_goals hax_mvcgen [as_slice_triple, core.array.Array.as_slice]
  grind

end lakers
