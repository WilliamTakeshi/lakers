module
public import Aeneas
public import CoreModels
public import LakersShared.Extraction.Types
public import LakersShared.Extraction.Funs
public import LakersShared.Extraction.Specs
public import LakersShared.Verification.ConnId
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

theorem Hax.triple_eq_ok {α : Type} {m : RustM α} (h : ⦃ ⌜ True ⌝ ⦄ m ⦃ ⇓ _ => ⌜ True ⌝ ⦄) :
    ⦃ ⌜ True ⌝ ⦄ m ⦃ ⇓ r => ⌜ m = ok r ⌝ ⦄ := by
  obtain ⟨v, hv⟩ := Hax.triple_noThrow_exists_ok h
  rw [hv]
  simp [Triple, WP.wp, PredTrans.apply]

theorem buffer.LakeBuffer.push.len_triple {N : Std.Usize} (self : buffer.LakeBuffer N)
    (item : Std.U8) (h : self.len.val ≤ N.val) :
    ⦃ ⌜ True ⌝ ⦄ buffer.LakeBuffer.push self item
    ⦃ ⇓ res => ⌜ res.2.len.val ≤ N.val ∧
      (self.len.val < N.val → res.1 = core.result.Result.Ok () ∧
        res.2.len.val = self.len.val + 1) ⌝ ⦄ := by
  unfold buffer.LakeBuffer.push
  hax_mvcgen [core.slice.Slice.len, core.array.Array.as_slice]
  all_goals grind

theorem buffer.LakeBuffer.extend_from_slice.len_triple {N : Std.Usize}
    (self : buffer.LakeBuffer N) (slice : Slice Std.U8) (h : self.len.val ≤ N.val) :
    ⦃ ⌜ True ⌝ ⦄ buffer.LakeBuffer.extend_from_slice self slice
    ⦃ ⇓ res => ⌜ res.2.len.val ≤ N.val ∧
      (self.len.val + slice.val.length ≤ N.val → N.val < Usize.max / 2 →
        res.1 = core.result.Result.Ok () ∧
        res.2.len.val = self.len.val + slice.val.length) ⌝ ⦄ := by
  unfold buffer.LakeBuffer.extend_from_slice
  hax_mvcgen [core.slice.Slice.len, buffer.LakeBuffer.impl.len, core.array.Array.as_slice,
    core.Array.Insts.CoreOpsIndexIndexMut.index_mut, core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut,
    core.array.Array.as_mut_slice, core.num.Usize.MAX]
  all_goals grind [Array.to_slice_mut]

theorem ead.is_valid_ead_value.spec.proof (value : Slice Std.U8) :
  ead.is_valid_ead_value.spec value
  := by
  unfold ead.is_valid_ead_value.spec ead.is_valid_ead_value
  hax_mvcgen [core.slice.Slice.is_empty, cbor_decoder.CBORDecoder.new, core.result.Result.is_ok,
    cbor_decoder.CBORDecoder.finished, core.slice.Slice.len]
  all_goals grind

theorem ead.EADItem.invariant.spec.proof (self : ead.EADItem) :
  ead.EADItem.invariant.spec self
  := by
  unfold ead.EADItem.invariant.spec ead.EADItem.invariant
  hax_mvcgen [buffer.LakeBuffer.invariant, buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    ead.is_valid_ead_value, core.slice.Slice.is_empty, cbor_decoder.CBORDecoder.new,
    core.result.Result.is_ok, cbor_decoder.CBORDecoder.finished, core.slice.Slice.len]
  all_goals grind

theorem ead.EADItem.invariant.eq_triple (self : ead.EADItem) :
    ⦃ ⌜ True ⌝ ⦄ ead.EADItem.invariant self
    ⦃ ⇓ r => ⌜ ead.EADItem.invariant self = ok r ⌝ ⦄ := by
  apply Hax.triple_eq_ok
  unfold ead.EADItem.invariant
  hax_mvcgen [buffer.LakeBuffer.invariant, buffer.LakeBuffer.as_slice,
    core.Array.Insts.CoreOpsIndexIndex.index, core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    ead.is_valid_ead_value, core.slice.Slice.is_empty, cbor_decoder.CBORDecoder.new,
    core.result.Result.is_ok, cbor_decoder.CBORDecoder.finished, core.slice.Slice.len]
  all_goals grind

theorem ead.EADItem.new.spec.proof : ead.EADItem.new.spec := by
  unfold ead.EADItem.new.spec ead.EADItem.new ead.EADItem.new.post
  unfold RustM.holds ead.EADItem.invariant
  hax_mvcgen [buffer.LakeBuffer.new, buffer.LakeBuffer.invariant,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    ead.is_valid_ead_value, core.slice.Slice.is_empty, core.slice.Slice.len]
  all_goals grind

theorem ead.EADItem.impl.label.spec.proof (self : ead.EADItem) :
  ead.EADItem.impl.label.spec self
  := by
  unfold ead.EADItem.impl.label.spec ead.EADItem.impl.label
  hax_mvcgen

theorem ead.EADItem.impl.is_critical.spec.proof (self : ead.EADItem) :
  ead.EADItem.impl.is_critical.spec self
  := by
  unfold ead.EADItem.impl.is_critical.spec ead.EADItem.impl.is_critical
  hax_mvcgen

theorem ead.EADItem.new_full.spec.proof (label : Std.U16) (is_critical : Bool)
  (value_bytes : core.option.Option (Slice Std.U8)) :
  ead.EADItem.new_full.spec label is_critical value_bytes
  := by
  unfold ead.EADItem.new_full.spec ead.EADItem.new_full
  hax_mvcgen [buffer.LakeBuffer.new, buffer.LakeBuffer.push.len_triple,
    buffer.LakeBuffer.extend_from_slice.len_triple, ead.EADItem.invariant.eq_triple, error.unwrap_ok, core.slice.Slice.len,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.convert.Into.Blanket.into,
    core.Usize.Insts.CoreConvertFromU8.from, core.Usize.Insts.CoreConvertFromU16.from,
    core.num.U8.MAX, core.num.U16.MAX, core.num.U16.to_be_bytes, core.array.Array.as_slice,
    consts.CBOR_MAJOR_BYTE_STRING, core.num.Usize.MAX]
  all_goals grind

theorem ead.EADItem.invariant.facts (self : ead.EADItem) (h : (ead.EADItem.invariant self).holds) :
    self.value.len.val ≤ 64 ∧ ∃ s, buffer.LakeBuffer.as_slice self.value = ok s ∧
      (s.val.length ≠ 0 → ∃ b d, cbor_decoder.CBORDecoder.bytes { buf := s, pos := 0#usize } =
        ok (core.result.Result.Ok b, d) ∧ d.pos.val = d.buf.val.length) := by
  obtain ⟨v, hv⟩ := Hax.triple_noThrow_exists_ok (ead.EADItem.invariant.eq_triple self)
  have hvt : v = true := by
    simpa [RustM.holds, hv, Triple, WP.wp, PredTrans.apply, Functor.map] using h
  subst hvt
  unfold ead.EADItem.invariant at hv
  simp only [buffer.LakeBuffer.invariant] at hv
  by_cases hl : self.value.len ≤ 64#usize
  · simp only [hl, decide_true] at hv
    have hl' : self.value.len.val ≤ 64 := by scalar_tac
    obtain ⟨s, hs⟩ := Hax.triple_noThrow_exists_ok (buffer.LakeBuffer.as_slice.triple self.value hl')
    simp only [hs, bind_ok] at hv
    refine ⟨hl', s, hs, ?_⟩
    intro hne
    unfold ead.is_valid_ead_value at hv
    obtain ⟨p, hp⟩ := Hax.triple_noThrow_exists_ok
      (cbor_decoder.CBORDecoder.bytes.triple { buf := s, pos := 0#usize } (by simp))
    simp only [core.slice.Slice.is_empty, core.slice.Slice.len, cbor_decoder.CBORDecoder.new,
      bind_ok, hp] at hv
    obtain ⟨r, d⟩ := p
    cases r with
    | Ok b =>
      refine ⟨b, d, hp, ?_⟩
      simp [rust_primitives.slice.slice_length, core.result.Result.is_ok,
        cbor_decoder.CBORDecoder.finished, core.slice.Slice.len] at hv
      have hd := hv (by intro he; simp [he] at hne)
      have := congrArg UScalar.val hd
      simpa using this
    | Err e =>
      simp [rust_primitives.slice.slice_length, core.result.Result.is_ok] at hv
      simp [hv] at hne
  · simp [hl] at hv

theorem ead.EADItem.value_bytes.ok_of_inv (self : ead.EADItem)
    (h : (ead.EADItem.invariant self).holds) : ∃ v, ead.EADItem.value_bytes self = ok v := by
  obtain ⟨hl, s, hs, hb⟩ := ead.EADItem.invariant.facts self h
  unfold ead.EADItem.value_bytes
  simp only [hs, bind_ok, core.slice.Slice.is_empty, core.slice.Slice.len,
    rust_primitives.slice.slice_length, cbor_decoder.CBORDecoder.new]
  by_cases he : s.val.length = 0
  · have hz : s.len = 0#usize := by scalar_tac
    simp [hz]
  · obtain ⟨b, d, hbd, hd⟩ := hb he
    have hz : s.len ≠ 0#usize := by scalar_tac
    have hf : d.pos = d.buf.len := by scalar_tac
    simp [hz, hbd, error.unwrap_ok, cbor_decoder.CBORDecoder.finished, hf, massert,
      core.slice.Slice.len, rust_primitives.slice.slice_length]

theorem ead.EADItem.value_bytes.spec.proof (self : ead.EADItem) :
  ead.EADItem.value_bytes.spec self
  := by
  unfold ead.EADItem.value_bytes.spec
  intro hpre
  obtain ⟨v, hv⟩ := ead.EADItem.value_bytes.ok_of_inv self (by simpa using hpre)
  clear hpre
  rw [hv]
  hax_mvcgen

theorem ead.EADItem.value_encoded.ok_of_inv (self : ead.EADItem)
    (h : (ead.EADItem.invariant self).holds) :
    ∃ s, ead.EADItem.value_encoded self = ok s := by
  obtain ⟨_, s, hs, _⟩ := ead.EADItem.invariant.facts self h
  obtain ⟨v, hv⟩ := ead.EADItem.value_bytes.ok_of_inv self h
  exact ⟨s, by unfold ead.EADItem.value_encoded; simp [hv, hs]⟩

theorem ead.EADItem.value_encoded.spec.proof (self : ead.EADItem) :
  ead.EADItem.value_encoded.spec self
  := by
  unfold ead.EADItem.value_encoded.spec
  intro hpre
  obtain ⟨v, hv⟩ := ead.EADItem.value_encoded.ok_of_inv self (by simpa using hpre)
  clear hpre
  rw [hv]
  hax_mvcgen

theorem ead.EADItem.encode.spec.proof (self : ead.EADItem) :
  ead.EADItem.encode.spec self
  := by
  unfold ead.EADItem.encode.spec
  intro hpre
  obtain ⟨v, hv⟩ := ead.EADItem.value_encoded.ok_of_inv self (by simpa using hpre)
  clear hpre
  unfold ead.EADItem.encode
  rw [hv]
  hax_mvcgen [buffer.LakeBuffer.new, buffer.LakeBuffer.push.len_triple,
    buffer.LakeBuffer.extend_from_slice.len_triple, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.num.U16.saturating_sub,
    ead.EADItem.encode.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    ead.EADItem.encode.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    ead.EADItem.encode.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    ead.EADItem.encode.closure_3.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    ead.EADItem.encode.closure_4.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    ead.EADItem.encode.closure_5.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once, core.num.U8.MAX,
    core.num.U16.to_be_bytes, core.array.Array.as_slice, consts.CBOR_MAJOR_NEGATIVE,
    consts.CBOR_MAJOR_UNSIGNED]
  all_goals grind

end lakers_shared
