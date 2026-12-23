module
public import Aeneas
public import CoreModels
public import LakersShared.Extraction.Types
public import LakersShared.Extraction.Funs
public import LakersShared.Extraction.Specs
public import LakersShared.Verification.Cred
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

theorem u16_hcast_i32_val (x : Std.U16) : (UScalar.hcast IScalarTy.I32 x).val = x.val := by
  have h := UScalar.hcast_inBounds_spec IScalarTy.I32 x (by scalar_tac)
  simpa [lift, WP.spec_ok] using h

@[spec]
theorem cbor_decoder.CBORDecoder.i32_limited.buf_triple (self : cbor_decoder.CBORDecoder)
    (h : self.pos.val ≤ self.buf.val.length) :
    ⦃ ⌜ True ⌝ ⦄ cbor_decoder.CBORDecoder.i32_limited self
    ⦃ ⇓ res => ⌜ res.2.buf = self.buf ∧ self.pos.val ≤ res.2.pos.val ∧
      res.2.pos.val ≤ res.2.buf.val.length ∧
      ∀ v, res.1 = core.result.Result.Ok v → -65537 ≤ v.val ⌝ ⦄ := by
  unfold cbor_decoder.CBORDecoder.i32_limited
  hax_mvcgen [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.I32.Insts.CoreConvertFromU16.from]
  all_goals grind [u16_hcast_i32_val]

@[spec]
theorem lake_parser.parse_single_ead.triple (input : Slice Std.U8) :
    ⦃ ⌜ True ⌝ ⦄ lake_parser.parse_single_ead input
    ⦃ ⇓ res => ⌜ ∀ item c, res = core.result.Result.Ok (item, c) →
      c.val ≤ input.val.length ∧ (ead.EADItem.invariant item).holds ⌝ ⦄ := by
  unfold lake_parser.parse_single_ead
  hax_mvcgen [cbor_decoder.CBORDecoder.new, cbor_decoder.CBORDecoder.position,
    core.num.I32.unsigned_abs, core.result.Result.map_err,
    lake_parser.parse_single_ead.closure.Insts.CoreOpsFunctionFnOnceTupleCBORErrorLAKEError.call_once,
    lake_parser.parse_single_ead.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake_parser.parse_single_ead.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorLAKEError.call_once,
    core.U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from, buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX,
    cred.Credential.by_kid.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_and_dress_naked_cosekey.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_ccs.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_3.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    psk.BufferPsk.new_from_slice, consts.MIN_PSK_LEN, core.Usize.Insts.CoreConvertFromU8.from,
    core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    error.LAKEError.Insts.CoreConvertFromCBORError.from]
  all_goals first
    | grind
    | grind [Array.to_slice_mut, Array.to_slice]
    | scalar_tac

theorem lake_parser.parse_single_ead.spec.proof (input : Slice Std.U8) :
  lake_parser.parse_single_ead.spec input
  := by
  unfold lake_parser.parse_single_ead.spec
  have hl := lake_parser.parse_single_ead.triple input
  obtain ⟨r, hr⟩ := Hax.triple_noThrow_exists_ok hl
  have hrv := Hax.triple_noThrow_elim hl hr
  clear hl
  rw [hr]
  rcases r with ⟨item, c⟩ | e
  · obtain ⟨hc, hi⟩ := hrv item c rfl
    obtain ⟨b, hb⟩ := Hax.triple_noThrow_exists_ok (ead.EADItem.invariant.eq_triple item)
    have hbt := (ead.EADItem.invariant.holds_iff item b hb).1 hi
    subst hbt
    simp [lake_parser.parse_single_ead.post, core.slice.Slice.len, hb, hc, RustM.holds, Triple,
      WP.wp, PredTrans.apply, Functor.map, rust_primitives.slice.slice_length]
  · simp [lake_parser.parse_single_ead.post, RustM.holds, Triple, WP.wp, PredTrans.apply,
      Functor.map]

theorem lake_parser.parse_eads_loop.spec (buffer1 : Slice Std.U8) (k count cursor : Std.Usize)
    (eads : ead.EadItems) (err : core.option.Option error.LAKEError)
    (hk : k.val ≤ 4) (hc : count.val ≤ k.val) (hcur : cursor.val ≤ buffer1.val.length)
    (hv : ead.EadItems.valid eads) :
    ⦃ ⌜ True ⌝ ⦄
    lake_parser.parse_eads_loop { start := k, «end» := 4#usize } buffer1 count cursor eads err
    ⦃ ⇓ r => ⌜ ead.EadItems.valid r.1 ⌝ ⦄ := by
  unfold lake_parser.parse_eads_loop
  apply loop_spec
    (inv := fun (p : core.ops.range.Range Std.Usize × Std.Usize × Std.Usize × ead.EadItems ×
        core.option.Option error.LAKEError) =>
      p.1.«end» = 4#usize ∧ p.1.start.val ≤ 4 ∧ p.2.1.val ≤ p.1.start.val ∧
      p.2.2.1.val ≤ buffer1.val.length ∧ ead.EadItems.valid p.2.2.2.1)
    (rel := (· < ·)) (termination := fun p => 4 - p.1.start.val)
    (hwf := wellFounded_lt)
  · exact ⟨rfl, hk, hc, hcur, hv⟩
  · intro x hx
    obtain ⟨⟨i, e⟩, c, cu, ea, er⟩ := x
    obtain ⟨he, hi, hci, hcu, hva⟩ := hx
    simp only at he hi hci hcu hva
    subst he
    unfold lake_parser.parse_eads_loop.body
    hax_mvcgen [core.option.Option.is_none, core.option.Option.is_some, core.slice.Slice.is_empty, buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX,
    cred.Credential.by_kid.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_and_dress_naked_cosekey.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_ccs.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_3.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    psk.BufferPsk.new_from_slice, consts.MIN_PSK_LEN, core.Usize.Insts.CoreConvertFromU8.from,
    core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    error.LAKEError.Insts.CoreConvertFromCBORError.from]
    all_goals first
      | grind
      | (refine ⟨⟨trivial, ?_, ?_, ?_, ead.EadItems.valid_set _ _ _ hva ?_⟩, Or.inl ?_⟩ <;>
          first
            | grind [Slice.len_val]
            | (simp only [ead.EadItems.slot_ok]; grind))

theorem lake_parser.parse_eads.spec.proof (buffer1 : Slice Std.U8) :
  lake_parser.parse_eads.spec buffer1
  := by
  unfold lake_parser.parse_eads.spec lake_parser.parse_eads consts.MAX_EAD_ITEMS
  have hn := ead.EadItems.new.spec.proof
  unfold ead.EadItems.new.spec at hn
  obtain ⟨n, hnr⟩ := Hax.triple_noThrow_exists_ok hn
  have hnv := Hax.triple_noThrow_elim hn hnr
  rw [ead.EadItems.invariant.holds_iff_valid] at hnv
  have hl := lake_parser.parse_eads_loop.spec buffer1 0#usize 0#usize 0#usize n
    core.option.Option.None (by simp) (by simp) (by simp) hnv
  obtain ⟨r, hr⟩ := Hax.triple_noThrow_exists_ok hl
  have hrv := Hax.triple_noThrow_elim hl hr
  clear hl hn
  rw [hnr]
  simp only [bind_ok]
  rw [hr]
  rw [← ead.EadItems.invariant.holds_iff_valid] at hrv
  rcases r with ⟨ea, _ | er⟩ <;>
    simp_all [lake_parser.parse_eads.post, RustM.holds, Triple, WP.wp, PredTrans.apply,
      Functor.map]

theorem buffer.LakeBuffer.invariant.holds_iff {N : Std.Usize} (b : buffer.LakeBuffer N) :
    (buffer.LakeBuffer.invariant b).holds ↔ b.length.val ≤ N.val := by
  simp [buffer.LakeBuffer.invariant, RustM.holds, Triple, WP.wp, PredTrans.apply, Functor.map]

/-- `hax_mvcgen` with the lemmas that the parsers need. -/
local macro "parser_mvcgen" "[" ls:term,* "]" : tactic =>
  `(tactic| hax_mvcgen [-buffer.LakeBuffer.new_from_slice.triple,
    buffer.LakeBuffer.new_from_slice.len_triple,
    cbor_decoder.CBORDecoder.new, cbor_decoder.CBORDecoder.finished,
    cbor_decoder.CBORDecoder.position, cbor_decoder.CBORDecoder.ensure_finished,
    cbor_decoder.CBORDecoder.remaining_buffer, core.slice.Slice.get, consts.P256_ELEM_LEN,
    error.LAKEError.Insts.CoreConvertFromCBORError, core.result.Result.map_err,
    core.result.Result.is_ok, buffer.LakeBuffer.invariant, buffer.LakeBuffer.len,
    cred.IdCred.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect,
    core.num.Usize.MAX, psk.BufferPsk.new_from_slice, consts.MIN_PSK_LEN,
    core.Usize.Insts.CoreConvertFromU8.from, core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    error.LAKEError.Insts.CoreConvertFromCBORError.from,
    buffer.LakeBuffer.Insts.CoreDefaultDefault.default, cbor_decoder.CBORDecoder.current,
    cbor_decoder.CBORDecoder.type_of, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
    cbor_decoder.CBORDecoder.info_of, core.result.Result.or,
    lake_parser.parse_message_3.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake_parser.decode_plaintext_2.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorLAKEError.call_once,
    lake_parser.decode_plaintext_2_sig.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake_parser.decode_plaintext_3.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorLAKEError.call_once,
    lake_parser.decode_plaintext_3_sig.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    $[$ls:term],*])

/-- Derives the generated statement from a triple with the same conclusion. -/
local macro "from_triple" h:term " with " post:ident : tactic =>
  `(tactic| (
    refine Triple.of_entails_right _ $h ?_
    simp
    intro r hr
    rcases r with v | e
    all_goals hax_mvcgen [$post:ident, conn_id.ConnId.invariant.iff_triple,
      cbor_decoder.CBORDecoder.invariant, cred.IdCred.invariant, buffer.LakeBuffer.invariant,
      buffer.LakeBuffer.len, core.slice.Slice.len]
    all_goals grind))

@[spec]
theorem buffer.LakeBuffer.extend_reserve.range_triple {N : Std.Usize} (self : buffer.LakeBuffer N)
    (length : Std.Usize) (h : self.length.val ≤ N.val) :
    ⦃ ⌜ True ⌝ ⦄ buffer.LakeBuffer.extend_reserve self length
    ⦃ ⇓ res => ⌜ res.2.length.val ≤ N.val ∧ ∀ r, res.1 = core.result.Result.Ok r →
      r.start.val ≤ r.«end».val ∧ r.«end».val ≤ N.val ∧
      res.2.length.val = self.length.val + length.val ⌝ ⦄ := by
  unfold buffer.LakeBuffer.extend_reserve
  hax_mvcgen
  all_goals grind

/-- Below 24, the low bits of the first byte of an array are its length. -/
@[spec]
theorem cbor_decoder.CBORDecoder.array.pos_triple (self : cbor_decoder.CBORDecoder)
    (h : self.pos.val ≤ self.buf.val.length) :
    ⦃ ⌜ True ⌝ ⦄ cbor_decoder.CBORDecoder.array self
    ⦃ ⇓ res => ⌜ res.2.pos.val ≤ res.2.buf.val.length ∧
      ∀ n (hp : self.pos.val < self.buf.val.length), res.1 = core.result.Result.Ok n →
        (self.buf.val[self.pos.val] &&& 31#u8).val < 24 →
        n.val = (self.buf.val[self.pos.val] &&& 31#u8).val ⌝ ⦄ := by
  unfold cbor_decoder.CBORDecoder.array
  parser_mvcgen [cbor_decoder.CBORDecoder.read,
    cbor_decoder.CBORDecoder.as_usize, core.ops.range.RangeInclusive.new,
    core.ops.range.RangeInclusive.contains,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound,
    core.ops.range.after_start, core.ops.range.before_end, core.ops.range.bound_le,
    core.U8.Insts.CoreCmpPartialOrdU8, core.mkUPartialOrd, core.num.U16.from_be_bytes,
    core.Usize.Insts.CoreConvertFromU16.from]
  all_goals grind [Nat.compare_eq_gt, U8.cast_Usize_val_eq]

@[spec]
theorem lake_parser.parse_suites_i_loop.triple (iter : core.ops.range.Range Std.Usize)
    (decoder : cbor_decoder.CBORDecoder) (suites : buffer.LakeBuffer 9#usize)
    (result : core.result.Result Unit cbor_decoder.CBORError)
    (hk : iter.start.val ≤ iter.«end».val) (he : iter.«end».val ≤ 9) (hl : suites.length.val ≤ 9)
    (h : decoder.pos.val ≤ decoder.buf.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    lake_parser.parse_suites_i_loop iter decoder suites result
    ⦃ ⇓ res => ⌜ res.2.1.val ≤ res.1.val.length ∧ res.2.2.1.length = suites.length ⌝ ⦄ := by
  unfold lake_parser.parse_suites_i_loop
  apply loop_spec
    (inv := fun (p : core.ops.range.Range Std.Usize × cbor_decoder.CBORDecoder ×
        buffer.LakeBuffer 9#usize × core.result.Result Unit cbor_decoder.CBORError) =>
      p.1.«end» = iter.«end» ∧ p.1.start.val ≤ iter.«end».val ∧
      p.2.1.pos.val ≤ p.2.1.buf.val.length ∧ p.2.2.1.length = suites.length)
    (rel := (· < ·)) (termination := fun p => iter.«end».val - p.1.start.val)
    (hwf := wellFounded_lt)
  · exact ⟨rfl, hk, h, rfl⟩
  · intro p hp
    obtain ⟨⟨i, e'⟩, d, su, r1⟩ := p
    obtain ⟨he', hi, hd, hs⟩ := hp
    simp only at he' hi hd hs
    subst he'
    unfold lake_parser.parse_suites_i_loop.body
    hax_mvcgen [core.result.Result.is_ok]
    all_goals first
      | grind

@[spec]
theorem lake_parser.parse_suites_i.triple (decoder : cbor_decoder.CBORDecoder)
    (h : decoder.pos.val ≤ decoder.buf.val.length) :
    ⦃ ⌜ True ⌝ ⦄ lake_parser.parse_suites_i decoder
    ⦃ ⇓ res => ⌜ ∀ p, res = core.result.Result.Ok p →
      0 < p.1.length.val ∧ p.1.length.val ≤ 9 ∧ p.2.pos.val ≤ p.2.buf.val.length ⌝ ⦄ := by
  unfold lake_parser.parse_suites_i
  parser_mvcgen [buffer.LakeBuffer.Insts.CoreDefaultDefault.default,
    cbor_decoder.CBORDecoder.current, cbor_decoder.CBORDecoder.type_of,
    cbor_decoder.CBORDecoder.info_of, core.result.Result.or,
    core.ops.range.Range.contains, core.ops.range.bound_le, core.ops.range.bound_lt,
    core.U8.Insts.CoreCmpPartialOrdU8, core.mkUPartialOrd]
  all_goals grind [Nat.compare_eq_gt, Nat.compare_eq_lt]

theorem lake_parser.parse_suites_i.spec.proof (decoder : cbor_decoder.CBORDecoder) :
  lake_parser.parse_suites_i.spec decoder
  := by
  unfold lake_parser.parse_suites_i.spec lake_parser.parse_suites_i.pre
  intro hpre
  simp only [cbor_decoder.CBORDecoder.invariant.holds_iff] at hpre
  from_triple (lake_parser.parse_suites_i.triple decoder hpre) with lake_parser.parse_suites_i.post

@[spec]
theorem cbor_decoder.CBORDecoder.bytes_sized.len_triple (self : cbor_decoder.CBORDecoder)
    (n : Std.Usize) (h : self.pos.val ≤ self.buf.val.length) :
    ⦃ ⌜ True ⌝ ⦄ cbor_decoder.CBORDecoder.bytes_sized self n
    ⦃ ⇓ res => ⌜ res.2.pos.val ≤ res.2.buf.val.length ∧
      ∀ b, res.1 = core.result.Result.Ok b → b.val.length = n.val ⌝ ⦄ := by
  unfold cbor_decoder.CBORDecoder.bytes_sized
  hax_mvcgen [core.slice.Slice.len,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]
  all_goals grind

@[spec]
theorem conn_id.ConnId.from_decoder.triple (decoder : cbor_decoder.CBORDecoder)
    (h : decoder.pos.val ≤ decoder.buf.val.length) :
    ⦃ ⌜ True ⌝ ⦄ conn_id.ConnId.from_decoder decoder
    ⦃ ⇓ res => ⌜ res.2.pos.val ≤ res.2.buf.val.length ∧
      ∀ c, res.1 = core.result.Result.Ok c → conn_id.ConnId.valid c ⌝ ⦄ :=
  conn_id.ConnId.from_decoder.valid_triple decoder h

@[spec]
theorem lake_parser.parse_eads.triple (buffer1 : Slice Std.U8) :
    ⦃ ⌜ True ⌝ ⦄ lake_parser.parse_eads buffer1
    ⦃ ⇓ r => ⌜ ∀ e, r = core.result.Result.Ok e → ead.EadItems.valid e ⌝ ⦄ :=
  Triple.of_entails_right _ (lake_parser.parse_eads.spec.proof buffer1) (by
    simp
    intro r hr e he
    subst he
    simpa [lake_parser.parse_eads.post] using (ead.EadItems.invariant.holds_iff_valid e).1
      (by simpa [RustM.holds, Triple] using hr))

@[spec]
theorem ead.EadItems.new.triple :
    ⦃ ⌜ True ⌝ ⦄ ead.EadItems.new ⦃ ⇓ e => ⌜ ead.EadItems.valid e ⌝ ⦄ :=
  Triple.of_entails_right _ ead.EadItems.new.spec.proof (by
    simp
    intro e he
    exact (ead.EadItems.invariant.holds_iff_valid e).1
      (by simpa [ead.EadItems.new.post, RustM.holds, Triple] using he))

@[spec]
theorem lake_parser.parse_message_1.triple (rcvd_message_1 : buffer.LakeBuffer 192#usize)
    (h : rcvd_message_1.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake_parser.parse_message_1 rcvd_message_1
    ⦃ ⇓ r => ⌜ ∀ p, r = core.result.Result.Ok p → 0 < p.2.1.length.val ∧
      p.2.1.length.val ≤ 9 ∧ conn_id.ConnId.valid p.2.2.2.1 ∧ ead.EadItems.valid p.2.2.2.2 ⌝ ⦄ := by
  unfold lake_parser.parse_message_1
  parser_mvcgen []
  all_goals first
    | grind
    | grind [Array.to_slice_mut, Array.to_slice]

theorem lake_parser.parse_message_1.spec.proof (rcvd_message_1 : buffer.LakeBuffer 192#usize) :
  lake_parser.parse_message_1.spec rcvd_message_1
  := by
  unfold lake_parser.parse_message_1.spec lake_parser.parse_message_1.pre
  intro hpre
  have h := (buffer.LakeBuffer.invariant.holds_iff _).1 hpre
  from_triple (lake_parser.parse_message_1.triple rcvd_message_1 h) with lake_parser.parse_message_1.post

@[spec]
theorem lake_parser.parse_message_2.triple (rcvd_message_2 : buffer.LakeBuffer 192#usize)
    (h : rcvd_message_2.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake_parser.parse_message_2 rcvd_message_2
    ⦃ ⇓ r => ⌜ ∀ p, r = core.result.Result.Ok p → p.2.length.val ≤ 192 ⌝ ⦄ := by
  unfold lake_parser.parse_message_2
  parser_mvcgen []
  all_goals first
    | grind
    | grind [Array.to_slice_mut, Array.to_slice]

theorem lake_parser.parse_message_2.spec.proof (rcvd_message_2 : buffer.LakeBuffer 192#usize) :
  lake_parser.parse_message_2.spec rcvd_message_2
  := by
  unfold lake_parser.parse_message_2.spec lake_parser.parse_message_2.pre
  intro hpre
  have h := (buffer.LakeBuffer.invariant.holds_iff _).1 hpre
  from_triple (lake_parser.parse_message_2.triple rcvd_message_2 h) with lake_parser.parse_message_2.post

theorem lake_parser.parse_bstr_message.spec.proof (msg : buffer.LakeBuffer 192#usize) :
  lake_parser.parse_bstr_message.spec msg
  := by
  unfold lake_parser.parse_bstr_message.spec lake_parser.parse_bstr_message.pre lake_parser.parse_bstr_message
  intro hpre
  hax_mvcgen [cbor_decoder.CBORDecoder.new, cbor_decoder.CBORDecoder.finished,
    cbor_decoder.CBORDecoder.position, cbor_decoder.CBORDecoder.ensure_finished,
    cbor_decoder.CBORDecoder.remaining_buffer, core.slice.Slice.get, consts.P256_ELEM_LEN,
    error.LAKEError.Insts.CoreConvertFromCBORError, core.result.Result.map_err,
    core.result.Result.is_ok, buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX,
    cred.Credential.by_kid.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_and_dress_naked_cosekey.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_ccs.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_3.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    psk.BufferPsk.new_from_slice, consts.MIN_PSK_LEN, core.Usize.Insts.CoreConvertFromU8.from,
    core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    error.LAKEError.Insts.CoreConvertFromCBORError.from]
  all_goals grind

@[spec]
theorem cbor_decoder.CBORDecoder.any_as_encoded.pos_triple (self : cbor_decoder.CBORDecoder)
    (h : self.pos.val ≤ self.buf.val.length) :
    ⦃ ⌜ True ⌝ ⦄ cbor_decoder.CBORDecoder.any_as_encoded self
    ⦃ ⇓ res => ⌜ res.2.pos.val ≤ res.2.buf.val.length ⌝ ⦄ := by
  have hs := cbor_decoder.CBORDecoder.any_as_encoded.spec.proof self
  unfold cbor_decoder.CBORDecoder.any_as_encoded.spec cbor_decoder.CBORDecoder.any_as_encoded.pre at hs
  simp only [cbor_decoder.CBORDecoder.any_as_encoded.post_eq,
    cbor_decoder.CBORDecoder.invariant.holds_iff] at hs
  exact hs h

@[spec]
theorem cred.IdCred.from_encoded_value.triple (value : Slice Std.U8) :
    ⦃ ⌜ True ⌝ ⦄ cred.IdCred.from_encoded_value value
    ⦃ ⇓ r => ⌜ ∀ c, r = core.result.Result.Ok c → c.bytes.length.val ≤ 192 ⌝ ⦄ :=
  Triple.of_entails_right _ (cred.IdCred.from_encoded_value.spec.proof value) (by
    simp only [cred.IdCred.from_encoded_value.post]
    simp
    intro r hr c hc
    subst hc
    hax_mvcgen [cred.IdCred.invariant, buffer.LakeBuffer.invariant] at hr
    grind)

@[spec]
theorem lake_parser.decode_plaintext_2_sized.triple (plaintext_2 : buffer.LakeBuffer 192#usize) (sig_or_mac_len : Std.Usize)
    (h : plaintext_2.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake_parser.decode_plaintext_2_sized plaintext_2 sig_or_mac_len
    ⦃ ⇓ r => ⌜ ∀ p, r = core.result.Result.Ok p → conn_id.ConnId.valid p.1 ∧
      p.2.1.bytes.length.val ≤ 192 ∧ ead.EadItems.valid p.2.2.2 ⌝ ⦄ := by
  unfold lake_parser.decode_plaintext_2_sized
  parser_mvcgen []
  all_goals first
    | grind
    | grind [Array.to_slice_mut, Array.to_slice]

theorem lake_parser.decode_plaintext_2_sized.spec.proof (plaintext_2 : buffer.LakeBuffer 192#usize) (sig_or_mac_len : Std.Usize) :
  lake_parser.decode_plaintext_2_sized.spec plaintext_2 sig_or_mac_len
  := by
  unfold lake_parser.decode_plaintext_2_sized.spec lake_parser.decode_plaintext_2_sized.pre
  intro hpre
  have h := (buffer.LakeBuffer.invariant.holds_iff _).1 hpre
  from_triple (lake_parser.decode_plaintext_2_sized.triple plaintext_2 sig_or_mac_len h) with lake_parser.decode_plaintext_2_sized.post

@[spec]
theorem lake_parser.decode_plaintext_3_sized.triple (plaintext_3 : buffer.LakeBuffer 192#usize) (sig_or_mac_len : Std.Usize)
    (h : plaintext_3.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake_parser.decode_plaintext_3_sized plaintext_3 sig_or_mac_len
    ⦃ ⇓ r => ⌜ ∀ p, r = core.result.Result.Ok p → p.1.bytes.length.val ≤ 192 ∧
      ead.EadItems.valid p.2.2 ⌝ ⦄ := by
  unfold lake_parser.decode_plaintext_3_sized
  parser_mvcgen []
  all_goals first
    | grind
    | grind [Array.to_slice_mut, Array.to_slice]

theorem lake_parser.decode_plaintext_3_sized.spec.proof (plaintext_3 : buffer.LakeBuffer 192#usize) (sig_or_mac_len : Std.Usize) :
  lake_parser.decode_plaintext_3_sized.spec plaintext_3 sig_or_mac_len
  := by
  unfold lake_parser.decode_plaintext_3_sized.spec lake_parser.decode_plaintext_3_sized.pre
  intro hpre
  have h := (buffer.LakeBuffer.invariant.holds_iff _).1 hpre
  from_triple (lake_parser.decode_plaintext_3_sized.triple plaintext_3 sig_or_mac_len h) with lake_parser.decode_plaintext_3_sized.post

@[spec]
theorem lake_parser.parse_message_3.triple (rcvd_message_3 : buffer.LakeBuffer 192#usize)
    (h : rcvd_message_3.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake_parser.parse_message_3 rcvd_message_3
    ⦃ ⇓ r => ⌜ ∀ p, r = core.result.Result.Ok p → p.length.val ≤ 192 ⌝ ⦄ := by
  unfold lake_parser.parse_message_3
  parser_mvcgen [lake_parser.parse_bstr_message]
  all_goals first
    | grind
    | grind [Array.to_slice_mut, Array.to_slice]

theorem lake_parser.parse_message_3.spec.proof (rcvd_message_3 : buffer.LakeBuffer 192#usize) :
  lake_parser.parse_message_3.spec rcvd_message_3
  := by
  unfold lake_parser.parse_message_3.spec lake_parser.parse_message_3.pre
  intro hpre
  have h := (buffer.LakeBuffer.invariant.holds_iff _).1 hpre
  from_triple (lake_parser.parse_message_3.triple rcvd_message_3 h) with lake_parser.parse_message_3.post

@[spec]
theorem lake_parser.decode_plaintext_2.triple (plaintext_2 : buffer.LakeBuffer 192#usize)
    (h : plaintext_2.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake_parser.decode_plaintext_2 plaintext_2
    ⦃ ⇓ r => ⌜ ∀ p, r = core.result.Result.Ok p → conn_id.ConnId.valid p.1 ∧
      p.2.1.bytes.length.val ≤ 192 ∧ ead.EadItems.valid p.2.2.2 ⌝ ⦄ := by
  unfold lake_parser.decode_plaintext_2
  parser_mvcgen []
  all_goals first
    | grind
    | grind [Array.to_slice_mut, Array.to_slice]

theorem lake_parser.decode_plaintext_2.spec.proof (plaintext_2 : buffer.LakeBuffer 192#usize) :
  lake_parser.decode_plaintext_2.spec plaintext_2
  := by
  unfold lake_parser.decode_plaintext_2.spec lake_parser.decode_plaintext_2.pre
  intro hpre
  have h := (buffer.LakeBuffer.invariant.holds_iff _).1 hpre
  from_triple (lake_parser.decode_plaintext_2.triple plaintext_2 h) with lake_parser.decode_plaintext_2.post

@[spec]
theorem lake_parser.decode_plaintext_2_sig.triple (plaintext_2 : buffer.LakeBuffer 192#usize) (suite : LAKESuite)
    (h : plaintext_2.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake_parser.decode_plaintext_2_sig plaintext_2 suite
    ⦃ ⇓ r => ⌜ ∀ p, r = core.result.Result.Ok p → conn_id.ConnId.valid p.1 ∧
      p.2.1.bytes.length.val ≤ 192 ∧ p.2.2.1.length.val ≤ 64 ∧ ead.EadItems.valid p.2.2.2 ⌝ ⦄ := by
  unfold lake_parser.decode_plaintext_2_sig
  parser_mvcgen [LAKESuite.signature_length]
  all_goals first
    | grind
    | grind [Array.to_slice_mut, Array.to_slice]

theorem lake_parser.decode_plaintext_2_sig.spec.proof (plaintext_2 : buffer.LakeBuffer 192#usize) (suite : LAKESuite) :
  lake_parser.decode_plaintext_2_sig.spec plaintext_2 suite
  := by
  unfold lake_parser.decode_plaintext_2_sig.spec lake_parser.decode_plaintext_2_sig.pre
  intro hpre
  have h := (buffer.LakeBuffer.invariant.holds_iff _).1 hpre
  from_triple (lake_parser.decode_plaintext_2_sig.triple plaintext_2 suite h) with lake_parser.decode_plaintext_2_sig.post

@[spec]
theorem lake_parser.decode_plaintext_2_psk.triple (plaintext_2 : buffer.LakeBuffer 192#usize)
    (h : plaintext_2.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake_parser.decode_plaintext_2_psk plaintext_2
    ⦃ ⇓ r => ⌜ ∀ p, r = core.result.Result.Ok p → conn_id.ConnId.valid p.1 ∧ ead.EadItems.valid p.2 ⌝ ⦄ := by
  unfold lake_parser.decode_plaintext_2_psk
  parser_mvcgen []
  all_goals first
    | grind
    | grind [Array.to_slice_mut, Array.to_slice]

theorem lake_parser.decode_plaintext_2_psk.spec.proof (plaintext_2 : buffer.LakeBuffer 192#usize) :
  lake_parser.decode_plaintext_2_psk.spec plaintext_2
  := by
  unfold lake_parser.decode_plaintext_2_psk.spec lake_parser.decode_plaintext_2_psk.pre
  intro hpre
  have h := (buffer.LakeBuffer.invariant.holds_iff _).1 hpre
  from_triple (lake_parser.decode_plaintext_2_psk.triple plaintext_2 h) with lake_parser.decode_plaintext_2_psk.post

@[spec]
theorem lake_parser.decode_plaintext_3.triple (plaintext_3 : buffer.LakeBuffer 192#usize)
    (h : plaintext_3.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake_parser.decode_plaintext_3 plaintext_3
    ⦃ ⇓ r => ⌜ ∀ p, r = core.result.Result.Ok p → p.1.bytes.length.val ≤ 192 ∧ ead.EadItems.valid p.2.2 ⌝ ⦄ := by
  unfold lake_parser.decode_plaintext_3
  parser_mvcgen []
  all_goals first
    | grind
    | grind [Array.to_slice_mut, Array.to_slice]

theorem lake_parser.decode_plaintext_3.spec.proof (plaintext_3 : buffer.LakeBuffer 192#usize) :
  lake_parser.decode_plaintext_3.spec plaintext_3
  := by
  unfold lake_parser.decode_plaintext_3.spec lake_parser.decode_plaintext_3.pre
  intro hpre
  have h := (buffer.LakeBuffer.invariant.holds_iff _).1 hpre
  from_triple (lake_parser.decode_plaintext_3.triple plaintext_3 h) with lake_parser.decode_plaintext_3.post

@[spec]
theorem lake_parser.decode_plaintext_3_sig.triple (plaintext_3 : buffer.LakeBuffer 192#usize) (suite : LAKESuite)
    (h : plaintext_3.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake_parser.decode_plaintext_3_sig plaintext_3 suite
    ⦃ ⇓ r => ⌜ ∀ p, r = core.result.Result.Ok p → p.1.bytes.length.val ≤ 192 ∧
      p.2.1.length.val ≤ 64 ∧ ead.EadItems.valid p.2.2 ⌝ ⦄ := by
  unfold lake_parser.decode_plaintext_3_sig
  parser_mvcgen [LAKESuite.signature_length]
  all_goals first
    | grind
    | grind [Array.to_slice_mut, Array.to_slice]

theorem lake_parser.decode_plaintext_3_sig.spec.proof (plaintext_3 : buffer.LakeBuffer 192#usize) (suite : LAKESuite) :
  lake_parser.decode_plaintext_3_sig.spec plaintext_3 suite
  := by
  unfold lake_parser.decode_plaintext_3_sig.spec lake_parser.decode_plaintext_3_sig.pre
  intro hpre
  have h := (buffer.LakeBuffer.invariant.holds_iff _).1 hpre
  from_triple (lake_parser.decode_plaintext_3_sig.triple plaintext_3 suite h) with lake_parser.decode_plaintext_3_sig.post

@[spec]
theorem lake_parser.decode_plaintext_3_psk.triple (plaintext_3 : buffer.LakeBuffer 192#usize)
    (h : plaintext_3.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake_parser.decode_plaintext_3_psk plaintext_3
    ⦃ ⇓ r => ⌜ ∀ p, r = core.result.Result.Ok p → ead.EadItems.valid p ⌝ ⦄ := by
  unfold lake_parser.decode_plaintext_3_psk
  parser_mvcgen []
  all_goals first
    | grind
    | grind [Array.to_slice_mut, Array.to_slice]

theorem lake_parser.decode_plaintext_3_psk.spec.proof (plaintext_3 : buffer.LakeBuffer 192#usize) :
  lake_parser.decode_plaintext_3_psk.spec plaintext_3
  := by
  unfold lake_parser.decode_plaintext_3_psk.spec lake_parser.decode_plaintext_3_psk.pre
  intro hpre
  have h := (buffer.LakeBuffer.invariant.holds_iff _).1 hpre
  from_triple (lake_parser.decode_plaintext_3_psk.triple plaintext_3 h) with lake_parser.decode_plaintext_3_psk.post

theorem lake_parser.decode_plaintext_3a.spec.proof (plaintext_3 : buffer.LakeBuffer 192#usize) :
  lake_parser.decode_plaintext_3a.spec plaintext_3
  := by
  unfold lake_parser.decode_plaintext_3a.spec lake_parser.decode_plaintext_3a.pre lake_parser.decode_plaintext_3a
  intro hpre
  hax_mvcgen [cbor_decoder.CBORDecoder.new, cbor_decoder.CBORDecoder.finished,
    cbor_decoder.CBORDecoder.position, cbor_decoder.CBORDecoder.ensure_finished,
    cbor_decoder.CBORDecoder.remaining_buffer, core.slice.Slice.get, consts.P256_ELEM_LEN,
    error.LAKEError.Insts.CoreConvertFromCBORError, core.result.Result.map_err,
    core.result.Result.is_ok, buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX,
    cred.Credential.by_kid.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_and_dress_naked_cosekey.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_ccs.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_3.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    psk.BufferPsk.new_from_slice, consts.MIN_PSK_LEN, core.Usize.Insts.CoreConvertFromU8.from,
    core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    error.LAKEError.Insts.CoreConvertFromCBORError.from]
  all_goals grind

@[spec]
theorem lake_parser.decode_plaintext_4.triple (plaintext_4 : buffer.LakeBuffer 192#usize)
    (h : plaintext_4.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake_parser.decode_plaintext_4 plaintext_4
    ⦃ ⇓ r => ⌜ ∀ p, r = core.result.Result.Ok p → ead.EadItems.valid p ⌝ ⦄ := by
  unfold lake_parser.decode_plaintext_4
  parser_mvcgen []
  all_goals first
    | grind
    | grind [Array.to_slice_mut, Array.to_slice]

theorem lake_parser.decode_plaintext_4.spec.proof (plaintext_4 : buffer.LakeBuffer 192#usize) :
  lake_parser.decode_plaintext_4.spec plaintext_4
  := by
  unfold lake_parser.decode_plaintext_4.spec lake_parser.decode_plaintext_4.pre
  intro hpre
  have h := (buffer.LakeBuffer.invariant.holds_iff _).1 hpre
  from_triple (lake_parser.decode_plaintext_4.triple plaintext_4 h) with lake_parser.decode_plaintext_4.post

end lakers_shared
