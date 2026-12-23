module
public import Aeneas
public import CoreModels
public import LakersShared.Extraction.Types
public import LakersShared.Extraction.Funs
public import LakersShared.Extraction.Specs
public import LakersShared.Verification.CborDecoder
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

theorem conn_id.ConnIdType.classify.spec.proof (byte : Std.U8) :
  conn_id.ConnIdType.classify.spec byte
  := by
  unfold conn_id.ConnIdType.classify.spec conn_id.ConnIdType.classify
  hax_mvcgen

theorem conn_id.ConnIdType.length.spec.proof (self : conn_id.ConnIdType) :
  conn_id.ConnIdType.length.spec self
  := by
  unfold conn_id.ConnIdType.length.spec conn_id.ConnIdType.length
  hax_mvcgen
  scalar_tac

theorem conn_id.ConnId.invariant.spec.proof (self : conn_id.ConnId) :
  conn_id.ConnId.invariant.spec self
  := by
  unfold conn_id.ConnId.invariant.spec conn_id.ConnId.invariant
  hax_mvcgen [conn_id.ConnIdType.classify, conn_id.ConnIdType.length]
  all_goals first | grind | scalar_tac

theorem conn_id.ConnId.from_int_raw.spec.proof (raw : Std.U8) :
  conn_id.ConnId.from_int_raw.spec raw
  := by
  unfold conn_id.ConnId.from_int_raw.spec conn_id.ConnId.from_int_raw
  intro hpre
  hax_mvcgen [conn_id.ConnId.invariant, conn_id.ConnIdType.classify, conn_id.ConnIdType.length,
    consts.MAX_CONNID_ENCODED_LEN]
  all_goals grind

def conn_id.ConnId.valid_first_byte (b : Std.U8) : Prop :=
  (b.val >>> 5 ≤ 1 ∧ (b &&& 31#u8).val < 24) ∨ (b.val >>> 5 = 2 ∧ (b &&& 31#u8).val + 1 ≤ 8)

theorem conn_id.ConnId.index_zero_ok (self : conn_id.ConnId) :
    ∃ b, Array.index_usize self 0#usize = ok b := by
  apply Hax.triple_noThrow_exists_ok (Q := fun _ => ⌜True⌝)
  hax_mvcgen
  grind

theorem conn_id.ConnId.invariant.byte (self : conn_id.ConnId) (b : Std.U8)
    (h : (conn_id.ConnId.invariant self).holds) (hb : Array.index_usize self 0#usize = ok b) :
    conn_id.ConnId.valid_first_byte b := by
  have hspec : ⦃ ⌜ True ⌝ ⦄ conn_id.ConnId.invariant self
      ⦃ ⇓ r => ⌜ r = true → conn_id.ConnId.valid_first_byte b ⌝ ⦄ := by
    clear h
    unfold conn_id.ConnId.invariant conn_id.ConnId.valid_first_byte
    rw [hb]
    hax_mvcgen [conn_id.ConnIdType.classify, conn_id.ConnIdType.length,
      consts.MAX_CONNID_ENCODED_LEN]
    all_goals first | grind | scalar_tac
  obtain ⟨v, hv⟩ := Hax.triple_noThrow_exists_ok hspec
  have hv_true : v = true := by
    simpa [RustM.holds, hv, Triple, WP.wp, PredTrans.apply, Functor.map] using h
  exact Hax.triple_noThrow_elim hspec hv hv_true

theorem conn_id.ConnId.classify.spec.proof (self : conn_id.ConnId) :
  conn_id.ConnId.classify.spec self
  := by
  unfold conn_id.ConnId.classify.spec conn_id.ConnId.classify.pre conn_id.ConnId.classify
  intro h
  obtain ⟨b, hb⟩ := conn_id.ConnId.index_zero_ok self
  have hp := conn_id.ConnId.invariant.byte self b h hb
  unfold conn_id.ConnId.valid_first_byte at hp
  clear h
  rw [hb]
  hax_mvcgen [conn_id.ConnIdType.classify]
  all_goals grind

theorem conn_id.ConnId.as_slice.spec.proof (self : conn_id.ConnId) :
  conn_id.ConnId.as_slice.spec self
  := by
  unfold conn_id.ConnId.as_slice.spec conn_id.ConnId.as_slice.pre conn_id.ConnId.as_slice
    conn_id.ConnId.classify
  intro h
  obtain ⟨b, hb⟩ := conn_id.ConnId.index_zero_ok self
  have hp := conn_id.ConnId.invariant.byte self b h hb
  unfold conn_id.ConnId.valid_first_byte at hp
  clear h
  rw [hb]
  hax_mvcgen [conn_id.ConnIdType.classify, core.Usize.Insts.CoreConvertFromU8.from,
    core.Array.Insts.CoreOpsIndexIndex.index, core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get]
  all_goals first | grind | scalar_tac

theorem conn_id.ConnId.as_cbor.spec.proof (self : conn_id.ConnId) :
  conn_id.ConnId.as_cbor.spec self
  := by
  unfold conn_id.ConnId.as_cbor.spec conn_id.ConnId.as_cbor.pre conn_id.ConnId.as_cbor
    conn_id.ConnId.classify
  intro h
  obtain ⟨b, hb⟩ := conn_id.ConnId.index_zero_ok self
  have hp := conn_id.ConnId.invariant.byte self b h hb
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

@[spec]
theorem conn_id.ConnId.from_slice_loop0.spec (input : Slice Std.U8) (s : Array Std.U8 8#usize)
    (i : Std.Usize) (h1 : i.val ≤ input.val.length) (h2 : input.val.length ≤ 7) :
    ⦃ ⌜ True ⌝ ⦄ conn_id.ConnId.from_slice_loop0 input s i
    ⦃ ⇓ res => ⌜ res.val[0]! = s.val[0]! ⌝ ⦄ := by
  unfold conn_id.ConnId.from_slice_loop0
  apply loop_spec
    (inv := fun (p : Array Std.U8 8#usize × Std.Usize) =>
      p.2.val ≤ input.val.length ∧ p.1.val[0]! = s.val[0]!)
    (rel := (· < ·)) (termination := fun p => input.val.length - p.2.val)
    (hwf := wellFounded_lt)
  · exact ⟨h1, rfl⟩
  · intro x hx
    obtain ⟨a, j⟩ := x
    unfold conn_id.ConnId.from_slice_loop0.body
    hax_mvcgen [core.slice.Slice.len]
    all_goals grind

@[spec]
theorem conn_id.ConnId.from_slice_loop1.spec (input : Slice Std.U8) (s : Array Std.U8 8#usize)
    (i : Std.Usize) (h1 : i.val ≤ input.val.length) (h2 : input.val.length ≤ 7) :
    ⦃ ⌜ True ⌝ ⦄ conn_id.ConnId.from_slice_loop1 input s i
    ⦃ ⇓ res => ⌜ res.val[0]! = s.val[0]! ⌝ ⦄ := by
  unfold conn_id.ConnId.from_slice_loop1
  apply loop_spec
    (inv := fun (p : Array Std.U8 8#usize × Std.Usize) =>
      p.2.val ≤ input.val.length ∧ p.1.val[0]! = s.val[0]!)
    (rel := (· < ·)) (termination := fun p => input.val.length - p.2.val)
    (hwf := wellFounded_lt)
  · exact ⟨h1, rfl⟩
  · intro x hx
    obtain ⟨a, j⟩ := x
    unfold conn_id.ConnId.from_slice_loop1.body
    hax_mvcgen [core.slice.Slice.len]
    all_goals grind

theorem conn_id.ConnId.index_zero_eq (self : conn_id.ConnId) (b : Std.U8)
    (hb : Array.index_usize self 0#usize = ok b) : b = self.val[0]! := by
  have hs : ⦃ ⌜ True ⌝ ⦄ Array.index_usize self 0#usize ⦃ ⇓ r => ⌜ r = self.val[0]! ⌝ ⦄ := by
    hax_mvcgen
    all_goals grind
  exact Hax.triple_noThrow_elim hs hb

theorem conn_id.ConnId.invariant.of_first (self : conn_id.ConnId)
    (h : conn_id.ConnId.valid_first_byte self.val[0]!) :
    (conn_id.ConnId.invariant self).holds := by
  obtain ⟨b, hb⟩ := conn_id.ConnId.index_zero_ok self
  rw [← conn_id.ConnId.index_zero_eq self b hb] at h
  unfold conn_id.ConnId.valid_first_byte at h
  unfold RustM.holds conn_id.ConnId.invariant
  rw [hb]
  hax_mvcgen [conn_id.ConnIdType.classify, conn_id.ConnIdType.length,
    consts.MAX_CONNID_ENCODED_LEN]
  all_goals first | grind | scalar_tac

theorem conn_id.ConnId.or_64_valid (x : Std.U8) (h : x.val ≤ 7) :
    ((x ||| 64#u8).val >>> 5 ≤ 1 ∧ ((x ||| 64#u8) &&& 31#u8).val < 24) ∨
    ((x ||| 64#u8).val >>> 5 = 2 ∧ ((x ||| 64#u8) &&& 31#u8).val + 1 ≤ 8) := by
  simp only [UScalar.val_and, UScalar.val_or, UScalar.ofNatCore_val_eq]
  generalize x.val = n at h ⊢
  revert n
  decide

theorem conn_id.ConnId.from_slice.post_some (input : Slice Std.U8) (c : conn_id.ConnId)
    (h : conn_id.ConnId.valid_first_byte c.val[0]!) :
    (wp⟦conn_id.ConnId.from_slice.post input (core.option.Option.Some c)⟧
      (fun a => wp⟦(pure (a = true) : RustM Prop)⟧ (PostCond.noThrow fun p => ⌜p⌝),
        ExceptConds.false)).down := by
  have h2 := conn_id.ConnId.invariant.of_first c h
  simp only [RustM.holds, Triple] at h2
  simpa [conn_id.ConnId.from_slice.post] using h2 trivial

theorem conn_id.ConnId.from_slice.spec.proof (input : Slice Std.U8) :
  conn_id.ConnId.from_slice.spec input
  := by
  unfold conn_id.ConnId.from_slice.spec conn_id.ConnId.from_slice
  hax_mvcgen [core.slice.Slice.len, consts.MAX_CONNID_ENCODED_LEN, conn_id.ConnIdType.classify]
  all_goals first
    | grind
    | (apply conn_id.ConnId.from_slice.post_some
       unfold conn_id.ConnId.valid_first_byte
       grind [conn_id.ConnId.or_64_valid])

/-- `hax_mvcgen` unpacks every hypothesis of the form `(..).holds`; the name hides it. -/
@[irreducible]
def conn_id.ConnId.valid (c : conn_id.ConnId) : Prop := (conn_id.ConnId.invariant c).holds

theorem conn_id.ConnId.invariant.iff_triple (c : conn_id.ConnId) :
    ⦃ ⌜ True ⌝ ⦄ conn_id.ConnId.invariant c
    ⦃ ⇓ r => ⌜ r = true ↔ conn_id.ConnId.valid c ⌝ ⦄ := by
  have h := conn_id.ConnId.invariant.spec.proof c
  unfold conn_id.ConnId.invariant.spec at h
  obtain ⟨v, hv⟩ := Hax.triple_noThrow_exists_ok h
  unfold conn_id.ConnId.valid
  rw [hv]
  simp [Triple, WP.wp, PredTrans.apply, RustM.holds, Functor.map]

theorem conn_id.ConnId.valid.of_first (c : conn_id.ConnId)
    (h : conn_id.ConnId.valid_first_byte c.val[0]!) : conn_id.ConnId.valid c := by
  unfold conn_id.ConnId.valid
  exact conn_id.ConnId.invariant.of_first c h

theorem cbor_decoder.CBORDecoder.current.first_triple (self : cbor_decoder.CBORDecoder) :
    ⦃ ⌜ True ⌝ ⦄ cbor_decoder.CBORDecoder.current self
    ⦃ ⇓ r => ⌜ ∀ b, r = core.result.Result.Ok b → b = self.buf.val[self.pos.val]! ⌝ ⦄ := by
  hax_mvcgen [cbor_decoder.CBORDecoder.current, core.slice.Slice.get,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get, core.slice.Slice.len]
  all_goals grind

theorem cbor_decoder.CBORDecoder.read_slice.first_triple (self : cbor_decoder.CBORDecoder)
    (n : Std.Usize) (h : self.pos.val ≤ self.buf.val.length) :
    ⦃ ⌜ True ⌝ ⦄ cbor_decoder.CBORDecoder.read_slice self n
    ⦃ ⇓ res => ⌜ res.2.pos.val ≤ res.2.buf.val.length ∧
      ∀ b, res.1 = core.result.Result.Ok b → b.val.length = n.val ∧
        (0 < n.val → b.val[0]! = self.buf.val[self.pos.val]!) ⌝ ⦄ := by
  have hov := UScalar.overflowing_add_eq self.pos n
  simp only at hov
  unfold cbor_decoder.CBORDecoder.read_slice
  hax_mvcgen [core.slice.Slice.get, core.num.Usize.checked_add, core.num.Usize.overflowing_add,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get]
  all_goals grind

theorem Array.prefix_first {n : Std.Usize} (a : Std.Array Std.U8 n) (t : Slice Std.U8)
    (h : (a.to_slice_mut.1.val.setSlice! 0 t.val).length ≤ Usize.max)
    (ht : 0 < t.val.length) (hn : t.val.length ≤ n.val) :
    (a.to_slice_mut.2 (Slice.from (a.to_slice_mut.1.val.setSlice! 0 t.val) h)).val[0]! =
      t.val[0]! := by
  have ha : a.val.length = n.val := by simp
  simp only [Array.to_slice_mut, Array.to_slice]
  rw [Array.from_slice_val _ _ (by simp)]
  simp only [Slice.from_val]
  rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega)]

theorem conn_id.ConnId.valid_first_byte.of_int (x r : Std.U8)
    (hr : r.val = x.val >>> 5#i32.toNat) (h : r ≤ 1#u8) (hx : x &&& 31#u8 < 24#u8) :
    conn_id.ConnId.valid_first_byte x := by
  unfold conn_id.ConnId.valid_first_byte
  have h5 : (5#i32).toNat = 5 := by decide
  rw [h5] at hr
  left
  constructor <;> scalar_tac

theorem conn_id.ConnId.valid_first_byte.of_bstr (x r : Std.U8) (n : Std.Usize)
    (hr : r.val = x.val >>> 5#i32.toNat) (h : r = 2#u8)
    (hn : n.val = 1 + (UScalar.cast UScalarTy.Usize (x &&& 31#u8)).val) (hle : ¬ n > 8#usize) :
    conn_id.ConnId.valid_first_byte x := by
  unfold conn_id.ConnId.valid_first_byte
  have h5 : (5#i32).toNat = 5 := by decide
  rw [h5] at hr
  have hc : (UScalar.cast UScalarTy.Usize (x &&& 31#u8)).val = (x &&& 31#u8).val := by
    simp
  right
  constructor <;> scalar_tac

theorem conn_id.ConnId.from_decoder.valid_triple (decoder : cbor_decoder.CBORDecoder)
    (h : decoder.pos.val ≤ decoder.buf.val.length) :
    ⦃ ⌜ True ⌝ ⦄ conn_id.ConnId.from_decoder decoder
    ⦃ ⇓ res => ⌜ res.2.pos.val ≤ res.2.buf.val.length ∧
      ∀ c, res.1 = core.result.Result.Ok c → conn_id.ConnId.valid c ⌝ ⦄ := by
  unfold conn_id.ConnId.from_decoder
  hax_mvcgen [-cbor_decoder.CBORDecoder.read_slice.triple,
    cbor_decoder.CBORDecoder.current.first_triple, cbor_decoder.CBORDecoder.read_slice.first_triple,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.option.Option.ok_or,
    conn_id.ConnIdType.classify, conn_id.ConnIdType.length, consts.MAX_CONNID_ENCODED_LEN,
    core.slice.Slice.len, core.Array.Insts.CoreOpsIndexIndexMut.index_mut,
    core.array.Array.as_mut_slice, core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut]
  all_goals first
    | grind [Array.to_slice_mut, Array.to_slice]
    | scalar_tac
    | (rename_i back r r2 b hb s hs hcopy
       refine ⟨by simp_all, fun c hc => ?_⟩
       apply conn_id.ConnId.valid.of_first
       simp only [core.result.Result.Ok.injEq] at hc
       have hlen := (r2.2 b hb).1
       have hpos : 0 < b.val.length := by rw [hlen]; scalar_tac
       have hle : b.val.length ≤ (8#usize).val := by rw [hlen]; scalar_tac
       have hfst := (r2.2 b hb).2 (by scalar_tac)
       subst hs
       rw [← hc]
       have hp : (back s).val[0]! = s.val[0]! := Array.prefix_first _ s _ hpos hle
       rw [hp, hfst]
       grind [conn_id.ConnId.valid_first_byte.of_int, conn_id.ConnId.valid_first_byte.of_bstr])

theorem conn_id.ConnId.from_decoder.spec.proof (decoder : cbor_decoder.CBORDecoder) :
  conn_id.ConnId.from_decoder.spec decoder
  := by
  unfold conn_id.ConnId.from_decoder.spec conn_id.ConnId.from_decoder.pre
  simp only [cbor_decoder.CBORDecoder.invariant.holds_iff]
  intro h
  refine Triple.of_entails_right _ (conn_id.ConnId.from_decoder.valid_triple decoder h) ?_
  simp
  rintro r d hd hc
  rcases r with c | e
  all_goals hax_mvcgen [conn_id.ConnId.from_decoder.post, cbor_decoder.CBORDecoder.invariant,
    conn_id.ConnId.invariant.iff_triple, core.slice.Slice.len]
  all_goals grind

end lakers_shared
