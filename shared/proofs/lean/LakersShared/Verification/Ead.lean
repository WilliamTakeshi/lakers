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
    (item : Std.U8) (h : self.length.val ≤ N.val) :
    ⦃ ⌜ True ⌝ ⦄ buffer.LakeBuffer.push self item
    ⦃ ⇓ res => ⌜ res.2.length.val ≤ N.val ∧
      (self.length.val < N.val → res.1 = core.result.Result.Ok () ∧
        res.2.length.val = self.length.val + 1) ⌝ ⦄ := by
  unfold buffer.LakeBuffer.push
  hax_mvcgen [core.slice.Slice.len, core.array.Array.as_slice]
  all_goals grind

theorem buffer.LakeBuffer.extend_from_slice.len_triple {N : Std.Usize}
    (self : buffer.LakeBuffer N) (slice : Slice Std.U8) (h : self.length.val ≤ N.val) :
    ⦃ ⌜ True ⌝ ⦄ buffer.LakeBuffer.extend_from_slice self slice
    ⦃ ⇓ res => ⌜ res.2.length.val ≤ N.val ∧
      (self.length.val + slice.val.length ≤ N.val → N.val < Usize.max / 2 →
        res.1 = core.result.Result.Ok () ∧
        res.2.length.val = self.length.val + slice.val.length) ⌝ ⦄ := by
  unfold buffer.LakeBuffer.extend_from_slice
  hax_mvcgen [core.slice.Slice.len, buffer.LakeBuffer.len, core.array.Array.as_slice,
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
  grind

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
    buffer.LakeBuffer.extend_from_slice.len_triple, ead.EADItem.invariant.eq_triple, core.result.Result.unwrap, core.slice.Slice.len,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.convert.Into.Blanket.into,
    core.Usize.Insts.CoreConvertFromU8.from, core.Usize.Insts.CoreConvertFromU16.from,
    core.num.U8.MAX, core.num.U16.MAX, core.num.U16.to_be_bytes, core.array.Array.as_slice,
    consts.CBOR_MAJOR_BYTE_STRING, core.num.Usize.MAX]
  all_goals grind

theorem ead.EADItem.invariant.facts (self : ead.EADItem) (h : (ead.EADItem.invariant self).holds) :
    self.value.length.val ≤ 64 ∧ ∃ s, buffer.LakeBuffer.as_slice self.value = ok s ∧
      (s.val.length ≠ 0 → ∃ b d, cbor_decoder.CBORDecoder.bytes { buf := s, pos := 0#usize } =
        ok (core.result.Result.Ok b, d) ∧ d.pos.val = d.buf.val.length) := by
  obtain ⟨v, hv⟩ := Hax.triple_noThrow_exists_ok (ead.EADItem.invariant.eq_triple self)
  have hvt : v = true := by
    simpa [RustM.holds, hv, Triple, WP.wp, PredTrans.apply, Functor.map] using h
  subst hvt
  unfold ead.EADItem.invariant at hv
  simp only [buffer.LakeBuffer.invariant] at hv
  by_cases hl : self.value.length ≤ 64#usize
  · simp only [hl, decide_true] at hv
    have hl' : self.value.length.val ≤ 64 := by scalar_tac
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
    simp [hz, hbd, core.result.Result.expect, cbor_decoder.CBORDecoder.finished, hf, massert,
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
    consts.CBOR_MAJOR_UNSIGNED, buffer.LakeBuffer.invariant]
  all_goals grind

def ead.EadItems.slot_ok (o : core.option.Option ead.EADItem) : Prop :=
  match o with
  | none => True
  | some it => (ead.EADItem.invariant it).holds

def ead.EadItems.valid (self : ead.EadItems) : Prop :=
  ∀ j < 4, ead.EadItems.slot_ok self.items.val[j]!

theorem ead.EADItem.invariant.holds_iff (it : ead.EADItem) (b : Bool)
    (h : ead.EADItem.invariant it = ok b) : (ead.EADItem.invariant it).holds ↔ b = true := by
  simp [h, RustM.holds, Triple, WP.wp, PredTrans.apply, Functor.map]

@[spec]
theorem ead.EADItem.invariant.iff_triple (it : ead.EADItem) :
    ⦃ ⌜ True ⌝ ⦄ ead.EADItem.invariant it
    ⦃ ⇓ r => ⌜ r = true ↔ (ead.EADItem.invariant it).holds ⌝ ⦄ := by
  have h := ead.EADItem.invariant.eq_triple it
  obtain ⟨b, hb⟩ := Hax.triple_noThrow_exists_ok h
  rw [ead.EADItem.invariant.holds_iff it b hb, hb]
  simp [Triple, WP.wp, PredTrans.apply]

theorem ead.EadItems.invariant_loop.spec (self : ead.EadItems) (k : Std.Usize) (hk : k.val ≤ 4)
    (hpre : ∀ j < k.val, ead.EadItems.slot_ok self.items.val[j]!) :
    ⦃ ⌜ True ⌝ ⦄ ead.EadItems.invariant_loop { start := k, «end» := 4#usize } self
    ⦃ ⇓ r => ⌜ r = true ↔ ead.EadItems.valid self ⌝ ⦄ := by
  unfold ead.EadItems.invariant_loop
  apply loop_spec
    (inv := fun (it : core.ops.range.Range Std.Usize) =>
      it.«end» = 4#usize ∧ it.start.val ≤ 4 ∧
        ∀ j < it.start.val, ead.EadItems.slot_ok self.items.val[j]!)
    (rel := (· < ·)) (termination := fun it => 4 - it.start.val)
    (hwf := wellFounded_lt)
  · exact ⟨rfl, hk, hpre⟩
  · intro x hx
    obtain ⟨i, e⟩ := x
    obtain ⟨he, hi, hall⟩ := hx
    simp only at he hi hall
    subst he
    unfold ead.EadItems.invariant_loop.body
    hax_mvcgen
    all_goals first
      | grind [ead.EadItems.valid, ead.EadItems.slot_ok]
      | (rename_i r hr it hit b hb hiff
         show (false = true ↔ ead.EadItems.valid self)
         simp only [Bool.false_eq_true, false_iff]
         intro hv
         apply hb
         rw [hiff]
         obtain ⟨hlen, hr⟩ := hr
         have h1 := hv i.val (by scalar_tac)
         rw [getElem!_pos self.items.val i.val (by simpa using hlen), ← hr, hit] at h1
         exact h1)

@[spec]
theorem ead.EadItems.invariant.iff_triple (self : ead.EadItems) :
    ⦃ ⌜ True ⌝ ⦄ ead.EadItems.invariant self
    ⦃ ⇓ r => ⌜ r = true ↔ ead.EadItems.valid self ⌝ ⦄ := by
  unfold ead.EadItems.invariant consts.MAX_EAD_ITEMS
  exact ead.EadItems.invariant_loop.spec self 0#usize (by simp) (by simp)

theorem ead.EadItems.invariant.holds_iff_valid (self : ead.EadItems) :
    (ead.EadItems.invariant self).holds ↔ ead.EadItems.valid self := by
  have h := ead.EadItems.invariant.iff_triple self
  obtain ⟨b, hb⟩ := Hax.triple_noThrow_exists_ok h
  have hiff : b = true ↔ ead.EadItems.valid self := Hax.triple_noThrow_elim h hb
  rw [← hiff]
  simp [hb, RustM.holds, Triple, WP.wp, PredTrans.apply, Functor.map]

theorem ead.EadItems.invariant.spec.proof (self : ead.EadItems) :
  ead.EadItems.invariant.spec self
  := by
  unfold ead.EadItems.invariant.spec
  hax_mvcgen

theorem ead.EadItems.new.spec.proof : ead.EadItems.new.spec := by
  unfold ead.EadItems.new.spec ead.EadItems.new
  hax_mvcgen [core.array.from_fn,
    ead.EadItems.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionEADItem.call_mut]
  first
    | (rename_i a ha r hr
       rw [hr]
       intro j hj
       have hn := ha j (by simpa using hj) _ id
       have hlen : j < a.val.length := by simpa using hj
       rw [getElem!_pos a.val j hlen, ← hn]
       trivial)

theorem ead.EadItems.valid_set (a : Std.Array (core.option.Option ead.EADItem) 4#usize)
    (i : Std.Usize) (x : core.option.Option ead.EADItem)
    (ha : ∀ j < 4, ead.EadItems.slot_ok a.val[j]!) (hx : ead.EadItems.slot_ok x) :
    ∀ j < 4, ead.EadItems.slot_ok (a.set i x).val[j]! := by
  intro j hj
  have hj' := ha j hj
  simp only [Std.Array.set] at *
  by_cases hij : i.val = j
  · subst hij
    have : i.val < a.val.length := by simpa using hj
    simpa [List.getElem?_set_self this] using hx
  · simpa [List.getElem?_set_ne hij] using hj'

theorem Hax.holds_and {a b : RustM Bool} (ha : ∃ x, a = ok x) (hb : ∃ y, b = ok y)
    (h : (do let v ← a; if v = true then b else ok false).holds) : a.holds ∧ b.holds := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  subst hx hy
  cases x <;> simp_all [RustM.holds, Triple, WP.wp, PredTrans.apply, Functor.map]

theorem ead.EadItems.try_push_loop.spec (self : ead.EadItems) (item : ead.EADItem)
    (k : Std.Usize) (hk : k.val ≤ 4) (hv : ead.EadItems.valid self)
    (hi : (ead.EADItem.invariant item).holds) :
    ⦃ ⌜ True ⌝ ⦄ ead.EadItems.try_push_loop { start := k, «end» := 4#usize } self item
    ⦃ ⇓ r => ⌜ ead.EadItems.valid r.2 ⌝ ⦄ := by
  unfold ead.EadItems.try_push_loop
  apply loop_spec
    (inv := fun (it : core.ops.range.Range Std.Usize) =>
      it.«end» = 4#usize ∧ it.start.val ≤ 4)
    (rel := (· < ·)) (termination := fun it => 4 - it.start.val)
    (hwf := wellFounded_lt)
  · exact ⟨rfl, hk⟩
  · intro x hx
    obtain ⟨i, e⟩ := x
    obtain ⟨he, hi'⟩ := hx
    simp only at he hi'
    subst he
    unfold ead.EadItems.try_push_loop.body
    hax_mvcgen [core.option.Option.is_none, core.option.Option.is_some]
    all_goals first
      | grind
      | (subst_vars
         exact ead.EadItems.valid_set _ _ _ hv (by simp only [ead.EadItems.slot_ok]; grind))

theorem ead.EadItems.try_push.spec.proof (self : ead.EadItems)
  (item : ead.EADItem) : ead.EadItems.try_push.spec self item
  := by
  unfold ead.EadItems.try_push.spec
  intro hpre
  have hpre' := Hax.holds_and
    (Hax.triple_noThrow_exists_ok (ead.EadItems.invariant.iff_triple self))
    (Hax.triple_noThrow_exists_ok (ead.EADItem.invariant.iff_triple item)) hpre
  obtain ⟨hv, hi⟩ := hpre'
  rw [ead.EadItems.invariant.holds_iff_valid] at hv
  clear hpre
  unfold ead.EadItems.try_push consts.MAX_EAD_ITEMS
  have hl := ead.EadItems.try_push_loop.spec self item 0#usize (by simp) hv hi
  obtain ⟨r, hr⟩ := Hax.triple_noThrow_exists_ok hl
  have hrv : ead.EadItems.valid r.2 := Hax.triple_noThrow_elim hl hr
  clear hi hl
  rw [hr]
  hax_mvcgen [ead.EadItems.try_push.post]
  grind

@[spec]
theorem ead.EadItems.processed_critical_items_loop.spec (self : ead.EadItems) (k : Std.Usize)
    (hk : k.val ≤ 4) :
    ⦃ ⌜ True ⌝ ⦄ ead.EadItems.processed_critical_items_loop { start := k, «end» := 4#usize } self
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold ead.EadItems.processed_critical_items_loop
  apply loop_spec
    (inv := fun (it : core.ops.range.Range Std.Usize) =>
      it.«end» = 4#usize ∧ it.start.val ≤ 4)
    (rel := (· < ·)) (termination := fun it => 4 - it.start.val)
    (hwf := wellFounded_lt)
  · exact ⟨rfl, hk⟩
  · intro x hx
    obtain ⟨i, e⟩ := x
    obtain ⟨he, hi⟩ := hx
    simp only at he hi
    subst he
    unfold ead.EadItems.processed_critical_items_loop.body
    hax_mvcgen [core.option.Option.as_ref, core.option.Option.is_some_and,
      ead.EadItems.processed_critical_items.closure.Insts.CoreOpsFunctionFnOnceTupleShared1EADItemBool.call_once]
    all_goals grind

theorem ead.EadItems.processed_critical_items.spec.proof (self : ead.EadItems)
  : ead.EadItems.processed_critical_items.spec self
  := by
  unfold ead.EadItems.processed_critical_items.spec ead.EadItems.processed_critical_items
    consts.MAX_EAD_ITEMS
  hax_mvcgen

@[spec]
theorem ead.EadItems.len_loop.spec (self : ead.EadItems) (k c : Std.Usize)
    (hk : k.val ≤ 4) (hc : c.val ≤ k.val) :
    ⦃ ⌜ True ⌝ ⦄ ead.EadItems.len_loop { start := k, «end» := 4#usize } self c
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold ead.EadItems.len_loop
  apply loop_spec
    (inv := fun (p : core.ops.range.Range Std.Usize × Std.Usize) =>
      p.1.«end» = 4#usize ∧ p.1.start.val ≤ 4 ∧ p.2.val ≤ p.1.start.val)
    (rel := (· < ·)) (termination := fun p => 4 - p.1.start.val)
    (hwf := wellFounded_lt)
  · exact ⟨rfl, hk, hc⟩
  · intro x hx
    obtain ⟨⟨i, e⟩, n⟩ := x
    obtain ⟨he, hi, hn⟩ := hx
    simp only at he hi hn
    subst he
    unfold ead.EadItems.len_loop.body
    hax_mvcgen [core.option.Option.is_some]
    all_goals grind

theorem ead.EadItems.len.spec.proof (self : ead.EadItems) :
  ead.EadItems.len.spec self
  := by
  unfold ead.EadItems.len.spec ead.EadItems.len consts.MAX_EAD_ITEMS
  hax_mvcgen

theorem ead.EadItems.is_empty.spec.proof (self : ead.EadItems) :
  ead.EadItems.is_empty.spec self
  := by
  unfold ead.EadItems.is_empty.spec ead.EadItems.is_empty ead.EadItems.len consts.MAX_EAD_ITEMS
  hax_mvcgen

theorem ead.EadItems.pop_by_label_loop.spec (self : ead.EadItems) (label : Std.U16)
    (k : Std.Usize) (hk : k.val ≤ 4) (hv : ead.EadItems.valid self) :
    ⦃ ⌜ True ⌝ ⦄ ead.EadItems.pop_by_label_loop { start := k, «end» := 4#usize } self label
    ⦃ ⇓ r => ⌜ ead.EadItems.valid r.2 ∧ ead.EadItems.slot_ok r.1 ⌝ ⦄ := by
  unfold ead.EadItems.pop_by_label_loop
  apply loop_spec
    (inv := fun (it : core.ops.range.Range Std.Usize) =>
      it.«end» = 4#usize ∧ it.start.val ≤ 4)
    (rel := (· < ·)) (termination := fun it => 4 - it.start.val)
    (hwf := wellFounded_lt)
  · exact ⟨rfl, hk⟩
  · intro x hx
    obtain ⟨i, e⟩ := x
    obtain ⟨he, hi⟩ := hx
    simp only at he hi
    subst he
    unfold ead.EadItems.pop_by_label_loop.body
    hax_mvcgen [core.option.Option.as_ref, core.option.Option.is_some_and, core.option.Option.take,
      ead.EadItems.pop_by_label.closure.Insts.CoreOpsFunctionFnOnceTupleShared1EADItemBool.call_once]
    all_goals first
      | grind [ead.EadItems.slot_ok]
      | (rename_i _ r1 r2 h12
         obtain ⟨hlen, h1, h2⟩ := h12
         subst h2
         show ead.EadItems.valid _ ∧ ead.EadItems.slot_ok _
         simp only [Std.core.option.Option.take]
         refine ⟨ead.EadItems.valid_set _ _ _ hv trivial, ?_⟩
         have := hv i.val (by scalar_tac)
         rwa [getElem!_pos self.items.val i.val (by simpa using hlen), ← h1] at this)

theorem ead.EadItems.pop_by_label.spec.proof (self : ead.EadItems)
  (label : Std.U16) : ead.EadItems.pop_by_label.spec self label
  := by
  unfold ead.EadItems.pop_by_label.spec
  intro hpre
  have hv : ead.EadItems.valid self := by
    rw [← ead.EadItems.invariant.holds_iff_valid]; simpa using hpre
  clear hpre
  have hl := ead.EadItems.pop_by_label_loop.spec self label 0#usize (by simp) hv
  obtain ⟨r, hr⟩ := Hax.triple_noThrow_exists_ok hl
  have hrv := Hax.triple_noThrow_elim hl hr
  clear hl
  unfold ead.EadItems.pop_by_label consts.MAX_EAD_ITEMS
  rw [hr]
  obtain ⟨o, items⟩ := r
  cases o with
  | none =>
    hax_mvcgen [ead.EadItems.pop_by_label.post]
    grind
  | some it =>
    hax_mvcgen [ead.EadItems.pop_by_label.post]
    all_goals grind [ead.EadItems.slot_ok]

theorem ead.EADItem.encode.triple (it : ead.EADItem) (h : (ead.EADItem.invariant it).holds) :
    ⦃ ⌜ True ⌝ ⦄ ead.EADItem.encode it
    ⦃ ⇓ r => ⌜ ∀ b, r = core.result.Result.Ok b → b.length.val ≤ 64 ⌝ ⦄ := by
  have hs := ead.EADItem.encode.spec.proof it (by simpa using h)
  obtain ⟨r, hr⟩ := Hax.triple_noThrow_exists_ok hs
  have hp := Hax.triple_noThrow_elim hs hr
  rw [hr]
  clear hs h hr
  cases r with
  | Err e => hax_mvcgen; simp_all
  | Ok b =>
    simp [ead.EADItem.encode.post, buffer.LakeBuffer.invariant, RustM.holds, Triple, WP.wp,
      PredTrans.apply, Functor.map] at hp
    hax_mvcgen
    grind

theorem ead.EadItems.valid.get (self : ead.EadItems) (hv : ead.EadItems.valid self)
    (i : Std.Usize) (it : ead.EADItem) (hi : i.val < self.items.val.length)
    (h : (some it : core.option.Option ead.EADItem) = self.items.val[i.val]) :
    (ead.EADItem.invariant it).holds := by
  have := hv i.val (by simpa using hi)
  rwa [getElem!_pos self.items.val i.val hi, ← h] at this

theorem ead.EadItems.encode_loop.spec {N : Std.Usize} (self : ead.EadItems)
    (k : Std.Usize) (output : buffer.LakeBuffer N) (hk : k.val ≤ 4)
    (hv : ead.EadItems.valid self) (ho : output.length.val ≤ N.val) :
    ⦃ ⌜ True ⌝ ⦄ ead.EadItems.encode_loop { start := k, «end» := 4#usize } self output
    ⦃ ⇓ r => ⌜ r.2.length.val ≤ N.val ⌝ ⦄ := by
  unfold ead.EadItems.encode_loop
  apply loop_spec
    (inv := fun (p : core.ops.range.Range Std.Usize × buffer.LakeBuffer N) =>
      p.1.«end» = 4#usize ∧ p.1.start.val ≤ 4 ∧ p.2.length.val ≤ N.val)
    (rel := (· < ·)) (termination := fun p => 4 - p.1.start.val)
    (hwf := wellFounded_lt)
  · exact ⟨rfl, hk, ho⟩
  · intro x hx
    obtain ⟨⟨i, e⟩, out⟩ := x
    obtain ⟨he, hi, hn⟩ := hx
    simp only at he hi hn
    subst he
    unfold ead.EadItems.encode_loop.body
    hax_mvcgen [ead.EADItem.encode.triple, buffer.LakeBuffer.extend_from_slice.len_triple,
      core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
      core.convert.From.Blanket.from, core.slice.Slice.len,
      ead.EadItems.encode.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once]
    all_goals first
      | grind
      | (rename_i r hr it hit b hiff
         rw [hiff]
         obtain ⟨hlen, hr⟩ := hr
         subst hit
         exact ead.EadItems.valid.get self hv i it hlen hr)

theorem ead.EadItems.encode.spec.proof {N : Std.Usize} (self : ead.EadItems)
  (output : buffer.LakeBuffer N) : ead.EadItems.encode.spec self output
  := by
  unfold ead.EadItems.encode.spec
  intro hpre
  have hpre' := Hax.holds_and
    (Hax.triple_noThrow_exists_ok (ead.EadItems.invariant.iff_triple self))
    (by simp [buffer.LakeBuffer.invariant]) hpre
  obtain ⟨hv, ho⟩ := hpre'
  rw [ead.EadItems.invariant.holds_iff_valid] at hv
  have ho' : output.length.val ≤ N.val := by
    simp [buffer.LakeBuffer.invariant, RustM.holds, Triple, WP.wp, PredTrans.apply,
      Functor.map] at ho
    scalar_tac
  clear hpre ho
  have hl := ead.EadItems.encode_loop.spec self 0#usize output (by simp) hv ho'
  obtain ⟨r, hr⟩ := Hax.triple_noThrow_exists_ok hl
  have hrv := Hax.triple_noThrow_elim hl hr
  clear hl
  unfold ead.EadItems.encode consts.MAX_EAD_ITEMS
  rw [hr]
  hax_mvcgen [ead.EadItems.encode.post, buffer.LakeBuffer.invariant]
  grind

@[spec]
theorem ead.EadItemsIter.Insts.CoreIterTraitsIteratorIteratorSharedAEADItem.next_loop.spec
    (a : Array (core.option.Option ead.EADItem) 4#usize) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    ead.EadItemsIter.Insts.CoreIterTraitsIteratorIteratorSharedAEADItem.next_loop a i
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold ead.EadItemsIter.Insts.CoreIterTraitsIteratorIteratorSharedAEADItem.next_loop
  apply loop_spec
    (inv := fun (_ : Std.Usize) => True)
    (rel := (· < ·)) (termination := fun p => 4 - p.val)
    (hwf := wellFounded_lt)
  · trivial
  · intro j _
    unfold ead.EadItemsIter.Insts.CoreIterTraitsIteratorIteratorSharedAEADItem.next_loop.body
      consts.MAX_EAD_ITEMS
    hax_mvcgen [core.option.Option.is_none, core.option.Option.is_some]
    all_goals grind

theorem
  ead.EadItemsIter.Insts.CoreIterTraitsIteratorIteratorSharedAEADItem.next.spec.proof
   (self : ead.EadItemsIter) :
  ead.EadItemsIter.Insts.CoreIterTraitsIteratorIteratorSharedAEADItem.next.spec
  self
  := by
  unfold ead.EadItemsIter.Insts.CoreIterTraitsIteratorIteratorSharedAEADItem.next.spec
    ead.EadItemsIter.Insts.CoreIterTraitsIteratorIteratorSharedAEADItem.next
  hax_mvcgen [consts.MAX_EAD_ITEMS, core.option.Option.as_ref,
    ead.IteratorEadItemsIterSharedAEADItem.next.post]
  all_goals grind

theorem
  SharedAEadItems.Insts.CoreIterTraitsCollectIntoIteratorSharedAEADItemEadItemsIter.into_iter.spec.proof
   (self : ead.EadItems) :
  SharedAEadItems.Insts.CoreIterTraitsCollectIntoIteratorSharedAEADItemEadItemsIter.into_iter.spec
  self
  := by
  unfold SharedAEadItems.Insts.CoreIterTraitsCollectIntoIteratorSharedAEADItemEadItemsIter.into_iter.spec
    SharedAEadItems.Insts.CoreIterTraitsCollectIntoIteratorSharedAEADItemEadItemsIter.into_iter
  hax_mvcgen [ead.IntoIteratorSharedAEadItemsSharedAEADItemEadItemsIter.into_iter.post]

theorem ead.EadItems.iter.spec.proof (self : ead.EadItems) :
  ead.EadItems.iter.spec self
  := by
  unfold ead.EadItems.iter.spec ead.EadItems.iter
  hax_mvcgen [SharedAEadItems.Insts.CoreIterTraitsCollectIntoIteratorSharedAEADItemEadItemsIter.into_iter,
    ead.EadItems.iter.post]

end lakers_shared
