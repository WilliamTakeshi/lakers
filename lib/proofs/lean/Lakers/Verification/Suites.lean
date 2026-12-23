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


/-! `prepare_suites_i` finds the suite in `supported_suites`. This needs the contents of a buffer,
so the copy into it is followed for the first byte, and not only for the length. -/

theorem copy_into_longer_loop_first_triple (long short : Slice Std.U8) (cursor : Std.Usize)
    (h1 : cursor.val ≤ short.val.length) (h2 : short.val.length ≤ long.val.length)
    (h3 : 0 < cursor.val) :
    ⦃ ⌜ True ⌝ ⦄ buffer.copy_into_longer_loop long short cursor
    ⦃ ⇓ res => ⌜ res.val.length = long.val.length ∧ res.val[0]? = short.val[0]? ⌝ ⦄ := by
  unfold buffer.copy_into_longer_loop
  apply loop_spec
    (inv := fun (p : Slice Std.U8 × Std.Usize) =>
      p.2.val ≤ short.val.length ∧ p.1.val.length = long.val.length ∧
      (p.2.val = 0 → p.1.val[0]? = short.val[0]?))
    (rel := (· < ·)) (termination := fun p => p.2.val) (hwf := wellFounded_lt)
  · refine ⟨h1, rfl, fun h => ?_⟩
    simp only at h
    omega
  · intro x hx
    obtain ⟨l, c⟩ := x
    unfold buffer.copy_into_longer_loop.body
    hax_mvcgen
    all_goals grind

theorem to_slice_mut_back_val {N : Std.Usize} (a : Std.Array Std.U8 N) (r : Slice Std.U8)
    (h : r.val.length = a.to_slice_mut.1.val.length) : (a.to_slice_mut.2 r).val = r.val := by
  simp only [Array.to_slice_mut, Array.to_slice] at h ⊢
  exact Array.from_slice_val a r (by rw [h]; simp)

theorem fill_with_slice_fits_triple {N : Std.Usize} (b : buffer.LakeBuffer N) (s : Slice Std.U8)
    (h : s.val.length ≤ N.val) :
    ⦃ ⌜ True ⌝ ⦄ buffer.LakeBuffer.fill_with_slice b s
    ⦃ ⇓ r => ⌜ r.1 = core.result.Result.Ok () ∧ r.2.length.val = s.val.length ∧
      (0 < s.val.length → r.2.content.val[0]? = s.val[0]?) ⌝ ⦄ := by
  unfold buffer.LakeBuffer.fill_with_slice
  by_cases h0 : 0 < s.val.length
  · hax_mvcgen [-buffer.copy_into_longer_loop.spec, copy_into_longer_loop_first_triple,
      core.slice.Slice.len, core.array.Array.as_slice, core.array.Array.as_mut_slice,
      buffer.copy_into_longer]
    all_goals grind [Array.to_slice, to_slice_mut_back_val]
  · hax_mvcgen [core.slice.Slice.len, core.array.Array.as_slice, core.array.Array.as_mut_slice,
      buffer.copy_into_longer]
    all_goals grind [Array.to_slice, to_slice_mut_back_val]

theorem new_from_slice_fits_triple (N : Std.Usize) (s : Slice Std.U8) (h : s.val.length ≤ N.val) :
    ⦃ ⌜ True ⌝ ⦄ buffer.LakeBuffer.new_from_slice N s
    ⦃ ⇓ r => ⌜ ∃ b, r = core.result.Result.Ok b ∧ b.length.val = s.val.length ∧
      (0 < s.val.length → b.content.val[0]? = s.val[0]?) ⌝ ⦄ := by
  unfold buffer.LakeBuffer.new_from_slice
  hax_mvcgen [fill_with_slice_fits_triple, new_triple, core.result.Result.is_ok]
  all_goals grind

theorem hcast_two (x : Std.Isize) (h : x.val = 2) : IScalar.hcast UScalarTy.U8 x = 2#u8 := by
  have hs := IScalar.hcast_inBounds_spec UScalarTy.U8 x (by scalar_tac)
  simp only [lift, WP.spec_ok] at hs
  scalar_tac

theorem wrapping_add_two : (Std.Isize.wrapping_add 2#isize 0#isize).val = 2 := by
  have h : Std.Isize.wrapping_add 2#isize 0#isize = 2#isize := by
    simp [Std.Isize.wrapping_add, IScalar.wrapping_add]
    apply IScalar.eq_of_val_eq
    first | rfl | scalar_tac | (simp [IScalar.val]; done)
  rw [h]
  scalar_tac

theorem supported_suites_triple :
    ⦃ ⌜ True ⌝ ⦄ crypto.supported_suites
    ⦃ ⇓ b => ⌜ b.length.val = 1 ∧ b.content.val[0]? = some 2#u8 ⌝ ⦄ := by
  unfold crypto.supported_suites
  hax_mvcgen [-buffer.LakeBuffer.new_from_slice.triple, new_from_slice_fits_triple,
    core.array.Array.as_slice, core.result.Result.expect]
  all_goals grind [Array.to_slice, Array.make, hcast_two, wrapping_add_two]

theorem slice_contains_first_triple (s : Slice Std.U8) (x : Std.U8) (h : s.val[0]? = some x) :
    ⦃ ⌜ True ⌝ ⦄ core.slice.Slice.contains core.U8.Insts.CoreCmpPartialEqU8 s x
    ⦃ ⇓ r => ⌜ r = true ⌝ ⦄ := by
  unfold core.slice.Slice.contains rust_primitives.slice.slice_contains
  cases hs : s.val with
  | nil => simp [hs] at h
  | cons y ys =>
    simp [hs] at h
    subst h
    unfold rust_primitives.slice.slice_contains_go
    hax_mvcgen [core.U8.Insts.CoreCmpPartialEqU8]
    all_goals grind

theorem as_slice_first_triple {N : Std.Usize} (b : buffer.LakeBuffer N)
    (h : b.length.val ≤ N.val) (h0 : 0 < b.length.val) :
    ⦃ ⌜ True ⌝ ⦄ buffer.LakeBuffer.as_slice b
    ⦃ ⇓ s => ⌜ s.val[0]? = b.content.val[0]? ⌝ ⦄ := by
  unfold buffer.LakeBuffer.as_slice
  hax_mvcgen [core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get]
  all_goals grind [Array.to_slice, List.slice]

theorem contains_first_triple (b : buffer.LakeBuffer 9#usize) (x : Std.U8)
    (h : b.length.val = 1) (h0 : b.content.val[0]? = some x) :
    ⦃ ⌜ True ⌝ ⦄ buffer.LakeBuffer.contains b x ⦃ ⇓ r => ⌜ r = true ⌝ ⦄ := by
  unfold buffer.LakeBuffer.contains
  hax_mvcgen [-buffer.LakeBuffer.as_slice.triple, as_slice_first_triple,
    slice_contains_first_triple]
  all_goals grind

theorem prepare_suites_i_triple (b : buffer.LakeBuffer 9#usize) (x : Std.U8)
    (h : b.length.val = 1) (h0 : b.content.val[0]? = some x) :
    ⦃ ⌜ True ⌝ ⦄ crypto.prepare_suites_i b x
    ⦃ ⇓ r => ⌜ ∃ v, r = core.result.Result.Ok v ∧ v.length.val = 1 ⌝ ⦄ := by
  unfold crypto.prepare_suites_i
  hax_mvcgen [-buffer.LakeBuffer.new_from_slice.triple, new_from_slice_fits_triple,
    contains_first_triple, core.array.Array.as_slice, core.result.Result.map_err,
    core.convert.Into.Blanket.into, core.convert.From.Blanket.from]
  all_goals grind [Array.to_slice, Array.make]

theorem suite_to_u8_triple (s : LAKESuite) :
    ⦃ ⌜ True ⌝ ⦄ U8.Insts.CoreConvertFromLAKESuite.from s ⦃ ⇓ r => ⌜ r = 2#u8 ⌝ ⦄ := by
  rcases s
  unfold U8.Insts.CoreConvertFromLAKESuite.from
  hax_mvcgen
  exact hcast_two _ (by
    first
      | simp [read_discriminant, LAKESuite.read_discriminant]; done
      | (show (2#isize : Std.Isize).val = 2; scalar_tac))

theorem array_default_triple {N : Std.Usize} :
    ⦃ ⌜ True ⌝ ⦄ core.Array.Insts.CoreDefaultDefault.default N core.U8.Insts.CoreDefaultDefault
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold core.Array.Insts.CoreDefaultDefault.default
  mvcgen [core.array.DefaultArray.default.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut,
    core.U8.Insts.CoreDefaultDefault.default]

end lakers
