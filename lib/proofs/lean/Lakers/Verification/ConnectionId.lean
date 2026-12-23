module
public import Aeneas
public import CoreModels
public import Lakers.Verification.Steps
public import Lakers.Extraction.Types
public import Lakers.Extraction.Funs
public import Lakers.Extraction.Specs
@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.dupNamespace false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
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


theorem u8_hcast_i8_val (x : Std.U8) (h : x.val ≤ 127) :
    (UScalar.hcast IScalarTy.I8 x).val = x.val := by
  have h := UScalar.hcast_inBounds_spec IScalarTy.I8 x (by scalar_tac)
  simpa [lift, WP.spec_ok] using h

theorem i8_hcast_u8_val (x : Std.I8) (h : 0 ≤ x.val) :
    ((IScalar.hcast UScalarTy.U8 x).val : Int) = x.val := by
  have h := IScalar.hcast_inBounds_spec UScalarTy.U8 x (by scalar_tac)
  simpa [lift, WP.spec_ok] using h

theorem generate_connection_identifier_loop.triple {Crypto : Type}
    (inst : crypto.cal.TryCryptoRng Crypto) (iter : core.ops.range.Range Std.Usize)
    (c : Crypto) (hk : iter.start.val ≤ iter.«end».val) :
    ⦃ ⌜ True ⌝ ⦄ generate_connection_identifier_loop inst iter c
    ⦃ ⇓ r => ⌜ -24 ≤ r.1.val ∧ r.1.val ≤ 23 ⌝ ⦄ := by
  unfold generate_connection_identifier_loop
  apply loop_spec
    (inv := fun (p : core.ops.range.Range Std.Usize × Crypto) =>
      p.1.«end» = iter.«end» ∧ p.1.start.val ≤ iter.«end».val)
    (rel := (· < ·)) (termination := fun p => iter.«end».val - p.1.start.val)
    (hwf := wellFounded_lt)
  · exact ⟨rfl, hk⟩
  · intro x hx
    obtain ⟨⟨i, e⟩, c'⟩ := x
    obtain ⟨he, hi⟩ := hx
    simp only at he hi
    subst he
    unfold generate_connection_identifier_loop.body
    hax_mvcgen [crypto.cal.get_random_byte.triple]
    all_goals first
      | grind [u8_hcast_i8_val]
      | scalar_tac

theorem generate_connection_identifier.triple {Crypto : Type}
    (inst : crypto.cal.TryCryptoRng Crypto) (c : Crypto) :
    ⦃ ⌜ True ⌝ ⦄ generate_connection_identifier inst c
    ⦃ ⇓ r => ⌜ -24 ≤ r.1.val ∧ r.1.val ≤ 23 ⌝ ⦄ := by
  unfold generate_connection_identifier
  exact generate_connection_identifier_loop.triple inst _ c (by simp)

theorem generate_connection_identifier.spec.proof {Crypto : Type}
    (lakers_sharedcryptocalTryCryptoRngInst : crypto.cal.TryCryptoRng Crypto) (crypto : Crypto) :
  generate_connection_identifier.spec lakers_sharedcryptocalTryCryptoRngInst crypto
  := by
  unfold generate_connection_identifier.spec
  refine with_post (generate_connection_identifier.triple _ crypto) ?_
  intro r hr
  apply holds_of_triple
  unfold generate_connection_identifier.post
  hax_mvcgen
  all_goals first | grind | scalar_tac

theorem int_raw_ok (raw : Std.U8) (h : raw.val < 24 ∨ (32 ≤ raw.val ∧ raw.val < 56)) :
    raw.val >>> 5 ≤ 1 ∧ (raw &&& 31#u8).val < 24 := by
  simp only [UScalar.val_and, UScalar.ofNatCore_val_eq]
  have hn : raw.val < 56 := by omega
  generalize raw.val = n at h hn ⊢
  revert h
  revert n
  decide

theorem conn_id.ConnId.from_int_raw.valid_triple (raw : Std.U8)
    (h : raw.val < 24 ∨ (32 ≤ raw.val ∧ raw.val < 56)) :
    ⦃ ⌜ True ⌝ ⦄ conn_id.ConnId.from_int_raw raw ⦃ ⇓ r => ⌜ conn_id.ConnId.valid r ⌝ ⦄ := by
  have ho := int_raw_ok raw h
  refine Triple.of_entails_right _ (conn_id.ConnId.from_int_raw.spec.proof raw ?_) ?_
  · apply holds_of_triple
    unfold conn_id.ConnId.from_int_raw.pre
    hax_mvcgen
    all_goals grind
  · simp [conn_id.ConnId.valid]

theorem unsigned_abs_triple (x : Std.I8) (h0 : -24 ≤ x.val) (h1 : x.val < 0) :
    ⦃ ⌜ True ⌝ ⦄ core.num.I8.unsigned_abs x ⦃ ⇓ r => ⌜ (r.val : Int) = - x.val ⌝ ⦄ := by
  unfold core.num.I8.unsigned_abs
  hax_mvcgen
  all_goals first
    | grind [i8_hcast_u8_val]
    | scalar_tac

theorem generate_connection_identifier_cbor.triple {Crypto : Type}
    (inst : crypto.cal.TryCryptoRng Crypto) (c : Crypto) :
    ⦃ ⌜ True ⌝ ⦄ generate_connection_identifier_cbor inst c
    ⦃ ⇓ r => ⌜ conn_id.ConnId.valid r.1 ⌝ ⦄ := by
  unfold generate_connection_identifier_cbor
  hax_mvcgen [generate_connection_identifier.triple, conn_id.ConnId.from_int_raw.valid_triple,
    unsigned_abs_triple, consts.CBOR_NEG_INT_1BYTE_START]
  all_goals first
    | grind [i8_hcast_u8_val]
    | scalar_tac

theorem generate_connection_identifier_cbor.spec.proof {Crypto : Type}
    (lakers_sharedcryptocalTryCryptoRngInst : crypto.cal.TryCryptoRng Crypto) (crypto : Crypto) :
  generate_connection_identifier_cbor.spec lakers_sharedcryptocalTryCryptoRngInst crypto
  := by
  unfold generate_connection_identifier_cbor.spec
  refine with_post (generate_connection_identifier_cbor.triple _ crypto) ?_
  intro r hr
  apply holds_of_triple
  unfold generate_connection_identifier_cbor.post
  hax_mvcgen [conn_id.ConnId.invariant.iff_triple]
  all_goals grind

end lakers
