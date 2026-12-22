module
public import Aeneas
public import CoreModels
public import LakersShared.Verification.Buffer
public import LakersShared.Verification.Psk
public import LakersShared.Verification.Cal
public import LakersShared.Verification.Helpers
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

@[spec]
theorem array_index_mut_range_triple {N : Std.Usize} (a : Array Std.U8 N)
    (r : core.ops.range.Range Std.Usize) (h₁ : r.start.val ≤ r.end.val) (h₂ : r.end.val ≤ N.val) :
    ⦃ ⌜ True ⌝ ⦄
    core.Array.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Slice.Insts.CoreOpsIndexIndexMut
        (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice Std.U8)) a r
    ⦃ ⇓ p => ⌜ p.1.val.length = r.end.val - r.start.val ⌝ ⦄ := by
  hax_mvcgen [core.Array.Insts.CoreOpsIndexIndexMut.index_mut,
    core.Slice.Insts.CoreOpsIndexIndexMut.index_mut, core.array.Array.as_mut_slice,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut]
  all_goals grind [Array.to_slice_mut]

theorem encode_info_post (label : Std.U8) (context : Slice Std.U8) (length : Std.Usize)
    (hc : context.val.length ≤ 256) (hl : length.val ≤ 65535) :
    ⦃ ⌜ True ⌝ ⦄ helpers.encode_info label context length
    ⦃ ⇓ r => ⌜ (helpers.encode_info.post label context length r).holds ⌝ ⦄ := by
  apply helpers.encode_info.spec.proof
  hax_mvcgen [core.slice.Slice.len, consts.MAX_KDF_CONTEXT_LEN, core.num.U16.MAX]
  simp_all [UScalar.cast_val_eq, U16.rMax]
  rcases System.Platform.numBits_eq with h | h <;> simp [h] <;> omega

theorem encode_info_len (label : Std.U8) (context : Slice Std.U8) (length : Std.Usize)
    (r : buffer.LakeBuffer 312#usize)
    (h : (helpers.encode_info.post label context length r).holds) : r.length.val ≤ 312 := by
  simp only [helpers.encode_info.post, buffer.LakeBuffer.len, consts.MAX_INFO_LEN] at h
  hax_mvcgen at h
  simp only [consts.SHA256_DIGEST_LEN, consts.MAX_KDF_LABEL_LEN, consts.MAX_KDF_CONTEXT_LEN]
  intros
  simp_all

@[spec]
theorem encode_info_triple (label : Std.U8) (context : Slice Std.U8) (length : Std.Usize)
    (hc : context.val.length ≤ 256) (hl : length.val ≤ 65535) :
    ⦃ ⌜ True ⌝ ⦄ helpers.encode_info label context length
    ⦃ ⇓ r => ⌜ r.length.val ≤ 312 ⌝ ⦄ :=
  Triple.of_entails_right _ (encode_info_post label context length hc hl)
    (by simp; exact fun r h => encode_info_len _ _ _ r h)

@[spec]
theorem lake.lake_kdf.triple {C K : Type} (inst : crypto.cal.Cal C K) (c : C)
    (prk : Array Std.U8 32#usize) (label : Std.U8) (context result : Slice Std.U8)
    (hc : context.val.length ≤ 256) (hr : result.val.length ≤ 8160) :
    ⦃ ⌜ True ⌝ ⦄ lake.lake_kdf inst c prk label context result
    ⦃ ⇓ r => ⌜ r.2.val.length = result.val.length ⌝ ⦄ := by
  unfold lake.lake_kdf
  hax_mvcgen [core.slice.Slice.len]
  all_goals scalar_tac

@[spec]
theorem lake.lake_kdf_owned.triple {C K : Type} (N : Std.Usize) (inst : crypto.cal.Cal C K) (c : C)
    (prk : Array Std.U8 32#usize) (label : Std.U8) (context : Slice Std.U8)
    (hc : context.val.length ≤ 256) (hN : N.val ≤ 8160) :
    ⦃ ⌜ True ⌝ ⦄ lake.lake_kdf_owned N inst c prk label context
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold lake.lake_kdf_owned
  hax_mvcgen [core.array.Array.as_mut_slice]
  grind [Array.to_slice_mut]

theorem
  lake.compute_th_2.spec.proof {C : Type} {Clause0_SignKey : Type}
                              (lakers_sharedcryptocalCalInst :
                              lakers_shared.crypto.cal.Cal C Clause0_SignKey)
  (crypto : C) (g_y : Array Std.U8 32#usize)
  (h_message_1 : Array Std.U8 32#usize) :
  lake.compute_th_2.spec lakers_sharedcryptocalCalInst crypto g_y h_message_1 := by
  unfold lake.compute_th_2.spec lake.compute_th_2
  hax_mvcgen [core.array.Array.as_slice, consts.P256_ELEM_LEN, consts.SHA256_DIGEST_LEN,
    core.Array.Insts.CoreOpsIndexIndex.index, core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeFull.Insts.CoreSliceIndexSliceIndexSliceSlice.get]
  all_goals ((try simp only [Array.to_slice, Array.length, Slice.from_val] at *); scalar_tac)

theorem
  lake.lake_kdf.spec.proof {C : Type} {Clause0_SignKey : Type}
                          (lakers_sharedcryptocalCalInst :
                          lakers_shared.crypto.cal.Cal C Clause0_SignKey)
  (crypto : C) (prk : Array Std.U8 32#usize) (label : Std.U8)
  (context : Slice Std.U8) (result : Slice Std.U8) :
  lake.lake_kdf.spec lakers_sharedcryptocalCalInst crypto prk label context
  result := by
  unfold lake.lake_kdf.spec
  intro hpre
  hax_mvcgen [core.slice.Slice.len, consts.MAX_KDF_CONTEXT_LEN, consts.SHA256_DIGEST_LEN]
  all_goals simp_all
  rename_i r _ _ _ hr
  obtain ⟨_, s⟩ := r
  have : s.len = result.len := by simp only [Slice.len, hr]
  simp [core.slice.Slice.len, rust_primitives.slice.slice_length, this]
  trivial

theorem
  lake.lake_kdf_owned.spec.proof {C : Type} {Clause0_SignKey : Type} (N :
                                Std.Usize) (lakers_sharedcryptocalCalInst :
                                lakers_shared.crypto.cal.Cal C Clause0_SignKey)
  (crypto : C) (prk : Array Std.U8 32#usize) (label : Std.U8)
  (context : Slice Std.U8) :
  lake.lake_kdf_owned.spec N lakers_sharedcryptocalCalInst crypto prk label
  context := by
  unfold lake.lake_kdf_owned.spec
  intro hpre
  hax_mvcgen [core.slice.Slice.len, consts.MAX_KDF_CONTEXT_LEN, consts.SHA256_DIGEST_LEN]
  simp_all

theorem
  lake.compute_k_3_iv_3.spec.proof {C : Type} {Clause0_SignKey : Type}
                                  (lakers_sharedcryptocalCalInst :
                                  lakers_shared.crypto.cal.Cal C
                                  Clause0_SignKey) (crypto : C)
  (prk_3e2m : Array Std.U8 32#usize) (th_3 : Array Std.U8 32#usize) :
  lake.compute_k_3_iv_3.spec lakers_sharedcryptocalCalInst crypto prk_3e2m th_3 := by
  unfold lake.compute_k_3_iv_3.spec lake.compute_k_3_iv_3
  hax_mvcgen [core.array.Array.as_slice]
  all_goals simp [Array.to_slice]

theorem
  lake.compute_k_4_iv_4.spec.proof {C : Type} {Clause0_SignKey : Type}
                                  (lakers_sharedcryptocalCalInst :
                                  lakers_shared.crypto.cal.Cal C
                                  Clause0_SignKey) (crypto : C)
  (prk_4e3m : Array Std.U8 32#usize) (th_4 : Array Std.U8 32#usize) :
  lake.compute_k_4_iv_4.spec lakers_sharedcryptocalCalInst crypto prk_4e3m th_4 := by
  unfold lake.compute_k_4_iv_4.spec lake.compute_k_4_iv_4
  hax_mvcgen [core.array.Array.as_slice]
  all_goals simp [Array.to_slice]

theorem
  lake.compute_salt_4e3m.spec.proof {C : Type} {Clause0_SignKey : Type}
                                   (lakers_sharedcryptocalCalInst :
                                   lakers_shared.crypto.cal.Cal C
                                   Clause0_SignKey) (crypto : C)
  (prk_3e2m : Array Std.U8 32#usize) (th_3 : Array Std.U8 32#usize) :
  lake.compute_salt_4e3m.spec lakers_sharedcryptocalCalInst crypto prk_3e2m
  th_3 := by
  unfold lake.compute_salt_4e3m.spec lake.compute_salt_4e3m
  hax_mvcgen [core.array.Array.as_slice]
  simp [Array.to_slice]

theorem
  lake.compute_prk_4e3m.spec.proof {C : Type} {Clause0_SignKey : Type}
                                  (lakers_sharedcryptocalCalInst :
                                  lakers_shared.crypto.cal.Cal C
                                  Clause0_SignKey) (crypto : C)
  (salt_4e3m : Array Std.U8 32#usize) (i : Array Std.U8 32#usize)
  (g_y : Array Std.U8 32#usize) :
  lake.compute_prk_4e3m.spec lakers_sharedcryptocalCalInst crypto salt_4e3m i
  g_y := by
  unfold lake.compute_prk_4e3m.spec lake.compute_prk_4e3m
  hax_mvcgen [core.array.Array.as_slice,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]

theorem
  lake.compute_prk_4e3m_psk.spec.proof {C : Type} {Clause0_SignKey : Type}
                                      (lakers_sharedcryptocalCalInst :
                                      lakers_shared.crypto.cal.Cal C
                                      Clause0_SignKey) (crypto : C)
  (salt_4e3m : Array Std.U8 32#usize) (cred : lakers_shared.psk.BufferPsk) :
  lake.compute_prk_4e3m_psk.spec lakers_sharedcryptocalCalInst crypto salt_4e3m
  cred := by
  unfold lake.compute_prk_4e3m_psk.spec lake.compute_prk_4e3m_psk
  intro hpre
  hax_mvcgen [psk.BufferPsk.invariant, buffer.LakeBuffer.invariant, psk.BufferPsk.as_slice]
  scalar_tac

theorem
  lake.compute_salt_3e2m.spec.proof {C : Type} {Clause0_SignKey : Type}
                                   (lakers_sharedcryptocalCalInst :
                                   lakers_shared.crypto.cal.Cal C
                                   Clause0_SignKey) (crypto : C)
  (prk_2e : Array Std.U8 32#usize) (th_2 : Array Std.U8 32#usize) :
  lake.compute_salt_3e2m.spec lakers_sharedcryptocalCalInst crypto prk_2e th_2 := by
  unfold lake.compute_salt_3e2m.spec lake.compute_salt_3e2m
  hax_mvcgen [core.array.Array.as_slice]
  simp [Array.to_slice]

theorem
  lake.compute_prk_3e2m.spec.proof {C : Type} {Clause0_SignKey : Type}
                                  (lakers_sharedcryptocalCalInst :
                                  lakers_shared.crypto.cal.Cal C
                                  Clause0_SignKey) (crypto : C)
  (salt_3e2m : Array Std.U8 32#usize) (x : Array Std.U8 32#usize)
  (g_r : Array Std.U8 32#usize) :
  lake.compute_prk_3e2m.spec lakers_sharedcryptocalCalInst crypto salt_3e2m x
  g_r := by
  unfold lake.compute_prk_3e2m.spec lake.compute_prk_3e2m
  hax_mvcgen [core.array.Array.as_slice,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]

theorem
  lake.compute_prk_2e.spec.proof {C : Type} {Clause0_SignKey : Type}
                                (lakers_sharedcryptocalCalInst :
                                lakers_shared.crypto.cal.Cal C Clause0_SignKey)
  (crypto : C) (x : Array Std.U8 32#usize) (g_y : Array Std.U8 32#usize)
  (th_2 : Array Std.U8 32#usize) :
  lake.compute_prk_2e.spec lakers_sharedcryptocalCalInst crypto x g_y th_2 := by
  unfold lake.compute_prk_2e.spec lake.compute_prk_2e
  hax_mvcgen [core.array.Array.as_slice,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]

end lakers
