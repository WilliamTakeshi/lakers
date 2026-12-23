module
public import Aeneas
public import CoreModels
public import Lakers.Verification.Kdf
public import Lakers.Verification.Buffers
public import Lakers.Verification.Encoders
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

theorem build_external_aad_triple (th : Slice Std.U8)
    (f : core.option.Option ((Slice Std.U8) × (Slice Std.U8) × (Slice Std.U8))) :
    ⦃ ⌜ True ⌝ ⦄ lake.build_external_aad th f
    ⦃ ⇓ r => ⌜ ∀ b, r = core.result.Result.Ok b → b.length.val ≤ 320 ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.build_external_aad.spec.proof th f) (by
    simp only [lake.build_external_aad.post]
    simp
    intro r hr b hb
    subst hb
    hax_mvcgen [buffer.LakeBuffer.invariant] at hr
    grind)

theorem encode_enc_structure_triple (aad : Slice Std.U8) :
    ⦃ ⌜ True ⌝ ⦄ lake.encode_enc_structure aad
    ⦃ ⇓ r => ⌜ ∀ b, r = core.result.Result.Ok b → b.length.val ≤ 320 ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.encode_enc_structure.spec.proof aad) (by
    simp only [lake.encode_enc_structure.post]
    simp
    intro r hr b hb
    subst hb
    hax_mvcgen [buffer.LakeBuffer.invariant] at hr
    grind)

theorem compute_k_3_iv_3_triple {C K : Type} (inst : crypto.cal.Cal C K) (c : C)
    (prk th : Array Std.U8 32#usize) :
    ⦃ ⌜ True ⌝ ⦄ lake.compute_k_3_iv_3 inst c prk th ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.compute_k_3_iv_3.spec.proof inst c prk th) (by simp)

theorem compute_k_4_iv_4_triple {C K : Type} (inst : crypto.cal.Cal C K) (c : C)
    (prk th : Array Std.U8 32#usize) :
    ⦃ ⌜ True ⌝ ⦄ lake.compute_k_4_iv_4 inst c prk th ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.compute_k_4_iv_4.spec.proof inst c prk th) (by simp)

theorem read_slice_len_triple (self : cbor_decoder.CBORDecoder) (n : Std.Usize)
    (h : self.pos.val ≤ self.buf.val.length) :
    ⦃ ⌜ True ⌝ ⦄ cbor_decoder.CBORDecoder.read_slice self n
    ⦃ ⇓ res => ⌜ res.2.buf = self.buf ∧ res.2.pos.val ≤ res.2.buf.val.length ∧
      ∀ b, res.1 = core.result.Result.Ok b → b.val.length ≤ self.buf.val.length ⌝ ⦄ := by
  have hov := UScalar.overflowing_add_eq self.pos n
  simp only at hov
  unfold cbor_decoder.CBORDecoder.read_slice
  hax_mvcgen [core.slice.Slice.get, core.num.Usize.checked_add, core.num.Usize.overflowing_add,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get]
  all_goals grind

theorem bytes_len_triple (self : cbor_decoder.CBORDecoder)
    (h : self.pos.val ≤ self.buf.val.length) :
    ⦃ ⌜ True ⌝ ⦄ cbor_decoder.CBORDecoder.bytes self
    ⦃ ⇓ res => ⌜ res.2.buf = self.buf ∧ res.2.pos.val ≤ res.2.buf.val.length ∧
      ∀ b, res.1 = core.result.Result.Ok b → b.val.length ≤ self.buf.val.length ⌝ ⦄ := by
  unfold cbor_decoder.CBORDecoder.bytes
  hax_mvcgen [-cbor_decoder.CBORDecoder.read_slice.triple, read_slice_len_triple,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, cbor_decoder.CBORDecoder.info_of,
    cbor_decoder.CBORDecoder.type_of]
  all_goals grind

theorem extend_reserve_triple {N : Std.Usize} (self : buffer.LakeBuffer N) (n : Std.Usize)
    (hs : self.length.val = 0) (hn : n.val ≤ N.val) (hN : N.val ≤ 1024) :
    ⦃ ⌜ True ⌝ ⦄ buffer.LakeBuffer.extend_reserve self n
    ⦃ ⇓ r => ⌜ r.2.length.val = n.val ∧ ∃ x, r.1 = core.result.Result.Ok x ∧
      x.start.val = 0 ∧ x.end.val = n.val ⌝ ⦄ := by
  unfold buffer.LakeBuffer.extend_reserve
  hax_mvcgen [core.num.Usize.MAX]
  all_goals first
    | scalar_tac
    | exact ⟨by scalar_tac, _, rfl, hs, by scalar_tac⟩

theorem keystream_2_loop_triple (m : buffer.LakeBuffer 192#usize) (a : Array Std.U8 192#usize)
    (n : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : buffer.LakeBuffer 192#usize)
    (hm : m.length.val ≤ 192) (hn : n.val = m.length.val)
    (hs : iter.start.val ≤ m.length.val) (he : iter.end.val = m.length.val)
    (ho : out.length.val = iter.start.val) :
    ⦃ ⌜ True ⌝ ⦄ lake.encrypt_decrypt_ciphertext_2_loop iter m a n out
    ⦃ ⇓ r => ⌜ r.length.val ≤ 192 ⌝ ⦄ := by
  unfold lake.encrypt_decrypt_ciphertext_2_loop
  apply loop_spec
    (inv := fun (p : core.ops.range.Range Std.Usize × buffer.LakeBuffer 192#usize) =>
      p.1.start.val ≤ m.length.val ∧ p.1.end.val = m.length.val ∧
        p.2.length.val = p.1.start.val)
    (rel := (· < ·)) (termination := fun p => p.1.end.val - p.1.start.val)
    (hwf := wellFounded_lt)
  · exact ⟨hs, he, ho⟩
  · intro x hx
    obtain ⟨it, o⟩ := x
    simp only at hx
    unfold lake.encrypt_decrypt_ciphertext_2_loop.body
    hax_mvcgen [buffer.LakeBuffer.push.len_triple, core.result.Result.unwrap,
      core.result.Result.expect, buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
      core.Array.Insts.CoreOpsIndexIndex.index, core.Slice.Insts.CoreOpsIndexIndex.index,
      core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get]
    all_goals grind

theorem keystream_3a_loop_triple (m : buffer.LakeBuffer 192#usize) (a : Array Std.U8 192#usize)
    (n : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : buffer.LakeBuffer 192#usize)
    (hm : m.length.val ≤ 192) (hn : n.val = m.length.val)
    (hs : iter.start.val ≤ m.length.val) (he : iter.end.val = m.length.val)
    (ho : out.length.val = iter.start.val) :
    ⦃ ⌜ True ⌝ ⦄ lake.encrypt_decrypt_ciphertext_3a_loop iter m a n out
    ⦃ ⇓ r => ⌜ r.length.val ≤ 192 ⌝ ⦄ := by
  unfold lake.encrypt_decrypt_ciphertext_3a_loop
  apply loop_spec
    (inv := fun (p : core.ops.range.Range Std.Usize × buffer.LakeBuffer 192#usize) =>
      p.1.start.val ≤ m.length.val ∧ p.1.end.val = m.length.val ∧
        p.2.length.val = p.1.start.val)
    (rel := (· < ·)) (termination := fun p => p.1.end.val - p.1.start.val)
    (hwf := wellFounded_lt)
  · exact ⟨hs, he, ho⟩
  · intro x hx
    obtain ⟨it, o⟩ := x
    simp only at hx
    unfold lake.encrypt_decrypt_ciphertext_3a_loop.body
    hax_mvcgen [buffer.LakeBuffer.push.len_triple, core.result.Result.unwrap,
      core.result.Result.expect, buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
      core.Array.Insts.CoreOpsIndexIndex.index, core.Slice.Insts.CoreOpsIndexIndex.index,
      core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get]
    all_goals grind

theorem parse_bstr_message_triple (m : buffer.LakeBuffer 192#usize) (h : m.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake_parser.parse_bstr_message m
    ⦃ ⇓ r => ⌜ ∀ b, r = core.result.Result.Ok b → b.val.length ≤ 192 ⌝ ⦄ := by
  unfold lake_parser.parse_bstr_message
  hax_mvcgen [-cbor_decoder.CBORDecoder.bytes.triple, bytes_len_triple, as_slice_triple,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.slice.Slice.len,
    cbor_decoder.CBORDecoder.new, cbor_decoder.CBORDecoder.ensure_finished,
    cbor_decoder.CBORDecoder.finished,
    error.LAKEError.Insts.CoreConvertFromCBORError.from]
  all_goals grind

/-- `hax_mvcgen` with the lemmas that the message protection functions need. -/
local macro "protection_mvcgen" "[" ls:term,* "]" : tactic =>
  `(tactic| hax_mvcgen [
    build_external_aad_triple, encode_enc_structure_triple, compute_k_3_iv_3_triple,
    compute_k_4_iv_4_triple, encode_kdf_context_triple, conn_id.ConnId.invariant.iff_triple,
    lakers_shared.ead.EadItems.invariant.iff_triple, new_triple, as_slice_triple,
    buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, encode_bstr_header_triple,
    buffer.LakeBuffer.extend_from_slice.len_triple, core.result.Result.map_err,
    core.result.Result.unwrap,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.array.Array.as_slice, core.slice.Slice.len,
    consts.SHA256_DIGEST_LEN, consts.AES_CCM_TAG_LEN, consts.MAX_KDF_CONTEXT_LEN,
    $[$ls:term],*])

theorem
  lake.compute_mac_2.spec.proof {C : Type} {Clause0_SignKey : Type} (N :
                               Std.Usize) (lakers_sharedcryptocalCalInst :
                               lakers_shared.crypto.cal.Cal C Clause0_SignKey)
  (crypto : C) (prk_3e2m : Array Std.U8 32#usize)
  (c_r : lakers_shared.conn_id.ConnId) (id_cred_r : Slice Std.U8)
  (cred_r : Slice Std.U8) (th_2 : Array Std.U8 32#usize)
  (ead_2 : lakers_shared.ead.EadItems) :
  lake.compute_mac_2.spec N lakers_sharedcryptocalCalInst crypto prk_3e2m c_r
  id_cred_r cred_r th_2 ead_2 := by
  unfold lake.compute_mac_2.spec lake.compute_mac_2
  intro hpre
  simp only [lake.compute_mac_2.pre] at hpre
  protection_mvcgen [consts.MAC_LENGTH_2,
    consts.MAC_LENGTH_SIG]
  all_goals grind [consts.MAC_LENGTH, consts.MAC_LENGTH_2, consts.MAC_LENGTH_3,
    consts.MAC_LENGTH_SIG, consts.SHA256_DIGEST_LEN]

theorem
  lake.compute_mac_3.spec.proof {C : Type} {Clause0_SignKey : Type} (N :
                               Std.Usize) (lakers_sharedcryptocalCalInst :
                               lakers_shared.crypto.cal.Cal C Clause0_SignKey)
  (crypto : C) (prk_4e3m : Array Std.U8 32#usize)
  (th_3 : Array Std.U8 32#usize) (id_cred_i : Slice Std.U8)
  (cred_i : Slice Std.U8) (ead_3 : lakers_shared.ead.EadItems) :
  lake.compute_mac_3.spec N lakers_sharedcryptocalCalInst crypto prk_4e3m th_3
  id_cred_i cred_i ead_3 := by
  unfold lake.compute_mac_3.spec lake.compute_mac_3
  intro hpre
  simp only [lake.compute_mac_3.pre] at hpre
  protection_mvcgen [consts.MAC_LENGTH_3,
    consts.MAC_LENGTH_SIG]
  all_goals grind [consts.MAC_LENGTH, consts.MAC_LENGTH_2, consts.MAC_LENGTH_3,
    consts.MAC_LENGTH_SIG, consts.SHA256_DIGEST_LEN]

theorem
  lake.encrypt_decrypt_ciphertext_2.spec.proof {C : Type} {Clause0_SignKey :
                                              Type}
                                              (lakers_sharedcryptocalCalInst :
                                              lakers_shared.crypto.cal.Cal C
                                              Clause0_SignKey) (crypto : C)
  (prk_2e : Array Std.U8 32#usize) (th_2 : Array Std.U8 32#usize)
  (ciphertext_2 : lakers_shared.buffer.LakeBuffer 192#usize) :
  lake.encrypt_decrypt_ciphertext_2.spec lakers_sharedcryptocalCalInst crypto
  prk_2e th_2 ciphertext_2 := by
  unfold lake.encrypt_decrypt_ciphertext_2.spec lake.encrypt_decrypt_ciphertext_2
  intro hpre
  protection_mvcgen [extend_reserve_triple,
    keystream_2_loop_triple,
    buffer.LakeBuffer.Insts.CoreDefaultDefault.default]
  all_goals grind

theorem
  lake.encrypt_decrypt_ciphertext_3a.spec.proof {C : Type} {Clause0_SignKey :
                                               Type}
                                               (lakers_sharedcryptocalCalInst :
                                               lakers_shared.crypto.cal.Cal C
                                               Clause0_SignKey) (crypto : C)
  (prk_3e2m : Array Std.U8 32#usize) (th_3 : Array Std.U8 32#usize)
  (ciphertext_3a : lakers_shared.buffer.LakeBuffer 192#usize) :
  lake.encrypt_decrypt_ciphertext_3a.spec lakers_sharedcryptocalCalInst crypto
  prk_3e2m th_3 ciphertext_3a := by
  unfold lake.encrypt_decrypt_ciphertext_3a.spec lake.encrypt_decrypt_ciphertext_3a
  intro hpre
  protection_mvcgen [extend_reserve_triple,
    keystream_3a_loop_triple,
    buffer.LakeBuffer.Insts.CoreDefaultDefault.default]
  all_goals grind

theorem
  lake.decrypt_message_3.spec.proof {C : Type} {Clause0_SignKey : Type}
                                   (lakers_sharedcryptocalCalInst :
                                   lakers_shared.crypto.cal.Cal C
                                   Clause0_SignKey) (crypto : C)
  (prk_3e2m : Array Std.U8 32#usize) (th_3 : Array Std.U8 32#usize)
  (message_3 : lakers_shared.buffer.LakeBuffer 192#usize)
  (psk_fields : core.option.Option ((Slice Std.U8) × (Slice Std.U8) × (Slice
  Std.U8))) :
  lake.decrypt_message_3.spec lakers_sharedcryptocalCalInst crypto prk_3e2m
  th_3 message_3 psk_fields := by
  unfold lake.decrypt_message_3.spec lake.decrypt_message_3
  intro hpre
  protection_mvcgen [parse_bstr_message_triple]
  all_goals first
    | grind
    | (rename_i r _ _ _
       rcases r with ⟨_ | _, _⟩
       all_goals simp_all [buffer.LakeBuffer.invariant, WP.wp, PredTrans.apply]
       all_goals exact trivial)

theorem
  lake.decrypt_message_4.spec.proof {C : Type} {Clause0_SignKey : Type}
                                   (lakers_sharedcryptocalCalInst :
                                   lakers_shared.crypto.cal.Cal C
                                   Clause0_SignKey) (crypto : C)
  (prk_4e3m : Array Std.U8 32#usize) (th_4 : Array Std.U8 32#usize)
  (message_4 : lakers_shared.buffer.LakeBuffer 192#usize) :
  lake.decrypt_message_4.spec lakers_sharedcryptocalCalInst crypto prk_4e3m
  th_4 message_4 := by
  unfold lake.decrypt_message_4.spec lake.decrypt_message_4
  intro hpre
  protection_mvcgen [parse_bstr_message_triple]
  all_goals first
    | grind
    | (rename_i r _ _
       rcases r with ⟨_ | _, _⟩
       all_goals simp_all [buffer.LakeBuffer.invariant, WP.wp, PredTrans.apply]
       all_goals exact trivial)

theorem
  lake.encrypt_message_3.spec.proof {C : Type} {Clause0_SignKey : Type}
                                   (lakers_sharedcryptocalCalInst :
                                   lakers_shared.crypto.cal.Cal C
                                   Clause0_SignKey) (crypto : C)
  (prk_3e2m : Array Std.U8 32#usize) (th_3 : Array Std.U8 32#usize)
  (plaintext_3 : lakers_shared.buffer.LakeBuffer 192#usize)
  (psk_fields : core.option.Option ((Slice Std.U8) × (Slice Std.U8) × (Slice
  Std.U8))) :
  lake.encrypt_message_3.spec lakers_sharedcryptocalCalInst crypto prk_3e2m
  th_3 plaintext_3 psk_fields := by
  unfold lake.encrypt_message_3.spec lake.encrypt_message_3
  intro hpre
  protection_mvcgen [
    lake.encrypt_message_3.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once]
  all_goals grind

theorem
  lake.encrypt_message_4.spec.proof {C : Type} {Clause0_SignKey : Type}
                                   (lakers_sharedcryptocalCalInst :
                                   lakers_shared.crypto.cal.Cal C
                                   Clause0_SignKey) (crypto : C)
  (prk_4e3m : Array Std.U8 32#usize) (th_4 : Array Std.U8 32#usize)
  (plaintext_4 : lakers_shared.buffer.LakeBuffer 192#usize) :
  lake.encrypt_message_4.spec lakers_sharedcryptocalCalInst crypto prk_4e3m
  th_4 plaintext_4 := by
  unfold lake.encrypt_message_4.spec lake.encrypt_message_4
  intro hpre
  protection_mvcgen [
    lake.encrypt_message_4.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once]
  all_goals grind

theorem
  lake.Completed.lake_exporter.spec.proof {C : Type} {Clause0_SignKey :
                                         Type} (lakers_sharedcryptocalCalInst
                                         : lakers_shared.crypto.cal.Cal C
                                         Clause0_SignKey)
  (self : state.Completed) (crypto : C) (label : Std.U8)
  (context : Slice Std.U8) (result : Slice Std.U8) :
  lake.Completed.lake_exporter.spec lakers_sharedcryptocalCalInst self crypto
  label context result := by
  unfold lake.Completed.lake_exporter.spec lake.Completed.lake_exporter
  protection_mvcgen [lake.MAX_KDF_OUTPUT_LEN]
  all_goals grind

theorem
  lake.Completed.lake_key_update.spec.proof {C : Type} {Clause0_SignKey :
                                           Type}
                                           (lakers_sharedcryptocalCalInst :
                                           lakers_shared.crypto.cal.Cal C
                                           Clause0_SignKey)
  (self : state.Completed) (crypto : C) (context : Slice Std.U8) :
  lake.Completed.lake_key_update.spec lakers_sharedcryptocalCalInst self crypto
  context := by
  unfold lake.Completed.lake_key_update.spec lake.Completed.lake_key_update
  intro hpre
  protection_mvcgen []
  grind

end lakers
