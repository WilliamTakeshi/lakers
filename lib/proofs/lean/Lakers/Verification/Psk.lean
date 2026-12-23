module
public import Aeneas
public import CoreModels
public import Lakers.Verification.Steps
public import Lakers.Verification.CredentialLookup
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


theorem lake.psk.r_prepare_message_2_psk.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (crypto : C) (cred_r : lakers_shared.cred.Credential) (c_r : lakers_shared.conn_id.ConnId) (ead_2 : lakers_shared.ead.EadItems) (th_2 : Array Std.U8 32#usize) (prk_2e : Array Std.U8 32#usize)
    (h0 : cred.Credential.valid cred_r)
    (h1 : conn_id.ConnId.valid c_r)
    (h2 : ead.EadItems.valid ead_2) :
    ⦃ ⌜ True ⌝ ⦄ lake.psk.r_prepare_message_2_psk lakers_sharedcryptocalCalInst crypto cred_r c_r ead_2 th_2 prk_2e
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → lake.PreparedMessage2.valid v ⌝ ⦄ := by
  unfold lake.psk.r_prepare_message_2_psk
  step_mvcgen []
  all_goals first
    | (simp [Array.to_slice, Array.to_slice_mut]; done)
    | grind [
        state.ProcessingM2.valid, state.ProcessingM2MethodSpecifics.valid, state.WaitM3.valid,
        state.WaitM3MethodSpecifics.valid, state.ProcessingM3.valid,
        state.ProcessingM3MethodSpecifics.valid, state.ProcessedM2.valid,
        state.ProcessedM2MethodSpecifics.valid, state.ParsedMessage2Details.valid,
        state.ProcessingM1.valid, state.InitiatorStart.valid, lake.PreparedMessage2.valid,
        lake.ParsedMessage3.valid, lake.DecodedMessage2.valid, lake.VerifiedMessage2.valid,
        lake.PreparedMessage3.valid, cred.Credential.valid, cred.keyOk,
        lake.SignatureOrMac.valid, lake.Th4Input.valid]

theorem lake.psk.r_prepare_message_2_psk.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (crypto : C) (cred_r : lakers_shared.cred.Credential) (c_r : lakers_shared.conn_id.ConnId) (ead_2 : lakers_shared.ead.EadItems) (th_2 : Array Std.U8 32#usize) (prk_2e : Array Std.U8 32#usize) :
  lake.psk.r_prepare_message_2_psk.spec lakers_sharedcryptocalCalInst crypto cred_r c_r ead_2 th_2 prk_2e
  := by
  unfold lake.psk.r_prepare_message_2_psk.spec
  intro hpre
  contract_mvcgen_at [lake.psk.r_prepare_message_2_psk.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.psk.r_prepare_message_2_psk.triple lakers_sharedcryptocalCalInst crypto cred_r c_r ead_2 th_2 prk_2e (by grind) (by grind) (by grind)) with lake.psk.r_prepare_message_2_psk.post)

theorem any_as_encoded_triple (d : cbor_decoder.CBORDecoder)
    (h : d.pos.val ≤ d.buf.val.length) :
    ⦃ ⌜ True ⌝ ⦄ cbor_decoder.CBORDecoder.any_as_encoded d
    ⦃ ⇓ r => ⌜ r.2.pos.val ≤ r.2.buf.val.length ⌝ ⦄ := by
  rw [cbor_decoder.CBORDecoder.any_as_encoded.eq_loop]
  refine Triple.of_entails_right _
    (cbor_decoder.CBORDecoder.any_as_encoded_loop.triple d.buf d 1#u16 d.pos (le_refl _) h) ?_
  simp <;> intros <;> grind

theorem fill_with_slice_bound_triple {N : Std.Usize} (b : buffer.LakeBuffer N) (s : Slice Std.U8)
    (h : b.length.val ≤ N.val) :
    ⦃ ⌜ True ⌝ ⦄ buffer.LakeBuffer.fill_with_slice b s
    ⦃ ⇓ r => ⌜ r.2.length.val ≤ N.val ⌝ ⦄ := by
  unfold buffer.LakeBuffer.fill_with_slice
  hax_mvcgen [core.slice.Slice.len, core.array.Array.as_slice, core.array.Array.as_mut_slice,
    buffer.copy_into_longer]
  all_goals grind

theorem lake.psk.r_parse_message_3_psk.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (state1 : state.WaitM3) (crypto : C) (message_3 : lakers_shared.buffer.LakeBuffer 192#usize) (cred_r : lakers_shared.cred.Credential)
    (h0 : state.WaitM3.valid state1)
    (h1 : message_3.length.val ≤ 192)
    (h2 : cred.Credential.valid cred_r) :
    ⦃ ⌜ True ⌝ ⦄ lake.psk.r_parse_message_3_psk lakers_sharedcryptocalCalInst state1 crypto message_3 cred_r
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → state.ParsedM3Psk.valid v ⌝ ⦄ := by
  unfold lake.psk.r_parse_message_3_psk
  step_mvcgen [any_as_encoded_triple, fill_with_slice_bound_triple,
    cred.Credential.clone_eq_triple, cbor_decoder.CBORDecoder.new,
    cbor_decoder.CBORDecoder.remaining_buffer, core.slice.Slice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get]
  all_goals first
    | (simp [Array.to_slice, Array.to_slice_mut]; done)
    | grind [
        state.ParsedM3Psk.valid, state.WaitM3.valid, state.WaitM3MethodSpecifics.valid,
        state.ProcessingM3.valid, state.ProcessingM3MethodSpecifics.valid,
        lake.ParsedMessage3.valid, cred.Credential.valid, cred.keyOk]

theorem lake.psk.r_parse_message_3_psk.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (state1 : state.WaitM3) (crypto : C) (message_3 : lakers_shared.buffer.LakeBuffer 192#usize) (cred_r : lakers_shared.cred.Credential) :
  lake.psk.r_parse_message_3_psk.spec lakers_sharedcryptocalCalInst state1 crypto message_3 cred_r
  := by
  unfold lake.psk.r_parse_message_3_psk.spec
  intro hpre
  contract_mvcgen_at [lake.psk.r_parse_message_3_psk.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.psk.r_parse_message_3_psk.triple lakers_sharedcryptocalCalInst state1 crypto message_3 cred_r (by grind) (by grind) (by grind)) with lake.psk.r_parse_message_3_psk.post)

theorem lake.psk.r_decrypt_message_3_psk.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (state1 : state.ParsedM3Psk) (crypto : C) (cred_i : lakers_shared.cred.Credential)
    (h0 : state.ParsedM3Psk.valid state1)
    (h1 : cred.Credential.valid cred_i) :
    ⦃ ⌜ True ⌝ ⦄ lake.psk.r_decrypt_message_3_psk lakers_sharedcryptocalCalInst state1 crypto cred_i
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → lake.ParsedMessage3.valid v ⌝ ⦄ := by
  unfold lake.psk.r_decrypt_message_3_psk
  step_mvcgen [cred.Credential.clone_eq_triple]
  all_goals first
    | (simp [Array.to_slice, Array.to_slice_mut]; done)
    | grind [
        state.ParsedM3Psk.valid, state.WaitM3.valid, state.WaitM3MethodSpecifics.valid,
        state.ProcessingM3.valid, state.ProcessingM3MethodSpecifics.valid,
        lake.ParsedMessage3.valid, cred.Credential.valid, cred.keyOk]

theorem lake.psk.r_decrypt_message_3_psk.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (state1 : state.ParsedM3Psk) (crypto : C) (cred_i : lakers_shared.cred.Credential) :
  lake.psk.r_decrypt_message_3_psk.spec lakers_sharedcryptocalCalInst state1 crypto cred_i
  := by
  unfold lake.psk.r_decrypt_message_3_psk.spec
  intro hpre
  contract_mvcgen_at [lake.psk.r_decrypt_message_3_psk.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.psk.r_decrypt_message_3_psk.triple lakers_sharedcryptocalCalInst state1 crypto cred_i (by grind) (by grind)) with lake.psk.r_decrypt_message_3_psk.post)

theorem lake.psk.r_verify_message_3_psk.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (state1 : state.ProcessingM3) (crypto : C) (valid_cred_i : lakers_shared.cred.Credential) (id_cred_psk : lakers_shared.cred.IdCred) (cred_r : lakers_shared.cred.Credential) (salt_4e3m : Array Std.U8 32#usize)
    (h0 : state.ProcessingM3.valid state1)
    (h1 : cred.Credential.valid valid_cred_i)
    (h2 : id_cred_psk.bytes.length.val ≤ 192)
    (h3 : cred.Credential.valid cred_r) :
    ⦃ ⌜ True ⌝ ⦄ lake.psk.r_verify_message_3_psk lakers_sharedcryptocalCalInst state1 crypto valid_cred_i id_cred_psk cred_r salt_4e3m
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold lake.psk.r_verify_message_3_psk
  step_mvcgen []
  all_goals first
    | (simp [Array.to_slice, Array.to_slice_mut]; done)
    | grind [
        state.ProcessingM2.valid, state.ProcessingM2MethodSpecifics.valid, state.WaitM3.valid,
        state.WaitM3MethodSpecifics.valid, state.ProcessingM3.valid,
        state.ProcessingM3MethodSpecifics.valid, state.ProcessedM2.valid,
        state.ProcessedM2MethodSpecifics.valid, state.ParsedMessage2Details.valid,
        state.ProcessingM1.valid, state.InitiatorStart.valid, lake.PreparedMessage2.valid,
        lake.ParsedMessage3.valid, lake.DecodedMessage2.valid, lake.VerifiedMessage2.valid,
        lake.PreparedMessage3.valid, cred.Credential.valid, cred.keyOk,
        lake.SignatureOrMac.valid, lake.Th4Input.valid]

theorem lake.psk.r_verify_message_3_psk.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (state1 : state.ProcessingM3) (crypto : C) (valid_cred_i : lakers_shared.cred.Credential) (id_cred_psk : lakers_shared.cred.IdCred) (cred_r : lakers_shared.cred.Credential) (salt_4e3m : Array Std.U8 32#usize) :
  lake.psk.r_verify_message_3_psk.spec lakers_sharedcryptocalCalInst state1 crypto valid_cred_i id_cred_psk cred_r salt_4e3m
  := by
  unfold lake.psk.r_verify_message_3_psk.spec
  intro hpre
  contract_mvcgen_at [lake.psk.r_verify_message_3_psk.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.psk.r_verify_message_3_psk.triple lakers_sharedcryptocalCalInst state1 crypto valid_cred_i id_cred_psk cred_r salt_4e3m (by grind) (by grind) (by grind) (by grind)) with lake.psk.r_verify_message_3_psk.post)

theorem lake.psk.i_parse_message_2_psk.triple (plaintext_2 : lakers_shared.buffer.LakeBuffer 192#usize)
    (h0 : plaintext_2.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake.psk.i_parse_message_2_psk plaintext_2
    ⦃ ⇓ r => ⌜ ∀ v, r = core.result.Result.Ok v → lake.DecodedMessage2.valid v ⌝ ⦄ := by
  unfold lake.psk.i_parse_message_2_psk
  step_mvcgen []
  all_goals first
    | (simp [Array.to_slice, Array.to_slice_mut]; done)
    | grind [
        state.ProcessingM2.valid, state.ProcessingM2MethodSpecifics.valid, state.WaitM3.valid,
        state.WaitM3MethodSpecifics.valid, state.ProcessingM3.valid,
        state.ProcessingM3MethodSpecifics.valid, state.ProcessedM2.valid,
        state.ProcessedM2MethodSpecifics.valid, state.ParsedMessage2Details.valid,
        state.ProcessingM1.valid, state.InitiatorStart.valid, lake.PreparedMessage2.valid,
        lake.ParsedMessage3.valid, lake.DecodedMessage2.valid, lake.VerifiedMessage2.valid,
        lake.PreparedMessage3.valid, cred.Credential.valid, cred.keyOk,
        lake.SignatureOrMac.valid, lake.Th4Input.valid]

theorem lake.psk.i_parse_message_2_psk.spec.proof (plaintext_2 : lakers_shared.buffer.LakeBuffer 192#usize) :
  lake.psk.i_parse_message_2_psk.spec plaintext_2
  := by
  unfold lake.psk.i_parse_message_2_psk.spec
  intro hpre
  contract_mvcgen_at [lake.psk.i_parse_message_2_psk.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.psk.i_parse_message_2_psk.triple plaintext_2 (by grind)) with lake.psk.i_parse_message_2_psk.post)

theorem lake.psk.i_verify_message_2_psk.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (state1 : state.ProcessingM2) (crypto : C) (valid_cred_r : lakers_shared.cred.Credential)
    (h0 : state.ProcessingM2.valid state1)
    (h1 : cred.Credential.valid valid_cred_r) :
    ⦃ ⌜ True ⌝ ⦄ lake.psk.i_verify_message_2_psk lakers_sharedcryptocalCalInst state1 crypto valid_cred_r
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → lake.VerifiedMessage2.valid v ⌝ ⦄ := by
  unfold lake.psk.i_verify_message_2_psk
  step_mvcgen []
  all_goals first
    | (simp [Array.to_slice, Array.to_slice_mut]; done)
    | grind [
        state.ProcessingM2.valid, state.ProcessingM2MethodSpecifics.valid, state.WaitM3.valid,
        state.WaitM3MethodSpecifics.valid, state.ProcessingM3.valid,
        state.ProcessingM3MethodSpecifics.valid, state.ProcessedM2.valid,
        state.ProcessedM2MethodSpecifics.valid, state.ParsedMessage2Details.valid,
        state.ProcessingM1.valid, state.InitiatorStart.valid, lake.PreparedMessage2.valid,
        lake.ParsedMessage3.valid, lake.DecodedMessage2.valid, lake.VerifiedMessage2.valid,
        lake.PreparedMessage3.valid, cred.Credential.valid, cred.keyOk,
        lake.SignatureOrMac.valid, lake.Th4Input.valid]

theorem lake.psk.i_verify_message_2_psk.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (state1 : state.ProcessingM2) (crypto : C) (valid_cred_r : lakers_shared.cred.Credential) :
  lake.psk.i_verify_message_2_psk.spec lakers_sharedcryptocalCalInst state1 crypto valid_cred_r
  := by
  unfold lake.psk.i_verify_message_2_psk.spec
  intro hpre
  contract_mvcgen_at [lake.psk.i_verify_message_2_psk.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.psk.i_verify_message_2_psk.triple lakers_sharedcryptocalCalInst state1 crypto valid_cred_r (by grind) (by grind)) with lake.psk.i_verify_message_2_psk.post)

theorem lake.psk.i_prepare_message_3_psk.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (state1 : state.ProcessedM2 C Clause0_SignKey) (crypto : C) (cred_i : lakers_shared.cred.Credential) (cred_transfer : lakers_shared.CredentialTransfer) (ead_3 : lakers_shared.ead.EadItems)
    (h0 : state.ProcessedM2.valid state1)
    (h1 : cred.Credential.valid cred_i)
    (h2 : ead.EadItems.valid ead_3) :
    ⦃ ⌜ True ⌝ ⦄ lake.psk.i_prepare_message_3_psk lakers_sharedcryptocalCalInst state1 crypto cred_i cred_transfer ead_3
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → lake.PreparedMessage3.valid v ⌝ ⦄ := by
  unfold lake.psk.i_prepare_message_3_psk
  step_mvcgen []
  all_goals first
    | (simp [Array.to_slice, Array.to_slice_mut]; done)
    | grind [
        state.ProcessingM2.valid, state.ProcessingM2MethodSpecifics.valid, state.WaitM3.valid,
        state.WaitM3MethodSpecifics.valid, state.ProcessingM3.valid,
        state.ProcessingM3MethodSpecifics.valid, state.ProcessedM2.valid,
        state.ProcessedM2MethodSpecifics.valid, state.ParsedMessage2Details.valid,
        state.ProcessingM1.valid, state.InitiatorStart.valid, lake.PreparedMessage2.valid,
        lake.ParsedMessage3.valid, lake.DecodedMessage2.valid, lake.VerifiedMessage2.valid,
        lake.PreparedMessage3.valid, cred.Credential.valid, cred.keyOk,
        lake.SignatureOrMac.valid, lake.Th4Input.valid]

theorem lake.psk.i_prepare_message_3_psk.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (state1 : state.ProcessedM2 C Clause0_SignKey) (crypto : C) (cred_i : lakers_shared.cred.Credential) (cred_transfer : lakers_shared.CredentialTransfer) (ead_3 : lakers_shared.ead.EadItems) :
  lake.psk.i_prepare_message_3_psk.spec lakers_sharedcryptocalCalInst state1 crypto cred_i cred_transfer ead_3
  := by
  unfold lake.psk.i_prepare_message_3_psk.spec
  intro hpre
  contract_mvcgen_at [lake.psk.i_prepare_message_3_psk.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.psk.i_prepare_message_3_psk.triple lakers_sharedcryptocalCalInst state1 crypto cred_i cred_transfer ead_3 (by grind) (by grind) (by grind)) with lake.psk.i_prepare_message_3_psk.post)

end lakers
