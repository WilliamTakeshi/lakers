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


theorem lake.stat.r_prepare_message_2_stat.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (state1 : state.ProcessingM1) (crypto : C) (cred_r : lakers_shared.cred.Credential) (r : Array Std.U8 32#usize) (c_r : lakers_shared.conn_id.ConnId) (cred_transfer : lakers_shared.CredentialTransfer) (ead_2 : lakers_shared.ead.EadItems) (th_2 : Array Std.U8 32#usize) (prk_2e : Array Std.U8 32#usize)
    (h0 : cred.Credential.valid cred_r)
    (h1 : conn_id.ConnId.valid c_r)
    (h2 : ead.EadItems.valid ead_2) :
    ⦃ ⌜ True ⌝ ⦄ lake.stat.r_prepare_message_2_stat lakers_sharedcryptocalCalInst state1 crypto cred_r r c_r cred_transfer ead_2 th_2 prk_2e
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → lake.PreparedMessage2.valid v ⌝ ⦄ := by
  unfold lake.stat.r_prepare_message_2_stat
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

theorem lake.stat.r_prepare_message_2_stat.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (state1 : state.ProcessingM1) (crypto : C) (cred_r : lakers_shared.cred.Credential) (r : Array Std.U8 32#usize) (c_r : lakers_shared.conn_id.ConnId) (cred_transfer : lakers_shared.CredentialTransfer) (ead_2 : lakers_shared.ead.EadItems) (th_2 : Array Std.U8 32#usize) (prk_2e : Array Std.U8 32#usize) :
  lake.stat.r_prepare_message_2_stat.spec lakers_sharedcryptocalCalInst state1 crypto cred_r r c_r cred_transfer ead_2 th_2 prk_2e
  := by
  unfold lake.stat.r_prepare_message_2_stat.spec
  intro hpre
  contract_mvcgen_at [lake.stat.r_prepare_message_2_stat.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.stat.r_prepare_message_2_stat.triple lakers_sharedcryptocalCalInst state1 crypto cred_r r c_r cred_transfer ead_2 th_2 prk_2e (by grind) (by grind) (by grind)) with lake.stat.r_prepare_message_2_stat.post)

theorem lake.stat.r_parse_message_3_stat.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (state1 : state.WaitM3) (crypto : C) (message_3 : lakers_shared.buffer.LakeBuffer 192#usize)
    (h0 : message_3.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake.stat.r_parse_message_3_stat lakers_sharedcryptocalCalInst state1 crypto message_3
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → lake.ParsedMessage3.valid v ⌝ ⦄ := by
  unfold lake.stat.r_parse_message_3_stat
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

theorem lake.stat.r_parse_message_3_stat.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (state1 : state.WaitM3) (crypto : C) (message_3 : lakers_shared.buffer.LakeBuffer 192#usize) :
  lake.stat.r_parse_message_3_stat.spec lakers_sharedcryptocalCalInst state1 crypto message_3
  := by
  unfold lake.stat.r_parse_message_3_stat.spec
  intro hpre
  contract_mvcgen_at [lake.stat.r_parse_message_3_stat.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.stat.r_parse_message_3_stat.triple lakers_sharedcryptocalCalInst state1 crypto message_3 (by grind)) with lake.stat.r_parse_message_3_stat.post)

theorem lake.stat.r_verify_message_3_stat.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (state1 : state.ProcessingM3) (crypto : C) (valid_cred_i : lakers_shared.cred.Credential) (mac_3 : Array Std.U8 8#usize) (id_cred_i : lakers_shared.cred.IdCred) (salt_4e3m : Array Std.U8 32#usize)
    (h0 : state.ProcessingM3.valid state1)
    (h1 : cred.Credential.valid valid_cred_i)
    (h2 : id_cred_i.bytes.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake.stat.r_verify_message_3_stat lakers_sharedcryptocalCalInst state1 crypto valid_cred_i mac_3 id_cred_i salt_4e3m
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold lake.stat.r_verify_message_3_stat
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

theorem lake.stat.r_verify_message_3_stat.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (state1 : state.ProcessingM3) (crypto : C) (valid_cred_i : lakers_shared.cred.Credential) (mac_3 : Array Std.U8 8#usize) (id_cred_i : lakers_shared.cred.IdCred) (salt_4e3m : Array Std.U8 32#usize) :
  lake.stat.r_verify_message_3_stat.spec lakers_sharedcryptocalCalInst state1 crypto valid_cred_i mac_3 id_cred_i salt_4e3m
  := by
  unfold lake.stat.r_verify_message_3_stat.spec
  intro hpre
  contract_mvcgen_at [lake.stat.r_verify_message_3_stat.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.stat.r_verify_message_3_stat.triple lakers_sharedcryptocalCalInst state1 crypto valid_cred_i mac_3 id_cred_i salt_4e3m (by grind) (by grind) (by grind)) with lake.stat.r_verify_message_3_stat.post)

theorem lake.stat.i_parse_message_2_stat.triple (plaintext_2 : lakers_shared.buffer.LakeBuffer 192#usize)
    (h0 : plaintext_2.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake.stat.i_parse_message_2_stat plaintext_2
    ⦃ ⇓ r => ⌜ ∀ v, r = core.result.Result.Ok v → lake.DecodedMessage2.valid v ⌝ ⦄ := by
  unfold lake.stat.i_parse_message_2_stat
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

theorem lake.stat.i_parse_message_2_stat.spec.proof (plaintext_2 : lakers_shared.buffer.LakeBuffer 192#usize) :
  lake.stat.i_parse_message_2_stat.spec plaintext_2
  := by
  unfold lake.stat.i_parse_message_2_stat.spec
  intro hpre
  contract_mvcgen_at [lake.stat.i_parse_message_2_stat.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.stat.i_parse_message_2_stat.triple plaintext_2 (by grind)) with lake.stat.i_parse_message_2_stat.post)

theorem lake.stat.i_verify_message_2_stat.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (state1 : state.ProcessingM2) (crypto : C) (valid_cred_r : lakers_shared.cred.Credential) (i : Array Std.U8 32#usize)
    (h0 : state.ProcessingM2.valid state1)
    (h1 : cred.Credential.valid valid_cred_r) :
    ⦃ ⌜ True ⌝ ⦄ lake.stat.i_verify_message_2_stat lakers_sharedcryptocalCalInst state1 crypto valid_cred_r i
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → lake.VerifiedMessage2.valid v ⌝ ⦄ := by
  unfold lake.stat.i_verify_message_2_stat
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

theorem lake.stat.i_verify_message_2_stat.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (state1 : state.ProcessingM2) (crypto : C) (valid_cred_r : lakers_shared.cred.Credential) (i : Array Std.U8 32#usize) :
  lake.stat.i_verify_message_2_stat.spec lakers_sharedcryptocalCalInst state1 crypto valid_cred_r i
  := by
  unfold lake.stat.i_verify_message_2_stat.spec
  intro hpre
  contract_mvcgen_at [lake.stat.i_verify_message_2_stat.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.stat.i_verify_message_2_stat.triple lakers_sharedcryptocalCalInst state1 crypto valid_cred_r i (by grind) (by grind)) with lake.stat.i_verify_message_2_stat.post)

theorem lake.stat.i_prepare_message_3_stat.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (state1 : state.ProcessedM2 C Clause0_SignKey) (crypto : C) (cred_i : lakers_shared.cred.Credential) (cred_transfer : lakers_shared.CredentialTransfer) (ead_3 : lakers_shared.ead.EadItems)
    (h0 : cred.Credential.valid cred_i)
    (h1 : ead.EadItems.valid ead_3) :
    ⦃ ⌜ True ⌝ ⦄ lake.stat.i_prepare_message_3_stat lakers_sharedcryptocalCalInst state1 crypto cred_i cred_transfer ead_3
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → lake.PreparedMessage3.valid v ⌝ ⦄ := by
  unfold lake.stat.i_prepare_message_3_stat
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

theorem lake.stat.i_prepare_message_3_stat.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (state1 : state.ProcessedM2 C Clause0_SignKey) (crypto : C) (cred_i : lakers_shared.cred.Credential) (cred_transfer : lakers_shared.CredentialTransfer) (ead_3 : lakers_shared.ead.EadItems) :
  lake.stat.i_prepare_message_3_stat.spec lakers_sharedcryptocalCalInst state1 crypto cred_i cred_transfer ead_3
  := by
  unfold lake.stat.i_prepare_message_3_stat.spec
  intro hpre
  contract_mvcgen_at [lake.stat.i_prepare_message_3_stat.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.stat.i_prepare_message_3_stat.triple lakers_sharedcryptocalCalInst state1 crypto cred_i cred_transfer ead_3 (by grind) (by grind)) with lake.stat.i_prepare_message_3_stat.post)

end lakers
