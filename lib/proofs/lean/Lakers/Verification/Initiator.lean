module
public import Aeneas
public import CoreModels
public import Lakers.Verification.Stat
public import Lakers.Verification.ConnectionId
public import Lakers.Verification.Sig
public import Lakers.Verification.Psk
public import Lakers.Verification.CredentialCheck
public import Lakers.Verification.Suites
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


theorem lake.initiator.InitiatorStart.new.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (crypto : C) (method : lakers_shared.LAKEMethod) (selected_suite : lakers_shared.LAKESuite) :
    ⦃ ⌜ True ⌝ ⦄ lake.initiator.InitiatorStart.new lakers_sharedcryptocalCalInst crypto method selected_suite
    ⦃ ⇓ r => ⌜ state.InitiatorStart.valid r.1 ⌝ ⦄ := by
  unfold lake.initiator.InitiatorStart.new
  step_mvcgen [supported_suites_triple, suite_to_u8_triple, prepare_suites_i_triple, array_default_triple, buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index, LAKEMethod.Insts.CoreConvertTryFromU8LAKEError.try_from, core.slice.Slice.len]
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

theorem lake.initiator.InitiatorStart.new.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (crypto : C) (method : lakers_shared.LAKEMethod) (selected_suite : lakers_shared.LAKESuite) :
  lake.initiator.InitiatorStart.new.spec lakers_sharedcryptocalCalInst crypto method selected_suite
  := by
  unfold lake.initiator.InitiatorStart.new.spec
  ensures_from (lake.initiator.InitiatorStart.new.triple lakers_sharedcryptocalCalInst crypto method selected_suite) with lake.initiator.InitiatorStart.new.post

theorem lake.initiator.InitiatorStart.compute_ephemeral_secret.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.InitiatorStart) (crypto : C) (g_a : Array Std.U8 32#usize) :
    ⦃ ⌜ True ⌝ ⦄ lake.initiator.InitiatorStart.compute_ephemeral_secret lakers_sharedcryptocalCalInst self crypto g_a
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold lake.initiator.InitiatorStart.compute_ephemeral_secret
  step_mvcgen [array_default_triple, buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index, LAKEMethod.Insts.CoreConvertTryFromU8LAKEError.try_from, core.slice.Slice.len]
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

theorem lake.initiator.InitiatorStart.compute_ephemeral_secret.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.InitiatorStart) (crypto : C) (g_a : Array Std.U8 32#usize) :
  lake.initiator.InitiatorStart.compute_ephemeral_secret.spec lakers_sharedcryptocalCalInst self crypto g_a
  := by
  unfold lake.initiator.InitiatorStart.compute_ephemeral_secret.spec
  ensures_from (lake.initiator.InitiatorStart.compute_ephemeral_secret.triple lakers_sharedcryptocalCalInst self crypto g_a) with lake.initiator.InitiatorStart.compute_ephemeral_secret.post

theorem lake.initiator.InitiatorStart.selected_cipher_suite.triple (self : state.InitiatorStart)
    (h0 : state.InitiatorStart.valid self) :
    ⦃ ⌜ True ⌝ ⦄ lake.initiator.InitiatorStart.selected_cipher_suite self
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold lake.initiator.InitiatorStart.selected_cipher_suite
  step_mvcgen [array_default_triple, buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index, LAKEMethod.Insts.CoreConvertTryFromU8LAKEError.try_from, core.slice.Slice.len]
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

theorem lake.initiator.InitiatorStart.selected_cipher_suite.spec.proof (self : state.InitiatorStart) :
  lake.initiator.InitiatorStart.selected_cipher_suite.spec self
  := by
  unfold lake.initiator.InitiatorStart.selected_cipher_suite.spec
  intro hpre
  contract_mvcgen_at [lake.initiator.InitiatorStart.selected_cipher_suite.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.initiator.InitiatorStart.selected_cipher_suite.triple self (by grind)) with lake.initiator.InitiatorStart.selected_cipher_suite.post)

theorem lake.initiator.InitiatorStart.prepare_message_1.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (lakers_sharedcryptocalTryCryptoRngInst : lakers_shared.crypto.cal.TryCryptoRng C) (self : state.InitiatorStart) (crypto : C) (c_i : core.option.Option lakers_shared.conn_id.ConnId) (ead_1 : lakers_shared.ead.EadItems)
    (h0 : state.InitiatorStart.valid self)
    (h1 : ∀ c, c_i = core.option.Option.Some c → conn_id.ConnId.valid c)
    (h2 : ead.EadItems.valid ead_1) :
    ⦃ ⌜ True ⌝ ⦄ lake.initiator.InitiatorStart.prepare_message_1 lakers_sharedcryptocalCalInst lakers_sharedcryptocalTryCryptoRngInst self crypto c_i ead_1
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → v.2.length.val ≤ 192 ⌝ ⦄ := by
  unfold lake.initiator.InitiatorStart.prepare_message_1
  step_mvcgen [generate_connection_identifier_cbor.triple, array_default_triple, buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index, LAKEMethod.Insts.CoreConvertTryFromU8LAKEError.try_from, core.slice.Slice.len]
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

theorem lake.initiator.InitiatorStart.prepare_message_1.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (lakers_sharedcryptocalTryCryptoRngInst : lakers_shared.crypto.cal.TryCryptoRng C) (self : state.InitiatorStart) (crypto : C) (c_i : core.option.Option lakers_shared.conn_id.ConnId) (ead_1 : lakers_shared.ead.EadItems) :
  lake.initiator.InitiatorStart.prepare_message_1.spec lakers_sharedcryptocalCalInst lakers_sharedcryptocalTryCryptoRngInst self crypto c_i ead_1
  := by
  unfold lake.initiator.InitiatorStart.prepare_message_1.spec
  rcases c_i with _ | x
  · intro hpre
    contract_mvcgen_at [lake.initiator.InitiatorStart.prepare_message_1.pre] hpre
    all_goals intros
    all_goals first
      | contradiction
      | (ensures_from (lake.initiator.InitiatorStart.prepare_message_1.triple lakers_sharedcryptocalCalInst lakers_sharedcryptocalTryCryptoRngInst self crypto core.option.Option.None ead_1 (by grind) (by grind) (by grind)) with lake.initiator.InitiatorStart.prepare_message_1.post)
  · intro hpre
    contract_mvcgen_at [lake.initiator.InitiatorStart.prepare_message_1.pre] hpre
    all_goals intros
    all_goals first
      | contradiction
      | (ensures_from (lake.initiator.InitiatorStart.prepare_message_1.triple lakers_sharedcryptocalCalInst lakers_sharedcryptocalTryCryptoRngInst self crypto (core.option.Option.Some x) ead_1 (by grind) (by grind) (by grind)) with lake.initiator.InitiatorStart.prepare_message_1.post)

theorem lake.initiator.WaitM2.parse_message_2.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.WaitM2) (crypto : C) (message_2 : lakers_shared.buffer.LakeBuffer 192#usize)
    (h0 : message_2.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake.initiator.WaitM2.parse_message_2 lakers_sharedcryptocalCalInst self crypto message_2
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → state.ProcessingM2.valid v.1 ∧ conn_id.ConnId.valid v.2.1 ∧
      state.ParsedMessage2Details.valid v.2.2.1 ∧ ead.EadItems.valid v.2.2.2 ⌝ ⦄ := by
  unfold lake.initiator.WaitM2.parse_message_2
  step_mvcgen [lake.stat.i_parse_message_2_stat.triple, lake.sig.i_parse_message_2_sig.triple, lake.psk.i_parse_message_2_psk.triple, array_default_triple, buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index, LAKEMethod.Insts.CoreConvertTryFromU8LAKEError.try_from, core.slice.Slice.len]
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

theorem lake.initiator.WaitM2.parse_message_2.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.WaitM2) (crypto : C) (message_2 : lakers_shared.buffer.LakeBuffer 192#usize) :
  lake.initiator.WaitM2.parse_message_2.spec lakers_sharedcryptocalCalInst self crypto message_2
  := by
  unfold lake.initiator.WaitM2.parse_message_2.spec
  intro hpre
  contract_mvcgen_at [lake.initiator.WaitM2.parse_message_2.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.initiator.WaitM2.parse_message_2.triple lakers_sharedcryptocalCalInst self crypto message_2 (by grind)) with lake.initiator.WaitM2.parse_message_2.post)

theorem lake.initiator.ProcessingM2.verify_message_2.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.ProcessingM2) (crypto : C) (cred_expected : core.option.Option lakers_shared.cred.Credential) (i : InitiatorIdentity C Clause0_SignKey)
    (h0 : state.ProcessingM2.valid self)
    (h1 : ∀ c, cred_expected = core.option.Option.Some c → cred.Credential.valid c) :
    ⦃ ⌜ True ⌝ ⦄ lake.initiator.ProcessingM2.verify_message_2 lakers_sharedcryptocalCalInst self crypto cred_expected i
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → state.ProcessedM2.valid v ⌝ ⦄ := by
  unfold lake.initiator.ProcessingM2.verify_message_2
  step_mvcgen [lake.stat.i_verify_message_2_stat.triple, lake.sig.i_verify_message_2_sig.triple, lake.psk.i_verify_message_2_psk.triple, credential_check_or_fetch.triple, array_default_triple, buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index, LAKEMethod.Insts.CoreConvertTryFromU8LAKEError.try_from, core.slice.Slice.len]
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

theorem lake.initiator.ProcessingM2.verify_message_2.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.ProcessingM2) (crypto : C) (cred_expected : core.option.Option lakers_shared.cred.Credential) (i : InitiatorIdentity C Clause0_SignKey) :
  lake.initiator.ProcessingM2.verify_message_2.spec lakers_sharedcryptocalCalInst self crypto cred_expected i
  := by
  unfold lake.initiator.ProcessingM2.verify_message_2.spec
  rcases cred_expected with _ | x
  · intro hpre
    contract_mvcgen_at [lake.initiator.ProcessingM2.verify_message_2.pre] hpre
    all_goals intros
    all_goals first
      | contradiction
      | (ensures_from (lake.initiator.ProcessingM2.verify_message_2.triple lakers_sharedcryptocalCalInst self crypto core.option.Option.None i (by grind) (by grind)) with lake.initiator.ProcessingM2.verify_message_2.post)
  · intro hpre
    contract_mvcgen_at [lake.initiator.ProcessingM2.verify_message_2.pre] hpre
    all_goals intros
    all_goals first
      | contradiction
      | (ensures_from (lake.initiator.ProcessingM2.verify_message_2.triple lakers_sharedcryptocalCalInst self crypto (core.option.Option.Some x) i (by grind) (by grind)) with lake.initiator.ProcessingM2.verify_message_2.post)

theorem lake.initiator.ProcessedM2.prepare_message_3.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.ProcessedM2 C Clause0_SignKey) (crypto : C) (cred_i : lakers_shared.cred.Credential) (cred_transfer : lakers_shared.CredentialTransfer) (ead_3 : lakers_shared.ead.EadItems)
    (h0 : state.ProcessedM2.valid self)
    (h1 : cred.Credential.valid cred_i)
    (h2 : ead.EadItems.valid ead_3) :
    ⦃ ⌜ True ⌝ ⦄ lake.initiator.ProcessedM2.prepare_message_3 lakers_sharedcryptocalCalInst self crypto cred_i cred_transfer ead_3
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → v.2.1.length.val ≤ 192 ⌝ ⦄ := by
  unfold lake.initiator.ProcessedM2.prepare_message_3
  step_mvcgen [lake.stat.i_prepare_message_3_stat.triple, lake.sig.i_prepare_message_3_sig.triple, lake.psk.i_prepare_message_3_psk.triple, array_default_triple, buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index, LAKEMethod.Insts.CoreConvertTryFromU8LAKEError.try_from, core.slice.Slice.len]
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

theorem lake.initiator.ProcessedM2.prepare_message_3.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.ProcessedM2 C Clause0_SignKey) (crypto : C) (cred_i : lakers_shared.cred.Credential) (cred_transfer : lakers_shared.CredentialTransfer) (ead_3 : lakers_shared.ead.EadItems) :
  lake.initiator.ProcessedM2.prepare_message_3.spec lakers_sharedcryptocalCalInst self crypto cred_i cred_transfer ead_3
  := by
  unfold lake.initiator.ProcessedM2.prepare_message_3.spec
  intro hpre
  contract_mvcgen_at [lake.initiator.ProcessedM2.prepare_message_3.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.initiator.ProcessedM2.prepare_message_3.triple lakers_sharedcryptocalCalInst self crypto cred_i cred_transfer ead_3 (by grind) (by grind) (by grind)) with lake.initiator.ProcessedM2.prepare_message_3.post)

theorem lake.initiator.WaitM4.process_message_4.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.WaitM4) (crypto : C) (message_4 : lakers_shared.buffer.LakeBuffer 192#usize)
    (h0 : message_4.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake.initiator.WaitM4.process_message_4 lakers_sharedcryptocalCalInst self crypto message_4
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → ead.EadItems.valid v.2 ⌝ ⦄ := by
  unfold lake.initiator.WaitM4.process_message_4
  step_mvcgen [array_default_triple, buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index, LAKEMethod.Insts.CoreConvertTryFromU8LAKEError.try_from, core.slice.Slice.len]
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

theorem lake.initiator.WaitM4.process_message_4.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.WaitM4) (crypto : C) (message_4 : lakers_shared.buffer.LakeBuffer 192#usize) :
  lake.initiator.WaitM4.process_message_4.spec lakers_sharedcryptocalCalInst self crypto message_4
  := by
  unfold lake.initiator.WaitM4.process_message_4.spec
  intro hpre
  contract_mvcgen_at [lake.initiator.WaitM4.process_message_4.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.initiator.WaitM4.process_message_4.triple lakers_sharedcryptocalCalInst self crypto message_4 (by grind)) with lake.initiator.WaitM4.process_message_4.post)

theorem lake.initiator.WaitM4.completed_without_message_4.triple (self : state.WaitM4) :
    ⦃ ⌜ True ⌝ ⦄ lake.initiator.WaitM4.completed_without_message_4 self
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold lake.initiator.WaitM4.completed_without_message_4
  step_mvcgen [array_default_triple, buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index, LAKEMethod.Insts.CoreConvertTryFromU8LAKEError.try_from, core.slice.Slice.len]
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

theorem lake.initiator.WaitM4.completed_without_message_4.spec.proof (self : state.WaitM4) :
  lake.initiator.WaitM4.completed_without_message_4.spec self
  := by
  unfold lake.initiator.WaitM4.completed_without_message_4.spec
  ensures_from (lake.initiator.WaitM4.completed_without_message_4.triple self) with lake.initiator.WaitM4.completed_without_message_4.post

end lakers
