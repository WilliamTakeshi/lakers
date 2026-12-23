module
public import Aeneas
public import CoreModels
public import Lakers.Verification.Stat
public import Lakers.Verification.ConnectionId
public import Lakers.Verification.Sig
public import Lakers.Verification.Psk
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


theorem lake.responder.ResponderStart.new.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (crypto : C) :
    ⦃ ⌜ True ⌝ ⦄ lake.responder.ResponderStart.new lakers_sharedcryptocalCalInst crypto
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold lake.responder.ResponderStart.new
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

theorem lake.responder.ResponderStart.new.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (crypto : C) :
  lake.responder.ResponderStart.new.spec lakers_sharedcryptocalCalInst crypto
  := by
  unfold lake.responder.ResponderStart.new.spec
  ensures_from (lake.responder.ResponderStart.new.triple lakers_sharedcryptocalCalInst crypto) with lake.responder.ResponderStart.new.post

theorem lake.responder.ResponderStart.process_message_1.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.ResponderStart) (crypto : C) (message_1 : lakers_shared.buffer.LakeBuffer 192#usize)
    (h0 : message_1.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake.responder.ResponderStart.process_message_1 lakers_sharedcryptocalCalInst self crypto message_1
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → state.ProcessingM1.valid v.1 ∧ conn_id.ConnId.valid v.2.1 ∧ ead.EadItems.valid v.2.2 ⌝ ⦄ := by
  unfold lake.responder.ResponderStart.process_message_1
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

theorem lake.responder.ResponderStart.process_message_1.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.ResponderStart) (crypto : C) (message_1 : lakers_shared.buffer.LakeBuffer 192#usize) :
  lake.responder.ResponderStart.process_message_1.spec lakers_sharedcryptocalCalInst self crypto message_1
  := by
  unfold lake.responder.ResponderStart.process_message_1.spec
  intro hpre
  contract_mvcgen_at [lake.responder.ResponderStart.process_message_1.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.responder.ResponderStart.process_message_1.triple lakers_sharedcryptocalCalInst self crypto message_1 (by grind)) with lake.responder.ResponderStart.process_message_1.post)

theorem lake.responder.ProcessingM1.prepare_message_2.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (lakers_sharedcryptocalTryCryptoRngInst : lakers_shared.crypto.cal.TryCryptoRng C) (self : state.ProcessingM1) (crypto : C) (identity : ResponderIdentity C Clause0_SignKey) (cred_r : lakers_shared.cred.Credential) (cred_transfer : lakers_shared.CredentialTransfer) (c_r : core.option.Option lakers_shared.conn_id.ConnId) (ead_2 : lakers_shared.ead.EadItems)
    (h0 : cred.Credential.valid cred_r)
    (h1 : ead.EadItems.valid ead_2)
    (h2 : ∀ c, c_r = core.option.Option.Some c → conn_id.ConnId.valid c) :
    ⦃ ⌜ True ⌝ ⦄ lake.responder.ProcessingM1.prepare_message_2 lakers_sharedcryptocalCalInst lakers_sharedcryptocalTryCryptoRngInst self crypto identity cred_r cred_transfer c_r ead_2
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → state.WaitM3.valid v.1 ∧ v.2.length.val ≤ 192 ⌝ ⦄ := by
  unfold lake.responder.ProcessingM1.prepare_message_2
  step_mvcgen [generate_connection_identifier_cbor.triple, lake.stat.r_prepare_message_2_stat.triple, lake.sig.r_prepare_message_2_sig.triple, lake.psk.r_prepare_message_2_psk.triple, fill_with_slice_fits_triple, array_default_triple, buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index, LAKEMethod.Insts.CoreConvertTryFromU8LAKEError.try_from, core.slice.Slice.len]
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

theorem lake.responder.ProcessingM1.prepare_message_2.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (lakers_sharedcryptocalTryCryptoRngInst : lakers_shared.crypto.cal.TryCryptoRng C) (self : state.ProcessingM1) (crypto : C) (identity : ResponderIdentity C Clause0_SignKey) (cred_r : lakers_shared.cred.Credential) (cred_transfer : lakers_shared.CredentialTransfer) (c_r : core.option.Option lakers_shared.conn_id.ConnId) (ead_2 : lakers_shared.ead.EadItems) :
  lake.responder.ProcessingM1.prepare_message_2.spec lakers_sharedcryptocalCalInst lakers_sharedcryptocalTryCryptoRngInst self crypto identity cred_r cred_transfer c_r ead_2
  := by
  unfold lake.responder.ProcessingM1.prepare_message_2.spec
  rcases c_r with _ | x
  · intro hpre
    contract_mvcgen_at [lake.responder.ProcessingM1.prepare_message_2.pre] hpre
    all_goals intros
    all_goals first
      | contradiction
      | (ensures_from (lake.responder.ProcessingM1.prepare_message_2.triple lakers_sharedcryptocalCalInst lakers_sharedcryptocalTryCryptoRngInst self crypto identity cred_r cred_transfer core.option.Option.None ead_2 (by grind) (by grind) (by grind)) with lake.responder.ProcessingM1.prepare_message_2.post)
  · intro hpre
    contract_mvcgen_at [lake.responder.ProcessingM1.prepare_message_2.pre] hpre
    all_goals intros
    all_goals first
      | contradiction
      | (ensures_from (lake.responder.ProcessingM1.prepare_message_2.triple lakers_sharedcryptocalCalInst lakers_sharedcryptocalTryCryptoRngInst self crypto identity cred_r cred_transfer (core.option.Option.Some x) ead_2 (by grind) (by grind) (by grind)) with lake.responder.ProcessingM1.prepare_message_2.post)

theorem lake.responder.WaitM3.parse_message_3.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.WaitM3) (crypto : C) (message_3 : lakers_shared.buffer.LakeBuffer 192#usize)
    (h0 : state.WaitM3.valid self)
    (h1 : message_3.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake.responder.WaitM3.parse_message_3 lakers_sharedcryptocalCalInst self crypto message_3
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → state.ProcessingM3.valid v.1 ∧ v.2.1.bytes.length.val ≤ 192 ∧
      ead.EadItems.valid v.2.2 ⌝ ⦄ := by
  unfold lake.responder.WaitM3.parse_message_3
  step_mvcgen [lake.stat.r_parse_message_3_stat.triple, lake.sig.r_parse_message_3_sig.triple, array_default_triple, buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index, LAKEMethod.Insts.CoreConvertTryFromU8LAKEError.try_from, core.slice.Slice.len]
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

theorem lake.responder.WaitM3.parse_message_3.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.WaitM3) (crypto : C) (message_3 : lakers_shared.buffer.LakeBuffer 192#usize) :
  lake.responder.WaitM3.parse_message_3.spec lakers_sharedcryptocalCalInst self crypto message_3
  := by
  unfold lake.responder.WaitM3.parse_message_3.spec
  intro hpre
  contract_mvcgen_at [lake.responder.WaitM3.parse_message_3.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.responder.WaitM3.parse_message_3.triple lakers_sharedcryptocalCalInst self crypto message_3 (by grind) (by grind)) with lake.responder.WaitM3.parse_message_3.post)

theorem lake.responder.WaitM3.parse_message_3_psk.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.WaitM3) (crypto : C) (message_3 : lakers_shared.buffer.LakeBuffer 192#usize)
    (h0 : state.WaitM3.valid self)
    (h1 : message_3.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake.responder.WaitM3.parse_message_3_psk lakers_sharedcryptocalCalInst self crypto message_3
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → state.ParsedM3Psk.valid v.1 ∧ v.2.bytes.length.val ≤ 192 ⌝ ⦄ := by
  unfold lake.responder.WaitM3.parse_message_3_psk
  step_mvcgen [lake.psk.r_parse_message_3_psk.triple]
  all_goals first
    | (simp [Array.to_slice, Array.to_slice_mut]; done)
    | grind [
        state.ParsedM3Psk.valid, state.WaitM3.valid, state.WaitM3MethodSpecifics.valid,
        state.ProcessingM3.valid, state.ProcessingM3MethodSpecifics.valid,
        lake.ParsedMessage3.valid, cred.Credential.valid, cred.keyOk]

theorem lake.responder.WaitM3.parse_message_3_psk.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.WaitM3) (crypto : C) (message_3 : lakers_shared.buffer.LakeBuffer 192#usize) :
  lake.responder.WaitM3.parse_message_3_psk.spec lakers_sharedcryptocalCalInst self crypto message_3
  := by
  unfold lake.responder.WaitM3.parse_message_3_psk.spec
  intro hpre
  contract_mvcgen_at [lake.responder.WaitM3.parse_message_3_psk.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.responder.WaitM3.parse_message_3_psk.triple lakers_sharedcryptocalCalInst self crypto message_3 (by grind) (by grind)) with lake.responder.WaitM3.parse_message_3_psk.post)

theorem lake.responder.ParsedM3Psk.decrypt_message_3.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.ParsedM3Psk) (crypto : C) (cred_i : lakers_shared.cred.Credential)
    (h0 : state.ParsedM3Psk.valid self)
    (h1 : cred.Credential.valid cred_i) :
    ⦃ ⌜ True ⌝ ⦄ lake.responder.ParsedM3Psk.decrypt_message_3 lakers_sharedcryptocalCalInst self crypto cred_i
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → state.ProcessingM3.valid v.1 ∧ ead.EadItems.valid v.2 ⌝ ⦄ := by
  unfold lake.responder.ParsedM3Psk.decrypt_message_3
  step_mvcgen [lake.psk.r_decrypt_message_3_psk.triple]
  all_goals first
    | (simp [Array.to_slice, Array.to_slice_mut]; done)
    | grind [
        state.ParsedM3Psk.valid, state.WaitM3.valid, state.WaitM3MethodSpecifics.valid,
        state.ProcessingM3.valid, state.ProcessingM3MethodSpecifics.valid,
        lake.ParsedMessage3.valid, cred.Credential.valid, cred.keyOk]

theorem lake.responder.ParsedM3Psk.decrypt_message_3.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.ParsedM3Psk) (crypto : C) (cred_i : lakers_shared.cred.Credential) :
  lake.responder.ParsedM3Psk.decrypt_message_3.spec lakers_sharedcryptocalCalInst self crypto cred_i
  := by
  unfold lake.responder.ParsedM3Psk.decrypt_message_3.spec
  intro hpre
  contract_mvcgen_at [lake.responder.ParsedM3Psk.decrypt_message_3.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.responder.ParsedM3Psk.decrypt_message_3.triple lakers_sharedcryptocalCalInst self crypto cred_i (by grind) (by grind)) with lake.responder.ParsedM3Psk.decrypt_message_3.post)

theorem lake.responder.ProcessingM3.verify_message_3.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.ProcessingM3) (crypto : C) (valid_cred_i : lakers_shared.cred.Credential)
    (h0 : state.ProcessingM3.valid self)
    (h1 : cred.Credential.valid valid_cred_i) :
    ⦃ ⌜ True ⌝ ⦄ lake.responder.ProcessingM3.verify_message_3 lakers_sharedcryptocalCalInst self crypto valid_cred_i
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold lake.responder.ProcessingM3.verify_message_3
  step_mvcgen [lake.stat.r_verify_message_3_stat.triple, lake.sig.r_verify_message_3_sig.triple, lake.psk.r_verify_message_3_psk.triple, array_default_triple, buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index, LAKEMethod.Insts.CoreConvertTryFromU8LAKEError.try_from, core.slice.Slice.len]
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

theorem lake.responder.ProcessingM3.verify_message_3.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.ProcessingM3) (crypto : C) (valid_cred_i : lakers_shared.cred.Credential) :
  lake.responder.ProcessingM3.verify_message_3.spec lakers_sharedcryptocalCalInst self crypto valid_cred_i
  := by
  unfold lake.responder.ProcessingM3.verify_message_3.spec
  intro hpre
  contract_mvcgen_at [lake.responder.ProcessingM3.verify_message_3.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.responder.ProcessingM3.verify_message_3.triple lakers_sharedcryptocalCalInst self crypto valid_cred_i (by grind) (by grind)) with lake.responder.ProcessingM3.verify_message_3.post)

theorem lake.responder.ProcessedM3.prepare_message_4.triple {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.ProcessedM3) (crypto : C) (ead_4 : lakers_shared.ead.EadItems)
    (h0 : ead.EadItems.valid ead_4) :
    ⦃ ⌜ True ⌝ ⦄ lake.responder.ProcessedM3.prepare_message_4 lakers_sharedcryptocalCalInst self crypto ead_4
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → v.2.length.val ≤ 192 ⌝ ⦄ := by
  unfold lake.responder.ProcessedM3.prepare_message_4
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

theorem lake.responder.ProcessedM3.prepare_message_4.spec.proof {C : Type} {Clause0_SignKey : Type} (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey) (self : state.ProcessedM3) (crypto : C) (ead_4 : lakers_shared.ead.EadItems) :
  lake.responder.ProcessedM3.prepare_message_4.spec lakers_sharedcryptocalCalInst self crypto ead_4
  := by
  unfold lake.responder.ProcessedM3.prepare_message_4.spec
  intro hpre
  contract_mvcgen_at [lake.responder.ProcessedM3.prepare_message_4.pre] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (lake.responder.ProcessedM3.prepare_message_4.triple lakers_sharedcryptocalCalInst self crypto ead_4 (by grind)) with lake.responder.ProcessedM3.prepare_message_4.post)

theorem lake.responder.ProcessedM3.completed_without_message_4.triple (self : state.ProcessedM3) :
    ⦃ ⌜ True ⌝ ⦄ lake.responder.ProcessedM3.completed_without_message_4 self
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold lake.responder.ProcessedM3.completed_without_message_4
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

theorem lake.responder.ProcessedM3.completed_without_message_4.spec.proof (self : state.ProcessedM3) :
  lake.responder.ProcessedM3.completed_without_message_4.spec self
  := by
  unfold lake.responder.ProcessedM3.completed_without_message_4.spec
  ensures_from (lake.responder.ProcessedM3.completed_without_message_4.triple self) with lake.responder.ProcessedM3.completed_without_message_4.post

end lakers
