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


theorem credential_check_or_fetch.triple (cred_expected : core.option.Option lakers_shared.cred.Credential) (id_cred_received : lakers_shared.cred.IdCred)
    (h0 : id_cred_received.bytes.length.val ≤ 192)
    (h1 : ∀ c, cred_expected = core.option.Option.Some c → cred.Credential.valid c) :
    ⦃ ⌜ True ⌝ ⦄ credential_check_or_fetch cred_expected id_cred_received
    ⦃ ⇓ r => ⌜ ∀ v, r = core.result.Result.Ok v → cred.Credential.valid v ⌝ ⦄ := by
  unfold credential_check_or_fetch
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

theorem credential_check_or_fetch.spec.proof (cred_expected : core.option.Option lakers_shared.cred.Credential) (id_cred_received : lakers_shared.cred.IdCred) :
  credential_check_or_fetch.spec cred_expected id_cred_received
  := by
  unfold credential_check_or_fetch.spec
  rcases cred_expected with _ | x
  · intro hpre
    contract_mvcgen_at [credential_check_or_fetch.pre] hpre
    all_goals intros
    all_goals first
      | contradiction
      | (ensures_from (credential_check_or_fetch.triple core.option.Option.None id_cred_received (by grind) (by grind)) with credential_check_or_fetch.post)
  · intro hpre
    contract_mvcgen_at [credential_check_or_fetch.pre] hpre
    all_goals intros
    all_goals first
      | contradiction
      | (ensures_from (credential_check_or_fetch.triple (core.option.Option.Some x) id_cred_received (by grind) (by grind)) with credential_check_or_fetch.post)

end lakers
