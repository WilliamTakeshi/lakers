module
public import Aeneas
public import CoreModels
public import Lakers.Verification.Calls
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


/-- `hax_mvcgen` with the lemmas that the protocol steps need. -/
macro "step_mvcgen" "[" ls:term,* "]" : tactic =>
  `(tactic| hax_mvcgen [
    as_slice_triple, slice_eq_triple, cred.Credential.by_value.call, cred.Credential.by_kid.call,
    cred.IdCred.as_full_value.call, cred.IdCred.as_encoded_value.call,
    cred.IdCred.reference_only.call, cred.IdCred.get_ccs.call, buffer.LakeBuffer.clone_eq_triple,
    cred.IdCred.clone_eq_triple, ead.EADItem.clone_eq_triple, ead.EadItems.clone_eq_triple,
    lake.compute_salt_3e2m.call, lake.compute_salt_4e3m.call, lake.compute_prk_2e.call,
    lake.compute_prk_3e2m.call, lake.compute_prk_4e3m.call, lake.compute_th_2.call,
    lake.compute_prk_4e3m_psk.call, lake.compute_th_3.call, lake.compute_mac_2.call,
    lake.compute_mac_3.call, lake.encode_plaintext_2.call, lake.encode_plaintext_3.call,
    lake.encode_plaintext_4.call, lake.encode_ciphertext_3a.call, lake.encode_message_1.call,
    lake.encode_message_2.call, lake.encode_sig_structure.call,
    lake.encrypt_decrypt_ciphertext_2.call, lake.encrypt_decrypt_ciphertext_3a.call,
    lake.encrypt_message_3.call, lake.encrypt_message_4.call, lake.decrypt_message_3.call,
    lake.decrypt_message_4.call, lake.compute_th_4.call, lake_parser.parse_message_1.triple,
    lake_parser.parse_message_2.triple, lake_parser.parse_message_3.triple,
    lake_parser.decode_plaintext_2.triple, lake_parser.decode_plaintext_2_sig.triple,
    lake_parser.decode_plaintext_2_psk.triple, lake_parser.decode_plaintext_3.triple,
    lake_parser.decode_plaintext_3_sig.triple, lake_parser.decode_plaintext_3_psk.triple,
    lake_parser.decode_plaintext_4.triple, core.result.Result.map_err, core.result.Result.unwrap,
    core.slice.Slice.len, core.array.Array.as_slice, core.array.Array.as_mut_slice,
    buffer.LakeBuffer.len, buffer.LakeBuffer.new, buffer.LakeBuffer.extend_from_slice.len_triple,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    core.convert.From.Blanket.from, core.convert.Into.Blanket.into, core.option.Option.ok_or,
    lake.SignatureOrMac.Insts.CoreConvertFromArrayU88.from,
    lake.SignatureOrMac.Insts.CoreConvertFromLakeBuffer64.from,
    lake.psk.i_prepare_message_3_psk.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.psk.i_prepare_message_3_psk.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.psk.i_prepare_message_3_psk.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    lake.psk.r_parse_message_3_psk.closure.Insts.CoreOpsFunctionFnOnceTupleCBORErrorLAKEError.call_once,
    lake.psk.r_parse_message_3_psk.closure_1.Insts.CoreOpsFunctionFnOnceTupleCBORErrorLAKEError.call_once,
    lake.psk.r_parse_message_3_psk.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    $[$ls:term],*])

/-- `hax_mvcgen` with the invariants as propositions, to unpack a generated statement. -/
macro "contract_mvcgen" "[" ls:term,* "]" : tactic =>
  `(tactic| hax_mvcgen [
    conn_id.ConnId.invariant.iff_triple, cred.Credential.invariant.iff_triple,
    lakers_shared.ead.EadItems.invariant.iff_triple, cred.IdCred.invariant,
    buffer.LakeBuffer.invariant, buffer.LakeBuffer.len,
    state.InitiatorStart.invariant.iff_triple, state.ProcessingM1.invariant.iff_triple,
    state.WaitM3MethodSpecifics.invariant.iff_triple, state.WaitM3.invariant.iff_triple,
    state.ProcessingM2MethodSpecifics.invariant.iff_triple,
    state.ProcessingM2.invariant.iff_triple, state.ParsedMessage2Details.invariant.iff_triple,
    state.ProcessedM2MethodSpecifics.invariant.iff_triple,
    state.ProcessedM2.invariant.iff_triple,
    state.ProcessingM3MethodSpecifics.invariant.iff_triple,
    state.ParsedM3Psk.invariant.iff_triple, state.ProcessingM3.invariant.iff_triple, lake.PreparedMessage2.invariant.iff_triple,
    lake.ParsedMessage3.invariant.iff_triple, lake.DecodedMessage2.invariant.iff_triple,
    lake.VerifiedMessage2.invariant.iff_triple, lake.PreparedMessage3.invariant.iff_triple,
    lake.SignatureOrMac.invariant.iff_triple,
    $[$ls:term],*])

/-- `hax_mvcgen` with the invariants as propositions, to unpack the hypothesis `h`. -/
macro "contract_mvcgen_at" "[" ls:term,* "]" h:ident : tactic =>
  `(tactic| hax_mvcgen [
    conn_id.ConnId.invariant.iff_triple, cred.Credential.invariant.iff_triple,
    lakers_shared.ead.EadItems.invariant.iff_triple, cred.IdCred.invariant,
    buffer.LakeBuffer.invariant, buffer.LakeBuffer.len,
    state.InitiatorStart.invariant.iff_triple, state.ProcessingM1.invariant.iff_triple,
    state.WaitM3MethodSpecifics.invariant.iff_triple, state.WaitM3.invariant.iff_triple,
    state.ProcessingM2MethodSpecifics.invariant.iff_triple,
    state.ProcessingM2.invariant.iff_triple, state.ParsedMessage2Details.invariant.iff_triple,
    state.ProcessedM2MethodSpecifics.invariant.iff_triple,
    state.ProcessedM2.invariant.iff_triple,
    state.ProcessingM3MethodSpecifics.invariant.iff_triple,
    state.ParsedM3Psk.invariant.iff_triple, state.ProcessingM3.invariant.iff_triple, lake.PreparedMessage2.invariant.iff_triple,
    lake.ParsedMessage3.invariant.iff_triple, lake.DecodedMessage2.invariant.iff_triple,
    lake.VerifiedMessage2.invariant.iff_triple, lake.PreparedMessage3.invariant.iff_triple,
    lake.SignatureOrMac.invariant.iff_triple,
    $[$ls:term],*] at $h:ident)

theorem with_post {α : Type} {m : RustM α} {P : α → Prop} {post : α → RustM Bool}
    (h : ⦃ ⌜ True ⌝ ⦄ m ⦃ ⇓ r => ⌜ P r ⌝ ⦄) (hp : ∀ r, P r → (post r).holds) :
    ⦃ ⌜ True ⌝ ⦄ m ⦃ ⇓ r => ⌜ (post r).holds ⌝ ⦄ :=
  Triple.of_entails_right _ h (by simpa using hp)

/-- Derives a generated postcondition from the triple `h`, for a function that returns a `Result`. -/
macro "ensures_from" h:term:max " with " post:ident : tactic =>
  `(tactic| (
    refine with_post $h ?_
    intro r hr
    first | (rcases r with ⟨_ | _, _⟩) | (rcases r with _ | _)
    all_goals
      apply holds_of_triple
      unfold $post:ident
      contract_mvcgen []
      all_goals grind))

end lakers
