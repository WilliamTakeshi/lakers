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


def credentials_valid (l : List cred.Credential) : Prop := ∀ c ∈ l, cred.Credential.valid c

theorem credentials_invariant_loop.valid_triple (s : Slice cred.Credential)
    (iter : core.ops.range.Range Std.Usize) (hk : iter.start.val ≤ iter.«end».val)
    (he : iter.«end».val = s.val.length)
    (hpre : ∀ j (hj : j < s.val.length), j < iter.start.val → cred.Credential.valid s.val[j]) :
    ⦃ ⌜ True ⌝ ⦄ credentials_invariant_loop iter s
    ⦃ ⇓ r => ⌜ r = true → credentials_valid s.val ⌝ ⦄ := by
  unfold credentials_invariant_loop
  apply loop_spec
    (inv := fun (it : core.ops.range.Range Std.Usize) =>
      it.«end» = iter.«end» ∧ it.start.val ≤ iter.«end».val ∧
        ∀ j (hj : j < s.val.length), j < it.start.val → cred.Credential.valid s.val[j])
    (rel := (· < ·)) (termination := fun it => iter.«end».val - it.start.val)
    (hwf := wellFounded_lt)
  · exact ⟨rfl, hk, hpre⟩
  · intro x hx
    obtain ⟨i, e⟩ := x
    obtain ⟨he', hi, hall⟩ := hx
    simp only at he' hi hall
    subst he'
    unfold credentials_invariant_loop.body
    hax_mvcgen [cred.Credential.invariant.iff_triple]
    all_goals grind [credentials_valid, List.mem_iff_getElem]

theorem credentials_invariant.valid_triple (s : Slice cred.Credential) :
    ⦃ ⌜ True ⌝ ⦄ credentials_invariant s
    ⦃ ⇓ r => ⌜ r = true → credentials_valid s.val ⌝ ⦄ := by
  unfold credentials_invariant
  hax_mvcgen [core.slice.Slice.len, credentials_invariant_loop.valid_triple]
  all_goals grind

theorem cred.Credential.clone_eq_triple (x : cred.Credential) :
    ⦃ ⌜ True ⌝ ⦄ cred.Credential.Insts.CoreCloneClone.clone x ⦃ ⇓ r => ⌜ r = x ⌝ ⦄ := by
  obtain ⟨bytes, key, kid, ty⟩ := x
  rcases key with k | p <;> rcases kid with _ | kid <;> rcases ty <;>
    hax_mvcgen [cred.Credential.Insts.CoreCloneClone.clone,
      cred.CredentialKey.Insts.CoreCloneClone.clone, psk.BufferPsk.Insts.CoreCloneClone.clone,
      cred.CredentialType.Insts.CoreCloneClone.clone, core.option.Option.Insts.CoreCloneClone.clone,
      buffer.LakeBuffer.clone_eq_triple]
  all_goals first
    | (subst_vars; rfl)
    | grind

theorem iter_credential_next_spec (it : core.slice.iter.Iter cred.Credential) :
    ⦃ ⌜ True ⌝ ⦄ core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it
    ⦃ ⇓ r => ⌜ (r.1 = core.option.Option.None ∨
      ∃ c, r.1 = core.option.Option.Some c ∧ it.val = c :: r.2.val) ⌝ ⦄ := by
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
  hax_mvcgen [rust_primitives.sequence.seq_len, rust_primitives.sequence.seq_remove]
  all_goals first
    | grind
    | (right
       refine ⟨_, rfl, ?_⟩
       rename_i _ hlen
       have h := List.cons_getElem_drop_succ (l := it.val) (n := 0) (h := by simpa using hlen)
       simpa using h.symm)

theorem credential_lookup_or_fetch_loop.triple (iter : core.slice.iter.Iter cred.Credential)
    (id : cred.IdCred) (hc : credentials_valid iter.val) (hid : id.bytes.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ credential_lookup_or_fetch_loop iter id
    ⦃ ⇓ r => ⌜ ∀ v, r = core.result.Result.Ok v → cred.Credential.valid v ⌝ ⦄ := by
  unfold credential_lookup_or_fetch_loop
  apply loop_spec
    (inv := fun (it : core.slice.iter.Iter cred.Credential) => credentials_valid it.val)
    (rel := (· < ·)) (termination := fun it => it.val.length)
    (hwf := wellFounded_lt)
  · exact hc
  · intro it hit
    unfold credential_lookup_or_fetch_loop.body
    step_mvcgen [iter_credential_next_spec, cred.Credential.clone_eq_triple]
    all_goals grind [credentials_valid]

theorem into_iter_credential_triple (s : Slice cred.Credential) :
    ⦃ ⌜ True ⌝ ⦄ core.SharedASlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter s
    ⦃ ⇓ it => ⌜ it.val = s.val ⌝ ⦄ := by
  have h : core.SharedASlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter s =
      ok s := by
    simp [core.SharedASlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
      core.slice.Slice.iter, rust_primitives.sequence.seq_from_slice]
    rfl
  have hs : ⦃ ⌜ True ⌝ ⦄ (ok s : RustM (Slice cred.Credential))
      ⦃ ⇓ it => ⌜ it.val = s.val ⌝ ⦄ := by
    hax_mvcgen
  rw [h]
  exact hs

theorem credential_lookup_or_fetch.triple (credentials : Slice cred.Credential) (id : cred.IdCred)
    (hc : credentials_valid credentials.val) (hid : id.bytes.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ credential_lookup_or_fetch credentials id
    ⦃ ⇓ r => ⌜ ∀ v, r = core.result.Result.Ok v → cred.Credential.valid v ⌝ ⦄ := by
  unfold credential_lookup_or_fetch
  hax_mvcgen [into_iter_credential_triple, credential_lookup_or_fetch_loop.triple]
  all_goals grind

theorem credential_lookup_or_fetch.spec.proof (credentials : Slice cred.Credential)
    (id_cred_received : cred.IdCred) :
  credential_lookup_or_fetch.spec credentials id_cred_received
  := by
  unfold credential_lookup_or_fetch.spec
  intro hpre
  contract_mvcgen_at [credential_lookup_or_fetch.pre, credentials_invariant.valid_triple] hpre
  all_goals intros
  all_goals first
    | contradiction
    | (ensures_from (credential_lookup_or_fetch.triple credentials id_cred_received (by grind) (by grind)) with credential_lookup_or_fetch.post)

end lakers
