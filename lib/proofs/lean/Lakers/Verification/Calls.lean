module
public import Aeneas
public import CoreModels
public import Lakers.Verification.Protection
public import Lakers.Verification.States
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


/-! One lemma per function that the protocol steps call. Hypotheses and conclusions are
propositions about lengths and validity, instead of the extracted `pre` and `post`. -/

def lake.SignatureOrMac.valid (s : lake.SignatureOrMac) : Prop :=
  ∀ b, s = lake.SignatureOrMac.Signature b → b.length.val ≤ 64

theorem lake.SignatureOrMac.invariant.iff_triple (s : lake.SignatureOrMac) :
    ⦃ ⌜ True ⌝ ⦄ lake.SignatureOrMac.invariant s
    ⦃ ⇓ r => ⌜ r = true ↔ lake.SignatureOrMac.valid s ⌝ ⦄ := by
  unfold lake.SignatureOrMac.invariant
  rcases s
  all_goals hax_mvcgen [buffer.LakeBuffer.invariant]
  all_goals grind [lake.SignatureOrMac.valid]

def lake.Th4Input.valid (i : lake.Th4Input) : Prop :=
  match i with
  | .Stat b => b.length.val ≤ 192
  | .Psk _ _ b => b.length.val ≤ 192

theorem holds_of_triple {m : RustM Bool} (h : ⦃ ⌜ True ⌝ ⦄ m ⦃ ⇓ r => ⌜ r = true ⌝ ⦄) :
    m.holds := by
  obtain ⟨v, hv⟩ := Hax.triple_noThrow_exists_ok h
  have := Hax.triple_noThrow_elim h hv
  simp_all [RustM.holds, Triple, WP.wp, PredTrans.apply, Functor.map]

/-- Proves the extracted precondition `pre` from propositions in the context. -/
local macro "prove_pre" pre:ident : tactic =>
  `(tactic| (
    apply holds_of_triple
    unfold $pre:ident
    try unfold lake.Th4Input.valid at *
    hax_mvcgen [conn_id.ConnId.invariant.iff_triple, cred.Credential.invariant.iff_triple,
      lakers_shared.ead.EadItems.invariant.iff_triple, cred.IdCred.invariant, psk.BufferPsk.invariant,
      lake.SignatureOrMac.invariant.iff_triple, buffer.LakeBuffer.invariant,
      buffer.LakeBuffer.len, core.slice.Slice.len, consts.MAC_LENGTH_2, consts.MAC_LENGTH_3,
      consts.MAC_LENGTH_SIG, consts.MAX_KDF_CONTEXT_LEN, consts.SHA256_DIGEST_LEN]
    all_goals first
      | grind [psk.BufferPsk.invariant]
      | grind [consts.MAC_LENGTH, consts.MAC_LENGTH_2, consts.MAC_LENGTH_3, consts.MAC_LENGTH_SIG,
          consts.SHA256_DIGEST_LEN]
      | scalar_tac))

/-- Turns the extracted postcondition `post` of a `Result` into a proposition. -/
local macro "use_post" post:ident : tactic =>
  `(tactic| (
    simp only [$post:ident]
    simp
    intros
    subst_vars
    rename_i hr
    hax_mvcgen [conn_id.ConnId.invariant.iff_triple, cred.Credential.invariant.iff_triple,
      lakers_shared.ead.EadItems.invariant.iff_triple, cred.IdCred.invariant,
      buffer.LakeBuffer.invariant, buffer.LakeBuffer.len] at hr
    grind))

theorem cred.Credential.by_value.call (x : cred.Credential)
    (h0 : cred.Credential.valid x) :
    ⦃ ⌜ True ⌝ ⦄ cred.Credential.by_value x
    ⦃ ⇓ r => ⌜ ∀ v, r = core.result.Result.Ok v → v.bytes.length.val ≤ 192 ⌝ ⦄ :=
  Triple.of_entails_right _ (cred.Credential.by_value.spec.proof x (by prove_pre cred.Credential.by_value.pre))
    (by use_post cred.Credential.by_value.post)

theorem cred.Credential.by_kid.call (x : cred.Credential)
    (h0 : cred.Credential.valid x) :
    ⦃ ⌜ True ⌝ ⦄ cred.Credential.by_kid x
    ⦃ ⇓ r => ⌜ ∀ v, r = core.result.Result.Ok v → v.bytes.length.val ≤ 192 ⌝ ⦄ :=
  Triple.of_entails_right _ (cred.Credential.by_kid.spec.proof x (by prove_pre cred.Credential.by_kid.pre))
    (by use_post cred.Credential.by_kid.post)

theorem cred.IdCred.as_full_value.call (x : cred.IdCred)
    (h0 : x.bytes.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ cred.IdCred.as_full_value x
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  Triple.of_entails_right _ (cred.IdCred.as_full_value.spec.proof x (by prove_pre cred.IdCred.as_full_value.pre))
    (by simp)

theorem cred.IdCred.as_encoded_value.call (x : cred.IdCred)
    (h0 : x.bytes.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ cred.IdCred.as_encoded_value x
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  Triple.of_entails_right _ (cred.IdCred.as_encoded_value.spec.proof x (by prove_pre cred.IdCred.as_encoded_value.pre))
    (by simp)

theorem cred.IdCred.reference_only.call (x : cred.IdCred)
    (h0 : x.bytes.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ cred.IdCred.reference_only x
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  Triple.of_entails_right _ (cred.IdCred.reference_only.spec.proof x (by prove_pre cred.IdCred.reference_only.pre))
    (by simp)

theorem cred.IdCred.get_ccs.call (x : cred.IdCred)
    (h0 : x.bytes.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ cred.IdCred.get_ccs x
    ⦃ ⇓ r => ⌜ ∀ v, r = core.result.Result.Ok v → cred.Credential.valid v ⌝ ⦄ :=
  Triple.of_entails_right _ (cred.IdCred.get_ccs.spec.proof x (by prove_pre cred.IdCred.get_ccs.pre))
    (by use_post cred.IdCred.get_ccs.post)

theorem slice_eq_loop_triple (iter : core.ops.range.Range Std.Usize) (a b : Slice Std.U8)
    (res : Bool) (hk : iter.start.val ≤ iter.«end».val) (ha : iter.«end».val ≤ a.val.length)
    (hb : iter.«end».val ≤ b.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    core.Slice.Insts.CoreCmpPartialEqSlice.eq_loop core.U8.Insts.CoreCmpPartialEqU8 iter a b res
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold core.Slice.Insts.CoreCmpPartialEqSlice.eq_loop
  apply loop_spec
    (inv := fun (p : core.ops.range.Range Std.Usize × Bool) =>
      p.1.«end» = iter.«end» ∧ p.1.start.val ≤ iter.«end».val)
    (rel := (· < ·)) (termination := fun p => iter.«end».val - p.1.start.val)
    (hwf := wellFounded_lt)
  · exact ⟨rfl, hk⟩
  · intro p hp
    obtain ⟨⟨i, e'⟩, r⟩ := p
    obtain ⟨he', hi⟩ := hp
    simp only at he' hi
    subst he'
    unfold core.Slice.Insts.CoreCmpPartialEqSlice.eq_loop.body
    hax_mvcgen [core.U8.Insts.CoreCmpPartialEqU8]
    all_goals grind

theorem slice_eq_triple (a b : Slice Std.U8) :
    ⦃ ⌜ True ⌝ ⦄
    core.Slice.Insts.CoreCmpPartialEqSlice.eq core.U8.Insts.CoreCmpPartialEqU8 a b
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold core.Slice.Insts.CoreCmpPartialEqSlice.eq
  hax_mvcgen [core.slice.Slice.len, slice_eq_loop_triple]
  all_goals grind

theorem buffer.LakeBuffer.clone_eq_triple {N : Std.Usize} (b : buffer.LakeBuffer N) :
    ⦃ ⌜ True ⌝ ⦄ buffer.LakeBuffer.Insts.CoreCloneClone.clone b ⦃ ⇓ r => ⌜ r = b ⌝ ⦄ := by
  rcases b
  hax_mvcgen [buffer.LakeBuffer.Insts.CoreCloneClone.clone, core.Usize.Insts.CoreCloneClone.clone]
  all_goals grind

theorem cred.IdCred.clone_eq_triple (x : cred.IdCred) :
    ⦃ ⌜ True ⌝ ⦄ cred.IdCred.Insts.CoreCloneClone.clone x ⦃ ⇓ r => ⌜ r = x ⌝ ⦄ := by
  rcases x
  hax_mvcgen [cred.IdCred.Insts.CoreCloneClone.clone, buffer.LakeBuffer.clone_eq_triple]
  all_goals grind

theorem ead.EADItem.clone_eq_triple (x : ead.EADItem) :
    ⦃ ⌜ True ⌝ ⦄ ead.EADItem.Insts.CoreCloneClone.clone x ⦃ ⇓ r => ⌜ r = x ⌝ ⦄ := by
  rcases x
  hax_mvcgen [ead.EADItem.Insts.CoreCloneClone.clone, buffer.LakeBuffer.clone_eq_triple,
    core.U16.Insts.CoreCloneClone.clone, core.Bool.Insts.CoreCloneClone.clone]
  all_goals grind

theorem ead.EadItems.clone_eq_triple (x : ead.EadItems) :
    ⦃ ⌜ True ⌝ ⦄ ead.EadItems.Insts.CoreCloneClone.clone x ⦃ ⇓ r => ⌜ r = x ⌝ ⦄ := by
  rcases x with ⟨items⟩
  unfold ead.EadItems.Insts.CoreCloneClone.clone
  refine Triple.bind _ _ (core.Array.Insts.CoreCloneClone.clone_spec _ (fun o => ?_) items) ?_
  · rcases o with _ | i
    all_goals hax_mvcgen [core.option.Option.Insts.CoreCloneClone.clone,
      ead.EADItem.clone_eq_triple]
    all_goals grind
  · intro r
    hax_mvcgen
    simp_all

theorem lake.compute_salt_3e2m.call {C K : Type} (inst : crypto.cal.Cal C K) (c : C) (p : Array Std.U8 32#usize) (t : Array Std.U8 32#usize) :
    ⦃ ⌜ True ⌝ ⦄ lake.compute_salt_3e2m inst c p t
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.compute_salt_3e2m.spec.proof inst c p t)
    (by simp)

theorem lake.compute_salt_4e3m.call {C K : Type} (inst : crypto.cal.Cal C K) (c : C) (p : Array Std.U8 32#usize) (t : Array Std.U8 32#usize) :
    ⦃ ⌜ True ⌝ ⦄ lake.compute_salt_4e3m inst c p t
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.compute_salt_4e3m.spec.proof inst c p t)
    (by simp)

theorem lake.compute_prk_2e.call {C K : Type} (inst : crypto.cal.Cal C K) (c : C) (x : Array Std.U8 32#usize) (g : Array Std.U8 32#usize) (t : Array Std.U8 32#usize) :
    ⦃ ⌜ True ⌝ ⦄ lake.compute_prk_2e inst c x g t
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.compute_prk_2e.spec.proof inst c x g t)
    (by simp)

theorem lake.compute_prk_3e2m.call {C K : Type} (inst : crypto.cal.Cal C K) (c : C) (s : Array Std.U8 32#usize) (x : Array Std.U8 32#usize) (g : Array Std.U8 32#usize) :
    ⦃ ⌜ True ⌝ ⦄ lake.compute_prk_3e2m inst c s x g
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.compute_prk_3e2m.spec.proof inst c s x g)
    (by simp)

theorem lake.compute_prk_4e3m.call {C K : Type} (inst : crypto.cal.Cal C K) (c : C) (s : Array Std.U8 32#usize) (x : Array Std.U8 32#usize) (g : Array Std.U8 32#usize) :
    ⦃ ⌜ True ⌝ ⦄ lake.compute_prk_4e3m inst c s x g
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.compute_prk_4e3m.spec.proof inst c s x g)
    (by simp)

theorem lake.compute_th_2.call {C K : Type} (inst : crypto.cal.Cal C K) (c : C) (g : Array Std.U8 32#usize) (h : Array Std.U8 32#usize) :
    ⦃ ⌜ True ⌝ ⦄ lake.compute_th_2 inst c g h
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.compute_th_2.spec.proof inst c g h)
    (by simp)

theorem lake.compute_prk_4e3m_psk.call {C K : Type} (inst : crypto.cal.Cal C K) (c : C) (s : Array Std.U8 32#usize) (p : psk.BufferPsk)
    (h0 : p.inner.length.val ≤ 32) :
    ⦃ ⌜ True ⌝ ⦄ lake.compute_prk_4e3m_psk inst c s p
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.compute_prk_4e3m_psk.spec.proof inst c s p (by prove_pre lake.compute_prk_4e3m_psk.pre))
    (by simp)

theorem lake.compute_th_3.call {C K : Type} (inst : crypto.cal.Cal C K) (c : C) (t : Array Std.U8 32#usize) (p : buffer.LakeBuffer 192#usize) (o : core.option.Option (Slice Std.U8))
    (h0 : p.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake.compute_th_3 inst c t p o
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.compute_th_3.spec.proof inst c t p o (by prove_pre lake.compute_th_3.pre))
    (by simp)

theorem lake.compute_mac_2.call {C K : Type} (N : Std.Usize) (inst : crypto.cal.Cal C K) (c : C) (p : Array Std.U8 32#usize) (c_r : conn_id.ConnId) (i : Slice Std.U8) (cr : Slice Std.U8) (t : Array Std.U8 32#usize) (e : ead.EadItems)
    (h0 : N = 8#usize ∨ N = 32#usize)
    (h1 : conn_id.ConnId.valid c_r)
    (h2 : ead.EadItems.valid e) :
    ⦃ ⌜ True ⌝ ⦄ lake.compute_mac_2 N inst c p c_r i cr t e
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.compute_mac_2.spec.proof N inst c p c_r i cr t e (by prove_pre lake.compute_mac_2.pre))
    (by simp)

theorem lake.compute_mac_3.call {C K : Type} (N : Std.Usize) (inst : crypto.cal.Cal C K) (c : C) (p : Array Std.U8 32#usize) (t : Array Std.U8 32#usize) (i : Slice Std.U8) (cr : Slice Std.U8) (e : ead.EadItems)
    (h0 : N = 8#usize ∨ N = 32#usize)
    (h1 : ead.EadItems.valid e) :
    ⦃ ⌜ True ⌝ ⦄ lake.compute_mac_3 N inst c p t i cr e
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.compute_mac_3.spec.proof N inst c p t i cr e (by prove_pre lake.compute_mac_3.pre))
    (by simp)

theorem lake.encode_plaintext_2.call (c_r : conn_id.ConnId) (o : core.option.Option ((Slice Std.U8) × lake.SignatureOrMac)) (e : ead.EadItems)
    (h0 : conn_id.ConnId.valid c_r)
    (h1 : ead.EadItems.valid e)
    (h2 : ∀ p, o = core.option.Option.Some p → lake.SignatureOrMac.valid p.2) :
    ⦃ ⌜ True ⌝ ⦄ lake.encode_plaintext_2 c_r o e
    ⦃ ⇓ r => ⌜ ∀ v, r = core.result.Result.Ok v → v.length.val ≤ 192 ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.encode_plaintext_2.spec.proof c_r o e (by prove_pre lake.encode_plaintext_2.pre))
    (by use_post lake.encode_plaintext_2.post)

theorem lake.encode_plaintext_3.call (o : core.option.Option ((Slice Std.U8) × lake.SignatureOrMac)) (e : ead.EadItems)
    (h0 : ead.EadItems.valid e)
    (h1 : ∀ p, o = core.option.Option.Some p → lake.SignatureOrMac.valid p.2) :
    ⦃ ⌜ True ⌝ ⦄ lake.encode_plaintext_3 o e
    ⦃ ⇓ r => ⌜ ∀ v, r = core.result.Result.Ok v → v.length.val ≤ 192 ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.encode_plaintext_3.spec.proof o e (by prove_pre lake.encode_plaintext_3.pre))
    (by use_post lake.encode_plaintext_3.post)

theorem lake.encode_plaintext_4.call (e : ead.EadItems)
    (h0 : ead.EadItems.valid e) :
    ⦃ ⌜ True ⌝ ⦄ lake.encode_plaintext_4 e
    ⦃ ⇓ r => ⌜ ∀ v, r = core.result.Result.Ok v → v.length.val ≤ 192 ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.encode_plaintext_4.spec.proof e (by prove_pre lake.encode_plaintext_4.pre))
    (by use_post lake.encode_plaintext_4.post)

theorem lake.encode_ciphertext_3a.call (b : buffer.LakeBuffer 192#usize)
    (h0 : b.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake.encode_ciphertext_3a b
    ⦃ ⇓ r => ⌜ ∀ v, r = core.result.Result.Ok v → v.length.val ≤ 192 ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.encode_ciphertext_3a.spec.proof b (by prove_pre lake.encode_ciphertext_3a.pre))
    (by use_post lake.encode_ciphertext_3a.post)

theorem lake.encode_message_1.call (m : LAKEMethod) (s : buffer.LakeBuffer 9#usize) (g : Array Std.U8 32#usize) (c_i : conn_id.ConnId) (e : ead.EadItems)
    (h0 : s.length.val ≤ 9)
    (h1 : conn_id.ConnId.valid c_i)
    (h2 : ead.EadItems.valid e) :
    ⦃ ⌜ True ⌝ ⦄ lake.encode_message_1 m s g c_i e
    ⦃ ⇓ r => ⌜ ∀ v, r = core.result.Result.Ok v → v.length.val ≤ 192 ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.encode_message_1.spec.proof m s g c_i e (by prove_pre lake.encode_message_1.pre))
    (by use_post lake.encode_message_1.post)

theorem lake.encode_message_2.call (g : Array Std.U8 32#usize) (b : buffer.LakeBuffer 192#usize)
    (h0 : b.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake.encode_message_2 g b
    ⦃ ⇓ r => ⌜ ∀ v, r = core.result.Result.Ok v → v.length.val ≤ 192 ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.encode_message_2.spec.proof g b (by prove_pre lake.encode_message_2.pre))
    (by use_post lake.encode_message_2.post)

theorem lake.encode_sig_structure.call (i : Slice Std.U8) (t : Array Std.U8 32#usize) (cr : Slice Std.U8) (e : ead.EadItems) (m : Slice Std.U8)
    (h0 : ead.EadItems.valid e) :
    ⦃ ⌜ True ⌝ ⦄ lake.encode_sig_structure i t cr e m
    ⦃ ⇓ r => ⌜ ∀ v, r = core.result.Result.Ok v → v.length.val ≤ 308 ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.encode_sig_structure.spec.proof i t cr e m (by prove_pre lake.encode_sig_structure.pre))
    (by use_post lake.encode_sig_structure.post)

theorem lake.encrypt_decrypt_ciphertext_2.call {C K : Type} (inst : crypto.cal.Cal C K) (c : C) (p t : Array Std.U8 32#usize)
    (b : buffer.LakeBuffer 192#usize) (h : b.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake.encrypt_decrypt_ciphertext_2 inst c p t b ⦃ ⇓ r => ⌜ r.1.length.val ≤ 192 ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.encrypt_decrypt_ciphertext_2.spec.proof inst c p t b (by prove_pre lake.encrypt_decrypt_ciphertext_2.pre))
    (by
      simp only [lake.encrypt_decrypt_ciphertext_2.post]
      simp
      intro a c hr
      exact (buffer.LakeBuffer.invariant.holds_iff a).1 (by simpa [Functor.map] using hr))

theorem lake.encrypt_decrypt_ciphertext_3a.call {C K : Type} (inst : crypto.cal.Cal C K) (c : C) (p t : Array Std.U8 32#usize)
    (b : buffer.LakeBuffer 192#usize) (h : b.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake.encrypt_decrypt_ciphertext_3a inst c p t b ⦃ ⇓ r => ⌜ r.1.length.val ≤ 192 ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.encrypt_decrypt_ciphertext_3a.spec.proof inst c p t b (by prove_pre lake.encrypt_decrypt_ciphertext_3a.pre))
    (by
      simp only [lake.encrypt_decrypt_ciphertext_3a.post]
      simp
      intro a c hr
      exact (buffer.LakeBuffer.invariant.holds_iff a).1 (by simpa [Functor.map] using hr))

theorem lake.encrypt_message_3.call {C K : Type} (inst : crypto.cal.Cal C K) (c : C) (p : Array Std.U8 32#usize) (t : Array Std.U8 32#usize) (b : buffer.LakeBuffer 192#usize) (o : core.option.Option ((Slice Std.U8) × (Slice Std.U8) × (Slice Std.U8)))
    (h0 : b.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake.encrypt_message_3 inst c p t b o
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → v.length.val ≤ 192 ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.encrypt_message_3.spec.proof inst c p t b o (by prove_pre lake.encrypt_message_3.pre))
    (by use_post lake.encrypt_message_3.post)

theorem lake.encrypt_message_4.call {C K : Type} (inst : crypto.cal.Cal C K) (c : C) (p : Array Std.U8 32#usize) (t : Array Std.U8 32#usize) (b : buffer.LakeBuffer 192#usize)
    (h0 : b.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake.encrypt_message_4 inst c p t b
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → v.length.val ≤ 192 ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.encrypt_message_4.spec.proof inst c p t b (by prove_pre lake.encrypt_message_4.pre))
    (by use_post lake.encrypt_message_4.post)

theorem lake.decrypt_message_3.call {C K : Type} (inst : crypto.cal.Cal C K) (c : C) (p : Array Std.U8 32#usize) (t : Array Std.U8 32#usize) (b : buffer.LakeBuffer 192#usize) (o : core.option.Option ((Slice Std.U8) × (Slice Std.U8) × (Slice Std.U8)))
    (h0 : b.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake.decrypt_message_3 inst c p t b o
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → v.length.val ≤ 192 ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.decrypt_message_3.spec.proof inst c p t b o (by prove_pre lake.decrypt_message_3.pre))
    (by use_post lake.decrypt_message_3.post)

theorem lake.decrypt_message_4.call {C K : Type} (inst : crypto.cal.Cal C K) (c : C) (p : Array Std.U8 32#usize) (t : Array Std.U8 32#usize) (b : buffer.LakeBuffer 192#usize)
    (h0 : b.length.val ≤ 192) :
    ⦃ ⌜ True ⌝ ⦄ lake.decrypt_message_4 inst c p t b
    ⦃ ⇓ r => ⌜ ∀ v, r.1 = core.result.Result.Ok v → v.length.val ≤ 192 ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.decrypt_message_4.spec.proof inst c p t b (by prove_pre lake.decrypt_message_4.pre))
    (by use_post lake.decrypt_message_4.post)

theorem lake.compute_th_4.call {C K : Type} (inst : crypto.cal.Cal C K) (c : C) (t : Array Std.U8 32#usize) (cr : Slice Std.U8) (i : lake.Th4Input)
    (h0 : lake.Th4Input.valid i) :
    ⦃ ⌜ True ⌝ ⦄ lake.compute_th_4 inst c t cr i
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  Triple.of_entails_right _ (lake.compute_th_4.spec.proof inst c t cr i (by prove_pre lake.compute_th_4.pre))
    (by simp)

end lakers
