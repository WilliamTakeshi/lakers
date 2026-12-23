module
public import Aeneas
public import CoreModels
public import Lakers.Verification.Encoders
public import LakersShared.Verification.LakeParser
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


/-- The invariants of `lakers_shared`, as propositions. -/
local macro "invariant_mvcgen" "[" ls:term,* "]" : tactic =>
  `(tactic| hax_mvcgen [conn_id.ConnId.invariant.iff_triple, cred.Credential.invariant.iff_triple,
    lakers_shared.ead.EadItems.invariant.iff_triple, cred.IdCred.invariant,
    buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, $[$ls:term],*])

def state.InitiatorStart.valid (s : state.InitiatorStart) : Prop :=
  s.suites_i.length.val ≤ 9 ∧ 0 < s.suites_i.length.val

theorem state.InitiatorStart.invariant.iff_triple (s : state.InitiatorStart) :
    ⦃ ⌜ True ⌝ ⦄ state.InitiatorStart.invariant s ⦃ ⇓ r => ⌜ r = true ↔ state.InitiatorStart.valid s ⌝ ⦄ := by
  unfold state.InitiatorStart.invariant
  invariant_mvcgen []
  all_goals grind [state.InitiatorStart.valid]

theorem state.InitiatorStart.invariant.spec.proof (self : state.InitiatorStart) :
  state.InitiatorStart.invariant.spec self := by
  unfold state.InitiatorStart.invariant.spec
  hax_mvcgen [state.InitiatorStart.invariant.iff_triple]

def state.ProcessingM1.valid (s : state.ProcessingM1) : Prop :=
  conn_id.ConnId.valid s.c_i

theorem state.ProcessingM1.invariant.iff_triple (s : state.ProcessingM1) :
    ⦃ ⌜ True ⌝ ⦄ state.ProcessingM1.invariant s ⦃ ⇓ r => ⌜ r = true ↔ state.ProcessingM1.valid s ⌝ ⦄ := by
  unfold state.ProcessingM1.invariant
  invariant_mvcgen []
  all_goals grind [state.ProcessingM1.valid]

theorem state.ProcessingM1.invariant.spec.proof (self : state.ProcessingM1) :
  state.ProcessingM1.invariant.spec self := by
  unfold state.ProcessingM1.invariant.spec
  hax_mvcgen [state.ProcessingM1.invariant.iff_triple]

def state.WaitM3MethodSpecifics.valid (s : state.WaitM3MethodSpecifics) : Prop :=
  match s with
  | .StatStat => True
  | .SigSig => True
  | .Psk c => cred.Credential.valid c

theorem state.WaitM3MethodSpecifics.invariant.iff_triple (s : state.WaitM3MethodSpecifics) :
    ⦃ ⌜ True ⌝ ⦄ state.WaitM3MethodSpecifics.invariant s ⦃ ⇓ r => ⌜ r = true ↔ state.WaitM3MethodSpecifics.valid s ⌝ ⦄ := by
  unfold state.WaitM3MethodSpecifics.invariant
  rcases s
  all_goals invariant_mvcgen []
  all_goals grind [state.WaitM3MethodSpecifics.valid]

theorem state.WaitM3MethodSpecifics.invariant.spec.proof (self : state.WaitM3MethodSpecifics) :
  state.WaitM3MethodSpecifics.invariant.spec self := by
  unfold state.WaitM3MethodSpecifics.invariant.spec
  hax_mvcgen [state.WaitM3MethodSpecifics.invariant.iff_triple]

def state.WaitM3.valid (s : state.WaitM3) : Prop :=
  state.WaitM3MethodSpecifics.valid s.method_specifics

theorem state.WaitM3.invariant.iff_triple (s : state.WaitM3) :
    ⦃ ⌜ True ⌝ ⦄ state.WaitM3.invariant s ⦃ ⇓ r => ⌜ r = true ↔ state.WaitM3.valid s ⌝ ⦄ := by
  unfold state.WaitM3.invariant
  invariant_mvcgen [state.WaitM3MethodSpecifics.invariant.iff_triple]
  all_goals grind [state.WaitM3.valid]

theorem state.WaitM3.invariant.spec.proof (self : state.WaitM3) :
  state.WaitM3.invariant.spec self := by
  unfold state.WaitM3.invariant.spec
  hax_mvcgen [state.WaitM3.invariant.iff_triple]

def state.ProcessingM2MethodSpecifics.valid (s : state.ProcessingM2MethodSpecifics) : Prop :=
  match s with
  | .StatStat _ i => i.bytes.length.val ≤ 192
  | .SigSig g i => g.length.val ≤ 64 ∧ i.bytes.length.val ≤ 192
  | .Psk => True

theorem state.ProcessingM2MethodSpecifics.invariant.iff_triple (s : state.ProcessingM2MethodSpecifics) :
    ⦃ ⌜ True ⌝ ⦄ state.ProcessingM2MethodSpecifics.invariant s ⦃ ⇓ r => ⌜ r = true ↔ state.ProcessingM2MethodSpecifics.valid s ⌝ ⦄ := by
  unfold state.ProcessingM2MethodSpecifics.invariant
  rcases s
  all_goals invariant_mvcgen [state.WaitM3MethodSpecifics.invariant.iff_triple]
  all_goals grind [state.ProcessingM2MethodSpecifics.valid]

theorem state.ProcessingM2MethodSpecifics.invariant.spec.proof (self : state.ProcessingM2MethodSpecifics) :
  state.ProcessingM2MethodSpecifics.invariant.spec self := by
  unfold state.ProcessingM2MethodSpecifics.invariant.spec
  hax_mvcgen [state.ProcessingM2MethodSpecifics.invariant.iff_triple]

def state.ProcessingM2.valid (s : state.ProcessingM2) : Prop :=
  state.ProcessingM2MethodSpecifics.valid s.method_specifics ∧
    s.plaintext_2.length.val ≤ 192 ∧ conn_id.ConnId.valid s.c_r ∧ ead.EadItems.valid s.ead_2

theorem state.ProcessingM2.invariant.iff_triple (s : state.ProcessingM2) :
    ⦃ ⌜ True ⌝ ⦄ state.ProcessingM2.invariant s ⦃ ⇓ r => ⌜ r = true ↔ state.ProcessingM2.valid s ⌝ ⦄ := by
  unfold state.ProcessingM2.invariant
  invariant_mvcgen [state.WaitM3MethodSpecifics.invariant.iff_triple, state.ProcessingM2MethodSpecifics.invariant.iff_triple]
  all_goals grind [state.ProcessingM2.valid]

theorem state.ProcessingM2.invariant.spec.proof (self : state.ProcessingM2) :
  state.ProcessingM2.invariant.spec self := by
  unfold state.ProcessingM2.invariant.spec
  hax_mvcgen [state.ProcessingM2.invariant.iff_triple]

def state.ParsedMessage2Details.valid (s : state.ParsedMessage2Details) : Prop :=
  match s with
  | .StatStat i => i.bytes.length.val ≤ 192
  | .SigSig i => i.bytes.length.val ≤ 192
  | .Psk => True

theorem state.ParsedMessage2Details.invariant.iff_triple (s : state.ParsedMessage2Details) :
    ⦃ ⌜ True ⌝ ⦄ state.ParsedMessage2Details.invariant s ⦃ ⇓ r => ⌜ r = true ↔ state.ParsedMessage2Details.valid s ⌝ ⦄ := by
  unfold state.ParsedMessage2Details.invariant
  rcases s
  all_goals invariant_mvcgen [state.WaitM3MethodSpecifics.invariant.iff_triple, state.ProcessingM2MethodSpecifics.invariant.iff_triple]
  all_goals grind [state.ParsedMessage2Details.valid]

theorem state.ParsedMessage2Details.invariant.spec.proof (self : state.ParsedMessage2Details) :
  state.ParsedMessage2Details.invariant.spec self := by
  unfold state.ParsedMessage2Details.invariant.spec
  hax_mvcgen [state.ParsedMessage2Details.invariant.iff_triple]

def state.ProcessedM2MethodSpecifics.valid {C K : Type} (s : state.ProcessedM2MethodSpecifics C K) : Prop :=
  match s with
  | .StatStat => True
  | .SigSig _ => True
  | .Psk c => cred.Credential.valid c

theorem state.ProcessedM2MethodSpecifics.invariant.iff_triple {C K : Type} (inst : crypto.cal.Cal C K) (s : state.ProcessedM2MethodSpecifics C K) :
    ⦃ ⌜ True ⌝ ⦄ state.ProcessedM2MethodSpecifics.invariant inst s ⦃ ⇓ r => ⌜ r = true ↔ state.ProcessedM2MethodSpecifics.valid s ⌝ ⦄ := by
  unfold state.ProcessedM2MethodSpecifics.invariant
  rcases s
  all_goals invariant_mvcgen [state.WaitM3MethodSpecifics.invariant.iff_triple, state.ProcessingM2MethodSpecifics.invariant.iff_triple, state.ParsedMessage2Details.invariant.iff_triple]
  all_goals grind [state.ProcessedM2MethodSpecifics.valid]

theorem state.ProcessedM2MethodSpecifics.invariant.spec.proof {Crypto : Type} {Clause0_SignKey : Type}
  (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal Crypto Clause0_SignKey)
  (self : state.ProcessedM2MethodSpecifics Crypto Clause0_SignKey) :
  state.ProcessedM2MethodSpecifics.invariant.spec lakers_sharedcryptocalCalInst self := by
  unfold state.ProcessedM2MethodSpecifics.invariant.spec
  hax_mvcgen [state.ProcessedM2MethodSpecifics.invariant.iff_triple]

def state.ProcessedM2.valid {C K : Type} (s : state.ProcessedM2 C K) : Prop :=
  state.ProcessedM2MethodSpecifics.valid s.method_specifics

theorem state.ProcessedM2.invariant.iff_triple {C K : Type} (inst : crypto.cal.Cal C K) (s : state.ProcessedM2 C K) :
    ⦃ ⌜ True ⌝ ⦄ state.ProcessedM2.invariant inst s ⦃ ⇓ r => ⌜ r = true ↔ state.ProcessedM2.valid s ⌝ ⦄ := by
  unfold state.ProcessedM2.invariant
  invariant_mvcgen [state.WaitM3MethodSpecifics.invariant.iff_triple, state.ProcessingM2MethodSpecifics.invariant.iff_triple, state.ParsedMessage2Details.invariant.iff_triple, state.ProcessedM2MethodSpecifics.invariant.iff_triple]
  all_goals grind [state.ProcessedM2.valid]

theorem state.ProcessedM2.invariant.spec.proof {Crypto : Type} {Clause0_SignKey : Type}
  (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal Crypto Clause0_SignKey)
  (self : state.ProcessedM2 Crypto Clause0_SignKey) :
  state.ProcessedM2.invariant.spec lakers_sharedcryptocalCalInst self := by
  unfold state.ProcessedM2.invariant.spec
  hax_mvcgen [state.ProcessedM2.invariant.iff_triple]

def state.ParsedM3Psk.valid (s : state.ParsedM3Psk) : Prop :=
  cred.Credential.valid s.cred_r ∧ s.id_cred_psk.bytes.length.val ≤ 192 ∧
    s.ciphertext_3b.length.val ≤ 192

theorem state.ParsedM3Psk.invariant.iff_triple (s : state.ParsedM3Psk) :
    ⦃ ⌜ True ⌝ ⦄ state.ParsedM3Psk.invariant s ⦃ ⇓ r => ⌜ r = true ↔ state.ParsedM3Psk.valid s ⌝ ⦄ := by
  unfold state.ParsedM3Psk.invariant
  invariant_mvcgen []
  all_goals grind [state.ParsedM3Psk.valid]

theorem state.ParsedM3Psk.invariant.spec.proof (self : state.ParsedM3Psk) :
  state.ParsedM3Psk.invariant.spec self := by
  unfold state.ParsedM3Psk.invariant.spec
  hax_mvcgen [state.ParsedM3Psk.invariant.iff_triple]

def state.ProcessingM3MethodSpecifics.valid (s : state.ProcessingM3MethodSpecifics) : Prop :=
  match s with
  | .StatStat _ i => i.bytes.length.val ≤ 192
  | .SigSig g i => g.length.val ≤ 64 ∧ i.bytes.length.val ≤ 192
  | .Psk i c => i.bytes.length.val ≤ 192 ∧ cred.Credential.valid c

theorem state.ProcessingM3MethodSpecifics.invariant.iff_triple (s : state.ProcessingM3MethodSpecifics) :
    ⦃ ⌜ True ⌝ ⦄ state.ProcessingM3MethodSpecifics.invariant s ⦃ ⇓ r => ⌜ r = true ↔ state.ProcessingM3MethodSpecifics.valid s ⌝ ⦄ := by
  unfold state.ProcessingM3MethodSpecifics.invariant
  rcases s
  all_goals invariant_mvcgen [state.WaitM3MethodSpecifics.invariant.iff_triple, state.ProcessingM2MethodSpecifics.invariant.iff_triple, state.ParsedMessage2Details.invariant.iff_triple, state.ProcessedM2MethodSpecifics.invariant.iff_triple]
  all_goals grind [state.ProcessingM3MethodSpecifics.valid]

theorem state.ProcessingM3MethodSpecifics.invariant.spec.proof (self : state.ProcessingM3MethodSpecifics) :
  state.ProcessingM3MethodSpecifics.invariant.spec self := by
  unfold state.ProcessingM3MethodSpecifics.invariant.spec
  hax_mvcgen [state.ProcessingM3MethodSpecifics.invariant.iff_triple]

def state.ProcessingM3.valid (s : state.ProcessingM3) : Prop :=
  state.ProcessingM3MethodSpecifics.valid s.method_specifics ∧
    s.plaintext_3.length.val ≤ 192 ∧ ead.EadItems.valid s.ead_3

theorem state.ProcessingM3.invariant.iff_triple (s : state.ProcessingM3) :
    ⦃ ⌜ True ⌝ ⦄ state.ProcessingM3.invariant s ⦃ ⇓ r => ⌜ r = true ↔ state.ProcessingM3.valid s ⌝ ⦄ := by
  unfold state.ProcessingM3.invariant
  invariant_mvcgen [state.WaitM3MethodSpecifics.invariant.iff_triple, state.ProcessingM2MethodSpecifics.invariant.iff_triple, state.ParsedMessage2Details.invariant.iff_triple, state.ProcessedM2MethodSpecifics.invariant.iff_triple, state.ProcessingM3MethodSpecifics.invariant.iff_triple]
  all_goals grind [state.ProcessingM3.valid]

theorem state.ProcessingM3.invariant.spec.proof (self : state.ProcessingM3) :
  state.ProcessingM3.invariant.spec self := by
  unfold state.ProcessingM3.invariant.spec
  hax_mvcgen [state.ProcessingM3.invariant.iff_triple]

def lake.PreparedMessage2.valid (s : lake.PreparedMessage2) : Prop :=
  s.plaintext_2.length.val ≤ 192 ∧
    state.WaitM3MethodSpecifics.valid s.method_specifics

theorem lake.PreparedMessage2.invariant.iff_triple (s : lake.PreparedMessage2) :
    ⦃ ⌜ True ⌝ ⦄ lake.PreparedMessage2.invariant s ⦃ ⇓ r => ⌜ r = true ↔ lake.PreparedMessage2.valid s ⌝ ⦄ := by
  unfold lake.PreparedMessage2.invariant
  invariant_mvcgen [state.WaitM3MethodSpecifics.invariant.iff_triple, state.ProcessingM2MethodSpecifics.invariant.iff_triple, state.ParsedMessage2Details.invariant.iff_triple, state.ProcessedM2MethodSpecifics.invariant.iff_triple, state.ProcessingM3MethodSpecifics.invariant.iff_triple]
  all_goals grind [lake.PreparedMessage2.valid]

theorem lake.PreparedMessage2.invariant.spec.proof (self : lake.PreparedMessage2) :
  lake.PreparedMessage2.invariant.spec self := by
  unfold lake.PreparedMessage2.invariant.spec
  hax_mvcgen [lake.PreparedMessage2.invariant.iff_triple]

def lake.ParsedMessage3.valid (s : lake.ParsedMessage3) : Prop :=
  state.ProcessingM3MethodSpecifics.valid s.method_specifics ∧
    s.plaintext_3.length.val ≤ 192 ∧ s.id_cred.bytes.length.val ≤ 192 ∧ ead.EadItems.valid s.ead_3

theorem lake.ParsedMessage3.invariant.iff_triple (s : lake.ParsedMessage3) :
    ⦃ ⌜ True ⌝ ⦄ lake.ParsedMessage3.invariant s ⦃ ⇓ r => ⌜ r = true ↔ lake.ParsedMessage3.valid s ⌝ ⦄ := by
  unfold lake.ParsedMessage3.invariant
  invariant_mvcgen [state.WaitM3MethodSpecifics.invariant.iff_triple, state.ProcessingM2MethodSpecifics.invariant.iff_triple, state.ParsedMessage2Details.invariant.iff_triple, state.ProcessedM2MethodSpecifics.invariant.iff_triple, state.ProcessingM3MethodSpecifics.invariant.iff_triple]
  all_goals grind [lake.ParsedMessage3.valid]

theorem lake.ParsedMessage3.invariant.spec.proof (self : lake.ParsedMessage3) :
  lake.ParsedMessage3.invariant.spec self := by
  unfold lake.ParsedMessage3.invariant.spec
  hax_mvcgen [lake.ParsedMessage3.invariant.iff_triple]

def lake.DecodedMessage2.valid (s : lake.DecodedMessage2) : Prop :=
  state.ProcessingM2MethodSpecifics.valid s.method_specifics ∧
    conn_id.ConnId.valid s.c_r ∧ state.ParsedMessage2Details.valid s.parsed_details ∧
    ead.EadItems.valid s.ead_2

theorem lake.DecodedMessage2.invariant.iff_triple (s : lake.DecodedMessage2) :
    ⦃ ⌜ True ⌝ ⦄ lake.DecodedMessage2.invariant s ⦃ ⇓ r => ⌜ r = true ↔ lake.DecodedMessage2.valid s ⌝ ⦄ := by
  unfold lake.DecodedMessage2.invariant
  invariant_mvcgen [state.WaitM3MethodSpecifics.invariant.iff_triple, state.ProcessingM2MethodSpecifics.invariant.iff_triple, state.ParsedMessage2Details.invariant.iff_triple, state.ProcessedM2MethodSpecifics.invariant.iff_triple, state.ProcessingM3MethodSpecifics.invariant.iff_triple]
  all_goals grind [lake.DecodedMessage2.valid]

theorem lake.DecodedMessage2.invariant.spec.proof (self : lake.DecodedMessage2) :
  lake.DecodedMessage2.invariant.spec self := by
  unfold lake.DecodedMessage2.invariant.spec
  hax_mvcgen [lake.DecodedMessage2.invariant.iff_triple]

def lake.VerifiedMessage2.valid {C K : Type} (s : lake.VerifiedMessage2 C K) : Prop :=
  state.ProcessedM2MethodSpecifics.valid s.method_specifics

theorem lake.VerifiedMessage2.invariant.iff_triple {C K : Type} (inst : crypto.cal.Cal C K) (s : lake.VerifiedMessage2 C K) :
    ⦃ ⌜ True ⌝ ⦄ lake.VerifiedMessage2.invariant inst s ⦃ ⇓ r => ⌜ r = true ↔ lake.VerifiedMessage2.valid s ⌝ ⦄ := by
  unfold lake.VerifiedMessage2.invariant
  invariant_mvcgen [state.WaitM3MethodSpecifics.invariant.iff_triple, state.ProcessingM2MethodSpecifics.invariant.iff_triple, state.ParsedMessage2Details.invariant.iff_triple, state.ProcessedM2MethodSpecifics.invariant.iff_triple, state.ProcessingM3MethodSpecifics.invariant.iff_triple]
  all_goals grind [lake.VerifiedMessage2.valid]

theorem lake.VerifiedMessage2.invariant.spec.proof {C : Type} {Clause0_SignKey : Type}
  (lakers_sharedcryptocalCalInst : lakers_shared.crypto.cal.Cal C Clause0_SignKey)
  (self : lake.VerifiedMessage2 C Clause0_SignKey) :
  lake.VerifiedMessage2.invariant.spec lakers_sharedcryptocalCalInst self := by
  unfold lake.VerifiedMessage2.invariant.spec
  hax_mvcgen [lake.VerifiedMessage2.invariant.iff_triple]

def lake.PreparedMessage3.valid (s : lake.PreparedMessage3) : Prop :=
  s.message_3.length.val ≤ 192

theorem lake.PreparedMessage3.invariant.iff_triple (s : lake.PreparedMessage3) :
    ⦃ ⌜ True ⌝ ⦄ lake.PreparedMessage3.invariant s ⦃ ⇓ r => ⌜ r = true ↔ lake.PreparedMessage3.valid s ⌝ ⦄ := by
  unfold lake.PreparedMessage3.invariant
  invariant_mvcgen [state.WaitM3MethodSpecifics.invariant.iff_triple, state.ProcessingM2MethodSpecifics.invariant.iff_triple, state.ParsedMessage2Details.invariant.iff_triple, state.ProcessedM2MethodSpecifics.invariant.iff_triple, state.ProcessingM3MethodSpecifics.invariant.iff_triple]
  all_goals grind [lake.PreparedMessage3.valid]

theorem lake.PreparedMessage3.invariant.spec.proof (self : lake.PreparedMessage3) :
  lake.PreparedMessage3.invariant.spec self := by
  unfold lake.PreparedMessage3.invariant.spec
  hax_mvcgen [lake.PreparedMessage3.invariant.iff_triple]

end lakers
