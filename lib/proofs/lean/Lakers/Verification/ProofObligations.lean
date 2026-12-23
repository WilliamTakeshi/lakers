/- Handwritten proofs about the extracted definitions.

hax creates this file once and never modifies anything under
`Verification/`. Import the extraction modules to prove properties
about, e.g. `import Lakers.Extraction`. -/
import LakersShared.Verification.ProofObligations
import Lakers.Verification.Kdf
import Lakers.Verification.Buffers
import Lakers.Verification.Encoders
import Lakers.Verification.Protection
import Lakers.Verification.States
import Lakers.Verification.Calls
import Lakers.Verification.Steps
import Lakers.Verification.Suites
import Lakers.Verification.Stat
import Lakers.Verification.Sig
import Lakers.Verification.Psk
import Lakers.Verification.ConnectionId
import Lakers.Verification.CredentialCheck
import Lakers.Verification.CredentialLookup
import Lakers.Verification.Initiator
import Lakers.Verification.Responder
