### Message sizes

ML-KEM-512: ek 800 B, ct 768 B, ss 32 B. ML-DSA-44: pk 1312 B, sig 2420 B.

The two RFC 9528 columns are **measured**, not estimated: `test_mixed_methods_are_per_role`
(`lib/src/lib.rs:1265`) drives all four classical methods end to end on suite 2 with
`CredentialTransfer::ByReference` and no EAD, and asserts the message_2/message_3 lengths.

| Message   | RFC 9528 m3 (stat-stat) | RFC 9528 m0 (sig-sig) | §3.5 (both ML-KEM + ML-DSA) | §2 IKR           |
| --------- | ----------------------- | --------------------- | --------------------------- | ---------------- |
| message_1 | ~37 B                   | ~37 B                 | ~806 B                      | ~1577 B          |
| message_2 | **45 B** (measured)     | **102 B** (measured)  | ~3220 B                     | ~815 B           |
| message_3 | **19 B** (measured)     | **77 B** (measured)   | ~3210 B                     | ~2440 B          |
| message_4 | ~11 B (optional)        | ~11 B (optional)      | ~790 B (mandatory)          | ~11 B (optional) |
| **total** | **~112 B**              | **~227 B**            | **~8.0 KB**                 | **~4.8 KB**      |

Roughly a **70× increase** over stat-stat, or **35×** over sig-sig — the latter is the fairer
comparison for §3.2–3.5, since it is ECDSA-vs-ML-DSA rather than static-DH-vs-signature. Now
that methods 0–2 work (§4), that column is a real baseline the prototype can be diffed
against rather than a paper estimate.
