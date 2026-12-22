module
public import Aeneas
public import CoreModels
public import LakersShared.Extraction.Types
public import LakersShared.Extraction.Funs
public import LakersShared.Extraction.Specs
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

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048

/- You can remove the following line by using the CLI option `-all-computable`: -/
noncomputable section

namespace lakers_shared

theorem crypto.model.tag_len_eq : consts.AES_CCM_TAG_LEN.val = crypto.model.tag_len := by
  simp [consts.AES_CCM_TAG_LEN]

theorem crypto.model.hkdf_max_len_eq :
    255 * consts.SHA256_DIGEST_LEN.val = crypto.model.hkdf_max_len := by
  simp [consts.SHA256_DIGEST_LEN]

theorem crypto.model.max_ad_len_eq :
    ⦃ ⌜ True ⌝ ⦄ consts.MAX_BUFFER_LEN ⦃ ⇓ n => ⌜ n.val = crypto.model.max_ad_len ⌝ ⦄ := by
  unfold consts.MAX_BUFFER_LEN
  hax_mvcgen
  scalar_tac

theorem crypto.model.max_text_len_eq :
    ⦃ ⌜ True ⌝ ⦄ consts.MAX_MESSAGE_SIZE_LEN ⦃ ⇓ n => ⌜ n.val = crypto.model.max_text_len ⌝ ⦄ := by
  unfold consts.MAX_MESSAGE_SIZE_LEN
  hax_mvcgen
  scalar_tac

@[spec]
theorem crypto.cal.sha256_digest.triple {C K : Type} (inst : crypto.cal.Cal C K) (c : C)
    (m : Slice Std.U8) :
    ⦃ ⌜ True ⌝ ⦄ crypto.cal.sha256_digest inst c m
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold crypto.cal.sha256_digest
  hax_mvcgen

@[spec]
theorem crypto.cal.sha256_absorb.triple {C K : Type} (inst : crypto.cal.Cal C K) (c : C)
    (data : Slice Std.U8) :
    ⦃ ⌜ True ⌝ ⦄ crypto.cal.sha256_absorb inst c data
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold crypto.cal.sha256_absorb
  hax_mvcgen

@[spec]
theorem crypto.cal.sha256_squeeze.triple {C K : Type} (inst : crypto.cal.Cal C K) (c : C) :
    ⦃ ⌜ True ⌝ ⦄ crypto.cal.sha256_squeeze inst c
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold crypto.cal.sha256_squeeze
  hax_mvcgen

@[spec]
theorem crypto.cal.hkdf_extract.triple {C K : Type} (inst : crypto.cal.Cal C K) (c : C)
    (salt : Array Std.U8 32#usize) (ikm : Slice Std.U8) :
    ⦃ ⌜ True ⌝ ⦄ crypto.cal.hkdf_extract inst c salt ikm
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold crypto.cal.hkdf_extract
  hax_mvcgen

@[spec]
theorem crypto.cal.hkdf_expand.triple {C K : Type} (inst : crypto.cal.Cal C K) (c : C)
    (prk : Array Std.U8 32#usize) (info result : Slice Std.U8)
    (h : result.val.length ≤ crypto.model.hkdf_max_len) :
    ⦃ ⌜ True ⌝ ⦄ crypto.cal.hkdf_expand inst c prk info result
    ⦃ ⇓ r => ⌜ r.2.val.length = result.val.length ⌝ ⦄ := by
  unfold crypto.cal.hkdf_expand
  rw [ite_eq_left h]
  hax_mvcgen
  exact (crypto.model.hkdf_expand c prk info result).property

@[spec]
theorem crypto.cal.aes_ccm_encrypt.triple {C K : Type} (inst : crypto.cal.Cal C K) (c : C)
    (N : Std.Usize) (key : Array Std.U8 16#usize) (iv : Array Std.U8 13#usize)
    (ad plaintext : Slice Std.U8) (had : ad.val.length ≤ crypto.model.max_ad_len)
    (h : plaintext.val.length ≤ crypto.model.max_text_len) :
    ⦃ ⌜ True ⌝ ⦄ crypto.cal.aes_ccm_encrypt N inst c key iv ad plaintext
    ⦃ ⇓ r => ⌜ ∀ b, r.1 = core.result.Result.Ok b → b.length.val ≤ N.val ∧
      b.length.val = plaintext.val.length + crypto.model.tag_len ⌝ ⦄ := by
  unfold crypto.cal.aes_ccm_encrypt
  rw [ite_eq_left ⟨had, h⟩]
  hax_mvcgen
  rename_i b hb
  exact (crypto.model.aes_ccm_encrypt N c key iv ad plaintext).property b hb

@[spec]
theorem crypto.cal.aes_ccm_decrypt.triple {C K : Type} (inst : crypto.cal.Cal C K) (c : C)
    (N : Std.Usize) (key : Array Std.U8 16#usize) (iv : Array Std.U8 13#usize)
    (ad ciphertext : Slice Std.U8) (had : ad.val.length ≤ crypto.model.max_ad_len)
    (h : ciphertext.val.length ≤ crypto.model.max_text_len) :
    ⦃ ⌜ True ⌝ ⦄ crypto.cal.aes_ccm_decrypt N inst c key iv ad ciphertext
    ⦃ ⇓ r => ⌜ ∀ b, r.1 = core.result.Result.Ok b → b.length.val ≤ N.val ∧
      b.length.val + crypto.model.tag_len = ciphertext.val.length ⌝ ⦄ := by
  unfold crypto.cal.aes_ccm_decrypt
  rw [ite_eq_left ⟨had, h⟩]
  hax_mvcgen
  rename_i b hb
  exact (crypto.model.aes_ccm_decrypt N c key iv ad ciphertext).property b hb

@[spec]
theorem crypto.cal.p256_ecdh.triple {C K : Type} (inst : crypto.cal.Cal C K) (c : C)
    (sk pk : Array Std.U8 32#usize) :
    ⦃ ⌜ True ⌝ ⦄ crypto.cal.p256_ecdh inst c sk pk
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold crypto.cal.p256_ecdh
  hax_mvcgen

@[spec]
theorem crypto.cal.p256_generate_key_pair.triple {C K : Type} (inst : crypto.cal.Cal C K) (c : C) :
    ⦃ ⌜ True ⌝ ⦄ crypto.cal.p256_generate_key_pair inst c
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold crypto.cal.p256_generate_key_pair
  hax_mvcgen

@[spec]
theorem crypto.cal.import_signing_key.triple {C K : Type} (inst : crypto.cal.Cal C K) (c : C)
    (suite : LAKESuite) (key : Slice Std.U8) :
    ⦃ ⌜ True ⌝ ⦄ crypto.cal.import_signing_key inst c suite key
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold crypto.cal.import_signing_key
  hax_mvcgen

@[spec]
theorem crypto.cal.sign.triple {C K : Type} (inst : crypto.cal.Cal C K) (c : C)
    (N : Std.Usize) (key : K) (message : Slice Std.U8) :
    ⦃ ⌜ True ⌝ ⦄ crypto.cal.sign N inst c key message
    ⦃ ⇓ r => ⌜ ∀ b, r.1 = core.result.Result.Ok b → b.length.val ≤ N.val ⌝ ⦄ := by
  unfold crypto.cal.sign
  hax_mvcgen
  rename_i b hb
  exact ((crypto.model.sign N c key message).property b hb).1

@[spec]
theorem crypto.cal.verify_signature.triple {C K : Type} (inst : crypto.cal.Cal C K) (c : C)
    (suite : LAKESuite) (pk message signature : Slice Std.U8) :
    ⦃ ⌜ True ⌝ ⦄ crypto.cal.verify_signature inst c suite pk message signature
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold crypto.cal.verify_signature
  hax_mvcgen

@[spec]
theorem crypto.cal.get_random_byte.triple {R : Type} (inst : crypto.cal.TryCryptoRng R) (r : R) :
    ⦃ ⌜ True ⌝ ⦄ crypto.cal.get_random_byte inst r ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold crypto.cal.get_random_byte
  hax_mvcgen

end lakers_shared
