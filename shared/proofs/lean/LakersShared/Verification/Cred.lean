module
public import Aeneas
public import CoreModels
public import LakersShared.Extraction.Types
public import LakersShared.Extraction.Funs
public import LakersShared.Extraction.Specs
public import LakersShared.Verification.Ead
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

-- START(SPECS TO HELP PROVE)

@[spec]
theorem cbor_decoder.CBORDecoder.u8.pos_triple (self : cbor_decoder.CBORDecoder)
    (h : self.pos.val ≤ self.buf.val.length) :
    ⦃ ⌜ True ⌝ ⦄ cbor_decoder.CBORDecoder.u8 self
    ⦃ ⇓ res => ⌜ res.2.pos.val ≤ res.2.buf.val.length ⌝ ⦄ := by
  have hs := cbor_decoder.CBORDecoder.u8.spec.proof self
  unfold cbor_decoder.CBORDecoder.u8.spec cbor_decoder.CBORDecoder.u8.pre at hs
  simp only [cbor_decoder.CBORDecoder.u8.post_eq, cbor_decoder.CBORDecoder.invariant.holds_iff] at hs
  exact hs h

@[spec]
theorem cbor_decoder.CBORDecoder.i8.pos_triple (self : cbor_decoder.CBORDecoder)
    (h : self.pos.val ≤ self.buf.val.length) :
    ⦃ ⌜ True ⌝ ⦄ cbor_decoder.CBORDecoder.i8 self
    ⦃ ⇓ res => ⌜ res.2.pos.val ≤ res.2.buf.val.length ⌝ ⦄ := by
  have hs := cbor_decoder.CBORDecoder.i8.spec.proof self
  unfold cbor_decoder.CBORDecoder.i8.spec cbor_decoder.CBORDecoder.i8.pre at hs
  simp only [cbor_decoder.CBORDecoder.i8.post_eq, cbor_decoder.CBORDecoder.invariant.holds_iff] at hs
  exact hs h

@[spec]
theorem cbor_decoder.CBORDecoder.str.pos_triple (self : cbor_decoder.CBORDecoder)
    (h : self.pos.val ≤ self.buf.val.length) :
    ⦃ ⌜ True ⌝ ⦄ cbor_decoder.CBORDecoder.str self
    ⦃ ⇓ res => ⌜ res.2.pos.val ≤ res.2.buf.val.length ⌝ ⦄ := by
  have hs := cbor_decoder.CBORDecoder.str.spec.proof self
  unfold cbor_decoder.CBORDecoder.str.spec cbor_decoder.CBORDecoder.str.pre at hs
  simp only [cbor_decoder.CBORDecoder.str.post_eq, cbor_decoder.CBORDecoder.invariant.holds_iff] at hs
  exact hs h

@[spec]
theorem cbor_decoder.CBORDecoder.map.pos_triple (self : cbor_decoder.CBORDecoder)
    (h : self.pos.val ≤ self.buf.val.length) :
    ⦃ ⌜ True ⌝ ⦄ cbor_decoder.CBORDecoder.map self
    ⦃ ⇓ res => ⌜ res.2.pos.val ≤ res.2.buf.val.length ⌝ ⦄ := by
  have hs := cbor_decoder.CBORDecoder.map.spec.proof self
  unfold cbor_decoder.CBORDecoder.map.spec cbor_decoder.CBORDecoder.map.pre at hs
  simp only [cbor_decoder.CBORDecoder.map.post_eq, cbor_decoder.CBORDecoder.invariant.holds_iff] at hs
  exact hs h

@[spec]
theorem core.Slice.Insts.CoreCmpPartialEqArray.eq_loop.triple {N : Std.Usize}
    (s : Slice Std.U8) (a : Array Std.U8 N) (k : Std.Usize) (r : Bool)
    (hk : k.val ≤ N.val) (hs : s.val.length = N.val) :
    ⦃ ⌜ True ⌝ ⦄
    core.Slice.Insts.CoreCmpPartialEqArray.eq_loop core.U8.Insts.CoreCmpPartialEqU8
      { start := k, «end» := N } s a r
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold core.Slice.Insts.CoreCmpPartialEqArray.eq_loop
  apply loop_spec
    (inv := fun (p : core.ops.range.Range Std.Usize × Bool) =>
      p.1.«end» = N ∧ p.1.start.val ≤ N.val)
    (rel := (· < ·)) (termination := fun p => N.val - p.1.start.val)
    (hwf := wellFounded_lt)
  · exact ⟨rfl, hk⟩
  · intro x hx
    obtain ⟨⟨i, e⟩, b⟩ := x
    obtain ⟨he, hi⟩ := hx
    simp only at he hi
    subst he
    unfold core.Slice.Insts.CoreCmpPartialEqArray.eq_loop.body
    hax_mvcgen [rust_primitives.slice.slice_index, rust_primitives.slice.array_index,
      core.U8.Insts.CoreCmpPartialEqU8]
    all_goals grind [Array.to_slice]

@[spec]
theorem core.Slice.Insts.CoreCmpPartialEqArray.eq.triple {N : Std.Usize}
    (s : Slice Std.U8) (a : Array Std.U8 N) :
    ⦃ ⌜ True ⌝ ⦄
    core.Slice.Insts.CoreCmpPartialEqArray.eq core.U8.Insts.CoreCmpPartialEqU8 s a
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold core.Slice.Insts.CoreCmpPartialEqArray.eq
  hax_mvcgen [rust_primitives.slice.slice_length]
  all_goals grind

@[spec]
theorem core.Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError.try_from.triple
    (N : Std.Usize) (x : Slice Std.U8) :
    ⦃ ⌜ True ⌝ ⦄
    core.Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError.try_from N
      core.U8.Insts.CoreMarkerCopy x
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold core.Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError.try_from
  hax_mvcgen [rust_primitives.slice.slice_length]
  first
    | grind
    | (rename_i hlen k hk
       simp only [core.convert.TryFromArrayShared0SliceTryFromSliceError.try_from.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut,
         rust_primitives.slice.slice_index]
       have hlt : k < x.val.length := by scalar_tac
       have hm : k < 2 ^ System.Platform.numBits := by scalar_tac
       simp [Slice.index_usize, UScalar.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, hlt,
         WP.wp, PredTrans.apply])

-- END(SPECS TO HELP PROVE)

theorem cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from.spec.proof (value : Std.U8) :
  cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from.spec value
  := by
  unfold cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from.spec
    cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from
  hax_mvcgen

theorem cred.IdCred.invariant.spec.proof (self : cred.IdCred) :
  cred.IdCred.invariant.spec self
  := by
  unfold cred.IdCred.invariant.spec cred.IdCred.invariant
  hax_mvcgen [buffer.LakeBuffer.invariant]

theorem cred.IdCred.new.spec.proof : cred.IdCred.new.spec := by
  unfold cred.IdCred.new.spec cred.IdCred.new
  hax_mvcgen [cred.IdCred.invariant, buffer.LakeBuffer.invariant, buffer.LakeBuffer.new]

theorem cred.IdCred.bstr_representable_as_int.spec.proof (value : Std.U8) :
  cred.IdCred.bstr_representable_as_int.spec value
  := by
  unfold cred.IdCred.bstr_representable_as_int.spec cred.IdCred.bstr_representable_as_int
  hax_mvcgen [core.ops.range.RangeInclusive.new, core.ops.range.RangeInclusive.contains,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound,
    core.ops.range.after_start, core.ops.range.before_end, core.ops.range.bound_le,
    core.U8.Insts.CoreCmpPartialOrdU8, core.mkUPartialOrd]

theorem cred.Credential.invariant.spec.proof (self : cred.Credential) :
  cred.Credential.invariant.spec self
  := by
  unfold cred.Credential.invariant.spec cred.Credential.invariant
  hax_mvcgen [buffer.LakeBuffer.invariant, psk.BufferPsk.invariant]

theorem cred.IdCred.from_full_value.spec.proof (value : Slice Std.U8) :
  cred.IdCred.from_full_value.spec value
  := by
  unfold cred.IdCred.from_full_value.spec cred.IdCred.from_full_value
  hax_mvcgen [cred.IdCred.from_full_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, psk.BufferPsk.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX]
  grind [Array.to_slice]

theorem cred.IdCred.as_full_value.spec.proof (self : cred.IdCred) :
  cred.IdCred.as_full_value.spec self
  := by
  unfold cred.IdCred.as_full_value.spec cred.IdCred.as_full_value
  intro hpre
  hax_mvcgen [buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, psk.BufferPsk.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX]
  grind [Array.to_slice]

theorem cred.IdCred.as_encoded_value.spec.proof (self : cred.IdCred) :
  cred.IdCred.as_encoded_value.spec self
  := by
  unfold cred.IdCred.as_encoded_value.spec cred.IdCred.as_encoded_value
  intro hpre
  hax_mvcgen [buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, psk.BufferPsk.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX]
  all_goals grind [Array.to_slice]

theorem cred.IdCred.item_type.spec.proof (self : cred.IdCred) :
  cred.IdCred.item_type.spec self
  := by
  unfold cred.IdCred.item_type.spec cred.IdCred.item_type
  intro hpre
  hax_mvcgen [buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, psk.BufferPsk.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX]
  all_goals grind [Array.to_slice]

theorem cred.Credential.new_ccs.spec.proof
  (bytes : buffer.LakeBuffer 192#usize) (public_key : Array Std.U8 32#usize) :
  cred.Credential.new_ccs.spec bytes public_key
  := by
  unfold cred.Credential.new_ccs.spec cred.Credential.new_ccs
  intro hpre
  hax_mvcgen [buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, psk.BufferPsk.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX]

theorem cred.Credential.new_ccs_symmetric.spec.proof
  (bytes : buffer.LakeBuffer 192#usize) (symmetric_key : psk.BufferPsk) :
  cred.Credential.new_ccs_symmetric.spec bytes symmetric_key
  := by
  unfold cred.Credential.new_ccs_symmetric.spec cred.Credential.new_ccs_symmetric
  intro hpre
  hax_mvcgen [buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, psk.BufferPsk.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX]

theorem cred.Credential.with_kid.spec.proof (self : cred.Credential)
  (kid : buffer.LakeBuffer 16#usize) : cred.Credential.with_kid.spec self kid
  := by
  unfold cred.Credential.with_kid.spec cred.Credential.with_kid
  intro hpre
  hax_mvcgen [buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, psk.BufferPsk.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX]
  all_goals grind

theorem cred.Credential.public_key.spec.proof (self : cred.Credential) :
  cred.Credential.public_key.spec self
  := by
  unfold cred.Credential.public_key.spec cred.Credential.public_key
  hax_mvcgen [buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, psk.BufferPsk.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX]

theorem cred.Credential.by_value.spec.proof (self : cred.Credential) :
  cred.Credential.by_value.spec self
  := by
  unfold cred.Credential.by_value.spec cred.Credential.by_value
  intro hpre
  hax_mvcgen [cred.Credential.by_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once, cred.Credential.by_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, psk.BufferPsk.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX]
  all_goals grind [Array.to_slice]

theorem cred.Credential.by_kid.spec.proof (self : cred.Credential) :
  cred.Credential.by_kid.spec self
  := by
  unfold cred.Credential.by_kid.spec cred.Credential.by_kid
  intro hpre
  hax_mvcgen [cred.Credential.by_kid.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, psk.BufferPsk.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX]
  all_goals grind [Array.to_slice]

theorem cred.IdCred.from_encoded_value.spec.proof (value : Slice Std.U8) :
  cred.IdCred.from_encoded_value.spec value
  := by
  unfold cred.IdCred.from_encoded_value.spec cred.IdCred.from_encoded_value
  hax_mvcgen [cred.IdCred.bstr_representable_as_int, core.ops.range.RangeInclusive.new, core.ops.range.RangeInclusive.contains,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound,
    core.ops.range.after_start, core.ops.range.before_end, core.ops.range.bound_le,
    core.U8.Insts.CoreCmpPartialOrdU8, core.mkUPartialOrd,
    buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, psk.BufferPsk.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX,
    cred.Credential.by_kid.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_and_dress_naked_cosekey.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_ccs.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_3.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    psk.BufferPsk.new_from_slice, consts.MIN_PSK_LEN, core.Usize.Insts.CoreConvertFromU8.from,
    core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    error.LAKEError.Insts.CoreConvertFromCBORError.from]
  all_goals first
    | grind [Array.to_slice]
    | scalar_tac

def cred.kidOk (kid : core.option.Option (buffer.LakeBuffer 16#usize)) : Prop :=
  ∀ b, kid = core.option.Option.Some b → b.length.val ≤ 16

@[grind =]
theorem cred.kidOk_some (b : buffer.LakeBuffer 16#usize) :
    cred.kidOk (core.option.Option.Some b) ↔ b.length.val ≤ 16 := by
  simp [cred.kidOk]

theorem buffer.LakeBuffer.new_from_slice.len_triple (N : Std.Usize) (s : Slice Std.U8) :
    ⦃ ⌜ True ⌝ ⦄ buffer.LakeBuffer.new_from_slice N s
    ⦃ ⇓ r => ⌜ ∀ b, r = core.result.Result.Ok b → b.length.val ≤ N.val ⌝ ⦄ := by
  unfold buffer.LakeBuffer.new_from_slice
  hax_mvcgen [buffer.LakeBuffer.fill_with_slice,
    core.slice.Slice.len, buffer.LakeBuffer.new, core.array.Array.as_mut_slice,
    buffer.copy_into_longer, core.result.Result.is_ok]
  all_goals grind

def cred.pskOk (k : core.option.Option psk.BufferPsk) : Prop :=
  ∀ p, k = core.option.Option.Some p → p.inner.length.val ≤ 32

@[grind =]
theorem cred.pskOk_some (p : psk.BufferPsk) :
    cred.pskOk (core.option.Option.Some p) ↔ p.inner.length.val ≤ 32 := by
  simp [cred.pskOk]

def cred.keyOk (k : cred.CredentialKey) : Prop :=
  ∀ p, k = cred.CredentialKey.Symmetric p → p.inner.length.val ≤ 32

@[grind =]
theorem cred.keyOk_symmetric (p : psk.BufferPsk) :
    cred.keyOk (cred.CredentialKey.Symmetric p) ↔ p.inner.length.val ≤ 32 := by
  simp [cred.keyOk]

@[grind .]
theorem cred.keyOk_ec2 (k : Std.Array Std.U8 32#usize) :
    cred.keyOk (cred.CredentialKey.EC2Compact k) := by
  simp [cred.keyOk]

/-- What `parse_cosekey` has read so far is valid. -/
def cred.cosekeyOk (x : core.option.Option cred.CredentialKey)
    (kid : core.option.Option (buffer.LakeBuffer 16#usize))
    (k : core.option.Option psk.BufferPsk) : Prop :=
  (∀ y, x = core.option.Option.Some y → cred.keyOk y) ∧ cred.kidOk kid ∧ cred.pskOk k

def cred.xKidOk (x_kid : core.option.Option (cred.CredentialKey ×
    core.option.Option (buffer.LakeBuffer 16#usize))) : Prop :=
  ∀ p, x_kid = core.option.Option.Some p → cred.keyOk p.1 ∧ cred.kidOk p.2

def cred.Credential.valid (c : cred.Credential) : Prop :=
  c.bytes.length.val ≤ 192 ∧ cred.kidOk c.kid ∧ cred.keyOk c.key

theorem cred.Credential.invariant.iff_triple (c : cred.Credential) :
    ⦃ ⌜ True ⌝ ⦄ cred.Credential.invariant c
    ⦃ ⇓ r => ⌜ r = true ↔ cred.Credential.valid c ⌝ ⦄ := by
  rcases c with ⟨b, _ | key, _ | kid, ty⟩
  all_goals hax_mvcgen [cred.Credential.invariant, psk.BufferPsk.invariant,
    buffer.LakeBuffer.invariant]
  all_goals grind [cred.Credential.valid, cred.kidOk]

@[spec]
theorem cred.Credential.parse_cosekey_entry.pos_triple (decoder : cbor_decoder.CBORDecoder)
    (x : core.option.Option cred.CredentialKey)
    (kid : core.option.Option (buffer.LakeBuffer 16#usize))
    (kty : core.option.Option Std.U8) (k : core.option.Option psk.BufferPsk)
    (h : decoder.pos.val ≤ decoder.buf.val.length) :
    ⦃ ⌜ True ⌝ ⦄ cred.Credential.parse_cosekey_entry decoder x kid kty k
    ⦃ ⇓ res => ⌜ res.2.1.pos.val ≤ res.2.1.buf.val.length ∧
      (cred.cosekeyOk x kid k → cred.cosekeyOk res.2.2.1 res.2.2.2.1 res.2.2.2.2.2) ⌝ ⦄ := by
  unfold cred.Credential.parse_cosekey_entry
  hax_mvcgen [-buffer.LakeBuffer.new_from_slice.triple,
    buffer.LakeBuffer.new_from_slice.len_triple, buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, psk.BufferPsk.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX,
    cred.Credential.by_kid.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_and_dress_naked_cosekey.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_ccs.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_3.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    psk.BufferPsk.new_from_slice, consts.MIN_PSK_LEN, core.Usize.Insts.CoreConvertFromU8.from,
    core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    error.LAKEError.Insts.CoreConvertFromCBORError.from]
  all_goals first
    | grind [Array.to_slice, cred.kidOk, cred.pskOk, cred.cosekeyOk]
    | (refine ⟨by grind, fun hok => ?_⟩
       obtain ⟨hx, hkid, hk⟩ := hok
       refine ⟨?_, ?_, ?_⟩
       all_goals grind [cred.kidOk, cred.pskOk])

theorem cred.Credential.parse_cosekey_entry.spec.proof (decoder : cbor_decoder.CBORDecoder)
  (x : core.option.Option cred.CredentialKey)
  (kid : core.option.Option (buffer.LakeBuffer 16#usize))
  (kty : core.option.Option Std.U8) (k : core.option.Option psk.BufferPsk) :
  cred.Credential.parse_cosekey_entry.spec decoder x kid kty k
  := by
  unfold cred.Credential.parse_cosekey_entry.spec cred.Credential.parse_cosekey_entry.pre
  intro hpre
  simp only [cbor_decoder.CBORDecoder.invariant.holds_iff] at hpre
  have hl := cred.Credential.parse_cosekey_entry.pos_triple decoder x kid kty k hpre
  obtain ⟨r, hr⟩ := Hax.triple_noThrow_exists_ok hl
  have hrv := Hax.triple_noThrow_elim hl hr
  clear hl hpre
  rw [hr]
  hax_mvcgen [cred.Credential.parse_cosekey_entry.post, cbor_decoder.CBORDecoder.invariant,
    core.slice.Slice.len]
  grind

@[spec]
theorem cred.Credential.parse_cosekey_loop.pos_triple (k0 e : Std.Usize)
    (decoder : cbor_decoder.CBORDecoder)
    (x : core.option.Option cred.CredentialKey)
    (kid : core.option.Option (buffer.LakeBuffer 16#usize))
    (kty : core.option.Option Std.U8) (k : core.option.Option psk.BufferPsk)
    (result : core.result.Result Unit error.LAKEError)
    (hk : k0.val ≤ e.val) (h : decoder.pos.val ≤ decoder.buf.val.length)
    (hkid : cred.cosekeyOk x kid k) :
    ⦃ ⌜ True ⌝ ⦄
    cred.Credential.parse_cosekey_loop { start := k0, «end» := e } decoder x kid kty k result
    ⦃ ⇓ res => ⌜ res.2.1.val ≤ res.1.val.length ∧
      cred.cosekeyOk res.2.2.1 res.2.2.2.1 res.2.2.2.2.2.1 ⌝ ⦄ := by
  unfold cred.Credential.parse_cosekey_loop
  apply loop_spec
    (inv := fun (p : core.ops.range.Range Std.Usize × cbor_decoder.CBORDecoder ×
        core.option.Option cred.CredentialKey × core.option.Option (buffer.LakeBuffer 16#usize) ×
        core.option.Option Std.U8 × core.option.Option psk.BufferPsk ×
        core.result.Result Unit error.LAKEError) =>
      p.1.«end» = e ∧ p.1.start.val ≤ e.val ∧ p.2.1.pos.val ≤ p.2.1.buf.val.length ∧
        cred.cosekeyOk p.2.2.1 p.2.2.2.1 p.2.2.2.2.2.1)
    (rel := (· < ·)) (termination := fun p => e.val - p.1.start.val)
    (hwf := wellFounded_lt)
  · exact ⟨rfl, hk, h, hkid⟩
  · intro p hp
    obtain ⟨⟨i, e'⟩, d, x1, kid1, kty1, k1, r1⟩ := p
    obtain ⟨he, hi, hd, hki⟩ := hp
    simp only at he hi hd hki
    subst he
    unfold cred.Credential.parse_cosekey_loop.body
    hax_mvcgen [core.result.Result.is_ok]
    all_goals grind

@[spec]
theorem cred.Credential.parse_cosekey.pos_triple (decoder : cbor_decoder.CBORDecoder)
    (h : decoder.pos.val ≤ decoder.buf.val.length) :
    ⦃ ⌜ True ⌝ ⦄ cred.Credential.parse_cosekey decoder
    ⦃ ⇓ res => ⌜ res.2.pos.val ≤ res.2.buf.val.length ∧
      ∀ p, res.1 = core.result.Result.Ok p → cred.keyOk p.1 ∧ cred.kidOk p.2 ⌝ ⦄ := by
  unfold cred.Credential.parse_cosekey
  hax_mvcgen [buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, psk.BufferPsk.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX,
    cred.Credential.by_kid.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_and_dress_naked_cosekey.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_ccs.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_3.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    psk.BufferPsk.new_from_slice, consts.MIN_PSK_LEN, core.Usize.Insts.CoreConvertFromU8.from,
    core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    error.LAKEError.Insts.CoreConvertFromCBORError.from]
  all_goals grind [cred.kidOk, cred.pskOk, cred.cosekeyOk]

theorem cred.Credential.parse_cosekey.spec.proof (decoder : cbor_decoder.CBORDecoder) :
  cred.Credential.parse_cosekey.spec decoder
  := by
  unfold cred.Credential.parse_cosekey.spec cred.Credential.parse_cosekey.pre
  intro hpre
  simp only [cbor_decoder.CBORDecoder.invariant.holds_iff] at hpre
  have hl := cred.Credential.parse_cosekey.pos_triple decoder hpre
  obtain ⟨r, hr⟩ := Hax.triple_noThrow_exists_ok hl
  have hrv := Hax.triple_noThrow_elim hl hr
  clear hl hpre
  rw [hr]
  hax_mvcgen [cred.Credential.parse_cosekey.post, cbor_decoder.CBORDecoder.invariant,
    core.slice.Slice.len]
  grind

@[spec]
theorem cred.Credential.parse_ccs_entry.pos_triple (decoder : cbor_decoder.CBORDecoder)
    (x_kid : core.option.Option (cred.CredentialKey × core.option.Option (buffer.LakeBuffer 16#usize)))
    (h : decoder.pos.val ≤ decoder.buf.val.length) :
    ⦃ ⌜ True ⌝ ⦄ cred.Credential.parse_ccs_entry decoder x_kid
    ⦃ ⇓ res => ⌜ res.2.1.pos.val ≤ res.2.1.buf.val.length ∧
      (cred.xKidOk x_kid → cred.xKidOk res.2.2) ⌝ ⦄ := by
  unfold cred.Credential.parse_ccs_entry
  hax_mvcgen [buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, psk.BufferPsk.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX,
    cred.Credential.by_kid.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_and_dress_naked_cosekey.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_ccs.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_3.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    psk.BufferPsk.new_from_slice, consts.MIN_PSK_LEN, core.Usize.Insts.CoreConvertFromU8.from,
    core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    error.LAKEError.Insts.CoreConvertFromCBORError.from]
  all_goals grind [cred.xKidOk]

theorem cred.Credential.parse_ccs_entry.spec.proof
  (decoder : cbor_decoder.CBORDecoder)
  (x_kid : core.option.Option (cred.CredentialKey × (core.option.Option
  (buffer.LakeBuffer 16#usize)))) :
  cred.Credential.parse_ccs_entry.spec decoder x_kid
  := by
  unfold cred.Credential.parse_ccs_entry.spec cred.Credential.parse_ccs_entry.pre
  intro hpre
  simp only [cbor_decoder.CBORDecoder.invariant.holds_iff] at hpre
  have hl := cred.Credential.parse_ccs_entry.pos_triple decoder x_kid hpre
  obtain ⟨r, hr⟩ := Hax.triple_noThrow_exists_ok hl
  have hrv := Hax.triple_noThrow_elim hl hr
  clear hl hpre
  rw [hr]
  hax_mvcgen [cred.Credential.parse_ccs_entry.post, cbor_decoder.CBORDecoder.invariant,
    core.slice.Slice.len]
  grind

@[spec]
theorem cred.Credential.parse_ccs_loop.pos_triple (k0 e : Std.Usize)
    (decoder : cbor_decoder.CBORDecoder) (x_kid : core.option.Option (cred.CredentialKey × core.option.Option (buffer.LakeBuffer 16#usize)))
    (result : core.result.Result Unit error.LAKEError)
    (hk : k0.val ≤ e.val) (h : decoder.pos.val ≤ decoder.buf.val.length)
    (hx : cred.xKidOk x_kid) :
    ⦃ ⌜ True ⌝ ⦄
    cred.Credential.parse_ccs_loop { start := k0, «end» := e } decoder x_kid result
    ⦃ ⇓ res => ⌜ res.2.1.val ≤ res.1.val.length ∧ cred.xKidOk res.2.2.1 ⌝ ⦄ := by
  unfold cred.Credential.parse_ccs_loop
  apply loop_spec
    (inv := fun (p : core.ops.range.Range Std.Usize × cbor_decoder.CBORDecoder ×
        core.option.Option (cred.CredentialKey × core.option.Option (buffer.LakeBuffer 16#usize)) × core.result.Result Unit error.LAKEError) =>
      p.1.«end» = e ∧ p.1.start.val ≤ e.val ∧ p.2.1.pos.val ≤ p.2.1.buf.val.length ∧
        cred.xKidOk p.2.2.1)
    (rel := (· < ·)) (termination := fun p => e.val - p.1.start.val)
    (hwf := wellFounded_lt)
  · exact ⟨rfl, hk, h, hx⟩
  · intro p hp
    obtain ⟨⟨i, e'⟩, d, xk, r1⟩ := p
    obtain ⟨he, hi, hd, hki⟩ := hp
    simp only at he hi hd hki
    subst he
    unfold cred.Credential.parse_ccs_loop.body
    hax_mvcgen [core.result.Result.is_ok]
    all_goals grind

theorem cred.Credential.parse_ccs.spec.proof (value : Slice Std.U8) :
  cred.Credential.parse_ccs.spec value
  := by
  unfold cred.Credential.parse_ccs.spec cred.Credential.parse_ccs
  hax_mvcgen [cbor_decoder.CBORDecoder.new, cbor_decoder.CBORDecoder.finished, buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, psk.BufferPsk.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX,
    cred.Credential.by_kid.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_and_dress_naked_cosekey.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_ccs.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_3.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    psk.BufferPsk.new_from_slice, consts.MIN_PSK_LEN, core.Usize.Insts.CoreConvertFromU8.from,
    core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    error.LAKEError.Insts.CoreConvertFromCBORError.from]
  all_goals grind [cred.xKidOk, cred.kidOk, cred.Credential.valid]

@[spec]
theorem cred.Credential.parse_ccs.triple (value : Slice Std.U8) :
    ⦃ ⌜ True ⌝ ⦄ cred.Credential.parse_ccs value
    ⦃ ⇓ r => ⌜ ∀ c, r = core.result.Result.Ok c → cred.Credential.valid c ⌝ ⦄ :=
  Triple.of_entails_right _ (cred.Credential.parse_ccs.spec.proof value) (by
    simp only [cred.Credential.parse_ccs.post]
    simp
    intro r hr c hc
    subst hc
    hax_mvcgen [cred.Credential.invariant.iff_triple] at hr
    grind)

theorem cred.Credential.parse_ccs_symmetric.spec.proof (value : Slice Std.U8) :
  cred.Credential.parse_ccs_symmetric.spec value
  := by
  unfold cred.Credential.parse_ccs_symmetric.spec cred.Credential.parse_ccs_symmetric
  hax_mvcgen [buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, psk.BufferPsk.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX,
    cred.Credential.by_kid.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_and_dress_naked_cosekey.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_ccs.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_3.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    psk.BufferPsk.new_from_slice, consts.MIN_PSK_LEN, core.Usize.Insts.CoreConvertFromU8.from,
    core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    error.LAKEError.Insts.CoreConvertFromCBORError.from]
  all_goals grind [cred.Credential.valid, cred.kidOk]

theorem cred.IdCred.reference_only.spec.proof (self : cred.IdCred) :
  cred.IdCred.reference_only.spec self
  := by
  unfold cred.IdCred.reference_only.spec cred.IdCred.reference_only
  intro hpre
  hax_mvcgen [buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, psk.BufferPsk.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX,
    cred.Credential.by_kid.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_and_dress_naked_cosekey.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_ccs.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_3.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    psk.BufferPsk.new_from_slice, consts.MIN_PSK_LEN, core.Usize.Insts.CoreConvertFromU8.from,
    core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    error.LAKEError.Insts.CoreConvertFromCBORError.from, cred.IdCred.item_type, core.result.Result.Insts.CoreCmpPartialEqResult.eq,
    cred.IdCredType.Insts.CoreCmpPartialEqIdCredType.eq, error.LAKEError.Insts.CoreCmpPartialEqLAKEError.eq]
  all_goals grind

theorem cred.IdCred.get_ccs.spec.proof (self : cred.IdCred) :
  cred.IdCred.get_ccs.spec self
  := by
  unfold cred.IdCred.get_ccs.spec cred.IdCred.get_ccs
  intro hpre
  hax_mvcgen [buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, psk.BufferPsk.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX,
    cred.Credential.by_kid.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_and_dress_naked_cosekey.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_ccs.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_3.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    psk.BufferPsk.new_from_slice, consts.MIN_PSK_LEN, core.Usize.Insts.CoreConvertFromU8.from,
    core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    error.LAKEError.Insts.CoreConvertFromCBORError.from, cred.IdCred.item_type, core.result.Result.Insts.CoreCmpPartialEqResult.eq,
    cred.IdCredType.Insts.CoreCmpPartialEqIdCredType.eq, error.LAKEError.Insts.CoreCmpPartialEqLAKEError.eq]
  all_goals grind [Array.to_slice, cred.Credential.valid, cred.kidOk]

theorem cred.Credential.parse_and_dress_naked_cosekey.spec.proof (cosekey : Slice Std.U8) :
  cred.Credential.parse_and_dress_naked_cosekey.spec cosekey
  := by
  unfold cred.Credential.parse_and_dress_naked_cosekey.spec
    cred.Credential.parse_and_dress_naked_cosekey
  hax_mvcgen [cbor_decoder.CBORDecoder.new, cbor_decoder.CBORDecoder.finished, buffer.LakeBuffer.invariant, buffer.LakeBuffer.len, cred.IdCred.invariant,
    cred.Credential.invariant, psk.BufferPsk.invariant, core.slice.Slice.len, core.array.Array.as_slice,
    buffer.LakeBuffer.as_slice, core.Array.Insts.CoreOpsIndexIndex.index,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    buffer.LakeBuffer.Insts.CoreOpsIndexIndexUsizeU8.index,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch.eq_def,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from, core.result.Result.map_err,
    buffer.LakeBuffer.new_from_slice, buffer.LakeBuffer.fill_with_slice, buffer.LakeBuffer.new,
    core.array.Array.as_mut_slice, buffer.copy_into_longer, core.result.Result.is_ok,
    buffer.LakeBuffer.extend_from_slice.len_triple, buffer.LakeBuffer.push.len_triple,
    cred.IdCred.new, cred.IdCredType.Insts.CoreConvertTryFromU8LAKEError.try_from,
    core.option.Option.as_ref, consts.KID_LABEL, consts.KCCS_LABEL, consts.CBOR_MAJOR_MAP,
    consts.CBOR_MAJOR_BYTE_STRING, core.result.Result.unwrap, core.result.Result.expect, core.num.Usize.MAX,
    cred.Credential.by_kid.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.by_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_and_dress_naked_cosekey.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_ccs.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorLAKEError.call_once,
    cred.Credential.parse_cosekey_entry.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_1.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_2.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure_3.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    cred.IdCred.from_encoded_value.closure.Insts.CoreOpsFunctionFnOnceTupleLakeBufferErrorLAKEError.call_once,
    psk.BufferPsk.new_from_slice, consts.MIN_PSK_LEN, core.Usize.Insts.CoreConvertFromU8.from,
    core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    error.LAKEError.Insts.CoreConvertFromCBORError.from]
  all_goals grind

end lakers_shared
