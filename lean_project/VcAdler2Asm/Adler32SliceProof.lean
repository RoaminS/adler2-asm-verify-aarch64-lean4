module
public import VcAdler2Asm.Full

@[expose] public section
set_option autoImplicit false
namespace VcAdler2Asm

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VDec.IR VDec.Lift VDec.V2 Adler32SliceDecomp

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem lowMask (r : Run) : W r.bs.length &&& 3#64 = W r.t := by
  have := r.short
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change ((W r.bs.length).toNat &&& (2^2 - 1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  simp only [W, Run.t, BitVec.toNat_ofNat]
  omega

theorem frontMask (r : Run) :
    W r.bs.length &&& 0x7ffffffffffffffc#64 = W r.f := by
  have := r.short
  have hd : (r.bs.length &&& 0x7ffffffffffffffc) / 2^2 = r.bs.length / 4 := by
    rw [Nat.and_div_two_pow]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 61) (by omega)
  have hm : (r.bs.length &&& 0x7ffffffffffffffc) % 2^2 = 0 := by
    rw [Nat.and_mod_two_pow]
    exact Nat.and_zero _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (W r.bs.length).toNat = r.bs.length from Nat.mod_eq_of_lt (by omega)]
  change (r.bs.length &&& 0x7ffffffffffffffc) = _
  simp only [W, Run.f, Run.t, BitVec.toNat_ofNat]
  omega

abbrev multiplier : BitVec 64 := 0x2f3754d76c7316df#64

def fullSize (len : BitVec 64) : BitVec 64 :=
  ((((len.zeroExtend 128 * multiplier.zeroExtend 128) >>> 64).truncate 64) >>> 12) * 22208#64

theorem highHalf (n : Nat) (hn : n < 2 ^ 128) :
    ((BitVec.ofNat 128 n >>> 64).truncate 64) = W (n >>> 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem fullSize_eq (r : Run) : fullSize (W r.f) = W r.c := by
  have hb := r.bounds
  have hf : r.f < 2 ^ 64 := by omega
  have he : r.f * 0x2f3754d76c7316df < 2^128 := by omega
  have hi : (r.f * 0x2f3754d76c7316df) >>> 64 < 2^64 := by
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have heq : ((r.f * 0x2f3754d76c7316df) >>> 64) >>> 12 = r.f / 22208 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
    have q := magicQuot r.f hb.2.2.2.2.2.2
    rw [Nat.shiftRight_eq_div_pow, show (2:Nat)^76 = 2^64 * 2^12 by decide] at q
    exact q
  have h1 : (W r.f).zeroExtend 128 = BitVec.ofNat 128 r.f :=
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) hf
  have h2 : multiplier.zeroExtend 128 = BitVec.ofNat 128 0x2f3754d76c7316df := by decide
  unfold fullSize
  rw [h1, h2, ← BitVec.ofNat_mul, highHalf _ he, shrW _ _ hi, heq]
  exact BitVec.ofNat_mul_ofNat _ _

theorem runEntry (r : Run) : r.ok 0 [.i64 r.buf, V r.bs.length] := by
  have hb := r.bounds
  have hd : W r.f - W r.c = W r.d := wSub _ _ (by omega)
  have hsize := fullSize_eq r
  have hf := frontMask r
  have ht := lowMask r
  let sz := fullSize (W r.bs.length &&& 0x7ffffffffffffffc#64)
  have ec : sz = W r.c := by unfold sz; rw [hf, hsize]
  have ed : (W r.bs.length &&& 0x7ffffffffffffffc#64) - sz = W r.d := by rw [hf, ec, hd]
  have flag := moreChunks r.c (by omega)
  rw [← ec] at flag
  unfold Run.ok Run.goal
  ipm enter
  wp_steps
  wp_branch he
  · have hc := of_decide_eq_true (flag.symm.trans he)
    wp_steps
    wp_jump
    ipm exit
    refine jumpTo (outerFull r 0 0 Quad.init ⟨rfl, rfl, by omega⟩ (firstQuad r)) ?_ ?_
    · change [Val.i64 r.buf, V 22208, V 0, V 0, V 0, V 0, V 0, V 0, V 0, V 0,
        V M, V 0, .i64 sz, .i64 negChunk, V 65521,
        .i64 ((W r.bs.length &&& 0x7ffffffffffffffc#64) - sz), .i64 (W r.bs.length &&& 3#64),
        .i64 r.buf, .i64 sz, .i64 (W r.bs.length &&& 0x7ffffffffffffffc#64)] = _
      rw [ed, ht, ec, hf]
      unfold fullArgs
      rw [show r.buf + W 0 = r.buf from BitVec.add_zero _, Nat.sub_zero]
      rfl
    · ipm enter; ipm frame
  · have hc := of_decide_eq_false (flag.symm.trans he)
    have hz : r.c = 0 := by omega
    have hq : AtQuad r r.c 0 Quad.init := by rw [hz]; exact firstQuad r
    wp_steps
    wp_jump
    ipm exit
    refine jumpTo (afterFull r Quad.init hq) ?_ ?_
    · change [Val.i64 ((W r.bs.length &&& 0x7ffffffffffffffc#64) - sz),
        V 0, V 0, V 0, V 0, V 0, V 0, V 0, V 0, V 0, .i64 (W r.bs.length &&& 3#64),
        .i64 r.buf, .i64 sz, .i64 (W r.bs.length &&& 0x7ffffffffffffffc#64)] = _
      rw [ed, ht, ec, hf, hz]
      rfl
    · ipm enter; ipm frame

theorem leafOk : Stmt3_Adler32SliceAArch64Ok := by
  intro onExit pl buf bs
  refine liftFn_abiCallOk_decompiled_noRelocs rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtom
    adler32SliceMachCFG adler32SliceHints adler32SliceIR (sliceCall buf bs)
    (Entails.refl _) adler32Slice_decompiled ?_ (hrel := adler32Slice_relocs_eq)
    (hchkSpec := by dsimp only [sliceCall, CallSpec.fn2]; decide +kernel)
  dsimp only [sliceCall]
  v2_start
  ipm have pure hp from hyp H1
  rcases hp with ⟨ha,hb,hl,_⟩
  subst a0
  subst a1
  ipm exit
  refine Entails.trans ?_ (runEntry ⟨onExit, _, _, buf, bs, hl⟩)
  ipm enter; ipm frame

end VcAdler2Asm
