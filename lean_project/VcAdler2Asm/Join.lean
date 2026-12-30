module
public import VcAdler2Asm.Tail
public import VcAdler2Asm.Quad

@[expose] public section
set_option autoImplicit false
namespace VcAdler2Asm

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VDec.IR VDec.Lift VDec.V2 Adler32SliceDecomp

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def sumA (v : Quad) := v.s.a + v.u.a + (v.q.a + v.p.a) + 1
def sumB (r : Run) (v : Quad) :=
  (r.c % 65521 + r.d) % 65521 + 4*(v.q.b + v.u.b) + 3*(65521 - v.s.a)
    + 4*(v.p.b + v.s.b) + 196563 - (v.q.a + 2*v.u.a)

theorem tailReady (r : Run) (v : Quad) (h : AtQuad r r.f 0 v) :
    Tail r r.f (sumA v) (sumB r v) := by
  have hb := r.bounds
  rcases h with ⟨_, hp,hq,hu,hs,hf⟩
  simp only [Lane.limit, maxA, maxB] at hp hq hu hs
  unfold sumA sumB
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [← hf]
  have e : (r.c % 65521 + r.d) % 65521 = r.f % 65521 := by
    rw [Nat.mod_add_mod, hb.2.2.1]
  rw [e]
  congr 1
  dsimp only [Quad.check, combine]
  apply Prod.ext <;> dsimp only <;> omega

def regA (v : Quad) : BitVec 32 :=
  ((W v.s.a).truncate 32 + (W v.u.a).truncate 32) +
  ((W v.q.a).truncate 32 + (W v.p.a).truncate 32) + 1#32

def regB (r : Run) (v : Quad) : BitVec 32 :=
  let c := 65521#32 - (W v.s.a).truncate 32
  let l := reduceWord ((W (r.c % 65521)).truncate 32 + (W r.d).truncate 32)
  (l + (((W v.q.b).truncate 32 + (W v.u.b).truncate 32) <<< 2) + (c + (c <<< 1))
    - ((W v.q.a).truncate 32 + ((W v.u.a).truncate 32 <<< 1)) +
    (((W v.p.b).truncate 32 + (W v.s.b).truncate 32) <<< 2) + 0x2f000#32 + 0xfd3#32)

theorem joinWords (r : Run) (v : Quad) (h : AtQuad r r.f 0 v) :
    (regA v).zeroExtend 64 = W (sumA v) ∧ (regB r v).zeroExtend 64 = W (sumB r v) := by
  have hb := r.bounds
  have ht := tailReady r v h
  have ha := ht.small
  have hc := ht.bound
  rcases h with ⟨_, hp,hq,hu,hs,_⟩
  simp only [Lane.limit, maxA, maxB] at hp hq hu hs
  constructor
  · rw [← uWide (sumA v) (by omega)]
    unfold regA sumA
    rw [wTrunc, wTrunc, wTrunc, wTrunc, uAdd, uAdd, uAdd]
    exact congrArg (BitVec.zeroExtend 64) (uAdd _ 1)
  · rw [← uWide (sumB r v) (by omega)]
    apply congrArg (BitVec.zeroExtend 64)
    unfold regB
    simp only [wTrunc]
    rw [uAdd (r.c % 65521) r.d, reduceU _ (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      U, BitVec.toNat_ofNat, sumB]
    omega

theorem joinOk (r : Run) (v : Quad) (h : AtQuad r r.f 0 v) :
    r.ok 10 [V (r.c % 65521), V r.d, V v.q.b, V v.u.b, V v.p.b, V v.s.b,
      V v.s.a, V v.u.a, V v.q.a, V v.p.a, V r.t, .i64 r.buf, V r.f] := by
  have hb := r.bounds
  have ht := tailReady r v h
  have hw := joinWords r v h
  unfold Run.ok Run.goal
  ipm enter
  wp_steps
  wp_branch he
  · have eq : r.t = 0 := by
      have hh := congrArg BitVec.toNat (beq_iff_eq.mp he)
      simp only [W, BitVec.toNat_ofNat] at hh
      omega
    rw [show r.f = r.bs.length by omega] at ht
    ipm exit
    refine jumpTo (tailReturn r _ _ ht) ?_ ?_
    · change [Val.i64 ((regA v).zeroExtend 64), V M, .i64 ((regB r v).zeroExtend 64), V 65521] = _
      rw [hw.1, hw.2]
    · ipm enter; ipm frame
  · have pos : 1 ≤ r.t := by
      apply Nat.pos_of_ne_zero
      intro ht0
      have hz : W r.t = 0#64 := by rw [ht0]
      exact Bool.noConfusion ((beq_iff_eq.mpr hz).symm.trans he)
    ipm exit
    refine jumpTo (tail1 r r.f r.t _ _ hb.1 pos hb.2.1 ht) ?_ ?_
    · change [Val.i64 r.buf, V r.f, V r.t, .i64 ((regA v).zeroExtend 64),
        .i64 ((regB r v).zeroExtend 64), V M, V 65521] = _
      rw [hw.1, hw.2]
    · ipm enter; ipm frame

end VcAdler2Asm
