module
public import VcAdler2Asm.Remainder

@[expose] public section
set_option autoImplicit false
namespace VcAdler2Asm

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VDec.IR VDec.Lift VDec.V2 Adler32SliceDecomp

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev negChunk : BitVec 64 := 0xffffffffffffa940#64

def fullArgs (r : Run) (z : Nat) (_k : Nat) (v : Quad) : List Val :=
  [.i64 (r.buf + W z), V 22208, V v.p.a, V v.q.a, V v.u.a, V v.s.a, V v.p.b, V v.q.b, V v.u.b, V v.s.b, V M,
   V (z % 65521), V (r.c-z), .i64 negChunk, V 65521,
   V r.d, V r.t, .i64 r.buf, V r.c, V r.f]

def innerArgs (r : Run) (z : Nat) (_i k : Nat) (v : Quad) : List Val :=
  [.i64 (r.buf + W z), V (4*k), V 22208, V v.p.a, V v.q.a, V v.u.a, V v.s.a, V v.p.b, V v.q.b, V v.u.b, V v.s.b, V M,
   V (z % 65521), V (r.c-z), .i64 negChunk, V 65521,
   V r.d, V r.t, .i64 r.buf, V r.c, V r.f]

def endArgs (r : Run) (z : Nat) (v : Quad) : List Val :=
  [V v.p.a, V M, V (z % 65521), V 22208, V (r.c-z), .i64 negChunk,
   V v.s.a, .i64 (r.buf + W z), V v.q.a, V v.u.a, V 65521, V v.s.b,
   V v.p.b, V v.q.b, V v.u.b, V r.d, V r.t, .i64 r.buf, V r.c, V r.f]

theorem moreChunks (n : Nat) (hn : n < 2 ^ 64) :
    AsmCore.ConditionHolds .CS (subPState (W n >>> 6) 347#64) = decide (22208 ≤ n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [conditionHolds_CS_subPState, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, W, BitVec.toNat_ofNat]
  omega

theorem negChunk_eq : negChunk = -W 22208 := by decide +kernel

theorem decChunk (c z : Nat) (hz : z + 22208 ≤ c) :
    W (c-z) + negChunk = W (c-(z+22208)) := by
  rw [← Nat.sub_sub, ← wSub (c-z) 22208 (by omega), BitVec.sub_eq_add_neg, negChunk_eq]

theorem advanceB (z : Nat) :
    (reduceWord ((W (z%65521)).truncate 32 + 22208#32)).zeroExtend 64 =
      W ((z+22208)%65521) := by
  rw [wTrunc, uAdd _ 22208, reduceWide _ (by omega), Nat.mod_add_mod]

theorem endFull (r : Run) (z : Nat) (v : Quad)
    (hz : z + 22208 ≤ r.c) (hm : z % 22208 = 0)
    (h : AtQuad r (z+22208) 5552 v)
    (next : ∀ j l w, z < j → (l = 0 ∧ j % 22208 = 0 ∧ j + 22208 ≤ r.c) →
      AtQuad r j l w → r.ok 3 (fullArgs r j l w)) :
    r.ok 5 (endArgs r z v) := by
  have hb := r.bounds
  have hp := Lane.ops h.p h.count
  have hq := Lane.ops h.q h.count
  have hu := Lane.ops h.u h.count
  have hs := Lane.ops h.s h.count
  have dec := decChunk r.c z hz
  have flag := moreChunks (r.c-(z+22208)) (by omega)
  rw [← dec] at flag
  have hb' := advanceB z
  unfold Run.ok Run.goal endArgs
  ipm enter
  wp_steps
  wp_branch he
  · have more := of_decide_eq_true (flag.symm.trans he)
    ipm exit
    refine jumpTo (next (z+22208) 0 _ (by omega) ⟨rfl, by omega, by omega⟩ h.reduce) ?_ ?_
    · change [Val.i64 (r.buf + W (z+22208)), V 22208,
      .i64 ((reduceWord ((W v.p.a).truncate 32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.q.a).truncate 32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.u.a).truncate 32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.s.a).truncate 32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.p.b).truncate 32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.q.b).truncate 32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.u.b).truncate 32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.s.b).truncate 32)).zeroExtend 64), V M,
      .i64 ((reduceWord ((W (z%65521)).truncate 32 + 22208#32)).zeroExtend 64),
      .i64 (W (r.c-z) + negChunk), .i64 negChunk, V 65521,
      V r.d, V r.t, .i64 r.buf, V r.c, V r.f] = _
      rw [hp.1, hp.2, hq.1, hq.2, hu.1, hu.2, hs.1, hs.2, hb', dec]
      rfl
    · ipm enter; ipm frame
  · have done := of_decide_eq_false (flag.symm.trans he)
    have e : z+22208 = r.c := by omega
    have hh : AtQuad r r.c 0 v.reduce := e ▸ h.reduce
    ipm exit
    refine jumpTo (afterFull r v.reduce hh) ?_ ?_
    · change [V r.d, .i64 ((reduceWord ((W (z%65521)).truncate 32 + 22208#32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.q.b).truncate 32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.u.b).truncate 32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.p.b).truncate 32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.s.b).truncate 32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.s.a).truncate 32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.u.a).truncate 32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.q.a).truncate 32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.p.a).truncate 32)).zeroExtend 64), V r.t, .i64 r.buf, V r.c, V r.f] = _
      rw [hb', e, hp.1, hp.2, hq.1, hq.2, hu.1, hu.2, hs.1, hs.2]
      rfl
    · ipm enter; ipm frame

theorem innerFull (r : Run) (z : Nat) (hz : z + 22208 ≤ r.c)
    (finish : ∀ v, AtQuad r (z+22208) 5552 v → r.ok 5 (endArgs r z v)) :
    ∀ i k v, (i = z + 4*k ∧ k < 5552) → AtQuad r i k v → r.ok 4 (innerArgs r z i k v) := by
  have hb := r.bounds
  refine quadLoop r 4 (innerArgs r z) (fun i k => i = z + 4*k ∧ k < 5552) ?_ (by intros; omega)
  intro i k v hv h ih
  have hn := h.next (by omega) hv.2
  unfold Run.ok Run.goal innerArgs
  ipm enter
  wp_block
  repeat wp_pure
  have hi0 : i < r.bs.length := by omega
  have ea0 : r.buf + W (z+4*k) = r.buf + W (i) := by rw [hv.1]
  ipm exit
  refine readNext r (i) hi0 ea0 ?_ ?_
  · ipm enter; ipm frame
  ipm enter
  repeat wp_pure
  have hi1 : i+1 < r.bs.length := by omega
  have ea1 : r.buf + W (z+4*k+1) = r.buf + W (i+1) := by rw [hv.1]
  ipm exit
  refine readNext r (i+1) hi1 ea1 ?_ ?_
  · ipm enter; ipm frame
  ipm enter
  repeat wp_pure
  have hi2 : i+2 < r.bs.length := by omega
  have ea2 : r.buf + W (z+4*k+2) = r.buf + W (i+2) := by rw [hv.1]
  ipm exit
  refine readNext r (i+2) hi2 ea2 ?_ ?_
  · ipm enter; ipm frame
  ipm enter
  repeat wp_pure
  have hi3 : i+3 < r.bs.length := by omega
  have ea3 : r.buf + W (z+4*k+3) = r.buf + W (i+3) := by rw [hv.1]
  ipm exit
  refine readNext r (i+3) hi3 ea3 ?_ ?_
  · ipm enter; ipm frame
  ipm enter
  have hp := Lane.inc (l := v.p) r.bs[i] hn.p hn.count
  have hq := Lane.inc (l := v.q) r.bs[i+1] hn.q hn.count
  have hu := Lane.inc (l := v.u) r.bs[i+2] hn.u hn.count
  have hs := Lane.inc (l := v.s) r.bs[i+3] hn.s hn.count
  have cnt : W (4*k) + 4#64 = W (4*(k+1)) := by rw [wAdd _ 4, Nat.mul_succ]
  have flag : AsmCore.ConditionHolds .NE (subPState (W (4*k) + 4#64) 22208#64) =
      decide (k+1 ≠ 5552) := by
    rw [conditionHolds_NE_subPState, cnt]
    have eq := wInject (i := 4*(k+1)) (j := 22208) (by omega) (by decide)
    apply Bool.eq_iff_iff.mpr
    change (W (4*(k+1)) != W 22208) = true ↔ _
    simp only [bne_iff_ne, ne_eq, eq, decide_eq_true_eq]
    omega
  wp_steps
  wp_branch he
  · have ne := of_decide_eq_true (flag.symm.trans he)
    ipm exit
    refine jumpTo (ih (i+4) (k+1) _ (by omega) (by constructor <;> omega) hn) ?_ ?_
    · change [Val.i64 (r.buf + W z), .i64 (W (4*k) + 4#64), V 22208,
        .i64 (((W v.p.a).truncate 32 + r.bs[i].zeroExtend 32).zeroExtend 64),
        .i64 (((W v.q.a).truncate 32 + r.bs[i+1].zeroExtend 32).zeroExtend 64),
        .i64 (((W v.u.a).truncate 32 + r.bs[i+2].zeroExtend 32).zeroExtend 64),
        .i64 (((W v.s.a).truncate 32 + r.bs[i+3].zeroExtend 32).zeroExtend 64),
        .i64 (((W v.p.a).truncate 32 + r.bs[i].zeroExtend 32 + (W v.p.b).truncate 32).zeroExtend 64),
        .i64 (((W v.q.a).truncate 32 + r.bs[i+1].zeroExtend 32 + (W v.q.b).truncate 32).zeroExtend 64),
        .i64 (((W v.u.a).truncate 32 + r.bs[i+2].zeroExtend 32 + (W v.u.b).truncate 32).zeroExtend 64),
        .i64 (((W v.s.a).truncate 32 + r.bs[i+3].zeroExtend 32 + (W v.s.b).truncate 32).zeroExtend 64), V M,
        V (z % 65521), V (r.c-z), .i64 negChunk, V 65521,
        V r.d, V r.t, .i64 r.buf, V r.c, V r.f] = _
      rw [cnt, hp.1, hp.2, hq.1, hq.2, hu.1, hu.2, hs.1, hs.2]
      rfl
    · ipm enter; ipm frame
  · have done := of_decide_eq_false (flag.symm.trans he)
    have e : i+4 = z+22208 := by omega
    have ek : k+1 = 5552 := by omega
    let w := v.push r i (by omega)
    have hh : AtQuad r (z+22208) 5552 w := by rw [← e, ← ek]; exact hn
    ipm exit
    refine jumpTo (finish w hh) ?_ ?_
    · change [.i64 (((W v.p.a).truncate 32 + r.bs[i].zeroExtend 32).zeroExtend 64), V M, V (z%65521), V 22208, V (r.c-z), .i64 negChunk,
        .i64 (((W v.s.a).truncate 32 + r.bs[i+3].zeroExtend 32).zeroExtend 64), .i64 (r.buf + W z),
        .i64 (((W v.q.a).truncate 32 + r.bs[i+1].zeroExtend 32).zeroExtend 64),
        .i64 (((W v.u.a).truncate 32 + r.bs[i+2].zeroExtend 32).zeroExtend 64), V 65521,
        .i64 (((W v.s.a).truncate 32 + r.bs[i+3].zeroExtend 32 + (W v.s.b).truncate 32).zeroExtend 64),
        .i64 (((W v.p.a).truncate 32 + r.bs[i].zeroExtend 32 + (W v.p.b).truncate 32).zeroExtend 64),
        .i64 (((W v.q.a).truncate 32 + r.bs[i+1].zeroExtend 32 + (W v.q.b).truncate 32).zeroExtend 64),
        .i64 (((W v.u.a).truncate 32 + r.bs[i+2].zeroExtend 32 + (W v.u.b).truncate 32).zeroExtend 64), V r.d, V r.t, .i64 r.buf, V r.c, V r.f] = _
      rw [hp.1, hp.2, hq.1, hq.2, hu.1, hu.2, hs.1, hs.2]
      rfl
    · ipm enter; ipm frame

theorem outerFull (r : Run) : ∀ z k v,
    (k = 0 ∧ z % 22208 = 0 ∧ z + 22208 ≤ r.c) →
    AtQuad r z k v → r.ok 3 (fullArgs r z k v) := by
  have hb := r.bounds
  refine quadLoop r 3 (fullArgs r)
    (fun z k => k = 0 ∧ z % 22208 = 0 ∧ z + 22208 ≤ r.c) ?_ (by intros; omega)
  rintro z k v ⟨rfl,hm,hz⟩ h ih
  unfold Run.ok Run.goal fullArgs
  ipm enter
  wp_steps
  wp_jump
  ipm exit
  refine jumpTo (innerFull r z hz (fun w hw => endFull r z w hz hm hw ih)
    z 0 v ⟨(Nat.add_zero z).symm, by decide⟩ h) rfl ?_
  ipm enter; ipm frame

end VcAdler2Asm
