module
public import VcAdler2Asm.Join
public import VcAdler2Asm.Loop

@[expose] public section
set_option autoImplicit false
namespace VcAdler2Asm

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VDec.IR VDec.Lift VDec.V2 Adler32SliceDecomp

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem finishShort (r : Run) (k : Nat) (v : Quad) (h : AtQuad r r.f k v) :
    r.ok 9 [V v.p.a, V v.q.a, V v.u.a, V v.s.a, V v.p.b, V v.q.b, V v.u.b, V v.s.b,
      V (r.c % 65521), V r.d, V r.t, .i64 r.buf, V r.f] := by
  have hp := Lane.ops h.p h.count
  have hq := Lane.ops h.q h.count
  have hu := Lane.ops h.u h.count
  have hs := Lane.ops h.s h.count
  unfold Run.ok Run.goal
  ipm enter
  wp_steps
  wp_jump
  ipm exit
  refine jumpTo (joinOk r v.reduce h.reduce) ?_ ?_
  · change [V (r.c % 65521), V r.d, .i64 ((reduceWord ((W v.q.b).truncate 32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.u.b).truncate 32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.p.b).truncate 32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.s.b).truncate 32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.s.a).truncate 32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.u.a).truncate 32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.q.a).truncate 32)).zeroExtend 64),
      .i64 ((reduceWord ((W v.p.a).truncate 32)).zeroExtend 64),
      V r.t, .i64 r.buf, V r.f] = _
    rw [hp.1, hp.2, hq.1, hq.2, hu.1, hu.2, hs.1, hs.2]
    rfl
  · ipm enter; ipm frame

def shortArgs (r : Run) (i : Nat) (_k : Nat) (v : Quad) : List Val :=
  [.i64 (r.buf + W i), .i64 (W i - W r.f), V v.p.a, V v.q.a, V v.u.a, V v.s.a, V v.p.b, V v.q.b, V v.u.b, V v.s.b,
   V (r.c % 65521), V r.d, V r.t, .i64 r.buf, V r.f]

theorem shortLoop (r : Run) : ∀ i k v,
    (i = r.c + 4*k ∧ i < r.f) → AtQuad r i k v → r.ok 8 (shortArgs r i k v) := by
  have hb := r.bounds
  refine quadLoop r 8 (shortArgs r) (fun i k => i = r.c + 4*k ∧ i < r.f) ?_ (by intros; omega)
  intro i k v hv h ih
  have hi : i+4 ≤ r.f := by omega
  have hn := h.next (by omega) (by omega)
  unfold Run.ok Run.goal shortArgs
  ipm enter
  wp_block
  have hi0 : i < r.bs.length := by omega
  ipm exit
  refine readNext r (i) hi0 rfl ?_ ?_
  · ipm enter; ipm frame
  ipm enter
  repeat wp_pure
  have hi1 : i+1 < r.bs.length := by omega
  ipm exit
  refine readNext r (i+1) hi1 rfl ?_ ?_
  · ipm enter; ipm frame
  ipm enter
  repeat wp_pure
  have hi2 : i+2 < r.bs.length := by omega
  ipm exit
  refine readNext r (i+2) hi2 rfl ?_ ?_
  · ipm enter; ipm frame
  ipm enter
  repeat wp_pure
  have hi3 : i+3 < r.bs.length := by omega
  ipm exit
  refine readNext r (i+3) hi3 rfl ?_ ?_
  · ipm enter; ipm frame
  ipm enter
  have hp := Lane.inc (l := v.p) r.bs[i] hn.p hn.count
  have hq := Lane.inc (l := v.q) r.bs[i+1] hn.q hn.count
  have hu := Lane.inc (l := v.u) r.bs[i+2] hn.u hn.count
  have hs := Lane.inc (l := v.s) r.bs[i+3] hn.s hn.count
  have flag : AsmCore.ConditionHolds .NE (addPState (W i - W r.f) 4#64) =
      decide (i+4 ≠ r.f) := by
    rw [conditionHolds_NE_addPState, wDiff]
    apply Bool.eq_iff_iff.mpr
    simp [BitVec.sub_eq_iff_eq_add, wInject (i := i+4) (j := r.f) (by omega) (by omega)]
  wp_steps
  wp_branch he
  · have ne := of_decide_eq_true (flag.symm.trans he)
    ipm exit
    refine jumpTo (ih (i+4) (k+1) _ (by omega) (by constructor <;> omega) hn) ?_ ?_
    · change [Val.i64 (r.buf + W (i+4)), .i64 (W i - W r.f + 4#64),
        .i64 (((W v.p.a).truncate 32 + r.bs[i].zeroExtend 32).zeroExtend 64),
        .i64 (((W v.q.a).truncate 32 + r.bs[i+1].zeroExtend 32).zeroExtend 64),
        .i64 (((W v.u.a).truncate 32 + r.bs[i+2].zeroExtend 32).zeroExtend 64),
        .i64 (((W v.s.a).truncate 32 + r.bs[i+3].zeroExtend 32).zeroExtend 64),
        .i64 (((W v.p.a).truncate 32 + r.bs[i].zeroExtend 32 + (W v.p.b).truncate 32).zeroExtend 64),
        .i64 (((W v.q.a).truncate 32 + r.bs[i+1].zeroExtend 32 + (W v.q.b).truncate 32).zeroExtend 64),
        .i64 (((W v.u.a).truncate 32 + r.bs[i+2].zeroExtend 32 + (W v.u.b).truncate 32).zeroExtend 64),
        .i64 (((W v.s.a).truncate 32 + r.bs[i+3].zeroExtend 32 + (W v.s.b).truncate 32).zeroExtend 64), V (r.c % 65521), V r.d, V r.t, .i64 r.buf, V r.f] = _
      rw [wDiff, hp.1, hp.2, hq.1, hq.2, hu.1, hu.2, hs.1, hs.2]
      rfl
    · ipm enter; ipm frame
  · have done := of_decide_eq_false (flag.symm.trans he)
    have eq : i+4 = r.f := by omega
    let w := v.push r i (by omega)
    have hh : AtQuad r r.f (k+1) w := eq ▸ hn
    ipm exit
    refine jumpTo (finishShort r (k+1) w hh) ?_ ?_
    · change [.i64 (((W v.p.a).truncate 32 + r.bs[i].zeroExtend 32).zeroExtend 64),
        .i64 (((W v.q.a).truncate 32 + r.bs[i+1].zeroExtend 32).zeroExtend 64),
        .i64 (((W v.u.a).truncate 32 + r.bs[i+2].zeroExtend 32).zeroExtend 64),
        .i64 (((W v.s.a).truncate 32 + r.bs[i+3].zeroExtend 32).zeroExtend 64),
        .i64 (((W v.p.a).truncate 32 + r.bs[i].zeroExtend 32 + (W v.p.b).truncate 32).zeroExtend 64),
        .i64 (((W v.q.a).truncate 32 + r.bs[i+1].zeroExtend 32 + (W v.q.b).truncate 32).zeroExtend 64),
        .i64 (((W v.u.a).truncate 32 + r.bs[i+2].zeroExtend 32 + (W v.u.b).truncate 32).zeroExtend 64),
        .i64 (((W v.s.a).truncate 32 + r.bs[i+3].zeroExtend 32 + (W v.s.b).truncate 32).zeroExtend 64), V (r.c % 65521), V r.d, V r.t, .i64 r.buf, V r.f] = _
      rw [hp.1, hp.2, hq.1, hq.2, hu.1, hu.2, hs.1, hs.2]
      rfl
    · ipm enter; ipm frame

theorem afterFull (r : Run) (v : Quad) (h : AtQuad r r.c 0 v) :
    r.ok 6 [V r.d, V (r.c % 65521), V v.q.b, V v.u.b, V v.p.b, V v.s.b, V v.s.a, V v.u.a, V v.q.a, V v.p.a,
      V r.t, .i64 r.buf, V r.c, V r.f] := by
  have hb := r.bounds
  unfold Run.ok Run.goal
  ipm enter
  wp_branch he
  · have eq : W r.d = W 0 := beq_iff_eq.mp he
    have := (wInject (by omega) (by decide)).mp eq
    have hh : AtQuad r r.f 0 v := (show r.c = r.f by omega) ▸ h
    ipm exit
    refine jumpTo (joinOk r v hh) rfl ?_
    ipm enter; ipm frame
  · have ne : r.d ≠ 0 := by
      intro e
      have hh : W r.d = 0#64 := by rw [e]
      exact Bool.noConfusion ((beq_iff_eq.mpr hh).symm.trans he)
    wp_steps
    wp_jump
    ipm exit
    refine jumpTo (shortLoop r r.c 0 v ⟨(Nat.add_zero r.c).symm, by omega⟩ h) rfl ?_
    ipm enter; ipm frame

end VcAdler2Asm
