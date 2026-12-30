module
public import VcAdler2Asm.Machine

@[expose] public section
set_option autoImplicit false
namespace VcAdler2Asm

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VDec.IR VDec.Lift VDec.V2 Adler32SliceDecomp

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

structure Tail (r : Run) (i a b : Nat) : Prop where
  pos : i ≤ r.bs.length
  small : a + 256 * (r.bs.length - i) < 300000
  bound : b + 300000 * (r.bs.length - i) < 4000000
  final : (r.bs.drop i).foldl rfc1950Step (a % 65521, b % 65521) = rfc1950Fold r.bs

theorem Tail.next {r : Run} {i a b : Nat} (h : Tail r i a b) (hi : i < r.bs.length) :
    Tail r (i+1) (a + r.bs[i].toNat) (a + r.bs[i].toNat + b) := by
  rcases h with ⟨_, ha, hb, hf⟩
  have hx := r.bs[i].isLt
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [List.drop_eq_getElem_cons hi, List.foldl_cons] at hf
  rw [← hf]
  congr 1
  simp only [rfc1950Step, ADLER_MOD]
  apply Prod.ext <;> dsimp only <;> omega

theorem tailReturn (r : Run) (a b : Nat) (h : Tail r r.bs.length a b) :
    r.ok 14 [V a, V M, V b, V 65521] := by
  rcases h with ⟨_, ha, hb, hf⟩
  rw [List.drop_length, List.foldl_nil] at hf
  unfold Run.ok Run.goal
  ipm enter
  wp_steps
  wp_ret_raw
  dsimp only [Run.post, sliceCall, CallSpec.fn2, rfc1950Checksum]
  rw [← hf]
  ipm goal split
  · ipm goal split
    · change ((reduceWord ((W a).truncate 32) |||
        (reduceWord ((W b).truncate 32) <<< 16)).zeroExtend 64).truncate 32 = _
      rw [uTrunc, wTrunc, wTrunc, reduceU a (by omega), reduceU b (by omega)]
      exact packed _ _ (by omega) (by omega)
    · ipm frame
  · ipm frame

theorem pushWords (a b : Nat) (x : BitVec 8)
    (ha : a + x.toNat < 2 ^ 32) (hb : a + x.toNat + b < 2 ^ 32) :
    ((W a).truncate 32 + x.zeroExtend 32).zeroExtend 64 = W (a+x.toNat) ∧
    ((W a).truncate 32 + x.zeroExtend 32 + (W b).truncate 32).zeroExtend 64 =
      W (a+x.toNat+b) := by
  rw [wTrunc, wTrunc, uByte, uAdd, uAdd, uWide _ ha, uWide _ hb]
  exact ⟨rfl, rfl⟩

theorem tail3 (r : Run) (i n a b : Nat) (hnn : i+n = r.bs.length)
    (ht : 3 ≤ n) (hu : n ≤ 3) (h : Tail r (i+2) a b) :
    r.ok 13 [.i64 (r.buf + W i), V a, V b, V M, V 65521] := by
  unfold Run.ok Run.goal
  ipm enter
  wp_block
  repeat wp_pure
  have hi3 : i+2 < r.bs.length := by omega
  ipm exit
  refine readNext r (i+2) hi3 rfl ?_ ?_
  · ipm enter; ipm frame
  ipm enter
  have hn := h.next hi3
  have hw := pushWords a b r.bs[i+2] (by have := hn.small; omega) (by have := hn.bound; omega)
  wp_steps
  wp_jump
  have e : i+2+1 = r.bs.length := by omega
  rw [e] at hn
  ipm exit
  refine jumpTo (tailReturn r (a + r.bs[i+2].toNat) (a + r.bs[i+2].toNat + b) hn) ?_ ?_
  · simp only [V, hw.1, hw.2]
  · ipm enter; ipm frame

theorem tail2 (r : Run) (i n a b : Nat) (hnn : i+n = r.bs.length)
    (ht : 2 ≤ n) (hu : n ≤ 3) (h : Tail r (i+1) a b) :
    r.ok 12 [.i64 (r.buf + W i), V n, V a, V b, V M, V 65521] := by
  unfold Run.ok Run.goal
  ipm enter
  wp_block
  repeat wp_pure
  have hi2 : i+1 < r.bs.length := by omega
  ipm exit
  refine readNext r (i+1) hi2 rfl ?_ ?_
  · ipm enter; ipm frame
  ipm enter
  have hn := h.next hi2
  have hw := pushWords a b r.bs[i+1] (by have := hn.small; omega) (by have := hn.bound; omega)
  wp_steps
  wp_branch he
  · have eq : n = 2 := by
      have hh : W n = 2#64 := by simpa using he
      have := congrArg BitVec.toNat hh
      simp only [W, BitVec.toNat_ofNat] at this
      omega
    have e : i+1+1 = r.bs.length := by omega
    rw [e] at hn
    ipm exit
    refine jumpTo (tailReturn r (a + r.bs[i+1].toNat) (a + r.bs[i+1].toNat + b) hn) ?_ ?_
    · simp only [V, hw.1, hw.2]
    · ipm enter; ipm frame
  · have ne : n ≠ 2 := by
      intro e
      subst n
      exact (by decide +kernel : AsmCore.ConditionHolds .EQ (subPState (2#64) (2#64)) ≠ false) he
    ipm exit
    refine jumpTo (tail3 r i n (a + r.bs[i+1].toNat) (a + r.bs[i+1].toNat + b) hnn (by omega) hu hn) ?_ ?_
    · simp only [V, hw.1, hw.2]
    · ipm enter; ipm frame

theorem tail1 (r : Run) (i n a b : Nat) (hnn : i+n = r.bs.length)
    (ht : 1 ≤ n) (hu : n ≤ 3) (h : Tail r (i) a b) :
    r.ok 11 [.i64 r.buf, V i, V n, V a, V b, V M, V 65521] := by
  unfold Run.ok Run.goal
  ipm enter
  wp_block
  repeat wp_pure
  have hi1 : i < r.bs.length := by omega
  ipm exit
  refine readNext r (i) hi1 rfl ?_ ?_
  · ipm enter; ipm frame
  ipm enter
  have hn := h.next hi1
  have hw := pushWords a b r.bs[i] (by have := hn.small; omega) (by have := hn.bound; omega)
  wp_steps
  wp_branch he
  · have eq : n = 1 := by
      have hh : W n = 1#64 := by simpa using he
      have := congrArg BitVec.toNat hh
      simp only [W, BitVec.toNat_ofNat] at this
      omega
    have e : i+1 = r.bs.length := by omega
    rw [e] at hn
    ipm exit
    refine jumpTo (tailReturn r (a + r.bs[i].toNat) (a + r.bs[i].toNat + b) hn) ?_ ?_
    · simp only [V, hw.1, hw.2]
    · ipm enter; ipm frame
  · have ne : n ≠ 1 := by
      intro e
      subst n
      exact (by decide +kernel : AsmCore.ConditionHolds .EQ (subPState (1#64) (1#64)) ≠ false) he
    ipm exit
    refine jumpTo (tail2 r i n (a + r.bs[i].toNat) (a + r.bs[i].toNat + b) hnn (by omega) hu hn) ?_ ?_
    · simp only [V, hw.1, hw.2]
    · ipm enter; ipm frame

end VcAdler2Asm
