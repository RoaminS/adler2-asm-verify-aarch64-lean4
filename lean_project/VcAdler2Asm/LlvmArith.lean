module
public import VcAdler2Asm.Spec

@[expose] public section
set_option autoImplicit false
namespace VcAdler2Asm

/-- Bounding the two terms separately keeps the quotient proof linear. -/
theorem barrettQuot (n : Nat) (hn : n < 2 ^ 32) :
    (n * 0x80078071) >>> 47 = n / 65521 := by
  rw [Nat.shiftRight_eq_div_pow]
  have h : n / 65521 ≤ 65551 := by omega
  have he : n * 0x80078071 =
      n / 65521 * 140737488355328 + (n / 65521 * 31073 + n % 65521 * 0x80078071) := by
    omega
  have hr : n / 65521 * 31073 + n % 65521 * 0x80078071 < 140737488355328 := by omega
  omega

theorem barrettExact : Stmt1_LlvmBarrett65521Exact := by
  intro x
  simp only [llvmBarrett65521, barrettQuot _ x.isLt, BitVec.toNat_ofNat]
  omega

/-- This reciprocal also works on the unaligned lengths below 2^63. -/
theorem magicQuot (n : Nat) (hn : n < 2 ^ 63) :
    (n * 0x2f3754d76c7316df) >>> 76 = n / 22208 := by
  rw [Nat.shiftRight_eq_div_pow]
  have h : n / 22208 ≤ 416000000000000 := by omega
  have he : n * 0x2f3754d76c7316df =
      n / 22208 * 75557863725914323419136 +
      (n / 22208 * 4416 + n % 22208 * 0x2f3754d76c7316df) := by omega
  have hr : n / 22208 * 4416 + n % 22208 * 0x2f3754d76c7316df <
      75557863725914323419136 := by omega
  omega

theorem magicExact : Stmt2_LlvmMagicDiv22208Exact := by
  intro x hx _
  simp only [llvmMagicDiv22208, magicQuot _ hx, BitVec.toNat_ofNat]
  omega

/-- Upper bounds for one lane, including the initial reduced pair. -/
def maxA (i : Nat) := 65520 + 255 * i
def maxB : Nat → Nat
  | 0 => 65520
  | i + 1 => maxB i + maxA (i + 1)

theorem maxB_twice (i : Nat) :
    2 * maxB i = 131040 * (i + 1) + 255 * i * (i + 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [maxB, Nat.mul_add, ih]
    simp only [maxA, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    omega

theorem nmax (i : Nat) (hi : i ≤ 5552) :
    maxA i ≤ 1481280 ∧ maxB i ≤ 4294690200 ∧ maxB i < 2 ^ 32 := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left 255 hi) (Nat.succ_le_succ hi)
  change 255 * i * (i+1) ≤ 255 * 5552 * (5552+1) at h
  have := maxB_twice i
  unfold maxA
  omega

theorem nmax_sharp : 2 ^ 32 ≤ maxB 5553 := by
  have := maxB_twice 5553
  omega

/-- The subtractions in the register schedule are represented by complements.
    Each reduced lane contributes four copies of its second sum. -/
structure Lane where
  a : Nat
  b : Nat

def Lane.push (l : Lane) (x : BitVec 8) : Lane :=
  ⟨l.a + x.toNat, l.b + (l.a + x.toNat)⟩

def Lane.reduce (l : Lane) : Lane := ⟨l.a % 65521, l.b % 65521⟩

theorem Lane.push_bound (l : Lane) (x : BitVec 8) (i : Nat)
    (ha : l.a ≤ maxA i) (hb : l.b ≤ maxB i) :
    (l.push x).a ≤ maxA (i+1) ∧ (l.push x).b ≤ maxB (i+1) := by
  have := x.isLt
  simp only [Lane.push, maxB, maxA] at *
  omega

def combine (n : Nat) (p q r s : Lane) : Nat × Nat :=
  ((1 + p.a + q.a + r.a + s.a) % 65521,
   (n + 4 * (p.b + q.b + r.b + s.b) + 6 * 65521 -
     (q.a % 65521 + 2 * (r.a % 65521) + 3 * (s.a % 65521))) % 65521)

set_option maxHeartbeats 4000000 in
theorem combine_reduce (n : Nat) (p q r s : Lane) :
    combine n p.reduce q.reduce r.reduce s.reduce = combine n p q r s := by
  simp only [combine, Lane.reduce, Nat.mod_mod]
  apply Prod.ext <;> dsimp only <;> omega

set_option maxHeartbeats 4000000 in
theorem combine_push (n : Nat) (p q r s : Lane) (x y z w : BitVec 8) :
    combine (n + 4) (p.push x) (q.push y) (r.push z) (s.push w) =
    [x,y,z,w].foldl rfc1950Step (combine n p q r s) := by
  simp only [List.foldl_cons, List.foldl_nil, rfc1950Step, ADLER_MOD, combine, Lane.push]
  apply Prod.ext <;> dsimp only <;> omega

end VcAdler2Asm
