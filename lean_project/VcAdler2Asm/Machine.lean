module
public import VcAdler2Asm.LlvmArith
public import Adler32SliceDecomp
public import ProofLib.Arm64.VDec.V2

@[expose] public section
set_option autoImplicit false
namespace VcAdler2Asm

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VDec.IR VDec.Lift VDec.V2 Adler32SliceDecomp

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev Bytes := List (BitVec 8)
abbrev W := BitVec.ofNat 64
abbrev U := BitVec.ofNat 32
abbrev V (n : Nat) := Val.i64 (W n)
abbrev M := 0x80078071

def sliceCall (buf : BitVec 64) (bs : Bytes) : CallSpec :=
  CallSpec.fn2 (stackNeed := 48)
    (pre := fun a b => ⌜a = buf ∧ b = W bs.length ∧ bs.length < 2 ^ 63 ∧
      buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo buf .full bs)
    (post := fun _ _ ret => ⌜ret.truncate 32 = U (rfc1950Checksum bs)⌝ ∗ ptsTo buf .full bs)

structure Run where
  out : ProcessOutcome → Prop
  cfg : CallCfg
  base : AllocaId → BitVec 64
  buf : BitVec 64
  bs : Bytes
  short : bs.length < 2 ^ 63

def Run.post (r : Run) (vs : List Val) : SepProp :=
  (sliceCall r.buf r.bs).post [] (abiValsOfVals vs)

abbrev Run.goal (r : Run) (b : BlockId) (vs : List Val) :=
  VDec.V2.wpBlock r.out r.cfg adler32SliceIR r.base
    (fun v => r.post v ∗ emp) b vs r.post

abbrev Run.ok (r : Run) (b : BlockId) (vs : List Val) :=
  ptsTo r.buf .full r.bs ⊢ r.goal b vs

theorem jumpTo {r : Run} {b : BlockId} {vs ws : List Val} {P : SepProp}
    (ok : r.ok b ws) (args : vs = ws) (hp : P ⊢ ptsTo r.buf .full r.bs) :
    P ⊢ r.goal b vs := by
  subst vs
  exact Entails.trans hp ok

/-- A read-only split at the actual effective address, with a proof of
    its offset in the original buffer. -/
theorem focusAt (r : Run) (i : Nat) (a : BitVec 64)
    (hi : i < r.bs.length) (ha : a = r.buf + W i) :
    ptsTo r.buf .full r.bs ⊢
      ptsTo a .full [r.bs[i]] ∗ PtsToFocusedRest r.buf .full r.bs i 1 := by
  have hs : AtomSep.Pure.readSlice r.bs i 1 = [r.bs[i]] := by
    rw [AtomSep.Pure.readSlice, List.drop_eq_getElem_cons hi]
    rfl
  exact Entails.of_eq (ptsTo_focus_eq_simplified ha (by omega) hs)

theorem restoreAt (r : Run) (i : Nat) (a : BitVec 64)
    (hi : i < r.bs.length) (ha : a = r.buf + W i) :
    (ptsTo a .full [r.bs[i]] ∗ PtsToFocusedRest r.buf .full r.bs i 1) ⊢
      ptsTo r.buf .full r.bs := by
  refine ptsTo_unfocus_ro ha ?_
  rw [AtomSep.Pure.readSlice, List.drop_eq_getElem_cons hi]
  rfl

theorem readNext (r : Run) (i : Nat) (hi : i < r.bs.length)
    {idx : Nat} {rest : List Op} {env : List Val} {K : List Val → SepProp} {P : SepProp}
    (addr : (envGet env idx).as64 = r.buf + W i)
    (hp : P ⊢ ptsTo r.buf .full r.bs)
    (next : ptsTo r.buf .full r.bs ⊢ VDec.V2.wpOps r.out r.cfg r.base rest
      (.i32 (r.bs[i].zeroExtend 32) :: env) K) :
    P ⊢ VDec.V2.wpOps r.out r.cfg r.base (.load .B8 false false idx :: rest) env K := by
  refine Entails.trans hp (Entails.trans (focusAt r i _ hi addr) ?_)
  refine Entails.trans (sepConj_mono_right _ (sepImp_intro ?_))
    (VDec.V2.wpOps_load (dq := .full) (bs := [r.bs[i]]) rfl)
  rw [sepConj_comm]
  exact Entails.trans (restoreAt r i _ hi addr) next

theorem wAdd (a b : Nat) : W a + W b = W (a+b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [W, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem wTrunc (a : Nat) : (W a).truncate 32 = U a :=
  BitVec.setWidth_ofNat_of_le (by decide) _

theorem uWide (a : Nat) (ha : a < 2^32) : (U a).zeroExtend 64 = W a :=
  BitVec.setWidth_ofNat_of_le_of_lt (by decide) ha

theorem uTrunc (a : BitVec 32) : (a.zeroExtend 64).truncate 32 = a := by
  simp [BitVec.zeroExtend, BitVec.truncate]

theorem uAdd (a b : Nat) : U a + U b = U (a+b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [U, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem uByte (x : BitVec 8) : x.zeroExtend 32 = U x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [U, BitVec.zeroExtend]

/-- The actual UMADDL, LSR and MSUB expression from the IR. -/
def reduceWord (x : BitVec 32) : BitVec 32 :=
  x - ((0#64 + x.zeroExtend 64 * (U M).zeroExtend 64) >>> 47).truncate 32 * 65521#32

theorem shrW (n k : Nat) (hn : n < 2 ^ 64) :
    W n >>> k = W (n >>> k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, show (W n).toNat = n from Nat.mod_eq_of_lt hn]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le n k) hn)).symm

theorem redProduct (n : Nat) (hn : n < 2 ^ 32) :
    (U n).zeroExtend 64 * (U M).zeroExtend 64 = W (n * M) := by
  rw [uWide _ hn, uWide M (by decide)]
  exact BitVec.ofNat_mul_ofNat _ _

theorem redQuot (n : Nat) (hn : n < 2 ^ 32) :
    ((0#64 + (U n).zeroExtend 64 * (U M).zeroExtend 64) >>> 47).truncate 32 =
      U (n / 65521) := by
  have hm : n * M < 2^64 := by unfold M; omega
  rw [BitVec.zero_add, redProduct n hn, shrW _ _ hm, wTrunc, barrettQuot n hn]

theorem redDiff (n : Nat) :
    U n - U (n / 65521) * U 65521 = U (n % 65521) := by
  rw [BitVec.sub_eq_iff_eq_add]
  unfold U
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm _ 65521, Nat.mod_add_div]

theorem reduceU (a : Nat) (ha : a < 2^32) : reduceWord (U a) = U (a % 65521) := by
  unfold reduceWord
  rw [redQuot a ha]
  exact redDiff a

theorem reduceWide (a : Nat) (ha : a < 2^32) :
    (reduceWord (U a)).zeroExtend 64 = W (a % 65521) := by
  rw [reduceU a ha, uWide _ (by omega)]

theorem packed (a b : Nat) (ha : a < 65521) (hb : b < 65521) :
    U a ||| (U b <<< 16) = U (b * 65536 + a) := by
  apply BitVec.eq_of_toNat_eq
  have hs : b <<< 16 < 2^32 := by rw [Nat.shiftLeft_eq]; omega
  simp only [U, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a < 2^32 by omega), Nat.mod_eq_of_lt (show b < 2^32 by omega),
    Nat.mod_eq_of_lt hs]
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
  omega

end VcAdler2Asm
