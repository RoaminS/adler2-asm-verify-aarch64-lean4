module
public import VcAdler2Asm.Quad

@[expose] public section
set_option autoImplicit false
namespace VcAdler2Asm

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VDec.IR VDec.Lift VDec.V2 Adler32SliceDecomp

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-- Specialize the V2 loop rule to an index, lane count and four lane pairs.
    The whole read-only buffer is returned on each back edge. -/
theorem quadLoop (r : Run) (b : BlockId)
    (args : Nat → Nat → Quad → List Val) (valid : Nat → Nat → Prop)
    (step : ∀ i k v, valid i k → AtQuad r i k v →
      (∀ j l w, i < j → valid j l → AtQuad r j l w → r.ok b (args j l w)) →
      r.ok b (args i k v))
    (lim : ∀ i k, valid i k → i ≤ r.bs.length) :
    ∀ i k v, valid i k → AtQuad r i k v → r.ok b (args i k v) := by
  let inv : Nat → BlockId → List Val → SepProp := fun n bid vs =>
    ∃ₛ (i k : Nat) (v : Quad),
      ⌜bid = b ∧ vs = args i k v ∧ n = r.bs.length - i ∧ valid i k ∧ AtQuad r i k v⌝ ∗
        ptsTo r.buf .full r.bs
  have start : ∀ i k v, valid i k → AtQuad r i k v →
      (ptsTo r.buf .full r.bs ⊢ inv (r.bs.length - i) b (args i k v)) := by
    intro i k v hv h
    dsimp only [inv]
    refine Entails.trans ?_ (sepExists_intro _ i)
    refine Entails.trans ?_ (sepExists_intro _ k)
    refine Entails.trans ?_ (sepExists_intro _ v)
    exact pure_sepConj_intro_left ⟨rfl,rfl,rfl,hv,h⟩ (Entails.refl _)
  intro i k v hv h
  refine Entails.trans (start i k v hv h)
    (VDec.V2.wpBlock_nat_loop inv ?_ _ _ _)
  intro n bid vs ih
  dsimp only [inv]
  apply sepExists_elim
  intro j
  apply sepExists_elim
  intro l
  apply sepExists_elim
  intro w
  apply pure_sepConj_elim_left
  rintro ⟨rfl, rfl, rfl, hv', h'⟩
  apply step j l w hv' h'
  intro j' l' w' hj hv'' h''
  have := lim j' l' hv''
  exact Entails.trans (start j' l' w' hv'' h'') (ih _ (by omega) _ _)

theorem loadAddr (buf : BitVec 64) (i j k : Nat) (he : i + j = k) :
    buf + W i + W j = buf + W k := by
  rw [BitVec.add_assoc, wAdd, he]

theorem wSub (a b : Nat) (h : b ≤ a) : W a - W b = W (a-b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [W, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem wDiff (i f : Nat) : W i - W f + 4#64 = W (i+4) - W f := by
  apply BitVec.eq_of_toNat_eq
  simp only [W, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem wInject {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    W i = W j ↔ i = j := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp only [W, BitVec.toNat_ofNat] at this
    omega
  · exact congrArg W

end VcAdler2Asm
