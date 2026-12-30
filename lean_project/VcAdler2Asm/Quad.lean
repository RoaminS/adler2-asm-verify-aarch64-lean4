module
public import VcAdler2Asm.Machine

@[expose] public section
set_option autoImplicit false
namespace VcAdler2Asm

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VDec.IR VDec.Lift VDec.V2 Adler32SliceDecomp

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def Run.t (r : Run) := r.bs.length % 4
def Run.f (r : Run) := r.bs.length - r.t
def Run.c (r : Run) := r.f / 22208 * 22208
def Run.d (r : Run) := r.f - r.c

theorem Run.bounds (r : Run) :
    r.f + r.t = r.bs.length ∧ r.t ≤ 3 ∧ r.c + r.d = r.f ∧
    r.d < 22208 ∧ r.d % 4 = 0 ∧ r.c % 22208 = 0 ∧ r.f < 2 ^ 63 := by
  have := r.short
  unfold Run.d Run.c Run.f Run.t
  omega

structure Quad where
  p : Lane
  q : Lane
  u : Lane
  s : Lane

def Quad.check (v : Quad) (i : Nat) := combine i v.p v.q v.u v.s
def Quad.init : Quad := ⟨⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩⟩
def Quad.reduce (v : Quad) : Quad := ⟨v.p.reduce, v.q.reduce, v.u.reduce, v.s.reduce⟩

def Quad.push (v : Quad) (r : Run) (i : Nat) (hi : i+4 ≤ r.bs.length) : Quad :=
  ⟨v.p.push (r.bs.get ⟨i, by omega⟩), v.q.push (r.bs.get ⟨i+1, by omega⟩), v.u.push (r.bs.get ⟨i+2, by omega⟩), v.s.push (r.bs.get ⟨i+3, by omega⟩)⟩

abbrev Lane.limit (l : Lane) (k : Nat) : Prop := l.a ≤ maxA k ∧ l.b ≤ maxB k

structure AtQuad (r : Run) (i k : Nat) (v : Quad) : Prop where
  count : k ≤ 5552
  p : v.p.limit k
  q : v.q.limit k
  u : v.u.limit k
  s : v.s.limit k
  final : (r.bs.drop i).foldl rfc1950Step (v.check i) = rfc1950Fold r.bs

theorem firstQuad (r : Run) : AtQuad r 0 0 Quad.init :=
  ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

theorem AtQuad.next {r : Run} {i k : Nat} {v : Quad} (h : AtQuad r i k v)
    (hi : i+4 ≤ r.bs.length) (hk : k < 5552) :
    AtQuad r (i+4) (k+1) (v.push r i hi) := by
  refine ⟨hk, Lane.push_bound _ _ _ h.p.1 h.p.2, Lane.push_bound _ _ _ h.q.1 h.q.2,
    Lane.push_bound _ _ _ h.u.1 h.u.2, Lane.push_bound _ _ _ h.s.1 h.s.2, ?_⟩
  have hf := h.final
  rw [List.drop_eq_getElem_cons (show i < r.bs.length by omega),
      List.drop_eq_getElem_cons (show i+1 < r.bs.length by omega),
      List.drop_eq_getElem_cons (show i+2 < r.bs.length by omega),
      List.drop_eq_getElem_cons (show i+3 < r.bs.length by omega)] at hf
  dsimp only [Quad.check, Quad.push]
  rw [combine_push]
  exact hf

theorem Lane.reduced (l : Lane) : l.reduce.limit 0 := by
  simp only [Lane.reduce, Lane.limit, maxA, maxB]
  omega

theorem AtQuad.reduce {r : Run} {i k : Nat} {v : Quad} (h : AtQuad r i k v) :
    AtQuad r i 0 v.reduce := by
  refine ⟨by decide, Lane.reduced _, Lane.reduced _, Lane.reduced _, Lane.reduced _, ?_⟩
  have eq : v.reduce.check i = v.check i := combine_reduce i v.p v.q v.u v.s
  rw [eq]
  exact h.final

theorem Lane.limits {l : Lane} {k : Nat} (h : l.limit k) (hk : k ≤ 5552) :
    l.a < 2^32 ∧ l.b < 2^32 := by
  have := nmax k hk
  unfold Lane.limit at h
  omega

theorem Lane.ops {l : Lane} {k : Nat} (h : l.limit k) (hk : k ≤ 5552) :
    (reduceWord ((W l.a).truncate 32)).zeroExtend 64 = W l.reduce.a ∧
    (reduceWord ((W l.b).truncate 32)).zeroExtend 64 = W l.reduce.b := by
  have hl := Lane.limits h hk
  rw [wTrunc, wTrunc]
  exact ⟨reduceWide _ hl.1, reduceWide _ hl.2⟩

theorem Lane.inc {l : Lane} {k : Nat} (x : BitVec 8)
    (h : (l.push x).limit k) (hk : k ≤ 5552) :
    ((W l.a).truncate 32 + x.zeroExtend 32).zeroExtend 64 = W (l.push x).a ∧
    ((W l.a).truncate 32 + x.zeroExtend 32 + (W l.b).truncate 32).zeroExtend 64 =
      W (l.push x).b := by
  have hl := Lane.limits h hk
  simp only [Lane.push] at hl ⊢
  rw [wTrunc, wTrunc, uByte, uAdd, uAdd, uWide _ hl.1]
  rw [Nat.add_comm (l.a + x.toNat) l.b, uWide _ hl.2]
  exact ⟨rfl,rfl⟩

end VcAdler2Asm
