module
public import VcAdler2Asm.Spec
public import Adler2ComputeSliceDecomp

@[expose] public section
set_option autoImplicit false
namespace VcAdler2Asm

open Adler2ComputeSliceDecomp VDec.IR

set_option maxRecDepth 8192 in
theorem binaryChecks : Stmt5_BinaryBugInjectionAndWikiCert := by
  unfold Stmt5_BinaryBugInjectionAndWikiCert
  exact ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Interpret the two CBZ terminators on the wrapper's input registers.
    The second block receives the registers in reverse parameter order. -/
def guardRoute (first second : BasicBlock) (ptr len : BitVec 64) : Option Nat := do
  let .condBr c yes _ no _ := first.term | none
  let next := if evalCond [.i64 len, .i64 ptr] c then yes else no
  if next != 1 then return next
  let .condBr c' yes' _ no' _ := second.term | none
  return if evalCond [.i64 ptr, .i64 len] c' then yes' else no'

/-- Bypassing the first CBZ (NOP) enters block 1 directly. -/
def missingGuardRoute (len : BitVec 64) : Option Nat := do
  let .condBr c yes _ no _ := adler2ComputeSlice_ir_1.term | none
  return if evalCond [.i64 0#64, .i64 len] c then yes else no

theorem missingGuardRefuted :
    guardRoute adler2ComputeSlice_ir_0 adler2ComputeSlice_ir_1 0#64 9#64 = some 3 ∧
    missingGuardRoute 9#64 = some 2 ∧
    ¬ (∀ len, missingGuardRoute len = some 3) := by
  exact ⟨by decide +kernel, by decide +kernel, fun h => by
    have := h 9#64
    exact (by decide +kernel : missingGuardRoute 9#64 ≠ some 3) this⟩

end VcAdler2Asm
