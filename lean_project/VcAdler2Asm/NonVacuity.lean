module
public import VcAdler2Asm.Spec

@[expose] public section
set_option autoImplicit false
namespace VcAdler2Asm

open AtomSep

def wikiRegs : MachineRegs := { x0 := 0x10000#64, x1 := 9#64, sp := 0x20000#64 }

/-- Instantiate both ABI preconditions with the same nine owned bytes.
    This is an entailment from buffer ownership, independent of ELF placement. -/
theorem wikiPre :
    (ptsTo 0x10000#64 .full wikipediaBytes ⊢
      (adler32SliceSpec 0x10000#64 wikipediaBytes).pre wikiRegs) ∧
    (ptsTo 0x10000#64 .full wikipediaBytes ⊢
      (adler2ComputeSliceNonEmptySpec 0x10000#64 wikipediaBytes).pre wikiRegs) ∧
    wikiRegs.sp.toNat % 16 = 0 ∧
    wikiRegs.x0.toNat + wikipediaBytes.length ≤ wikiRegs.sp.toNat - 48 ∧
    wikipediaBytes ≠ [] := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact pure_sepConj_intro_left (by decide +kernel) (Entails.refl _)
  · exact pure_sepConj_intro_left (by decide +kernel) (Entails.refl _)

theorem guardPre :
    (emp ⊢ adler2ComputeSliceGuardSpec.pre { x0 := 0#64, x1 := 9#64 }) ∧
    (emp ⊢ adler2ComputeSliceGuardSpec.pre { x0 := 65536#64, x1 := 0#64 }) :=
  ⟨pure_intro (Or.inl rfl), pure_intro (Or.inr rfl)⟩

theorem loweringWitness :
    (llvmBarrett65521 65521#32).toNat = 0 ∧
    (22208#64).toNat < 2 ^ 63 ∧ (22208#64).toNat % 4 = 0 ∧
    (llvmMagicDiv22208 22208#64).toNat = 1 := by decide +kernel


open Arm64 Arm64.Process

def wikiMemory : Memory :=
  let m : Memory := AsmCore.Mem.empty
  (m.mapZero 0x10000#64 9).writeBytes 0x10000#64 wikipediaBytes

theorem wikiMemory_read : wikiMemory.readBytes 0x10000#64 9 = wikipediaBytes := by
  decide +kernel

theorem wikiOwned :
    memPool wikiMemory (addrRangeDom 0x10000#64 wikipediaBytes.length) =
      ptsTo 0x10000#64 .full wikipediaBytes := by
  apply memPool_range_rw _ _ _ (by decide)
  intro i hi
  change i < 9 at hi
  have cases9 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases cases9 with h|h|h|h|h|h|h|h|h <;> subst i <;> decide +revert +kernel

theorem concreteCalls :
    (memPool wikiMemory (addrRangeDom 0x10000#64 9) ⊢
      (adler32SliceSpec 0x10000#64 wikipediaBytes).pre wikiRegs) ∧
    (memPool wikiMemory (addrRangeDom 0x10000#64 9) ⊢
      (adler2ComputeSliceNonEmptySpec 0x10000#64 wikipediaBytes).pre wikiRegs) := by
  have eq : memPool wikiMemory (addrRangeDom 0x10000#64 9) = _ := wikiOwned
  rw [eq]
  exact ⟨wikiPre.1, wikiPre.2.1⟩

end VcAdler2Asm
