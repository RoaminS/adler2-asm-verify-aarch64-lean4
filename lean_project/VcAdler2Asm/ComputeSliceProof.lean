module
public import VcAdler2Asm.LlvmArith
public import Adler2ComputeSliceDecomp
public import ProofLib.Arm64.VDec.Lift.AbiBridge
public import ProofLib.Arm64.VDec.V2

@[expose] public section
set_option autoImplicit false
namespace VcAdler2Asm

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VDec.IR VDec.Lift VDec.V2 Adler2ComputeSliceDecomp

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev wrapperPC (pl : LinkPlacement) := pl.atomAddr adler2_compute_sliceAtom.id

/-- Step the two CBZ instructions directly. No load of the jump veneer
    is needed when either guard succeeds. -/
theorem guardBranches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hc : ctx ⊢ CodeAtomLoaded adler2_compute_sliceAtom pl)
    (yes : rb.x0 = 0#64 ∨ rb.x1 = 0#64 →
      Reaches onExit (wrapperPC pl + 12#64) (ctx ∗ regsOwn rb ∗ R) post)
    (no : rb.x0 ≠ 0#64 → rb.x1 ≠ 0#64 →
      Reaches onExit (wrapperPC pl + 8#64) (ctx ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (wrapperPC pl) (ctx ∗ regsOwn rb ∗ R) post := by
  have e0 :
      evalPureInstr? (wrapperPC pl + 0#64) (.cbz .W64 false (.gpr 0#5) 12#64) rb =
        some ((if rb.x0 == 0#64 then wrapperPC pl + 12#64 else wrapperPC pl + 4#64), rb) := by
    rw [BitVec.add_zero]
    rfl
  have e1 :
      evalPureInstr? (wrapperPC pl + 4#64) (.cbz .W64 false (.gpr 1#5) 8#64) rb =
        some ((if rb.x1 == 0#64 then wrapperPC pl + 12#64 else wrapperPC pl + 8#64), rb) := by
    change some ((if rb.x1 == 0#64 then wrapperPC pl + 4#64 + 8#64
      else wrapperPC pl + 4#64 + 4#64), rb) = _
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  rw [← BitVec.add_zero (wrapperPC pl)]
  refine step_atom_pure_noReloc (off := 0) (inst := .cbz .W64 false (.gpr 0#5) 12#64) hc (hdec := by decide +kernel)
    (heval := e0) (hcont := ?_)
  split
  · next h => exact yes (.inl (beq_iff_eq.mp h))
  · next h =>
    refine step_atom_pure_noReloc (off := 4) (inst := .cbz .W64 false (.gpr 1#5) 8#64) hc (hdec := by decide +kernel)
      (heval := e1) (hcont := ?_)
    split
    · next h' => exact yes (.inr (beq_iff_eq.mp h'))
    · next h' => exact no (mt beq_iff_eq.mpr h) (mt beq_iff_eq.mpr h')

theorem guardOk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (wrapperPC pl) (CodeAtomLoaded adler2_compute_sliceAtom pl)
      adler2ComputeSliceGuardSpec := by
  refine AbiCallOk.def_iff.mpr fun rb cap _ _ => ?_
  have hc := Entails.refl (CodeAtomLoaded adler2_compute_sliceAtom pl)
  refine guardBranches hc (fun _ => ?_) (fun h0 h1 => ?_)
  · refine step_atom_pure_noReloc (off := 12) (inst := .moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0)
      (rb' := { rb with x0 := 1#64 }) (nextPc := wrapperPC pl + 16#64)
      hc (hdec := by decide +kernel) (heval := ?_) (hcont := ?_)
    · change some (wrapperPC pl + 12#64 + 4#64, { rb with x0 := 1#64 }) = _
      rw [BitVec.add_assoc]
      rfl
    · refine step_atom_pure_noReloc (off := 16) (inst := .ret (.gpr 30#5))
        (rb' := { rb with x0 := 1#64 }) (nextPc := rb.x30)
        hc (hdec := by decide +kernel) (heval := rfl) (hcont := ?_)
      refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
      ipm enter
      ipm goal split
      · rfl
      · ipm goal exists ({ rb with x0 := 1#64 } : MachineRegs)
        ipm goal split
        · exact ({} : CalleeSavedPreserved rb { rb with x0 := 1#64 })
        · dsimp only [adler2ComputeSliceGuardSpec]
          ipm frame!
  · simp only [adler2ComputeSliceGuardSpec, h0, h1, or_self, sepConj_pure_false]
    exact Reaches.false_left _ _ _

def jumpSite : RelocSite :=
  { offset := 8, kind := .jump26,
    target := .atom rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtomId 0, addend := 0 }

theorem wrapperFromLeaf (leaf : Stmt3_Adler32SliceAArch64Ok) :
    Stmt4_Adler2ComputeSliceAArch64Ok := by
  refine ⟨guardOk, ?_⟩
  intro onExit pl buf bs hv
  have hr : relocSiteAt adler2_compute_sliceAtom.relocs 8 = some jumpSite := by
    rw [adler2ComputeSlice_relocs_eq]
    rfl
  have ht : pl.callTarget adler2_compute_sliceAtom.id 8 jumpSite.target =
      pl.targetBase jumpSite.target :=
    callTarget_eq_targetBase_of_noVeneers
      (adler2ComputeSlice_noVen pl (by simpa using hv))
      ⟨jumpSite, hr, .inr rfl, rfl, rfl⟩
  have hw := sepConj_elim_left (CodeAtomLoaded adler2_compute_sliceAtom pl)
    (CodeAtomLoaded rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtom pl)
  refine AbiCallOk.def_iff.mpr fun rb cap hsp hcap => ?_
  refine guardBranches hw (fun h => ?_) (fun _ _ => ?_)
  · refine Reaches.mono_pre ?_ (Reaches.false_left _ _ _)
    dsimp only [adler2ComputeSliceNonEmptySpec]
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans (sepConj_elim_right _ _) ?_
    apply pure_sepConj_elim_left
    intro hp
    rcases hp with ⟨hx, hy, hn, hl, hu, _⟩
    rcases h with h | h
    · exact (hn (hx.symm.trans h)).elim
    · have hlen := congrArg BitVec.toNat (hy.symm.trans h)
      simp only [BitVec.toNat_ofNat] at hlen
      omega
  · refine step_atom_tail_jump26 (off := 8) (spec := adler2ComputeSliceNonEmptySpec buf bs)
      (flavor := .sysv) hw hr (hndef := rfl) (hsp := hsp) (hcap := hcap) (hok := ?_)
    rw [ht]
    simp only [jumpSite, LinkPlacement.targetBase, BitVec.add_zero]
    refine AbiCallOk.mono_ctx (sepConj_elim_right _ _) ?_
    refine AbiCallOk.conseq (spec := adler32SliceSpec buf bs) (Nat.le_refl _)
      ?_ (fun _ _ => Entails.refl _) (leaf onExit pl buf bs)
    intro r
    dsimp only [adler2ComputeSliceNonEmptySpec, adler32SliceSpec]
    apply pure_sepConj_elim_left
    rintro ⟨h0, h1, _, _, hl, hb⟩
    exact pure_sepConj_intro_left ⟨h0,h1,hl,hb⟩ (Entails.refl _)

end VcAdler2Asm
