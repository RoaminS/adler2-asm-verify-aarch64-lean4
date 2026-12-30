/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.VDec.Lift.FnSound
public import ProofLib.Arm64.VDec.Lift.FnCert
public import Adler2Atoms

/-!
# Decompiled `LowIR` + Translation Certificate for `adler2ComputeSlice` (`.text.adler2_compute_slice`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Adler2ComputeSliceDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VcAdler2Asm

-- SymId 0: atom:rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtomId (2 args -> 1 rets)

private def adler2ComputeSlice_blkBytes_0 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def adler2ComputeSlice_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0xc#64 } }

private def adler2ComputeSlice_blkBytes_1 : List (BitVec 8) :=
  [0x41#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def adler2ComputeSlice_blk_1 : FnMachBlock :=
  { startOff := 4,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x8#64 } }

private def adler2ComputeSlice_blkBytes_2 : List (BitVec 8) :=
  [0x00#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def adler2ComputeSlice_blk_2 : FnMachBlock :=
  { startOff := 8,
    insts := [
    ],
    term := some { inst := .b 0x0#64, reloc := .jump26 0 (.atom rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtomId 0) 2 } }

private def adler2ComputeSlice_blkBytes_3 : List (BitVec 8) :=
  [0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def adler2ComputeSlice_blk_3 : FnMachBlock :=
  { startOff := 12,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x1#16 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def adler2ComputeSliceMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.atom rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtomId 0, 2, 1)],
    blocks := [adler2ComputeSlice_blk_0, adler2ComputeSlice_blk_1, adler2ComputeSlice_blk_2, adler2ComputeSlice_blk_3] }

@[expose] def adler2ComputeSliceHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1)
@[expose] def adler2ComputeSlice_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 1) 3 [] 1 [0, 1] }

-- Block 1 (%0=x1, %1=x0)
@[expose] def adler2ComputeSlice_ir_1 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 1) 3 [] 2 [0, 1] }

-- Block 2 (%0=x0, %1=x1)
@[expose] def adler2ComputeSlice_ir_2 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .tailCall 0 [1, 0] }

-- Block 3 (no params)
@[expose] def adler2ComputeSlice_ir_3 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0x1#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .ret [0] }

@[expose] def adler2ComputeSliceIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := [adler2ComputeSlice_ir_0, adler2ComputeSlice_ir_1, adler2ComputeSlice_ir_2, adler2ComputeSlice_ir_3] }

private def adler2ComputeSliceBlockOffs : List Nat := [0, 4, 8, 12]

private def adler2ComputeSliceChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], adler2ComputeSlice_blkBytes_0), ([], adler2ComputeSlice_blkBytes_1), ([], adler2ComputeSlice_blkBytes_2), ([], adler2ComputeSlice_blkBytes_3)]

private def adler2ComputeSliceTail : List (BitVec 8) := []

private theorem adler2ComputeSlice_meta_ok :
    checkFnCertMeta adler2_compute_sliceAtom adler2ComputeSliceMachCFG adler2ComputeSliceHints adler2ComputeSliceIR adler2ComputeSliceChunks adler2ComputeSliceTail adler2ComputeSliceBlockOffs = true := by
  decide +kernel

private theorem adler2ComputeSlice_blk0_mach :
    checkFnMachBlockBytes adler2_compute_sliceAtom.relocs adler2ComputeSlice_blkBytes_0 adler2ComputeSlice_blk_0 = true := by
  decide +kernel
private theorem adler2ComputeSlice_blk0_lift :
    (liftFnBlockFast adler2ComputeSliceBlockOffs adler2ComputeSliceHints 0 adler2ComputeSlice_blk_0 == some adler2ComputeSlice_ir_0) = true := by
  decide +kernel
private theorem adler2ComputeSlice_blk1_mach :
    checkFnMachBlockBytes adler2_compute_sliceAtom.relocs adler2ComputeSlice_blkBytes_1 adler2ComputeSlice_blk_1 = true := by
  decide +kernel
private theorem adler2ComputeSlice_blk1_lift :
    (liftFnBlockFast adler2ComputeSliceBlockOffs adler2ComputeSliceHints 1 adler2ComputeSlice_blk_1 == some adler2ComputeSlice_ir_1) = true := by
  decide +kernel
private theorem adler2ComputeSlice_blk2_mach :
    checkFnMachBlockBytes adler2_compute_sliceAtom.relocs adler2ComputeSlice_blkBytes_2 adler2ComputeSlice_blk_2 = true := by
  decide +kernel
private theorem adler2ComputeSlice_blk2_lift :
    (liftFnBlockFast adler2ComputeSliceBlockOffs adler2ComputeSliceHints 2 adler2ComputeSlice_blk_2 == some adler2ComputeSlice_ir_2) = true := by
  decide +kernel
private theorem adler2ComputeSlice_blk3_mach :
    checkFnMachBlockBytes adler2_compute_sliceAtom.relocs adler2ComputeSlice_blkBytes_3 adler2ComputeSlice_blk_3 = true := by
  decide +kernel
private theorem adler2ComputeSlice_blk3_lift :
    (liftFnBlockFast adler2ComputeSliceBlockOffs adler2ComputeSliceHints 3 adler2ComputeSlice_blk_3 == some adler2ComputeSlice_ir_3) = true := by
  decide +kernel

theorem adler2ComputeSlice_decompiled :
    checkFnDecompiled adler2_compute_sliceAtom adler2ComputeSliceMachCFG adler2ComputeSliceHints adler2ComputeSliceIR = true :=
  checkFnDecompiled_of_perBlock adler2ComputeSliceChunks adler2ComputeSliceTail adler2ComputeSliceBlockOffs adler2ComputeSlice_meta_ok
    (.cons adler2ComputeSlice_blk0_mach (.cons adler2ComputeSlice_blk1_mach (.cons adler2ComputeSlice_blk2_mach (.cons adler2ComputeSlice_blk3_mach .nil))))
    (.cons adler2ComputeSlice_blk0_lift (.cons adler2ComputeSlice_blk1_lift (.cons adler2ComputeSlice_blk2_lift (.cons adler2ComputeSlice_blk3_lift .nil))))

theorem adler2ComputeSlice_all64 : adler2ComputeSliceHints.allBlockIn64 = true := by
  decide +kernel

theorem adler2ComputeSlice_relocs_eq : adler2_compute_sliceAtom.relocs = [{ offset := 0x8, kind := .jump26, target := .atom rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtomId 0, addend := 0 }] := rfl

theorem adler2ComputeSlice_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x8], pl.veneerAt adler2_compute_sliceAtom.id off = none) :
    ∀ r ∈ adler2_compute_sliceAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt adler2_compute_sliceAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (adler2_compute_sliceAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x8].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem adler2ComputeSlice_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt adler2_compute_sliceAtom.id off = none)
    (hoffs : (adler2_compute_sliceAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ adler2_compute_sliceAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt adler2_compute_sliceAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Adler2ComputeSliceDecomp
