module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import VcAdler2Asm

@[expose] public section
namespace VcAdler2Asm

theorem vc06_llvm_barrett_65521_exact : VcAdler2Asm.Stmt1_LlvmBarrett65521Exact :=
  barrettExact

theorem vc06_llvm_magic_div_22208_exact : VcAdler2Asm.Stmt2_LlvmMagicDiv22208Exact :=
  magicExact

theorem vc06_adler32_slice_aarch64_ok : VcAdler2Asm.Stmt3_Adler32SliceAArch64Ok :=
  leafOk

theorem vc06_adler2_compute_slice_aarch64_ok : VcAdler2Asm.Stmt4_Adler2ComputeSliceAArch64Ok :=
  wrapperFromLeaf vc06_adler32_slice_aarch64_ok

theorem vc06_binary_bug_injection_and_wiki_cert :
    VcAdler2Asm.Stmt5_BinaryBugInjectionAndWikiCert :=
  binaryChecks

end VcAdler2Asm
