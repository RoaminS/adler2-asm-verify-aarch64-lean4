/-
Machine code compiled from unmodified oyvindln/adler2 v2.0.1 (0BSD OR MIT OR Apache-2.0).
-/

module

public import ProofLib.Arm64.Core.ObjUnit
public import Arm64.Trusted.Surface.IncludeBytes

/-!
# oyvindln/adler2 v2.0.1 compiled AArch64 ELF machine code — AtomSep.ObjLink Atoms

- **Crate directory**: `/content/vc06c/vc06_proj/Proofs/Build` (build_adler.sh sha256:2fdc17b6425f3a47, ../../crate/Cargo.toml sha256:ef10d822f7e90264, ../../crate/src/lib.rs sha256:5c5eb567320fac36)
- **Object `adler2_ffi_9e30f40bfc829d40.o` (archive)**: archive `build/libadler2_ffi.a` member `adler2_ffi-9e30f40bfc829d40.o`, 2160 bytes, sha256 df6cb9aa4e515d053d50b7934e969363d9ec0df5d31af13f67f6f33654a370f4; 3 sections (`.text`, `.text.adler2_compute_slice`, `.text._RNvCs3GHKI0D0HqD_6adler213adler32_slice`), 10 symbols, 1 relocations
- **Externs**: 0 functions, 0 objects, 0 TLS; definitions looked up in 0 dependency rlibs and 0 sysroot rlibs
- **Toolchain**: rustc 1.98.1 (48a229cea 2026-09-01) / binary: rustc / commit-hash: 48a229ceaefd4985c50990b14116b6d856af0985 / commit-date: 2026-09-01 / host: x86_64-unknown-linux-gnu / release: 1.98.1 / LLVM version: 22.1.8
- **Exporter (TCB)**: `tools/elf2lean/src/{trusted_common,trusted_extractor}` sha256 f5cb2096281e9740c4ff20858405b659b270776d7361a8d503fd02a3a4ce1b51
- **Translation config**: `../../vc06_proj/Proofs/Build/adler_atoms.toml` sha256 57fcee01db89318f93d8f04db2348bed2dba9d5cbae908423b2f139b6b0c1c7d
- **Command (build script `build_adler.sh`)**: `CFLAGS='-target aarch64-linux-musl -mcpu=generic -O2 -g0 -fno-pic -fno-pie -fno-stack-protector -fno-asynchronous-unwind-tables -fno-unwind-tables -fno-vectorize -fno-slp-vectorize -fno-jump-tables -fno-common -ffunction-sections -fdata-sections -fno-ident' CXXFLAGS='-target aarch64-linux-musl -mcpu=generic -O2 -g0 -fno-pic -fno-pie -fno-stack-protector -fno-asynchronous-unwind-tables -fno-unwind-tables -fno-vectorize -fno-slp-vectorize -fno-jump-tables -fno-common -ffunction-sections -fdata-sections -fno-ident -std=c++17 -fno-exceptions -fno-rtti -fno-threadsafe-statics -fno-c++-static-destructors -fno-aligned-allocation' sh build_adler.sh`
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000
set_option compiler.extract_closed false

namespace VcAdler2Asm

@[expose] def adler2_compute_sliceAtomId : AtomSep.ObjLink.AtomId := ⟨"adler2_ffi_9e30f40bfc829d40", 1⟩
@[expose] def rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtomId : AtomSep.ObjLink.AtomId := ⟨"adler2_ffi_9e30f40bfc829d40", 2⟩

@[expose] def adler2_compute_sliceAtom : AtomSep.ObjLink.CodeAtom :=
  { id := adler2_compute_sliceAtomId
    debugName := ".text.adler2_compute_slice"
    align := 4
    bytes := [0x60#8, 0x00#8, 0x00#8, 0xb4#8, 0x41#8, 0x00#8, 0x00#8, 0xb4#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8, 0x20#8, 0x00#8, 0x80#8, 0x52#8,
      0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := [
      { offset := 0x8, kind := .jump26, target := .atom rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtomId 0, addend := 0 }
    ]  }

@[expose] def rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtom : AtomSep.ObjLink.CodeAtom :=
  { id := rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtomId
    debugName := ".text._RNvCs3GHKI0D0HqD_6adler213adler32_slice"
    align := 4
    bytes := include_bytes% "Adler2Atoms.bin" 0 740
    relocs := []  }

@[expose] def adler2_compute_sliceExport : AtomSep.ObjLink.ExportDef :=
  { name := "adler2_compute_slice", atom := adler2_compute_sliceAtomId, offset := 0, weak := false }

end VcAdler2Asm
end
