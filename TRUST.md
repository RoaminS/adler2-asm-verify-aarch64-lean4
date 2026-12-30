# Trust boundary

The target is one AArch64 ELF relocatable object, built from adler2 2.0.1
and an FFI wrapper. Its checksum routine is 740 bytes. Its wrapper is 20
bytes with a JUMP26 relocation at offset 8. The object is in a static archive.

## What Lean checks

* The two arithmetic statements concern the reciprocal formulas in Spec.
* The two AbiCallOk statements concern loaded atoms under the engine's
  SysV ABI model. The leaf and nonempty path require 48 bytes of stack
  capacity and full ownership of the input bytes. They return that ownership
  and specify the low 32 bits of x0. Ownership also constrains valid addresses.
* The null or empty path needs no input bytes. The nonempty path assumes
  no veneer at offset 8. The guard path makes no such assumption.
* The fifth statement checks sizes, Wikipedia, three mutant inequalities
  and a constant identity. A separate theorem covers M4 at the level of
  the guard decisions. A concrete witness maps and reads the nine bytes
  of Wikipedia and supplies them to both buffer preconditions.

## Trusted components and scope

Trust the Lean 4.37.0 kernel and its standard logical foundations
(propext, Classical.choice, Quot.sound), the stated RFC fold and ABI
definitions, the Arm64.Trusted ISA/process model and its correspondence to
hardware, and the trusted elf2lean extractor and byte inclusion boundary.
The import chain uses code-verification v0.6.0 (asm-verify v0.96.3). VDec certificates are checked
against the atoms. The generator and proof tactics supply proof terms.
The build assumes faithful loading of the pinned libraries and compiled
modules. The Lake namespace links point to those same build products.

rustc, LLVM, Charon and Aeneas are outside the machine-code proof TCB.
This says nothing about whether another build produces the same object.
The mapping from the source release to this object rests on provenance
and separate testing. The native oracle compares Rust with zlib and
checks the archive, instruction words and relocation independently.
The NOP experiment models wrapper control flow only.

Full static ELF linking and a process-level ElfRunsTo proof from _start
remain future work. The interface assumes loaded code, correct placement
and caller resources. Timing, side channels and hardware faults are outside
scope. The checks apply only to the specified object and contracts.
