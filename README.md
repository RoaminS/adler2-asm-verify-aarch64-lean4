# Adler-32 from Rust to AArch64

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25813904.svg)](https://doi.org/10.5281/zenodo.25813904)

This project studies the scalar implementation in
[adler2 2.0.1](https://github.com/oyvindln/adler2/tree/89a031a0f42eeff31c70dc598b398cbf31f1680f).
The companion repository [`adler2-aeneas-verified-lean4`](https://github.com/RoaminS/adler2-aeneas-verified-lean4) studies Rust MIR via Aeneas. This repository starts with the
instructions in an archived AArch64 ELF object. Both use a byte-by-byte
Adler-32 specification. Each result has its own trust boundary. There is
no formal compiler-correctness theorem connecting the two builds.

## Reproduce the checks

On a Linux build worker with Python 3.10+, rustc, Git, ln and the pinned
Lean 4.37.0 toolchain, run this command from the project root.

```sh
python3 -I -B deliverable/differential_check.py && (cd lean_project && lake build checkImports)
```

The Python step reads the archive and both text sections, verifies the
tail-call relocation and matches all 190 instruction words to the
disassembly. It checks 4,105 Barrett reductions and 4,104 divisions and
compares 1,024 native Rust FFI results with zlib. It also checks the guard
paths and four mutations. The host test recompiles the Rust function.
It does not execute the archived ELF.

The Lake step builds [Solution.lean](lean_project/Solution.lean) and
prints the axioms of the five declarations, the missing-guard counterexample
and the concrete memory witness. The first build fetches the dependencies.
The two upstream packages share the ProofLib namespace. The
`standaloneImports` target links the compiled Arm64 subtree and its companion
files into the first namespace directory in the dependency build cache.
It checks that existing paths resolve to the original build products.

## How the proof works

The artifact was produced with rustc 1.98.1 and LLVM 22.1.8 using
`-O -C target-feature=-neon`. The pinned engine is
[code-verification v0.6.0](https://github.com/google-deepmind/code-verification/tree/76067a45825786c531918c8c0d7d53ee68f5d395/asm-verify) (`asm-verify` v0.96.3).

* The reference adds each byte to A, then adds the new A to B, starting
  at (1, 0). Both sums are reduced modulo 65,521.
* The machine processes groups of four bytes. For a prefix of length n
  divisible by four, number the lanes from 0 to 3. With lane sums aᵢ
  and accumulated lane sums bᵢ, A is congruent to 1 + Σaᵢ and B to
  n + 4Σbᵢ − Σi·aᵢ. The correction accounts for each byte's position.
* After 5,552 groups, or 22,208 bytes, the routine reduces every lane.
  The worst second sum from reduced inputs is 4,294,690,200. One more
  group can exceed 32 bits. The final zero to three bytes run separately.
* The leaf proof uses the checked decompilation of 15 blocks. The wrapper
  proof steps the guards and composes the relocated branch with the
  leaf guarantee. A null pointer or zero length returns 1.

See [TRUST.md](TRUST.md) for what the ABI guarantees assume and exclude.

## Companion Rust MIR Proof

The companion repository [`adler2-aeneas-verified-lean4`](https://github.com/RoaminS/adler2-aeneas-verified-lean4) verifies the same unmodified `oyvindln/adler2` v2.0.1 crate at the Rust MIR level via Charon and Aeneas (including arbitrary `Adler32` states, streaming resumption, and `NMAX = 5552` sharpness).
