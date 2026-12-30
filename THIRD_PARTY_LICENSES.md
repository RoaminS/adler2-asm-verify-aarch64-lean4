# Third-Party Licenses & Attribution

## `oyvindln/adler2` v2.0.1 (`0BSD OR MIT OR Apache-2.0`)
- **Upstream repository:** `https://github.com/oyvindln/adler2`
- **Pinned commit:** `89a031a0f42eeff31c70dc598b398cbf31f1680f` (`src/adler2/` included unmodified)
- **License:** Dual/tri-licensed `0BSD OR MIT OR Apache-2.0` (Copyright Jonas Schievink, oyvindln).

## Google DeepMind `code-verification` v0.6.0 / `asm-verify` v0.96.3 (`Apache-2.0`)
- **Upstream repository:** `https://github.com/google-deepmind/code-verification`
- **Pinned commit:** `76067a45825786c531918c8c0d7d53ee68f5d395` (`subDir = "asm-verify/ProofLib/Arm64"`, including vendored `iris-lean`)
- **Tools used for atom extraction and decompilation:** `tools/elf2lean`, `tools/arm64-decompile --v2`
- **License:** Apache License 2.0 (Copyright Google LLC).

## Companion Rust MIR Verification
- **Source-level Rust MIR verification of the same `adler2` v2.0.1 crate:** `https://github.com/RoaminS/adler2-aeneas-verified-lean4` (via `Charon + Aeneas`).
