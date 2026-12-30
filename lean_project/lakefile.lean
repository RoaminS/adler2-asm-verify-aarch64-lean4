module
public import Lake
open Lake DSL

package VcAdler2Asm where
  version := v!"0.1.0"
  weakLeanArgs := #["-M", "12288", "-j4"]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

require «prooflib-arm64» from git
  "https://github.com/google-deepmind/code-verification.git" @
  "76067a45825786c531918c8c0d7d53ee68f5d395" / "asm-verify/ProofLib/Arm64"

@[default_target] lean_lib Adler2Atoms
@[default_target] lean_lib Adler2ComputeSliceDecomp
@[default_target] lean_lib Adler32SliceDecomp
@[default_target] lean_lib VcAdler2Asm
@[default_target] lean_lib Solution

/-- Lake uses explicit per-module paths. Standalone Lean resolves the whole
    ProofLib namespace at the first directory on LEAN_PATH. Make the second
    package's built Arm64 subtree visible there too, without copying oleans.
    Only missing links inside the dependency build cache may be created. -/
@[default_target]
target standaloneImports pkg : Unit := do
  let some lib := pkg.findLeanLib? `Solution
    | error "Missing Solution library"
  let job ← lib.elabArts.fetch
  job.mapM fun _ => do
    let root := pkg.dir / ".lake/packages/prooflib-arm64/asm-verify/ProofLib"
    let src := root / "Arm64/.lake/build/lib/lean/ProofLib"
    let dst := root / "Core/.lake/build/lib/lean/ProofLib"
    for item in ← src.readDir do
      let name := item.fileName
      if name == "Arm64" || name.startsWith "Arm64." then
        let dest := dst / name
        let original ← IO.FS.realPath item.path
        unless ← dest.pathExists do
          discard <| IO.Process.run {cmd := "ln", args := #["-s", original.toString, dest.toString]}
        unless (← IO.FS.realPath dest) == original do
          error s!"Conflicting ProofLib import {name}"
    unless ← (dst / "Arm64.olean").pathExists do
      error "Missing compiled Arm64 module"
    return ()

/-- Optional smoke test using the same standalone import path as a downstream
    Lean process. The default library build does not run this test. -/
target checkImports pkg : Unit := do
  let job ← pkg.fetchTargetJob `standaloneImports
  job.mapM fun _ => do
    let res ← IO.Process.output {cmd := "lake", args := #["env", "lean", "CheckImports.lean"], cwd := some pkg.dir}
    if res.exitCode != 0 then
      error (res.stdout ++ res.stderr)
    logInfo res.stdout
    return ()
