import Lean
open Lean

/-! 名前空間の候補が、もう使われているかを確かめる（読むだけ）。フォルダを合わせる作業で、主題の名前を一番外の
名前空間にする前に使う。

使い方（対象の Lake プロジェクトのフォルダで。ビルド済みであること）：
`lake env lean --run ../study/tools/namespace_taken.lean <候補の名前> [<候補の名前> …]`

候補ごとに、その名前で始まる宣言（その名前そのものの宣言と、その名前空間の中の宣言）を、本体（`Lib`・`New`・
新しい層）と、外（Mathlib など）に分けて数え、外のものは例を三つ出す。外に在れば、名前空間に使うと、取り違えや、
意図しない所に補題が付くことが起こり得る。 -/

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Main, importAll := true}] {} (loadExts := false)
  let names := env.header.moduleNames
  let own : List Name := [`New, `Lib, `Main, `Statements, `Foundations, `NumberTheory, `Representations,
    `AutomorphicTheory, `GaloisRepresentations, `KeyTheorems, `LiftTower, `MainProof]
  for a in args do
    let c := a.toName
    let mut inside := 0
    let mut outside := 0
    let mut ex : Array Name := #[]
    for (n, _) in env.constants.map₁.toList do
      if n.isInternalDetail then continue
      if !(c.isPrefixOf n) then continue
      let some idx := env.getModuleIdxFor? n | continue
      if own.contains names[idx.toNat]!.getRoot then inside := inside + 1
      else
        outside := outside + 1
        if ex.size < 3 then ex := ex.push n
    IO.println s!"{a}\t本体 {inside}\t外 {outside}\t{ex.toList}"
