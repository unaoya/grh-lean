import Lean
open Lean

/-! 結論の先頭が `∃`（または `∃!`）の定理の一覧。存在定理を値の定義に書き換える作業の、
対象の一覧と残りの数を、書き換える側の報告に拠らずに取るためのもの。読むだけ。

使い方（対象の Lake プロジェクトのフォルダで。ビルド済みであること）：
`lake env lean --run ../study/tools/exists_theorems.lean <出力.tsv>`

`New` のモジュールの定理のうち、自動生成でないものについて、引数と仮定（∀、let）を外した
結論が `Exists` か `ExistsUnique` の適用であるものを、名前とモジュールで出す。 -/

partial def concl : Expr → Expr
  | .forallE _ _ b _ => concl b
  | .letE _ _ _ b _ => concl b
  | .mdata _ e => concl e
  | e => e

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Main, importAll := true}] {} (loadExts := false)
  let h ← IO.FS.Handle.mk args[0]! .write
  let names := env.header.moduleNames
  for (n, ci) in env.constants.map₁.toList do
    let .thmInfo _ := ci | continue
    if n.isInternalDetail then continue
    let some idx := env.getModuleIdxFor? n | continue
    let m := names[idx.toNat]!
    -- `Lib` 以外の本体（`New` と、新しい層。`code-quality.md` 7.6）
    if !([`New, `Foundations, `NumberTheory, `Representations, `AutomorphicTheory, `GaloisRepresentations, `KeyTheorems, `LiftTower, `MainProof].contains m.getRoot) then continue
    let c := concl ci.type
    if c.isAppOf ``Exists || c.isAppOf `ExistsUnique then h.putStrLn s!"{n}\t{m}"
