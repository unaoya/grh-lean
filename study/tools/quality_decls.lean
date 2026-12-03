import Lean
open Lean

/-! コードの品質の約束（code-quality.md の第 2 節）のうち、宣言の型と値から機械で拾える候補の一覧。読むだけ。

使い方（対象の Lake プロジェクトのフォルダで。ビルド済みであること）：
`lake env lean --run ../study/tools/quality_decls.lean <出力.tsv>`

`New`・`Lib` のモジュールの宣言（自動生成でないもの）のうち、次のどれかに当たるものを、
名前・モジュール・種類・項目 で出す（一つの宣言が複数の項目に当たれば、複数の行）。

* `concl_exists`：定理の結論（引数と仮定を外したもの）が `Exists`・`ExistsUnique`
* `concl_nonempty`：定理の結論が `Nonempty`
* `concl_bijective`：定理の結論が `Function.Bijective`・`Function.Injective ∧ Function.Surjective` の形
* `def_uses_choice`：定義の値が、存在から値を取り出す定数（`Classical.choose`、`Exists.choose`、
  `Classical.epsilon`、`Classical.indefiniteDescription`、`Classical.arbitrary`、`Nonempty.some`、
  `Classical.choice`）を直接使う
* `def_no_univ`：定義・構造体が、型の引数を持つのに、宇宙の変数を一つも持たない（`Type` に固定している見込み）
* `thm_uses_sorry`：`sorryAx` を使う（0 のはず）
-/

partial def concl : Expr → Expr
  | .forallE _ _ b _ => concl b
  | .letE _ _ _ b _ => concl b
  | .mdata _ e => concl e
  | e => e

def choiceConsts : List Name :=
  [``Classical.choose, `Exists.choose, `Classical.epsilon, `Classical.indefiniteDescription,
   `Classical.arbitrary, `Nonempty.some, ``Classical.choice]

/-- 引数の型に `Sort`（`Type`）が現れるか。 -/
partial def hasTypeBinder : Expr → Bool
  | .forallE _ t b _ => t.isSort || hasTypeBinder b
  | .mdata _ e => hasTypeBinder e
  | _ => false

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Main, importAll := true}] {} (loadExts := false)
  let h ← IO.FS.Handle.mk args[0]! .write
  h.putStrLn "name\tmodule\tkind\titem"
  let names := env.header.moduleNames
  for (n, ci) in env.constants.map₁.toList do
    if n.isInternalDetail then continue
    let some idx := env.getModuleIdxFor? n | continue
    let m := names[idx.toNat]!
    if !([`New, `Lib, `Foundations, `NumberTheory, `Representations, `AutomorphicTheory, `GaloisRepresentations, `KeyTheorems, `LiftTower, `MainProof].contains m.getRoot) then continue
    let put (kind item : String) : IO Unit := h.putStrLn s!"{n}\t{m}\t{kind}\t{item}"
    match ci with
    | .thmInfo v =>
      let c := concl ci.type
      if c.isAppOf ``Exists || c.isAppOf `ExistsUnique then put "thm" "concl_exists"
      if c.isAppOf ``Nonempty then put "thm" "concl_nonempty"
      if c.isAppOf `Function.Bijective then put "thm" "concl_bijective"
      if c.isAppOf ``And then
        let a := c.getAppArgs
        if a.size == 2 && a[0]!.isAppOf `Function.Injective && a[1]!.isAppOf `Function.Surjective then
          put "thm" "concl_bijective"
      if v.value.getUsedConstantsAsSet.contains ``sorryAx then put "thm" "thm_uses_sorry"
    | .defnInfo v =>
      let used := v.value.getUsedConstantsAsSet
      if choiceConsts.any used.contains then put "def" "def_uses_choice"
      if v.levelParams.isEmpty && hasTypeBinder ci.type then put "def" "def_no_univ"
    | .inductInfo v =>
      if v.levelParams.isEmpty && hasTypeBinder ci.type then put "structure" "def_no_univ"
    | _ => pure ()
