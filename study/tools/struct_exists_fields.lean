import Lean
open Lean

/-! フィールドに存在命題を持つ構造体の一覧と、それに触れているファイル。「〜である」という述語の
構造体の中の `∃` を、値を持つ形に直す作業の、対象と割り振りを決めるためのもの。読むだけ。

使い方（対象の Lake プロジェクトのフォルダで。ビルド済みであること）：
`lake env lean --run ../study/tools/struct_exists_fields.lean <構造体の出力.tsv> <触れる宣言の出力.tsv>`

構造体：`New` のモジュールで定義された、構成子が一つの帰納型のうち、フィールド（構成子の引数のうち
型の引数でないもの）の型の結論が `∃`・`∃!` であるものを一つ以上持つもの。列は、名前・モジュール・
Prop の構造体か・フィールドの数・存在のフィールドの名前（空白区切り）。
触れる宣言：その構造体の型か構成子を、型か値で参照している宣言（自動生成は親に寄せる）。列は、
構造体・宣言・モジュール・作る側か（構成子を参照していれば true）。 -/

partial def concl : Expr → Expr
  | .forallE _ _ b _ => concl b
  | .letE _ _ _ b _ => concl b
  | .mdata _ e => concl e
  | e => e

partial def owner (n : Name) : Name :=
  if n.isInternalDetail && !n.getPrefix.isAnonymous then owner n.getPrefix else n

partial def fields (numParams : Nat) : Nat → Expr → List (Name × Expr)
  | i, .forallE n t b _ => if i < numParams then fields numParams (i+1) b else (n, t) :: fields numParams (i+1) b
  | _, _ => []

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Main, importAll := true}] {} (loadExts := false)
  let names := env.header.moduleNames
  let modOf (n : Name) : Name := ((env.getModuleIdxFor? n).map (names[·.toNat]!)).getD .anonymous
  let hs ← IO.FS.Handle.mk args[0]! .write
  let hu ← IO.FS.Handle.mk args[1]! .write
  hs.putStrLn "struct\tmodule\tis_prop\tn_fields\texists_fields"
  hu.putStrLn "struct\tdecl\tmodule\tbuilds"
  let mut targets : Std.HashMap Name Name := {}   -- 型 → 構成子
  for (n, ci) in env.constants.map₁.toList do
    let .inductInfo i := ci | continue
    if (modOf n).getRoot != `New then continue
    let [c] := i.ctors | continue
    let some cinfo := env.find? c | continue
    let fs := fields i.numParams 0 cinfo.type
    let ex := fs.filter fun (_, t) => let k := concl t; k.isAppOf ``Exists || k.isAppOf `ExistsUnique
    if ex.isEmpty then continue
    let isProp := (concl ci.type).isProp
    hs.putStrLn s!"{n}\t{modOf n}\t{isProp}\t{fs.length}\t{" ".intercalate (ex.map (·.1.toString))}"
    targets := targets.insert n c
  let mut seen : Std.HashSet (Name × Name) := {}
  let mut builds : Std.HashSet (Name × Name) := {}
  for (n, ci) in env.constants.map₁.toList do
    let r := (modOf n).getRoot
    if r != `New && r != `Lib && r != `Main then continue
    let o := owner n
    for u in ci.getUsedConstantsAsSet.toList do
      if targets.contains u && owner u != o && o.getPrefix != u then seen := seen.insert (u, o)
      -- 構成子の参照
      if let .str p "mk" := u then
        if targets.contains p && o.getPrefix != p then
          seen := seen.insert (p, o); builds := builds.insert (p, o)
  for (s, d) in seen.toList do
    hu.putStrLn s!"{s}\t{d}\t{modOf d}\t{builds.contains (s, d)}"
