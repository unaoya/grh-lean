import Lean
open Lean

/-! 名前空間の持ち主（`A.B` という宣言）と、その名前空間の中の宣言（`A.B.c`）の関係を調べる（読むだけ）。
フォルダを合わせる作業（名前空間の付け替え）で、「構造体・定義に付く補題」（ドットで引くためのもの）と、
「たまたま同じ名前の、無関係な名前空間」を見分ける材料。

使い方（対象の Lake プロジェクトのフォルダで。ビルド済みであること）：
`lake env lean --run ../study/tools/owner_mentions.lean <出力.tsv>`

本体（`Lib`・`New`・新しい層）の宣言のうち、自動生成でなく、名前の途中の接頭辞に、宣言（持ち主）が在るものについて、
一行：宣言の名前、モジュール、一番長い持ち主、持ち主のモジュール、持ち主の種類、宣言が持ち主を使うか（`type`＝型に
現れる、`value`＝定義の値にだけ現れる、`no`＝現れない）。定理の証明は、見ない。private な名前は、利用者が書いた名前で見る。 -/

def own : List Name := [`New, `Lib, `Main, `Statements, `Foundations, `NumberTheory, `Representations,
  `AutomorphicTheory, `GaloisRepresentations, `KeyTheorems, `LiftTower, `MainProof]

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Main, importAll := true}] {} (loadExts := false)
  let names := env.header.moduleNames
  let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map fun i => names[i.toNat]!
  let h ← IO.FS.Handle.mk args[0]! .write
  h.putStrLn "name\tmodule\towner\towner_module\towner_kind\tmentions"
  -- 利用者が書いた名前 → 定数（private も）
  let mut byUser : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in env.constants.map₁.toList do
    let some m := modOf n | continue
    if !own.contains m.getRoot then continue
    let u := (privateToUserName? n).getD n
    if u.isInternalDetail then continue
    byUser := byUser.insert u ci
  for (u, ci) in byUser.toList do
    -- 一番長い、宣言である接頭辞
    let mut p := u.getPrefix
    let mut owner : Option (Name × ConstantInfo) := none
    while !p.isAnonymous do
      if let some oc := byUser[p]? then
        owner := some (p, oc)
        break
      p := p.getPrefix
    let some (o, oc) := owner | continue
    let inType := ci.type.getUsedConstantsAsSet.contains oc.name
    let inValue := match ci with
      | .defnInfo d => d.value.getUsedConstantsAsSet.contains oc.name
      | _ => false
    let kind := match oc with
      | .inductInfo _ => "inductive" | .defnInfo _ => "def" | .thmInfo _ => "thm" | .ctorInfo _ => "ctor"
      | _ => "other"
    let m := (modOf ci.name).getD .anonymous
    let om := (modOf oc.name).getD .anonymous
    h.putStrLn s!"{u}\t{m}\t{o}\t{om}\t{kind}\t{if inType then "type" else if inValue then "value" else "no"}"
