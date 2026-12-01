import Lean
open Lean

/-! 五つの主定理に届かない宣言の一覧。使われていない宣言を整理するためのもの。読むだけ。

使い方（対象の Lake プロジェクトのフォルダで。ビルド済みであること）：
`lake env lean --run ../study/tools/dead_decls.lean <出力.tsv>`

`Main.lean` の五つの主定理から、型と値（証明の項）が参照する定数をたどり、届く宣言の集合を作る。
`New`・`Lib`・`Main`・`Statements` のモジュールの宣言（自動生成でないもの）のうち、その集合に
入らないものを、名前・モジュール・種類・直接使う宣言の数（届かないものどうしの参照を含む）で出す。
`simp` の補題やインスタンスも、実際に使われていれば証明の項に現れるので、届く側に入る。
注意：`dsimp` が使う `rfl` の補題、展開されて名前が残らない定義、記法やマクロは、項に現れなくても
ビルドに要ることがある。消してよいかは、消してビルドして確かめる。 -/

def roots : List Name := [`riemannHypothesis, `riemannZeta_eq_zero_re, `LFunction_ne_zero_of_half_lt_re,
  `LFunction_eq_zero_re, `LFunction_eq_zero_re_of_isPrimitive]

def autoLast : List String := ["congr_simp", "eq_def", "recOn", "casesOn", "rec", "noConfusion",
  "noConfusionType", "injEq", "sizeOf_spec", "inj", "ctorIdx", "fun_cases_unfolding", "induct",
  "induct_unfolding", "fun_cases", "eq_unfold", "ext", "ext_iff", "mk", "brecOn", "below", "binductionOn"]

/-- 構成子の型の束縛変数の名前（構造体のフィールド名を含む） -/
partial def fieldNames : Expr → List String
  | .forallE n _ b _ => n.toString :: fieldNames b
  | _ => []

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Main, importAll := true}] {} (loadExts := false)
  let names := env.header.moduleNames
  let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map (names[·.toNat]!)
  let ours (n : Name) : Bool := match modOf n with
    | some m => [`New, `Lib, `Main, `Statements].contains m.getRoot | none => false
  -- 届く集合
  let mut seen : NameSet := {}
  let mut todo : Array Name := roots.toArray
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let mut used := ci.getUsedConstantsAsSet
    -- 構造体・帰納型は、構成子と再帰子も一緒に届くものとする
    if let .inductInfo i := ci then
      for c in i.ctors do used := used.insert c
    for u in used.toList do
      if !seen.contains u && ours u then todo := todo.push u
  -- 直接使う宣言の数
  let mut users : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.map₁.toList do
    if !ours n then continue
    for u in ci.getUsedConstantsAsSet.toList do
      if u != n then users := users.insert u (users.getD u 0 + 1)
  let h ← IO.FS.Handle.mk args[0]! .write
  h.putStrLn "name\tmodule\tkind\tdirect_users"
  for (n, ci) in env.constants.map₁.toList do
    if !ours n || n.isInternalDetail || seen.contains n then continue
    if let .str _ last := n then
      if autoLast.contains last then continue
    let kind := match ci with
      | .defnInfo _ => "def" | .thmInfo _ => "thm" | .inductInfo _ => "inductive" | _ => ""
    if kind == "" then continue
    -- 届く宣言の投影・補助として自動で作られたもの（親が届く）は除く
    if seen.contains n.getPrefix then
      if let some (.inductInfo i) := env.find? n.getPrefix then
        if let [c] := i.ctors then
          if let some cinfo := env.find? c then
            if (fieldNames cinfo.type).contains n.getString! then continue
    h.putStrLn s!"{(privateToUserName? n).getD n}\t{(modOf n).get!}\t{kind}\t{users.getD n 0}"
