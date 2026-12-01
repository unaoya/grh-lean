import Lean
open Lean

/-! 宣言ごとに、それを使っている宣言がどのフォルダにあるか。並列の作業で、持ち場（フォルダの組）を
またいで使われている宣言（境界の宣言）を取り出すためのもの。読むだけ。

使い方（対象の Lake プロジェクトのフォルダで。ビルド済みであること）：
`lake env lean --run ../study/tools/decl_users.lean <出力.tsv>`

`New`・`Lib` のモジュールの宣言（自動生成でないもの）について、名前・モジュール・種類・
主張（型）で使っている側のフォルダ（空白区切り）・証明や定義の中身で使っている側のフォルダを出す。
フォルダは、モジュール名の先頭の二つ（`New.Spanning`、`Lib.Weil` など）。自分のフォルダも含む。
自動生成の補助の宣言（`_proof_1` など）からの参照は、親の宣言からの参照として数える。 -/

partial def owner (n : Name) : Name :=
  if n.isInternalDetail && !n.getPrefix.isAnonymous then owner n.getPrefix else n

def folder (m : Name) : String :=
  match m.components with
  | a :: b :: _ => s!"{a}.{b}"
  | [a] => a.toString
  | [] => ""

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Main, importAll := true}] {} (loadExts := false)
  let names := env.header.moduleNames
  let modOf (n : Name) : Name := ((env.getModuleIdxFor? n).map (names[·.toNat]!)).getD .anonymous
  let ours (n : Name) : Bool := let r := (modOf n).getRoot; r == `New || r == `Lib || r == `Main
  let mut tu : Std.HashMap Name (Std.HashSet String) := {}
  let mut vu : Std.HashMap Name (Std.HashSet String) := {}
  for (n, ci) in env.constants.map₁.toList do
    if !ours n then continue
    let f := folder (modOf n)
    let me := owner n
    for u in ci.type.getUsedConstantsAsSet.toList do
      if u != me then tu := tu.insert u ((tu.getD u {}).insert f)
    let val : Option Expr := match ci with
      | .defnInfo d => some d.value | .thmInfo t => some t.value | .opaqueInfo o => some o.value | _ => none
    if let some v := val then
      for u in v.getUsedConstantsAsSet.toList do
        if u != me then vu := vu.insert u ((vu.getD u {}).insert f)
  let h ← IO.FS.Handle.mk args[0]! .write
  h.putStrLn "name\tmodule\tkind\tstatement_user_folders\tbody_user_folders"
  for (n, ci) in env.constants.map₁.toList do
    if !ours n || n.isInternalDetail then continue
    let kind := match ci with
      | .defnInfo _ => "def" | .thmInfo _ => "thm" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor"
      | .opaqueInfo _ => "opaque" | _ => ""
    if kind == "" then continue
    let a := " ".intercalate ((tu.getD n {}).toList)
    let b := " ".intercalate ((vu.getD n {}).toList)
    h.putStrLn s!"{n}\t{modOf n}\t{kind}\t{a}\t{b}"
