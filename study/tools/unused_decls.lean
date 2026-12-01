import Lean
open Lean

/-! だれにも使われていない宣言の一覧。書き換えのあとに、役目の無くなった定理を探すためのもの。読むだけ。

使い方（対象の Lake プロジェクトのフォルダで。ビルド済みであること）：
`lake env lean --run ../study/tools/unused_decls.lean <出力.tsv>`

`New`・`Main` のモジュールの宣言（自動生成でないもの）について、その宣言を型か値で直接参照している
ほかの宣言の数を数え、0 のものを、名前・モジュール・種類で出す。自動生成の補助の宣言
（`_proof_1`、`match_1`、`eq_1` など）は親の宣言に寄せて数える（親の中からの参照は数えない）。
注意：`@[simp]` などの属性や型クラスの解決を通して使われるものは、ここでは「使われていない」に入る。
主定理のように、外に見せるための宣言も入る。消してよいかは、一つずつ見て決める。 -/

partial def owner (n : Name) : Name :=
  let n := (privateToUserName? n).getD n
  if n.isInternalDetail && !n.getPrefix.isAnonymous then owner n.getPrefix else n

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Main, importAll := true}] {} (loadExts := false)
  let names := env.header.moduleNames
  let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map (names[·.toNat]!)
  let ours (n : Name) : Bool := match modOf n with
    | some m => m.getRoot == `New || m.getRoot == `Main | none => false
  let mut users : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.map₁.toList do
    if !ours n then continue
    let me := owner n
    let mut seen : NameSet := {}
    for u in ci.getUsedConstantsAsSet.toList do
      let o := owner u
      if o != me && !seen.contains o then
        seen := seen.insert o
        users := users.insert o (users.getD o 0 + 1)
  let h ← IO.FS.Handle.mk args[0]! .write
  h.putStrLn "name\tmodule\tkind"
  for (n, ci) in env.constants.map₁.toList do
    if !ours n || n.isInternalDetail then continue
    -- 定義や構造体に付いて自動で作られる補題・再帰子
    if let .str _ last := n then
      if ["congr_simp", "eq_def", "recOn", "casesOn", "rec", "noConfusion", "noConfusionType",
          "injEq", "sizeOf_spec", "inj", "ctorIdx", "fun_cases_unfolding", "induct", "induct_unfolding",
          "fun_cases", "eq_unfold", "ext", "ext_iff"].contains last then continue
    let kind := match ci with
      | .defnInfo _ => "def" | .thmInfo _ => "thm" | _ => ""
    if kind == "" then continue
    if users.getD (owner n) 0 == 0 then h.putStrLn s!"{(privateToUserName? n).getD n}\t{(modOf n).get!}\t{kind}"
