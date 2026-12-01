import Lean
open Lean

/-! 存在定理どうしの参照。`New` に残る存在定理の証人が、どの存在定理（`New`・`Lib`・Mathlib）から
来うるかを見積もるためのもの。読むだけ。

使い方（対象の Lake プロジェクトのフォルダで。ビルド済みであること）：
`lake env lean --run ../study/tools/exists_graph.lean <節の出力.tsv> <辺の出力.tsv>`

節：`New`・`Lib` の定理のうち、結論の先頭が `∃`・`∃!` のもの（自動生成を除く）。列は、名前・モジュール・
五つの主定理から届くか。
辺：節の定理の証明の項が直接参照している、結論の先頭が `∃`・`∃!` の定理（Mathlib などのものも含む）。
列は、使う側・使われる側・使われる側の所属（New、Lib、ほか）。
注意：参照しているからといって、証人をそこから受け取っているとは限らない（性質の証明に使っている
だけのこともある）。上からの見積もりである。 -/

partial def concl : Expr → Expr
  | .forallE _ _ b _ => concl b
  | .letE _ _ _ b _ => concl b
  | .mdata _ e => concl e
  | e => e

def isExists (ci : ConstantInfo) : Bool :=
  match ci with
  | .thmInfo _ => let c := concl ci.type; c.isAppOf ``Exists || c.isAppOf `ExistsUnique
  | _ => false

def roots : List Name := [`riemannHypothesis, `riemannZeta_eq_zero_re, `LFunction_ne_zero_of_half_lt_re,
  `LFunction_eq_zero_re, `LFunction_eq_zero_re_of_isPrimitive]

partial def owner (n : Name) : Name :=
  if n.isInternalDetail && !n.getPrefix.isAnonymous then owner n.getPrefix else n

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Main, importAll := true}] {} (loadExts := false)
  let names := env.header.moduleNames
  let modOf (n : Name) : Name := ((env.getModuleIdxFor? n).map (names[·.toNat]!)).getD .anonymous
  let side (n : Name) : String := let r := (modOf n).getRoot
    if r == `New then "New" else if r == `Lib then "Lib" else "other"
  -- 届く集合
  let mut seen : NameSet := {}
  let mut todo : Array Name := roots.toArray
  while todo.size > 0 do
    let n := todo[todo.size - 1]!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    for u in ci.getUsedConstantsAsSet.toList do
      if !seen.contains u && side u != "other" then todo := todo.push u
  -- 補助の宣言（_proof_1 など）の参照を親に寄せる
  let mut uses : Std.HashMap Name NameSet := {}
  for (n, ci) in env.constants.map₁.toList do
    if side n == "other" then continue
    let o := owner n
    let mut s := uses.getD o {}
    for u in ci.getUsedConstantsAsSet.toList do s := s.insert u
    uses := uses.insert o s
  let hn ← IO.FS.Handle.mk args[0]! .write
  let he ← IO.FS.Handle.mk args[1]! .write
  hn.putStrLn "name\tmodule\treachable"
  he.putStrLn "user\tused\tused_side"
  for (n, ci) in env.constants.map₁.toList do
    if side n == "other" || n.isInternalDetail || !isExists ci then continue
    hn.putStrLn s!"{n}\t{modOf n}\t{seen.contains n}"
    for u in (uses.getD n {}).toList do
      if u == n then continue
      let some cu := env.find? u | continue
      if isExists cu then he.putStrLn s!"{n}\t{u}\t{side u}"
