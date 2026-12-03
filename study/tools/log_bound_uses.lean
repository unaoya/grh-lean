import Lean
open Lean Meta

/-! 大きさの比べ（`New.Data.le_of_hasLogBound` の仲間）が使われている所を、全部拾う。読むだけ。

使い方（対象の Lake プロジェクトのフォルダで。ビルド済みであること）：
`lake env lean --run ../study/tools/log_bound_uses.lean <import するモジュールの一覧> <出力.tsv>`

本体（`Lib`・`New`・`KeyTheorems` など、下の `ownRoots`）の宣言（定理と定義）の値を走査し、
`New.Data.lt_of_hasLogBound`・`le_of_hasLogBound`・`nat_lt_of_hasLogBound`・`nat_le_of_hasLogBound` を
全部の引数に当てた項を探す。項ごとに、示している不等式（`F ≤ G` の形）と、指数の比べ（最後の引数の型。
`l < l'` の形。`l` は `F` の上の指数、`l'` は `G` の下の指数）を出す。
出力：宣言、モジュール、使った補題、不等式、指数の比べ。束縛変数は、自由変数に直して表示する。
指数の式には `if true = true then a else b` の形が残る（上界か下界かの場合分け）。直すのは `log_bound_table.py`。 -/

def ownRoots : List Name :=
  [`Lib, `New, `Main, `Statements, `Foundations, `NumberTheory, `Representations, `AutomorphicTheory,
   `GaloisRepresentations, `KeyTheorems, `LiftTower, `MainProof]

def targets : List Name :=
  [`New.Data.lt_of_hasLogBound, `New.Data.le_of_hasLogBound,
   `New.Data.nat_lt_of_hasLogBound, `New.Data.nat_le_of_hasLogBound]

partial def arity : Expr → Nat
  | .forallE _ _ b _ => 1 + arity b
  | .mdata _ b => arity b
  | _ => 0

def oneLine (f : Format) : String :=
  ((f.pretty (width := 1000000)).replace "\n" " ").replace "\t" " "

/-- 値 v の中の、的の補題を全部の引数に当てた項を集める。 -/
def collect (ar : Name → Nat) (v : Expr) : MetaM (Array (Name × String × String)) := do
  let ref ← IO.mkRef (#[] : Array (Name × String × String))
  Meta.forEachExpr v fun e => do
    if let .const f _ := e.getAppFn then
      if targets.contains f && e.getAppNumArgs == ar f then
        try
          let t ← inferType e
          let ht ← inferType e.appArg!
          let s ← ppExpr t
          let hs ← ppExpr ht
          ref.modify (·.push (f, oneLine s, oneLine hs))
        catch _ => ref.modify (·.push (f, "?", "?"))
  ref.get

unsafe def main (args : List String) : IO Unit := do
  let mods := (← IO.FS.lines args[0]!).toList.filter (· ≠ "") |>.map String.toName
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (mods.toArray.map fun m => {module := m, importAll := true}) {} (loadExts := true)
  let names := env.header.moduleNames
  let modOf (n : Name) : Name := (env.getModuleIdxFor? n).map (names[·.toNat]!) |>.getD .anonymous
  let own (n : Name) : Bool := ownRoots.contains (modOf n).getRoot
  let ar (f : Name) : Nat := (env.find? f).map (fun ci => arity ci.type) |>.getD 0
  let h ← IO.FS.Handle.mk args[1]! .write
  h.putStrLn "declaration\tmodule\tlemma\tinequality\texponents"
  let opts : Options := ({} : Options).setBool `pp.fieldNotation true
  let ctx : Core.Context :=
    { fileName := "<log_bound_uses>"
      fileMap := default
      maxHeartbeats := 0
      options := opts }
  for (n, ci) in env.constants.toList do
    unless own n do continue
    let v? := match ci with
      | .defnInfo d => some d.value | .thmInfo d => some d.value | .opaqueInfo d => some d.value
      | _ => none
    let some v := v? | continue
    unless v.getUsedConstants.any targets.contains do continue
    let st : Core.State := {env}
    try
      let (hits, _) ← ((collect ar v).run' {}).toIO ctx st
      for (f, s, hs) in hits do
        h.putStrLn s!"{n}\t{modOf n}\t{f}\t{s}\t{hs}"
    catch e =>
      h.putStrLn s!"{n}\t{modOf n}\tERROR\t{(toString e).replace "\n" " "}\t"
  h.flush
