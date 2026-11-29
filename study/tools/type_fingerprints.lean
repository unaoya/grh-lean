import Lean
open Lean Meta

/-! 宣言の主張（型）の指紋。二つの版の同じ名前の宣言の主張を比べるため。読むだけ。

使い方（対象の Lake プロジェクトのフォルダで。ビルド済みであること）：
`lake env lean --run ../study/tools/type_fingerprints.lean <import するモジュールの一覧> <名前の一覧> <出力.tsv>`

各宣言について、名前・モジュール・種類・指紋・整形した型（一行、2,000 字で切る）を出す。
指紋は、型の式で、定数名の先頭の `New.` を外し、宇宙変数を順に `u0, u1, …` に置き換えたものの
ハッシュ（`Expr.hash`。束縛変数の名前は入らない）。二つの版で指紋が同じなら、名前の `New.` の有無と
宇宙変数の名前を除いて、主張の式が同じ（ハッシュの衝突は無視する）。
整形した型は `pp.proofs false`、`pp.fullNames true`、幅 100000。 -/

def stripNew (n : Name) : Name :=
  n.replacePrefix `New .anonymous

def normalize (ci : ConstantInfo) : Expr :=
  let ls := ci.levelParams.mapIdx fun i _ => Level.param (Name.mkSimple s!"u{i}")
  let t := ci.type.instantiateLevelParams ci.levelParams ls
  t.replace fun e => match e with
    | .const n us => some (.const (stripNew n) us)
    | _ => none

unsafe def main (args : List String) : IO Unit := do
  let mods := (← IO.FS.lines args[0]!).toList.filter (· ≠ "") |>.map String.toName
  let want := (← IO.FS.lines args[1]!).toList.filter (· ≠ "") |>.map String.toName
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (mods.toArray.map fun m => {module := m, importAll := true}) {} (loadExts := true)
  let h ← IO.FS.Handle.mk args[2]! .write
  h.putStrLn "name\tmodule\tkind\tfingerprint\ttype"
  let clean (s : String) : String := (s.replace "\n" " ").replace "\t" " "
  let cut (s : String) (k : Nat) : String := if s.length > k then (s.take k).toString ++ " …" else s
  let opts : Options := (((({} : Options).set `pp.proofs false).set `pp.width (100000 : Nat)).set
    `pp.fullNames true)
  let ctx : Core.Context := { fileName := "<fingerprint>", fileMap := default, options := opts }
  let st : Core.State := {env}
  let work : MetaM Unit := do
    for n in want do
      let some ci := env.find? n | h.putStrLn s!"{n}\t\tmissing\t\t"; continue
      let m := (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!) |>.getD .anonymous
      let kind := match ci with
        | .defnInfo _ => "def" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque"
        | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
        | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"
      let fp := (normalize ci).hash
      let ty ← try (do return toString (← ppExpr ci.type)) catch _ => pure "<pp failed>"
      h.putStrLn s!"{n}\t{m}\t{kind}\t{fp}\t{cut (clean ty) 2000}"
  let _ ← (work.run' {} {}).toIO ctx st
  h.flush
