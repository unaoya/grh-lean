import Lean
open Lean Meta

/-! 定義の読み札（概念の木の材料）。読むだけ。

使い方（対象の Lake プロジェクトのフォルダで。ビルド済みであること）：
`lake env lean --run ../study/tools/extract_defs.lean <import するモジュールの一覧> <名前の一覧> <出力.tsv>`

<名前の一覧> の各宣言について、名前・モジュール・種類・開始行・docstring（改行は空白に）・型（整形、一行）を出す。
型は `pp.proofs false`、幅 100000 で整形し、2,000 字で切る。 -/

unsafe def main (args : List String) : IO Unit := do
  let mods := (← IO.FS.lines args[0]!).toList.filter (· ≠ "") |>.map String.toName
  let want := (← IO.FS.lines args[1]!).toList.filter (· ≠ "") |>.map String.toName
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (mods.toArray.map fun m => {module := m, importAll := true}) {} (loadExts := true)
  let h ← IO.FS.Handle.mk args[2]! .write
  h.putStrLn "name\tmodule\tkind\tline\tdoc\ttype"
  let clean (s : String) : String := (s.replace "\n" " ").replace "\t" " "
  let cut (s : String) (k : Nat) : String := if s.length > k then (s.take k).toString ++ " …" else s
  let opts : Options := ((({} : Options).set `pp.proofs false).set `pp.width (100000 : Nat)).set
    `pp.fieldNotation.generalized true
  let ctx : Core.Context := { fileName := "<extract>", fileMap := default, options := opts }
  let st : Core.State := {env}
  let work : MetaM Unit := do
    for n in want do
      let some ci := env.find? n | h.putStrLn s!"{n}\t\tmissing\t0\t\t"; continue
      let m := (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!) |>.getD .anonymous
      let kind := match ci with
        | .defnInfo _ => "def" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque"
        | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
        | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"
      let line := (← findDeclarationRanges? n).map (·.range.pos.line) |>.getD 0
      let doc := (← findDocString? env n).getD ""
      let ty ← try (do return toString (← ppExpr ci.type)) catch _ => pure "<pp failed>"
      h.putStrLn s!"{n}\t{m}\t{kind}\t{line}\t{cut (clean doc) 600}\t{cut (clean ty) 2000}"
  let _ ← (work.run' {} {}).toIO ctx st
  h.flush
