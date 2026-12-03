import Lean
open Lean Meta

/-! 宣言の表（道具 1）。`study/tools/vendor/serre-original/dump_all.lean` を、このリポジトリ用に直したもの。
元：SerrePositivity の `research/cleanup-zero-base/dump_all.lean`（Copyright (c) 2026 Naoya Umezaki、Apache License 2.0）。

使い方（対象の Lake プロジェクトのフォルダで。先にビルドが済んでいること）：
`lake env lean --run ../study/tools/dump_decls.lean <import するモジュールの一覧のファイル> <出力の接頭辞>`

本体のモジュール：名前の頭が `Lib`・`New`・`Main`・`Statements` のもの。
出力（タブ区切り。名前は文字列のまま）：
- `<接頭辞>.modules.tsv`：モジュール名、import する本体のモジュール（空白区切り）
- `<接頭辞>.decls.tsv`：名前、モジュール、種類、instance か、Prop か、開始行、終了行、内部名か、private か、
  docstring の長さ、値があるか、型が使う本体の外の定数の数、値が使う本体の外の定数の数
- `<接頭辞>.deps.tsv`：名前、型が使う本体の定数（空白区切り）、値が使う本体の定数（空白区切り）
- `<接頭辞>.axioms.tsv`：型か値で公理を直接使う宣言と、その公理（推移的な判定は Lean の `#print axioms` で別に確かめる）
読むだけの道具。ソースも成果物も書き換えない。 -/

def ownRoots : List Name := [`Lib, `New, `Main, `Statements, `Foundations, `NumberTheory, `Representations, `AutomorphicTheory, `GaloisRepresentations, `KeyTheorems, `LiftTower, `MainProof]

unsafe def main (args : List String) : IO Unit := do
  let mods := (← IO.FS.lines args[0]!).toList.filter (· ≠ "") |>.map String.toName
  let pre := args[1]!
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (mods.toArray.map fun m => {module := m, importAll := true}) {} (loadExts := true)
  let names := env.header.moduleNames
  let own (m : Name) : Bool := ownRoots.contains m.getRoot
  let hm ← IO.FS.Handle.mk (pre ++ ".modules.tsv") .write
  for i in [0:names.size] do
    if own names[i]! then
      let imps := env.header.moduleData[i]!.imports.filterMap fun im =>
        if own im.module then some im.module.toString else none
      hm.putStrLn s!"{names[i]!}\t{" ".intercalate imps.toList}"
  hm.flush
  let ownConst (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some idx => own names[idx.toNat]! | none => false
  let hd ← IO.FS.Handle.mk (pre ++ ".decls.tsv") .write
  let he ← IO.FS.Handle.mk (pre ++ ".deps.tsv") .write
  let ha ← IO.FS.Handle.mk (pre ++ ".axioms.tsv") .write
  hd.putStrLn "name\tmodule\tkind\tinstance\tprop\tline\tend_line\tinternal\tprivate\tdoc_len\thas_value\text_type_deps\text_value_deps"
  he.putStrLn "name\ttype_deps\tvalue_deps"
  ha.putStrLn "name\taxioms\tkind"
  let ctx : Core.Context := { fileName := "<dump>", fileMap := default, maxHeartbeats := 0 }
  let st : Core.State := {env}
  let work : MetaM Unit := do
    for (n, ci) in env.constants.toList do
      let some idx := env.getModuleIdxFor? n | continue
      let m := names[idx.toNat]!
      unless own m do continue
      let kind := match ci with
        | .defnInfo _ => "def" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque"
        | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
        | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"
      let tdeps := ci.type.getUsedConstants
      let v? := ci.value? (allowOpaque := true)
      let vdeps := match v? with | some v => v.getUsedConstants | none => #[]
      let tin := tdeps.filter ownConst
      let vin := vdeps.filter ownConst
      let rng ← findDeclarationRanges? n
      let line := match rng with | some r => r.range.pos.line | none => 0
      let endLine := match rng with | some r => r.range.endPos.line | none => 0
      let doc ← findDocString? env n
      let inst ← isInstance n
      let isPropTy ← match ci with
        | .thmInfo _ => pure true
        | _ => try withReducible (isProp ci.type) catch _ => pure false
      let b (x : Bool) := if x then 1 else 0
      let ns (a : Array Name) := " ".intercalate (a.toList.map toString)
      hd.putStrLn s!"{n}\t{m}\t{kind}\t{b inst}\t{b isPropTy}\t{line}\t{endLine}\t{b n.isInternalDetail}\t{b (isPrivateName n)}\t{(doc.getD "").length}\t{b v?.isSome}\t{tdeps.size - tin.size}\t{vdeps.size - vin.size}"
      he.putStrLn s!"{n}\t{ns tin}\t{ns vin}"
      let isAx (x : Name) : Bool := match env.find? x with | some (.axiomInfo _) => true | _ => false
      let axs := (tdeps ++ vdeps).filter isAx
      if !axs.isEmpty || kind == "axiom" then
        ha.putStrLn s!"{n}\t{ns axs.toList.eraseDups.toArray}\t{kind}"
  let _ ← (work.run' {} {}).toIO ctx st
  hd.flush; he.flush; ha.flush
