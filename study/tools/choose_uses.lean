import Lean
open Lean Meta

/-! 定義の値の中で、存在定理が「選ばれて」いる所を拾う。読むだけ。

使い方（対象の Lake プロジェクトのフォルダで。ビルド済みであること）：
`lake env lean --run ../study/tools/choose_uses.lean <import するモジュールの一覧> <出力.tsv>`

本体（`Lib`・`New`・`Main`・`Statements`）の定理でない宣言（def・instance・opaque）の値を走査し、
`Classical.choose`・`Exists.choose`・`Classical.choose_spec`・`Exists.choose_spec`・`Classical.indefiniteDescription`・
`Exists.elim`… のうち、選ぶ・取り出す関数の引数の証明の頭の定数が本体の定理であるものを出す。
出力：定義、定義のモジュール、選ばれる定理、定理のモジュール、使う関数、回数。 -/

def ownRoots : List Name := [`Lib, `New, `Main, `Statements]

def chooseFns : List Name :=
  [``Classical.choose, ``Exists.choose, ``Classical.choose_spec, ``Exists.choose_spec,
   ``Classical.indefiniteDescription, ``Classical.epsilon, ``Subtype.val]

/-- e の中の、選ぶ関数の適用 f … h を探し、(f, h の頭の定数) を集める。
証明の項は部分項を共有しているので、一度見た部分項（ハッシュが同じもの）は飛ばす。 -/
partial def collect (e : Expr) : StateM (Std.HashSet UInt64 × Array (Name × Name)) Unit := do
  let k := e.hash
  if (← get).1.contains k then return
  modify fun (s, a) => (s.insert k, a)
  if let .const f _ := e.getAppFn then
    if chooseFns.contains f && f != ``Subtype.val then
      if let some h := e.getAppArgs.back? then
        if let .const c _ := h.getAppFn then
          modify fun (s, a) => (s, a.push (f, c))
  match e with
  | .app f a => collect f; collect a
  | .lam _ t b _ => collect t; collect b
  | .forallE _ t b _ => collect t; collect b
  | .letE _ t v b _ => collect t; collect v; collect b
  | .mdata _ b => collect b
  | .proj _ _ b => collect b
  | _ => pure ()

unsafe def main (args : List String) : IO Unit := do
  let mods := (← IO.FS.lines args[0]!).toList.filter (· ≠ "") |>.map String.toName
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (mods.toArray.map fun m => {module := m, importAll := true}) {} (loadExts := true)
  let names := env.header.moduleNames
  let modOf (n : Name) : Name := (env.getModuleIdxFor? n).map (names[·.toNat]!) |>.getD .anonymous
  let own (n : Name) : Bool := ownRoots.contains (modOf n).getRoot
  let h ← IO.FS.Handle.mk args[1]! .write
  h.putStrLn "definition\tmodule\ttheorem\ttheorem_module\tfunction\tcount"
  for (n, ci) in env.constants.toList do
    unless own n do continue
    let v? := match ci with
      | .defnInfo d => some d.value | .opaqueInfo d => some d.value | _ => none
    let some v := v? | continue
    let hits := ((collect v).run ({}, #[])).2.2
    let mut cnt : Std.HashMap (Name × Name) Nat := {}
    for (f, c) in hits do
      if own c then
        if let some (.thmInfo _) := env.find? c then
          cnt := cnt.insert (f, c) (cnt.getD (f, c) 0 + 1)
    for ((f, c), k) in cnt.toList do
      h.putStrLn s!"{n}\t{modOf n}\t{c}\t{modOf c}\t{f}\t{k}"
  h.flush
