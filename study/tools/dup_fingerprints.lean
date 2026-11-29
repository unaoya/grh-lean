import Lean
open Lean Meta

/-! 重複を探すための、宣言の型と値の指紋。読むだけ。

使い方（対象の Lake プロジェクトのフォルダで。ビルド済みであること）：
`lake env lean --run ../study/tools/dup_fingerprints.lean <import するモジュールの一覧> <モジュール名の先頭> <出力.tsv>`
例：`lake env lean --run ../study/tools/dup_fingerprints.lean ../study/data/grh-snapshot/module-list.txt New ../study/data/grh-snapshot/dup-fingerprints.tsv`

モジュール名が <先頭> で始まるモジュールの宣言（自動生成と private を除く）について、
名前・モジュール・種類・型の指紋・値の指紋・値の大きさ・値の先頭の定数 を出す。
- 指紋は、宇宙変数を順に `u0, u1, …` に置き換えた式の `Expr.hash`（束縛変数の名前は入らない）。
  型の指紋が同じ二つの定理は、主張の式が同じ。型と値の指紋が同じ二つの定義は、同じ定義。
- 値の指紋は、定義だけに付ける（定理の証明は見ない）。
- 値の大きさは、値の式の節点の数（共有を数えない。10,000 で打ち切る）。小さい定義は、式の省略に近い。
- 値の先頭の定数は、値から先頭の λ を外した本体の、関数の位置にある定数。薄い包みを探すのに使う。
集計は `dup_decls.py`。 -/

def normLevels (lps : List Name) (e : Expr) : Expr :=
  let ls := lps.mapIdx fun i _ => Level.param (Name.mkSimple s!"u{i}")
  e.instantiateLevelParams lps ls

partial def stripLam : Expr → Expr
  | .lam _ _ b _ => stripLam b
  | .mdata _ b => stripLam b
  | e => e

partial def sizeUpTo (e : Expr) (budget : Nat) : Nat := Id.run do
  let mut stack : Array Expr := #[e]
  let mut n := 0
  while !stack.isEmpty && n < budget do
    let x := stack.back!
    stack := stack.pop
    n := n + 1
    match x with
    | .app f a => stack := (stack.push f).push a
    | .lam _ t b _ => stack := (stack.push t).push b
    | .forallE _ t b _ => stack := (stack.push t).push b
    | .letE _ t v b _ => stack := ((stack.push t).push v).push b
    | .mdata _ b => stack := stack.push b
    | .proj _ _ b => stack := stack.push b
    | _ => pure ()
  return n

unsafe def main (args : List String) : IO Unit := do
  let mods := (← IO.FS.lines args[0]!).toList.filter (· ≠ "") |>.map String.toName
  let pre := args[1]!
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (mods.toArray.map fun m => {module := m, importAll := true}) {} (loadExts := true)
  let h ← IO.FS.Handle.mk args[2]! .write
  h.putStrLn "name\tmodule\tkind\ttype_fp\tvalue_fp\tvalue_size\tvalue_head"
  for (n, ci) in env.constants.toList do
    if n.isInternal || isPrivateName n then continue
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    if !(m.toString.startsWith pre) then continue
    let kind := match ci with
      | .defnInfo _ => "def" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque"
      | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
      | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"
    if kind != "def" && kind != "thm" then continue
    let tfp := (normLevels ci.levelParams ci.type).hash
    let (vfp, vsize, vhead) := match ci with
      | .defnInfo d =>
        let v := normLevels ci.levelParams d.value
        let body := stripLam v
        let hd := match body.getAppFn with
          | .const c _ => c.toString
          | _ => ""
        (toString v.hash, toString (sizeUpTo v 10000), hd)
      | _ => ("", "", "")
    h.putStrLn s!"{n}\t{m}\t{kind}\t{tfp}\t{vfp}\t{vsize}\t{vhead}"
  h.flush
