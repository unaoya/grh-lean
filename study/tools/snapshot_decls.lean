import Lean
open Lean Meta

/-! 一つの時点の宣言の表。二つの時点（元の `grh/` と、印を付けた `grh-export/` など）を
`snapshot_diff.py` で比べるためのもの。読むだけ。

使い方（対象の Lake プロジェクトのフォルダで。ビルド済みであること）：
`lake env lean --run ../study/tools/snapshot_decls.lean <出力.tsv> [根のモジュール（既定 Main）] [名前の付け替えの表.tsv]`

根のモジュールから届く宣言のうち、モジュール名が `New`・`Lib`・`Main`・`Statements` と、新しい層（`Foundations`〜`MainProof`。`code-quality.md` 7.6）で始まるものを
すべて出す。列は、名前・モジュール・種類・型の指紋・値の指紋・自動生成か・表示した型の指紋・表示した型（300 字まで）。
指紋は `Expr.hash`（宇宙変数は順に `u0, u1, …` に置き換える。束縛変数の名前は入らない。
自動生成の補助の宣言の名前は番号を外してならす）。
値の指紋は定義（def）だけに出す。定理の証明は比べない。
表示した型の指紋は、型を整形して（`pp.fullNames`、証明は省く、幅は十分に広く）文字列にしたもののハッシュ。
型の指紋が違っても、こちらが同じなら、見える主張は同じ（インスタンスの解決のされ方など、表示されない項だけが違う）。
module system のファイルでは、private な宣言と公開していない本体も読むために `importAll` で読む。 -/

/-- 式の中の定数名をならす。自動生成の補助の宣言（`_proof_3`、`match_1` など）は番号が時点ごとに
変わるので、親の名前 + `_aux` に置き換える。private な名前は、利用者が書いた名前に戻す。 -/
def normName (n : Name) : Name :=
  let n := (privateToUserName? n).getD n
  if n.isInternalDetail then n.getPrefix ++ `_aux else n

/-- 名前の付け替えの表（旧い接頭辞 → 新しい接頭辞）で、名前を付け替える。一番長く一致する接頭辞を使う。 -/
partial def renameName (m : NameMap Name) (n : Name) : Name :=
  match m.find? n with
  | some x => x
  | none => match n with
    | .str p s => .str (renameName m p) s
    | .num p k => .num (renameName m p) k
    | .anonymous => .anonymous

/-- 定数名（と、構造体の射影 `Expr.proj` が持つ構造体の名前）をならして、付け替える。 -/
partial def normExpr (ren : NameMap Name) (e : Expr) : Expr :=
  e.replace fun x => match x with
    | .const n us => some (.const (renameName ren (normName n)) us)
    | .proj s i b => some (.proj (renameName ren (normName s)) i (normExpr ren b))
    | _ => none

def norm (ren : NameMap Name) (ci : ConstantInfo) (e : Expr) : Expr :=
  let e := e.instantiateLevelParams ci.levelParams
    (ci.levelParams.mapIdx fun i _ => Level.param (Name.mkSimple s!"u{i}"))
  normExpr ren e

def ours (m : Name) : Bool :=
  [`New, `Lib, `Main, `Statements, `Foundations, `NumberTheory, `Representations, `AutomorphicTheory, `GaloisRepresentations, `KeyTheorems, `LiftTower, `MainProof].contains m.getRoot

unsafe def main (args : List String) : IO Unit := do
  let root := (args[1]?.getD "Main").toName
  -- 三つ目の引数（任意）：名前の付け替えの表（一行に「旧い接頭辞<TAB>新しい接頭辞」）。指紋の中の定数名に当てる
  -- （名前の列は、元のまま）。付け替えの前の版に当てて出した表は、付け替えの後の版の表と、指紋が一致するはず。
  let mut ren : NameMap Name := {}
  if let some (f : String) := args[2]? then
    for l in (← IO.FS.lines (System.FilePath.mk f)) do
      match l.splitOn "\t" with
      | [a, b] => ren := ren.insert a.toName b.toName
      | _ => pure ()
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := root, importAll := true}] {} (loadExts := false)
  let h ← IO.FS.Handle.mk args[0]! .write
  h.putStrLn "name\tmodule\tkind\ttype_fp\tvalue_fp\tauto\tpp_fp\ttype_pp"
  let names := env.header.moduleNames
  let clean (s : String) : String := (s.replace "\n" " ").replace "\t" " "
  let opts : Options := (((({} : Options).set `pp.proofs false).set `pp.width (100000 : Nat)).set
    `pp.fullNames true)
  let ctx : Core.Context := { fileName := "<snapshot>", fileMap := default, options := opts }
  let st : Core.State := {env}
  let work : MetaM Unit := do
    for (n, ci) in env.constants.map₁.toList do
      let some idx := env.getModuleIdxFor? n | continue
      let m := names[idx.toNat]!
      if !ours m then continue
      let kind := match ci with
        | .defnInfo _ => "def" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque"
        | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
        | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"
      let vfp := match ci with
        | .defnInfo d => toString (norm ren ci d.value).hash
        | _ => ""
      let auto := n.isInternalDetail || n.hasMacroScopes
      -- 自動生成の宣言は、表示を省く（数が多く、比べるのは指紋で足りる）
      let pp ← if auto then pure "" else
        try (do return clean (toString (← ppExpr ci.type))) catch _ => pure "<pp failed>"
      let ppfp := if auto then "" else toString (hash pp)
      h.putStrLn s!"{n}\t{m}\t{kind}\t{(norm ren ci ci.type).hash}\t{vfp}\t{auto}\t{ppfp}\t{(pp.take 300).toString}"
  let _ ← (work.run' {} {}).toIO ctx st
  h.flush
