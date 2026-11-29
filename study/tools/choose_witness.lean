import Lean
open Lean Meta

/-! choose される存在定理の証明が、具体的な値を作っているかを調べる。読むだけ。

使い方（対象の Lake プロジェクトのフォルダで。ビルド済みであること）：
`lake env lean --run ../study/tools/choose_witness.lean <import するモジュールの一覧> <定理の名前の一覧> <choose で作る定義の名前の一覧> <出力.tsv>`

各定理について、値（証明の項）の λ と let と mdata をはがした本体の頭を見る。
* 頭が `Exists.intro`（入れ子の ∃ ならその外側）なら、第 3 引数を値（witness）として取り出し、
  値に現れる定数のうち選択の関数（`Classical.choose`・`Exists.choose`・`Classical.choice`・`Classical.epsilon`・
  `Classical.indefiniteDescription`・`Classical.choose_spec`・`Exists.choose_spec`）と、
  与えられた「choose で作る定義」を数える。
* そうでなければ、頭の定数の名前を記録する（`Exists.casesOn`、`Exists.elim`、`Classical.byContradiction` など）。
出力：name, statement（主張の整形、300 字まで）, head, witness_size, choice_consts, choose_defs_in_witness。 -/

def choiceFns : List Name :=
  [``Classical.choose, ``Exists.choose, ``Classical.choice, ``Classical.epsilon,
   ``Classical.indefiniteDescription, ``Classical.choose_spec, ``Exists.choose_spec]

partial def strip (e : Expr) : Expr :=
  match e with
  | .mdata _ b => strip b
  | .letE _ _ v b _ => strip (b.instantiate1 v)
  | _ => e.headBeta

unsafe def main (args : List String) : IO Unit := do
  let mods := (← IO.FS.lines args[0]!).toList.filter (· ≠ "") |>.map String.toName
  let want := (← IO.FS.lines args[1]!).toList.filter (· ≠ "") |>.map String.toName
  let defs := (← IO.FS.lines args[2]!).toList.filter (· ≠ "") |>.map String.toName
  let defSet : NameSet := defs.foldl (·.insert ·) {}
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (mods.toArray.map fun m => {module := m, importAll := true}) {} (loadExts := true)
  let h ← IO.FS.Handle.mk args[3]! .write
  h.putStrLn "name\tstatement\tcategory\tchain_length\tchain\textra"
  let clean (s : String) : String := (s.replace "\n" " ").replace "\t" " "
  let cut (s : String) (k : Nat) : String := if s.length > k then (s.take k).toString ++ " …" else s
  let opts : Options := (({} : Options).set `pp.proofs false).set `pp.width (100000 : Nat)
  let ctx : Core.Context := { fileName := "<witness>", fileMap := default, options := opts }
  let st : Core.State := {env}
  -- 自分の版の宣言か：モジュール名が New か Lib で始まる（compact は宣言名に New. が付かない）
  let own (f : Name) : Bool :=
    match env.getModuleIdxFor? f with
    | some i => [`New, `Lib].any (·.isPrefixOf env.header.moduleNames[i.toNat]!)
    | none => false
  -- 最後の引数（変換される証明）をたどる関数
  let passLast : List Name := [`Exists.imp, `Exists.imp', `Eq.mpr, `Eq.mp, `Eq.rec, `Eq.ndrec,
    `cast, `And.left, `And.right, `Subtype.prop, `id, `Iff.mp, `Iff.mpr]
  let classical : List Name := [`dite, `ite, `Classical.byCases, `Classical.byContradiction,
    `Decidable.byCases, `Decidable.byContradiction, `Or.elim, `absurd, `False.elim,
    `Classical.by_cases, `Classical.by_contradiction, `Or.casesOn, `by_cases]
  let nonempty : List Name := [`instNonemptyOfInhabited, `Pi.instNonempty, `Nonempty.intro,
    `Classical.inhabited_of_nonempty, `Nonempty.map]
  -- 本体 b をたどり、（分類、経路）を返す。elim は「取り出した値」を表す自由変数。
  let rec trace (b : Expr) (depth : Nat) (seen : NameSet) (elim : Array Expr) :
      MetaM (String × List String) := do
    if depth == 0 then return ("深すぎる", [])
    let b := strip b
    match b.getAppFn with
    | .const f _ =>
      let args := b.getAppArgs
      if f == ``Exists.intro && args.size ≥ 4 then
        let w := args[2]!
        let cs := w.getUsedConstants
        if cs.any (choiceFns.contains ·) then return ("構成：値に choose", [])
        if cs.any (defSet.contains ·) then
          return ("構成：値に choose で作る定義", (cs.filter (defSet.contains ·)).toList.map toString)
        if elim.any (fun x => w.containsFVar x.fvarId!) then return ("構成：取り出した値を使う", [])
        return ("構成的", [])
      if f == ``Exists.choose_spec || f == ``Classical.choose_spec then return ("choose の性質", [])
      if nonempty.contains f then return ("任意の元（Nonempty）", [])
      if classical.contains f then return (s!"場合分け・古典（{f}）", [])
      -- 存在の消去：主の引数（取り出し元）と、従の引数（取り出した後の処理）
      let elimIdx : Option (Nat × Nat) :=
        if f == `Exists.casesOn then some (3, 4)
        else if f == `Exists.elim then some (3, 4)
        else if f == `Exists.rec then some (4, 3)
        else if f == `And.casesOn || f == `Eq.casesOn || f == `PProd.casesOn || f == `Prod.casesOn
          || f == `Subtype.casesOn || f == `Sigma.casesOn then some (3, 4)
        else none
      if let some (mj, mn) := elimIdx then
        if args.size > max mj mn then
          let (cm, pm) ← trace args[mj]! (depth - 1) seen elim
          let (cn, pn) ← lambdaTelescope args[mn]! fun xs body => trace body (depth - 1) seen (elim ++ xs)
          let tag := s!"{f}［取り出し元：{cm}{if pm.isEmpty then "" else "、" ++ " → ".intercalate pm}］"
          if f != `Exists.casesOn && f != `Exists.elim && f != `Exists.rec then
            return (cn, tag :: pn)
          if cn == "構成：取り出した値を使う" || cn == "構成的" then
            return (s!"取り出した値から構成（取り出し元：{cm}）", tag :: pn)
          return (cn, tag :: pn)
      if passLast.contains f && args.size > 0 then
        let (c, p) ← trace args.back! (depth - 1) seen elim
        return (c, s!"{f}" :: p)
      if let some info ← getMatcherInfo? f then
        -- match の補助関数：各枝の中をたどる。全部の枝が同じ分類ならそれ、違えば「場合分け」
        let first := info.getFirstAltPos
        let mut cats : Array String := #[]
        let mut path : List String := []
        for i in [0:info.numAlts] do
          if h : first + i < args.size then
            let (c, p) ← lambdaTelescope args[first + i] fun xs body =>
              trace body (depth - 1) seen (elim ++ xs)
            cats := cats.push c
            if path.isEmpty then path := p
        let tag := s!"{f}（match、枝 {info.numAlts}）"
        if cats.size > 0 && cats.all (· == cats[0]!) then return (cats[0]!, tag :: path)
        return (s!"場合分け（match：{"／".intercalate cats.toList}）", tag :: path)
      if own f && !seen.contains f then
        match env.find? f with
        | some ci' =>
          match ci'.value? (allowOpaque := true) with
          | some v' =>
            let (c, p) ← lambdaTelescope v' fun _ body => trace body (depth - 1) (seen.insert f) #[]
            return (c, toString f :: p)
          | none => return ("値なし", [toString f])
        | none => return ("見つからない", [toString f])
      return (s!"Mathlib などの定理（{f}）", [])
    | .fvar x =>
      if elim.any (· == .fvar x) then return ("取り出した値の性質", [])
      return ("仮定から", [])
    | .lam .. =>
      lambdaTelescope b fun xs body => trace body (depth - 1) seen (elim ++ xs)
    | .proj _ _ e =>
      let (c, p) ← trace e (depth - 1) seen elim
      return (c, "射影" :: p)
    | .app .. => return ("その他（要確認：頭が定数でない適用）", [])
    | _ => return ("その他（要確認）", [])
  let work : MetaM Unit := do
    for n in want do
      let some ci := env.find? n | h.putStrLn s!"{n}\t\tmissing\t\t\t"; continue
      let ty ← try (do return toString (← ppExpr ci.type)) catch _ => pure "<pp failed>"
      let some v := ci.value? (allowOpaque := true) | h.putStrLn s!"{n}\t{cut (clean ty) 300}\tno-value\t\t\t"; continue
      let (c, p) ← lambdaTelescope v fun _ body => trace body 25 (({} : NameSet).insert n) #[]
      h.putStrLn s!"{n}\t{cut (clean ty) 300}\t{c}\t{p.length}\t{" → ".intercalate p}\t"
  let _ ← (work.run' {} {}).toIO ctx st
  h.flush
