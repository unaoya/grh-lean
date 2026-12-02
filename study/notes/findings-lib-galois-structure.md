# Lib の下調べ：ガロア表現の系統（Shimura、Cohomology、PadicHodge、PadicComparison、GaloisRep、LocalGL）

対象：`grh-snapshot/src/Lib` の 6 フォルダ（印 snap-20261202-13）。181 ファイル、宣言 5,537（自動生成のものは親に寄せて数えた）。依存のデータは `study/data/grh-snapshot/decls.*.tsv` と `lib-users.tsv`。

作ったもの：
- まとまりの表：`study/tools/lib-galois-clusters.json`（L1〜L13。リポジトリの中に作ったのはこれだけ）。
- 作業用のフォルダ：`/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/lib1/`
  - 道具：`mod_users.py`、`edges.py`、`sub_matrix.py`、`pair_edges.py`、`closure_split.py`、`seed_vs_direct.py`、`path_from_new.py`、`gt_use.py`。
  - `layout_check_lib.py`：`study/tools/layout_check.py` の写し。Lib のモジュールも規則に当てるように 1 行だけ直した。
  - 表：`entries.tsv`（New から直接使う宣言）、`cross.tsv`（Lib のフォルダの間の辺）、`unreached*.tsv`、`seed_vs_direct*.tsv`、`layout3.json`＋`split2.tsv`（配置の案）、`cluster_deps.md`。
- Lean も git も触っていない。ビルドもしていない。

## 結論（30 行以内）

1. この組は一つの定理のための土台である。定理は「定値ユニタリ群の固有形式に ℓ 進ガロア表現が付き、球の素点で局所整合的」（`New.GaloisRep.sphericalCompat_std`、`GaloisRep/Main/AllRanks.lean:469`）。志村多様体（PEL 型モジュライ）、関手の Ext として作ったエタール・ホッジのコホモロジー、p 進比較を、すべて自前で持っている。
2. 使い手で分けると、二層にきれいに分かれる（4 節の表）。
   - **機械**（2,966 宣言）：Shimura・Cohomology・PadicComparison のほぼ全部は、ただ一つの定理 `exists_rep_of_cuspidal_type`（`SeedRepresentation.lean:819`）を通してしか届かない。
   - **直接使われる道具**（2,347 宣言）：周期環とキシン加群（PadicHodge）、LocalGL、ヒルベルト 90、ガロア表現の定義・底変換・局所大域整合性。
3. ファイルの単位では、「良いひねりだけ」と言えない所が六つある。
   - `Shimura/ComplexTheta`：New の ThetaFunction・JetEstimates・Setting と、`Lib/Weil` が使う。
   - `Shimura/Uniformisation/AdelicFrames`：PoincareMap と `Adelic/Reduction` が使う。
   - `Shimura/HeckeTower/HeckeData`：AutomorphicForm と `Adelic/TraceFormula` が使う。
   - `LocalGL/Green`・`Shintani`：YoungDiagram・AutomorphicForm・ThetaLift・BesselPoincare が使う。
   - `GaloisRep/Hilbert90`：New の 13 フォルダが、`Adelic/HermitianIsometries` を通して使う。
   - `GaloisRep/Main/SelmerModules`：`CMFieldWithRoot5040` があり、下界が直接使う。
4. 輪の細い辺は、おおむね宣言 1〜20 個を動かせば消える。`layout_check`（Lib にも当てる写し）で確かめた。
   - 案は 59 宣言を動かし、組の中は 17 のまとまりに分けたもの（6.1 の表）。
   - 結果：組が関わる逆向きの辺は 0。残る逆向きの辺は、組の外の `DiscreteSeries → New.YoungDiagram` の 16 本だけ。
   - 分けた後のファイルの輪が 2 つ残る。どちらもファイルを丸ごと動かせば消える見込み。
   - Lean では試していない。
5. 動かす主なもの：
   - `IsTameAtLevel`（`LocalGL/Iwahori/ParahoricStructure.lean:65`）と `IsProfiniteRing`（`GaloisRep/BaseChange/Defs.lean:50`）をヒルベルト 90 へ。
   - `OC`（`Cohomology/Etale/PadicTestAlgebras.lean:68`）を周期環へ。
   - `GaloisRep/Main/LocalConditions` の定義（`GalRep`、`PadicPlaceEmbedding`、`IsFiniteTypeAt`、`PolyKillsAt`、`HasJumpsAt`）を、PadicHodge より上・ガロア表現の存在より下の層へ。
   - `ClassField/Avatar/LocalGlobalCompatibility` を GaloisRep の上へ。この中身は、階数 1 の場合をガロア表現の主定理（`sphericalCompat_of_odd`）から出している（`:140`）。
   - `ClassField/LocalDuality/CrystallineDuality`（名前空間 `New.Lift`）をキシン加群の側へ。
6. フォルダ名と中身の切れ目が合わない所：
   - Cohomology と PadicComparison は、サブフォルダの単位で二つの輪を作る。
   - 実際の順は「関手のコホモロジー＜p 進の試験環＜理論の比較と射影直線＜ホッジ・テイト写像と点の類」で、Cohomology と PadicComparison の両方にまたがる。
7. New との境目に、分ける理由のない所が四つある（4 節）。
   - `PadicHodge/Kisin` と `New/GoodTwists/Lifting`（名前空間がどちらも `New.Lift`）。
   - `GaloisRep/TaylorWiles` と `GoodTwists/AuxiliaryHecke`（`New.Patching`）。
   - `GaloisRep/Main/SelmerModules`・`Pseudocharacter` の `New.Selmer.*` と `GoodTwists/Selmer`。
   - `Shimura/ComplexTheta` と `New/ThetaFunction`。
8. Mathlib（5 節）：
   - 同じ概念の二重の定義：`valRingCp`/`OC` と Mathlib の `PadicComplexInt`（注釈が「同じ元」と自ら書いている）。
   - 近いもの：`BdRPlus` と `BDeRhamPlus`、`newtonPoly` と Newton の恒等式、Weierstrass の割り算、`LongExactSeq` と四・五の補題、射影版のネーター正規化。
   - 既に Mathlib を使っている：`PreTilt`、`WittVector`、`fontaineTheta`、`Abelian.Ext`、Wedderburn–Artin、`cyclotomicChar`。
9. 届かない宣言は 224（6 節）。
   - 内訳：自動生成 62、構造体の欄 86、instance 13、simp/ext 11、本当に使われていない候補 52（409 行）。
   - 5 行以上のものは 22 個・345 行。例：`Bicommutant` の $S[E/p]$ の閉包の 5 宣言（94 行。注釈で主結果とされている）、`Pseudorepresentations` の `New.Selmer.*` 2 つ（92 行）。
10. 固有の事情：
    - `HasPrimitiveRoot5040` などが GaloisRep の 13 ファイルと Shimura の 3 ファイルに入っている。`IsStep` の中、`CMFieldWithRoot5040` も含む。
    - $\mathbb{Q}(\sqrt{-d})$、$d\equiv 3 \bmod 4$（`QuadField`、265 箇所）。
    - 名前空間が使い道の名前のもの：`New.Lift`、`New.Patching`、`New.Selmer`、`_lib`。

## 読んだ範囲

| 対象 | 読み方 |
|---|---|
| 181 ファイル全部 | 冒頭の注釈（9〜13 行）だけ |
| `sphericalCompat_std`、`SphericalCompat`、`Attached`、`exists_rep_of_cuspidal_type`、`woods_hole`、`Model.exists_galois_rep`、`avatarCompatAt_of_isSplit`、`isLabelledAt_of_root_pow_eq_one` | 主張（`show_decl.py`） |
| `IsProfiniteRing`、`IsTameAtLevel`、`valRingCp`/`OC`、`OFlat`/`Ainf`/`Amax`/`BPlus`/`Bmax`/`BdRPlus`、`LongExactSeq`、`H`、`newtonPoly`、`IsGenericChart`、`GaloisClosure`、`adjoinEDivP*` | 定義の本文 |
| 依存 | 機械の集計（自分で書いた道具と `cluster_deps.py`、`layout_check.py` の写し） |
| Mathlib | grep で 25 個ほどの名前（5 節に書いた範囲） |

## 1. 主題の地図

読み方：冒頭の注釈を読んだ。主な主張だけは本文を読んだ。

**主定理の形**（主張を読んだ）
- `Attached P ρ`：$\rho$ は連続で、トレース形式が非退化。各 $\eta>0$ について、ほとんどすべての Frobenius の組 $(w,A,s)$ と $j(x)=s$ となる $x$ で、$\det(X-\rho(x))-\iota_\ell(P_w)$ の係数のノルムが $\le\eta$。
- `SphericalCompat E n N w`：重み $\kappa$ の固有形式には、付いた表現がある。$f$ が $w$ で球ならば、付いた表現はどれも $w$ の上で `IsCompatibleAt` を満たす（不分岐または結晶的で、ジャンプは $\kappa$ のもの、分解する $w$ では $\iota_\ell P_w$ が幾何的 Frobenius を殺す）。
- 注釈に引かれた文献は Shin、Chenevier–Harris、Barnet-Lamb–Gee–Geraghty–Taylor。主張は「その弱い類似」と書かれている（Lib）。

| フォルダ・サブフォルダ | 主題 |
|---|---|
| **GaloisRep/Main** | `Defs`：重み、ヘッケ多項式 $\sum_j(-1)^jq^{j(j-1)/2}t_jX^{m-j}$、固有形式、`mostFrobenii`。`LocalConditions`：`GalRep`、ℓ 進の局所条件、`PadicPlaceEmbedding`。`AttachedRepresentations`：`Attached`、階数 1 は化身。`SeedRepresentation`：奇数階数でカスプ型と自由なジャンプがある場合に、PEL モデルのコホモロジーから表現を作る（**機械への唯一の入口**）。`SplitCase`：ℓ 進の極限で分解する場合へ。`TraceLimit`・`WeightCongruence`：分母の有界なジャンプ、超距離の Stone–Weierstrass。`AllRanks`：全階数（`sphericalCompat_std`）。`SelmerModules`・`DivisibleSelmerModules`：セルマー加群（中身は良いひねりのため） |
| GaloisRep/BaseChange | 素数次の段 $E'/E$（`IsStep`）の底変換。ねじれたトレース公式 `twisted_trace_identity`、マッチングの組、新谷の持ち上げ、奇数階数への降下（`OddRank`） |
| GaloisRep/Hilbert90 | 有限位数の $\sigma$ の、Artin 環・副有限環上の $\mathrm{GL}_n$ と単数のヒルベルト 90（法 $m$ の合同つき）。ユニタリ群と有限イデールの版 |
| GaloisRep/LocalGlobal | 岩堀固有指標・放物型・ラベルでの局所大域整合性 |
| GaloisRep/Pseudocharacter | トレースの恒等式を満たす関数は表現のトレース。トレースの極限、半単純表現の共役と安定格子 |
| GaloisRep/QuadraticDescent、TaylorWiles | 二次の段の構成。Taylor–Wiles の補助素点と整ヘッケ代数（`New.Patching`） |
| **Shimura** | PEL データ（`PEL`）、テータ埋め込みのアーベルスキーム族（`ThetaFamily`）、普遍族の存在、クガ・佐藤の塔（`Model`）、ヘッケ対応の固定点の数え上げ（`TraceFormula`、`MarkedOrbits`）、合同関係（Eichler–Shimura）、変形の接空間、良い還元、固有商からのガロア表現（`HeckeEigenspaces`） |
| Shimura/ComplexTheta | 複素トーラスのテータ関数。Appell–Humbert データ、Riemann 形式、$(\dim)^2=[L^\vee:L]$ の次元公式（**一般の解析**） |
| Shimura/Uniformisation | アデール枠 `AdelicTorsion` $=(\mathbb{A}_f/\hat{\mathcal O})^n$、周期写像、コンパクト可換リー群の指数写像、Appell–Humbert の存在半分 |
| **Cohomology** | 空間＝関手 $Y$、$H^n(Y,F)=\mathrm{Ext}^n(\mathbb{Z}[Y],F)$（Mathlib の `Abelian.Ext`）。試験環、長完全列、固有底変換（AIC の付値環）、滑らかな底変換、射影直線の公式 $H(\mathbb{P}^1\times S)=H(S)\oplus\eta H(S)$、ホッジのコホモロジー、Grothendieck の記号、キュネット、固定点公式、Woods Hole（Atiyah–Bott の半分）、点の類の非消滅 |
| **PadicComparison** | p 進の試験環とチルト、導来完備、原始比較定理、ホッジ・テイト写像 $\lambda_h$、結晶比較（$B_{\max}$）、双対性 |
| **PadicHodge** | `PeriodRings`：$A_{\inf}=W(\mathcal O^\flat)$（Mathlib の `PreTilt`・`fontaineTheta` の上）、$A_{\max}$、$B^+=A_{\max}[1/p]$、$B_{\max}=B^+[1/\mu]$、$B_{dR}^+$、Ax の定理。`Crystalline`・`Regularity`・`BlochKato`：許容性、ジャンプ、Tate–Sen、$Z_f(T)$。`KummerCharts`：$\Lambda[[z]]\subset A_{\inf}$ の座標と存在。`Kisin`：キシン加群、枠定理、半径補題。`Limit`：結晶格子の極限 |
| **LocalGL** | `Green`：有限体上の類関数のホール代数 `Hall`、Green の指標 $\tau_P$、ラベル指標 $\Xi_c$。`Shintani`：剰余類に沿った降下、Green の指標の新谷持ち上げ。`Iwahori`：放物型と pro-$p$ 岩堀、$U_t$、二次関係、佐武の式。`SphericalChainLemma`：球ベクトルのヘッケ多項式の根の鎖 |

## 2. 使い手で分けたまとまり

読み方：機械の集計（`lib-users.tsv`、`closure_split.py`、`seed_vs_direct.py`）。「GT＋LB」は良いひねり（D への当てはめが `New.LowerBound` にあるため、二つが同時に出る）。

### 2.1 フォルダごとの使い手（`lib-users.tsv`）

| フォルダ | 宣言 | GT＋LB／GT だけ | ほかの使い手を含む | 届かない |
|---|---:|---:|---:|---:|
| Shimura | 1468 | 1289 | 116（ThetaFunction・JetEstimates・Setting、PoincareMap、AutomorphicForm） | 63 |
| Cohomology | 1145 | 1075 | 0 | 70 |
| PadicHodge | 1079 | 1035 | 0 | 44 |
| PadicComparison | 581 | 565 | 0 | 16 |
| GaloisRep | 842 | 738 | 78（47＋19 は New の 12〜13 フォルダ全部。LowerBound だけは 7） | 26 |
| LocalGL | 422 | 201 | 216（YoungDiagram・AutomorphicForm・ThetaLift・BesselPoincare 経由） | 5 |

### 2.2 機械と直接の道具（`exists_rep_of_cuspidal_type` を門にした閉包）

「機械」は、この定理を通してしか New から届かない宣言。「直接」は、この定理を通らずに届く宣言。

| まとまり | 機械 | 直接 |
|---|---:|---:|
| Cohomology（PadicTestAlgebras を除く） | 1,128 全部 | 0 |
| PadicComparison | 581 全部 | 0 |
| Shimura（ComplexTheta・AdelicFrames・HeckeData の一部を除く） | 約 1,240 | 約 120 |
| GaloisRep.Main | 46 | 241 |
| PadicHodge（`Limit` を除く） | 少数 | 約 1,030 |
| LocalGL、Hilbert90、BaseChange、LocalGlobal、TaylorWiles | 0 | 全部 |
| **合計** | **2,966** | **2,347** |

- 門を `sphericalCompat_std` だけにすると、機械はほとんど減らない（5,313→5,285）。
- 理由は迂回路である。`GoodTwists/…/SelmerHypotheses.isLabelledAt_avatar` → `ClassField.Avatar.avatarCompatAt_of_isSplit` → `sphericalCompat_of_odd` → … → `exists_pel`。
- つまり**化身の局所大域整合性（類体論の主張）を、主定理の階数 1 の場合から出している**（`ClassField/Avatar/LocalGlobalCompatibility.lean:140`）。
- ラベルと岩堀の整合性（`isLabelledAt_of_root_pow_eq_one`、`local_global_of_eigencharacter`）も、主定理と底変換（`exists_baseChange_hasLabel`）から出している。

### 2.3 フォルダ名と使い手が合わない所（確かめた）

| ファイル | 使い手 | 中身 |
|---|---|---|
| `Shimura/ComplexTheta/*`（97） | New.ThetaFunction 11 宣言、JetEstimates、Exchange。`Lib/Weil/ThetaExpansions` から 63 辺 | 複素トーラスのテータ関数。志村多様体ではない |
| `Shimura/Uniformisation/AdelicFrames` | PoincareMap 11、`Adelic/Reduction/LatticeCovolumes` | `AdelicTorsion`、`classLattice`、`toRealVectors` |
| `Shimura/HeckeTower/HeckeData` | AutomorphicForm（`classAut_eq_bot`）、`Adelic/TraceFormula`（`numberedRoots` に 19 使い手） | 群環のヘッケ元、点の数え上げの項、`classAut_eq_bot` |
| `LocalGL/Green/*`、`Shintani/LabelCharacters` | YoungDiagram 19、AutomorphicForm・ThetaLift・BesselPoincare（`tupleIdem`、`labelIdem`、`IsLabel`）、`Adelic/TraceFormula/CuspidalType` | 有限体上の GL の表現論。局所体の GL ではない |
| `GaloisRep/Hilbert90/*` | New の 13 フォルダ（`Adelic/HermitianIsometries` の Landherr・Witt を通る） | ガロア表現ではない |
| `GaloisRep/Main/SelmerModules` | LowerBound 7（`CMFieldWithRoot5040`）、GoodTwists | セルマー加群、CM 体の束ね。主定理ではない |
| `GaloisRep/Pseudocharacter/Pseudorepresentations` | — | 名前空間が `New.Selmer` |
| `Cohomology/Etale/PadicTestAlgebras` | PadicHodge.PeriodRings から 137 辺 | `OC`、`tiltMap`。周期環の土台 |
| `PadicHodge/KummerCharts` | PadicHodge の `Regularity`・`BlochKato`・`PeriodRatios`、PadicComparison の結晶比較 | 名前空間 `New.Lift`（良いひねりの Lifting の名前）だが、一般の土台 |

### 2.4 一つのファイルに使い手が混ざる所

| ファイル | 混ざり方 |
|---|---|
| `GaloisRep/Hilbert90/TameActions`（57） | 13 フォルダ 46、12 フォルダ 6、届かない 3 |
| `LocalGL/Iwahori/ParahoricStructure`（55） | GT 50、PoincareMap 経由 2、全体 1。一般の付値の補題（`residue_eq_zero_iff_valuation_lt_one`）を含む |
| `LocalGL/Shintani/LabelCharacters`（25） | GT、YoungDiagram だけ 4、混合 |
| `Shimura/Uniformisation/AdelicFrames`（73） | GT 50、PoincareMap 経由 21 |
| `Shimura/HeckeTower/HeckeData`（59） | GT 49、AutomorphicForm 9 |
| `GaloisRep/Main/SelmerModules`（21） | GT 13、LowerBound だけ 7 |

## 3. 輪を作っている辺

読み方：機械の集計（`edges.py`、`pair_edges.py`。共有の `_proof_N` だけを通る辺は除いた）。動かした後の確かめは `layout_check_lib.py`。Lean では試していない。

### 3.1 組とほかのフォルダの細い辺（下にあるべき側 → 組）

| 辺（辺／使う側） | 使われる宣言（場所） | 使う側 | 案 |
|---|---|---|---|
| Adelic → GaloisRep（7／2） | `IsTameAtLevel.hilbert90_gl`、`exists_fixed_frame_correction`、`IsProfiniteRing` ほか（Hilbert90） | `U.hasse_principle_coboundary`（Landherr）、`exists_orthonormal_frame_Ô`（WittTheorem） | Hilbert90 を Adelic の下へ。`unitary_hilbert90_at_level` は `U.mapEnd` を使うので Adelic/Unitary へ |
| Adelic → LocalGL（32／6） | `Hall`、`SimClass`、`labelChar`、`labelIdem`、`tupleIdem`（Green・Shintani） | `Adelic/TraceFormula/CuspidalType` | Green・Shintani を Adelic の下へ（使うのは General だけ） |
| Adelic → Shimura（43／22） | `AdelicTorsion`、`classLattice`、`toRealVectors`、`torsionClass` ほか（AdelicFrames）、`numberedRoots`（HeckeData:208） | `LatticeCovolumes`、`TraceComparison`、`ChangingSigns` | 約 20 宣言を Adelic へ（新しいファイル `AdelicTorsion`、`NumberedRoots` の案） |
| Weil → Shimura（63／23） | `riemannForm`、`thetaShift`、`IsAppellHumbert`、`canonicalMultiplier`（ComplexTheta）、AdelicFrames | `Weil/ThetaExpansions/ThetaDictionary`・`FourierInversion` | ComplexTheta を Weil の下へ |
| Weil → LocalGL（4／2） | `instIsLocalRing…_lib`、`residue_eq_zero_iff_valuation_lt_one`（ParahoricStructure:108,110） | `Weil/Unramified/HeckeGL` | General へ |
| ClassField → GaloisRep（57／11） | `GalRep`、`PadicPlaceEmbedding`、`PolyKillsAt` ほか（LocalConditions）、`sphericalCompat_of_odd`、`IsStep` | `Avatar/LocalGlobalCompatibility`、`Avatar/HeckeBaseChange` | LocalGlobalCompatibility を存在の層の上へ。HeckeBaseChange の `AutChar.HasWeight.*`・`AutChar.L`・`WeilData.charUnramifiedAt_upsilon`（SiegelWeil が使う 5 宣言）は下に残す |
| ClassField → Shimura（1） | `classAut_eq_bot`（HeckeData:884） | `exists_eigenform_rank_one` | Adelic へ（AutomorphicForm も使う） |
| ClassField → PadicHodge（166／37） | `crysCocycles`、`jump`、`IsPotentiallyCrystalline` ほか | `LocalDuality/CrystallineDuality`（131、名前空間 `New.Lift`）、Avatar | CrystallineDuality を PadicHodge のキシンの側へ |
| PadicHodge → GaloisRep（102／23） | LocalConditions の定義 | `PadicHodge/Characters` | LocalConditions・Defs・AttachedRepresentations を「ガロア表現の定義」の層として分ける |
| Shimura → GaloisRep（20／4）、PadicComparison → GaloisRep（8／5） | 同じ定義と `instNeZeroNatFactorial_lib`（SelmerModules:56） | `Model.exists_galois_rep`、`exists_hasHodgeTateWeight`、`ToricTower` | 同上。instance は General へ |
| DiscreteSeries・SiegelWeil・Weil → GaloisRep（表で 12、2、2） | 宣言の単位では 0 | — | 共有の補助の証明だけの見かけの辺 |

### 3.2 組の中の輪（サブフォルダの単位）

- **{Cohomology.Etale, PadicComparison.Completion, Descent, PadicHodge.PeriodRings}**
  - PeriodRings → Etale：137 辺、的 5（`OC`、`tiltMap`、Witt の instance）。`PadicTestAlgebras` の中身。
  - Etale → Completion・Descent：10 辺。`EllAdicCohomology` が `modShortExact_of_isReductionMod` などを使う。
- **{Cohomology.ProjectiveLine, SmoothBaseChange, PadicComparison.Duality, Primitive}**：6〜22 辺が互いに。理論の比較と射影直線は、一つの主題。
- **{HeckeTower, MarkedOrbits, ThetaFamilies}**：ThetaFamilies → HeckeTower は 20 辺（`localTerm`、`levelGU`、`markedReflection`）。HeckeData の定義の部分を分ければ消える。
- **大きな輪（15 サブフォルダ）**：GaloisRep.Main の定義 ← PadicHodge.Characters・HeckeEigenspaces・PadicComparison。ほかに `IsTameAtLevel`、`IsProfiniteRing`、`lift_detChar`（LiftingGreenCharacters、SortedExponents が使う）、`finite_isSignedFrame_classes`（IntegralModel → TraceFormula、1 辺）、`cosetFn`（BaseChange → HeckeData）。
- Cohomology → PadicComparison の実の向き（module の単位で多いもの）：
  - `ProjectiveLine.PerfectLine` → `Descent.TestCategory`：106
  - `PointClass.ProjectiveNonvanishing` → `Primitive.GenericFibre`：95
  - `PointClass.ProjectiveNonvanishing` → `HodgeTate.Map`：83
- 逆向き：`Duality.LineIntegration` → `TorsionCoefficients`：310、`HodgeTate.Map` → `Hodge.CupProduct`：148。
- つまり Cohomology は PadicComparison の下にも上にもある。

### 3.3 あるべき上下の順（`layout_check` で確かめた案）

下から次の 17 のまとまり（組の外は「Lib の下」＝General・Analytic・Adelic.FiniteAdeles・QuotientMeasure・Weil.HeisenbergRepresentation と、「Lib のほか」、「Lib の上」＝CM・Cyclotomic）。

| 順 | まとまり |
|---:|---|
| 1 | Lib の下 |
| 2 | ヒルベルト 90 |
| 3 | 有限体上の GL の指標 |
| 4 | 複素テータ |
| 5 | Lib のほか |
| 6 | 岩堀 |
| 7 | 周期環（＋`PadicTestAlgebras`、KummerCharts） |
| 8 | ガロア表現の定義（L1） |
| 9 | キシン（＋CrystallineDuality） |
| 10 | 関手のコホモロジー（Etale、TorsionCoefficients、ChernClasses、Hodge と、新しい FlatBaseChange） |
| 11 | p 進の試験環（Descent、Completion、ToricTower、EllAdicCohomology） |
| 12 | 比較（ProjectiveLine、SmoothBaseChange、ProperBaseChange、Duality、Primitive） |
| 13 | ホッジ・テイト（HodgeTate、Crystalline 比較、PointClass、HodgeTateTrace） |
| 14 | 志村 |
| 15 | 存在（＋ClassField.Avatar） |
| 16 | 局所大域 |
| 17 | セルマー・TW |

その上に Lib の上、New が来る。

- 動かす宣言は 59（`split2.tsv`）。逆向きの辺は 333 → 0（組の外の 16 本を除く）。
- 分けた後のファイルの輪が 2 つ残る。
  - AdelicTorsion ↔ AdelicFrames：`torsionClass_induction` も一緒に動かす。
  - FlatBaseChange ↔ `Descent/CohomologyBaseChange`・`TestCategory`：`CohomologyBaseChange` をファイルごと関手のコホモロジーへ動かす。

## 4. New との境目

読み方：機械の集計（`gt_use.py`：New のサブフォルダが直接使う宣言の数）と冒頭の注釈。

| New の側 | Lib の側（直接使う宣言の数） | 分かれている理由 | 判断 |
|---|---|---|---|
| `GoodTwists/Lifting` | PadicHodge.Kisin 169、PeriodRings 84、KummerCharts 71、Crystalline 44 | 見当たらない。名前空間はどちらも `New.Lift`。`ClassField/LocalDuality/CrystallineDuality` も `New.Lift` | 一つの主題「整 p 進ホッジ（キシン加群、カップ積、結晶双対）」にまとめる |
| `GoodTwists/AuxiliaryHecke`、`Denominators` | GaloisRep.TaylorWiles 37＋14（`New.Patching.BaseLevel` ほか） | 見当たらない。TaylorWiles は機械に使われず、GT だけが使う | 合わせて「補助素点のヘッケ環」 |
| `GoodTwists/Selmer`、`PrimeTriangles` | `Main/SelmerModules`、`DivisibleSelmerModules`、`Pseudocharacter` の `New.Selmer.*` | 見当たらない | 「セルマー加群」として一つに。`CMFieldWithRoot5040` は設定の層へ |
| `GoodTwists/LiftRepresentations` | Main 48、KummerCharts 26、LocalGL.Green 16、LocalGlobal 9 | 一般の定理（存在・整合性）と、当てはめ | Lib のままでよい（下にある） |
| `New/YoungDiagram`、`AutomorphicForm`、`ThetaLift` | Green・Shintani（`IsLabel` 12、`monicsOfDegree` 7、`tupleIdem`） | ラベルは有限体上の GL の表現論 | `LocalGL/Green`＋`Shintani` を、New のラベル（YoungDiagram）と並ぶ「有限体上の GL の指標」へ |
| `New/ThetaFunction`、`JetEstimates` | ComplexTheta（`LatticeForm`、`thetaShift`、`riemannForm`） | 見当たらない | ComplexTheta、`Weil/ThetaExpansions`、`New/ThetaFunction` を「複素テータ関数」の並びに |
| `New/PoincareMap` | AdelicFrames の `AdelicTorsion`・`classLattice` | 見当たらない | Adelic の格子へ |

合わせた時の並べ方（案）：

- **土台（一般）**：ヒルベルト 90 → 有限体上の GL の指標（＋YoungDiagram のラベル） → 複素テータ（＋ThetaFunction の一般部） → 局所 GL の岩堀。
- **p 進ホッジ**：周期環 → 結晶表現・ジャンプ → 整 p 進ホッジ（Kisin＋GoodTwists/Lifting＋CrystallineDuality）。
- **ガロア表現**：定義と局所条件 → [機械：関手のコホモロジー → p 進比較 → 志村] → 存在 → 底変換・局所大域整合性 → TW・セルマー（＋GoodTwists の一般部）。

## 5. Mathlib との関係

読み方：Mathlib（`grh-snapshot/.lake/packages/mathlib`）を名前で grep。調べたのは、周期環、$\mathbb{C}_p$、チルト、θ、Witt、円分指標、絶対ガロア群、Frobenius、Ext、四・五の補題、外積、平方零拡大、ネーター正規化、Weierstrass、Newton、Wedderburn–Artin、ヒルベルト 90、Gauss 和、ヤコビのテータ、Pic、分割冪、指標の約 25 個。補題の網羅はしていない。

| 分類 | 自前 | Mathlib | 注 |
|---|---|---|---|
| (a) 同じ。**二重の定義** | `valRingCp p`（General）＝`OC`（`Cohomology/Etale/PadicTestAlgebras.lean:68`） | `PadicComplexInt p`（`𝓞_ℂ_[p]`、`NumberTheory/Padics/Complex.lean:251`） | 注釈が「同じ元を持つ」と書く。Subring と ValuationSubring の違いだけ |
| (a) 既に使っている | `OFlat := PreTilt OC p`、`Ainf := WittVector p OFlat`、`theta := fontaineTheta`、`H := Abelian.Ext`、`cyclotomicGp := cyclotomicChar`、Wedderburn–Artin、`IsArithFrobAt`（1 か所） | 同じもの | — |
| (b) 近い | `BdRPlus`（$B^+$ の ξ 進完備化） | `BDeRhamPlus`（$W(R^\flat)[1/p]$ の $\ker\theta$ 進完備化） | Mathlib には $A_{\max}$、$B^+$、$B_{\max}$、Frobenius、ガロア作用、DVR の証明が無い |
| (b) | `newtonPoly`（`Pseudorepresentations.lean:435`） | `MvPolynomial.psum`・`esymm` の Newton の恒等式 | 自前の漸化式 |
| (b) | `Lift.Chart.weierstrassRemainder` | `PowerSeries.IsWeierstrassDivisionAt` | 完備局所環の一般形が Mathlib にある |
| (b) | `IsNoetherNormalization`（射影、線形形式、標数 0） | `RingTheory/NoetherNormalization`（Nagata、アフィン） | 次数付きの版が無い |
| (b) | `LongExactSeq`（ℕ 添字の Ab）、四・五の補題 | `ComposableArrows`、`Abelian/DiagramLemmas/Four` | 自前で一度ずつ証明している |
| (b) | ヒルベルト 90（GL_n、Artin・副有限環、法 m） | `GroupCohomology/Hilbert90`（体の単数） | 一般化は無い |
| (b) **同じ概念の二重** | `IsProfiniteRing`（hyperfilter で列の極限が一意） | 位相環の compact＋totally disconnected、`ProfiniteGrp` | 定義の形が独特 |
| (b) | `IsSqZeroExt`、`HodgeTest.sqZeroExt` | `TrivSqZeroExt`（13 ファイルが既に参照） | — |
| (b) | テータ関数（多変数、Appell–Humbert） | `jacobiTheta₂`（1 変数） | — |
| (c) 無い | ホール代数、Green の指標、新谷降下、岩堀・放物型、キシン加群、$A_{\max}$・$B_{\max}$、結晶表現、ホッジ・テイト写像、関手のエタール・コホモロジー、固有底変換、アーベルスキームのモジュライ、PEL、擬表現（トレースから表現）、Taylor–Wiles | — | — |

## 6. 届かない宣言（`who` が空）

読み方：機械の集計。そのうえで種類はソースの行を見て分けた（`unreached.tsv`、`unreached_real.tsv`）。

| フォルダ | 計 | 自動生成（ctorIdx、match、splitter） | 構造体の欄 | instance | simp/ext | 本当に使われていない候補 |
|---|---:|---:|---:|---:|---:|---:|
| Shimura | 63 | 15 | 40 | 1 | 0 | 7 |
| Cohomology | 70 | 29 | 21 | 0 | 3 | 17 |
| PadicHodge | 44 | 6 | 12 | 4 | 6 | 16 |
| PadicComparison | 16 | 8 | 0 | 7 | 0 | 1 |
| GaloisRep | 26 | 4 | 11 | 0 | 0 | 11 |
| LocalGL | 5 | 0 | 2 | 1 | 2 | 0 |
| 計 | 224 | 62 | 86 | 13 | 11 | 52（409 行） |

- 構造体の欄は、無名の構成子で作るので、射影が使われていないだけ。例：`IsGenericChart`（`LinearIndependence.lean:60`）、`IsNoetherNormalization.GaloisClosure`（`NoetherNormalization.lean:432`）、`TangentBoundData` の私的な欄。不要ではない。
- 52 のうち 30 は 1〜4 行の `_apply`・`_def` で、dsimp が使う rfl の補題かもしれない（データに出ない）。
- 不要と見る候補（5 行以上、22 個・345 行）。2 段目以降の宣言は、届かない宣言からしか使われていない。

| ファイル | 宣言（行数） |
|---|---|
| `PadicHodge/KummerCharts/Bicommutant` | `adjoinEDivP`（4）、`adjoinEDivPClosure`（7）、`adjoinEDivP_le_bicommutant`（5）、`extendedCoord_oneIndex_aeval_mem_adjoinEDivP`（36）、`adjoinEDivPClosure_eq_bicommutant`（42）。注釈で主結果の「$S_B$ は $S[E/p]$ の閉包」とされている |
| `PadicHodge/Kisin/RadiusLemma` | `exists_E_pow_mul_eq_tau_pow_mul_iff`（16、注釈の主結果）、`mem_S_of_E_pow_mul_mem_bicommutant`（14） |
| `PadicHodge/Kisin/FrameTheorem` | `free_kisinModule`（8）、`valueFieldPoints_frobKisinAinf_eq_span`（16） |
| `PadicHodge/Characters` | `isPotentiallyCrystalline_of_unramified_char`（19） |
| `GaloisRep/Pseudocharacter/Pseudorepresentations` | `New.Selmer.eq_bot_or_eq_top_of_span_eq_top`（32）、`New.Selmer.exists_eq_smul_of_conj_eq`（60） |
| `GaloisRep/Hilbert90/TameActions` | `normWitnessOfList`（5）、`_spec`（8）、`IsTameAtLevel.exists_normWitnessOfList`（11） |
| `GaloisRep/TaylorWiles` | `BaseLevel.exists_orbit_weight`（13） |
| その他 | `GaloisRep/BaseChange/CommutingHeckeFamilies`：`atPlace_baseChangeGf`（5）。`Cohomology/Hodge/GrothendieckSymbol`：`map_cup_symbolClass_eq_map_symbolClass`（11）。`Cohomology/PointClass/ProjectiveSpace`：`projSpace.isUnit_and_exists_eq_affinePoint_of_mul_eq_zero`（12）。`Cohomology/Etale/LongExactSequences`：`Comparison.pull_apply`（9） |

## 7. この証明に固有の事情

読み方：grep と注釈。

- **`HasPrimitiveRoot5040`**（定義は `General/NumberTheory/NumberFieldEmbeddings.lean:130`）が使われている所：
  - GaloisRep の 13 ファイル（68 行）、Shimura の 3 ファイル（`PELDataExistence`、`HeckeData:913`、`Eigenspace`）。
  - `IsStep E' μ` の中にもある（`PrimeDegreeTransfer` の注釈：「$E$ は 1 の原始 5040 乗根を含む」）。
  - 主定理は `WeilData E`（5040 乗根、$\jmath$、イデール $\alpha$、分解指標）を仮定する。
  - `PELDataExistence.lean:107` では、5040 乗根から $\gamma^2=-1$、$\bar\gamma=-\gamma$ を作っている（$i$ の用途）。
  - `HeckeData.lean:931` では、$5040=e\cdot m$ と $4k<\varphi(m)$ を使って、分解する素点の上の素点を選んでいる。
- **`CMFieldWithRoot5040`**（`GaloisRep/Main/SelmerModules.lean:83`）：CM 体と 5040 乗根を束ねたクラス。GoodTwists が 190 か所で使う。
- **`QuadField d`**（$\mathbb{Q}(\sqrt{-d})$、$d\equiv 3 \bmod 4$）：265 箇所。`IsSplitPrimeToDisc` は 44 箇所。主定理の証明は $\mathbb{Q}(\sqrt{-d})$ の上の分解する素点の上で進む（`SplitCase`、`HeckeTower`、`Transfer`）。
- 「安全な素点」`IsSafe*`（50 箇所）、`IsSafeGoodPEL`：名前が使い道。
- 名前空間：
  - 組の全宣言が `New.`。
  - 使い道の名前：`New.Lift`（456、PadicHodge）、`New.Patching`（88＋17）、`New.Selmer`（20、Pseudocharacter）。
  - `New.Variety` は Cohomology・PadicComparison・Shimura で 2,270。
  - 接尾辞 `_lib`：`instNeZeroNatFactorial_lib`、`instIsLocalRing…_lib`、`instAlgebraPadicIntWittVector_lib`。
- `SeedRepresentation`：「奇数階数、カスプ型、自由なジャンプ」の仮定は、この証明の道筋のための場合分け。注釈は弱い形と明記している。

## 8. 整理の案（大まかに）

読み方：推測。向きは 3.3 の `layout_check` で確かめた（宣言の依存の上だけ。Lean では試していない）。

1. **ヒルベルト 90、有限体上の GL の指標、複素テータを、組から出して下の土台へ**。
   - `IsTameAtLevel`・`IsProfiniteRing` をヒルベルト 90 へ。
   - YoungDiagram のラベル、ThetaFunction の一般部と同じ並びに置く。
2. **ガロア表現の定義を一つの層に**：`Main/Defs`、`LocalConditions`、`AttachedRepresentations`、`GoodReductionCriterion`、`PadicHodge/Characters`、`HeckeAvatars`（L1）。周期環のすぐ上、コホモロジーより下。
3. **Cohomology と PadicComparison を、主題で四つに切り直す**：関手のコホモロジー／p 進の試験環と降下／理論の比較と射影直線／ホッジ・テイトと点の類（3.3）。`PadicTestAlgebras` は周期環へ、`EllAdicCohomology` は試験環の上へ。
4. **機械（約 3,000 宣言）を一つの箱として扱う**。
   - 入口は `exists_rep_of_cuspidal_type` だけ。
   - 化身の局所大域整合性がこの箱に依存していることは、改めて検討する価値がある（類体論から直接出るはずの主張）。
   - Lean の書き換えでこの依存を切れるかは、まだ調べていない。
5. **New と合わせる三つ**：
   - Kisin＋Lifting＋CrystallineDuality。
   - TaylorWiles＋AuxiliaryHecke。
   - セルマー加群＋GoodTwists/Selmer。
6. **Mathlib へ寄せる候補**：`valRingCp`/`OC` → `PadicComplexInt`。`LongExactSeq` → `ComposableArrows`。`newtonPoly` → Newton の恒等式。$B_{dR}^+$ を `BDeRhamPlus` と比べる。

## 確かでない所

- 機械と直接の分け方は「全部」の辺で数えた。定義の中の choose だけを通る辺も含む。門を変えると数は動く（門 1 つで 2,966、門 10 で 3,196）。
- 「使われていない候補」の短い `_apply`・`_def` は、dsimp が使っていてもデータに出ない。
- 構造体の欄と判定したのは、ソースの行の形による推測。
- `layout_check` は Lib にも当てるよう写しを 1 行直して使った。
  - 59 宣言の移動は、逆向きの辺を消すために機械的に足したもの。数学として自然な置き場所かは、一つずつは見ていない（特に FlatBaseChange の 16 宣言、AdelicTorsion の 20 宣言）。
  - ファイルの輪が 2 つ残っている。
- フォルダの表に出る `DiscreteSeries/SiegelWeil/Weil → GaloisRep` の辺（12、2、2）は、共有の `_proof_N` を除くと宣言の単位で 0。除いた見方の方が正しいと考えたが、確かめてはいない。
- Mathlib は名前の grep だけ。補題の重なりは見ていない。`BdRPlus` と `BDeRhamPlus` が同型かは、古典的にはそうだが、Lean では確かめていない。
- 主題の地図は冒頭の注釈による。証明を読んだのは 2.2 と 7 で挙げた主張だけ。
- `HasPrimitiveRoot5040` の各箇所での用途は、`PELDataExistence` と `HeckeData` 以外は確かめていない。
