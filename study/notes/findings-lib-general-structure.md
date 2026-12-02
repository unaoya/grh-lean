# Lib の下調べ：類体論と一般の土台（General、ClassField、Analytic、Cyclotomic）

対象：`grh-snapshot/src/Lib`（印 snap-20261202-13）のうち、`General`（94 ファイル、28,164 行、2,187 宣言）、`ClassField`（56 ファイル、26,659 行、1,489 宣言）、`Analytic`（10 ファイル、151 宣言）、`Cyclotomic`（5 ファイル、148 宣言）、`Base.lean`・`Speed.lean`。宣言の数は `lib-users.tsv` の数え方（自動生成を親に寄せたもの）。

## 結論（30 行以内）

1. **General は、Lib 全体の一番下として、依存の向きはきれい。** General から上（Lib のほかのフォルダや New）への辺は 2 本だけ。2 本とも、自動生成の補題を親に寄せたための見かけの辺です（import で届かないことを確かめた）。
2. **ただし General の中身は「一般」ではない部分が大きい。** 使い手だけで分けると次のとおり。
   - 良いひねりだけ：831（38%）。
   - ポアンカレ写像だけ：172。テータ・jet だけ：80。離散系列だけ：41。交換だけ：39。
   - 広く使われる（使い手 4 以上）：708。
   - 良いひねり用は、`Geometry/` 全部（スキームと点の関手、541 宣言。使い手は志村・コホモロジーで、その先が良いひねり）と、ℓ 進の係数環・長さ・フィッティング（337）。
3. **ClassField も 39% が良いひねりだけ**（588）。広く使われるのは、ガロア群と素点の語彙、ヘッケ指標、ヘッケ L 関数。
4. **ClassField が輪に入る原因は、外へ出る細い辺の 5 か所に集まる。**
   - `Avatar/`（GaloisRep・PadicHodge・GLn・Shimura へ）。
   - `LocalDuality/CrystallineDuality`（PadicHodge へ 131 辺）。
   - `HeckeCharacter/{TameModulus,SplitTameCharacters,SplittingCharacters}`（Weil へ 179 辺。名前空間は `Exchange`）。
   - `Grunwald` の後半（`GaloisRep.IsStepOfLocalChar`。WeilData を使う）。
   - `hilbert90_finite_idele` への 1 辺。
5. **上の 5 か所を外すと、ClassField の本体（1,313 宣言）は「Adelic の基礎 20 ファイル ＋ `Places/Ideles`」のすぐ上、Lib のほかの全部の下に置ける。** 残る逆向きの辺は 1 本ずつの 4 本（3 節）。
6. **まとまりの表** `study/tools/lib-general-clusters.json`（21 まとまり）を作りました。31 宣言を動かすと、組の中の順で逆向きの辺が 0、分けた後のファイルの輪も 0 です（依存のデータの上で確かめただけ。Lean では試していない）。
7. **New との境目に、分ける理由の見えない所が多い。**
   - `Lib/General/LinearAlgebra` と `New/LinearAlgebra`：付値環の上のエルミート形・スミス形が 3 か所に分かれている。
   - 「ℂ ≅ ℚ̄_p」の定義が 3 つある（`PadicIso`、`PadicPlace`、`PrimePadicIso`）。
   - `GramDeterminant` は積公式だけが使う。
   - `ResidueSums`・`MatricesNearIdentity` は離散系列だけが使う。
   - Analytic は判定法（A1）と素数定理（A2）の二つで、それぞれ New の 1 フォルダだけが使う。
8. **Mathlib との関係。** 多くの定義は、すでに Mathlib の上の別名か、薄い束ねです（`FinPlace`＝`HeightOneSpectrum`、`Ω`＝`AlgebraicClosure ℚ`、`QZ`＝`AddCircle`、`IsFullRankLattice`＝`IsZLattice`＋離散、`DVR`、`ThePrime` など）。
   - 概念が二重になっている所：`decompGroup`／`inertiaGroup`／`IsFrob`／`IsProGalois`（Mathlib の `ValuationSubring.decompositionSubgroup`・`inertiaSubgroup`・`AlgHom.IsArithFrobAt`・`InfiniteGalois`）。
   - ほかに、連続コホモロジーの自前の `Z1`・`H2`（Mathlib に `ContinuousCohomology` が在る）、`Selmer.gaussVal`（`Polynomial.gaussNorm`）、`U J`（`Matrix.unitaryGroup` は $J=1$ だけ）。
9. **届かない宣言は 129。** そのうち、本当に使われていないと見るものは 54 です。`HeckeCharacter/SplittingCharacters` は 11 宣言中 8 が届きません（分裂指標の言い換えの理論ごと未使用）。
10. **固有の事情。**
    - `HasPrimitiveRoot5040` は General で定義され、General・ClassField の 9 ファイルが仮定に使う。
    - `PrimeSevenModEight` も General にある。
    - Analytic に丸めが残っている：$10^{10}\le l$、$l^{-25}$、$12/l^{22}$。
    - 使い道の名前空間が多い：`Variety` 293、`Selmer` 158、`OddPart` 144、`Floors` 82、`Lift` 59、`DiscreteSeries` 53、`Exchange` 51 など。
    - 名前空間が `New.` のままの宣言は約 97%。

## 読んだ範囲

| 対象 | 読み方 |
|---|---|
| 担当の 167 ファイル | 冒頭の注釈の先頭 7〜10 行を全部 |
| 約 60 の定義（`show_decl.py`） | 主張・docstring（一部は本体も） |
| 依存の辺 | `lib-users.tsv`、`decls.*.tsv` を機械で集計 |
| Mathlib（固定の版） | 約 70 の名前を grep。主な所は定義の行を読んだ |
| `code-quality.md` 7 節、`findings-setting-numbertheory-structure.md`、`findings-parameters-generality.md` の追記、`PARAMETERS_B.md` | 該当の節 |
| `findings-thetalift-automorphicform-structure.md` | 形の手本として冒頭 |

証明はほとんど読んでいません。

## 1. フォルダ・サブフォルダの主題

**読み方：冒頭の注釈を読んだ（主張だけ）。文献は注釈にあるもの。**

### General

| サブフォルダ | 主な定義（式） | 主な定理 |
|---|---|---|
| `Algebra/`（21） | `IsAbsIntegrallyClosed`（正の次数のモニックが根を持つ）。`frobPow`＝$x\mapsto x^{p^f}$。`shiftDiff`＝$(x_j)\mapsto(x_j-\pi x_{j+1})$。`Selmer.fittingIdeal N`＝$(\det B : B \text{ の行が } N)$。`relLength S T`＝$\ell(S/(S\cap T))$。`expSubst`、`primePowerSeries`＝$\sum_{i\in I}z^{p^i}$ | 長さで行列式の付値を抑える（`exists_rows_addVal_det_le`）。$v(g)\ge 1/(p-1)$ なら $\exp g$ は整（Bosch–Güntzer–Remmert）。多変数多項式の消える次数（Alon） |
| `Analysis/`（6） | `strongIntegral`、`taylorAtZero f`＝$\sum f^{(n)}(0)z^n/n!$、`matrixFourier`＝$\rho\mapsto\sum_v f(v)\psi(\mathrm{tr}\,\rho(v))$ | 華羅庚の行列式の負冪の積分の評価（Hua）。分離した点の詰め込み $(1+2R/m)^d$。ソボレフの跡の不等式 |
| `Geometry/`（13） | `LineBundle`（被覆と正則関数の余輪体）、`Pic X`、`ProjSpace ι`＝$\mathrm{Proj}\,\mathbb Z[X_i]$、`EtaleChart`、`IsAbelianScheme`、`ValuativeArc`（分数体 ℂ の付値環） | 平坦降下、セールの定理（絶対フロベニウスで $l^f$ 倍）、アーベルスキームの整性、弧の近くの滑らかさ |
| `Groups/`（5） | `U J`＝$\{g: g^*Jg=J\}$、`intGL`、`congruenceGL`、`Shape`・`BesselIndex`・`besselU`、`kroneckerPi`、`levi`、`virtualChars`、`twistedNorm` | 有限群の指標の既約判定（ウェダーバーン経由） |
| `LinearAlgebra/`（21） | `IsValuationPair R`、`ValuationPairOps`（計算できる行基本変形）、`IsIntMatrix`、`colLattice`、`principalMinor`、`signMatrix ε`・`USign ε`、`TensorChain` | `IsValuationPair.smith_normal_form`、`hermite`、$0\le P\le Q\Rightarrow|\det P|\le|\det Q|$、シルヴェスターの慣性法則、アミツール、ヤコビの公式（行列式の微分）、オーエルバッハの補題 |
| `MatrixMinors/`（2） | `weightMinors w x`＝$\prod_t$（主小行列式）、`formGram` | コーシー・ビネ、フィッシャー、アダマール |
| `Measure/`（6） | `genIndex`（`distribHaarChar` の逆）、`Floors.Place`（二次曲面の「場所」）、`quadricMeasure`、`LeFibreMeasure`、`HasGaussianIntegral` | ハール測度の一意性、二次曲面の分解の存在と一意性、層ケーキの評価 |
| `NumberTheory/`（16） | `FinPlace`＝`HeightOneSpectrum (𝓞 E)`、`w.q`＝`absNorm`、`CMType`、`HasPrimitiveRoot5040`、`QuadField d`＝$\mathbb Q(\sqrt{-d})$、`chiK`、`entireL`、`CoeffRing ℓ`、`ellVal`＝$-\log_\ell|x|$、`Selmer.gaussVal`＝$\min_i(v(y_i)+\rho i)$ | $d\equiv7\ (8)$ のときの整数環と差積、虚二次体の素数の分解、ℓ 進で有界なら代数的、長さ＝$\log_{\#k}$（濃度） |
| 直下 | `Combinatorics`（q 二項定理、シューア多項式）、`FullRankLattices`、`Topology`（チューブ補題、$1+4\mathbb Z_\ell$ 値の指標の像は前巡回的） | |

### ClassField

| サブフォルダ | 主題 | 主な結果 |
|---|---|---|
| `GaloisActions/` | 語彙：`Ω`、`IsProGalois`、`IsLocalGalois`、`decompGroup`＝stabilizer、`inertiaGroup`、`IsFrob A q σ`（$\sigma x-x^q\in\mathfrak m_A$） | |
| `Places/`（13） | 素点＝`ValuationSubring Ω`、分解群の局所化、円分指標、局所体、イデール、S 単数、馴分岐 | $efg$ の公式（Mathlib の言い換え）、無限ガロアの対応、S 単数定理（Mathlib の単数定理から） |
| `GaloisCohomology/`（5） | 連続コホモロジー `Z1`・`H2`・`DiscreteModule`、`QZ`、シャピロ、ヒグマンの判定法 | 制限・短完全列・コサイクルの数 |
| `LocalDuality/`（4） | 不変量 $\mathrm{Br}(k)\cong\mathbb Q/\mathbb Z$、クンマー、双対の不等式、結晶的双対 | $\#X\cdot\#W\le\#M^{2+d}$。結晶的格子の完全対（Serre, Milne） |
| `Local/`・`Global/`（10） | 局所・大域アルティン写像、相互法則、存在定理（総虚体）、ABHN、チェボタレフ（定性的）、ハッセのノルム定理、CM 共役 | 第二不等式、存在定理（Milne、Neukirch） |
| `Grunwald.lean` | 素数次のグルンヴァルト。後半は CM の一歩（`IsStepOfLocalChar`）とヴェイユのデータ | |
| `HeckeCharacter/`（5）・`HeckeL/`（3） | `HeckeChar`、`AutChar`、`AlgHeckeChar`、`IsHeckeOfType`、`eulerProd`、イデールのテータ和 | $\psi^2\ne1$ なら $s\ge1$ で $L^S\ne0$（Tate） |
| `GreenbergWiles/`（6）・`SelmerConditions/`（2） | 関係、セルマーのコサイクルの数 | グリーンバーグ・ワイルズの公式の形（Darmon–Diamond–Taylor） |
| `Avatar/`（2） | ヘッケ指標の ℓ 進アバターの局所大域整合 | `avatarCompatAt_of_hasPrimitiveRoot5040` |
| `CyclicIndex/` | `cokerKerIndex f`＝$\#\mathrm{coker}/\#\ker$ | テイトの指数公式 |

### Analytic と Cyclotomic

| ファイル | 主な結果 |
|---|---|
| `Analytic/QuadraticTwist` | 悪い素数 $d\le X$ は $O(X^{1-\delta/2})$ 個（`zero_density_quadTwist`） |
| `Analytic/Landau`、`EntireLFunction`、`ZeroSymmetry` | ランダウの補題、片側の評価から零点が無いことへ（Montgomery–Vaughan） |
| `Analytic/PolyaVinogradov`、`DirichletTheta` | $\|\sum\chi\|\le2\sqrt q(1+\log q)$。$L(s,\chi)$ をメリン変換で表す |
| `Analytic/PrimeNumberTheorem/` | 零の無い領域 $\mathrm{re}\,s\ge1-l^{-25}$。$p\equiv1\pmod{M^k}$ で $\log p\in[U,U+W]$ の素数が在る |
| `Cyclotomic/` | スティッケルベルガー（弱い形）、ヴォロノイの合同式（$X\le2^{(N+e+3)^6}$）、コリヴァギンの系、奇部分の Ш の一様な評価（Washington、Rubin、Coates–Sinnott） |
| `Base`／`Speed` | エルミート内積の随伴 1 補題（`star_mulVec_dotProduct`）／速さの設定 |

## 2. 使い手で分けたまとまり（ファイルの単位）

**読み方：機械の集計。** `lib-users.tsv` の `who` で分けました。GT＝良いひねりだけ（GoodTwists ±LowerBound）、PM＝ポアンカレ写像だけ、EX＝交換だけ、TJ＝テータ・jet だけ、広い＝使い手 4 以上。表は `study/tools/lib-general-clusters.json`。

| まとまり | ファイル | 宣言 | GT | PM | EX | TJ | 広い | 届かない | 目立つほかの使い手 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| B0 Base・Speed | 2 | 3 | | | | | 3 | | |
| G1 数体・素点・虚二次体 | 10 | 196 | 18 | 3 | | 1 | 142 | 15 | |
| G2 ℓ 進係数・長さ・ガウス付値 | 14 | 337 | 268 | | | 8 | 26 | 13 | GT＋ProductFormula 17 |
| G3 スキームと点の関手 | 26 | 541 | 496 | | | | 21 | 14 | |
| G4 冪級数・jet・多項式 | 7 | 123 | 12 | | 4 | 70 | 17 | 3 | ElementaryDivisors 11 |
| G5 行列群・エルミート・指標 | 15 | 411 | 36 | 5 | 3 | | 263 | 10 | ThetaLift 22 |
| G6 付値の対の正規形 | 9 | 235 | | 40 | 1 | | 139 | 23 | |
| G7 測度・二次曲面・ベッセル群 | 8 | 242 | 1 | 124 | | 1 | 90 | 4 | |
| G8 交換の道具 | 3 | 52 | | | 31 | | 9 | | |
| G9 小品 | 3 | 50 | | | | | 1 | | DiscreteSeries 41、ProductFormula 6 |
| C1 ガロア群と素点 | 12 | 374 | 73 | | | 3 | 282 | 4 | |
| C2 連続コホモロジー・局所双対 | 10 | 264 | 87 | | | | 162 | 10 | |
| C3 局所・大域類体論・グルンヴァルト | 8 | 213 | 111 | | | | 101 | 1 | |
| C4 セルマー（GW、結晶的双対） | 9 | 270 | 258 | | | | | 11 | |
| C5 CM 体と分裂指標 | 6 | 77 | 39 | | | | 11 | 5 | GT＋NT 18 |
| C6 ヘッケ指標・L 関数 | 5 | 181 | 2 | | 2 | 1 | 138 | 6 | |
| C7 交換のための U(1) の指標 | 4 | 86 | | | 34 | | 25 | 9 | |
| C8 アバター | 2 | 24 | 18 | | | | 4 | | |
| A1 判定法の解析 | 6 | 101 | | | | | | | Criterion 86 |
| A2 素数定理 | 4 | 50 | | | | | | | NumberTheory 48 |
| Y1 奇部分の Ш | 5 | 148 | 13 | | | | | 1 | LowerBound 134（良いひねりの D への当てはめ） |

### 名前と使い手が合わない所（確かめた）

| ファイル | 名前の場所 | 実際の使い手 |
|---|---|---|
| `General/Geometry/*`（13 ファイル）、`Algebra/{FunctorConstructions,RepresentablePointFunctors,AbelianFunctorOperations,PreValuationTestRings,…}` | General | 志村・コホモロジー・p 進比較だけ（その先が良いひねり） |
| `General/Groups/BesselGroups` | General/Groups | ポアンカレ写像（New.PoincareMap → General の 36,842 辺のうち 22,342 がここ。`Shape` の型） |
| `General/Measure/{QuadricDisintegration,FibreMeasure}` | General | PM 80 ＋ Lib.DiscreteSeries・SiegelWeil |
| `General/Algebra/{FittingIdealsAndLengths,BlockFittingBound,SharpMinors}` | General | 良いひねり（名前空間 `Selmer`） |
| `General/Analysis/FiniteFourier`、`LinearAlgebra/PartnerAlgebra` | General | 交換（名前空間 `Exchange`） |
| `General/Algebra/ResidueSums`、`LinearAlgebra/MatricesNearIdentity` | General | 離散系列だけ（名前空間 `DiscreteSeries`） |
| `General/MatrixMinors/GramDeterminant` | General | New.ProductFormula だけ |
| `ClassField/HeckeCharacter/SplitTameCharacters`・`TameModulus` | ClassField | 交換（名前空間 `Exchange`。`thetaIntegral`、`localDatum` まで在る） |
| `ClassField/LocalDuality/CrystallineDuality` | ClassField | 良いひねりの Lifting・PadicHodge.Kisin |
| `Cyclotomic/` | 円分体 | 良いひねりの評価（奇部分の Ш）だけ |

### 一つのファイルに使い手が混ざっている所（確かめた）

| ファイル | 中身の混ざり方 |
|---|---|
| `General/Topology` | GT 16、広い 12、届かない 10。`FinComplexSpace` の定義まで入っている |
| `General/Combinatorics` | q 二項（SiegelWeil 用）、シューア多項式（`Variety` 用）、ファイバーの和 |
| `General/Analysis/MeanValueAndTaylor` | TJ 11、EX 4、広い 6 |
| `General/LinearAlgebra/IntegralLattices` | PM 24、広い 40。ベッセルの補題 4（`mem_besselU`、`splitGram_*`）が入っている |
| `General/LinearAlgebra/TensorChains` | 使い手はほぼ ThetaLift。有限体上の安定化群の指数も入っている |
| `General/Algebra/MultivariatePolynomials` | 単因子 11、GT 5 |
| `ClassField/GaloisCohomology/ContinuousCocycles` | コホモロジーと、局所体の語彙（`fixedFieldOf`、`IsUniformiser`、`residueCard`、`ordRat`、`cyclotomicCharMod`、`QZ`）。後者を Places が使う |
| `ClassField/Grunwald` | グルンヴァルトの定理と、GaloisRep の一歩（`GaloisRep.IsStepOfLocalChar` など 14 宣言。WeilData を使う） |
| `ClassField/Global/CMSplittingCharacters` | GT 17、GT＋NT 14、広い 6 |

## 3. 輪を作っている辺と、上下の順

**読み方：機械の集計。** 宣言の単位の辺です（`drop_shared_proofs`）。順の検査は `layout_check.py` を Lib に効くように写したもの（作業用のフォルダの `layout_check_lib.py`。変えたのは規則の当て方だけ）で行いました。Lean では試していません。

### 3.1 General・Analytic・Cyclotomic

- General が上を使う辺は次の 2 本だけです。
  - `FinPlace` → `FinPlace.comap`（Adelic）。
  - `TensorChains.compUpTo` → New.ThetaLift の `compUpTo.match_1.splitter`。
- どちらも、自動生成の補題を親に寄せたための見かけの辺です。import の閉包で届かないことを、前者は検査の道具で、後者は Lib が New を import できないことから確かめました。
- **General は輪の外で、一番下。**
- Analytic は General だけを使います。Cyclotomic は ClassField・GaloisRep・General・Analytic を使います。どちらも輪の外です。

### 3.2 ClassField の外への細い辺（ClassField → 輪のほかのフォルダ）

| 向き | 辺 | どこから | 何を |
|---|---:|---|---|
| → GLn | 6 | `Avatar/LocalGlobalCompatibility` だけ | `WeylIndex`、`BasisTableau`、`Space.weightRep` |
| → Shimura | 1 | 同上 | `Variety.classAut_eq_bot` |
| → GaloisRep | 57 | Avatar 56、`HeckeCharacter.Basic` 1 | `GaloisRep.decompRep`、`IsGoodAt` など／`hilbert90_finite_idele` |
| → PadicHodge | 166 | `CrystallineDuality` 131、Avatar 35 | `PadicHodge.Crystalline.Basic` ほか |
| → Weil | 197 | `TameModulus`・`SplitTameCharacters`・`SplittingCharacters` 177、`Grunwald` 18、Avatar 2 | `WeilData`、`Modulus`、`AutChar.spaceChar`、`Heisenberg.*` |
| → Adelic | 2,573 | 大部分は `FiniteAdeles.Basic`（1,233）・`IdeleMaps`・`LocalIdeleComponents` | |

ClassField に入る辺のうち、ClassField が下であるべきもの：

| 向き | 辺 | 中身 |
|---|---:|---|
| Cohomology → ClassField | 23 | `Ω`、`instFieldΩ`、`ClosurePlace`（GaloisDefs）、`exists_comap_intQpBar_eq` |
| PadicComparison → ClassField | 69 | GaloisDefs と `Period.OverGp`（PadicRepresentations） |
| Adelic → ClassField | 54 | `adeleExtension`（PAdicGauge 13）。`SplittingChar.υ`・`HeckeChar`（`LocalFactors` の upsilon 補題 4 つ）。`mem_idelesUnitOff` など（IdeleModulus 5）。`hasse_norm`、`frequently_prime_q`、`exists_sign_principalIdele_mul_norm_eq_one` |

### 3.3 動かしたときの検査

**案 A（ClassField の位置）。** 順は Base < General < Analytic < Adelic の基礎 < ClassField の本体 < 輪のほかの全部 < ClassField の上の部分 < Cyclotomic です。
- **Adelic の基礎**は、ClassField の本体が使う Adelic の 14 ファイルと、その閉包の計 19 ファイル（`WittTheorem` を除く）に、`Places/Ideles` を加えたもの。
- **ClassField の上の部分**は、Avatar、CrystallineDuality、C7、`Local/AdelesAtPlaces`。
- 宣言の上書きは 18 です。
  - upsilon の 4 補題を `ClassField/SplittingCharacters` へ。
  - Grunwald の一歩の 14 宣言を、ClassField の上の部分へ。
- 結果：分けた後のファイルの輪は 0。逆向きの辺は次の 4 本です（どれも 1 宣言の証明か、定義の中の証明）。

| 使う側 | 使われる側 | 案 |
|---|---|---|
| `Places.Ideles.instNonarchimedeanGroupUnits𝔸f` | `QZChar.instNonarchimedeanGroup` | インスタンスを GaloisActions へ |
| `CMSplittingCharacters.prod_div_norm_eq_one_of_mem_idelesUnitOff` | `WittTheorem.exists_unit_star_mul_self_eq` | この補題を Adelic の基礎か General へ |
| `ComponentsAndBlockSums.Weil.normNegOne` | 同上 | 同上（Adelic の中の辺） |
| `HeckeCharacter.Basic.exists_snd_div_divStar_finIdeleIncl_eq_one` | `GaloisRep.Hilbert90.hilbert90_finite_idele` | 移すには `IsTameAtLevel`（LocalGL）ごと要る。使う側を上へ出す方が軽い（推測） |

- 「輪のほかの全部 → ClassField の上の部分」の 209 辺は想定どおりです。この上の部分は、使い手のフォルダの中（Weil と SiegelWeil の間、PadicHodge.Crystalline と Kisin の間、GaloisRep の中）へ移す前提だからです。

**あるべき順の案（フォルダ）。**
- 順は Base・Speed < General < Analytic < Adelic の基礎（有限アデール・イデール） < ClassField（本体） < {Cohomology、PadicComparison、PadicHodge、Shimura、GaloisRep、LocalGL、GLn、Weil、SiegelWeil、DiscreteSeries、Adelic の残り} < Cyclotomic です。
- ClassField の上の部分の行き先は次のとおり。
  - C7 → Weil（または New/Exchange）。
  - CrystallineDuality → PadicHodge（または New/GoodTwists の LocalLoss）。
  - Avatar と Grunwald の一歩 → GaloisRep。

**案 B（組の中の順。まとまりの表）。**
- 順は B0 < G1 < G2 < G5 < G6 < G7 < G8 < G9 < G3 < G4 < A1 < A2 < C1 < C2 < HeckeL < C3 < HeckeCharacter < C5 < Grunwald < C7 < C4 < C8 < Y1 です。
- 動かすものは、ファイル 2 つ（`PadicGaloisIsometry` → G2、`TwistedNorm` → G5）と、31 宣言です。
  - `ContinuousCocycles` の語彙 16 と `unramifiedChar` 3 を入れ替える。
  - `HasLeftInv`、`parabolic`、ベッセルの 4 補題、`starRingOfInvolution`、`analyticAt_weightMinors`、`relIndex_*` 3。
- 結果：逆向きの辺 0、ファイルの輪 0。

## 4. New との境目

**読み方：依存の集計と冒頭の注釈。分けた理由は推測。**

| 境目 | 何で分かれているか | 理由が見えない所 |
|---|---|---|
| `Lib/General/LinearAlgebra`・`MatrixMinors` と `New/LinearAlgebra` | New 側は General だけを使い（67 辺）、逆は 0。New 側の `LeviSchur` は `BesselGroups.levi`・`kroneckerPi` を使う（30 辺） | エルミート形・スミス形が 3 か所にある：`General/LinearAlgebra/{HermiteForm,SmithAlgorithm,IntegralLattices}`、`New/LinearAlgebra/ValuationMatrices`、`New/NumberTheory/Size/ValuationRingRowOperations`。ブロックのクロネッカー積が 2 か所にある（`BesselGroups.kroneckerPi`、`New/LinearAlgebra/BlockMatrices`）。`FewTranslates`・`HilbertSchmidt` が `ValuativeArc`（Geometry/HolomorphicJets の中）を使う |
| `General` と `New/ProductFormula` | ProductFormula が使う：`GramDeterminant`（9）、`FittingIdealsAndLengths`（13）、`ImaginaryQuadraticField`（35）、`AdicCompletion`（15） | `GramDeterminant` は使い手が ProductFormula だけ。「ℂ ≅ ℚ̄_p」が三つある：`PadicIso`・`PadicPlace`（General/Algebra/AdicCompletion の中）、`PrimePadicIso`（ProductFormula）。ほかに `complexToCp` |
| `General/NumberTheory` と `New/NumberTheory` の N1（D も P も無し） | N1 は General の上に乗るだけ | `Fields/PadicPlaces`（p 進の素点の移送）は上の三つと同じ主題。`Size/ValuationRingRowOperations` は G6 と同じ主題 |
| `Lib/Analytic` と `New/Criterion`・`New/NumberTheory/Zeros` | A1 は Criterion だけ、A2 は NumberTheory だけ | Zeros（$R_q\to0$）と A2（零の無い領域・タウバー）は一つの主題 |
| `Lib/ClassField`（C4）・`General`（G2・G3）・`Cyclotomic` と `New/GoodTwists` | GoodTwists が使う：`CrystallineDuality`（43 宣言）、`FittingIdealsAndLengths`（53）、`GaussValuation`（25）、GreenbergWiles など | `CrystallineDuality`（`Lift.*`、`Period.*`）と GoodTwists の `Lifting/`・`LocalLoss/CrystallineCocycles` は同じ主題。`Selmer` の名前空間が両側にある |

**合わせた時の主題の並べ方の案**は 8 節。

## 5. Mathlib との関係

**読み方：調べた範囲は次の三つ。** (1) 担当の組の定義 1,173 の名前を全部見て、そのうち約 60 の本体を読んだ。(2) 冒頭の注釈にある主な結果の名前。(3) 固定の Mathlib（`.lake/packages/mathlib`、Lean 4.35.0）を約 70 の名前で grep し、主な所は定義の行を読んだ。補題の一つ一つの照合はしていません。

### (a) Mathlib に同じものが在る（すでに Mathlib の上の別名・薄い束ね。置き換えは名前の付け替え程度）

| 自前 | 中身（確かめた） | Mathlib |
|---|---|---|
| `FinPlace E`、`FinPlace.q` | `HeightOneSpectrum (𝓞 E)`、`absNorm` の別名 | `IsDedekindDomain.HeightOneSpectrum`、`Ideal.absNorm` |
| `Ω`、`ClosurePlace` | `AlgebraicClosure ℚ`、`ValuationSubring Ω` | 同じ |
| `QZ`、`Gp p`、`chiK d` | `AddCircle (1:ℚ)`、`Gal(PadicAlgCl p/ℚ_[p])`、`quadraticChar (ZMod d)` | 同じ（`legendreSym` も在る） |
| `cyclotomicChar`、`cyclotomicCharMod` | Mathlib の合成 | `cyclotomicCharacter`、`modularCyclotomicCharacter` |
| `entireL`、`genIndex` | Mathlib の上 | `DirichletCharacter.LFunction`・`LFunctionTrivChar₁`、`distribHaarChar` |
| `IsFullRankLattice` | `DiscreteTopology L, IsZLattice ℝ L` の class abbrev | `IsZLattice` |
| `DVR`、`ThePrime`、`PadicField`、`Subgroup.IsOpen` | 束ね・別名 | `IsDiscreteValuationRing`、`Fact p.Prime`、`NormedAlgebra ℚ_[p]`、`OpenSubgroup` |
| `Variety.frobPow` | $x\mapsto x^{p^f}$（仮定は $(p:B)=0$） | `iterateFrobenius`（`ExpChar` を仮定） |
| `decompGroup Γ A` | `stabilizer Γ A`（抽象の群） | `ValuationSubring.decompositionSubgroup`（同じ式。群は $L\simeq_K L$） |
| `ResidueSums.eval_derivative_nodal` | 1 行で Mathlib から | `Lagrange.eval_nodal_derivative_eval_node_eq` |
| `:= inferInstance` のインスタンス（`ContinuousAdd ℂ`、`BorelSpace (U J)` など） | 速さのための写し | Mathlib に在る |
| `IndexOfProduct` | 注釈が「Mathlib の `Subgroup.index_pi` は同じ群の場合」と書く | `Subgroup.index_pi` |

### (b) 近いものが在る（何が足りないか）

| 自前 | Mathlib | 違い |
|---|---|---|
| **`inertiaGroup`、`IsFrob`** | `ValuationSubring.inertiaSubgroup`、`AlgHom.IsArithFrobAt` | 自前は抽象の Γ の上で、$\sigma x-x^q\in\mathfrak m$ で定義。Mathlib は分解群の部分群、またはイデアルの上で定義。**同じ概念の二重の定義** |
| **`IsProGalois`**、`Places/ProfiniteGalois`（無限ガロアの対応） | `IsGaloisGroup`（自前はこれを継承する）、`InfiniteGalois`、`krullTopology` | Mathlib の対応は $\mathrm{Gal}(K/k)$ の上。自前は抽象の位相群 Γ の上。**ガロアの対応が二重** |
| **`Z1`・`Z2`・`H2`・`DiscreteModule`**（明示の余鎖） | `ContinuousCohomology`（`TopRep`、一般の $H^n$）、`groupCohomology` | Mathlib の連続版は低次の API が薄い（`LowDegree.lean`）。**概念は重なる** |
| `hilbert90_unitsRep`（射有限・連続） | `groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`（有限ガロア） | 射有限への延長が無い |
| `ShapiroCorestriction` | `GroupCohomology/Shapiro.lean`（離散） | 連続版と $H^2$ の形が無い |
| `Selmer.gaussVal`、`ellVal`、`ellAddVal` | `Polynomial.gaussNorm`（乗法の形）、`PadicAlgCl` のノルム | 加法の付値で、半径 ρ で書いている。**同じ概念** |
| `U J`、`USign` | `Matrix.unitaryGroup`（$J=1$ だけ、Submonoid）、`unitary` | 一般のエルミートの $J$ が無い |
| `PlaceEmbedding`、`CMType` | `InfinitePlace.embedding`（選んだ埋め込み）、`IsCMField` | CM 型の選び方を類として持つ所が無い |
| `𝔸 E`＝(InfinitePlace→ℂ)×𝔸f（Adelic。ClassField の `HeckeChar` が使う） | `NumberField.AdeleRing`、`IdeleGroup` | 総虚体の場合に限った形 |
| `addHaar_eq_of_integral_eq_one` | ハール測度の一意性（定数倍） | 定数を積分で決める所 |
| `PolyaVinogradov.norm_gaussSum_of_isPrimitive` | `gaussSum_mul_gaussSum_eq_card`（有限体） | $\mathbb Z/q$ の原始指標の形が無い |
| `Places/ValuationSubrings` の $efg$ | `Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn` | 注釈が「言い換え」と書く |
| `taylorAtZero` | `iteratedDeriv`、`HasFPowerSeriesAt` | 形式冪級数としての束ね |
| `FiniteFourier` | `ZMod.dft`、`AddChar` の直交 | 行列の上の形（名前は未確認） |
| `MinorProducts.det_mul_eq_sum_minors`（コーシー・ビネ）、フィッシャー、アダマール | `Matrix.det_fromBlocks₁₁`、`PosSemidef.hadamard`（シューア積） | コーシー・ビネもアダマールの不等式も、grep では見当たらない |
| `CountableEmbeddings`（相対のスタイニッツ） | `IsAlgClosed.ringEquivOfCardinalEqOfCharEq` | 相対の形が無い |
| `IsValuationPair.smith_normal_form`、エルミート形 | PID 上のスミス標準形（`smithNormalForm`） | 付値の対の上が無い |

### (c) 無い（grep で見当たらない）

- フィッティング・イデアル。
- 絶対整閉。
- スキームの直線束・ピカール群・アーベルスキーム。
- 点の関手のエタールの図。
- 類関数・仮想指標。
- q 二項定理。
- オストロフスキー・タウスキー、オーエルバッハ、シルヴェスターの慣性、アミツール。
- $\det e^M=e^{\mathrm{tr}M}$。固定の版では `MatrixExponential.lean` の TODO にある。Mathlib の版を上げれば在るかもしれないが、未確認。
- エルブランの商・テイトの指数公式。
- 大域類体論（相互法則、存在定理、チェボタレフ、ABHN、グルンヴァルト）。
- ヘッケ指標。
- ポリア・ヴィノグラードフ、ランダウ、対数冪のタウバー定理。
- スティッケルベルガー、コリヴァギン、ヴォロノイ。

## 6. 届かない宣言

**読み方：機械の集計と、属性の確かめ。** 属性は宣言の前後の行を grep しました。「本当に使われていない」は、Lib・New のどこからも直接の使い手が無いもの。

| 種類 | 数 |
|---|---:|
| 自動生成（`ctorIdx` 37、`_inherited_default` 5、`splitter` 1） | 43 |
| instance・coercion（`instCoeSort…`、`…_lib` の CoeFun 4 など） | 7 |
| `@[simp]` の補題 | 20 |
| 実行例（`NormalFormExamples` の private 5） | 5 |
| 届かない所からだけ使われる | 17 |
| 本当に使われていない（定理 35、定義 2） | 37 |
| 計 | 129（General 82、ClassField 46、Cyclotomic 1、Analytic 0） |

**不要と見る 54（後の二行）の、ファイルごとの数と代表。**

| ファイル | 数 | 代表 |
|---|---:|---|
| `ClassField/HeckeCharacter/SplittingCharacters` | 8 | `HeckeChar.IsSplitting`、`isSplitting_iff`、`exists_baseChange_eq`・`_iff`、`divStar_eq_iff`、`spaceChar_stdChar`（11 宣言中 8。分裂指標との対応の理論ごと） |
| `General/LinearAlgebra/{SmithAlgorithm,RowElimination,HermiteAlgorithm,PairSplit}` | 10 | `exists_smithPivot`、`exists_smithAssemble`、`exists_rowOp`、`exists_clearCol`、`exists_hermiteFin`、`prodTop`（計算版の存在の言い換え。`IsValuationPair.exists_row_op` などと重なる疑い） |
| `ClassField/GaloisCohomology/ProfiniteCharacters` | 4 | `QZ.finiteExtension` とその spec・候補、`QZChar.abelianization_ext_iff` |
| `General/Topology` | 4 | `MonoidHom.finiteCyclicExponent`（＋spec 2）、`Selmer.finiteCyclotomicReduction_spec` |
| `General/Measure/HaarModulus` | 3 | `map_restrict_haar_eq`、`map_restrict_addHaar_eq`、`isAddLeftInvariant_measure_smul_neg` |
| `General/Algebra/FittingIdealsAndLengths` | 3 | `exists_matrix_addVal_det_le_length` ほか |
| 各 2 | | `ImaginaryQuadraticField`（`FinPlace.firstOverPrime`＋spec）、`GaussValuation`（`gaussEvalPointOfCandidates`＋spec）、`IntegralLattices`（`generalizedInverseOfFactors`＋spec）、`MultivariatePolynomials`（`assembleJets`＋spec）、`CrystallineDuality`（`IsCupOrthogonal.mem_Z1`・`exists_lift`）、`HeckeCharacter.Basic`（`card_u1_classGroup_dvd_classNumber` ほか）、`AlgebraicValues`（`AlgHeckeChar.conjugateBy`、`exists_pow_eq_prod`） |
| 各 1 | | `CongruenceSubgroups` の `_apply` 6（simp でないもの）、`IsPlaceOver.relIndex_decompGroup_eq`、`OddPart.IsJacobiFamily.norm_eq_one`、`selmerZ1.exists_dvd_coprime_sup_idelesUnitOff_eq_top`、`hasFewCocycles_of_isHigmanProjective` ほか |

一覧の全部は `unreached_kind.tsv`（作業用のフォルダ）にあります。

## 7. この証明に固有の事情

**読み方：grep と注釈（確かめた）。使い道の判断は読んだ範囲。**

- **`HasPrimitiveRoot5040`** の定義は `General/NumberTheory/NumberFieldEmbeddings` にあります。担当の組の中の使い手は次のとおりです。

| ファイル | 使い方 |
|---|---|
| `CMRootsOfUnity` | $\zeta^{5040/n}$ で $n=4,7,3$ の根を取り出す |
| `FrobeniusOrbits` | $i$ と $\omega$ で、2 の上の素点が分解し、不分岐の素点のノルムが $r^2$（$r\equiv3\pmod4$）になる。注釈では一般の形も在る |
| `EmbeddingsAndDifferent` | $E/E^+$ の差積が自明で、$|\mathrm{disc}\,E|=(\mathrm{disc}\,E^+)^2$ |
| `CMExtensions` | $\varphi(5040)\ge3$ から、無限素点が二つ以上 |
| `CMBaseChangeSteps`（`IsStep` が継承）、`Grunwald`（stepField へ受け継ぐ。WeilData）、`CMSplittingCharacters`（`nonempty_splittingChar`）、`Avatar/LocalGlobalCompatibility` | 仮定として使う |

- 既存の調査（84 乗根では `HeckeData` で失敗）と食い違う所は、見ていません。担当の組の中で取り出している根は、4・7・3 だけです。
- **`PrimeSevenModEight d`**（$d\equiv7\pmod8$）と `Fact (d % 4 = 3)` が、General の `ImaginaryQuadraticField` と、ClassField の `SUnitsAndClassNumber`・`CMExtensions` に入っています。
- **丸め**：
  - `Analytic/PrimeNumberTheorem`：$10^{10}\le l$、$\mathrm{re}\,s\ge1-l^{-25}$、$2l^{25}$、$12/l^{22}$、$|𝖿_\chi|\le l^2$。
  - `Voronoi`：$X\le2^{(N+e+3)^6}$。
  - `Topology`：$1+4\mathbb Z_\ell$。
- **使い道の名前空間**（担当の組の宣言の数）：`Variety` 293（General の Geometry・Algebra）、`Selmer` 158、`OddPart` 144、`Floors` 82、`Lift` 59、`DiscreteSeries` 53、`Exchange` 51、`Cohomology` 50、`Period` 42、`GaloisRep` 27（Grunwald 18）、`ZetaIntegral` 25、`Shape` 24、`Fock` 10、`Rows` 6、`Filling` 4、`Seesaw`・`SiegelWeil`・`ThetaTori`・`Core` 各 1。
- **使い道で付けた名前の例**：
  - 宣言：`Floors.Place`（二次曲面の場所）、`Shape`・`BesselIndex`・`besselU`、`SiegelWeil.qPochhammer`・`heckePolyCoeff`（Combinatorics の中）、`Fock.realVac`、`fockPairing`、`HodgeTest`、`RelationSetting`、`IsLargeLevel`、`chowlaSelbergConst`。
  - ファイル：`BesselGroups`、`QuadricDisintegration` の名前空間 `Floors`。
- **名前空間が `New.` のまま**：General 2,121／2,187、ClassField 1,384／1,489、Analytic 151／151。残りは private と Mathlib の名前空間（`Matrix.IsAccretive`、`Subgroup.IsCocompact` など 74）です。

## 8. 整理の案（大まかに）

**読み方：3 節の案 A・B は依存のデータで確かめた（Lean では試していない）。下の New との合わせ方は推測で、検査していない。**

```
Base/                B0
LinearAlgebra/       G5（行列群・エルミート・指標。BesselGroups の一般部 kroneckerPi・levi・parabolic・SplitIndex も）
                     → G6（付値の対の正規形。New の ValuationMatrices・ValuationRingRowOperations を合わせる）
                     → New/LinearAlgebra。G9 の MatricesNearIdentity、GramDeterminant もここ
Analysis/            G7 の一般部（HaarNormalisation、IdempotentKernel、IntegralOperators、HolomorphicIntegrals、
                     PackingAndSobolev）、MeanValueAndTaylor、FiniteFourier・FourierTransforms
NumberTheory/Basic   G1 ＋ New/NumberTheory の N1 ＋ 「ℂ ≅ ℚ̄_p」を一つに（PadicIso・PadicPlace・PrimePadicIso・PadicPlaces）
Algebra/PowerSeries  G4 ＋ New/NumberTheory/Polynomials
Adeles/              Adelic の基礎 20 ファイル ＋ Places/Ideles（担当外。Adelic の組への提案）
ClassField/          C1 → C2（局所の語彙 16 宣言を C1 へ） → HeckeL → C3 → HeckeCharacter → C5 → Grunwald
Analytic/            A1 は New/Criterion と、A2 は New/NumberTheory/Zeros と、一つの主題に
AlgebraicGeometry/   G3（志村・コホモロジーの下。General から出す）
良いひねりの土台     G2、C4、CrystallineDuality（GoodTwists の Lifting・LocalLoss と合わせる）、Cyclotomic
ポアンカレ写像の土台 QuadricDisintegration・FibreMeasure・BesselGroups の Shape・IntegralLattices のベッセルの 4 補題
交換の土台           PartnerAlgebra、C7（名前空間 Exchange のもの。Weil の上）
GaloisRep の中       C8 Avatar、Grunwald の一歩（IsStepOfLocalChar の 14 宣言）
離散系列・積公式     ResidueSums → DiscreteSeries、GramDeterminant → ProductFormula
```

- 「General」という名前の箱を残すなら、中身は B0・G1・G5・G6・Analysis・G4 で、約 1,100 宣言になります。良いひねり用（G2・G3、878 宣言）とポアンカレ写像用（約 300）は、使い手の主題の土台として出す形です。

## 作ったもの

- まとまりの表：`/Users/sugakubunka/LEAN_Projects/grh-lean/study/tools/lib-general-clusters.json`（21 まとまり）。
- 作業用のファイル（`/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/lib2/` の中）。
  - 集計：`module_users.tsv`（モジュールごとの使い手の分布）、`module_io.tsv`（直接の出入り）、`unreached_kind.tsv`、`cluster_deps.md`。
  - 案と結果：`plan5.json`・`split5.tsv`・`plan5.out`（案 A）、`plan_clusters3.json`・`split_clusters4.tsv`・`plan_clusters4.out`（案 B）。
  - 道具：`layout_check_lib.py`（`layout_check.py` の写しで、Lib の規則も当てるもの）、`module_users.py`、`module_io.py`、`pair_edges.py`、`pair_modules.py`、`down_closure.py`、`unreached_kind.py`、`headers.py`。
- Lean、git、`study/data`、`study/notes` は変えていません。ビルドもしていません。

## 確かでない所

- **見かけの辺**：General → Adelic の 1 本は道具の import 検査で確かめました。General → New の 1 本は推測です（New の match の splitter を親に寄せたもの、と読んだ）。
- **案 A・B は、宣言の辺の上だけの検査です。** 移した先で import が足りるか、名前がぶつからないか、`private` が見えるかは見ていません。Grunwald の一歩の 14 宣言は、private の補題を残したまま数えています。
- **Mathlib の分類は名前と定義の行の照合です。** 補題の主張の同値までは確かめていません。(c) に入れたものの一部は、別の名前で在るかもしれません（grep の語に依存）。$\det e^M=e^{\mathrm{tr}M}$ などが新しい Mathlib に在るかは見ていません。
- **「本当に使われていない」**：`@[simps]` や `to_additive` が作る写しなど、依存のデータに出ない使われ方を見落としている可能性があります。`_spec` の片方だけ使われていない組は、定義の作りの都合かもしれません。
- **使い手の分類**：「GT」は `GoodTwists` と `GoodTwists LowerBound` を合わせたものです。LowerBound には、良いひねりの D への当てはめが入っています（依頼文の注意のとおり）。Cyclotomic の「LowerBound 134」も、同じ当てはめのためと読んだ（推測）。
- **`HasPrimitiveRoot5040` の使い道**：間接の使い方（開いた先の補題の中）は追っていません。
- **New との合わせ方（8 節の後半）は検査していません。** New/LinearAlgebra の `LeviSchur` は Lib.GLn を使うので、合わせると GLn より上になります。
