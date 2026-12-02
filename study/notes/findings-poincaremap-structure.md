# ポアンカレ写像（PoincareMap）の構造と配置：出口から

文章はすべて Claude が作成した。人間は全部は理解していない。著者：Naoya Umezaki、Claude。調査はサブエージェント（Opus）による（2026-12-02）。

対象：`grh-snapshot/`（印 snap-20261202-7）の `New/PoincareMap/`（95 ファイル、57,051 行、宣言 3,226、うち定理 2,483）。依存のデータは `study/data/grh-snapshot/decls.*.tsv`（2026-12-02 14:52）。

本文での略記：
- `PM/` ＝ `New/PoincareMap/`、`Sp/` ＝ `New/Spanning/`。
- 宣言の名前空間：`F.` ＝ `New.Filling.`、`Fl.` ＝ `New.Floors.`。

行番号について：本文の行はソースを grep した行（宣言の頭）。4(a) の長い一覧の行は、依存のデータの行（docstring の先頭のことがある）。

文字：
- 素数は $p$。Lean ではレベルの素数が `levelPrime i`（$p_0,p_1$）で、$M=p_0p_1$。
- $b$ は `D.b`（＝`S.b`）。$N$ は補助の素数。
- $D_X$ は `sourceDim`（源の次元）。$\mathcal{D}_{\mathrm{main}}$ は `mainSecondMoment`。$\mathcal{D}_{\mathrm{id}}$ は `identitySecondMoment`。$\nu$ は `unipotentCovolume`。
- $\bar G$ は `D.chosenGL`（＝`S.ResidueGL`）。$e_0$ は `D.e₀`。$P$ は `scaledPoincare`。$P_s=P^*\rho(s)P$。

道具：
- `study/tools/cluster_deps.py`。まとまりの表は `study/tools/poincaremap-clusters.json`。
- `study/tools/data_dependence.py`。入力は `study/tools/data-dependence-poincaremap.json`、出力は `study/data/grh-snapshot/data-dependence-poincaremap.{md,tsv}`。出口を根にした版は `--out data-dependence-poincaremap-exits`。
- `study/tools/cluster_tiers.py`、`study/tools/folder_pair_refs.py`、`study/tools/layout_check.py`（配置の案の検査）。
- 使われていない import の表は `study/data/grh-snapshot/import-use-unused.tsv`。

## 結論（30 行以内）

1. 外へ渡す宣言は、使う側で分かれる（宣言の単位）。
 - 上界：写像の定義と性質の 6 宣言（`poincareAt`、`integral_mul_poincareAt`、`poincare`、`besselPoint`、`besselForm`、`goodPoincare`）。
 - Spanning：368 宣言、2,811 辺。18 ファイルのうち 16 ファイルが使う。
 - 下界：3 宣言（`finrank_targetForm_ne_zero` と、`IsSteep.stationaryPeriodPoint(_spec)`）。
 - 主不等式：`goodPoincare`、`targetDim_pos`。
 - **良いひねりは一つも使わない**。良いひねりの閉包に PoincareMap の宣言は 0 個で、届いて見えたのは import の上だけ。
2. **Spanning へ渡すものは、一つか二つの定理ではない。** 二次モーメント（充填）定理の証明が、二つのフォルダにまたがっている。
 - PoincareMap の側：ほぼ等長 `isNearIsometry_e₀_comp_scaledPoincare` と、残りの項の評価。
 - Spanning の側：主項（`Sp/MainTerm` 9 ファイル、`Sp/LocalDensities` 3 ファイル）と、組み立て（`Sp/SecondMoment/MomentBounds`）。
 - Spanning の 387 宣言のうち、D を取るのは 10 だけ。
3. **PoincareMap の 97%（3,119 / 3,226 宣言、88 / 95 ファイル、約 54,000 行）は、D も P も取らない一般の理論**である。主題は、抽象の「充填データ」`Filling`（`PM/Terms/Setting/FillingDataAndTerms.lean:62`）の上の、ポアンカレ級数の平行移動の二次モーメント。
 - D を取るのは 7 ファイル・107 宣言だけ：写像の定義、D から `Filling` を作って仮定を確かめる所、ほぼ等長の D 版。
 - 「一般の定理（仮定を明示）＋ D から仮定を確かめる補題」の形は、ほぼできている。
4. 証明の骨組み（2 節）：ほぼ等長の第一層は 3 段。
 - 振幅の区画の恒等式（展開。大域。等式で、丸めなし）。
 - 悪い型が少ない（素数 $p_i$ ごと。局所。丸めあり）。
 - 一般の定理 `HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp`。
 - 第二層は 3 段：$\|P^*P-1\|_{HS}^2\le D_X/b^{12}$（残りの項から）、$\|(1-e_0)P\|^2\le4b^{-4}D_X$（素数ごと）、HS ノルムの抽象補題。
5. まとまりは 17（P0〜P16、3 節）。今の下位フォルダとはほぼ合う。ずれは次の 4 か所。
 - `SeriesPeriod` に、一般の `Fits` の部分と、D の写像が混ざっている。
 - `NearIsometry/SecondMomentNearIsometry` に、三つの主題が混ざっている。
 - `Terms/Setting/FillingLevel` は、主項の側に属する。
 - `RemainingTerms` の `Lattices` は一般の格子論、`OpenCell` は実素点の解析。
6. `LocalDensities ⇄ Terms` の読み合いは、**宣言の上では一方向**だった（Terms → LocalDensities、39 辺）。
 - 使っているのは `FillingLevel` の 2 ファイルと、`isUnimodular_latticeMiddleGram` の 1 宣言。
 - 逆向きは、`FramesStandardLevel` から出る、宣言の上で使われていない import 2 本だけ。
7. 配置の案（5 節）。
 - 出口は直下に 3 ファイル：`Map`（上界）、`NearIsometry`、`SecondMoment`（Spanning・下界・主不等式）。直接の入力として、`ScaledMap` と `GoodTypes`。
 - 中身は 11 のサブディレクトリ。Spanning の主項と組み立てを受け取る。
 - `layout_check.py` で確かめ、逆向きの辺 0、独立の違反 0、輪 0 だった。
8. 基礎へ移す候補。
 - `Periods`（9 ファイル、5,271 行。下界も使う）。
 - `Lattices` と `AdelicMatrices` → `New/Lattice`。
 - `BadTypes` → `New/YoungDiagram`。
9. 整理の候補の上位 5（8 節）。
 - (1) PoincareMap と Spanning の境目。
 - (2) `Filling` などの欄の、丸めた $b$ の冪（約 30 欄）と、出口の丸め。
 - (3) 混ざったファイルと、使われていない import。
 - (4) 一般の理論の置き場所。
 - (5) 使い道から付けた名前と、文字。

## 読んだ範囲

| 対象 | 読み方 |
|---|---|
| `NearIsometry/SecondMomentNearIsometry.lean`、`NearIsometry/ReductionNearIsometry.lean`、`PoincareSeries/BesselPeriod.lean` | 全部（主張と証明） |
| `PoincareSeries/SeriesPeriod.lean` | :740–845（D の部分）の主張と証明。一般の部分は宣言の一覧だけ |
| `SecondMoment/Moments.lean` | 冒頭、`HasAmplitudeBlocks`（:60）、`hasAmplitudeBlocks_smul_of_inner_eq`（:80）、`besselTranslate*`、:380–460、:1023–1169 の主張と証明 |
| `Terms/Setting/FillingDataAndTerms.lean` | `Filling`（:62–150）と `IsAdmissible`（:524–560）の定義の全部。宣言の一覧 |
| `Abstract/HilbertSchmidt.lean` | `IsNearIsometry`（:124）とその前後 |
| `RemainingTerms/SquareExpansion.lean`、`RemainingTerms/Sum.lean`、`RemainingTerms/Schur/Size/RemainingTermsSize.lean` | 出口の主張（`sqrt_secondMoment_compl_besselS_le`:627、`secondMoment_compl_besselS_le`:700、`secondMoment_remainingTerms_le`:686、`linkSecondMoment_le_of_le_meetNorm`:763、`secondMoment`、`linkSecondMoment`）。前の二つは証明の一部も |
| `SecondMoment/BadTypes.lean` | `re_coeff_one_sub_sum_tupleIdem_le`（:235）の主張 |
| `PoincareSeries/PoincareSeries.lean`、`FillingData.lean`、`FillingAdmissible.lean` | `Fits`（:115）、`poincareMap`（:597）、`petersson_poincare`（:780）、`filling`（:613）、`filling_fits`（:151）の主張 |
| `Sp/EnoughForms.lean`、`Sp/SecondMoment/SpanningTheorem.lean`、`Sp/SecondMoment/MomentBounds/HilbertSchmidtBounds.lean` | 全部（主張と証明） |
| `Sp/SecondMoment/MomentBounds/AmplitudeSecondMomentBounds.lean` | :140–262、:380–501 の主張と証明 |
| ほかの PoincareMap の 85 ファイル | 冒頭の注釈（Relation to the literature を含む）と、依存のデータにある宣言の一覧だけ |
| 報告 | 次を拾った（4 件）。<br>・`SIMPLIFY_B_REPORT.md`：「人が書く数学」「調べ 1」の前半、「調べ 3」「調べ 4」。<br>・`REPORT_B.md`：冒頭のカード。<br>・`AUDIT_A_REPORT.md`：PoincareMap の節。`AUDIT_B_REPORT.md` は PoincareMap を扱っていない。<br>・`GUIDE.md`・`INDEX.md`：PoincareMap の行。 |
| 手本 | `findings-goodtwists-structure.md` の全部。`code-quality.md` の全部 |

## 1. 出口（Lean の形）

**読み方：主張と証明の本文を読んだ。**

### 1.1 写像の定義とその性質（上界が使う）

`PM/PoincareSeries/BesselPeriod.lean`、名前空間 `New.Data`。

記号：
- $g\in G(F_\infty)$ はアルキメデスの点（`GInf D.E (D.signsY 0)`）。$t$ はワイル加群の値の上の線形形式。
- `D.SourceForm` は $\mathcal{A}(X_0)$。`D.PrincipalForm (D.spaceY 0)` は $\mathcal{A}(Y_0)$（型 `D.paramW`、レベル $J_M$＝`D.chosenLevel`）。
- $\mathcal{W}_\varphi(uh)=\psi_U(u)\,t(\rho(h_\infty^{-1})\varphi(h_f))$（`(D.gradingY 0).sourceFn t φ`）。
- $R_0$ はベッセル群で、$[R_0]$ の上の測度は `besselMeasure`。

宣言：
- `besselPeriod g t`（:104）：$\varphi\mapsto\bigl(y\mapsto\int_{[R_0]}\mathcal{W}_\varphi(r)\,\overline{y(rg)}\,dr\bigr)$。$\varphi$ に線形、$y$ に共役線形。
- `poincareAt g t := rieszMap (besselPeriod g t)`（:134）。
- `inner_poincareAt`（:142）：
$$\langle y,\ \mathcal{P}_{g,t}\varphi\rangle=\int_{[R_0]}\mathcal{W}_\varphi(r)\,\overline{y(rg)}\,dr .$$
**大域**（アデールの商の上の積分）。定数はない。
- `integral_mul_poincareAt`（:154）。$z$ は型が共役で、$J$ で右不変な形式とする。
$$[J_M:J\cap J_M]\int_{[G_0]}z\cdot\mathcal{P}_{g,t}\varphi=\sum_{q\in J_M/(J\cap J_M)}\int_{[R_0]}\mathcal{W}_\varphi(r)\,z(r\,(g,q))\,dr .$$
上界のシーソー `integral_mul_liftY_poincareAt`（`UpperBound/Seesaw/SeesawIdentity`:113）が、ただ一つの使い手。
- `besselPoint`（`SeriesPeriod.lean:783`）、`besselForm`（:786）：$g$ と $t$ の特定の選び方。実素点のベッセル系の平均点と正規化から決める。
- `poincare := poincareAt besselPoint besselForm`（:830）。
- `poincare_eq_poincareMap_comp`（:836）：`D.poincare = D.filling_fits.poincareMap ∘ₗ D.sourceFormCoords`。つまり 𝒫 は、ベッセル関数のポアンカレ級数である。
- `goodPoincare s := D.goodProjTranslate s ∘ₗ D.poincare`（`NearIsometry/SecondMomentNearIsometry.lean:28`）。中身は $\#\bar G\cdot e_0\,s\,\mathcal{P}:\mathcal{A}(X_0)\to T$（`D.TargetForm`）。`goodProjTranslate` 自身は `New/AutomorphicForm/GoodProjection.lean:60` にある。

### 1.2 Spanning が使う定理（ほぼ等長、二次モーメントの入力）

`NearIsometry/SecondMomentNearIsometry.lean`：
- `poincareScale`（:61）：$c=(\mathrm{vol}(J)\,\nu)^{-1/2}$。
- `scaledPoincare`（:71）：$P=c\cdot\mathcal{P}\circ\mathrm{coord}^{-1}:\ \mathbb{C}^{\mathrm{Classes}\times\mathrm{BesselCoord}}\to\mathcal{A}(Y_0)$。
- `levelRepresentation`（:43）：$\bar G$ の作用を、素数ごとに並べ替えたもの。
- `hasAmplitudeBlocks_scaledPoincare`（:78）：`D.filling.HasAmplitudeBlocks D.levelRepresentation D.scaledPoincare`。`HasAmplitudeBlocks ρ P`（`SecondMoment/Moments.lean:60`）の中身は次の式。
$$\forall s,\ x=(c,i),\ y=(c',j):\quad\langle\rho(s)P e_y,\ Pe_x\rangle=\frac{A(c,s,c')_{(i,j)}}{\nu},\qquad A=\texttt{amplitudeSum .full univ}.$$
**大域。等式で、丸めはない。**
- `isNearIsometry_e₀_comp_scaledPoincare`（:166）：`IsNearIsometry (ρ(e₀) ∘ₗ P) (5 * (D.b ^ 4)⁻¹)`。`IsNearIsometry A ε`（`Abstract/HilbertSchmidt.lean:124`）の意味は次の式。
$$\forall U\le\mathrm{src}:\quad\dim U-\varepsilon\dim\mathrm{src}\le\|A\circ\mathrm{pr}_U\|_{HS}^2 .$$
**大域。$5b^{-4}$ は丸めた数**（2.2 節）。
- `finrank_targetForm_ne_zero`（:180）：$\dim T\ne0$。`targetDim_pos`（`ReductionNearIsometry.lean:21`）：$0<$`D.targetDim`。

Spanning の側で使われるもの（PoincareMap にない）：
- `HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le`（`Sp/SecondMoment/MomentBounds/HilbertSchmidtBounds.lean:91`）。主張は $\sum_s\|P_s\|^2\le(1+6b^{-4})\mathcal{D}_{\mathrm{main}}$。
- その D 版 `sum_hilbertSchmidtNorm_scaledPoincare_sq_le`（`Sp/SecondMoment/SpanningTheorem.lean:86`）。
- 両者とも PoincareMap の `HasAmplitudeBlocks` と、残りの項の評価（`sqrt_secondMoment_compl_besselS_le`、`linkSecondMoment_le_of_le_meetNorm`）を使う。

### 1.3 下界・主不等式が使う

- `finrank_targetForm_ne_zero` ← `Rows.twistFactor_ne_zero`（`LowerBound/ComparisonOperator/GluingMaps`:1042、証明）。
- `DiscreteSeries.IsSteep.stationaryPeriodPoint`（`BesselFunctions/Periods/PositionGroup.lean:762`）と `_spec`（:788）。使い手は `gridStationaryPoints`（`LowerBound/AuxiliaryForms/DeepLevelVanishing`:737、定義の値）と `gridRestrictionPoint_spec`（:755、証明）。主張は $U(\varepsilon)$ の係数と、$U(\varepsilon\oplus1)$ の共役した係数との対の、下からの評価。D を取らない表現論の事実。
- 主不等式 `star_inequality`（`MainInequality`:98）が、`goodPoincare` と `targetDim_pos` を使う。

### 1.4 宣言の単位の表（Spanning 以外）

| 宣言 | 場所 | 使う側 | 種類 |
|---|---|---|---|
| `Data.poincareAt` | `PoincareSeries/BesselPeriod.lean:134` | `seesaw_identity`、`exists_lowerChainUpTo_poincareAt_eq`、`integral_mul_liftY_poincareAt`、`lowerChainCutScale_spec`（`UpperBound/Seesaw/SeesawIdentity`）、`seesawConst`・`exists_lowerChain_poincare_eq`（`UpperBound/ProjectedPoincare`） | 主張・定義の値 |
| `Data.integral_mul_poincareAt` | `BesselPeriod.lean:154` | `integral_mul_liftY_poincareAt`（`SeesawIdentity`:113） | 証明 |
| `Data.besselPoint`、`Data.besselForm` | `SeriesPeriod.lean:783, 786` | `seesawConst`（定義の値）、`exists_lowerChain_poincare_eq`（`ProjectedPoincare`） | 定義の値・証明 |
| `Data.poincare` | `SeriesPeriod.lean:830` | `exists_lowerChain_poincare_eq`（主張）、`normSqAt_projectedPoincare_le`（`ProjectedPoincareNorm`）、`zpow_smul_lowerChainAtLevel_projectedPoincare_mem_integralForm`（`ProjectedPoincareIndex`） | 主張・証明 |
| `Data.goodPoincare` | `NearIsometry/SecondMomentNearIsometry.lean:28` | `projectedPoincare`・`range_projectedPoincare`（`ProjectedPoincare`）、`star_inequality` | 定義の値・主張・証明 |
| `Data.targetDim_pos` | `NearIsometry/ReductionNearIsometry.lean:21` | `star_inequality`、`Sp/EnoughForms` | 証明 |
| `Data.finrank_targetForm_ne_zero` | `SecondMomentNearIsometry.lean:180` | 下界 `Rows.twistFactor_ne_zero` | 証明 |
| `DiscreteSeries.IsSteep.stationaryPeriodPoint(_spec)` | `BesselFunctions/Periods/PositionGroup.lean:762, 788` | 下界 `gridStationaryPoints`、`gridRestrictionPoint_spec` | 定義の値・証明 |

閉包で見た依存の大きさ（PoincareMap の宣言のうち、閉包に入る数）：
- 上界の全体：1,154。`poincareAt` は 3、`integral_mul_poincareAt` は 6 だけ。`poincare` が 1,150、`besselPoint` が 1,087。`D.filling` と `filling_fits`（ベッセル系の構成）を通るため。
- 下界：3,103。ほぼ全部が `finrank_targetForm_ne_zero`（3,091）経由で、ほぼ等長の証明の全体を通る。
- 良いひねり：0。
- `star_inequality`：3,178。

## 2. 証明の骨組み

**読み方：第一層と第二層の主張は読んだ。証明の本文を読んだのは、第一層の三つと、`hilbertSchmidtNorm_sub_one_sq_le`、`hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le`、`sum_secondMoment_le` まで。第三層は主張と注釈だけ。**

### 2.1 出口 E1：ほぼ等長（`isNearIsometry_e₀_comp_scaledPoincare`、`SecondMomentNearIsometry.lean:166`）

第一層（証明が直接使うもの）：

| 段 | 宣言 | 主張 | 局所／大域 | 定数 |
|---|---|---|---|---|
| E1a | `hasAmplitudeBlocks_scaledPoincare`（:78、D） | 1.2 節の式。下に `Fits.petersson_poincare`（`PoincareSeries.lean:780`：$\langle k\mathcal{P}a',\mathcal{P}a\rangle=\mathrm{vol}(J)\cdot A$ の成分）、`poincare_eq_poincareMap_comp`（`SeriesPeriod.lean:836`）、`hasAmplitudeBlocks_smul_of_inner_eq`（`Moments.lean:80`：$c>0$ 倍なら、$(c\nu)^{-1/2}P$ が `HasAmplitudeBlocks` を満たす） | 大域（展開） | 等式。丸めなし |
| E1b | `bad_types_rare`（:153、D） | 次の三つの連言。<br>・$e_{p_i}$＝`goodIdempotentAbove i` は中心的冪等元。<br>・$\rho(e_{p_0}\otimes e_{p_1})=\rho(e_0)$。<br>・$\mathrm{Re}\,(1-e_{p_i})(1)\le b^{-8}/2$。<br>下に `re_coeff_one_sub_sum_tupleIdem_le`（`BadTypes.lean:235`）があり、仮定の数から結論の数を出す一般形で、結論は $\le f\varepsilon+e^{-L}$。 | **局所**（素数 $p_i$ ごと） | **丸め**：`re_coeff_one_sub_goodIdempotentAbove_le`（:132）が $f\cdot\frac{1+q_2+2r}{p_i}+e^{-9\log b}\le b^{-8}/2$ を `le_of_hasLogBound` で出す |
| E1c | `HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp`（`Moments.lean:1146`、**一般。D を取らない**） | 仮定：`HasAmplitudeBlocks ρ P`、$\rho$ はユニタリ、$g_i$ は中心的冪等元で $\mathrm{Re}(1-g_i)(1)\le b^{-8}/2$。<br>結論：`IsNearIsometry (ρ(⊗g) ∘ P) (5 b⁻⁴)`。 | 大域 | 丸め：$b^{-6}\to b^{-4}$（:1158 `gcongr <;> linarith`）、$1+4\to5$ |

第二層（E1c の下）：
- **E1c-1** `HasAmplitudeBlocks.hilbertSchmidtNorm_sub_one_sq_le`（`Moments.lean:430`）：$\|P^*P-1\|_{HS}^2\le D_X/b^{12}$。大域。
- ベッセル部分群の簡約像 $\bar R_0$ の元 $s$ では、$P_s-r_\psi(s)=(P^*P-1)\,r_\psi(s)$ となり、HS ノルムは一定である。
- 下に `sum_hilbertSchmidtNorm_sub_besselTranslate_sq_le`（:396）がある：$\sum_{s\in\Omega_i}\|P_s-r_\psi(s)\|^2\le b^{-12}\mathcal{D}_{\mathrm{id}}$。
- さらにその下が、**残りの項の出口** `secondMoment_compl_besselS_le`（`RemainingTerms/SquareExpansion.lean:700`）。
- **E1c-2** `hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le`（`Moments.lean:1103`）：$\|(1-\rho(e_0))P\|^2\le4b^{-4}D_X$。
- 素数ごとの評価 `hilbertSchmidtNorm_asAlgebraHom_comp_sq_le`（:1023、**局所**：$\le2b^{-4}D_X$）を二つ足す。
- その下に `sum_norm_reducedCharMean_sq_le`（:907）と `re_sum_coeff_mul_trace_besselTranslate_le`（:949）。有限素点のベッセル・ベクトル（`LocalDensities/FinitePlaces/BesselVector`）を使う。
- **E1c-3** `isNearIsometry_of_hilbertSchmidtNorm_le`、`IsNearIsometry.proj_comp`（`Abstract/HilbertSchmidt`）。線形代数。

第三層（`secondMoment_compl_besselS_le` の下。主張と注釈だけ）：
- 二乗の展開 `sqrt_secondMoment_compl_besselS_le`（:627）。
- $\Omega$ がスカラーの剰余類を避けるとする。リンクごとの和の二乗が $C\nu^2$ 以下なら、$\sqrt{\cdot}\le\sqrt C+b^{-15}\sqrt{\mathcal{D}_{\mathrm{id}}}$。
- 丸め：切断の誤差 $b^{-40}$ と $kf\ge40$ から $b^{-20}$、さらに $b^{-15}$ へ。
- 残りの項 `secondMoment_remainingTerms_le`（`Sum.lean:686`）：$\le w+\mathcal{D}_{\mathrm{id}}/b^{kf}$。出どころの分かる形。
- リンクの評価 `linkSecondMoment_le_of_le_meetNorm`（:763）：$\le(b^{2f}/z)^k\,\mathcal{D}_{\mathrm{main}}\,\nu^2$。$z$ は出会う素点のノルムの下界。
- それらの下に、次の連なり。
- 軌道ごとの Schur 検定（`Schur/`）。
- 共通格子の判別式の利得 `pairDiscriminant_sq_le`（`Links/Gain.lean:876`）。
- 格子の数え上げ `sum_pairDiscriminant_inv_le`（`Count/Count.lean:201`）。
- Siegel の補題（`Lattices/`）。
- 開いた胞の評価（`OpenCell/`）。

### 2.2 出口 E2：二次モーメント（Spanning にある。PoincareMap は入力を渡す）

- `sum_hilbertSchmidtNorm_scaledPoincare_sq_le`（`Sp/SecondMoment/SpanningTheorem.lean:86`、D）：
$$\sum_{s\in\bar G}\|P^*\rho(s)P\|_{HS}^2\le(1+6b^{-4})\,\mathcal{D}_{\mathrm{main}},\qquad\mathcal{D}_{\mathrm{main}}=D_X^2/(\deg\cdot\mathrm{mass}_r).$$
- その下に `HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le`（`HilbertSchmidtBounds.lean:91`、一般）。さらに `sum_secondMoment_le`（`AmplitudeSecondMomentBounds.lean:481`、一般）がある。
- 仮定：$s\mapsto\|P_s\|^2$ が正型、かつ $\|P_1\|^2\le2D_X$。
- 結論：$\sum\le(1+6b^{-4})\mathcal{D}_{\mathrm{main}}$。
- 丸め：$(1+4b^{-4})/(1-b^{-4})$ の版は private で、それを $1+6b^{-4}$ に丸めて出している。
- 入力のうち、主項は Spanning の `linkSecondMoment_isOpenElement_le`（`Sp/MainTerm/EnergyEstimate.lean:673`）。
- PoincareMap からの入力：`sqrt_secondMoment_compl_besselS_le`、`linkSecondMoment_le_of_le_meetNorm`、`secondMoment`・`linkSecondMoment`（定義）、`HasAmplitudeBlocks`、`hilbertSchmidtNorm_sub_one_sq_le`、局所密度の全体（4(a)）。
- 丸めの連鎖：Spanning の `isSpread_goodPoincare`（:142）が、$5b^{-4}$ と $6b^{-4}$ を $\varepsilon=(8b^2)^{-1}$ に丸める。

### 2.3 下位フォルダと、証明の段の対応

| 今の下位フォルダ | 証明の段 |
|---|---|
| `PoincareSeries/`（7） | 写像の定義（`BesselPeriod`）、ポアンカレ級数・展開・ペテルソン積（E1a の下）、D から `Filling` を作る（`FillingData`・`FillingAdmissible`・`FrameMass`） |
| `NearIsometry/`（2） | 出口 E1 と、E1a・E1b（D 版） |
| `SecondMoment/`（2） | E1c と E1c-1・E1c-2（`Moments`）、E1b の一般形（`BadTypes`） |
| `Terms/`（19） | `Filling` の定義と項・振幅（全段の土台）。`Setting/FillingLevel` は主項（Spanning）が使う |
| `RemainingTerms/`（27） | `secondMoment_compl_besselS_le` の下（第三層）。`Lattices` は一般の格子論、`OpenCell` は実素点の解析 |
| `LocalDensities/`（20） | 主項（Spanning `MainTerm`）の局所の入力。PoincareMap の中で使うのは `Moments`（E1c-2）、`FillingLevel`、`FillingData` の実素点（`realPlaceSizes`）だけ |
| `BesselFunctions/`（16） | 実素点のベッセル系（`Filling` の欄 `besselSystem`）と、その構成（周期の下界 `Periods/`） |
| `Abstract/`（2） | HS ノルムとほぼ等長（E1c-3、Spanning の `FewTranslates`）、抽象の篩（主項） |

### 2.4 どの既知の理論の、どの形か（注釈のまま。文献の中身は確かめていない）

| 段 | 注釈が挙げる文献 | 注釈が言う「ここで示す形」 |
|---|---|---|
| ベッセル系の局所の評価（`FillingData`） | Petersson 1932、DLMF §10.22、Baruch 2001–2004、Comtat et al. 2025 | 実素点のベッセル関数の平行移動の積分が、帯の外で減衰する。これがペテルソンの J-ベッセル核の代わりになる |
| ポアンカレ級数と展開（`PoincareSeries`、`SeriesPeriod`） | 「既知」「標準」 | ベッセル部分群に沿ったポアンカレ級数と、その展開 |
| ベッセル関数の減衰と切断（`CutTailBound`） | Muić 2015、Miličić 1977、Wallach 1992 | 係数の平均が減衰を受け継ぎ、明示的な尾の評価を持つ切断ができる |
| 周期の下界（`Periods/Periods`） | Nelson–Venkatesh 2021、H. He 2017、B. Sun 2007 | $U(p,q)$ の離散系列の係数が単位元の近くで位相×$[0,1]$ に近い数となり、損失は重みの冪で済む |
| Schur の評価（`SchurBound`） | Harish-Chandra（既知） | — |
| 残りの項（`RemainingTerms/Sum`） | Michel–Ramakrishnan–Yang 2023、Kowalski–Saha–Tsimerman 2012、Blomer 2023 | 退化した項と、リンクの違う組は無視できる。同じリンクは、$M$ を法として枠が出会う所で縮む |
| Siegel の補題（`SiegelLemma`） | Bombieri–Vaaler 1983（既知） | 標準のエルミート格子の種の中の格子での形 |
| 悪い型（`BadTypes`） | Green 1955、Dudko 2008、Lidl–Niederreiter 第 3 章 | 良くない型の割合は、因子ごとに $1/q$ の倍＋因子の数について指数的に減る項 |
| 寄与する項（`Climbing`、INDEX） | Friedberg 1987、Y. Liu 2014、Furusawa–Shalika 2003 | — |
| 二次モーメント（`Moments`、INDEX） | Herman 2011、Iwaniec–Li 2007、Michel–Ramakrishnan–Yang 2023 | — |
| 篩（`SieveSystem` → Spanning `GlobalSieve`） | Jacquet 2003・2004、Blomer–Buttcane 2015、Deshouillers–Iwaniec 1982 | 片側ポアソン和と、全素点の篩 |
| 局所密度（`LocalDensities/*`） | 全部「`Spanning.MainTerm.EnergyEstimate` を見よ」（Jacquet–Ye 1999、Y. Liu 2014、Siegel 1935） | 主項の局所の入力 |

**解釈（調査者の読み。数学的な自信は中くらい）**：
- 𝒫 はベッセル周期の表現元で、特定の $(g,t)$ でベッセル関数のポアンカレ級数になる。
- $P^*\rho(s)P$ の区画は、有理項の振幅の和になる（展開）。
- ベッセル部分群からの項は、ユニタリな $r_\psi(s)$ を与える。
- 残りの項は小さい。退化した胞は数え上げで、リンクの違う組は判別式の利得で、同じリンクは出会う素点のノルムで抑える。
- そこから $P^*P\approx1$。良い型への射影 $e_0$ は、悪い型の割合だけ失う。

## 3. 主題の切れ目

**読み方：依存の集計（`cluster_deps.py`、`folder_pair_refs.py`、import の表）と、ファイルの冒頭の注釈。**

### 3.1 まとまり（`study/tools/poincaremap-clusters.json`）

| まとまり | ファイル | 行 | 宣言 | D を取る | 何を示す所か | 出口 |
|---|---:|---:|---:|---:|---|---|
| P0 出口：写像の定義とほぼ等長（D） | 3 | 413 | 24 | 24 | 写像 𝒫 の定義と、D の写像が一般の仮定を満たすこと、ほぼ等長と目標 ≠ 0 | `poincareAt`、`isNearIsometry_e₀_comp_scaledPoincare` |
| P1 D から充填データを作る（D） | 3 | 1,821 | 82 | 75 | D から `Filling` を作り（実素点のベッセル系を含む）、`Fits` と `IsAdmissible` を確かめる | `filling`、`filling_fits`、`sourceFormCoords`、`instIsAdmissibleEFilling` |
| P2 ポアンカレ級数と周期の展開（Fits） | 3 | 2,392 | 139 | 8 | 合う空間の上のポアンカレ級数、ペテルソン積、周期の展開（一般）。D の 8 宣言が混ざる | `petersson_poincare`、`Fits.poincareMap`、`integral_poincareSeries_eq_period_of_average` |
| P3 充填データ・項・振幅の定義 | 5 | 2,200 | 253 | 0 | `Filling`、`IsAdmissible`、群、類、項、振幅、箱 | `Filling`、`amplitudeSum`、`mainSecondMoment` |
| P4 充填データの有限素点の成分 | 4 | 783 | 42 | 0 | 選んだ素点での成分。局所の素点データとの橋 | `IsFillingData`、`exists_isFillingData` |
| P5 項の胞・寄与・切断と振幅の和 | 10 | 8,141 | 491 | 0 | 有理項の胞の階数、リンク、寄与する項、切断と振幅の和の収束 | `hasSum_amplitudeSum_of_cutoff`、`remainingTerms`、`fixer` |
| P6 残りの項の評価 | 20 | 12,475 | 569 | 0 | ベッセル部分群の外の項の二次モーメント | `secondMoment_compl_besselS_le`、`sqrt_secondMoment_compl_besselS_le`、`linkSecondMoment_le_of_le_meetNorm` |
| P7 格子の判別式と Siegel の補題 | 2 | 1,697 | 104 | 0 | 一般の格子論（数体上の Siegel の補題、部分格子の和） | `siegel_lemma`、`tsum_sublatticeDiscriminant_inv_le` |
| P8 開いた胞の上の評価（実素点） | 5 | 3,062 | 178 | 0 | Gram 写像の切断、平均値、Sobolev、開いた胞での一つの対 | `BesselSystem.openCellBound_spec`（`OpenCellBound.lean:741`）、`enorm_integral_pairKernel_cut_le` |
| P9 振幅の区画からほぼ等長へ | 1 | 1,169 | 39 | 0 | `HasAmplitudeBlocks` から、ほぼ等長（一般） | `isNearIsometry_piTensorElem_comp` |
| P10 有限 GL の悪い型の割合 | 1 | 281 | 6 | 0 | $\mathrm{GL}_r(\mathbb{F}_q)$ の悪い型の、単位元での係数 | `re_coeff_one_sub_sum_tupleIdem_le` |
| P11 実素点のベッセル関数 | 7 | 3,262 | 235 | 0 | $G_1$ 上のベッセル系、減衰と切断、正規化、Schur の評価 | `BesselSystem`（`BesselBasic.lean:1092`）、`normalizedBesselAverage_spec`（`CutTailBound.lean:445`） |
| P12 離散系列の係数の周期（ラプラスの方法） | 9 | 5,271 | 320 | 0 | $U(p,q)$ の離散系列の係数の周期の下界 | `IsLaplaceDatum.laplace_method`（`Periods.lean:496`）、`IsSteep.stationaryPeriodPoint_spec` |
| P13 局所密度：素点の抽象の理論 | 11 | 7,223 | 393 | 0 | 素点データ、ゲージ、階の測度、枠の組の上の密度、殻 | `Fl.PlaceData`（`PlaceData.lean:71`）、`Fl.Gauge`（`Correlations.lean:136`） |
| P14 局所密度：有限素点 | 6 | 3,358 | 158 | 0 | 有限素点での当てはめ（大きい格子データ、ベッセル・ベクトル、殻） | `IsLargeLatticeData`、`enorm_floorForm_le`（`FiniteShells.lean:546`） |
| P15 局所密度：実素点 ℂ | 3 | 2,930 | 145 | 0 | ℂ での当てはめ（Haar 測度、ゲージ、篩への局所の評価） | `cutBesselLocalCorrelation_spec`（`RealBandLimits.lean:713`） |
| P16 抽象の道具（HS ノルム、篩の系） | 2 | 573 | 48 | 0 | HS ノルムとほぼ等長、抽象の篩の系 | `IsNearIsometry`、`SieveSystem`（`SieveSystem.lean:63`） |

### 3.2 依存（直接の辺の数。$A\to B$ は「$A$ が $B$ を使う」）

- P0 → P3（50）、P1（22）、P2（9）、P11（8）、P9（3）、P5（2）、P16（2）、P10（1）。
- P1 → P3（202）、P11（114）、P2（8）、P5（8）、P15（5）、P12（2）。
- P2 → P3（877）、P11（295）、**P1（36）、P0（3）**。
- P3 → P11（93）、P14（1）。
- P4 → P3（134）、P13（21）、P14（17）、P11（1）。
- P5 → P3（2,325）、P11（276）。
- P6 → P3（3,033）、P5（1,061）、P11（330）、P7（165）、P8（3）。
- P7 → P3（36、全部 `AdelicMatrices`）。
- P8 → P11（218）。
- P9 → P3（458）、P11（71）、P4（27）、P16（23）、P14（22）、P5（18）、P6（16）、P13（12）。
- P11 → P12（46）、P16（3）。P13 → P11（2）。P14 → P13（609）、P11（14）。P15 → P13（339）、P11（54）、P16（18）。
- 葉：P10、P12、P16。

**輪は二つだけ**：P0 ⇄ P2 と、P1 ⇄ P2。原因は `SeriesPeriod` の D の 8 宣言が、`BesselPeriod`（P0）と `FillingData`（P1）を使うこと。この 8 宣言を P0 へ移せば消える（5 節で確かめた）。

### 3.3 今の下位フォルダとの比べ

| 今のフォルダ | 依存から見た中身 |
|---|---|
| `PoincareSeries/`（7） | 三層にまたがる：一般（P2）、D の構成（P1）、D の写像（P0 の `BesselPeriod` と、`SeriesPeriod` の D 部分） |
| `NearIsometry/`（2） | P0。ただし `SecondMomentNearIsometry` には三つの主題がある：写像の規格化、悪い型、出口 |
| `SecondMoment/`（2） | P9 と P10 は別の主題。`BadTypes` は有限 GL の表現論で、使い手は D の側（`NearIsometry`）だけ |
| `Terms/`（19） | `Setting/` は P3（定義の中心）。`Setting/FillingLevel/` は P4 で、主項の側（使い手は Spanning の主項と `Moments`）。`Setting/AdelicMatrices` は一般（P7 が使う）。`Cells/`・`Contributing/`・`Cutoffs/` は P5 |
| `RemainingTerms/`（27） | P6（20）、P7 `Lattices/`（一般の格子論）、P8 `OpenCell/`（実素点の解析）。`Schur/Size/RemainingTermsSize` に、主項も使う二次モーメントの**定義**（`secondMoment`、`linkSecondMoment`）が入っている |
| `LocalDensities/`（20） | P13・P14・P15。`FinitePlaces/StandardLevel/BesselStandardLevel`（1 宣言）は P3 が使うだけで、実素点のベッセル系の隣が合う |
| `BesselFunctions/`（16） | P11 と P12。P12 は $U(\varepsilon)$ の行列の上の一般の表現論（Lib と `YoungDiagram` の `IsSteep` だけを使う） |
| `Abstract/`（2） | P16 |

### 3.4 `LocalDensities ⇄ Terms` の読み合いの原因

`folder_pair_refs.py` の結果：
- **Terms → LocalDensities：39 辺**（使う側 13 宣言、的 19）。
- 使う側のファイルは `Terms/Setting/FillingLevel/FillingLevelData`（31）、`FillingLevelComparison`（7）、`Terms/Setting/BesselLevelStructure`（1）。
- 的は `Fl.PlaceData` とその欄、`IntegralPlace.congruentPairs`、`unimodularMeasure`、`lastIsotropicDual`、`isUnimodular_latticeMiddleGram`（`BesselStandardLevel.lean:20`）。
- **LocalDensities → Terms：0 辺。**
- import の上の逆向きは 2 本で、どちらも宣言の上では使われていない（`import-use-unused.tsv`）：
- `LocalDensities/FinitePlaces/StandardLevel/FramesStandardLevel` → `Terms.Setting.BesselLevelStructure`
- 同 → `Terms.Setting.FillingDataAndTerms`
- `AUDIT_A_REPORT.md` も同じこと（宣言の参照 0 件）を書いている。

直し方：
- 使われない import 2 本を消す。
- `FillingLevel/` を主項の側へ動かす（5 節）。
- `isUnimodular_latticeMiddleGram` を `BesselBasic`（`latticeMiddleGram` の隣）へ動かす。
- これで依存は LocalDensities ← FillingLevel の一方向になる。
- ほかの下位フォルダの組（import の上）には、輪は無かった。

### 3.5 PoincareMap と Spanning の境目（今回いちばん大きい所見）

- Spanning の 18 ファイルのうち 16 ファイルが PoincareMap を使う。辺は 2,811 本、使われる PoincareMap の宣言は 368。
- 使う側は次のとおり。
- `Sp/MainTerm/*`（`GlobalToLocal` 364 辺、`EnergyEstimate` 215、`SiegelTopBound` 202、`GlobalSieve` 196、…）
- `Sp/LocalDensities/FinitePlaces/*`（`TopCorrelation`、`TopFloor`、`FiberMeasures`）
- `Sp/SecondMoment/MomentBounds/*`
- これらは**全部 D を取らず**、PoincareMap の `Filling` の理論の続き（主項）である。D を取るのは Spanning の `EnoughForms`（4）と `SpanningTheorem`（6）だけ。
- `INDEX.md` の行も、主項の評価の依存として PoincareMap の `LocalDensities` 13 ファイルを挙げている。
- 二次モーメントの証明が、主項は Spanning、残りの項とほぼ等長は PoincareMap にあり、組み立ては再び Spanning にある。この境目は、主題の切れ目になっていない。
- 同時に進んでいる Spanning の調査は、主項を B5〜B11 のまとまりとして切っている（作業用フォルダで見た。中身は読んでいない）。

## 4. 配置の表

**読み方：依存の集計から機械で出し、主題は注釈と主張で付けた。Lean で試していない。**

### 4(a) 外から使われる宣言（宣言の単位）

Spanning 以外は 1.4 節の表のとおり。案の置き場所は次のとおり。
- `poincareAt`、`inner_poincareAt`、`integral_mul_poincareAt`、`besselPeriod`、`besselPoint`、`besselForm`、`poincare`、`poincare_eq_poincareMap_comp` → `PM/Map.lean`。
- `goodPoincare` → `PM/ScaledMap.lean`。
- `finrank_targetForm_ne_zero`、`targetDim_pos` → `PM/NearIsometry.lean`。
- `IsSteep.stationaryPeriodPoint(_spec)` → 基礎（新 `New/DiscreteSeries`、要判断）。

Spanning が使う 368 宣言は、今のファイルごとに並べた。書式は「宣言:行（データ）［使う Spanning のファイル］」、見出しは「今のファイル（数 → 案のサブディレクトリ）」。例外は二つある。
- `PoincareSeries.SeriesPeriod` の `Data.poincare` は、案では `PM/Map.lean`（直下）。
- `RemainingTermsSize` の 4 宣言（`secondMoment`、`linkSecondMoment`、`amplitudeSum_eq_inter_compl_add_inter`、`secondMoment_nonneg`）は、案では `PM/Terms`（主項と残りの項の両方が使う定義なので）。

Spanning の主項と組み立てを PoincareMap へ受け取れば、出口の 3 ファイル（`NearIsometry`、`SecondMoment`、`ScaledMap`）と `Abstract/HilbertSchmidt` 以外は、まとまりの中の参照になる。

- **`Abstract.HilbertSchmidt`**（14 宣言 → 案 `Abstract`）：`hilbertSchmidtVector`:31［FewTranslates,HilbertSchmidtBounds］、`hilbertSchmidtNorm`:39［FewTranslates,HilbertSchmidtBounds,SpanningTheorem］、`hilbertSchmidtNorm_nonneg`:43［FewTranslates,HilbertSchmidtBounds］、`inner_hilbertSchmidtVector`:45［FewTranslates］、`hilbertSchmidtNorm_sq_eq_trace`:53［FewTranslates］、`hilbertSchmidtNorm_sq_eq_sum_entries`:66［HilbertSchmidtBounds］、`hilbertSchmidtNorm_le_of_norm_le`:79［FewTranslates］、`orthoProj`:88［FewTranslates］、`hilbertSchmidtNorm_orthoProj_sq`:97［FewTranslates］、`hilbertSchmidtNorm_comp_orthoProj_le`:106［FewTranslates］、`hilbertSchmidtNorm_orthoProj_comp_sq`:112［FewTranslates］、`IsNearIsometry`:124［FewTranslates,SpanningTheorem］、`IsNearIsometry.mono`:164［SpanningTheorem］、`adjoint_rep_of_unitary`:232［FewTranslates］
- **`Abstract.SieveSystem`**（11 宣言 → 案 `Abstract`）：`dampedPower`:39［EnergyEstimate,GlobalSieve］、`headWeight`:42［EnergyEstimate,GlobalSieve］、`SieveSystem`:55［EnergyEstimate,FiniteSieveSystem,GlobalSieve］、`SieveSystem.norm_bot_le`:83［GlobalSieve］、`SieveSystem.norm_le_of_isUnit_sub`:86［GlobalSieve］、`SieveSystem.pi`:144［GlobalSieve］、`SieveSystem.integrable_sum_update`:215［GlobalSieve］、`SieveSystem.integral_sum_update`:223［GlobalSieve］、`SieveSystem.norm_integral_mul_sum_update_le`:232［GlobalSieve］、`SieveSystem.sum_nonneg`:264［GlobalSieve］、`SieveSystem.lowerSemicontinuousAt_sum`:281［GlobalSieve］
- **`BesselFunctions.Basic.BesselBasic`**（24 宣言 → 案 `RealPlace`）：`latticeMiddleGram`:630［EnergyEstimate,FiberMeasures,FiniteSieveSystem,SiegelTopBound,TopFloor］、`middleInclusionMatrix`:637［FiberMeasures,GlobalToLocal］、`besselLatticeBasis`:672［FiberMeasures,GlobalToLocal,SiegelTopBound,TopFloor］、`frameDisc`:696［GlobalToLocal］、`link`:847［EnergyEstimate,GlobalToLocal］、`Shape.openCellConst`:872［EnergyEstimate］、`Shape.openCellConst_pos`:877［EnergyEstimate］、`Shape.scaledVolumeRatio`:882［EnergyEstimate,GlobalSieve］、`InCut`:903［GlobalToLocal］、`pairingBoundSq`:910［EnergyEstimate］、`besselOrbitalIntegral`:919［EnergyEstimate,GlobalToLocal,KloostermanSum,SiegelTopBound,TopCorrelation,TopFloor］、`normalizedOrbitalIntegral`:954［EnergyEstimate,GlobalSieve］、`FullOrCut`:985［AmplitudeSecondMomentBounds,CosetAmplitude,EnergyEstimate,GlobalSieve,GlobalToLocal,HilbertSchmidtBounds,SiegelTopBound］、`IsCutPair.inCut_of_ne_zero`:1072［GlobalToLocal］、`BesselSystem.Index`:1094［AmplitudeSecondMomentBounds,EnergyEstimate,EnoughForms,GlobalSieve,GlobalToLocal,HilbertSchmidtBounds,SiegelTopBound,SpanningTheorem］、`BesselSystem.fintype`:1096［AmplitudeSecondMomentBounds,EnergyEstimate,GlobalSieve,GlobalToLocal,HilbertSchmidtBounds,SiegelTopBound,SpanningTheorem］、`BesselSystem.decEq`:1097［GlobalToLocal,HilbertSchmidtBounds］、`BesselSystem.nonempty`:1099［EnergyEstimate,EnoughForms］、`BesselSystem.besselFn`:1101［EnergyEstimate,GlobalSieve,GlobalToLocal］、`BesselSystem.deg`:1104［EnergyEstimate,GlobalSieve,SpanningTheorem］、`BesselSystem.rep`:1108［GlobalToLocal］、`BesselSystem.isCutPair`:1110［GlobalToLocal］、`BesselSystem.bandLimit`:1121［EnergyEstimate,GlobalSieve］、`BesselSystem.hasLocalBounds`:1123［EnergyEstimate,GlobalSieve］
- **`BesselFunctions.Basic.FrameDiscriminant`**（1 宣言 → 案 `RealPlace`）：`F.frameDisc_frameGram_inv_mul_mul_of_mem_besselU`:21［GlobalToLocal］
- **`BesselFunctions.LargeFunction`**（1 宣言 → 案 `RealPlace`）：`F.IsDiscreteSeriesBessel.deg_eq`:68［SpanningTheorem］
- **`LocalDensities.FinitePlaces.BesselVector`**（25 宣言 → 案 `LocalDensities`）：`Fl.IntegralPlace.extendedBesselChar`:59［FiniteSieveSystem,FixedLines,GlobalToLocal,KloostermanSum,TopCorrelation］、`Fl.IntegralPlace.extendedBesselChar_eq_zero`:68［FixedLines］、`Fl.IntegralPlace.exists_besselU_of_extendedBesselChar_ne_zero`:79［FixedLines,KloostermanSum］、`Fl.IntegralPlace.extendedBesselChar_eq`:86［FixedLines,GlobalToLocal］、`Fl.IntegralPlace.extendedBesselChar_besselS_mul`:122［TopCorrelation］、`Fl.IntegralPlace.extendedBesselChar_mul_of_mem_unitaryLevel`:153［KloostermanSum,TopCorrelation］、`Fl.IntegralPlace.continuous_extendedBesselChar`:168［FixedLines,TopCorrelation］、`Fl.IntegralPlace.unitaryLevel_le_unitaryLevel_one`:181［FiniteSieveSystem,FixedLines,GlobalToLocal,KloostermanSum,SiegelTopBound］、`Fl.PlaceData.IntermediateGroup`:193［EnergyEstimate,FiniteSieveSystem,FixedLines,GlobalToLocal,KloostermanSum,SiegelTopBound,TopCorrelation,TopFloor］、`Fl.PlaceData.unipotentMass`:198［FiniteSieveSystem,GlobalToLocal,SiegelTopBound］、`Fl.PlaceData.massIntegral`:203［EnergyEstimate,FiniteSieveSystem,FixedLines］、`Fl.PlaceData.IntermediateGroup.Cosets`:218［EnergyEstimate,FiniteSieveSystem,GlobalToLocal,KloostermanSum,SiegelTopBound,TopCorrelation,TopFloor］、`Fl.instFintypeCosets`:223［EnergyEstimate,FiniteSieveSystem,SiegelTopBound,TopCorrelation,TopFloor］、`Fl.PlaceData.IntermediateGroup.massRatio`:232［EnergyEstimate,FiniteSieveSystem,SiegelTopBound］、`Fl.PlaceData.IntermediateGroup.besselVector`:237［EnergyEstimate,FiniteSieveSystem,GlobalToLocal,KloostermanSum,TopCorrelation,TopFloor］、`Fl.PlaceData.unipotentMass_ne_zero_and_ne_top`:243［FiniteSieveSystem］、`Fl.PlaceData.IntermediateGroup.isOpen`:271［FixedLines］、`Fl.PlaceData.IntermediateGroup.congruenceCoset`:277［SiegelTopBound］、`Fl.PlaceData.IntermediateGroup.congruenceCoset_spec`:283［SiegelTopBound］、`Fl.IntegralPlace.inv_modulus_eq_sqrt_genIndex_sq`:297［GlobalToLocal］、`Fl.IntegralPlace.IsLargeLatticeData.groupMeasure_ne_top`:367［FiniteSieveSystem,KloostermanSum,SiegelTopBound］、`Fl.IntegralPlace.IsLargeLatticeData.massRatio_ne_zero_and_ne_top`:375［SiegelTopBound］、`Fl.IntegralPlace.IsLargeLatticeData.setLIntegral_congruenceSubgroup_integral_sq`:387［FixedLines］、`Fl.IntegralPlace.IsLargeLatticeData.isCut_besselVector`:409［FiniteSieveSystem,TopCorrelation］、`Fl.IntegralPlace.IsLargeLatticeData.enorm_integral_extendedBesselChar_eq_enorm_mul`:658［FiniteSieveSystem］
- **`LocalDensities.FinitePlaces.FiniteDepth.BesselFiniteDepth`**（1 宣言 → 案 `LocalDensities`）：`finHeadWeight`:16［EnergyEstimate,FiniteSieveSystem,GlobalSieve］
- **`LocalDensities.FinitePlaces.FiniteDepth.FramesFiniteDepth`**（1 宣言 → 案 `LocalDensities`）：`Fl.IntegralPlace.IsLargeLatticeData.inv_two_pow_le_groupMeasure`:61［FixedLines］
- **`LocalDensities.FinitePlaces.FiniteShells`**（5 宣言 → 案 `LocalDensities`）：`Fl.IntegralPlace.IsLargeLatticeData.lintegral_formMajorant_ne_top`:365［FiniteSieveSystem］、`Fl.IntegralPlace.IsLargeLatticeData.enorm_floorForm_le`:536［FiniteSieveSystem］、`Fl.IntegralPlace.IsLargeLatticeData.modulus_le_half`:638［FiniteSieveSystem］、`Fl.IntegralPlace.IsLargeLatticeData.modulus_le_volume_nonunits`:647［FixedLines］、`Fl.IntegralPlace.IsLargeLatticeData.massIntegral_le_main_add_error`:756［FiniteSieveSystem,FixedLines］
- **`LocalDensities.FinitePlaces.StandardLevel.FramesStandardLevel`**（14 宣言 → 案 `LocalDensities`）：`Fl.vectorOfLastEntry`:70［FiberMeasures,FiniteSieveSystem,GlobalToLocal,SiegelTopBound,TopFloor］、`Fl.form_vectorOfLastEntry`:77［FiberMeasures,TopFloor］、`Fl.continuous_vectorOfLastEntry`:109［FiberMeasures,SiegelTopBound,TopFloor］、`Fl.PlaceData.congruenceSubgroup`:124［EnergyEstimate,FiniteSieveSystem,FixedLines,GlobalToLocal,KloostermanSum,SiegelTopBound,TopCorrelation,TopFloor］、`Fl.IntegralPlace.congruentPairs`:130［FiniteSieveSystem,SiegelTopBound］、`Fl.PlaceData.lastIsotropicDual`:150［TopFloor］、`Fl.IntegralPlace.IsLatticeData.volume_le_and_boxSet_closePairs_positions_eq`:171［FiniteSieveSystem,SiegelTopBound］、`Fl.IntegralPlace.IsLatticeData.lastIsotropicDual_spec`:178［TopFloor］、`Fl.IntegralPlace.IsLargeLatticeData`:186［KloostermanSum,TopCorrelation,TopFloor］、`Fl.IntegralPlace.IsLargeLatticeData.toIsLatticeData`:189［FiniteSieveSystem,SiegelTopBound,TopFloor］、`Fl.IntegralPlace.IsLargeLatticeData.psi_add_star`:199［SiegelTopBound］、`Fl.IntegralPlace.IsLargeLatticeData.gauge`:857［FiniteSieveSystem,TopCorrelation］、`Fl.IntegralPlace.IsLargeLatticeData.groupMeasure_boxSet_le`:1041［FiniteSieveSystem］、`Fl.IntegralPlace.IsLargeLatticeData.isHaarMeasure_groupMeasure`:1142［FiniteSieveSystem,FixedLines,KloostermanSum,TopCorrelation,TopFloor］
- **`LocalDensities.Places.Correlations`**（6 宣言 → 案 `LocalDensities`）：`Fl.PlaceData.partialCorrelation`:65［FiniteSieveSystem,TopCorrelation］、`Fl.PlaceData.pairingIntegralBound`:69［TopCorrelation］、`Fl.PlaceData.lintegral_le_pairingIntegralBound`:73［TopCorrelation］、`Fl.PlaceData.IsPairingKernel.pairingIntegralBound_lt_top`:94［TopCorrelation］、`Fl.Gauge`:130［FiniteSieveSystem,TopCorrelation］、`Fl.Gauge.toSize`:136［TopCorrelation］
- **`LocalDensities.Places.Densities`**（14 宣言 → 案 `LocalDensities`）：`Fl.PlaceData.headDensity`:64［EnergyEstimate,GlobalToLocal,SiegelTopBound,TopCorrelation,TopFloor］、`Fl.frameCorrelation`:70［FiniteSieveSystem,TopCorrelation］、`Fl.PlaceData.IsCut`:80［TopCorrelation］、`Fl.PlaceData.partialCorrelationProduct`:91［TopCorrelation］、`Fl.PlaceData.formIntegrand`:98［TopCorrelation］、`Fl.PlaceData.floorForm`:107［EnergyEstimate,FiniteSieveSystem,TopCorrelation,TopFloor］、`Fl.frameGram_diag_mul`:165［TopCorrelation,TopFloor］、`Fl.PlaceData.partialGroupMeasure_top`:213［TopCorrelation,TopFloor］、`Fl.Gauge.isCompact_hasMatrixSize`:220［TopCorrelation］、`Fl.Gauge.hasMatrixSize_of_ne_zero`:270［TopCorrelation］、`Fl.Gauge.inner_besselOrbitalIntegral`:292［TopCorrelation］、`Fl.Gauge.isPairingKernel_frameCorrelation_one`:423［TopCorrelation］、`Fl.PlaceData.floorForm_zero_eq_integral`:451［FiniteSieveSystem］、`Fl.Gauge.integral_psi_mul_floorForm_succ`:653［FiniteSieveSystem］
- **`LocalDensities.Places.Lengths`**（4 宣言 → 案 `LocalDensities`）：`Fl.weylRatio`:138［TopCorrelation］、`Fl.Size.HasMatrixSize`:386［TopCorrelation］、`Fl.Size.IsHead`:430［TopCorrelation］、`Fl.Size.IsHead.star_head`:435［TopCorrelation］
- **`LocalDensities.Places.PlaceData`**（25 宣言 → 案 `LocalDensities`）：`Fl.PlaceData`:68［EnergyEstimate,FiniteSieveSystem,FixedLines,GlobalToLocal,KloostermanSum,SiegelTopBound,TopCorrelation,TopFloor］、`Fl.PlaceData.toHyperbolicBasis`:71［TopFloor］、`Fl.PlaceData.topFloorMeasure`:73［FiniteSieveSystem,SiegelTopBound］、`Fl.PlaceData.measureH`:76［FiniteSieveSystem,SiegelTopBound,TopCorrelation,TopFloor］、`Fl.PlaceData.levelUnit`:78［FiniteSieveSystem,FixedLines,GlobalToLocal,KloostermanSum,SiegelTopBound,TopCorrelation,TopFloor］、`Fl.PlaceData.closePairs`:82［FiniteSieveSystem,SiegelTopBound］、`Fl.PlaceData.boxSet`:84［FiniteSieveSystem,SiegelTopBound］、`Fl.PlaceData.positions`:87［FiniteSieveSystem,SiegelTopBound］、`Fl.PlaceData.sFinite_measureH`:91［SiegelTopBound,TopCorrelation,TopFloor］、`Fl.PlaceData.measureH_mem_and_invariant_and_le_one`:101［SiegelTopBound］、`Fl.PlaceData.ae_measureH_mem_besselH`:132［TopCorrelation,TopFloor］、`Fl.PlaceData.measureH_mconv_dirac`:137［TopFloor］、`Fl.PlaceData.floorMeasure`:150［FixedLines,TopCorrelation,TopFloor］、`Fl.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure`:159［FixedLines,TopCorrelation,TopFloor］、`Fl.PlaceData.partialGroupMeasure`:164［TopCorrelation,TopFloor］、`Fl.PlaceData.groupMeasure`:170［EnergyEstimate,FiniteSieveSystem,FixedLines,GlobalToLocal,KloostermanSum,SiegelTopBound,TopCorrelation,TopFloor］、`Fl.PlaceData.quotientMeasureFrom`:174［TopCorrelation］、`Fl.PlaceData.floorModulus`:262［GlobalToLocal］、`Fl.PlaceData.measurePreserving_orbitPoint`:388［TopFloor］、`Fl.PlaceData.ae_floorMeasure_mem`:474［TopCorrelation,TopFloor］、`Fl.PlaceData.lintegral_floorMeasure_congr`:490［TopCorrelation］、`Fl.PlaceData.floorMeasure_top`:499［TopCorrelation］、`Fl.PlaceData.ae_partialGroupMeasure_mem`:640［TopCorrelation］、`Fl.PlaceData.partialGroupMeasure_mconv_dirac`:649［TopCorrelation］、`Fl.PlaceData.isMulRightInvariant_groupMeasure`:698［FixedLines,KloostermanSum,SiegelTopBound］
- **`NearIsometry.ReductionNearIsometry`**（1 宣言 → 案 直下 `NearIsometry.lean`）：`Data.targetDim_pos`:21［EnoughForms］
- **`NearIsometry.SecondMomentNearIsometry`**（10 宣言 → 案 直下。`goodPoincare` から `hasAmplitudeBlocks_scaledPoincare` までは `ScaledMap.lean`、最後の一つは `NearIsometry.lean`）：`Data.goodPoincare`:28［EnoughForms,SpanningTheorem］、`Data.residueGLMulEquivChosenGL`:34［SpanningTheorem］、`Data.levelRepresentation`:43［SpanningTheorem］、`Data.levelRepresentation_apply`:49［SpanningTheorem］、`Data.inner_levelRepresentation`:56［SpanningTheorem］、`Data.poincareScale`:61［SpanningTheorem］、`Data.poincareScale_pos`:66［SpanningTheorem］、`Data.scaledPoincare`:71［SpanningTheorem］、`Data.hasAmplitudeBlocks_scaledPoincare`:78［SpanningTheorem］、`Data.isNearIsometry_e₀_comp_scaledPoincare`:166［SpanningTheorem］
- **`PoincareSeries.FillingAdmissible`**（3 宣言 → 案 `FromData`）：`Data.filling_fits`:151［SpanningTheorem］、`Data.sourceFormCoords`:171［EnoughForms,SpanningTheorem］、`Data.instIsAdmissibleEFilling`:778［SpanningTheorem］
- **`PoincareSeries.FillingData`**（2 宣言 → 案 `FromData`）：`Data.unitarySignFrameY`:117［SpanningTheorem］、`Data.filling`:613［EnoughForms,SpanningTheorem］
- **`PoincareSeries.PoincareSeries`**（1 宣言 → 案 `Series`）：`F.Fits.isDiscreteSeriesBessel`:125［SpanningTheorem］
- **`PoincareSeries.SeriesPeriod`**（1 宣言 → 案 直下 `Map.lean`）：`Data.poincare`:830［SpanningTheorem］
- **`RemainingTerms.Schur.Size.RemainingTermsSize`**（4 宣言 → 案 `Terms`）：`F.secondMoment`:73［AmplitudeSecondMomentBounds,HilbertSchmidtBounds］、`F.linkSecondMoment`:80［AmplitudeSecondMomentBounds,EnergyEstimate］、`F.amplitudeSum_eq_inter_compl_add_inter`:89［AmplitudeSecondMomentBounds］、`F.secondMoment_nonneg`:100［AmplitudeSecondMomentBounds］
- **`RemainingTerms.Schur.Size.SecondMomentSize`**（1 宣言 → 案 `Terms`）：`F.secondMoment_eq_sum_secondMoment_singleton`:33［AmplitudeSecondMomentBounds］
- **`RemainingTerms.SquareExpansion`**（9 宣言 → 案 `RemainingTerms`。最初の二つは `Abstract/PositiveType` が合う）：`le_apply_one_of_inner_eq`:77［AmplitudeSecondMomentBounds］、`sum_subgroup_filter`:89［AmplitudeSecondMomentBounds］、`F.firstFrameScalar`:192［AmplitudeSecondMomentBounds］、`F.InScalarCoset.not_isOpenElement`:280［AmplitudeSecondMomentBounds］、`F.inScalarCoset_one`:294［AmplitudeSecondMomentBounds］、`F.amplitudeSum_besselS_eq_zero`:297［AmplitudeSecondMomentBounds］、`F.forty_le_k_mul_numInfPlaces`:334［AmplitudeSecondMomentBounds］、`F.AvoidsScalarCosets`:339［AmplitudeSecondMomentBounds］、`F.sqrt_secondMoment_compl_besselS_le`:617［AmplitudeSecondMomentBounds］
- **`RemainingTerms.Sum`**（1 宣言 → 案 `RemainingTerms`）：`F.linkSecondMoment_le_of_le_meetNorm`:748［AmplitudeSecondMomentBounds］
- **`SecondMoment.Moments`**（5 宣言 → 案 `AmplitudeBlocks`。`IsCentralProj.isSymmetricProjection` は `Abstract` が合う）：`IsCentralProj.isSymmetricProjection`:39［SpanningTheorem］、`F.HasAmplitudeBlocks`:50［HilbertSchmidtBounds］、`F.HasAmplitudeBlocks.hilbertSchmidtNorm_sub_one_sq_le`:418［HilbertSchmidtBounds］、`F.hilbertSchmidtNorm_one_sq_eq_sourceDim`:460［HilbertSchmidtBounds］、`F.finrank_source_eq_sourceDim`:1081［SpanningTheorem］
- **`Terms.Cells.Link`**（3 宣言 → 案 `Terms`）：`F.link_inv_mul_mul_of_mem_besselU`:253［GlobalToLocal］、`F.frameDisc_weylElem_mul`:297［GlobalToLocal］、`F.link_weylElem_mul_eq_iff`:333［GlobalToLocal］
- **`Terms.Cells.Terms`**（11 宣言 → 案 `Terms`）：`F.termDiscNorm`:133［GlobalToLocal］、`F.IsNear`:138［GlobalToLocal］、`F.frameGram_translateByClassReps`:464［EnergyEstimate］、`F.two_le_M`:524［AmplitudeSecondMomentBounds,EnergyEstimate,SiegelTopBound］、`F.two_le_b`:526［AmplitudeSecondMomentBounds,EnergyEstimate］、`F.b_pos`:528［AmplitudeSecondMomentBounds］、`F.identitySecondMoment_nonneg`:535［AmplitudeSecondMomentBounds,EnergyEstimate］、`F.pow_mul_identitySecondMoment_le_mainSecondMoment`:537［AmplitudeSecondMomentBounds,EnergyEstimate］、`F.mainSecondMoment_nonneg`:545［AmplitudeSecondMomentBounds,EnergyEstimate］、`F.IsNear.norm_map_leadingMinor_sq_le`:584［GlobalToLocal］、`F.isIntegral_frameProducts`:639［GlobalToLocal］
- **`Terms.Contributing.Climbing`**（15 宣言 → 案 `Terms`）：`F.FrameVector`:173［AmplitudeSecondMomentBounds,EnergyEstimate,FiniteSieveSystem,FixedLines］、`F.vectorFixer`:178［AmplitudeSecondMomentBounds,FixedLines］、`F.mem_vectorFixer_false`:195［AmplitudeSecondMomentBounds］、`F.mem_vectorFixer_true`:202［AmplitudeSecondMomentBounds］、`F.MeetsAt`:227［AmplitudeSecondMomentBounds］、`F.meetNorm`:234［AmplitudeSecondMomentBounds］、`F.meetsAt_of_mem_vectorFixer`:239［AmplitudeSecondMomentBounds］、`F.prod_le_meetNorm`:246［AmplitudeSecondMomentBounds］、`F.fixer`:257［AmplitudeSecondMomentBounds,EnergyEstimate,FiniteSieveSystem,FixedLines］、`F.mem_fixer`:264［AmplitudeSecondMomentBounds,FixedLines］、`F.mem_fixer_insert`:272［AmplitudeSecondMomentBounds］、`F.IsOpenElement`:282［AmplitudeSecondMomentBounds,EnergyEstimate］、`F.InScalarCoset`:291［AmplitudeSecondMomentBounds］、`F.classSum_sourceLevel_eq_sum`:474［SiegelTopBound］、`F.card_resField_eq_levelPrime`:483［AmplitudeSecondMomentBounds,FixedLines］
- **`Terms.Contributing.ReducedGroups`**（1 宣言 → 案 `Terms`）：`F.card_reducedImage_besselS`:439［SiegelTopBound］
- **`Terms.Cutoffs.AmplitudeSums`**（4 宣言 → 案 `Terms`）：`F.instFintypeResidueGL`:116［AmplitudeSecondMomentBounds,GlobalToLocal,HilbertSchmidtBounds,SpanningTheorem］、`F.besselKernel_besselU_mul`:132［GlobalToLocal］、`F.summable_amplitude`:666［GlobalToLocal］、`F.hasSum_amplitudeSum_of_cutoff`:745［GlobalToLocal］
- **`Terms.Cutoffs.Packing`**（1 宣言 → 案 `Terms`）：`F.exists_classUnipotent_mul_mem_boxedPoints`:497［GlobalToLocal］
- **`Terms.Setting.BesselLevelStructure`**（23 宣言 → 案 `Data`）：`F.map_splitGram_latticeMiddle`:41［EnergyEstimate,FixedLines］、`Membership.mem.map_mem_agreeWithOneOn`:47［GlobalToLocal,SiegelTopBound］、`F.instIsHermitianUnitMiddleIndexRatMiddle`:59［GlobalToLocal］、`F.ratToFin_mem_besselU_iff`:78［GlobalToLocal］、`F.inclHFin_mem_besselH`:92［SiegelTopBound］、`F.besselHFinFactor`:104［GlobalToLocal］、`F.classBasis`:128［GlobalToLocal］、`F.coe_translateByClassReps`:139［GlobalToLocal］、`Membership.mem.translateByClassReps_mem_besselU`:151［GlobalToLocal］、`F.norm_selfDualChar`:198［GlobalToLocal］、`Membership.mem.ratToInf_mem_agreeWithOneOn`:201［EnergyEstimate］、`F.isUnimodular_latticeMiddle`:463［GlobalToLocal］、`F.instIsHermitianUnitMiddleIndexLatticeMiddle`:469［EnergyEstimate,FiniteSieveSystem,FixedLines,GlobalToLocal,SiegelTopBound］、`F.transpose_splitGram`:473［AmplitudeSecondMomentBounds］、`F.idOrInvAdjoint`:485［FixedLines］、`F.ideleM_val`:558［FixedLines,GlobalToLocal］、`F.ideleM_mem`:560［GlobalToLocal］、`F.forall_selfDualChar_mul_eq_one_iff`:562［GlobalSieve］、`instTraceOne𝔸f_new`:653［GlobalToLocal］、`F.unipotentChar_eq_of_mem_principalLevel`:870［GlobalToLocal］、`F.eq_and_mem_classUnipotent_of_besselS`:911［SiegelTopBound］、`F.classUnipotentApprox`:941［GlobalToLocal］、`F.classUnipotentApprox_spec`:946［GlobalToLocal］
- **`Terms.Setting.Box.UnfoldingBox`**（1 宣言 → 案 `Data`）：`F.boxedPoints`:182［GlobalToLocal］
- **`Terms.Setting.FillingDataAndTerms`**（98 宣言 → 案 `Data`）：`Filling`:52［AmplitudeSecondMomentBounds,CosetAmplitude,EnergyEstimate,FiniteSieveSystem,FixedLines,GlobalSieve,GlobalToLocal,HilbertSchmidtBounds,SiegelTopBound］、`F.N`:64［AmplitudeSecondMomentBounds,CosetAmplitude,EnergyEstimate,FiniteSieveSystem,FixedLines,GlobalSieve,GlobalToLocal,SiegelTopBound］、`F.levelPrime`:66［AmplitudeSecondMomentBounds,EnergyEstimate,FixedLines,GlobalSieve,GlobalToLocal,SiegelTopBound］、`F.piN`:68［FiniteSieveSystem,GlobalToLocal,SiegelTopBound］、`F.deltaE`:70［GlobalSieve,SiegelTopBound］、`F.b`:72［AmplitudeSecondMomentBounds,CosetAmplitude,EnergyEstimate,EnoughForms,FiniteSieveSystem,FixedLines,GlobalSieve,GlobalToLocal,HilbertSchmidtBounds,SiegelTopBound,SpanningTheorem］、`F.chosenPlaces`:74［AmplitudeSecondMomentBounds,EnergyEstimate,FiniteSieveSystem,FixedLines,GlobalToLocal,HilbertSchmidtBounds,SiegelTopBound,SpanningTheorem］、`F.fintypeChosen`:76［AmplitudeSecondMomentBounds,EnergyEstimate,GlobalToLocal,SiegelTopBound］、`F.sourceLevel`:78［GlobalToLocal,SiegelTopBound］、`F.isLevel_sourceLevel`:82［SiegelTopBound］、`F.besselSystem`:84［AmplitudeSecondMomentBounds,EnergyEstimate,EnoughForms,GlobalSieve,GlobalToLocal,HilbertSchmidtBounds,SiegelTopBound,SpanningTheorem］、`F.piN_mul_star`:86［GlobalToLocal,SiegelTopBound］、`F.N_prime`:88［CosetAmplitude,EnergyEstimate,GlobalSieve,SiegelTopBound］、`F.levelPrime_prime_and_ne`:94［AmplitudeSecondMomentBounds,FixedLines,GlobalSieve,GlobalToLocal］、`F.le_levelPrime`:96［AmplitudeSecondMomentBounds,FixedLines］、`F.levelPrime_le`:98［AmplitudeSecondMomentBounds］、`F.star_notMem_chosenPlaces`:104［FixedLines］、`F.M_dvd_iff`:108［FixedLines］、`F.card_chosenPlaces`:111［AmplitudeSecondMomentBounds,EnergyEstimate］、`F.star_deltaE`:113［SiegelTopBound］、`F.span_deltaE`:115［GlobalSieve］、`F.ten_pow_five_le_varrho`:117［EnergyEstimate,FiniteSieveSystem,GlobalSieve］、`F.half_pow_le_inv_pow_six`:119［FiniteSieveSystem,SiegelTopBound］、`F.mul_finrank_le_pow`:121［SiegelTopBound］、`F.pow_le_k`:123［EnergyEstimate］、`F.thousand_mul_le_k`:125［AmplitudeSecondMomentBounds,EnergyEstimate,GlobalSieve,SiegelTopBound］、`F.k_le_f`:127［FiniteSieveSystem］、`F.numInfPlaces_le_div`:132［EnergyEstimate］、`F.k_le_b`:134［GlobalSieve］、`F.rootDiscr_le_b`:136［GlobalSieve］、`F.succ_le_b`:138［AmplitudeSecondMomentBounds］、`F.thousand_le_b`:140［AmplitudeSecondMomentBounds,EnergyEstimate,FiniteSieveSystem,GlobalSieve,HilbertSchmidtBounds］、`F.one_le_b`:142［AmplitudeSecondMomentBounds,EnergyEstimate,FiniteSieveSystem,FixedLines,GlobalSieve］、`F.M_le_b_pow`:144［AmplitudeSecondMomentBounds,EnergyEstimate,FiniteSieveSystem］、`F.pow_chain`:150［FiniteSieveSystem,FixedLines］、`F.M`:164［AmplitudeSecondMomentBounds,EnergyEstimate,FiniteSieveSystem,FixedLines,GlobalSieve,GlobalToLocal,SiegelTopBound］、`F.ratMiddle`:167［AmplitudeSecondMomentBounds,CosetAmplitude,EnergyEstimate,GlobalToLocal,SiegelTopBound］、`F.latticeMiddle`:171［AmplitudeSecondMomentBounds,EnergyEstimate,FiniteSieveSystem,FixedLines,GlobalToLocal,SiegelTopBound］、`F.G`:175［AmplitudeSecondMomentBounds,CosetAmplitude,EnergyEstimate,GlobalToLocal,HilbertSchmidtBounds,SiegelTopBound］、`F.GFin`:179［AmplitudeSecondMomentBounds,EnergyEstimate,FiniteSieveSystem,FixedLines,GlobalSieve,GlobalToLocal,SiegelTopBound］、`F.ResidueGL`:183［AmplitudeSecondMomentBounds,CosetAmplitude,EnergyEstimate,FiniteSieveSystem,FixedLines,GlobalToLocal,HilbertSchmidtBounds,SiegelTopBound,SpanningTheorem］、`F.BesselCoord`:187［AmplitudeSecondMomentBounds,CosetAmplitude,EnergyEstimate,EnoughForms,GlobalToLocal,HilbertSchmidtBounds,SiegelTopBound,SpanningTheorem］、`F.Classes`:191［AmplitudeSecondMomentBounds,CosetAmplitude,EnergyEstimate,EnoughForms,GlobalToLocal,HilbertSchmidtBounds,SiegelTopBound,SpanningTheorem］、`F.instNonemptyClasses`:194［EnergyEstimate,EnoughForms,SiegelTopBound］、`F.frameProducts`:198［EnergyEstimate,GlobalToLocal,SiegelTopBound］、`F.latticeStabilizer`:203［EnergyEstimate,FiniteSieveSystem,FixedLines,GlobalToLocal,SiegelTopBound］、`F.reduction`:207［EnergyEstimate,FiniteSieveSystem,FixedLines,GlobalToLocal,SiegelTopBound］、`F.principalLevel`:213［GlobalToLocal,SiegelTopBound］、`F.reducedImage`:217［AmplitudeSecondMomentBounds,EnergyEstimate,GlobalToLocal,SiegelTopBound］、`F.realM`:224［CosetAmplitude,EnergyEstimate,GlobalSieve,GlobalToLocal］、`F.basisScale`:229［CosetAmplitude］、`F.selfDualChar`:244［FixedLines,GlobalSieve］、`F.deltaE_ne_zero`:249［GlobalSieve,SiegelTopBound］、`F.frameScaleSq`:253［CosetAmplitude,EnergyEstimate,GlobalSieve］、`F.frameScaleProd`:256［EnergyEstimate］、`F.unipotentCovolume`:261［AmplitudeSecondMomentBounds,EnergyEstimate,GlobalToLocal,HilbertSchmidtBounds］、`F.siegelConst`:269［EnergyEstimate,SiegelTopBound］、`F.termDisc`:277［AmplitudeSecondMomentBounds,EnergyEstimate,GlobalToLocal］、`F.realM_ne_zero`:295［CosetAmplitude,EnergyEstimate］、`F.frameScaleSq_pos`:300［EnergyEstimate,GlobalSieve］、`F.latticeBasis`:331［CosetAmplitude,EnergyEstimate,GlobalToLocal,SiegelTopBound］、`F.toLatticeBasis`:335［SiegelTopBound］、`F.adelicToInf`:344［GlobalToLocal］、`F.ratToInf`:357［CosetAmplitude,EnergyEstimate,GlobalToLocal,SiegelTopBound］、`F.ratToFin`:361［GlobalToLocal,SiegelTopBound］、`F.inclHFin`:365［GlobalToLocal,SiegelTopBound］、`F.instFintypeClasses`:370［AmplitudeSecondMomentBounds,EnergyEstimate,HilbertSchmidtBounds,SiegelTopBound,SpanningTheorem］、`F.classRep`:375［GlobalToLocal,SiegelTopBound］、`F.translateByClassReps`:379［EnergyEstimate,GlobalToLocal,SiegelTopBound］、`F.termsOver`:384［CosetAmplitude,EnergyEstimate,GlobalToLocal］、`F.classUnipotent`:389［GlobalToLocal,SiegelTopBound］、`F.besselFn`:477［EnergyEstimate,GlobalToLocal,SiegelTopBound］、`F.besselKernel`:482［GlobalToLocal］、`F.sourceDim`:488［AmplitudeSecondMomentBounds,EnergyEstimate,HilbertSchmidtBounds,SpanningTheorem］、`F.besselDegree`:492［EnergyEstimate,SpanningTheorem］、`F.besselDegree_pos`:495［EnergyEstimate,SpanningTheorem］、`F.mainSecondMoment`:498［AmplitudeSecondMomentBounds,EnergyEstimate,HilbertSchmidtBounds,SpanningTheorem］、`F.unipotentOrder`:502［EnergyEstimate,GlobalToLocal,SiegelTopBound］、`F.scaledSiegelConst`:506［EnergyEstimate,SiegelTopBound］、`F.identitySecondMoment`:512［AmplitudeSecondMomentBounds,EnergyEstimate］、`F.IsAdmissible`:521［AmplitudeSecondMomentBounds,EnergyEstimate,FiniteSieveSystem,FixedLines,GlobalSieve,GlobalToLocal,HilbertSchmidtBounds,SiegelTopBound］、`F.IsAdmissible.sourceLevel_eq`:526［SiegelTopBound］、`F.IsAdmissible.reduction_surjective`:528［FixedLines］、`F.IsAdmissible.one_le_abs_realM`:532［EnergyEstimate,GlobalSieve］、`F.IsAdmissible.abs_realM_le`:534［GlobalSieve］、`F.IsAdmissible.N_le`:536［EnergyEstimate,GlobalSieve］、`F.IsAdmissible.card_besselCoord_le`:544［EnergyEstimate］、`F.IsAdmissible.scaledSiegelConst_le`:554［EnergyEstimate］、`F.ratToInf_apply`:567［CosetAmplitude］、`F.classCutoff`:671［GlobalToLocal］、`F.amplitude`:693［CosetAmplitude,GlobalToLocal］、`F.amplitudeSum`:705［AmplitudeSecondMomentBounds,EnergyEstimate,GlobalToLocal,HilbertSchmidtBounds］、`F.abs_realM_eq`:712［GlobalSieve］、`F.realFrameGram_ratToInf`:717［EnergyEstimate］、`F.ideleM`:757［CosetAmplitude,EnergyEstimate,FiniteSieveSystem,FixedLines,GlobalToLocal,SiegelTopBound］、`F.unipotentChar`:761［GlobalToLocal］、`F.IsStable`:771［GlobalToLocal］、`F.termsOfLink`:776［EnergyEstimate,GlobalToLocal］
- **`Terms.Setting.FillingLevel.FillingChosenPlaces`**（3 宣言 → 案 `MainTerm`）：`F.chosenPlacesAndConj`:24［FixedLines］、`F.mem_chosenPlacesAndConj`:29［FixedLines］、`F.volume_integers_diff_intUnits_le`:65［FixedLines］
- **`Terms.Setting.FillingLevel.FillingLevelComparison`**（3 宣言 → 案 `MainTerm`）：`F.IsFillingData.mem_principalLevel_iff`:26［GlobalToLocal,SiegelTopBound］、`F.IsFillingData.reduction_eq_iff`:35［GlobalToLocal,SiegelTopBound］、`F.IsFillingData.psi_simpleRootSum_eq_unipotentChar`:47［GlobalToLocal］
- **`Terms.Setting.FillingLevel.FillingLevelData`**（12 宣言 → 案 `MainTerm`）：`F.IsIntegralOff`:29［EnergyEstimate,FixedLines,GlobalToLocal,SiegelTopBound］、`F.toPlaces`:33［EnergyEstimate,FiniteSieveSystem,FixedLines,GlobalToLocal,SiegelTopBound］、`F.IsFillingData`:40［EnergyEstimate,FiniteSieveSystem,FixedLines,GlobalToLocal,SiegelTopBound］、`F.IsFillingData.toIsLargeLatticeData`:44［FiniteSieveSystem,FixedLines,GlobalToLocal,SiegelTopBound］、`F.IsFillingData.psi_eq`:49［FiniteSieveSystem,FixedLines,SiegelTopBound］、`F.IsFillingData.levelUnit_eq`:51［FiniteSieveSystem,FixedLines,GlobalToLocal］、`F.integralOffLift`:112［FixedLines,GlobalToLocal,SiegelTopBound］、`F.integralOffLift_spec`:119［FixedLines,GlobalToLocal,SiegelTopBound］、`F.mem_latticeStabilizer_iff`:170［FixedLines,GlobalToLocal］、`F.star_neg_inv_deltaE`:438［SiegelTopBound］、`F.charOnPlaces_apply_eq_ψf`:445［SiegelTopBound］、`F.exists_isFillingData`:535［EnergyEstimate,FixedLines］
- **`Terms.Setting.FillingLevel.FillingLocalCharacter`**（2 宣言 → 案 `MainTerm`）：`F.charOnPlaces`:23［EnergyEstimate,FiniteSieveSystem,FixedLines,GlobalSieve,SiegelTopBound］、`F.charOnPlaces_evalPlaces`:33［GlobalSieve］

### 4(b) まとまりごとの出口（宣言の単位）

| まとまり | 出口の宣言（場所） | 案の置き場所 |
|---|---|---|
| P0 | `poincareAt`（`BesselPeriod.lean:134`）、`inner_poincareAt`（:142）、`integral_mul_poincareAt`（:154）、`besselPoint`・`besselForm`・`poincare`・`poincare_eq_poincareMap_comp`（`SeriesPeriod.lean:783–836`） | `PM/Map.lean` |
| P0 | `goodPoincare`（`SecondMomentNearIsometry.lean:28`）、`poincareScale`（:61）、`scaledPoincare`（:71）、`levelRepresentation`（:43）、`hasAmplitudeBlocks_scaledPoincare`（:78） | `PM/ScaledMap.lean` |
| P0 | `isNearIsometry_e₀_comp_scaledPoincare`（:166）、`finrank_targetForm_ne_zero`（:180）、`targetDim_pos`（`ReductionNearIsometry.lean:21`） | `PM/NearIsometry.lean` |
| P0 | `goodIdempotentAbove`（:101）、`bad_types_rare`（:153） | `PM/GoodTypes.lean`（D の素点 `D.ChosenPlace` で述べ直せば `New/YoungDiagram` へ） |
| （受け取り） | `sum_hilbertSchmidtNorm_scaledPoincare_sq_le`（`Sp/SecondMoment/SpanningTheorem.lean:86`） | `PM/SecondMoment.lean` |
| P1 | `filling`（`FillingData.lean:613`）、`besselSystem`（:490）、`filling_fits`（`FillingAdmissible.lean:151`）、`sourceFormCoords`（:171）、`instIsAdmissibleEFilling`（:778）、`mainSecondMoment_div_identitySecondMoment_mem_Icc`（:726） | `PM/FromData/` |
| P2 | `Fits`（`PoincareSeries.lean:115`）、`Fits.poincareMap`（:597）、`Fits.petersson_poincare`（:780）、`Fits.integral_poincareSeries_eq_period_of_average`（`SeriesPeriod.lean:673`） | `PM/Series/` |
| P3 | `Filling`（`FillingDataAndTerms.lean:62`）、`IsAdmissible`（:524）、`amplitudeSum`（:706）、`mainSecondMoment`（:500）、`identitySecondMoment`（:514）、`sourceDim`（:490） | `PM/Data/` |
| P4 | `IsFillingData`、`exists_isFillingData`（`FillingLevelData.lean:540`） | `PM/MainTerm/` |
| P5 | `hasSum_amplitudeSum_of_cutoff`（`AmplitudeSums`）、`remainingTerms`（`TermStructure.lean:758`）、`HasCellRank`（`Cells/Terms`）、`fixer`・`IsOpenElement`（`Climbing`） | `PM/Terms/` |
| P6 | `secondMoment_compl_besselS_le`（`SquareExpansion.lean:700`）、`sqrt_secondMoment_compl_besselS_le`（:627）、`secondMoment_remainingTerms_le`（`Sum.lean:686`）、`linkSecondMoment_le_of_le_meetNorm`（:763） | `PM/RemainingTerms/` |
| P7 | `siegel_lemma`・`tsum_sublatticeDiscriminant_inv_le`（`SiegelLemma`）、`jacobi_perp_discriminant`（`Discriminants`） | `New/Lattice/` |
| P8 | `BesselSystem.openCellBound_spec`（`OpenCellBound.lean:741`）、`enorm_integral_pairKernel_cut_le`（`OpenCellPairing`） | `PM/RealPlace/` |
| P9 | `HasAmplitudeBlocks`（`Moments.lean:60`）、`isNearIsometry_piTensorElem_comp`（:1146）、`hilbertSchmidtNorm_sub_one_sq_le`（:430） | `PM/AmplitudeBlocks/` |
| P10 | `re_coeff_one_sub_sum_tupleIdem_le`（`BadTypes.lean:235`） | `New/YoungDiagram/` |
| P11 | `BesselSystem`（`BesselBasic.lean:1092`）、`IsCutPair`（:1061）、`normalizedBesselAverage_spec`（`CutTailBound.lean:445`）、`BesselSystem.orthonormal` | `PM/RealPlace/` |
| P12 | `IsLaplaceDatum.laplace_method`（`Periods.lean:496`）、`IsSteep.stationaryPeriodPoint(_spec)`（`PositionGroup.lean:762, 788`） | 基礎（要判断） |
| P13 | `Fl.PlaceData`（`PlaceData.lean:71`）、`Fl.Gauge`（`Correlations.lean:136`）、`Gauge.lintegral_le_of_shells`（`Shells`） | `PM/LocalDensities/` |
| P14 | `IsLargeLatticeData`（`FramesStandardLevel`）、`enorm_floorForm_le`（`FiniteShells.lean:546`）、`besselVector`（`BesselVector`） | `PM/LocalDensities/` |
| P15 | `cutBesselLocalCorrelation_spec`（`RealBandLimits.lean:713`）、`RealPlaceSizes.complexData`・`gauge`（`RealPlaceGauge`） | `PM/LocalDensities/` |
| P16 | `IsNearIsometry`（`HilbertSchmidt.lean:124`）、`SieveSystem`（`SieveSystem.lean:63`） | `PM/Abstract/` |

### 4(c) ファイルの単位の表（今の場所 → 案の場所）

列：今のファイル（`PM/` の下）｜行｜宣言｜D を取る宣言｜まとまり｜案の場所｜主題

| 今のファイル | 行 | 宣言 | D | まとまり | 案の場所 | 主題 |
|---|---:|---:|---:|---|---|---|
| `Abstract.HilbertSchmidt` | 239 | 23 | 0 | P16 | PoincareMap/Abstract | HS ノルム、直交射影、ほぼ等長 `IsNearIsometry`（線形代数） |
| `Abstract.SieveSystem` | 334 | 25 | 0 | P16 | PoincareMap/Abstract | 素点の上の抽象の篩の系 `SieveSystem`（測度論） |
| `BesselFunctions.Average` | 165 | 19 | 0 | P11 | PoincareMap/RealPlace | 実素点のベッセル群 $R=U\rtimes H$ とその測度 |
| `BesselFunctions.Basic.BesselBasic` | 1131 | 114 | 0 | P11 | PoincareMap/RealPlace | 実素点のベッセル系 `BesselSystem`、長さ、格子基底、判別式。1,131 行 |
| `BesselFunctions.Basic.FrameDiscriminant` | 32 | 1 | 0 | P11 | PoincareMap/RealPlace | 枠の判別式の $U$ 不変性（1 宣言） |
| `BesselFunctions.CutTailBound` | 501 | 28 | 0 | P11 | PoincareMap/RealPlace | ベッセル関数の減衰と切断 |
| `BesselFunctions.LargeFunction` | 855 | 54 | 0 | P11 | PoincareMap/RealPlace | 離散系列型のベッセル系、一点で大きいベッセル関数 |
| `BesselFunctions.Orthonormality` | 229 | 7 | 0 | P11 | PoincareMap/RealPlace | ベッセル関数と切断の正規化（Schur の直交関係） |
| `BesselFunctions.Periods.GaussianShape` | 417 | 18 | 0 | P12 | 基礎へ（新 `New/DiscreteSeries`？ 要判断） | 係数の単位元の近くのガウス形 |
| `BesselFunctions.Periods.LaplacePhase` | 119 | 13 | 0 | P12 | 基礎へ（同） | 急なパラメータとラプラスの方法の設定 |
| `BesselFunctions.Periods.Localization` | 757 | 41 | 0 | P12 | 基礎へ（同） | 離散系列の係数の積の、極大コンパクトの近くへの局所化 |
| `BesselFunctions.Periods.MinorSecondOrder` | 634 | 48 | 0 | P12 | 基礎へ（同） | 三つの指数の積の小行列式の二次展開（行列解析） |
| `BesselFunctions.Periods.OneMinor` | 647 | 35 | 0 | P12 | 基礎へ（同） | 単位元の近くの一つの小行列式 |
| `BesselFunctions.Periods.Periods` | 551 | 22 | 0 | P12 | 基礎へ（同） | ラプラスの方法による周期の下界 |
| `BesselFunctions.Periods.PositionGroup` | 857 | 36 | 0 | P12 | 基礎へ（同） | 位置の群と、停留位置での周期の下界 |
| `BesselFunctions.Periods.Positions` | 507 | 48 | 0 | P12 | 基礎へ（同） | 小さいユニタリ群の位置と二つのトレース |
| `BesselFunctions.Periods.StationaryPosition` | 782 | 59 | 0 | P12 | 基礎へ（同） | 停留位置の構成（留数の形） |
| `BesselFunctions.SchurBound` | 349 | 12 | 0 | P11 | PoincareMap/RealPlace | ベッセル関数の導関数の Schur 評価（Harish-Chandra） |
| `LocalDensities.FinitePlaces.BesselVector` | 699 | 41 | 0 | P14 | PoincareMap/LocalDensities | 有限素点のベッセル・ベクトル（切断ベッセル関数） |
| `LocalDensities.FinitePlaces.FiniteDepth.BesselFiniteDepth` | 25 | 1 | 0 | P14 | PoincareMap/LocalDensities | 有限の頭の重み（1 宣言） |
| `LocalDensities.FinitePlaces.FiniteDepth.FramesFiniteDepth` | 629 | 26 | 0 | P14 | PoincareMap/LocalDensities | 有限素点の深さ・頭・遠い位置 |
| `LocalDensities.FinitePlaces.FiniteShells` | 802 | 30 | 0 | P14 | PoincareMap/LocalDensities | 有限素点の殻・減衰・質量 |
| `LocalDensities.FinitePlaces.StandardLevel.BesselStandardLevel` | 38 | 1 | 0 | P14 | PoincareMap/RealPlace（`BesselBasic` の中へ） | 中央の Gram 行列のユニモジュラ性（1 宣言 `isUnimodular_latticeMiddleGram`） |
| `LocalDensities.FinitePlaces.StandardLevel.FramesStandardLevel` | 1165 | 59 | 0 | P14 | PoincareMap/LocalDensities | 整ベクトルの格子からの有限素点の素点データとゲージ。1,165 行 |
| `LocalDensities.Places.Correlations` | 567 | 61 | 0 | P13 | PoincareMap/LocalDensities | ゲージ、近い点、部分相関 |
| `LocalDensities.Places.Densities` | 672 | 36 | 0 | P13 | PoincareMap/LocalDensities | 密度＝枠の組の上の積分 |
| `LocalDensities.Places.FrameDepth` | 930 | 45 | 0 | P13 | PoincareMap/LocalDensities | 局所の枠の深さ |
| `LocalDensities.Places.Gains` | 1011 | 21 | 0 | P13 | PoincareMap/LocalDensities | 二つの枠：分離と一つの位置での利得。1,011 行 |
| `LocalDensities.Places.Lengths` | 649 | 68 | 0 | P13 | PoincareMap/LocalDensities | 大きさ・長さ・釣り合った枠（このフォルダの手引きと文字の表） |
| `LocalDensities.Places.OneFrame` | 833 | 32 | 0 | P13 | PoincareMap/LocalDensities | 一つの枠（Cauchy–Schwarz と Parseval） |
| `LocalDensities.Places.PlaceData` | 852 | 72 | 0 | P13 | PoincareMap/LocalDensities | 素点データ `Floors.PlaceData`、階の測度、深さ |
| `LocalDensities.Places.QuadricPlancherel` | 417 | 10 | 0 | P13 | PoincareMap/LocalDensities | 二次超曲面の上の Plancherel |
| `LocalDensities.Places.QuadricVolumes` | 564 | 25 | 0 | P13 | PoincareMap/LocalDensities | 二次超曲面と切り口の体積 |
| `LocalDensities.Places.Shells` | 287 | 12 | 0 | P13 | PoincareMap/LocalDensities | 殻の上の和 |
| `LocalDensities.Places.TwoGauges` | 441 | 11 | 0 | P13 | PoincareMap/LocalDensities | 二点での長さの比較、小行列式と頭 |
| `LocalDensities.RealPlace.RealBandLimits` | 777 | 27 | 0 | P15 | PoincareMap/LocalDensities | 正規化した胞の積分 Ξ と ℂ での局所評価 |
| `LocalDensities.RealPlace.RealPlaceGauge` | 1372 | 78 | 0 | P15 | PoincareMap/LocalDensities | ℂ での階の測度、Haar 測度、素点データとゲージ。1,372 行 |
| `LocalDensities.RealPlace.RealShells` | 781 | 40 | 0 | P15 | PoincareMap/LocalDensities | ℂ での切断ベッセル関数の殻の上の積分 |
| `NearIsometry.ReductionNearIsometry` | 25 | 1 | 1 | P0 | PoincareMap（直下）`NearIsometry.lean` | `targetDim_pos`（1 宣言、1 行の系） |
| `NearIsometry.SecondMomentNearIsometry` | 187 | 17 | 17 | P0 | PoincareMap（直下。三つに分ける、4(d)） | **出口**：`goodPoincare`、`scaledPoincare`、`hasAmplitudeBlocks_scaledPoincare`、悪い型、`isNearIsometry_e₀_comp_scaledPoincare` |
| `PoincareSeries.BesselFormula` | 453 | 27 | 0 | P2 | PoincareMap/Series | ベッセル関数を $R(F_\infty)$ の積分として |
| `PoincareSeries.BesselPeriod` | 201 | 6 | 6 | P0 | PoincareMap（直下）`Map.lean` | **出口**：写像 `poincareAt`（ベッセル周期の表現元）と `inner_poincareAt`、`integral_mul_poincareAt` |
| `PoincareSeries.FillingAdmissible` | 822 | 27 | 27 | P1 | PoincareMap/FromData | D の充填データが $Y_0$ に合い（`filling_fits`）、`IsAdmissible` を満たす |
| `PoincareSeries.FillingData` | 708 | 34 | 27 | P1 | PoincareMap/FromData（D を取らない 7 宣言は RealPlace へ） | D から充填データ `D.filling`、実素点のベッセル系 `D.besselSystem` |
| `PoincareSeries.FrameMass` | 291 | 21 | 21 | P1 | PoincareMap/FromData | 球面と枠の質量（D） |
| `PoincareSeries.PoincareSeries` | 1094 | 68 | 0 | P2 | PoincareMap/Series | `Fits`、ポアンカレ級数、展開、ペテルソン積 `petersson_poincare`。1,094 行 |
| `PoincareSeries.SeriesPeriod` | 845 | 44 | 8 | P2 | PoincareMap/Series（D の 8 宣言は直下 `Map.lean`） | 周期の展開（一般の `Fits`、:70–747）＋ **D の写像 `poincare`**（:758–836） |
| `RemainingTerms.Count.ColumnLattice` | 314 | 17 | 0 | P6 | PoincareMap/RemainingTerms | 列の格子の余体積 |
| `RemainingTerms.Count.Count` | 228 | 15 | 0 | P6 | PoincareMap/RemainingTerms | 近い項の組の和 `sum_pairDiscriminant_inv_le` |
| `RemainingTerms.Count.FrameCount` | 776 | 35 | 0 | P6 | PoincareMap/RemainingTerms | 近い項の枠：共有の短いベクトル、枠の間の移動 |
| `RemainingTerms.Count.FrameParts` | 748 | 42 | 0 | P6 | PoincareMap/RemainingTerms | 枠の $X_0$ 部分、移動、格子の持ち上げ |
| `RemainingTerms.Count.FramesOverLattice` | 629 | 26 | 0 | P6 | PoincareMap/RemainingTerms | 判別式の小さい格子の上の枠の数え上げ |
| `RemainingTerms.Count.LatticesOfCorank` | 840 | 30 | 0 | P6 | PoincareMap/RemainingTerms | 余階数と判別式を決めた格子の和 |
| `RemainingTerms.Data.Data` | 162 | 17 | 0 | P6 | PoincareMap/RemainingTerms | 項と項の組のデータ（格子 $L_\gamma$、ゲージ） |
| `RemainingTerms.Data.OrbitSize` | 402 | 15 | 0 | P6 | PoincareMap/RemainingTerms | 近い軌道の評価 `orbitBound`、尾、開いた胞の項 |
| `RemainingTerms.Lattices.Discriminants` | 917 | 60 | 0 | P7 | 基礎へ `New/Lattice` | 格子の判別式と部分格子の和（一般の格子論） |
| `RemainingTerms.Lattices.SiegelLemma` | 780 | 44 | 0 | P7 | 基礎へ `New/Lattice` | 数体上の Siegel の補題（Bombieri–Vaaler）と部分空間の高さゼータ |
| `RemainingTerms.Links.CommonLinkLattice` | 718 | 31 | 0 | P6 | PoincareMap/RemainingTerms | リンクの格子から二つのリンクの共通部分へ |
| `RemainingTerms.Links.Gain` | 971 | 35 | 0 | P6 | PoincareMap/RemainingTerms | 利得：一つの区画の二項の共通格子の判別式 `pairDiscriminant_sq_le` |
| `RemainingTerms.Links.LinkLattice` | 907 | 35 | 0 | P6 | PoincareMap/RemainingTerms | リンクの格子 |
| `RemainingTerms.Links.LinkVectors` | 288 | 19 | 0 | P6 | PoincareMap/RemainingTerms | ベクトル $z^+$ と $\Upsilon_\gamma^{-1}z^+$ |
| `RemainingTerms.Links.OrthogonalLifts` | 528 | 26 | 0 | P6 | PoincareMap/RemainingTerms | 直交持ち上げとリンクの二つの等方列 |
| `RemainingTerms.OpenCell.GramSection` | 704 | 59 | 0 | P8 | PoincareMap/RealPlace | Gram 写像の切断 $\gamma_Z$（$G_1$ 上の解析） |
| `RemainingTerms.OpenCell.MeanValue` | 624 | 35 | 0 | P8 | PoincareMap/RealPlace | 二つの枠の Gram 行列の上の平均値不等式 |
| `RemainingTerms.OpenCell.OpenCellBound` | 769 | 45 | 0 | P8 | PoincareMap/RealPlace | $\Omega$ の点の近くの評価と、ベッセル系の開いた胞の評価 |
| `RemainingTerms.OpenCell.OpenCellPairing` | 285 | 10 | 0 | P8 | PoincareMap/RealPlace | 開いた胞の上の一つの対（全素点） |
| `RemainingTerms.OpenCell.SobolevBound` | 680 | 29 | 0 | P8 | PoincareMap/RealPlace | $G_1$ 上の展開の評価と Sobolev |
| `RemainingTerms.Schur.OneRealPlace` | 1096 | 77 | 0 | P6 | PoincareMap/RemainingTerms | 一つの実素点での Schur 検定の重み（体積比）。1,096 行 |
| `RemainingTerms.Schur.SchurOrbit` | 1077 | 39 | 0 | P6 | PoincareMap/RemainingTerms | 一つの軌道の Schur 検定。1,077 行 |
| `RemainingTerms.Schur.SchurTest` | 332 | 15 | 0 | P6 | PoincareMap/RemainingTerms | Schur 検定：Cauchy–Schwarz と段階的な積分 |
| `RemainingTerms.Schur.Size.RemainingTermsSize` | 810 | 25 | 0 | P6 | PoincareMap/RemainingTerms（定義の 4 宣言は Terms へ） | 軌道評価、区画の評価、二次モーメントの定義 `secondMoment`・`linkSecondMoment` |
| `RemainingTerms.Schur.Size.SecondMomentSize` | 44 | 2 | 0 | P6 | PoincareMap/Terms | 一点での二次モーメント（2 宣言） |
| `RemainingTerms.SquareExpansion` | 765 | 42 | 0 | P6 | PoincareMap/RemainingTerms | 二乗の展開と、ベッセル部分群の近くの二次モーメント `secondMoment_compl_besselS_le` |
| `RemainingTerms.Sum` | 840 | 26 | 0 | P6 | PoincareMap/RemainingTerms | 残りの項の和 `secondMoment_remainingTerms_le`、`linkSecondMoment_le_of_le_meetNorm` |
| `SecondMoment.BadTypes` | 281 | 6 | 0 | P10 | 基礎へ `New/YoungDiagram`（`goodTuples` の隣） | $\mathrm{GL}_r(\mathbb{F}_q)$ の許されない多項式と悪い型の割合 |
| `SecondMoment.Moments` | 1169 | 39 | 0 | P9 | PoincareMap/AmplitudeBlocks | `HasAmplitudeBlocks` からのほぼ等長（一般の出口）。1,169 行 |
| `Terms.Cells.BorderedDeterminant` | 786 | 48 | 0 | P5 | PoincareMap/Terms | 項のリンク・持ち上げ・ゲージ |
| `Terms.Cells.Link` | 1001 | 78 | 0 | P5 | PoincareMap/Terms | 等長写像のリンク、リンク等長 $\Upsilon_\gamma$。1,001 行 |
| `Terms.Cells.Terms` | 651 | 61 | 0 | P5 | PoincareMap/Terms | 近い項：枠、胞の階数、近さ、整性 |
| `Terms.Contributing.Climbing` | 1277 | 76 | 0 | P5 | PoincareMap/Terms | 剰余の持ち上げ、格子の座標、共通の旗ベクトル：寄与する項。1,277 行 |
| `Terms.Contributing.ReducedGroups` | 458 | 28 | 0 | P5 | PoincareMap/Terms | 有限群 $\bar U,\bar H,\bar R$ |
| `Terms.Contributing.TermStructure` | 825 | 72 | 0 | P5 | PoincareMap/Terms | 項の構造（$A^+_\gamma$、残りの項の集合 `remainingTerms`） |
| `Terms.Cutoffs.AmplitudeSums` | 992 | 38 | 0 | P5 | PoincareMap/Terms | 区画の振幅の和：収束、重みの交換、ベッセル部分群 |
| `Terms.Cutoffs.CutoffIntegral` | 798 | 43 | 0 | P5 | PoincareMap/Terms | ベッセル核の連続性、類の切断の積分＝`unipotentCovolume` |
| `Terms.Cutoffs.Packing` | 528 | 16 | 0 | P5 | PoincareMap/Terms | 類の切断と箱の中の枠の数え上げ |
| `Terms.Cutoffs.ReducedPoints` | 825 | 31 | 0 | P5 | PoincareMap/Terms | Eichler 型のべき単元、塗り分け、簡約点 |
| `Terms.Setting.AdelicMatrices` | 38 | 4 | 0 | P3 | 基礎へ `New/Lattice` | 有限アデールの行列（4 宣言、一般） |
| `Terms.Setting.BesselLevelStructure` | 1029 | 81 | 0 | P3 | PoincareMap/Data | ベッセル部分群、安定化群、近似。1,029 行 |
| `Terms.Setting.Box.BoxMeasurability` | 28 | 1 | 0 | P3 | PoincareMap/Data | 箱の点の可測性（1 宣言） |
| `Terms.Setting.Box.UnfoldingBox` | 318 | 15 | 0 | P3 | PoincareMap/Data | 箱 `boxedPoints` |
| `Terms.Setting.FillingDataAndTerms` | 787 | 152 | 0 | P3 | PoincareMap/Data | **定義の中心**：`Filling`、`IsAdmissible`、項、振幅、`mainSecondMoment` など |
| `Terms.Setting.FillingLevel.FillingChosenPlaces` | 130 | 5 | 0 | P4 | PoincareMap/MainTerm | 選んだ素点とその共役 |
| `Terms.Setting.FillingLevel.FillingLevelComparison` | 62 | 3 | 0 | P4 | PoincareMap/MainTerm | 大域と局所の水準の比較 |
| `Terms.Setting.FillingLevel.FillingLevelData` | 548 | 32 | 0 | P4 | PoincareMap/MainTerm | 有限水準の充填データ `IsFillingData`（素点の成分） |
| `Terms.Setting.FillingLevel.FillingLocalCharacter` | 43 | 2 | 0 | P4 | PoincareMap/MainTerm | 選んだ素点での加法的指標 |

受け取るもの（Spanning から。Spanning の担当との調整が要る）：
- `Sp/MainTerm/*` の 9 ファイル（5,818 行）→ `PM/MainTerm/`。
- `Sp/LocalDensities/FinitePlaces/*` の 3 ファイル（2,156 行）→ `PM/MainTerm/`（または `PM/LocalDensities/`）。
- `Sp/SecondMoment/MomentBounds/*` の 2 ファイル（625 行）→ `PM/AmplitudeBlocks/`。
- `Sp/Abstract/PositiveType`（215 行）→ `PM/Abstract/`。
- `inner_hilbertSchmidtVector_translate`（`Sp/Abstract/FewTranslates.lean:53`）→ `PM/Abstract/HilbertSchmidt`。
- `sum_hilbertSchmidtNorm_scaledPoincare_sq_le`（`SpanningTheorem.lean:86`）→ `PM/SecondMoment.lean`。

### 4(d) 主題が混ざっているファイル（宣言の単位）

1. **`PoincareSeries/SeriesPeriod.lean`**：
 - :70–747 は一般（`Filling.Fits.*` の 36 宣言）。`ratEquiv_mem_unipotent` から `integral_poincareSeries_eq_period_of_average`（:673）まで。→ `PM/Series/`。
 - :758–836 は D。`besselPeriodVector`:758、`besselPeriodScale`:763、`besselPeriodAverage_spec`:770、`besselPoint`:783、`besselForm`:786、`poincareAt_besselPoint_besselForm`:790、`poincare`:830、`poincare_eq_poincareMap_comp`:836。→ `PM/Map.lean`。
 - 3.2 節の輪 P0 ⇄ P2、P1 ⇄ P2 の原因はこれ。
2. **`NearIsometry/SecondMomentNearIsometry.lean`**（17 宣言、全部 D）は三つの主題からなる。
 - (i) 写像の規格化と、区画の恒等式：`goodPoincare`:28、`residueGLMulEquivChosenGL(_apply)`:34/39、`levelRepresentation(_apply)`:43/49、`inner_levelRepresentation`:56、`poincareScale(_pos)`:61/66、`scaledPoincare`:71、`hasAmplitudeBlocks_scaledPoincare`:78。→ `PM/ScaledMap.lean`。
 - (ii) 良い型の冪等元：`goodIdempotentAbove`:101、`isCentralProj_goodIdempotentAbove`:109、`levelRepresentation_goodIdempotentAbove_eq`:115、`re_coeff_one_sub_goodIdempotentAbove_le`:132、`bad_types_rare`:153。→ `PM/GoodTypes.lean`。主張が `D.filling.chosenPlaces` で書かれているので、今は `Filling` の上に立つ。`D.ChosenPlace` で述べ直せば、`e₀` の隣（`YoungDiagram/LiftIndicesAndLabels`）へ移せる。
 - (iii) 出口：`isNearIsometry_e₀_comp_scaledPoincare`:166、`finrank_targetForm_ne_zero`:180。→ `PM/NearIsometry.lean`。`ReductionNearIsometry.lean` の `targetDim_pos` も、ここへ寄せる。
3. **`PoincareSeries/FillingData.lean`**：D を取る 27 宣言と、取らない 7 宣言。
 - D を取らない 7 宣言は `Data.schurGramSqrt`:134、`schurGramSqrt_spec`:148、`schurGramConj`:156、`unitarySchurRep`:163、`unitarySchurVector`:183、`unitarySchurRep_spec`:188、`IsBesselFunction.integral_dsKernel_mul_eq_of_convolve_eq`:400。
 - 名前空間は `Data` だが、D を取らない（$U(k)$ の Schur 表現をユニタリ行列で作る）。→ `PM/RealPlace/`。名前から `Data.` を外す。
4. **`Terms/Setting/`**：
 - `FillingLevel/` の 4 ファイルは主項の側。使い手は Spanning の主項と `Moments` だけ。→ `PM/MainTerm/`。
 - `AdelicMatrices`（4 宣言）は一般。使い手は P7・P5・P6。→ `New/Lattice`。
 - P3 の宣言で、P5 だけが使うものが 9。`hermitianRowVector_spec`、`frameEichler_spec`（`BesselLevelStructure`）、`IsBoxPartitionOfUnity.*`、`IsResidueDomain.add_mem_spec`、`IsAdmissible.mul_identitySecondMoment_le` など。剰余類の基本領域と箱（:404–475）は `Terms/Cutoffs` の隣が合う見込み（推測）。
5. **`RemainingTerms/Schur/Size/RemainingTermsSize.lean`**：
 - 主項も使う定義 `secondMoment`:73、`linkSecondMoment`:80、`amplitudeSum_eq_inter_compl_add_inter`:89、`secondMoment_nonneg`:100 と、`SecondMomentSize.lean` の 2 宣言は `PM/Terms/`（`AmplitudeSums` の隣）へ。
 - これで主項と残りの項が互いに独立になる（5 節で確かめた）。
6. **`RemainingTerms/SquareExpansion.lean`**：`le_apply_one_of_inner_eq`:77、`sum_subgroup_filter`:89 は、正型の関数と有限群の和の一般の補題。使い手は Spanning の組み立てだけ。→ `PM/Abstract/PositiveType`。
7. **`SecondMoment/Moments.lean`**：`IsCentralProj.isSymmetricProjection`:41、`sum_norm_sq_coeff_of_isCentralProj`:565 は有限群の表現論の一般の補題。→ `PM/Abstract`。`IsCentralProj` 自身は `Lib/General/Groups/CharacterTheory` にある。
8. **`Terms/` の宣言で、`RemainingTerms` だけが使うもの：42 宣言。**
 - 内訳：`BorderedDeterminant` 18、`Cells/Terms` 9、`TermStructure` 6、`Link` 3、`Climbing` 3、`ReducedPoints` 2、`AmplitudeSums` 1。
 - 例：`IsNearTermAt`、`HasCellRank.inv`、`isStable_remainingTerms`、`pairCountScale_pos`。
 - `BorderedDeterminant`（「項のリンク・持ち上げ・ゲージ」）は、ファイルごと `RemainingTerms` に移すのがよいかもしれない（推測。`Climbing`・`TermStructure`・`ReducedPoints` も少し使う）。
9. **`LocalDensities/FinitePlaces/StandardLevel/BesselStandardLevel.lean`**（1 宣言）→ `BesselBasic` へ。`FramesStandardLevel` の使われない import 2 本を消す。

## 5. ゴールのファイルとサブディレクトリの案

**読み方：3・4 節の依存の数から作った案。依存のデータで確かめたが、Lean では試していない。**

### 5.1 形

```
New/PoincareMap/
Map.lean            写像 𝒫 の定義と性質：besselPeriod, poincareAt, inner_poincareAt,
                    integral_mul_poincareAt, besselPoint, besselForm, poincare,
                    poincare_eq_poincareMap_comp                         ← 上界が読む
NearIsometry.lean   出口：isNearIsometry_e₀_comp_scaledPoincare,
                    finrank_targetForm_ne_zero, targetDim_pos           ← Spanning・下界・主不等式
SecondMoment.lean   出口：∑_s ‖P* s P‖² ≤ (1+6b⁻⁴)𝒟_main の D 版（Spanning から受け取る）
ScaledMap.lean      直接の入力：poincareScale, scaledPoincare, goodPoincare, levelRepresentation,
                    hasAmplitudeBlocks_scaledPoincare（D の写像が一般の仮定を満たす）
GoodTypes.lean      直接の入力：e_{p_i} と bad_types_rare（素数ごと）
FromData/           D から Filling を作り、Fits・IsAdmissible を確かめる（P1）
Series/             Fits、ポアンカレ級数、ペテルソン積、周期の展開（P2 の一般部分）
AmplitudeBlocks/    HasAmplitudeBlocks からの一般の二定理：ほぼ等長（Moments）、
                    二次モーメント（Spanning の MomentBounds）
MainTerm/           主項（Spanning の MainTerm・LocalDensities/FinitePlaces、P4）
RemainingTerms/     残りの項（P6）
Terms/              項の胞・寄与・切断と振幅の和、二次モーメントの定義（P5）
Data/               Filling・IsAdmissible・群・類・振幅・箱（P3）
LocalDensities/     局所密度：抽象・有限素点・ℂ（P13〜P15）
RealPlace/          実素点のベッセル系と、開いた胞の解析（P11、P8）
Abstract/           HS ノルムとほぼ等長、抽象の篩、正型の関数（P16 ＋ 受け取り）
基礎へ：
New/Lattice/        Siegel の補題、判別式、有限アデールの行列（P7、AdelicMatrices）
New/YoungDiagram/   悪い型の割合（P10、goodTuples の隣）
（新）New/DiscreteSeries/  離散系列の係数の周期の下界（P12。IsSteep も。作るかは要判断）
Spanning に残るもの：
Abstract/FewTranslates, SecondMoment/SpanningTheorem（次元の評価、isSpread_goodPoincare）,
EnoughForms（定理 B）
```

サブディレクトリの名前の言葉：
- `AmplitudeBlocks` は「振幅の区画」。`MainTerm`・`RemainingTerms` は、二次モーメントの「主項」「残りの項」。
- 今の `RemainingTerms` は使い道の名前に近いが、文献でも off-diagonal の項の言い方として使われるので、残してよいと考える（判断は利用者）。
- `FromData` は仮名。D から一般のデータへの「当てはめ」。

### 5.2 依存の向き（下から上）

`Abstract` < `RealPlace` < `LocalDensities` < `Data` < `Terms` < {`RemainingTerms`, `MainTerm`}（互いに独立）< `AmplitudeBlocks` < `Series` < `FromData` < 直下の 5 ファイル < Spanning（残り）。

`layout_check.py` で確かめた（作業用の案 `pmx/pm-layout.json` と宣言の上書き `pmx/pm-split.tsv`、17 宣言）。結果：
- **逆向きの辺 0**、**`RemainingTerms` と `MainTerm` の間の辺 0**、**分けた後のファイルの間の輪 0**。
- 上書きした 17 宣言：
- `SeriesPeriod` の D の 8 宣言 → 直下。
- `sum_hilbertSchmidtNorm_scaledPoincare_sq_le` → 直下。
- 二次モーメントの定義 4 → `Terms`。
- `inner_hilbertSchmidtVector_translate` → `Abstract`。
- 悪い型の 3 → 直下 `GoodTypes`。
- 案の規則：
- `Periods`、`Lattices`、`AdelicMatrices`、`BadTypes` → 基礎。
- `Abstract` ＋ `Sp/Abstract/PositiveType` → Abstract。
- `BesselFunctions`（`Periods` を除く）、`OpenCell`、`BesselStandardLevel` → RealPlace。
- `LocalDensities` の残り → LocalDensities。
- `Terms/Setting/FillingLevel`、`Sp/MainTerm`、`Sp/LocalDensities` → MainTerm。
- `Terms/Setting` の残り → Data。
- `Terms` の残りと `SecondMomentSize` → Terms。
- `RemainingTerms` の残り → RemainingTerms。
- `Moments`、`Sp/SecondMoment/MomentBounds` → AmplitudeBlocks。
- `PoincareSeries/{PoincareSeries, BesselFormula, SeriesPeriod}` → Series。
- `{FillingData, FillingAdmissible, FrameMass}` → FromData。
- PoincareMap の残り → 直下。

確かめる前の案では、悪い型の 3 宣言を基礎（`YoungDiagram`）へ置いていた。そのときは、`D.filling.chosenPlaces` を通る逆向きの辺が 5 本出た。だから直下に置いた（4(d) 2）。

### 5.3 一般の理論の置き場所（要判断）

D を取らない一般の理論は 88 ファイルある。
- その大半（P3〜P9、P11、P13〜P16）は、ポアンカレ級数の二次モーメントという PoincareMap 固有の主題なので、PoincareMap の中に残す案にした。
- 新しい第一層 `New/Filling`（仮名）として PoincareMap の下に置く案もある。D を取る層が 7 ファイルと薄く、一般の層が厚いからである。作るかは利用者の判断。
- 基礎へ出すのは、主題が PoincareMap に固有でない次の 4 つ。
- `Periods`：$U(p,q)$ の離散系列の係数の周期。下界も使う。
- `Lattices`：数体上の Siegel の補題。
- `AdelicMatrices`。
- `BadTypes`：有限 GL の型。
- `Abstract/HilbertSchmidt`（線形代数）も一般だが、New の基礎のフォルダに合う場所がない。Lib へは移さない決まりなので、PoincareMap の `Abstract` に残す。

## 6. 外への出入口と、移すべきもの

**読み方：依存の集計（`cluster_deps.py` の 3 節）。**

### 6(a) PoincareMap が使う外の New の宣言（宣言の数）

| まとまり | 外の New（宣言の数） | よく使うもの |
|---|---|---|
| P0 | Setting 52、AutomorphicForm 20、YoungDiagram 18、NumberTheory 7 | `Data.spaceY`、`Data.PrincipalForm`、`Data.SourceForm`、`Data.principalRep`、`Data.signsY`、`Data.paramW`、`Data.chosenPlace` |
| P1 | Setting 106、NumberTheory 44、YoungDiagram 26、AutomorphicForm 16、Lattice 3、ThetaLift 1 | `Data.k`、`Data.Φ`、`Parameters.deltaE`、`Data.piNIdele`、`Data.targetParameter`、`Data.shape`、`Data.columnCount`、`Data.latticeScale`、`Data.spaceYFiniteChange`、`gradedLatticeBasis`、`Data.paramW_lt_iff`（ThetaLift はこれ 1 つ） |
| P2 | Setting 26、AutomorphicForm 14、YoungDiagram 11、NumberTheory 6、ThetaFunction 1 | `Shape.besselIndexEquiv`、`Data.spaceY`、`withNumberedIntegralBasis` |
| P3 | ThetaFunction 3、NumberTheory 1 | `finAdeleVectorRepresentative(_spec)`、`withNumberedIntegralBasis`、`Filling.encard_le_of_isIntegral_norm_le` |
| P5 | ThetaFunction 3、Lattice 2 | `Filling.isIntMatrix_scaleAt_mul_iff`、`..._mul_sub_one_mul_scaleAt` |
| P6 | ThetaFunction 3、NumberTheory 1 | 同上 |
| P10 | YoungDiagram 5 | `IsAllowedPolynomial`、`IsPrimitivePolynomial`、`goodTuples` |
| P11、P12 | YoungDiagram 1、6 | `DiscreteSeries.IsSteep` とその補題 |
| P4、P7〜P9、P13〜P16 | 0（Lib だけ） | — |

ThetaLift は P1 の 1 宣言、JetEstimates・Exchange・Lattice（P1・P5 以外）は 0。一般の 88 ファイルは、New をほとんど使わない（ThetaFunction 3、NumberTheory 1、Lattice 2、YoungDiagram 約 7）。

### 6(b) PoincareMap の中で、主題が固有でないもの

D を取らない一般の理論は、88 / 95 ファイル、3,119 / 3,226 宣言、約 54,000 行（良いひねりは 38 / 57 ファイルだった）。その中で、主題が PoincareMap に固有でないもの：

| もの | 移し先の候補 | 理由 | 確かさ |
|---|---|---|---|
| `BesselFunctions/Periods/` の 9 ファイル（5,271 行） | 新 `New/DiscreteSeries`（`YoungDiagram/SteepParameters` の `IsSteep` も一緒に） | $U(\varepsilon)$ の離散系列の係数の周期の、ラプラスの方法による下界。下界も直接使う。Lib と `IsSteep` だけを使う | 中（新しいフォルダの判断） |
| `RemainingTerms/Lattices/` の 2 ファイル ＋ `Terms/Setting/AdelicMatrices` | `New/Lattice` | 数体上の Siegel の補題、判別式、部分格子の和。名前空間は `Filling` だが、`Filling` を使わない | 高 |
| `SecondMoment/BadTypes` | `New/YoungDiagram`（`goodTuples`・`e₀` の隣） | 有限 GL の型。仮定から結論を出す一般形 | 高 |
| `Data.schurGramSqrt` など 7 宣言（`FillingData.lean:134–400`） | `PM/RealPlace` | D を取らない | 高 |
| `IsCentralProj.isSymmetricProjection`、`sum_norm_sq_coeff_of_isCentralProj`（`Moments`）、`le_apply_one_of_inner_eq`、`sum_subgroup_filter`（`SquareExpansion`） | `PM/Abstract` | 有限群の表現論と正型 | 中 |
| `Abstract/HilbertSchmidt` | そのまま（基礎に場所がない） | 線形代数 | — |

### 6(c) ほかのまとまりにあるが、PoincareMap に置くのがよいもの

- **Spanning の主項と組み立て**：`Sp/MainTerm/*`（9）、`Sp/LocalDensities/FinitePlaces/*`（3）、`Sp/SecondMoment/MomentBounds/*`（2）、`Sp/Abstract/PositiveType`、`inner_hilbertSchmidtVector_translate`、`sum_hilbertSchmidtNorm_scaledPoincare_sq_le`。合わせて約 9,000 行（3.5 節、4(c) の末尾）。
- `Filling.encard_le_of_isIntegral_norm_le`（`New/NumberTheory/Fields/IntegralVectorCounts.lean:19`）と `Filling.isIntMatrix_scaleAt_mul_iff`（`New/Lattice/IntegralMatrixScaling.lean:23`）：名前空間は `Filling` だが、置き場所は基礎で、主張は一般。動かさずに、名前空間を付け替えるのがよい。
- `goodProjTranslate`（`AutomorphicForm/GoodProjection.lean:60`）：上界・下界・ThetaLift も使う。今のままでよい。

### 6(d) 使われていない宣言と、宣言の上で使われていない import

依存のデータで使い手が無い宣言のうち、自動生成（`ctorIdx`、`.elim`、`splitter`）を除いた 31 個：

| ファイル | 宣言 |
|---|---|
| `PoincareSeries/FillingAdmissible.lean:547` | `Data.card_mul_prod_frameMass_le`（冒頭の注釈が「両方を述べる」と挙げる、連言のまとめ） |
| `NearIsometry/SecondMomentNearIsometry.lean:39` | `Data.residueGLMulEquivChosenGL_apply` |
| `BesselFunctions/Periods/PositionGroup.lean:296, 47` | `IsPosition.inducedHom_val`、`mul_initCols` |
| `BesselFunctions/Periods/Positions.lean:491` | `IsStationary.trace_eq_and_phase_eq` |
| `PoincareSeries/BesselFormula.lean:179` | `Fits.besselRealToPi_apply_snd` |
| `PoincareSeries/SeriesPeriod.lean:656` | `Fits.sourceFormCoords_apply` |
| `Terms/Setting/FillingDataAndTerms.lean:472, 576` | `IsBoxPartitionOfUnity.le_one`、`coe_ratToFin` |
| `BesselFunctions/LargeFunction.lean:87` | `IsDiscreteSeriesBessel.exists_eq_besselAverage` |
| `RemainingTerms/Lattices/SiegelLemma.lean:74` | `IsKernelExtension.finrank_eq` |
| `Terms/Cutoffs/CutoffIntegral.lean:281` | `coe_classUnipotentToInf_apply` |
| `RemainingTerms/Count/ColumnLattice.lean:50` | `conjColumnsAtInfinity_apply` |
| `RemainingTerms/Lattices/Discriminants.lean:562` | `exists_colLattice_eq_of_submoduleIndex_ne_zero` |
| `Terms/Cutoffs/ReducedPoints.lean:316` | `exists_eichler_classUnipotent`（冒頭の注釈が主な結果に挙げる） |
| `Terms/Cells/Terms.lean:291` | `norm_sq_middle_part_eq`（冒頭の注釈が主な結果に挙げる） |
| `LocalDensities/FinitePlaces/StandardLevel/FramesStandardLevel.lean:616` | `IntegralPlace.exists_isLatticeData`（冒頭の注釈が挙げる） |
| `LocalDensities/Places/Densities.lean:143–147` | `IsActive.inner_ne_zero`・`.isNear_left`・`.isNear_right`（構造体の欄の写し） |
| `LocalDensities/Places/Correlations.lean:508` | `IsPairingKernel.partialCorrelation_eq_integral_succ` |
| `LocalDensities/RealPlace/RealPlaceGauge.lean:333, 1017` | `complexData_positions`、`complexData_topFloorMeasure`、`fixedKernelFrame_spec`（33 行） |
| `LocalDensities/Places/Lengths.lean:407` | `IsBalanced.dual_spec` |
| `RemainingTerms/OpenCell/SobolevBound.lean:501` | `convolutionWeight_nil` |
| `BesselFunctions/Average.lean:69` | `Shape.besselGraphChart_symm_apply` |
| `Abstract/SieveSystem.lean:249, 317` | `integrable_and_integral_sum_update`、`sum_nonneg_and_lowerSemicontinuousAt`（三つ・二つの結論をまとめた連言。冒頭の注釈が挙げる） |
| `Terms/Setting/BesselLevelStructure.lean:692` | `besselU_dense`（32 行） |
| `Terms/Contributing/Climbing.lean:552` | `mk_subgroup_mul_coset`（private） |

`_apply`・`_spec` の類と欄の写しは、`simp` などの属性で使われている可能性がある（このデータでは見えない）。`SIMPLIFY_B_REPORT.md` の調べ 4 は、閉包の外の宣言を 25 件・208 行と数えている（三つのフォルダについて。印より前）。

宣言の上で使われていない import（PoincareMap の中、`import-use-unused.tsv`）：
- `FramesStandardLevel` → `Terms.Setting.BesselLevelStructure`、`Terms.Setting.FillingDataAndTerms`（**読み合いの原因**）、`FiniteDepth.BesselFiniteDepth`、`Lib.Shimura.HeckeTower.HeckeData`、`New.ThetaFunction.Vacuum.AdelicRepresentatives`。
- `Terms/Cells/Terms` → `BesselFiniteDepth`、`BesselStandardLevel` と Lib・ThetaFunction の 3 本。
- `SecondMoment/BadTypes` → `RemainingTermsSize` と NumberTheory の 2 本。
- `RemainingTerms/Lattices/SiegelLemma` → `FillingDataAndTerms`（ほかの import では届かない宣言が 3）。
- `Links/LinkVectors` → `Data.Data`。
- `Correlations` → `TwoGauges`。
- `PoincareSeries/BesselPeriod` → New・Lib の約 40 本（`AUDIT_A_REPORT.md` は 55 本中 44 本を外せたと報告）。
- `PoincareSeries/FillingAdmissible`・`FillingData`・`PoincareSeries` → 各 30〜45 本。
- `ReductionNearIsometry` → 14 本中 13 本（AUDIT A）。
- 記法・instance・`simp` の集合だけを使う import は、このデータでは見えない。

## 7. D への依存

**読み方：`data_dependence.py` の機械の集計（根なし＝フォルダの全部、と出口を根にしたもの）と、`cluster_tiers.py` の集計。段の分け方は `findings-data-dependence.md` と同じ。**

### 7.1 数

- 根なし：宣言 3,226（定理 2,483）。
- 証明の段：ア 3,119、ウ 28、エ 29、オ 50。イは 0。
- **D も P も取らない宣言は 3,119（96.7%）**。モジュールでは 88 / 95。
- 出口を根にしたもの：根は `isNearIsometry_e₀_comp_scaledPoincare`、`goodPoincare`、`poincareAt`、`integral_mul_poincareAt`、`besselPoint`、`besselForm`、`poincare`、`hasAmplitudeBlocks_scaledPoincare`、`finrank_targetForm_ne_zero`、`targetDim_pos`、`filling_fits`、`sourceFormCoords`、`instIsAdmissibleEFilling`、`stationaryPeriodPoint_spec`。
- 閉包に入るのは 3,105 宣言で、段はア 3,002、ウ 25、エ 29、オ 49。
- 閉包の外の約 120 宣言は、Spanning の主項だけが使うもの（`SieveSystem` の 21、P14 の 27 など）と、使われていない宣言。
- まとまりごとの「D を取る / 全部」：P0 24/24、P1 75/82、P2 8/139。ほかの 14 のまとまりは全部 0。
- 主張の段 → 証明の段（定理）：ウ→エ 13、ウ→オ 9、エ→オ 12。証明が、主張より多くの条件を使っている。

### 7.2 主な宣言の段（主張の台／主張／直接／証明）

| 宣言 | 段 |
|---|---|
| `goodPoincare`、`scaledPoincare` | オ／ウ／ウ／ウ |
| `poincareScale` | ウ／ウ／ウ／ウ |
| `poincareAt` | ウ／ウ／ウ／エ |
| `inner_poincareAt`、`integral_mul_poincareAt` | オ／オ／オ／オ（主張に `D.SourceForm` のレベル $N$ が出るため） |
| `hasAmplitudeBlocks_scaledPoincare` | オ／ウ／エ／オ |
| `isNearIsometry_e₀_comp_scaledPoincare` | オ／エ／エ／オ |
| `bad_types_rare` | オ／エ／エ／オ |
| `finrank_targetForm_ne_zero` | オ／ウ／エ／オ |
| `targetDim_pos` | オ／ウ／ウ／オ |
| `filling_fits` | オ／エ／オ／オ |
| `HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp`、`secondMoment_compl_besselS_le`、`re_coeff_one_sub_sum_tupleIdem_le`、`IsSteep.stationaryPeriodPoint_spec` | **ア／ア／ア／ア** |

条件への門の上位は、`Data.scale_inequalities`（29）と、`HasLogBound` の instance（$k$、$r$、$m$、$\varrho$、$a$、$f$ の大きさ）。

### 7.3 「一般の定理＋ D から仮定を確かめる補題」の形

この形は、ほぼできている。

| 一般の定理（ア） | D から仮定を確かめる所 |
|---|---|
| `HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp`（P9） | `hasAmplitudeBlocks_scaledPoincare`、`bad_types_rare` → `isNearIsometry_e₀_comp_scaledPoincare` |
| `re_coeff_one_sub_sum_tupleIdem_le`（P10。仮定の数 $\varepsilon$、$L$ から $f\varepsilon+e^{-L}$） | `re_coeff_one_sub_goodIdempotentAbove_le` |
| `Fits.petersson_poincare`、`Fits.integral_poincareSeries_eq_period_of_average`（P2） | `filling_fits`、`poincareAt_besselPoint_besselForm` |
| 一般の二次モーメント（P3〜P9 と Spanning の主項。仮定は `[S.IsAdmissible]`） | `instIsAdmissibleEFilling`（`FillingAdmissible.lean:778`）、`D.filling`（:613） |
| `IsSteep.stationaryPeriodPoint_spec`（P12） | `besselAveragePoint_spec`（`FillingData`）、下界の `gridRestrictionPoint_spec` |

まだ分けられそうな所：
- **`Filling` と `IsAdmissible` の欄そのもの**。一般の理論の「仮定」が、$b$ の冪で丸めた数になっている（8.1 の (2)）。「一般の定理（仮定を明示）」の仮定が、すでに丸めてある。
- `SecondMomentNearIsometry` の悪い型（D の素点で述べ直す）。
- `FillingData` の D を取らない 7 宣言。

## 8. 気づいた点（整理の候補）

### 8.1 上位 5

1. **PoincareMap と Spanning の境目を、二次モーメント定理の外側に引き直す**（方針 1・2・3）。
 - 今は、Spanning が PoincareMap の 368 宣言を使い、二次モーメントの証明が二つのフォルダを往復している。
 - 主項（Spanning、D を取らない約 9,000 行）を受け取り、PoincareMap の出口を三つの D 版の定理（ほぼ等長、二次モーメント、目標 ≠ 0）にまとめる。そうすれば、Spanning は `FewTranslates` と定理 B だけになる。
 - 案は 5 節。同時に進む Spanning の調査（主項を B5〜B11 と切っている）と合わせる必要がある。
2. **丸めた数**（7.3、7.3.1）。

 | 場所 | 丸めた形 | 丸める前・出どころ |
 |---|---|---|
 | `Filling` の欄（`FillingDataAndTerms.lean:62–150`） | $b^{10}\le p_i\le b^{11}$、$b^{19}\le M\le b^{23}$、$(200fk\,\mathrm{rd})^{1000}\le b$、$f\le b/1000$、$2^{-\varrho}\le b^{-6}$、$1000(2\varrho+2)^9\le k$、$10^5\le\varrho$、`pow_chain`、`thousand_le_b` など、大きさの欄が約 19 | 一般の理論の大きさの仮定が、全部 $b$ の冪で書かれている。7.3.1 の「構造体の欄の中の定数は欄を引数に」に当たる。D の側で `le_of_hasLogBound` が確かめる（`D.filling` で 20 か所） |
 | `IsAdmissible`（:524） | $\lvert\kappa_v\rvert\le b^{23}$、$N\le b^{60n}$、$b^{11kf}\mathcal{D}_{\mathrm{id}}\le\mathcal{D}_{\mathrm{main}}\le(M/b^6)^{kf}\mathcal{D}_{\mathrm{id}}$、$\#\mathrm{BesselCoord}\le b^{2kf}$、$(N^k/b)^f\le$ 指数、`scaledSiegelConst` $\le(1+b^{-9})\cdots$ の 9 欄 | 同上。`mainSecondMoment_div_identitySecondMoment_mem_Icc`（`FillingAdmissible.lean:726`）で確かめる |
 | `BesselSystem`（`BesselBasic.lean:1092`） | $8r\le b$、$P\ge b^5$ で Schur 評価、切断 $b^{6n+2}$ | 局所の定数 |
 | `isNearIsometry_piTensorElem_comp`（`Moments.lean:1146`） | $5b^{-4}$ | $\sqrt{b^{-12}}=b^{-6}$ を $b^{-4}$ に丸め、$4b^{-4}$ を足す |
 | `re_coeff_one_sub_goodIdempotentAbove_le`（`SecondMomentNearIsometry.lean:132`） | $b^{-8}/2$ | $f\cdot\frac{1+q_2+2r}{p_i}+e^{-9\log b}$。一般形は丸めていない |
 | `secondMoment_compl_besselS_le`（`SquareExpansion.lean:700`） | $b^{-12}\mathcal{D}_{\mathrm{id}}$ | 三つの別の比較（`SIMPLIFY_B_REPORT.md`：切断 $b^{-20}$、異なるリンク、同じリンク $4b^{-30}$） |
 | `sqrt_secondMoment_compl_besselS_le`（:627） | $b^{-15}$ | $b^{-20}$ が二つ（$kf\ge40$） |
 | `sum_secondMoment_le`（`Sp/…/AmplitudeSecondMomentBounds.lean:481`） | $1+6b^{-4}$ | $(1+4b^{-4})/(1-b^{-4})$（private の版） |
 | `isSpread_goodPoincare`（Spanning） | $(8b^2)^{-1}$ | $5b^{-4}$、$6b^{-4}$ |
 | `tailScale` $\tau=b^{kf/4}$、`frameBoxRadius` $b^{37n}$、剰余の領域 $b^{26}$ | 「失ってよい冪」 | `AUDIT_A_REPORT.md` は、$134n=37n+37n+60n$、$270n^2$ を「吸収した数」と書く |

 - 主不等式まで一つの数を運ぶなら、出口の形は「`IsNearIsometry … ε` と $\sum\le(1+\delta)\mathcal{D}_{\mathrm{main}}$ で、$\varepsilon$ と $\delta$ を出どころの分かる量に」したい。
 - ただし `Filling` の欄を引数にするのは**大きい**書き換え（P3〜P9・主項の全証明が $b$ の冪で比べている）。
3. **主題の混ざったファイルを分け、使われていない import を消す**（方針 2、7.6）。
 - 4(d) の 9 か所。`SeriesPeriod`、`SecondMomentNearIsometry`、`FillingData`、`FillingLevel`、二次モーメントの定義、`BesselStandardLevel` など。
 - `FramesStandardLevel` の 2 本を消せば、読み合いが消える。
 - 1,000 行を超えるファイルが 11 ある（`BesselBasic`、`FramesStandardLevel`、`Gains`、`RealPlaceGauge`、`PoincareSeries`、`OneRealPlace`、`SchurOrbit`、`Moments`、`Link`、`Climbing`、`BesselLevelStructure`。AUDIT A）。
4. **一般の理論の置き場所**（方針 3）：
 - `Periods` → 新 `New/DiscreteSeries`（要判断）。
 - `Lattices` と `AdelicMatrices` → `New/Lattice`。
 - `BadTypes` → `New/YoungDiagram`。
 - 有限群・正型の補題 → `Abstract`。
5. **名前と文字**（7.4、7.5）。
 - 使い道・由来の名前：
   - `Filling`（「平行移動が目標を埋める」充填定理のデータ。中身は、ベッセル部分群に沿ったポアンカレ級数のデータ：$N$、$p_0,p_1$、選んだ素点、$\varpi$、レベル、各実素点のベッセル系、大きさの仮定）。
   - `IsAdmissible`（**`New.Period.IsAdmissible`（`Lib/PadicHodge/Crystalline/Basic.lean:95`）と同じ名前**）。
   - `Fits`、`goodPoincare`（中身は $\#\bar G\,e_0\,s\,\mathcal{P}$）、`bad_types_rare`（三つの事実の連言）、`RemainingTerms`・`remainingTerms`、`Climbing`、`Gains`、`IsNear`、`termSize`、`orbitBound`、`ReductionNearIsometry`（中身は `targetDim_pos`）、`SecondMomentNearIsometry`、`FillingAdmissible`、`LargeFunction`、名前空間 `Floors`（塔の階）。
 - 名前空間と中身のずれ：`Data.schurGramSqrt` などは D を取らないのに `Data`。`Filling.encard_le_of_isIntegral_norm_le` は基礎にあるのに `Filling`。
 - 同じ言葉で違う対象：
   - `BesselCoord`（各実素点の表現の基底の添字の組）と `BesselCoordinate`（ハイゼンベルクの階の添字。AUDIT A）。
   - `secondMoment`（$\nu^{-2}$ で割る、実数）と `linkSecondMoment`（割らない、`ℝ≥0∞`）。
   - `mainSecondMoment`・`identitySecondMoment` は「モーメント」ではなく、主項と単位元の寄与の数（$D_X^2/(\deg\cdot\mathrm{mass})$、$\#\bar R_0\cdot D_X$）。
 - 文字：
   - `S` が、充填データ、HS ノルムの源の空間（`Abstract/HilbertSchmidt` の `S →ₗ T`）、ベッセル部分群 `besselS` の三つ。
   - `M` が、レベル $p_0p_1$（`abbrev M`）と、行列・二次モーメント（SIMPLIFY B も指摘）。
   - `p` が、`[p : DiscreteSeries.UnitarySignFrame 𝔰 ε]`（`PoincareSeries.lean:113`）と、頭の列 $p$。
   - `D` が、データと、ベクトルの族（`Sp/MainTerm/EnergyEstimate.lean:674` の `D : ∀ w, S.FrameVector w`）。
   - `ε` が、符号の列と、ほぼ等長の誤差。
   - `t` が、線形形式と、平行移動の集合。

### 8.2 そのほか

- 上界は、写像を `D.poincare`（特定の $(g,t)$）で使う。そのため、閉包が $D$ のベッセル系の構成まで届く（1,150 宣言）。
- 一方、シーソー（`seesaw_identity`）は任意の $(g,t)$ の `poincareAt` で述べてある。
- `ProjectedPoincare*` を任意の $(g,t)$ で述べられれば、上界は写像の定義（数宣言）だけに依存する。これは問い。
- 下界の「目標 ≠ 0」は、ほぼ等長の全体に依存する（3,091 宣言）。
- `AutomorphicForm/GoodFormMultiplicities` の次元公式（Spanning の `targetDim_le_card_mul_besselDegree_mul_mass` が使う）から直接出せるかは、問い。
- `choose` で値を作る定義は、PoincareMap に 2 つだけ。
- `Fits.weylBesselEquiv`（`PoincareSeries.lean:1041`、`exists_weylBesselEquiv` から）。
- `classFixerCutoff`（`FillingDataAndTerms.lean:667`）。
- AUDIT A は前者を `schurGramSqrt` の式で作る案を出している（7.3 の「データを書く」）。
- `GUIDE.md` の PoincareMap の行と主定理の段落は、もう無い宣言を挙げている（`D.normalizedPoincare`、`indexLe_normalizedPoincare`、`integral_forms_long`。候補 115・119 で消えた）。文書の追随の候補。
- `LocalDensities/Places/Lengths.lean` の冒頭に、フォルダの手引き（13 段）と文字の表がある。7.5 の「主題のフォルダの最初のファイルの冒頭に、言葉と文字の表」に近い形で、手本になる。

## 確かでない所

- 第二層より下（残りの項の数え上げ、局所密度、ベッセル系の構成、周期の下界）は、冒頭の注釈と主張しか読んでいない。2.4 節の文献は注釈のままで、中身は確かめていない。2.4 節の「解釈」は調査者の読み。
- 「使われていない宣言」と「使われていない import」は、型と値の依存だけから数えた。`simp`・`grind` の属性、記法、instance だけで使うものは見えない。
- 5 節の配置の案は、依存のデータ（`layout_check.py`）で輪が無いことを確かめただけで、Lean では試していない。特に次の点。
- Spanning の 16 ファイルを受け取ることは、同時に進む Spanning の調査（主項を B5〜B11 と切っている）との調整が要る。
- 悪い型の 5 宣言は、`D.ChosenPlace` で述べ直さないと `YoungDiagram` へ移せない。
- `BorderedDeterminant` を `RemainingTerms` へ移すかは、数えていない。
- 剰余類の基本領域（`FillingDataAndTerms.lean:404–475`）を `Terms/Cutoffs` へ移すかは、推測。
- 新しい第一層のフォルダ（`New/DiscreteSeries`、または一般の充填理論の `New/Filling`）を作るかは、利用者の判断。方針 3（Lib へは移さない）と、今の New の基礎のフォルダの並びから出した案である。
- `Filling` の欄（約 30）を引数にする書き換えは大きく、P3〜P9 と主項の全証明に及ぶ見込み。規模は数えていない。
- 上界が `poincare` の特定の $(g,t)$ を本当に要るかと、下界の「目標 ≠ 0」に短い道があるかは、証明を読んでいない。
- 担当の報告（`SIMPLIFY_B_REPORT.md`、`AUDIT_A_REPORT.md`）の基準は `0e78ef18`・`4458a18f` で、この印より前。数（閉包の外の宣言、import の数）は印で変わりうる。
- 作業用フォルダは、同時に動いていた別のサブエージェント（Spanning）と共用だった。途中で私の集計ファイル（`cd.md`）が上書きされた。本文の数は、上書きの後に作り直したもの（`pmx/cd.md`）から取ったが、ほかに混ざりが無いとは言い切れない。
