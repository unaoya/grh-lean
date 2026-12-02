# テータ持ち上げ（ThetaLift）と保型形式（AutomorphicForm）の構造と配置：出口から

対象：`grh-snapshot/src`（印 snap-20261202-9）の `New/ThetaLift`（55 ファイル、18,205 行、979 宣言）と `New/AutomorphicForm`（36 ファイル、6,307 行、337 宣言）。依存のデータは `study/data/grh-snapshot/decls.*.tsv`（2026-12-02 18:36）。

作ったもの：
- まとまりの表：`study/tools/thetalift-clusters.json`（T1〜T12）、`study/tools/automorphicform-clusters.json`（A1〜A12）。
- 作業用のファイル（リポジトリの外）：`/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/tl/` の中。
  - D への依存：`dd-thetalift.{md,tsv}`、`dd-automorphicform.{md,tsv}`、`*-logbound.tsv`。spec は `dd-*.json`。`--out` を絶対パスにして、`study/data` には書いていない。
  - 配置の案：`layout-tl.json`、`layout-tl-indep*.json`、`split-tl.tsv`。
- Lean のソースは書き換えていない。git の操作もしていない。

文字：$D$ は `Data P`。$\vartheta$ はひねり（`TameChar`）。$X_j,Y_j,W_j,V_j$ は依頼文のとおり。$\bar G$ は `D.chosenGL`、$e_0$ は `D.e₀`。

## 結論（30 行以内）

1. **出口**（宣言の単位）。
   - ThetaLift：外から使われる宣言は 345。下界 193 宣言・2,107 辺、良いひねり 78・1,020、上界 150・525、主不等式 5、BesselPoincare 1。交換・PoincareMap・Spanning は使わない。
   - AutomorphicForm：外から使われる宣言は 142。主に定義（空間・レベル・形式の空間）。
2. **ThetaLift の中身は、ほぼ「一般の理論」と「D への当てはめ」の二層**。
   - D を取る宣言は 319／979（33%）。そのうち 35 は、D を体 `D.E` のためだけに取る。
   - 一般の理論（D なし）：降下の対 `DescentPair E r n`（T1、150 宣言）、一般の鎖と許容結合（T7）、辺の対の評価（T8、245）、核のゲージ（T6）、三角の鎖（T12）、組の持ち上げの一般論 `LValueData`（T3 の 76）。
   - D の層：$W_j\to V_j$ の `singleLift` とラリスの公式（T2）、上の列（T9・T10）、下の列（T11）、組の持ち上げの D 版（`CriticalPair`、T3・T4）。
3. **AutomorphicForm は 62% が D**（209／337）。D なしは小道具と一般の補題（約 100 宣言）。
4. **四種類の持ち上げは、どれも `DescentPair` の例として書かれてはいない**。
   - 組の持ち上げは `LValueData.descentPair`（$W$＝定値の直線）で、補助の持ち上げは `Data.descentPair`（$W_j\to V_j$）で、`DescentPair` に乗っている。
   - 上の列（`liftKernel`）と下の列（`liftY`）は、別の作り（`thetaKernel`・`datumY`）。
5. **ずれの大きい所**：
   - `Chain/`（9）に四つの主題が混ざっている：核のゲージ、上の列の p 進、下の列、線形代数。
   - `Norms/` に三つの主題が混ざっている。
   - `SecondMoment/` は名前と中身が合わない。
   - 混ざったファイルは三つ。
     - `AdjointThetaLift`：一般の `DescentPair.thetaLift` が 32 宣言。
     - `ColumnLiftData`：一般の Seesaw・`IsSplitLevel` が 14 宣言。
     - `RowLiftData`：$W$ の側 15 と $Y$ の側。
6. **証明の骨組み**（2 節）。
   - $\Theta_j^*\Theta_j=c_j c_Q R$ は 3 段。Lib のラリスの公式 `rallis_inner_product_cosetTerm_spec` を、D の対に当てはめている。一般の対の定理にできる。
   - $\|X.\mathrm{pairLift}\|^2=C\cdot\ldots\cdot L^S(k,\mu^{-1})\cdot N(Q)^{n-1}$ は、すでに D なしの一般の定理。
7. **配置の案**（6 節）。`layout_check.py` で確かめた結果は、逆向きの辺 0、分けた後のファイルの輪 0。
   - ThetaLift：直下に出口のファイルを 5 つ、サブディレクトリを 8 つ。
   - AutomorphicForm：直下に 4 つ、サブディレクトリを 5 つ。
   - 宣言を 65 動かす（split の TSV）。
   - 独立の検査で残った違反は 1 本だけ（`thetaKernelY_omega_pointDatumY_eq_smul` が `descentPair.tame_eq_one` を使う）。
8. **基礎へ移す候補**：
   - `Chain/WeightedTriangleChains` → `New/LinearAlgebra`。
   - `HeckeEdges` → `New/Lattice`。
   - `DiagonalWeight` → ThetaLift の核。
   - `FormY`・`ConjFormY`・`isHCParam_paramY` → AutomorphicForm。
   - 持ち上げの指標（`liftChar`・`chainChar`・`liftTamePart`、いま NumberTheory）→ ThetaLift か AutomorphicForm。
9. **丸め**：`exp (x^99 + B)`、`exp (x^60)`、`exp (x^34)`、`exp (x^33)`、`exp (x^30)`、`exp (x^29(1+log G))`、`M^(3fmn²)`、`b⁻⁸`、2 倍の往復、`exp x₁·A·B`。
   **使われていない宣言** 15 前後。**使い道の名前**：`AuxiliaryPair`、`LValueData`、`HeckeValues/`、名前空間 `Seesaw`・`Selmer`・`Exchange`・`Rows`・`Columns`。

## 読んだ範囲

| 対象 | 読み方 |
|---|---|
| `Norms/AdjointThetaLift.lean` :960–1112 | 主張と証明 |
| `HeckeValues/CharacterLiftNorm.lean` 冒頭〜:141、:570–610 | 主張と証明 |
| `PairLifts/AlgebraicPart.lean` :190–240 | 主張と証明 |
| `GoodLifts/ChainGoodLifts.lean` `range_goodLift_le` | 主張と証明 |
| `EdgePairs/AdmissibleEvaluation.lean` `isAdmissibleEval_finEval` | 主張と、証明の前半 |
| `AuxiliaryPair.lean` `DescentPair` の構造体、`CriticalCharacterPairLift.lean` `LValueData` | 定義の全部 |
| 出口の約 50 宣言（`show_decl.py`） | 主張と docstring |
| 91 ファイル全部 | 冒頭の注釈と、宣言の一覧 |
| `code-quality.md` 7 節、`refactor-handoff.md` 候補 119〜124 と返事、`findings-poincaremap-structure.md` 前半 | 全部または該当の節 |

## 1. 出口（Lean の形）

**読み方：主張を読んだ（表の宣言）。使い手の数は機械の集計（`folder_exports.py` と、同じグラフの集計）。**

### 1.1 使い手ごとの数（宣言の数／辺の数）

| 使い手 | ThetaLift | AutomorphicForm |
|---|---:|---:|
| 下界 | 193／2,107 | 53／690 |
| 良いひねり | 78／1,020 | 20／69 |
| 上界 | 150／525 | 約 68／534 |
| 主不等式 | 5／5 | 16／16 |
| BesselPoincare（ポアンカレ写像の D 版） | 1／1 | 25／129 |
| Spanning（移行中） | 0 | 21／57 |
| PoincareMap | 0 | 2／6（`Grading.IsEquivariant.integrable_mul`、`Shape.besselIndexEquiv`。どちらも D なし） |
| 交換 | 0 | 0 |
| ThetaLift | — | 約 100／411 |

ThetaLift のまとまりから外への辺（宣言／辺）：

| まとまり | 使い手 |
|---|---|
| T1 降下の対 | 下界 76/1,594、良いひねり 44/959 |
| T2 補助の持ち上げのノルム | 下界 20/80、良いひねり 5/9 |
| T3 組の持ち上げと L 値 | 下界 39/140、良いひねり 18/31 |
| T4 組の持ち上げの整性・大きさ | 下界 5/6、良いひねり 3/7 |
| T5 定値の核 | 下界 7/17、良いひねり 5/6 |
| T6 核のゲージ | 上界 7/19、下界 2/2 |
| T7 一般の鎖・許容結合 | 上界 24/51、下界 10/18、良いひねり 2/3 |
| T8 辺の対の評価 | 上界 31/92（シーソーだけ） |
| T9 上の列 | 上界 47/246 |
| T10 上の列の p 進 | 上界 12/22 |
| T11 下の列 | 下界 26/226、上界 29/95、主不等式 5/5、良いひねり 1/5 |
| T12 三角の鎖 | 下界 8/24 |

### 1.2 下界・良いひねりへ（ThetaLift）

**降下の対（D なし）**：`structure DescentPair extends LevelPlaces E`（`AuxiliaryPair.lean:172`）。
- 欄：符号 `signs : r → ℤˣ`、空間 $W$、埋め込み `incl : r ↪ n`、番号、列の数 $k^\pm$（`colsPlus`・`colsMinus`）、指標 $\mu$＝`u1Char` とその重さ・tame 部分、`tame_eq_one`、`rank_lt : card r < card n`。
- 使われ方：下界・良いひねりの使い手が最も多い（`toLevelPlaces` 206 辺、構造体 154、`incl` 128 ほか）。

**補助の持ち上げ $W_j\to V_j$（D）**：
- `Data.descentPair ϑ j : DescentPair D.E D.RowIndex (D.RowIndex ⊕ Fin D.t)`（`RowLiftData.lean:72`）。
- `Data.singleLift ϑ j : D.PrincipalForm (D.spaceW j) →ₗ[ℂ] (D.descentPair ϑ j).FormV`（`Norms/AdjointThetaLift.lean:310`）。
- `adjoint_singleLift_comp_eq`（:1091）。$c=$`singleLiftGramConstant j`、$c\ne0$ で、すべての $\vartheta$ について
$$\Theta_{j,\vartheta}^*\Theta_{j,\vartheta}=c\cdot c_Q\cdot R_{\vartheta,j},\qquad c_Q=(\mathrm{Nm}\,Q)^{rt}\prod_{w\in Q}\prod_{i=t+1}^{t+r}(1-q_w^{-i})\ (\texttt{twistFactor}).$$
- `hasSum_inner_rallisOperator`（:870）：$\langle x,Ry\rangle=\sum_\gamma \mathrm{mc}(\gamma)\langle x,\gamma y\rangle$（`cosetTerm`）。
- `singleLift_injective`（:948）。
- `goodLift`：`singleLift` を `GoodForm` に制限したもの。
- `range_goodLift_le`（`ChainGoodLifts.lean:68`）：良い固有形式の持ち上げが部分空間 $N$ に入れば、`goodLift` の像は $N$ に入る。

**組の持ち上げ $U(1)\to U(n)$**：
- D なし：`LValueData E n`（`CriticalCharacterPairLift.lean:48`）、`pairLift := stdClassSum X.chosenLevel X.kernelForm`。
- `LValueData.inner_pairLift_self_eq_L`（`CharacterLiftNorm.lean:581`。D なし）。$n=2k$、$k>1$ とする。
$$\langle\varphi,\varphi\rangle=C\cdot\prod_i(q_{w_i}-1)\cdot\mathrm{hook}(\kappa)\cdot\dim\cdot L^{S}(k,\mu^{-1})\cdot N(Q)^{n-1},\qquad C=\frac{\mathrm{vol}[U(n)]\,\mathrm{vol}[U(1)]}{\mathrm{eulerProd}(k)}\ne0 .$$
- D 版：`CriticalPair.normalizedPairLift`、`algPart`、`integralAlgebraicPart`（$=\#\bar G\cdot n_\nu^2\cdot$`algPart`）。
- `integralAlgPartMultiplier_spec`：$\mathrm{integralAlgebraicPart}(H,\vartheta)=A\cdot L^{\{\text{chosen}\}\cup Q}(z,(\nu\vartheta)^{-1})$。
- `ratio_eq_integralAlgebraicPart_div`（`AlgebraicPart.lean:205`）：$p.\mathrm{ratio}\,\vartheta=\mathrm{iAP}(\vartheta)/\mathrm{iAP}(1)$。
- 整性：`denomBound_smul_normalizedPairLift_mem_integralForm`。
- 大きさ：`exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`。$\exists c$ で $\log|\sigma\|\varphi\|^2|=c+r+\sum_\tau \mathrm{jetSize}$、$-4f\le r$。
- 大きさ：`norm_map_integralAlgebraicPart_le`（$\le\exp(x^{34})$）。

**定値の核（T5）**：`Rows.modKernelScale_spec`、`IsModKernelScale`（結論は $\exp x_1\cdot A\cdot B$）。下界 `CarrierForms` と、良いひねり `Twisting` が使う。

**偽の持ち上げ・点形式（T1、D なし）**：`IsOrthogonalToFalseLifts`、`falseLiftsAt`、`groupAlgAction`、`Rows.pointForm`・`classForm`、`Selmer.DenominatorLe`。

**線形代数（T12）**：`Exchange.weightedChain`、`IsTriangle.exists_inner_weightedChain_eq`（`WeightedTriangleChains.lean:333`）。下界 `ChainDeterminants`・`AuxiliaryForms` が使う。

### 1.3 上界へ（ThetaLift）

**下の列**：
- `liftY ϑ j : D.FormY j →ₗ D.FormY (j+1)`（`RowChain.lean:172`）。
- `lowerChain ϑ : D.PrincipalForm (D.spaceY 0) →ₗ AlgForm (D.Y D.m) …`（:230）。
- `lowerChainAtLevel`（:457）：レベル `lastLevel`、指標 `lastLevelChar`。
- `integral_mul_liftY`（:570）：
$$\int_{[G_{j+1}]}z\cdot\mathrm{liftY}(f)=\int_{[G_j]}\mathrm{transposedLiftY}(z)\cdot f .$$

**上の列（D）**：
- `homX j`、`liftKernel ϑ j`、`Translations`、`translateDatum`。
- `IsChainDatum`（`ColumnLiftData.lean:615`）、`IsWeakChainDatum`（:656）。
- `compositeLift`（:647）、`restrictedChain`、`restrictToY`。
- `IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq`（`ChainDatumExpansion.lean:379`）。

**p 進**：
- `IsWeakChainDatum.gaugeLe_chain`（`Chain/ChainValuation.lean:138`）：核が $p^{r_j}$ だけゲージを上げるなら、鎖は $p^{\sum r_j}$。
- `heckeTransferCoeff_spec`（`HeckeTransfer:456`）。
- `gluedDoubleLiftChainFactor_spec`（`LiftsAtLevelPrime:177`）：$\|\iota_p c\|\le N^{mfb}$ で、ramified な形式では、二重の持ち上げの鎖が $c\cdot$（直接の持ち上げの鎖）$\circ\mathrm{Up}^{\varrho+1}$ に等しい。
- `Kernel.raises`、`omega_mem_raises_of_schurJet_le`（P だけ）。

**大きさ**：`sqrt_weylNormSq_chainCombination_le`（`ChainConjugateNorm:19`）：
$$\sqrt{\cdot}\le\#\textstyle\prod_j\mathrm{Cl}(K_j)\cdot\bigl(\sum_t|\sigma\Psi_t|\bigr)\cdot\prod_j c_j\cdot B .$$
`code-quality.md` 7.3.1 が手本に挙げている形。

**シーソーの局所（T8、D なし）**：
- `DoubleLiftData`、`finEval`。
- `isAdmissibleEval_finEval`（`AdmissibleEvaluation:622`）：平行移動した真空を、許容結合へ送る。
- `integral_theta_tripleWeil_eq_lift_comp`（`CompositeThetaIntegral:70`）。
- `Seesaw.IsAdmissibleCombination` とその閉包性（`AdmissibleTranslateCombinations`）。

**良い射影**：`goodProjTranslate_mem_integralForm`、`normSqAt_goodProjTranslate_le`（$\le\exp(x^{99}+B)$）。

### 1.4 主不等式へ（ThetaLift）

- `Θ ϑ`（`Chain/RowChainLift:28`）＝ `lowerChainAtLevel` を `TargetForm` に制限したもの。
- `targetLattice`（`TargetLattice:45`）。
- `normSqAt_targetLattice`：`D.targetLattice.normSqAt y σ = (D.Θ 1 y).normSqAt σ`。
- `lastResidueLevel`、`lastLevelChar`。

### 1.5 AutomorphicForm の出口

| 種類 | 宣言（場所） | 何か／主張 |
|---|---|---|
| 空間 | `spaceY j`（`Spaces/GradedLiftSpaces:121`）、`spaceW j`（:205、`signedSpace`）、`gradingY`、`lastGrading`、`latticeScale` | $Y_j$・$W_j$ のエルミート空間と、次数付け |
| 形式の空間 | `PrincipalForm V`（`Forms:42`。型 `paramW`、レベル $J_M$）、`GoodForm`（$e_0$ の像）、`TargetForm`（$Y_0$ の良い形式）、`targetDim`、`FormX`・`SourceForm`、`RamifiedSourceForm`、`IntegralSourceForm` | 173・57・38・103・82・29 辺 |
| レベル | `chosenLevel`、`levelPlaces ϑ`（150 辺）、`twistModulus`、`levelY`、`levelX`、`untwistedModulus`（下界だけ） | |
| 次元 | `targetDim_eq_finrank_goodForm_spaceW`、`finrank_principalForm_spaceW`、`le_finrank_ramifiedSourceForm`、`finrank_sourceForm_le_two_mul` | 下の (1)〜(4) |
| ヘッケ | `heckeAlgebra`、`eigenPart`、`iSup_eigenPart_eq_top`、`det_heckeOnGood_eq`、`IsMarked.scaledHeckeOperator`、`isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle` | 下界（行列式）、上界（割り切れ） |
| 類の数 | `card_stdClasses_le_exp`（$\le\exp(x^{30})$）、`card_stdClasses_le_exp_mul_log`（$\le\exp(x^{29}(1+\log G))$） | |
| 短い形式 | `span_isShort_ramifiedSourceForm_eq_top D B (hB : shortSpanningThreshold ≤ B)`、`span_isShort_eq_top`（一般） | 主不等式、上界 |
| ポアンカレ写像 | `poincareAt`、`inner_poincareAt`、`integral_mul_poincareAt`（`BesselPeriod`） | 上界・BesselPoincare |
| 良い射影 | `goodProjTranslate s` | |
| シーソー用 | `Seesaw.coverMultiplicity`・`coverCut_spec`、`Grading.cutIntegral_spec`（`Levels/IntegralAsCosetSum`） | 上界シーソーだけ |

次元の行の主張：
- (1) $\dim\mathrm{Good}(W_j)=d_T$。
- (2) $\dim\mathrm{Prin}(W_m)=\#\bar G\cdot\mathrm{mass}_r\cdot\prod_v d(\lambda_v)$。
- (3) $(1-f/(N-1))\dim\mathcal{A}(X_0)\le\dim\mathcal{A}_{\mathrm{ram}}$。
- (4) $\dim\mathcal{A}(X_0)\le2\dim\mathcal{A}_{\mathrm{ram}}$。

## 2. 証明の骨組み

**読み方：E1〜E3 と E5 は証明を読んだ。E4・E6・E7 は主張と docstring だけ。**

| 出口 | 段 | 下の定理 | 局所／大域 | D |
|---|---|---|---|---|
| **E1** `adjoint_singleLift_comp_eq` | 1 | `hasSum_rallisTerm_inner_singleLift`（:986）。Lib のラリスの公式 `rallis_inner_product_cosetTerm_spec` を `S = spaceW j`、`T = I_{r+t}` に。<br>仮定は三つ：`isSharp_blockDatum`（ブロック・データが $J_M$ に鋭い）、`fitsParams_descentPair.isEdge`、`two_mul_card_rowIndex_lt`（$2r<r+t$） | 大域 | 対 `D.descentPair ϑ j`、$2r<r+t$ |
| | 2 | `singleLiftGramFactor_spec`（:1036）。中身は `gramFactor_div_card`：$\mathrm{gramFactor}/\#\mathrm{mat}=\mathrm{chosenFactor}\cdot c_Q$ | 局所（素点ごとの積） | — |
| | 3 | `hasSum_inner_rallisOperator`（:870）と、和の一意性 | 大域 | — |
| **E2** `inner_pairLift_self_eq_L` | 1 | `pairLift_eq_smul_thetaLiftOfOne`（:197）：定数 1 の持ち上げの倍 | 大域 | なし |
| | 2 | `inner_thetaLift_constForm_self`（:480）：定数 1 のラリスの公式 | 大域 | なし |
| | 3 | `vacuumSum_eq_L_div_eulerProd`、`eulerProd_indicator_placeSign`、`blockMeanSquare_mul_relIndex_mul_prod_eq_pow` | 素点ごとの因子をまとめる | なし |
| E2 の D 版 | 4 | `algPartMultiplier_spec` → `integralAlgPartMultiplier_spec` → `ratio_eq_integralAlgebraicPart_div` | — | `CriticalPair` |
| **E3** `range_goodLift_le` | 1 | `iSup_eigenPart_eq_top`（AutomorphicForm `HeckeEigensystems`）：固有空間が張る | 大域 | D |
| | 2 | $e_0=\sum_c\mathrm{tupleIdem}(c)$、`range_tupleIdem_le`、`singleLift_asAlgebraHom` | 有限群 | D |
| **E4** `expandedChainDatum…_compositeLift_eq` | — | `gluedTensor_eq_sum_translates` → 弱い鎖のデータ（上界 $\exp(\texttt{expandedTranslationLogBound})$）。`IsChainDatum.isWeakChainDatum` | 素点 $N$ の上で貼り合わせを展開 | D |
| **E5** `isAdmissibleEval_finEval` | 1 | `isIntMatrix_latticeLift` | 局所 | なし |
| | 2 | `vacuumProjectionScale_spec`：真空の零項＝$c\cdot\sum$ 隣の格子の代表の平行移動 | 局所 | なし |
| | 3 | `translationAway_spec`、`finEvalVacuumPhase_spec`：値は 0 か 1 の冪根 × 平行移動 | 局所 | なし |
| | 4 | `isAdmissibleCombination_finHeisenbergOp_sum_neighbourCosetRep`（`NeighbourVacuum`） | 局所 | なし |
| **E6** `gaugeLe_chain` | — | `Kernel.raises` の閉包（T6）、`IsJointlyInvariant.sum_chain_mem_nsmul`（T7、一般）。入力は `omega_mem_raises_of_schurJet_le`（P）、`heckeTransferCoeff_spec`、`gluedDoubleLiftChainFactor_spec`（T10） | p 進、素点ごと | D |
| **E7** `integral_mul_liftY`・`normSqAt_targetLattice` | — | 主張だけ読んだ | — | D |

**解釈（調査者の読み。数学的な自信は中くらい）**：
- 下界・良いひねりが使う持ち上げは、どれも「`DescentPair` の持ち上げと、その随伴（正規化された降下）、ノルムはラリスの公式」という一つの枠に乗っている。
- 違いは $W$ だけ：$W_j$（階数 $r$）か、定値の直線か。
- 上界の持ち上げ（上の列 $X_j$、下の列 $Y_j$）は、この枠に乗っていない。シーソー（E5、`integral_mul_liftY`）と p 進のゲージ（E6）のための、別の作り。

## 3. 主題の切れ目

**読み方：機械の集計（`cluster_deps.py`、自作の集計）と、ファイルの冒頭の注釈。**

### 3.1 ThetaLift のまとまり

| まとまり | ファイル | 行 | 宣言 | D | 主題 |
|---|---:|---:|---:|---:|---|
| T1 降下の対 | 7 | 2,170 | 150 | 1 | `DescentPair`、ブロック・データ、核、降下、偽の持ち上げ、点形式（`AuxiliaryPair`、`Norms/VectorKernel`・`LiftPairings`、`Descent/*`、`DescentPairSplitPlaces`） |
| T2 補助の持ち上げのノルム | 4 | 1,331 | 63 | 31 | `singleLift`、ラリス、`goodLift`（`Norms/AdjointThetaLift`、`GoodLifts/*`） |
| T3 組の持ち上げと L 値 | 7 | 2,620 | 123 | 47 | `LValueData`、ノルム＝L 値、中心の作用、ガロア共役（`HeckeValues/` の 6、`PairLifts/AlgebraicPart`） |
| T4 組の持ち上げの整性・大きさ | 4 | 637 | 28 | 28 | jet を使う評価（`AlgebraicPartIntegrality`・`AlgebraicPartJetBounds`・`NormalizedPairLiftExpansion`・`TameCharacterMeasures`） |
| T5 定値の核 | 3 | 428 | 17 | 12 | `modKernelScale`、`DefiniteKernelSize`、`StandardKernelTranslation` |
| T6 核のゲージ | 3 | 382 | 11 | 0 | `Kernel.raises`、`SchurJetGauge`、`KernelConjugateGrowth` |
| T7 一般の鎖・許容結合 | 3 | 1,238 | 68 | 0 | `chain`、`doubleLiftChain`、`IsJointlyInvariant`、`IsAdmissibleCombination`、真空の展開 |
| T8 辺の対の評価 | 6 | 4,049 | 245 | 1 | `EdgePairs/*` |
| T9 上の列 $X_j$ | 6 | 1,553 | 97 | 83 | `ColumnLiftData`、`ChainDatumExpansion`、`TranslationSupport`、`FinalRestriction`、`RamifiedLiftVanishing`、`RankTwistSpaceCharacter` |
| T10 上の列の p 進 | 5 | 1,541 | 61 | 35 | `LiftsAtLevelPrime`、`HeckeTransfer`、`ChainValuation`、`ChainConjugateNorm`、`LiftLawsModuloN`（D なし 24） |
| T11 下の列 $Y_j$ | 6 | 1,856 | 83 | 81 | `RowLiftData`、`RowChain`、`RowChainLift`、`TargetLattice`、`GoodProjectionLifts`、`SecondMoment/ParamWOrdering` |
| T12 三角の鎖 | 1 | 400 | 33 | 0 | 内積空間の線形代数（New を何も import しない） |

まとまりの間の辺（$A\to B$ は「$A$ が $B$ を使う」）：
- T2 → T1（645）、T11（38）。
- T3 → T1（580）、T2（18）、T9（1）。
- T4 → T1（141）、T3（101）、T7（9）、T6（2）。
- T5 → T7（5）。T8 → T7（38）、T9（4）。T9 → T7（43）、T11（4）。
- T10 → T9（110）、T7（18）、T6（3）。T11 → T1（27）、T7（18）。
- 輪は無い。ただし次の三つは、混ざったファイルが原因である。
  - T2 → T11 は `RowLiftData` の $W$ の側を使う。
  - T3 → T2 は `AdjointThetaLift` の一般の `DescentPair.thetaLift` を使う。
  - T8 → T9 と T3 → T9 は `ColumnLiftData` の一般の `Seesaw.doubleLiftGluing`・`pairWeilFinite_scalarFin` を使う。

ThetaLift → AutomorphicForm は一方向（逆は 0）。ThetaLift → JetEstimates は 16 辺（T4・T5・T6。候補 124 の移動は、この印で入っている）。

### 3.2 AutomorphicForm のまとまり

| まとまり | ファイル | 行 | 宣言 | D | 主題 |
|---|---:|---:|---:|---:|---|
| A1 空間 | 2 | 418 | 25 | 24 | `spaceY`、`spaceW`、次数付け |
| A2 選んだ素点・ひねりのレベル | 7 | 650 | 28 | 26 | `chosenLevel`、`levelPlaces`、`twistModulus`、`levelY`、交換用の法 |
| A3 源のレベルと源の形式 | 3 | 194 | 9 | 9 | `levelX`、`FormX`、`SourceForm` |
| A4 レベルの素数 N と Up | 3 | 613 | 26 | 18 | `IsSplitLevel.upOperator`（D なし）、`UpIntegralForm`、余長 |
| A5 分岐した源の形式 | 5 | 1,150 | 70 | 45 | `RamifiedSourceForm`、射影、短い形式 |
| A6 主・良い・目標の形式 | 3 | 357 | 18 | 18 | `PrincipalForm`・`GoodForm`・`TargetForm`、`goodProjTranslate`、重複度 |
| A7 ヘッケ固有系 | 1 | 560 | 46 | 43 | 球ヘッケ環、`eigenPart` |
| A8 ヘッケの辺と単因子 | 3 | 1,088 | 62 | 17 | `HeckeEdges`（D なし 43）、`HeckeEdgeCoordinates`、`MarkedHeckeOperators` |
| A9 類の数 | 3 | 363 | 9 | 3 | |
| A10 ポアンカレ写像の定義 | 2 | 284 | 16 | 6 | `BesselPeriod`、`LevelTrace`（D なし） |
| A11 小道具 | 3 | 159 | 8 | 0 | `GaugeLe` の算術、指数の上限、`diagonalWeight` |
| A12 剰余類の和で積分 | 1 | 471 | 20 | 0 | 名前空間 `Seesaw`。上界シーソーだけが使う |

辺：
- A3 → A2（8）、A1（4）。A4 → A3（32）、A5（7）、A2（2）。A5 → A3（80）、A2（6）。
- A6 → A7（29）、A2（7）、A1（5）。A7 → A6（35）、A2（11）。
- A8 → A3（29）、A5（2）。A10 → A3（12）、A1（11）、A6（6）。
- **A6 ⇄ A7 はモジュールの上では輪ではない**：`HeckeEigensystems` → `Forms`、`GoodFormMultiplicities` → `HeckeEigensystems`。まとまりの切り方による見かけである。

### 3.3 今のサブディレクトリとのずれ、混ざったファイル

| 今の場所 | 中身 |
|---|---|
| TL `Chain/`（9） | T6（`KernelGauge`・`SchurJetGauge`・`KernelConjugateGrowth`）、T10（4）、T11（`RowChainLift`）、T12。四つの主題 |
| TL `Norms/`（5） | T1（`VectorKernel`・`LiftPairings`）、T2（`AdjointThetaLift`）、T5（`DefiniteKernelScale`・`Size`） |
| TL `HeckeValues/`（9） | T3 と T4。名前は下界の使い道（「ヘッケ値」）から |
| TL `PairLifts/`（2） | T3（`AlgebraicPart`）、T5（`StandardKernelTranslation`） |
| TL `SecondMoment/`（1） | `decreasingPosition_paramW`。$W$ の HC パラメータの順序で、二次モーメントとは関係が無い |
| TL 直下の 19 ファイル | T1・T7・T9・T10・T11 が混在 |
| AF `Levels/`（11） | A2・A3・A4・A12。`IntegralAsCosetSum` はレベルの話ではない（積分の一般論） |
| AF 直下の 15 ファイル | A5〜A11 が混在 |

混ざったファイル：
- `Norms/AdjointThetaLift.lean`（1,119 行）：一般の `DescentPair.thetaLift`・`blockMass`・`twistFactor`・`isSharp_blockDatum` など 32 宣言（D なし。T3 も使う）と、D のラリスの部分 25 宣言。
- `ColumnLiftData.lean`（677 行）：一般の `Seesaw.doubleLiftGluing`・`poleRow/Column`・`IsSplitLevel.schrodingerOpAt` など 14 宣言（:67–299）と、上の列の D の部分。
- `RowLiftData.lean`（737 行）：$W_j\to V_j$ の対 `descentPair` と、その HC パラメータの補題 15（:72、:256–521）と、$Y$ の列のデータ（`pointDatumY`、`thetaKernelY`）。
- `RowChain.lean`：一般の `blockNumber`、ブロック行列式の補題、形式の空間の定義 `FormY`・`ConjFormY`、鎖。
- `CharacterLiftNorm`・`AlgebraicPart`・`PairLiftConjugateNorm`：一般の `LValueData` と、D の `CriticalPair`。
- `RamificationProjection.lean`（585 行）：D なし 13（`algFormCentralRep` など）、D 32、次元の出口（`le_finrank_ramifiedSourceForm`、`finrank_sourceForm_le_two_mul`、`f_div_N_sub_one_le`）。
- `EdgePairs/AdmissibleEvaluation`：D の 1 宣言 `Data.flipScale_mul_divStar_ideleA`（上界シーソーだけが使う）。

## 4. ThetaLift と AutomorphicForm の境目、基礎との境目

**読み方：依存の集計と、宣言の主張・docstring。**

### 4.1 こちらへ移す（基礎から、または ThetaLift から AutomorphicForm へ）

| 宣言 | 今 | 移し先の案 | 理由 |
|---|---|---|---|
| `FormY`、`ConjFormY`、`isHCParam_paramY` | TL `RowChain`、`RowLiftData` | AF `Spaces`（`FormX` と並べる） | 形式の空間の定義。上の列 `FinalRestriction` が使うため、いまは上の列 → 下の列の辺ができている |
| `diagonalWeight`、`diagonalWeight_one` | AF `DiagonalWeight` | TL の核（T6） | 使い手は `SchurJetGauge` と上界だけ |
| `lastLevel`、`lastResidueLevel`、`lastLevelChar` | TL `RowChain` | AF `Levels`（推測） | レベルと指標の定義。主不等式・上界も使う |
| `liftChar`、`chainChar`、`liftTamePart`、`untwistedLiftChar`、`LiftIndex` | NumberTheory `Fields/LiftWeightsLevelsAndTwists` | TL か AF（使い手を確かめてから） | 持ち上げの指標の定義。主張は数論でない |
| $X_j$・$V_j$ の空間 | 名前が無い（`stdSpace E (D.X j)`、`stdSpace (RowIndex ⊕ Fin t)`） | AF `Spaces` に名前を付けて並べる | 四種類の空間が一か所で読めるように |
| 添字と符号（`Y`、`signsY`、`paramY`、`RowIndex`、`signsW`、`paramW`、`X`、`InitIndex`） | YoungDiagram `LiftIndicesAndLabels`・`Parameters`、Setting `LiftIndices` | **動かさない**。AF `Spaces` の冒頭に、文字と定義の場所の表を置く | `signsY` は格子 `gridSigns`（下界の $\tilde Y$ と共通）の特殊化。ヤング図形の組合せ論 |

### 4.2 ここにあるが、基礎へ移す候補

| 宣言 | 今 | 移し先の案 | 理由 |
|---|---|---|---|
| `Chain/WeightedTriangleChains`（33） | TL | `New/LinearAlgebra` | New を import しない。名前空間 `Exchange` が `New/Exchange` と重なる |
| `HeckeEdges`（43、558 行） | AF | `New/Lattice`（`ParahoricCosets` の隣） | import は `Lattice.ParahoricCosets` だけ。D なし |
| `LevelTrace`、`IntegralAsCosetSum`、`ShortForms`、`ClassCount` | AF | AF の一般のサブフォルダ（Lib へは移さない） | D なし。import は Lib だけ（`ShortForms` は YoungDiagram 一つ） |
| `ExponentialSupremum` | AF | 上界（唯一の使い手）か `NumberTheory/Size` | 実解析の一補題。TL の使い手は、使われていない宣言 |
| `Selmer.DenominatorLe`・`norm_inner_starProjection_le` | TL `FalseLifts`・`CentralAction` | 良いひねり（候補 121 で既に指摘） | 使い手は良いひねりだけ |
| `DescentPairSplitPlaces`（`frequently_isSplit_notMem_places`） | TL | T1 の一般の形に | D を体 `D.E` のためだけに取る |

### 4.3 迷う所

- `BesselPeriod`（`poincareAt`）は、人の決定（候補 123）で AutomorphicForm にある。D だけの写像の構成で、形式の空間の定義ではない。
- `goodProjTranslate`（AF）と `GoodProjectionLifts`（TL）：射影の定義は AF、持ち上げとの両立は TL で、いまの分け方でよい。
- `UpOperator`（AF、D なし）と `LiftLawsModuloN`（TL、D なし）は、どちらも「$N$ の上の分裂した素点の局所の表現論」。AF の `LevelPrimeSourceForms` が `UpOperator` を使うので、AF に残すのが一方向に合う。

## 5. D への依存

**読み方：機械の集計（`data_dependence.py`）。段の意味は `data-dependence.json` のとおり。**

| まとまり | 宣言 | D | 割合 | 形 |
|---|---:|---:|---:|---|
| T1 | 150 | 1 | 1% | 一般。D は `DescentPairSplitPlaces` の 1 だけ（体だけ） |
| T2 | 63 | 31 | 49% | 一般の `DescentPair.thetaLift`（32）＋ D のラリス。**ラリスの部分は一般の定理になっていない**（Lib の定理を D の対に直接当てる） |
| T3 | 123 | 47 | 38% | **「一般の定理＋D」の形ができている**：`LValueData.inner_pairLift_self_eq_L`（一般）、`CriticalPair.*`（D）。`CentralAction` の 16 は D を体だけに使う |
| T4 | 28 | 28 | 100% | 全部 D。仮定に要るのはレベルの素数・$\bar\pi_M$・大きさ（候補 124 の対象） |
| T5 | 17 | 12 | 71% | `IsModKernelScale L N D d`：D は $M$、$x_1$、`gap` のため |
| T6・T7・T12 | 11・68・33 | 0 | 0% | P だけ（T6 の 8、T7 の 8）か、何も要らない |
| T8 | 245 | 1 | 0% | 一般 |
| T9 | 97 | 83 | 86% | 全部 D の上の列。一般の部分は T7 にある |
| T10 | 61 | 35 | 57% | `LiftLawsModuloN`（24）は一般。ほかは D |
| T11 | 83 | 81 | 98% | 全部 D |
| **ThetaLift 計** | 979 | 319 | 33% | うち 35 は D を体 `D.E` だけに使う |
| A1〜A7 | 222 | 183 | 82% | 定義の層。D から空間・レベル・形式を作る |
| A8 | 62 | 17 | 27% | `HeckeEdges` は一般 |
| A9〜A12 | 53 | 9 | 17% | 一般の補題＋D の丸め（`card_stdClasses_le_exp`） |
| **AutomorphicForm 計** | 337 | 209 | 62% | 体だけは 7 |

使う D の成分（主張の台）：
- 多いのは次の組：体（`towerExp`）と P の $d,q_0$、$m$、$r$、レベルの素数、$\bar\pi_M$、重さ（`weight`・`natX`・`natB`）。T9・T10・T11・A4・A5 は、さらにレベル $N$・$\pi_N$。
- 証明の閉包が使う条件は、主張の段より多い。TL の定理のうち、主張の段がウで証明の段がオのものが 85、エが 19。大きさの条件（`HasLogBound` の類）が入るのは主に T2・T4・T9・T11・A5・A6。

「一般の定理＋D から仮定を確かめる」の形：
- **できている所**：
  - 組の持ち上げの L 値（T3）。
  - 一般の鎖 `IsJointlyInvariant.sum_chain_mem_nsmul`（T7）と、D の鎖のデータ。
  - 核のゲージ（`omega_mem_raises_of_schurJet_le`、P だけ）と `gaugeLe_chain`（D）。
  - 辺の対の評価（T8）。
  - 短い形式 `span_isShort_eq_top`（一般）と、`span_isShort_ramifiedSourceForm_eq_top`（D）。
  - 類の数 `Space.card_stdClasses_le`（一般）と、`card_stdClasses_le_exp`（D、丸め）。
- **できていない所**：
  - ラリスの公式の D 版（E1）。一般の `DescentPair` で、$\mathrm{FitsParams}$ と $2\,\#r<\#n$ を仮定にすれば書けると見る（推測。証明の中の D の使い方は 2 節の表のとおり）。
  - 下の列・上の列の全体（T9・T11）。
  - ヘッケ固有系（A7）。中身は「$M$ の外の球ヘッケ環」で、D は選んだ素点と `paramW` のため。
  - 良い形式の重複度（A6）。
  - 分岐した源の形式（A5）。

## 6. 配置の案

**読み方：依存のデータの上で `layout_check.py --drop-shared-proofs --split` を使って確かめた。Lean では試していない。**

### 6.1 案

```
New/AutomorphicForm/
  Spaces.lean        出口：X_j, Y_j, W_j, V_j と FormX・FormY（TL から）、文字の表
  Forms.lean         出口：PrincipalForm, GoodForm, TargetForm, SourceForm, RamifiedSourceForm
  Dimensions.lean    出口：targetDim_eq_finrank_goodForm_spaceW, finrank_principalForm_spaceW,
                     le_finrank_ramifiedSourceForm（finrank_sourceForm_le_two_mul は候補 123 で消える見込み）
  PoincareMap.lean   出口：besselPeriod, poincareAt（いまの BesselPeriod）
  General/      D なし：LevelTrace, IntegralAsCosetSum, ShortForms, ClassCount, UpOperator, GaugeBounds,
                StandardLevelBlocks（HeckeEdges は Lattice へ、DiagonalWeight は TL へ）
  Spaces/       GradedLiftSpaces, LiftTowerGrading
  Levels/       A2・A3（ChosenLevel, TwistLevels, …, SourceLevel, SourceForms）
  FormSpaces/   A6・A7・ClassNumberBounds・PrincipalLevelDimension
  SourceForms/  A4・A5・A8 の D 部分（RamifiedSourceForms, LevelPrime*, MarkedHeckeOperators, HeckeEdgeCoordinates）
  順：General < Spaces < Levels < {FormSpaces, SourceForms} < 直下の出口

New/ThetaLift/
  SingleLift.lean    出口（下界・良いひねり）：singleLift, adjoint_singleLift_comp_eq, singleLift_injective,
                     goodLift, range_goodLift_le
  PairLift.lean      出口（下界・良いひねり）：pairLift, inner_pairLift_self_eq_L, normalizedPairLift,
                     ratio_eq_integralAlgebraicPart_div, 整性と大きさ
  LowerChain.lean    出口（上界・下界・主不等式）：liftY, lowerChain(AtLevel), integral_mul_liftY, Θ, targetLattice
  UpperChain.lean    出口（上界）：compositeLift, IsChainDatum, 展開, gaugeLe_chain, chainCombination の大きさ,
                     ヘッケの移し, 直接の持ち上げへの書き換え, ramified の消滅
  EdgePairs.lean     出口（上界シーソー）：isAdmissibleEval_finEval, integral_theta_tripleWeil_eq_lift_comp
  Chains/        T7 ＋ ColumnLiftData の一般の 14（D なし）
  Kernels/       T5・T6 ＋ DiagonalWeight（jet を使う）
  DescentPair/   T1 ＋ AdjointThetaLift の一般の 32（D なし）
  EdgePairs/     T8（D なし）
  PairLifts/     T3・T4
  SingleLifts/   T2 の D 部分、RowLiftData の W の側 15、ParamWOrdering
  LowerRow/      T11 の残り
  UpperRow/      T9・T10
  順：Chains < Kernels < DescentPair < EdgePairs < PairLifts < SingleLifts < LowerRow < UpperRow
Chain/WeightedTriangleChains → New/LinearAlgebra
```

### 6.2 確かめたこと

順は「基礎 < LinearAlgebra < JetEstimates < AF の 6 つ < TL の 9 つ < ほか < 上界 < 主」。split の TSV で 65 宣言を動かした：
- `AdjointThetaLift` の D なし 32 → `DescentPair/`。
- `ColumnLiftData` の D なし 14 → `Chains/`。
- `RowLiftData` の $W$ の側 15 と `decreasingPosition_paramW` → `SingleLifts/`。
- `FormY`・`ConjFormY`・`isHCParam_paramY` → AF `Spaces`。

結果：
- **逆向きの辺 0。分けた後のファイルの輪 0。**
- 独立の検査（宣言の単位）：
  - {Kernels}、{DescentPair}、{EdgePairs} は互いに 0。
  - AF の {FormSpaces}・{SourceForms} は 0。
  - {EdgePairs}、{PairLifts＋SingleLifts}、{LowerRow}、{UpperRow} は違反 1 本：`RowLiftData.thetaKernelY_omega_pointDatumY_eq_smul` が `(D.descentPair …).tame_eq_one` を証明で使う。中身は「`liftTamePart` は `levelPlaces` の外で自明」なので、その補題を `liftTamePart` の隣に置けば消える。
- split なしでは逆向きの辺 27。原因は 3.1 の三つの混ざったファイルと、`FormY`。
- 見かけの辺 1（`blockNumber` の match splitter が下界にある）。数えない。

## 7. 丸めた数、使われていない宣言、名前、文字

**読み方：丸めは主張を読み、`-logbound.tsv` で比較の場所を拾った。使われていない宣言は機械の集計（`star_inequality` の閉包の外）。名前は主張と docstring を読んだ範囲。**

### 7.1 丸め（7.3.1）

| 宣言 | 場所 | 丸め |
|---|---|---|
| `normSqAt_goodProjTranslate_le` | `GoodProjectionLifts:212` | $\exp(x^{99}+B)$ ← $\exp(x^{30})\cdot\#\bar G^4$（:250） |
| `IsWeakChainDatum` の既定値、`expandedTranslationLogBound_le`、`isWeakChainDatum_of_exp` | `ColumnLiftData:657`、`ChainDatumExpansion:415, 481` | $\exp(x^{60})$。構造体の欄の定数 |
| `IsChainDatum` | `ColumnLiftData:615` | $M^{3fmn_m^2}$。構造体の欄の定数 |
| `norm_map_integralAlgebraicPart_le` | `AlgebraicPartJetBounds:140` | $\exp(x^{34})$ ← $\log(\exp x^{33}(\exp x^{30}(\exp x^{30}C))^2)$（:155）。候補 124 に既出 |
| `chosenGroupOrder_mul_denomBound_sq_le` | `AlgebraicPartJetBounds:101` | $\exp(x^{33})$ |
| `exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize` | `PairLiftConjugateNorm:277` | 誤差 $\pm4f$ と、隠れた $\exists c$（7.3）。$4f$ が丸めかは確かめていない |
| `IsModKernelScale`・`modKernelScale_spec` | `DefiniteKernelScale`、`DefiniteKernelSize:212` | $\exp x_1\cdot A\cdot B$ ← `M_pow_mul_card_mul_exp_le`（:164、$\le x_1$）、$(M^4)^2$（:109） |
| `card_stdClasses_le_exp`、`card_stdClasses_le_exp_mul_log` | `ClassNumberBounds:95, 68` | $\exp(x^{30})$、$\exp(x^{29}(1+\log G))$。一般形 `Space.card_stdClasses_le` はある |
| `f_div_N_sub_one_le` | `RamificationProjection:557` | $f/(N-1)\le b^{-8}$ |
| `finrank_sourceForm_le_two_mul` | `RamificationProjection:569` | 2 倍の往復（候補 123 の段 4） |
| `shortSpanningThreshold_le_exp_errorUnit` | `RamifiedShortSpanning:120` | `errorUnit`。使い手は主不等式 |
| `gluedDoubleLiftChainFactor_spec` | `LiftsAtLevelPrime:177` | $\|\iota_pc\|\le N^{mfb}$。丸めかは確かめていない |

### 7.2 使われていない宣言（`star_inequality` の閉包の外、使い手 0）

ThetaLift：
- `normSqAt_goodProjTranslate_le_mul_iSup_ofReal`（`GoodProjectionLifts:257`。`ExponentialSupremum` の TL の唯一の使い手）。
- `DescentPair.inner_formV_eq_mul_petersson`（`AuxiliaryPair:705`）、`DescentPair.residueLevelChar_apply`（:246）。
- `DescentPair.normalizedDescent_apply`、`vectorKernelForm_apply`（`VectorKernel:55, 162`）。
- `Kernel.add_mem_conjGrowth`、`smul_mem_conjGrowth`（`KernelConjugateGrowth:29, 46`）。
- `LValueData.isWeightedHomogeneous_schur_at_place`（`CriticalCharacterPairLift:134`）と、その唯一の入力 `aeval_smul_at_place_schur`（:112）。
- `Parameters.mem_raises_predictedDivisibility`（`SchurJetGauge:189`。`_factorialLoss` 版だけが使われる）。
- `Rows.IsPointLift.mem_supportedOn`（`PointForms:28`）。

AutomorphicForm：
- `span_isShort_eq_top_of_errorUnit`、`span_isShort_ramifiedSourceForm_eq_top_of_errorUnit`（`RamifiedShortSpanning:128, 133`）。
- `Columns.latticeGL_apply`（`HeckeEdges:57`）。
- `Space.Form.add_apply`・`smul_apply`（`LevelTrace:51, 53`）。
- `diagonalWeight_nonneg`（`DiagonalWeight:25`）。

どれも `@[simp]` は付いていない（行の前後を見た）。

### 7.3 使い道で付けた名前、主張と合わない名前

- ファイル名：
  - `AuxiliaryPair.lean`：中身は `DescentPair`。
  - `HeckeValues/`：中身は組の持ち上げのノルム。
  - `SecondMoment/ParamWOrdering`、`Norms/`（三主題）。
  - `ExchangeModuli.lean`、`FirstFactorModulus.lean`、`ChosenLevelPlaces.lean`、`RamifiedShortSpanning.lean`、`GoodLifts/`。
- 名前空間：
  - `Seesaw`（一般の許容結合・辺の対・剰余類の和）。
  - `Selmer`（`DenominatorLe`、`frequently_isSplit_notMem_places`）。
  - `Exchange`（三角の鎖。`New/Exchange` と重なる）。
  - `Rows`（定値の核・点形式・単項式のワイル係数）、`Columns`（ヘッケの辺）。
- 宣言：
  - `LValueData`：中身は $U(1)\to U(n)$ の持ち上げのデータ。
  - `DescentPair`：中身は「レベル付きの持ち上げ $W\to I_n$ のデータ」。降下は随伴の向きだけ。名前の付け直しは、問いとして残す。
  - `isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle`：`FrobeniusCycle` は 7.5 の例。
  - `untwistedModulus`、`IsChainDatum`・`IsWeakChainDatum`、`IsTestForm`、`FalseLifts`、`goodLift`、`Θ`（一文字）、`shortSpanningThreshold`、`CriticalCharacterPairLift`、`HeckeTransfer`。
- 同じものの別名・略記の揺れ：
  - `pairLift`・`thetaLiftOfOne`・`normalizedPairLift`（スカラー倍の違い）。
  - `algPart`・`integralAlgebraicPart`・`integralAlgPartMultiplier`（`algPart` と `AlgebraicPart` の揺れ）。
  - `ratio_eq_algPart_div` と `ratio_eq_integralAlgebraicPart_div`。
  - `chain`・`lowerChain`・`doubleLiftChain`・`chainCombination`・`restrictedChain`。

### 7.4 文字の重なり（7.5）

- `D`：`Data P` と `D : DoubleLiftData`（`isAdmissibleEval_finEval`）。
- `p`：素数と、組 `p : D.CriticalPair`（同じ所で `pair` とも書く）。
- `j`：持ち上げの番号と、`j : PadicPlace p`（`denomBound_smul_normalizedPairLift_mem_integralForm`、`goodProjTranslate_mem_integralForm`）。
- `P`：`Parameters` と、素点の集合 `P : Finset (FinPlace E)`（EdgePairs、`UpOperator`、`LiftLawsModuloN`）と、多項式 $P_\xi$。
- `N`：レベルの素数と、部分空間 `N`（`range_goodLift_le`）と、添字の型 `N`（`modKernelScale L N`）。
- `M`：`D.M` と、`hM : D.m = M`（`FinalRestriction`。$m$ のこと）と、加群 `M`（`IsJointlyInvariant`）。
- `Q`：ひねりの素点と、多項式 `Q`（`DefiniteKernelSize`）。

## 確かでない所

- 証明を読んだのは E1・E2・E3 と E5 の前半だけ。E4・E6・E7 と、T8・T9・T10 の中は、主張と冒頭の注釈だけ。
- 「ラリスの部分を一般の `DescentPair` の定理にできる」は推測。証明が D から使うのは、対・$2r<r+t$・`isSharp_blockDatum`・`fitsParams_descentPair` と読んだ。閉包の大きさの条件（証明の段オ）が、どこで入るかは見ていない。
- まとまりの切り方は、主題の判断による。T3 と T4、A6 と A7 の境は、別の切り方もありうる。
- 配置の案の検査は、依存のデータの上だけ。次の点は確かめていない：import の実際の変更、`FormY` などを AF へ移すときの名前空間、`private` の宣言・instance の移動。
- `liftChar` などを NumberTheory から移す件は、使い手を数えていない。
- 丸めの表は網羅していない（`D.x ^`、`errorUnit`、`M ^ (…)`、`4 * D.f` などを grep した範囲と、`-logbound.tsv`）。`gluedDoubleLiftChainFactor_spec` の $N^{mfb}$ と、$\pm4f$ が丸めかどうかは、証明を読んでいない。
- 「使われていない宣言」は `star_inequality` の閉包の外のもの。ほかの主定理（`Statements`）の閉包とは比べていない。
- 上界の `Size`（3）・`Divisibility`（2）・`Seesaw`（2）・`ProjectedPoincareNorm`（1）の宣言も、`star_inequality` の閉包の外にあった。対象の外なので、中は見ていない。
- 移行の途中の形（`Spanning`、`MainInequality.lean` とフォルダ、下界の古い `Chain`）がこの印には残っている。使い手の数はこれを含む。
