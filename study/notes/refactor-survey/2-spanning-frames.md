# Spanning/Frames（22 ファイル、約 16,300 行）のリファクタリング候補

対象：`grh-snapshot/src/New/Spanning/Frames/`。名前空間は `New.Floors`（`FixedLines.lean` だけ `New.Filling`）。
場所は `Spanning/` からの相対パスと行番号で書く。

読み方：22 ファイルすべてについて、証明の本体だけを機械的に落とした写しを作り、定義・構造体・`theorem`・`lemma`・`instance` の docstring と主張を全部読んだ（`lemma` も省かなかった）。証明の本体は、数の出どころを確かめるために 8 か所ほどだけ見た。詳しくは末尾の「読んだ範囲」。

「確かさ」の印：**[読]** = 定義・主張を読んで確かめた。**[証]** = 証明の本体も見て確かめた。**[推]** = 名前・docstring・主張からの推測（証明は見ていない）。

---

## 1. 筋のまとめ

### 1.1 このフォルダが出すもの

群は G = `T.G`（ϱ 個の双曲平面 e_a, e*_a と中央のブロック X₀ ⊕ Az のユニタリ群）、枠は f = (e_0, …, e_(ϱ-1), z)、n = ϱ + 1。対象は「切った Bessel 関数」W（`PlaceData.IsCut`：𝖴 = `besselU` について W(ux) = ψ(σ(u)/M) W(x)、台は 𝖴·K）と、その軌道積分 J(γ) = ∫ W(y) ⊗ W(γ⁻¹y)^* dy。

出口は、素点ごとの **形式の列 𝓘_j(p, q)（j = 0, …, ϱ + 1）が `New.SieveSystem`（`MainTerm/SieveSystem.lean:63`）の公理を満たす**こと。`SieveSystem` が求めるのは次の五つで、Frames の主な定理はこれに一対一で対応する。

| `SieveSystem` の欄 | 中身 | 抽象の定理（Frames） | 実素点 | 有限素点 |
|---|---|---|---|---|
| `integrable_and_integral_update`（ξ = 0） | 𝓘_j は 𝓘_(j+1) を共通の成分 c で積分したもの（降下） | `Gauge.integral_weight_mul_floorForm_succ`、`Gauge.integral_psi_mul_floorForm_succ`（Densities:625, 677） | `IsCutBessel.integrable_and_integral_wave_mul_floorForm_succ`、頂上は `…_wave_mul_inner_normalizedCellIntegral`（RealBandLimits:690, 267） | 頂上は `integral_lastEntryDensity`（TopFloor:586） |
| 同（ξ が単数） | 指標 ψ(ξc) を掛けた積分は ξ について減衰する | `Gauge.formIntegrandL1Norm_sq_le_of_char`（Gains:480） | `IsCutBessel.norm_floorForm_wave_le`（RealBandLimits:660） | `IsLargeLatticeData.enorm_floorForm_le` の (a)（FiniteShells:484） |
| `norm_le_of_isUnit_sub` | 二つの頭の最後の成分が違えば 𝓘_(i+1)(p, q) は小さい | `Gauge.formIntegrandL1Norm_sq_le_of_heads`（Gains:961） | `IsCutBessel.norm_floorForm_heads_le`（RealBandLimits:674） | `enorm_floorForm_le` の (b) |
| `norm_bot_le` | 質量 𝓘_0 の上界 | `PlaceData.floorForm_zero_eq_integral`（Densities:473）、`Gauge.formMajorant_zero_sq_le_of_hasDeepVector`（Gains:439） | `IsCutBessel.norm_floorForm_zero_le`（RealBandLimits:598） | `massIntegral_le_main_add_error`（FiniteShells:696）、群を小さくする得は `IsFillingData.exists_intermediateGroup_places`（FixedLines:871） |
| `posSemidef`、`continuous` | 頂上の形式は連続で半正定値 | （なし） | `continuous_normalizedCellIntegral`、`inner_normalizedCellIntegral_eq_of_last_entry`（RealBandLimits:82, 138） | `continuous_lastEntryDensity`、`sum_lastEntryDensity_nonneg`（TopFloor:638, 740） |

フォルダの外への渡し先（grep で確かめた）：

- 実素点：`cutBesselLocalCorrelation_spec : HasLocalBounds b F deg J`（RealBandLimits:714）が `Bessel/FillingData.lean` へ。`HasLocalBounds`（`Bessel/Basic.lean:943`）は `SieveSystem` に頂上の形の条件を足したもの。
- 有限素点：`enorm_floorForm_le`、`massIntegral_le_main_add_error`、`lintegral_formMajorant_ne_top`、`integral_psi_mul_floorForm_succ`、`integral_lastEntryDensity`、`continuous_lastEntryDensity`、`sum_lastEntryDensity_nonneg`、`exists_intermediateGroup_places`、`floorForm_zero_eq_integral`、`enorm_integral_extendedBesselChar_eq_enorm_mul`、`groupMeasure_boxSet_le` が `MainTerm/FiniteSieveSystem.lean` の `IsFillingData.exists_intermediateGroup_sieveSystem`（:285、結論が `SieveSystem`）へ。
- ほかに `sum_headSumNormSq_le_fiberPairing`、`sum_lastEntryDensity_nonneg_and_eq_inv_mul_lintegral` が `MainTerm/SiegelTopBound.lean` へ、`inv_two_pow_le_groupMeasure` と `massIntegral_le_main_add_error` が `Unfolding/Moments.lean` へ、`exists_isLatticeData` が `MainTerm/FillingLevel.lean` へ。

つまり Frames は「篩の公理の局所的な検証」で、エネルギーの評価（`MainTerm/EnergyEstimate.lean`）には `SieveSystem` を通して渡る。

### 1.2 語の意味（定義から読み取ったもの）

- **階（floor）**：基底の添字の階 `floorOf`（e_a と e*_a が階 a、z が階 ϱ、x_i が階 ϱ + 1）。G^(l) = `floorGroup l` は階 l 未満の基底を固定する部分群。階 l の測度 θ_l = `F.floorMeasure l`（Levels:153）は G^(l) 上にあり、σ ↦ σ⁻¹ f_l で二次曲面の測度に写る。η_l = `heisenbergMeasure l` は階 l の Heisenberg 群の測度。群の測度は 𝖬 = `F.groupMeasure` = (η_(ϱ+1)∗θ_(ϱ+1)) ∗ ⋯ ∗ (η_0∗θ_0)、𝖴∖G の代わりが `F.quotientMeasureFrom 0` = θ_(ϱ+1) ∗ ⋯ ∗ θ_0。**「階 j の形式」`F.floorForm j p q W ω`（Densities:110）の j は、頭 p, q のうち決まっている成分の数**（j = 0 が質量、j = ϱ が軌道積分の内積）で、基底の階とは別の使い方。
- **頭（head）**：単数の列 p : ℕ → Aˣ の最初の j 個。Weyl 元 w_p = `weylElem j p` は e_a ↦ p_a e*_a。`Size.IsHead j p`（Lengths:435）は「p_0⋯p_(l-1) の逆（l ≤ j）が大きさ 1」。
- **尺度（gauge）と長さ**：`Size`（Lengths:116）は環 A の数のフィルター `ofSize i`（実素点では |x| ≤ L^i、有限素点では α^i x が整）。`Gauge`（Correlations:138）は `Size` に定数 Λ = `loss` と、体積・モジュラス・二次曲面・共通ベクトルについての評価を足したもの。**長さそのものではない**（docstring にもそう書いてある）。点 g での長さは `Size.LengthLeAt g i y`（g⁻¹y が大きさ i）、商 Y^(l) での長さは `Size.InducedLengthLe`。実素点では本物の長さ `lengthAt`、`inducedLength`（RealPlaceGauge:1212, 1216）もある。
- **近い（near）**：`F.IsNear j g` ⇔ R^(j) g が箱 K = `F.boxSet` と交わる（Levels:181）。
- **位置（position）**：対 (y, yx) の x。`F.positions` は許される位置、`Γ.positionsOfSize` は (x − 1)/M が大きさ 1 の位置（「位置の球」）。
- **深さ（depth）**：𝔡_a(x, y) = `F.stableProducts a x y` は、Y^(a) の類で x と xy の両方から「近く見える」（`IsStable`）ベクトル ω の ⟨e_a, ω⟩ の集合。`F.depth a x y` = 1 / vol 𝔡_a（Levels:223）。実素点では 𝔡_a は円板で depth = `realDepth` / π（`RealPlaceSizes.depth_eq`、`realDepth` は e_a の双対 ζ についての |ζ|_x² + |ζ|_(xy)² の下限）。有限素点では 𝔡_a = cR は分数イデアルで depth はその指数（`exists_stableProducts_eq_unit_mul_integers`）。重み `F.depthWeight j x y` = ∏_(a<j) depth_a^(-s)、s = `F.volumeExponent`。
- **相関（correlation）**：核 k(g, y) = `frameCorrelation W d g y` = ⟨W g, W(d y)⟩。階 l から上を積分したもの k_l(g, y) = `F.partialCorrelation l k g y` = ∫ k(xg, xy) d(θ_(ϱ+1)∗⋯∗θ_l)(x)（Correlations:67）。核が満たすべき決まりが `IsPairingKernel`。
- **密度（density）**：`F.headDensity j p q` = ∏_(a<j) |p_a q_a|^(d_a/2)（Densities:67）。フォルダの案内の言う「枠の対の局所密度」は `floorForm`。有限素点の頂上には `lastEntryDensity`（TopFloor:568）がある。
- **得（gain）**：位置 x での量 f(x) について **f(x)² ≤ e² · `Γ.weightedSquareProduct j p q W x`** が成り立つとき「得 e を持つ」（Densities:134 の docstring）。`weightedSquareProduct` は二つの枠の二次モーメント `weightedSquareIntegral` の積に定数を掛けたもの。得の出どころは三つ：周波数 (c/|ξ|)^(rank X')（`…_of_char`）、二つの頭（`…_of_heads`、ξ = (1/p_i − 1/q_i)/M）、深いベクトル σ^s（`formMajorant_sq_le_of_hasDeepVector`）。
- **殻（shell）**：`Gauge.IsShell Γ j p q W S height`（Shells:54）。高さ height の位置の集合 S で、(i) 少数（≤ 2·height^(9n)）の位置の球で覆え、(ii) 高さが大きければ各点に深いベクトルがある。実素点では x − 1 の成分の大きさで、有限素点では (x − 1)/g の分母のイデアルの指数で、2 冪ごとに切る。

### 1.3 評価の筋（Lengths 冒頭の案内の段 1〜13 を依存の順に並べ直したもの）

1. （段 1、10）`Lengths`、`TwoGauges`：大きさの算術（和で +1、積で i + j + 1、…）と、「Y^(l) で長さが近ければ Y^(l-1) でも近い」の帰納 `GaugesDifferLe.of_succ`。頭の小行列式から g と w_p⁻¹g の大きさを抑える。
2. （段 2）`Levels`、`Correlations`、`Densities`：測度、相関、形式 `floorForm` とその上界 `formIntegrandL1Norm ≤ formMajorant`、降下。
3. （段 7）`QuadricVolumes`、`QuadricPlancherel`：二次曲面の方程式を正規直交座標のブロックで解き、残りの座標 X'（`F.FreeIndex`）で Plancherel。
4. （段 8、9）`Depth`：深いベクトルは稀（∫ depth^s ≤ Λ^(10⁴n)）、長い座標は深さを強いる（∫ depth^(-s) ≤ |M|^(r+1/2) Λ^(4600n)）。
5. （段 11）`OneFrame`：一つの枠の二次モーメントの、位置の球の上での積分 ≤ n · ∏ `floorConst` · ‖k‖²（`lintegral_weightedSquareIntegral_le`）。そこから「位置の球の上では得が積分後も残る」`headDensity_mul_lintegral_le_mul_pairingNormSq`。
6. （段 12、13）`Gains`：重みで二つの枠を分け（`sq_lintegral_le_mul_lintegral`）、一点での三つの得。
7. （段 3）`Shells`：殻ごとに 5 を使い、遠い殻では深いベクトルの得 τ^s（s は巨大）で高さの冪を払う。`lintegral_le_of_shells`：κ_j ∫ f ≤ V · min(1, e)^r · Λ^(4·10⁸n⁴) · `shellNormalization`。
8. （段 6）実素点：`RealPlaceGauge`（場所のデータと尺度）、`RealShells`（殻の和）、`RealBandLimits`（質量と `HasLocalBounds`）。
9. （段 4、5）有限素点：`StandardLevel`（格子のデータと尺度）、`BesselVector`（切った Bessel 関数 `besselVector`）、`FiberMeasures`・`TopCorrelation`・`TopFloor`（頂上の形式 `lastEntryDensity`）、`FiniteDepth`・`FiniteShells`（殻と減衰と質量）、`FixedLines`（ベクトルを固定する群で質量が小さくなること）。

### 1.4 抽象の公理と二つの具体化の対応

| 抽象 | 実素点（A = ℂ） | 有限素点（A = `LocProd T`） |
|---|---|---|
| `Place A` | `complexPlace`：モジュラス ‖x‖²、ψ = exp(x − x̄)、`kernelBound` = π² | `IntegralPlace`：`kernelBound` = 1、モジュラス = 指数の逆 |
| `PlaceData ι T m` の型 | ι = `{i // i ≠ k₀}`、T = `middleGram 1`、m = 0（RealPlaceGauge:334） | ι = `Fin (k − (6ϱ+13))`、T = `latticeMiddle`、m = `ϱ+1+2ϱ+5`（= 3ϱ+6） |
| `levelUnit` M | 1 | g = 水準 M = p₀p₁ の T 成分 |
| `closePairs` | \|ω₁\|² + \|ω₂\|² < 1 | ω₁ が整で ω₁ ≡ ω₂ mod g（`congruentPairs`） |
| `boxSet` K | 作用素ノルム ≤ ρ | 整なユニタリ群 `unitaryLevel integers 1` |
| `positions` | 全体 | {y⁻¹uy : u ∈ 𝖴} · K(g) |
| `measureH` | U(κ) の Haar 測度の像 | `besselSubgroupMeasure`（H の Haar、K で 1） |
| `topFloorMeasure` | `cellLaw ϱ ∗ measureH` | `IntegralPlace.topFloorMeasure`（`topEichler` の像） |
| `Gauge` | `RealPlaceSizes.gauge`：尺度 L ≥ ρ、`ofSize j` = {\|x\| ≤ L^j}、`loss` = L²、`closePairUnit i` = L^(-(i+2)) | `IsLargeLatticeData.gauge`：尺度 α（整で自己共役な単数）、`ofSize j` = {α^j x ∈ R}、`loss` = 2/\|α\|、`closePairUnit i` = α^(i+1) |
| `Gauge.exists_commonBound` | `RealPlaceSizes.exists_isCommonBound`（:1028） | `IsLargeLatticeData.exists_isCommonBound`（:707） |
| 𝖬 が Haar | `haarRatio`、instance（:596） | instance `isHaarMeasure_groupMeasure`（:1042） |
| 切った Bessel 関数 | `IsCutBessel F …`、`isCut_complexData` | `Z.besselVector`、`isCut_besselVector` |
| depth | `realDepth` / π | イデアルの指数 |
| 頭に合わせた尺度 | `headGaugeRadius`（RealShells:189） | `formMajorantGaugeScale`（FiniteDepth:323） |
| 頭の重み | `headWeight R K` | `finHeadWeight K` |
| 殻 | `dyadicShell 𝔰 i`（RealShells:94） | `F.dyadicShell t`（FiniteShells:191） |
| 正規化 | `formConst`（`haarRatio` と card I） | `Z.massRatio` |
| 頂上の形式 | ⟨Ξ(p), Ξ(q)⟩、Ξ = `normalizedCellIntegral` | `lastEntryDensity π Z p q` |

---

## 2. 構造体と述語の表

「選」= 選ぶもの（データ）、「決」= ほかから決まる量、「条」= 条件。「束」= 連言を一つのフィールドに束ねてある数。

| 構造体（場所） | 引数 | フィールド | 内訳 | 気づいた点 |
|---|---|---|---|---|
| `Size`（Lengths:116） | T | 6 | 選 1（`ofSize`）、条 5、束 3 | `sum_mem_ofSize` は「項が r + 1 個以下の和で大きさが 1 上がる」で、階数 r が法則に入っている。`splitGram_and_inv_mem` で T に結び付く。二つの具体化ではどちらも一つの尺度の元から決まる。 |
| `Size.IsBalanced`（Lengths:405） | g a i ζ | 2 | 条 2、束 1（3 連言の `dual_spec`） | 一つ目は中に ∃（持ち上げ）、二つ目は ζ を引数に取る。 |
| `PlaceData`（Levels:71） | ι T m | 自前 14 ＋ `HyperbolicBasis` の 4 | 選 6（`topFloorMeasure`、`measureH`、`levelUnit`、`closePairs`、`boxSet`、`positions`）、instance 3、条 5、束 4（2・3・3・2 連言） | `positions` には可測性のほかに条件が無く、意味は具体化でしか分からない。`closePairs`・`boxSet`・`positions` は具体化では `levelUnit`（と ρ）から決まる。候補 C8。 |
| `HyperbolicBasis`（Lib、FloorMeasures:526） | ι T m | 4 | 選 1（`basisMatrix`）、条 3 | 対象外。`card_eq` が k、ι、m を結ぶ。 |
| `PlaceData.IsCommonBound`（Levels:248） | S Λ W φ | 4 | 条 4 | `lintegral_le` に `Λ ^ (99 * 𝔰.n * (j + 1))` と `volumeExponent` が直に入っている。候補 C1。 |
| `PlaceData.IsPairingKernel`（Correlations:82） | j k w | 5 | 条 5 | 引数 j を使うのは `conj_eq_self` だけ。引数の名は定義では w、ほかでは d。 |
| `Gauge`（Correlations:138） | F | 自前 17 ＋ `Size` の 6 | 選 2（`loss`、`closePairUnit`）、条 15、束 3、∃ 2 | `pairs_le`（m ≤ 9n）、`one_le_kernelBound`、`two_mul_blockRank_le` は尺度のデータを一つも含まない。`closePairUnit` は証明用のデータ。候補 C7。 |
| `Place.IsBessel`（Densities:75） | W η | 自前 1 ＋ `IsBoundedMeasurable` | 条 | |
| `PlaceData.IsCut`（Densities:82） | W | 自前 1（中に ∃ u） | 条 | |
| `PlaceData.IsActive`（Densities:141） | j p q W x y | 3 | 条 3 | 束ねていない。読みやすい例。 |
| `Gauge.IsShell`（Shells:54） | Γ j p q W S height | 4 | 条 4、束 1（∃ 𝒢 と 3 連言） | `9 * 𝔰.n`、`height ^ 2`、`1200 * 𝔰.n ^ 2`、`400 * 𝔰.n ^ 2` が直に入っている。候補 C2。 |
| `RealPlaceSizes`（RealPlaceGauge:294） | 𝔰 ρ s b | 7 | 条 7（等式 2、不等式 5） | ρ は `rho_eq` で b から、s は `k_eq` で k から決まるのに引数。名は「Sizes」だが `Size` とは無関係。候補 C9。 |
| `IsCutBessel`（RealShells:75） | F rep ρ s b F₀ f | 自前 1 ＋ `IsCutPair` の 8 ＋ `RealPlaceSizes` の 7 | 条 | 引数 7 個のうち ρ、s は決まる量。 |
| `IntegralPlace.IsLatticeData`（StandardLevel:154） | F | 3 | 条 3、束 3（4・5・2 連言） | 二つ目は「`boxSet` = …、`closePairs` = …、`positions` = …」という定義の等式 3 本と測度の事実 2 本の混合。`integral_data` の 4 番目 `star F.levelUnit.1 = F.levelUnit` は `PlaceData.star_levelUnit` と同じ。候補 C8、C10。 |
| `IntegralPlace.IsLargeLatticeData`（StandardLevel:186、class） | F : PlaceData ι T (m+1) | 自前 3 | 条 3、束 2 | `zeta_le_and_le_card` に `1 + 2⁻¹ ^ 𝔰.n`、`m < 9 * 𝔰.n`、`53 * 𝔰.n ≤ card ι`。候補 C11。 |
| `Place`（Lib、QuadricDisintegration:56） | A | データ 5、条 約 10、∃ 2 | | 対象外。`kernelBound` は ∃ の中の評価の定数。 |
| `IntegralPlace`（Lib） | A | 条 7 | | 対象外。 |

フォルダの外：`IsFillingData`（MainTerm/FillingLevel:98、自前 2）、`IsCutPair`（Bessel/Basic:1035、8）、`SieveSystem`（MainTerm/SieveSystem:63、6）。

構造体でない述語（`def … : Prop`）：`IsOrthogonalBelow`、`CongrBelow`、`Size.HasMatrixSize`、`LengthLeAt`、`InducedLengthLe`（∃）、`AgreesModulo`（∃）、`GaugesDifferLe`、`HasShortDual`（∃、4 連言）、`IsHead`（Lengths:199–436）、`PlaceData.IsNear`（∃）、`IsShortFrom`、`IsStable`（∃）（Levels:181–210）、`FloorMassLe`（Correlations:61）、`HasDeepVector`（Densities:151）。

---

## 3. 候補（重要な順）

### A. 数と定数が主張・構造体に直に入っている（F1、F2、F4）

**C1［F1・F4］`99 * 𝔰.n` が構造体の条件に入り、そこから全体に広がっている**
- 場所：Frames/Levels.lean:259 `IsCommonBound.lintegral_le`：`∫⁻ u in S.vecsOfSize j, φ u ^ F.volumeExponent ≤ Λ ^ (99 * 𝔰.n * (j + 1))`。
- 同じ 99n が次に続く：QuadricVolumes:158 `volume_pow_mul_le`（`99 * 𝔰.n * (j + 2)`）、:204 `setLIntegral_orthonormalPart_le`（`(j + 6)`）、:571 `setLIntegral_sectionMeasure_le`（`(j + 7)`）、QuadricPlancherel:119 `floorMassLe_one`（`99 * 𝔰.n * (7 + 6)`）、:135 `fourierSqNormLe_floorQuadricMeasure`（`(i + 6)` と `(j + 6)`）、:205 `correlation_plancherel`（`(j + 12)`）、:354 `parseval_heisenbergMeasure_le`（`100 * 𝔰.n * (i + j + 31)`）、RealPlaceGauge:713 `exists_orthonormal_ker_lintegral_le`（`(ENNReal.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1))`）。
- 出どころ：`volume_pow_mul_le` の主張から、V_b の座標のうち X' と一つのブロックを除いたものの数（≤ 99n 程度）に `volume (ofSize j) ≤ Λ^(j+1)` を掛けたもの **[推]**。(j + 2)→(j + 6)→(j + 7)→(j + 12) の足し算は、基底の変換で +4（`mem_vecsOfSize_of_floorBasis_mulVec`）、軌道の点で +6（`orbitPoint_mem_vecsOfSize`）**[読]**。
- 直し方：「座標の数の上界」に名前を付ける（例 `F.coordCount ≤ 99 * 𝔰.n` を一度だけ示す）。`IsCommonBound` は Λ の冪の指数を引数（j の関数 c·(j + 1) の係数 c）に取り、各補題は「仮定の指数が c なら結論の指数は c + …」の形にする。
- 確かさ：[読]。

**C2［F1・F4］`IsShell` の条件に 9n、高さの 2 乗、1200n²、400n² が直に入っている**
- 場所：Frames/Shells.lean:63–69。`(#𝒢 : ℝ≥0∞) ≤ 2 * height ^ (9 * 𝔰.n)`、`Γ'.loss ≤ Γ.loss * height ^ 2`、`Γ.loss ^ (1200 * 𝔰.n ^ 2) ≤ σ ^ (400 * 𝔰.n ^ 2) * height → F.HasDeepVector j p q W x (σ ^ 2)⁻¹`。
- 出どころ **[読]**：実素点では `loss` = L² なので L^(2400n²) = loss^(1200n²)（RealShells:447 `two_mul_div_pow_le_of_pow_le` の仮定 `L ^ (2400 * n ^ 2) ≤ τ ^ (400 * n ^ 2) * H`）。有限素点では仮定は `Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) ≤ σ ^ (400 * 𝔰.n ^ 2) * J.cardQuot`（FiniteShells:143、FiniteDepth:520）で、990n² ≤ 1200n² に丸めてある。990n² = 「頭の単数の逆が大きさ 10n」（`stableProductUnit_spec`）×「(y − 1)/M が大きさ 99n」（`hasMatrixSize_sub_one_of_stableProducts`）。400n² は σ² ≤ |d_i| を 4n 乗する `selfAdjointCommonMultiple_spec`（`σ ^ (4 * 𝔰.n) ≤ modulus C`）と 99n との積から **[推]**。
- 直し方：`IsShell` に「覆いの数の指数」「遠さの閾値」を引数として持たせる。少なくとも「深さ D の点が出るための高さの閾値」を関数 `deepThreshold Γ σ` として名付ける。
- 確かさ：[読]。

**C3［F1］殻の和の指数が段ごとに積み上がる（Shells.lean）**
- 場所：Frames/Shells.lean:96 `IsShell.setLIntegral_le`（`Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) * height ^ (10 ^ 5 * 𝔰.n ^ 2)`）、:147 `…_formMajorant_le`（仮定 `Γ.loss ^ (2400 * 𝔰.n ^ 2) < height`、`τ ^ (800 * 𝔰.n ^ 2) = height⁻¹`）、:178 `…_le_inv_height`（仮定 `9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ F.volumeExponent`、結論 `Γ.loss ^ (3 * 10 ^ 8 * 𝔰.n ^ 4)`）、:247 `lintegral_le_of_shells`（`Γ.loss ^ (4 * 10 ^ 8 * 𝔰.n ^ 4)`）。
- 出どころ **[証]**：2·10⁶n³ ≥ 1500000n³ + 25000n² + 2（OneFrame:751 の定数に `Γ'.loss ≤ Γ.loss·height²` を入れたもの）、10⁵n² ≥ 50000n² + 9n（覆いの数）、9·10⁷n⁴ = 800n² × 112500n²（112500n² ≥ 1 + 10⁵n² を τ^(800n²) = height⁻¹ で払う）、3·10⁸n⁴ ≥ 29·10⁷n⁴ + 2·10⁶n³、2400n² は閾値（1200n² の 2 倍）、800n² = 400n² の 2 倍。
- 直し方：`IsShell.setLIntegral_le` を「一つの位置の球での定数が C、覆いが N 個なら N·C」の形に、`…_le_inv_height` を「高さの冪 height^a を払うには volumeExponent ≥ a·(閾値の指数) + r」の形にすると、三つの段の関係が主張から読める。
- 確かさ：[証]（Shells:96–238 の証明を読んだ）。

**C4［F1］深さと一つの枠の定数：10⁴n、10⁶n²、10⁶n³、4600n、4900n、25000n²、1500000n³**
- 場所と出どころ：
  - Depth:272 `floorMassLe_depth_pow`：`Γ.loss ^ (10 ^ 4 * 𝔰.n)` ← 99n·13 + 99n·12 **[証]**（:286–295）。OneFrame:265、:291、Gains:245 に同じ値。
  - Depth:323 `lintegral_depth_pow_section_le`：`Γ.loss ^ (10 ^ 6 * (𝔰.n * 𝔰.n))` ← 20n + 3 + 99n(20n + 7) + 99n(20n + 6) **[証]**（:367）。20n は `sectionPoint_mem_vecsOfSize_of_isNear`（QuadricVolumes:541）。
  - Depth:300 `floorsConst := Γ.loss ^ (10 ^ 6 * 𝔰.n ^ 3)` ← 階が n 個以下 × 10⁶n²（docstring と :426、:456）**[証]**。
  - Depth:614 `lintegral_heisenbergMeasure_inv_depth_le`：`Γ.loss ^ (4600 * 𝔰.n)` ← 99n·23 + 99n·22 + 19（17 は `closeBelowLift_spec` の大きさ）**[証]**（:635–639）。
  - Depth:490 `floorConst l := F.floorModulus l * P.kernelBound ^ card F.FreeIndex * Γ.loss ^ (4900 * 𝔰.n)` ← 100n(1 + 17 + 31)（OneFrame:544）**[証]**。4600n（重みの側）と 4900n（Parseval の側）が別の数で、名前は `floorConst` 一つ。
  - OneFrame:751 `headDensity_mul_lintegral_le_mul_pairingNormSq`：`Γ.loss ^ (1500000 * 𝔰.n ^ 3) * Γ'.loss ^ (25000 * 𝔰.n ^ 2) * … * Γ.loss` ← `floorsConst ^ 3` の平方根と、n + 4900nϱ ≤ 25000n²（:809）**[証]**。docstring は「Λ^(1500000 n³ + 1)」。
- 直し方：`floorsConst`、`floorConst` のように名前が付いているものを主張で使う（`10 ^ 6 * (𝔰.n * 𝔰.n)` は「一階ぶんの定数」として名付ける）。10⁴n は「`IsCommonBound` の指数 c に対して c·25」と書ける。
- 確かさ：[証]。

**C5［F1］大きさの番号 5、6、7、11、13、14、17、20n、9n、10n、8ϱ、60n²、99n²、99n、200n²**
- 場所：TwoGauges:69（`9 * 𝔰.n`）、:220（`8 * 𝔰.ϱ`）、:307（`8 * 𝔰.ϱ + 1`）、:329（`10 * 𝔰.n`）、:374（`(4 * (d + 1) + 12) * j + 5`）、:414（`60 * 𝔰.n ^ 2`、`99 * 𝔰.n ^ 2`）；Correlations:399（`IsBalanced g a 5 …`）、:422（`i + 6`）；QuadricPlancherel:58（`vecsOfSize 7`）、:107（`vecsOfSize 11`）；Depth:526（`HasMatrixSize 14`）、:565（`vecsOfSize 17`）、:798（`HasShortDual … 5`）、:818（`GaugesDifferLe … 𝔰.ϱ 9`）、:842 と :920（`99 * 𝔰.n`）、:861（`closePairUnit (8 * 𝔰.ϱ + 7)`）、:876（`10 * 𝔰.n`）；Gains:482（`200 * 𝔰.n ^ 2`）、:598（`2 * s + 6`）；Lengths:583（大きさ 7 の行列式は `8 * j`）、:602（`9 * (j + 1)`）。
- 出どころ：すべての元は `Size.sum_mem_ofSize`（和で +1）。そこから積 i + j + 1、形式 i + j + 3、形式の差 i + j + 6、逆行列 i + 4（Lengths:498–643）**[読]**。`hasMatrixSize_sub_one_of_forall_stableProducts` の 99n は、`GaugesDifferLe.on_whole_space_of_hasShortDual` の t + (4c + 12)·j に t = 9、c = 5、j = ϱ を入れて 9 + 32ϱ、`hasMatrixSize_sub_one` の +4 で 32ϱ + 13 ≤ 99n **[推]**（主張を組み合わせた計算。証明は見ていない）。60n² と 99n² は d = 10n を (4(d + 1) + 12)j + 5 に入れたものの丸め **[推]**。200n² は Gram の成分が 60n² + 6 と 99n² + 6 の積の大きさになること（Gains:516–527）**[証]**。
- 「仮定の誤差がこれなら結論の誤差はこれ」の形にすでになっている良い例：`GaugesDifferLe.of_succ`（t ↦ t + (4c + 12)）、`HasMatrixSize.mul`、`orbitPoint_mem_vecsOfSize`（i ↦ i + 6）、`sub_one_mulVec_eStar_mem_vecsOfSize`（s ↦ 2s + 6）。なっていない例：`floorMassLe_of_chart`（7 固定）、`floorMassLe_one_of_le`（11 固定）、`hasMatrixSize_mul_inv_sub_one`（14）、`closeBelowLift_spec`（17）、`det_mem_ofSize`（7 ↦ 8j のみ）。
- 直し方：固定の番号の補題を、番号を引数に取る形に揃える。「99n」は C1 の 99n（座標の数）と C5 の 99n（位置の大きさ）と `positionBall` の `T ^ (99 * 𝔰.n)`（RealShells:86）で**別の由来の同じ数**なので、少なくとも名前で区別する。
- 確かさ：上の印のとおり。

**C6［F1・F2］実素点の定数：名無しの塊が何度も出る**
- (a) 階の質量の上界 `(π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n)`：RealShells:421 `floorMassLe`、:440 `one_le_massBound`、:522 `formConst_mul_lintegral_le` の仮定。補題の名は `massBound` と呼んでいるのに定義は無い。
- (b) 殻の和の上界 `𝔰.scaledVolumeRatio * L ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) * t ^ (10 ^ 8 * 𝔰.n ^ 4) / t ^ s`：RealShells:526、:590、:646、RealBandLimits:546（L を ρ に、t を b^(6r) に替えた形）。
- (c) 減衰 `𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7) ‖·‖⁻¹` と重み `headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6)`：RealShells:648、:716–718、RealBandLimits:664–666、:678–680、`HasLocalBounds`（Bessel/Basic:943）。同じ式が 4 回。
- (d) 仮定の束 `deg_pos`、`h_coeff`（`∫⁻ ‖quotientPairing W W x‖ₑ ^ 2 ≤ ofReal deg⁻¹ * card I ^ 2`）、`deg_le`（`deg * scaledVolumeRatio ≤ b ^ (4 * 𝔰.r ^ 2)`）、`h_ball`（`T ^ (9 * 𝔰.r ^ 2) * b ^ (99 * 𝔰.r ^ 2)`）、`h_degree`（`4000 * 𝔰.n ≤ f`）：RealBandLimits:489–495、:598–605、:714–721 に 3 回、同じ文字で。
- (e) 位置の球の尺度 `b ^ (6 * 𝔰.r) * ρ ^ (11 * 𝔰.n)`：RealBandLimits:436、:496。`L ^ (11 * 𝔰.n) ≤ T`：RealShells:353、:398。`b ^ (700 * 𝔰.n * 𝔰.r)`：:437、:467。
- (f) `RealPlaceSizes` の数：`6 * 𝔰.n + 2`、`8 * 𝔰.r`、`s + 3 * 𝔰.n + 6`、`10 ^ 9 * 𝔰.n ^ 3`、`𝔰.n ^ 7`、`10 ^ 8`（RealPlaceGauge:296–306）。
- 出どころ **[読]**：k = s + 3n + 6 は、m = 0 のとき `FreeIndex` の数 = (k − 1) − 4 = k − 5、`volumeExponent` = (k − 5) − (3n + 1) = s（`card_freeIndex_complexData`：s + 1 + 3n、`volumeExponent_eq`）。(π/|y|)^(2(k−5)) は (`kernelBound`/`modulus y`)^(card FreeIndex)。ρ^24 は大きさ 11 の体積 `volume (ofSize 11) ≤ Λ^12` = L^24 から **[推]**。b⁻¹^10 は (1 + b⁻¹^12)² + b⁻¹^12 ≤ 1 + b⁻¹^10（RealBandLimits:574）。
- 直し方：(a)(b)(c) に定義を置く（`massBound ρ`、`shellBound`、`localDecay b`）。(d) は「形式次数のデータ」の構造体にする。`HasLocalBounds` と Frames が同じ定義を参照するようにする。
- 確かさ：[読]。

**C11［F1・F4］有限素点の数**
- `IsLargeLatticeData.zeta_le_and_le_card`（StandardLevel:191–194）：`idealZeta P.integers m ^ 𝔰.n ≤ ENNReal.ofReal (1 + 2⁻¹ ^ 𝔰.n)`、`m < 9 * 𝔰.n`、`53 * 𝔰.n ≤ card ι`。`Gauge.pairs_le : m ≤ 9 * 𝔰.n`（Correlations:148）と同じ 9n。
- `PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)`：この型が FixedLines:251、:312、:646、:703、:873 と MainTerm 側に同じ字面で 6 回以上。`𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5` は 3ϱ + 6 を、`IsLargeLatticeData` が要る `m + 1` の形に合わせて書いたもの。6ϱ + 13 = 2(3ϱ + 6) + 1 は `HyperbolicBasis.card_eq`（k + 1 = card ι + 2m + 2）から **[読]**。
- `r + 10 ^ 8 * 𝔰.n ^ 4 ≤ 𝔰.k`、`t + 10 ^ 10 * 𝔰.n ^ 4 ≤ 𝔰.k`、`t + 2 * 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.k`、`10 ^ 10 * 𝔰.n ^ 4 ≤ K`、`Γ.loss ^ (10 ^ 9 * 𝔰.n ^ 4)`、`2 ^ (10 ^ 9 * 𝔰.n ^ 4)`、`4 * E ≤ K`、`α ^ (200 * 𝔰.n ^ 2)`、`min 1 e ^ (t + 12)`、`… ^ 6`（FiniteShells:63、:277、:285、:409、:463–464、:487、:641、:672；FiniteDepth:297、:371）。
- FixedLines：`S.b ^ 10 ≤ w.q`（:80）、`#T ≤ S.b`（:95）、`S.b ^ 9`（:112）、`S.b ^ (6 * 𝔰.k)`（:329、:419、:884）、`S.levelPrime i ^ 𝔰.r - 1`（:276、:326）、`fixedLineExponent 𝔰 := 𝔰.k - 10 ^ 10 * 𝔰.n ^ 4`（:293）、`6 * 𝔰.k ≤ 9 * t`（:299）。
- 出どころ **[読]**：10⁸n⁴ は Shells の `9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ F.volumeExponent` に `volumeExponent` = card FreeIndex − (3n + 1 + m) を入れたもの **[推]**。6 乗は `dampedPower` の `min 1 r ^ 6` と対。b^(6k) は b^9 を t ≈ (2/3)k 乗したもの（`6 * 𝔰.k ≤ 9 * t`）。p^r − 1 は 𝔽_p^r の零でないベクトルの数（`index_comap_vectorFixer`）。
- 直し方：`abbrev Filling.PlaceDataAt S T := PlaceData (Fin …) (S.latticeMiddle (LocProd T)) (3 * 𝔰.ϱ + 6)` のように型に名前を付け、ι の大きさと m を定義に書く。`1 + 2⁻¹ ^ 𝔰.n` などは「K の質量の上界」として名付ける。
- 確かさ：[読]、指数の由来は [推]。

**C12［F2］定数や対象が名無しのまま `∃` で出る**
- 同じものが別々に `∃` される例：
  - 𝔡_a の生成元 c：`exists_stableProducts_eq_unit_mul_integers`（FiniteDepth:86 `∃ c : Aˣ, F.stableProducts a x y = {t | c⁻¹.val * t ∈ integers}`）と `exists_unit_mem_stableProducts`（:154 `∃ c : Aˣ, c.val ∈ integers ∧ c.val ∈ … ∧ volume … ≤ P.modulus c`）と `h_unit : ∀ a, ∃ c : Aˣ, ↑c ∈ F.stableProducts a x y ∧ ↑c⁻¹ ∈ Γ.ofSize 1`（Depth:841、:919）。有限素点の深さ = 1/|c| が主張に現れない。
  - 分母のイデアルの生成元 c：`exists_denominator_ideal`（FiniteShells:79）と `exists_generator_of_mem_idealShell`（:116）、`exists_volume_stableProducts_le` の仮定 `h_den`（FiniteDepth:521）は同じ集合を c なしで言い直している。
  - Haar 測度との比：実素点では `haarRatio` と名付けてあるが、有限素点では `isHaarMeasure_groupMeasure` の証明の中の `∃ d`（StandardLevel:1048）と `exists_massIntegral_pi_eq` の `∃ t : ℝ≥0∞`（FixedLines:727）。
  - 頭に合わせた尺度：`formMajorantGaugeScale`（明示）がある一方で `exists_gauge_isHead`（TopCorrelation:379 `∃ Γ : Gauge F, (∀ᶠ r in nhds p, Γ.IsHead 𝔰.ϱ r) ∧ …`）と `exists_gauge_idealShell_subset`（FiniteShells:165 `∃ Γ'`）は名無し。
  - 階段関数：`stepFunctionExtension`（明示、TopCorrelation:127）がある一方で `exists_step_function_eqOn_fiberPairing`（TopFloor:463）は `∃ Φ` で、`floorForm_top_eq_integral_floorQuadric`（:503）は Φ を仮定で受ける。
  - `exists_intermediateGroup_places`（FixedLines:871）は `∃ Z`。一素点ぶんは `onePlaceVectorFixer` で明示。
- 構造体の中の ∃：`Gauge.exists_blockKernel`、`Gauge.exists_commonBound`、`IsShell.exists_cover`、`IsCut.exists_mul_mem_box`。
- 一つだけの ∃：`exists_isLatticeData`（StandardLevel:494 `∃ F, P.IsLatticeData F ∧ F.levelUnit = g`）— 中身は `topFloorMeasure`、`besselSubgroupMeasure`、`exists_isIntMatrix_hyperbolicBasis` の基底から組むが、基底が ∃ なので F も ∃。`exists_unit_formIntegrandL1Norm_sq_le`（FiniteShells:391 `∃ η w`）、`exists_unit_common_divisor`（:355）、`exists_unit_leadingCoord_iff_mem_integers`（BesselVector:310）、`exists_hasMatrixSize_of_isNear`（Depth:774）、`exists_centre_of_isNear`（OneFrame:423）、`exists_orthonormal_ker_lintegral_le`（RealPlaceGauge:705）ほか。
- 直し方：有限素点に `F.depthUnit a x y`（𝔡_a の生成元）と `F.denominatorUnit x` を定義し、深さ・殻の主張をそれで書く。`haarRatio` を `PlaceData` の一般の定義にして両方の素点で使う。
- 確かさ：[読]。

### B. 構造体の設計（F4）

**C7［F4］`Gauge` に、尺度と無関係な条件と証明用のデータが入っている**
- 場所：Frames/Correlations.lean:138–188。
- 何が起きているか：(i) `pairs_le : m ≤ 9 * 𝔰.n`、`one_le_kernelBound : 1 ≤ P.kernelBound`、`two_mul_blockRank_le : 2 * F.blockRank ≤ card ι` は `ofSize` も `loss` も含まない（`F`、`P`、`m`、`ι` だけの条件）。(ii) `closePairUnit : ℕ → Aˣ` は「大きさ i の二つのベクトルを近い対に縮める単数」という証明の道具で、`closePairUnit_spec` は `F.levelUnit⁻¹.val ∈ ofSize 1 →` という条件付きの連言。使い道は `stableProductUnit := Γ.closePairUnit (8 * 𝔰.ϱ + 7)`（Depth:861）だけ **[推]**（grep はしていない。主張から）。(iii) `exists_blockKernel`、`exists_commonBound` は Λ についての評価の存在。(iv) 二つの具体化（RealPlaceGauge:1121、StandardLevel:760）ではどちらも「尺度の元を一つ選ぶ」だけで、`ofSize j`、`loss`、`closePairUnit` はそこから決まる。
- 直し方：三層に分ける。①場所の前提（m ≤ 9n、ブロックが二つ入る、c ≥ 1）は `PlaceData` 側の述語 `F.IsRoomy` に。②`Size` ＋ `loss` ＋ 体積・モジュラスの評価（尺度そのもの）。③「近い対との相性」（`mem_vecsOfSize_of_mem_closePairs`、`closePairUnit`、`exists_commonBound`）。選ぶもの（尺度の元）と決まるもの（`ofSize`、`loss`）が分かるよう、`Gauge.ofScale` のような作り方を一つ置く。
- 確かさ：[読]。

**C8［F4］`PlaceData` の「選ぶもの」のうち三つは、具体化では等式で決まる**
- 場所：Levels.lean:71–111、StandardLevel.lean:166–171、RealPlaceGauge.lean:334–342。
- 何が起きているか：`closePairs`、`boxSet`、`positions` は `PlaceData` では自由なデータだが、有限素点では `IsLatticeData` の一つのフィールド `volume_le_and_boxSet_closePairs_positions_eq`（5 連言）の中で `F.boxSet = unitaryLevel integers 1 T.splitGram ∧ … ∧ F.closePairs = P.congruentPairs 𝔰 F.levelUnit ∧ F.positions = {y⁻¹ * u * y | …} * F.congruenceSubgroup` と等式で決められ、実素点では ρ から決まる。そのため `boxSet_eq`（StandardLevel:580）、`box_eq`（BesselVector:357）、`closePairs_eq`（StandardLevel:550）のような書き換え補題が要る。抽象の側では `positions` に可測性のほか条件が無く、「位置」の意味は読めない。`topFloorMeasure` も「像が頂上の二次曲面の測度」で決まりに近い。
- また `PlaceData` の条件フィールド 5 つのうち 4 つが連言の束（`topFloorMeasure_mem_and_map_eq`、`measureH_mem_and_invariant_and_le_one`、`isOpen_closePairs_and_zero_mem_and_isCompact_closure`、`isCompact_boxSet_and_measurableSet_positions`）で、すぐ下で一つずつ取り出す補題（:121–146）を書いている。
- 直し方：有限素点では `PlaceData` を「基底・`levelUnit`・二つの測度」から作る関数 `IntegralPlace.latticeData` にし、`boxSet` などは定義どおりになるようにする（`IsLatticeData` の等式が要らなくなる）。束は分ける。
- 確かさ：[読]。

**C9［F4・F6］`RealPlaceSizes`、`IsCutBessel` の引数に、等式で決まる量がある**
- 場所：RealPlaceGauge.lean:294–308、RealShells.lean:75–82。
- 何が起きているか：`RealPlaceSizes 𝔰 ρ s b` の `rho_eq : ρ = b ^ (6 * 𝔰.n + 2)` と `k_eq : 𝔰.k = s + 3 * 𝔰.n + 6` により、ρ と s は b と 𝔰 から決まる。`IsCutBessel F rep ρ s b F₀ f` は引数が 7 個で、うち ρ、s が決まる量。以後の補題はすべて `(hF : IsCutBessel F rep ρ s b F₀ f)` を引き回す。名前の「Sizes」は `Size`（フィルター）と紛れる。中身は「実素点での数の仮定」。
- 直し方：`def boxRadius b 𝔰 := b ^ (6 * 𝔰.n + 2)`、`def realExponent 𝔰 := 𝔰.k - (3 * 𝔰.n + 6)` を置き、構造体は不等式だけにする（`RealPlaceBounds 𝔰 b`）。
- 確かさ：[読]。

**C10［F4］同じ条件が二度：`star levelUnit = levelUnit`**
- 場所：Levels.lean:106 `PlaceData.star_levelUnit : star levelUnit.1 = levelUnit` と StandardLevel.lean:160 `IsLatticeData.integral_data` の 4 番目 `star F.levelUnit.1 = F.levelUnit`。
- 直し方：後者を消す。
- 確かさ：[読]。

**C13［F4］仮定の束が名無しで何度もくり返される（述語にできる）**
- (a) 「R^(j) で左不変、近くない点で 0」：`(hB : (partialUnitriangularGroup j).FixesLeft B ∧ ∀ g : T.G, ¬F.IsNear j g → B g = 0)`。Depth:470、Gains:71、:72、:723、:797–802、結論として OneFrame:111、:137。
- (b) 「x と xy が M を法として近い」：`∃ u ∈ T.besselU, ∃ v ∈ T.besselU, u * x ∈ F.boxSet ∧ v * (x * y) ∈ F.boxSet ∧ Γ.HasMatrixSize 2 (F.levelUnit⁻¹.val • (…))`。Depth:837、:912、結論として FiniteDepth:176。
- (c) TwoGauges の四つ組 `hK`、`hj`、`h_near : ∃ η ∈ R^(j), η * (w_p⁻¹ * g) ∈ K`、`hs_near : s ∈ R^(j) ∧ s * g ∈ K`：:213、:285、:301、:324、:408 の 5 補題。中身は「g と w_p⁻¹g が近い」（`IsNear`）だが、`Size` に箱が無いので K を引数にして書き直してある。
- (d) 有限素点の尺度の束 `{α} {hα} {hα_star} (hΓ : Γ = h.gauge α hα hα_star) (hp_head : Γ.IsHead j p) (hq_head : Γ.IsHead j q) (hg_size : j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1)`：FiniteDepth:515、FiniteShells:137、:207、:275、:391。実素点の `{hL : ρ ≤ L} (hp : (hF.gauge hL).IsHead j p) (hq : …)`：RealShells:351、:396、:467、:517、:584。
- (e) `(hρ : ρ = FloorGroups.floorVolume b ∨ ρ = F.floorQuadricMeasure b)`：C16。
- 直し方：(a) `F.IsNearSupported j B`、(b) `Γ.AreClose x y`、(c) `IsNear` を `Size` と箱の組で言える形に、(d) 「頭 p, q に合った尺度」`Γ.IsAdaptedTo j p q` という構造体（抽象の側に置けば実・有限の両方で使える）。
- 確かさ：[読]。

**C14［F4］`IsBalanced` と `HasShortDual`：同じ三条件を、片方は引数 ζ で、片方は ∃ で**
- 場所：Lengths.lean:405–410（`dual_spec : IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1 ∧ S.LengthLeAt g i ζ`、ζ は構造体の引数）と :429–431（`∃ ζ, IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1 ∧ S.LengthLeAt g i ζ ∧ S.AgreesModulo r g g' a i ζ`）。実素点の `realDepth` の添字の型も同じ二条件（RealPlaceGauge:1223）。
- 直し方：`IsDualOf a ζ := IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1` を一つ定義し、三か所で使う。ζ を引数にするか ∃ にするかも揃える。
- 確かさ：[読]。

### C. 場合分けが真偽値・`if`・`Option`・選言で書かれている（F3）

**C15［F3］「重みと周波数の二つの型」が選言で二度書かれている**
- 場所：FiniteShells.lean:397–399（`exists_unit_formIntegrandL1Norm_sq_le`）と :488–492（`enorm_floorForm_le`）。`(ω = fun x ↦ P.ψ (ξ * (T.frameGram x.val.val).diag ⟨j, _⟩)) ∨ ∃ i : ℕ, j = i + 1 ∧ ω = 1 ∧ ξ.val = F.levelUnit⁻¹.val * ((p i)⁻¹.val - (q i)⁻¹.val)`。注釈で「free head」「summed head」と呼んでいる。
- 実素点では同じ二つが別々の定理（`norm_floorForm_wave_le`、`norm_floorForm_heads_le`）で、抽象でも別々（`…_of_char`、`…_of_heads`）。
- 直し方：`inductive GainSource | frequency (ξ) | heads (i)` のような型か、有限素点でも二つの定理に分ける。`SieveSystem` の二つの欄にそのまま対応する。
- 確かさ：[読]。

**C16［F3・F7］測度が「階全体の体積か、二次曲面の測度か」を測度の等式で判定している**
- 場所：QuadricVolumes.lean:104–111 `floorModelMeasure`：`if ρ = FloorGroups.floorVolume b then volume else quadricMeasure …`（`Classical.propDecidable` で測度の等しさを判定）。仮定 `(hρ : ρ = FloorGroups.floorVolume b ∨ ρ = F.floorQuadricMeasure b)` が :120、:200、QuadricPlancherel:133、:201 の 4 補題に。`floorModelMeasure` は引数 `_F` を使わない。
- 直し方：`inductive FloorTarget | whole | quadric` を引数にし、測度は `F.targetMeasure b t` で決める。
- 確かさ：[読]。

**C17［F3］自然数 `ε` と `hε : ε ≤ 1` で真偽値を表している**
- 場所：QuadricPlancherel.lean:259（`{ε : ℕ}`、`P.heisenbergElem a t ^ ε * x`）、:311（`(hε : ε ≤ 1)`、`((if a < j then (p a / q a).val else 1) - ε)`）、:339（`(ε : ℕ)`）。「第一の点も Heisenberg 元で動かすか」を冪の指数 0/1 で書いている。
- 直し方：二つの場合（n^0 = 1 と n）を別の補題にするか、`Bool` と `cond`。少なくとも docstring に「ε は 0 か 1」と書く。
- 確かさ：[読]。

**C18［F3］`if` の連鎖で階の種類を選んでいる**
- `floorMeasure`（Levels:153–157）：`if l < 𝔰.ϱ then weylLaw l ∗ₘ heisenbergMeasure l else if l = 𝔰.ϱ then F.topFloorMeasure else if l = 𝔰.n then F.measureH else dirac 1`。階の種類（双曲・頂上・H・範囲外）が四つ。
- `weightedSquareSum`（Correlations:118–123）：`if j < 𝔰.n then … else 0`。`Gauge.climbConst`（OneFrame:391）：`if l < 𝔰.ϱ then Γ.floorConst l else 1`。`cutBesselLocalCorrelation`（RealBandLimits:709–711）：`if i ≤ 𝔰.ϱ then hF.formConst * … else ⟪Ξ p, Ξ q⟫`（有限素点側は `FiniteSieveSystem` の中に同じ形）。`coe_weylRatio`（Lengths:148–154）と `simpleRootSum_weylRatio_conj`（QuadricPlancherel:293）の `if a < j then … else 1`。
- 直し方：階の種類を `inductive FloorKind`（または `Fin (𝔰.ϱ + 2)` 上の場合分け関数）にし、範囲外の `dirac 1` をなくす。
- 確かさ：[読]。

**C19［F3］条件つきの仮定 `e < 1 →`、`σ < 1 →`、`j ≠ 0 →`、`1 < t →`**
- 場所：Shells:252（`h_gain : e < 1 → ∀ x ∈ F.positions, …`、結論は `min 1 e ^ r`）、Gains:420（`h_deep : σ < 1 → F.HasDeepVector …`）、Depth:910–911（`hM : j ≠ 0 → …`、`hS : j ≠ 0 → …`）、FiniteDepth:369、:519、FiniteShells:141、:211、:280、:282、:395、RealShells:521（`1 < t →`）。
- 何が起きているか：「得が無い場合」と「頭が空の場合」を一つの主張にまとめるための条件。`formMajorant_sq_le_of_floorMassLe`（得なし）、`…_of_hasDeepVector`（得あり）、`formMajorant_sq_le`（`σ < 1 →` でまとめたもの）、`formMajorant_zero_sq_le_of_hasDeepVector`（頭なし）の四つが並ぶ（Gains:344、:374、:417、:439）。
- 直し方：得を `min 1 e` で表す量にして場合分けを消すか、「頭なし（j = 0）」を別の系として立てる。
- 確かさ：[読]。

**C20［F3］`Option` と `o.elim`（FixedLines）**
- 場所：FixedLines.lean:389–394 `onePlaceVectorFixer (Sg) (o : Option Sg) (d)`：`o.elim (unitaryLevel …) (fun w ↦ …)`、:419 `o.elim 1 (fun _ : Sg ↦ ENNReal.ofReal (S.b ^ (6 * 𝔰.k)))`、:822 `selectedPlaceIndex?`、:845 `conjugatePlaceBlock?`（`Option.or`）。
- 何が起きているか：素点 T を「選んだ素点 w とその共役」のブロックと「残り」に分けるのに `Option Sg` を添字に使い、`none` が「残り（得なし、群は K 全体）」。
- 直し方：`inductive PlaceBlock (Sg) | chosen (w : Sg) | rest`。得は `PlaceBlock.gain`。
- 確かさ：[読]。

### D. 定義が証明の都合で決まっている（F7）

**C21［F7］`∑ᶠ`（有限和）で「一つしかない値」を取り出している定義が三つ**
- `IntegralPlace.extendedBesselChar`（BesselVector:64–66）：`∑ᶠ z' ∈ {t : ℂ | ∃ u ∈ T.besselU, u⁻¹ * z ∈ unitaryLevel integers g T.splitGram ∧ P.ψ (g⁻¹.val * simpleRootSum u) = t}, z'`。数学では「z = uk のとき ψ(σ(u)/g)、それ以外 0」。
- `PlaceData.fiberPairing`（TopFloor:67–70）：`∑ᶠ z ∈ pair '' {l ∈ T.floorGroup 𝔰.ϱ | orbitPoint 𝔰.top l = e}, z`。数学では「e = l⁻¹z の l について ∫_H ⟨…⟩ dk、軌道の外で 0」。
- `stepFunctionExtension`（TopCorrelation:127–129）：`∑ᶠ z ∈ φ '' {y | φ y ≠ 0 ∧ u⁻¹ • (x - y) ∈ intVectors P.integers n}, z`。
- docstring に「Rewritten as a sum over the distinct phase values」「the rewritten pairing」とあり、これは存在の選択を避けるための書き方。定義だけからは意味が読めない。
- 直し方：商の上の関数として定義する（`Quotient.lift`、または `if h : ∃ … then f (choose h) else 0` と一意性の補題）。数学の読み手には後者の方が意味が近い。
- 確かさ：[読]。

**C22［F7］「Rewritten from `exists_…`」で作られた定義と `_spec` の対：定義の docstring に定理が書いてあり、`_spec` の docstring は元の名前を指すだけ**
- 数えた `_spec`（と同類）：`indexOfLowLevel_spec`（Lengths:219）、`IsBalanced.dual_spec`（:410、フィールド）、`Gauge.closePairUnit_spec`（Correlations:167、フィールド）、`blockIndices_spec`（QuadricVolumes:95）、`floorModelMeasure_spec`（:119）、`heisenbergSectionCoefficient_spec`（:431）、`closeBelowLift_spec`（Depth:559）、`stableProductUnit_spec`（:871）、`cutSquareQuotientMeasure_spec`（OneFrame:589）、`fixedFrameMatrix_spec`（RealPlaceGauge:948）、`headGaugeRadius_spec`（RealShells:209）、`realDepthIndex_spec`（:339）、`cutBesselLocalCorrelation_spec`（RealBandLimits:714）、`lastIsotropicDual_spec`、`unimodular_spec`（StandardLevel:174、:199、フィールド）、`besselSubgroupMeasure_spec`（:221）、`topFloorMeasure_spec`（:430）、`congruenceCoset_spec`（BesselVector:287）、`stepFunctionExtension_spec`（TopCorrelation:138）、`scaledOrbitalSupport_spec`（:469）、`fiberPairingSupport_spec`（TopFloor:347）、`orbitPointSection_spec`（:390）、`minorScalingUnit_spec`（FiniteDepth:256）、`formMajorantGaugeScale_spec`（:361）、`selfAdjointCommonMultiple_spec`（:475）、`onePlaceVectorFixer_spec`（FixedLines:406）、`selectedPlaceIndex?_spec`、`conjugatePlaceBlock?_spec`（:831、:851）、`fixedLineExponent_bounds`（:297）。計 29。
- 特に読みにくいもの：
  - `closeBelowLift a n ν := ((n⁻¹ * ν⁻¹ * n⁻¹⁻¹ * n⁻¹).val.val - 1) *ᵥ Pi.single (eStar a) 1`（Depth:549）。`n⁻¹⁻¹` が残っていて、整理すれば (n⁻¹ν⁻¹ − 1)e*_a。
  - `heisenbergSectionCoefficient`（QuadricVolumes:423–428）：`((β : A) - element * star (-ω) ⬝ᵥ T.splitGram *ᵥ (-ω)) * 1 - star (-ω) ⬝ᵥ T.splitGram *ᵥ Pi.single (eStar a) 1`。`* 1` と `-ω` が二度。証明の項をそのまま定義にしたもの。
  - `stableProductUnit Γ := Γ.closePairUnit (8 * 𝔰.ϱ + 7)`（Depth:861）：x、y、a によらない一つの単数が、条件のもとですべての 𝔡_a に入る、という主張になっている。
  - `fiberPairingSupport Z p := scaledOrbitalSupport Z p ∩ T.floorGroup 𝔰.ϱ`（TopFloor:339）：q を見ない。`scaledOrbitalSupport` は台の閉包で、コンパクト性は `_spec` で示す。
  - `PlaceData.unimodularMeasure _F := (haar (G := T.G)).inv`（StandardLevel:180）と `unimodular_spec`：「群がユニモジュラ」を「Haar 測度の逆像が Haar で右不変」と言い換えたもの。
  - `haarRatio`（RealPlaceGauge:371–373）：半径 2 の球での二つの測度の比として定義（「Rewritten as the ratio of the two measures on the fixed radius-two matrix ball」）。数学では「𝖬 = c·dy となる c」。
  - `firstBlockIndex`、`secondBlockIndex`（QuadricVolumes:87–92）：docstring は存在定理の文のままで、「`blockIndices`」という無い定義を指す。
  - 定義の docstring が定理の文になっているもの：`besselSubgroupMeasure`（「There is an s-finite measure …」）、`IntegralPlace.topFloorMeasure`、`fixedFrameMatrix`、`cutBesselLocalCorrelation`、`minorScalingUnit`、`selfAdjointCommonMultiple`、`congruenceCoset`。対する `_spec` は「Specification of the expression from `exists_…`」の一行だけで、その `exists_…` はもう無い。
- 直し方：定義の docstring は「何であるか」を一文で（例：`minorScalingUnit j r` = 先頭の積 r_0⋯r_(l-1)（l ≤ j）すべての積）。性質は `_spec` を連言でなく名前の付いた補題に分ける。整理できる式は整理する。
- 確かさ：[読]。

**C23［F7］「最小の添字」「最小の 2 冪」による定義**
- `realDepthIndices`、`realDepthIndex`（RealShells:328–335）：条件を満たす添字の `Finset` と、その `min'`。使うのは存在だけ（`realDepthIndices_nonempty`、`hasDeepVector_of_notMem`）。
- `dyadicShell 𝔰 i`（RealShells:94–95）：`IsLeast {l : ℕ | ∀ a c, ‖(x.val.val - 1) a c‖ ≤ 2 ^ l} i`、別に `dyadicShellIndex x := Nat.clog 2 (univ.sup …⌈‖…‖⌉₊)`（:99）。有限素点は `Nat.clog 2 J.cardQuot = t`（FiniteShells:192）。
- 直し方：実素点に「x の高さ」`positionHeight x := max 成分 |（x − 1)_ac|`、有限素点に「分母の指数」を定義し、殻は両方とも `{x | clog 2 (height x) = i}` の一つの定義にする。`realDepthIndex` は消して `∃` に戻す（最小である必要が無い）。
- 確かさ：[読]。

**C24［F7］`cutSquare`：指示関数を `∞ * m` と `⊓` で書いている**
- 場所：OneFrame.lean:379–387。`closeMass l g y := ∫⁻ ν, Γ.positionsOfSize.indicator 1 (g⁻¹ * (ν * y)) ∂ascConv heisenbergMeasure l`、`cutSquare k l g y := (∞ * Γ.closeMass l g y) ⊓ ‖F.partialCorrelation (l + 1) k g y‖ₑ ^ 2`。docstring が「∞ * m は m = 0 なら 0、そうでなければ ∞ なので…」「集合 `closeBelow` の指示関数の代わり（対について可測だから）」と説明している。
- 直し方：`{(g, y) | 0 < closeMass l g y}` の指示関数として書き、可測性は補題にする。`closeBelow`（Depth:518）との関係（`closeMass > 0 → y ∈ closeBelow`）も補題にする。
- 確かさ：[読]。

**C25［F7］`Place.normFiberMeasure` が `Classical.epsilon`**
- 場所：FiberMeasures.lean:86–88。「分解があればそれ、無ければ任意の族」。有限素点・階数 2 以上で存在する（:233）。
- 直し方：`flatChart` による明示の式（`normFiberMeasure_eq_map_flatChart`、:258）を定義にする。
- 確かさ：[読]。

**C26［F7］使わない引数 `_F`、`_` でドット記法だけを得ている定義**
- `PlaceData.blockRank (_ : PlaceData ι T m) : ℕ := 2 * m + 2`（Levels:185）、`PlaceData.headDensity (_ : PlaceData ι T m)`（Densities:67）、`floorModelMeasure … (_F : PlaceData ι T m)`（QuadricVolumes:104）、`PlaceData.lastIsotropicDual (_F)`（StandardLevel:146）、`PlaceData.unimodularMeasure (_F)`（:180）。
- 何が起きているか：`F.headDensity j p q` と書けるが、F には依らない（`Place` と形だけで決まる）。読む人は F のどのデータを使うのか探すことになる。
- 直し方：`Place.headDensity`、`Shape.blockRank m` のように、実際に依るものの名前空間へ。
- 確かさ：[読]。

### E. 同じものが二度（F5）

**C27［F5］実素点と有限素点で同じ形が二度書かれているもの**
- 殻：`dyadicShell`（RealShells:94）と `PlaceData.dyadicShell`（FiniteShells:191）、`isShell_dyadicShell`（RealShells:467 と FiniteShells:207）。
- 遠ければ深い：`hasDeepVector_of_notMem`（RealShells:396）と `hasDeepVector_of_mem_idealShell`（FiniteShells:137）。
- 殻の和：`formConst_mul_lintegral_le`（RealShells:517）と `lintegral_shells_le`（FiniteShells:275）。どちらも `Gauge.lintegral_le_of_shells` に、殻・階の質量 V・正規化を入れたもの。
- 絶対収束：`lintegral_formMajorant_ne_top`（RealShells:621 と FiniteShells:328、同名）。
- 頭に合わせた尺度：`headGaugeRadius_spec`（RealShells:209：`IsHead j p ∧ IsHead j q ∧ L ^ K ≤ ρ ^ K * (headWeight … * headWeight …)`）と `formMajorantGaugeScale_spec`（FiniteDepth:361：`IsHead j p ∧ IsHead j q ∧ … ∧ Γ.loss ^ E ≤ (2 / modulus g) ^ K * (finHeadWeight … * finHeadWeight …)`）。
- 台：`formMajorant_eq_zero_of_lt`（RealShells:280、先頭の積が ρ^(9n) を超えたら 0）と `prod_mem_of_formMajorant_ne_zero`（FiniteDepth:205、0 でなければ先頭の積が整）。どちらも抽象の `leadingMinor_mem_ofSize_of_isNear`（9n）の言い換え **[推]**。
- 共通ベクトル：`exists_isCommonBound`（RealPlaceGauge:1028、StandardLevel:707）。
- Haar：`haarRatio_ne_zero_and_groupMeasure_eq_smul`（RealPlaceGauge:573）と `isHaarMeasure_groupMeasure`（StandardLevel:1042）。
- 頂上の降下：`descent_last_entry_of_norm_le_one`（RealBandLimits:189）と `integral_lastEntryDensity`（TopFloor:586）。抽象の `integrable_and_integral_succ_eq_mul_floorForm`（Densities:499）は b : Fin 𝔰.n を取るので頂上も含むが、頂上の形式（Ξ と `lastEntryDensity`）の定義が素点ごとに別。
- 重み：`headWeight`（MainTerm/SieveSystem:45、ℝ、`if ‖δ‖ ≤ R then … else 0`）と `finHeadWeight`（Unfolding/BesselLevelStructure:358）。
- 直し方：抽象の側に「頭 p, q に合った尺度」「位置の高さ `F.height : T.G → ℝ≥0∞` と殻 `{x | clog 2 (height x) = i}`」「階の質量の上界 V」「正規化の定数」を持つ構造体（例 `ShellData Γ j p q W`）を置き、`lintegral_le_of_shells` の系として「殻の和」「絶対収束」「遠い位置」を一度だけ示す。素点ごとには構造体の instance を作るだけにする。
- 確かさ：[読]。

**C28［F5］完全に同じ主張・ほぼ同じ主張の補題**
- `IsLargeLatticeData.boxSet_eq`（StandardLevel:580）と `IsLargeLatticeData.box_eq`（BesselVector:357）：同じ主張 `F.boxSet = unitaryLevel integers 1 T.splitGram`。
- `RealPlaceSizes.mem_gauge_ofSize_iff`（RealPlaceGauge:1205）と `IsCutBessel.mem_ofSize_gauge`（RealShells:145）：同じ主張 `x ∈ (hF.gauge hL).ofSize j ↔ ‖x‖ ≤ L ^ j`。
- `IsPairingKernel.partialCorrelation_eq_integral_floorMeasure`（Correlations:505）と `…_eq_integral_succ`（:527、可積分性との連言）と `integrable_partialCorrelation_succ`（:493）：三つ目と一つ目を束ねたのが二つ目。
- `Size.mem_vecsOfSize_of_congrBelow_heisenbergElem`（Correlations:324）と `Size.mem_vecsOfSize_and_mem_ofSize_of_heisenbergElem`（:375）：結論が同じで仮定の言い方だけ違う。
- `Size.leadingMinor_mem_ofSize`（TwoGauges:64）→ `Gauge.leadingMinor_mem_ofSize_of_isNear`（Correlations:198）→ `Gauge.leadingMinor_mem_ofSize_of_besselOrbitalIntegral_ne_zero`（Densities:236）：同じ結論 `∈ ofSize (9 * 𝔰.n)` の三段重ね。
- `sum_lastEntryDensity_nonneg`（TopFloor:740）と `sum_lastEntryDensity_nonneg_and_eq_inv_mul_lintegral`（:761、前者との連言）。
- `hasMatrixSize_sub_one_of_forall_stableProducts`（Depth:836）と `hasMatrixSize_sub_one_of_stableProducts`（:909、j = 0 で前者）。
- `Size.hasMatrixSize_of_isHead`（TwoGauges:408）、`Gauge.exists_hasMatrixSize_of_isNear`（Depth:774）、`Gauge.hasMatrixSize_of_ne_zero`（Densities:293）、`hasMatrixSize_of_unfoldedPairing_ne_zero`（TopCorrelation:523）：60n²（と 99n²）の同じ評価の言い換え。
- `massIntegral_mul_le_of_relIndex_eq`（FixedLines:323）、`onePlaceVectorFixer_spec` の (b)（:417）、`massIntegral_pi_mul_le`（:783）、`exists_intermediateGroup_places` の (b)（:882）：`ϰ(Z) vol(K) B ≤ ϰ(K) vol(Z)` の形が四度、毎回 `unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram` を書き下している。
- 直し方：重複は消す。最後のものは `def massDensity F Z := F.massIntegral Z / F.groupMeasure Z` として「`massDensity Z · B ≤ massDensity K`」と書く（ヘッダの文章はすでにこの比で説明している）。
- 確かさ：[読]。

**C29［F5］同じ量が名前あり・名前なしで混ざる**
- r_l = `𝔰.k + 1 + 2 * (𝔰.ϱ - (l + 1))`（Heisenberg 群のベクトル部分の階数）：Lengths:181、Levels:265（`floorModulus`）、Densities:68（`headDensity`）、QuadricVolumes:379（`sectionMeasure`）、OneFrame:713 の docstring、Lib の `weylLaw`。別の形 `𝔰.k + 2 * (𝔰.ϱ - a)`（= r_a + 1）が Levels:553、OneFrame:718。定義は無い。
- ∏_(l<ϱ) `F.floorModulus l`：`PlaceData.unipotentMass`（BesselVector:202、有限素点用の型 `PlaceData ι T (m + 1)` でだけ定義）と、`shellNormalization`（Shells:49）、OneFrame:750、StandardLevel:913、:932 での書き下し。
- ‖k‖²（二変数とも `quotientMeasureFrom 0`）：`PlaceData.pairingNormSq W`（Densities:88、k = ⟨W x, W y⟩ のとき）と OneFrame:597、:661、:708 での一般の k についての書き下し。
- θ_(j-1) ∗ ⋯ ∗ θ_0：`descConv F.floorMeasure 0 j` と毎回書く（Correlations:128、OneFrame:220、:316、:342、:595、:659、Gains:78–79、:733、:809–810）。向かいの θ_(ϱ+1) ∗ ⋯ ∗ θ_l には `quotientMeasureFrom l` という名がある。
- (g⁻¹ ω, g'⁻¹ ω) の「近さ」が三通り：`IsShortFrom`（同じ ω）、`IsStable`（持ち上げ ω'）、`Size.AgreesModulo`（持ち上げ ω' と大きさ）。橋は `IsShortFrom.isStable`、`Gauge.mem_vecsOfSize_of_mem_closePairs`、`hasShortDual_of_mem_stableProducts`。
- 位置の球：`Γ.positionsOfSize`（Correlations:209、(z − 1)/M が大きさ 1）と `positionBall 𝔰 T`（RealShells:85、成分 ≤ T^(99n)）。docstring はどちらも「position ball」。関係は `isShell_dyadicShell` の証明の中にしか無い **[推]**。
- 直し方：`Shape.heisenbergRank l`、`F.lowerMeasure j`、`F.kernelNormSq k`、`unipotentMass` の一般化。
- 確かさ：[読]。

**C30［F5］実素点の「長さ」と抽象の「長さ」**
- `lengthAt g y : ℝ`、`inducedLength g l y : ℝ`、`realDepth a g g' : ℝ`（RealPlaceGauge:1212–1224）は本物の量。抽象は述語 `Size.LengthLeAt g i y`、`Size.InducedLengthLe g l i y` と ENNReal の `PlaceData.depth`。橋は `mem_stableProducts_iff`、`stableProducts_eq`、`depth_eq`（:1284–1319）だけで、`lengthAt g y ≤ L^i ↔ LengthLeAt …` に当たる補題は見当たらない（成分ごとの大きさとユークリッド長の違いがある）。
- 直し方：橋の補題を一つ置く。有限素点にも「長さ」（格子についての最小の α の冪）を定義すれば、表 1.4 の「depth」の行が定義として読める。
- 確かさ：[読]。

### F. 名前と語（F6）

**C31［F6］「gauge」が三つの意味**
- (i) 構造体 `Gauge`（尺度と定数と評価）。(ii) TwoGauges.lean の冒頭「Each isometry g … gives a gauge, the size of g⁻¹ y」＝点 g での長さ。(iii) `Size.GaugesDifferLe r g g' l t`（Lengths:422）＝二点 g, g' での長さの差。TwoGauges.lean は `Gauge` を一度も使わない（変数は `S : Size T` だけ）。`Gauge` の docstring 自身が「It is not the length itself」と断っている。
- さらに `Gauge` は Correlations.lean で定義されている（ファイル名から探せない）。
- 直し方：(i) を `Scale`、(ii)(iii) を `LengthsDifferLe` に。ファイルを `Scale.lean` に分ける。
- 確かさ：[読]。

**C32［F6］「floor」「level」「cut」「close/near/short/stable」「head」の多義**
- floor：基底の階 `floorOf`、群 `floorGroup`、測度 `floorMeasure`、**形式 `floorForm j`（j は頭の長さ）**、`floorModulus`、`floorConst`（一階の費用）、`floorsConst`（全階の定数）、`floorBasis`、`floorQuadricMeasure`、`floorMassLe`（補題）と `FloorMassLe`（述語）と `IsCutBessel.floorMassLe`（補題）。`floorConst`／`floorsConst`／`climbConst` は一字違いで別物。
- level：`levelUnit`（水準 M。docstring では modulus とも level とも呼ぶ）、`BesselIndex.level`（添字の高さ）、`unitaryLevel`（合同部分群）、ファイル名 `Levels.lean`（中身は `PlaceData` と測度）と `StandardLevel.lean`（有限素点の格子のデータ）。modulus も `P.modulus`（体積の倍率）と「modulus g = levelUnit」（FixedLines の docstring）の二義。
- cut：`IsCut`（台が 𝖴·K）、`IsCutBessel`・`IsCutPair`・`FullOrCut`（正規化した Bessel 関数とその切断）、`cutSquare`（位置の球に入る対への制限）、「cut at the first deep vector」（`deepModulus`）、殻に「cut」。
- 近さ：`IsNear`（R^(j)g ∩ K ≠ ∅）、`closePairs`、`IsShortFrom`、`IsStable`、`closeBelow`、`closeMass`、`positionsOfSize`（docstring は「close positions」）、`AgreesModulo`、`HasShortDual`。near は点、close は対と位置、short は一つのベクトル、stable は類、と使い分けているようだが定義からは分からない。
- head：`IsHead`（`Size` の述語）と「頭 p」（`ℕ → Aˣ` の無限列で最初の j 個だけ使う）。`link`（TopCorrelation の docstring だけ）。
- 直し方：`floorForm` → `headForm`（または `stageForm`）。`floorConst` → `stepCost`、`floorsConst` → `towerConst`。`Levels.lean` → `PlaceData.lean`、`StandardLevel.lean` → `LatticeData.lean`、`RealBandLimits.lean` → `RealLocalBounds.lean`。
- 確かさ：[読]。

**C33［F6］名前が中身と逆・ずれている**
- `depthWeight j x y := ∏ a < j, (F.depth a x y)⁻¹ ^ F.volumeExponent`（Levels:230）：深さの**逆**の冪。`invDepthWeight`（Correlations:103）がその逆（＝深さの冪）を近い点に制限したもの。
- `volumeExponent := card F.FreeIndex - (3 * 𝔰.n + 1 + m)`（Levels:226）：深さの冪の指数 s。体積の指数ではない。`3 * 𝔰.n + 1 + m` の由来は書いていない。
- `weightedSquareProduct`（Densities:134）：二次モーメントの積に `(∏ floorModulus a (p a)⁻¹) ^ 2 * Γ.floorsConst ^ 3` を掛けたもの。「得」の定義の分母なのに定数込み。
- `shellNormalization`（Shells:48）：`(∏ floorModulus l) * P.kernelBound ^ (card F.FreeIndex * 𝔰.ϱ) * F.pairingNormSq W`。殻とは無関係（位置の積分の単位）。
- `massRatio`（BesselVector:236）：vol(Z)·vol(K(g))/fl²。比というより正規化。`massIntegral`（:208）は ϰ(Z)。
- `cutSquareTailMeasure`、`cutSquareQuotientMeasure`（OneFrame:561、:576）：η_l ∗ ⋯ ∗ η_ϱ ∗ (θ_(ϱ+1)∗⋯∗θ_0) という測度で、`cutSquare` とは使われる場所が同じだけ。
- `formIntegrandL1Norm`、`formMajorant`、`pivotL1Norm`、`deepModulus`：「pivot」（積分する階）は定義されない語。
- `RealPlaceSizes`（C9）、`TwoGauges`（C31）、`FixedLines.lean`（中身は「ベクトルを固定する群」。名前空間も `New.Filling`）、`TopFloor.lean`・`TopCorrelation.lean`・`FiberMeasures.lean`・`BesselVector.lean`（有限素点専用だが名前に出ない）。
- `IsPairingKernel` の第三引数：定義では `w`（Correlations:57 の変数）、補題ではすべて `d`、Densities では `weylRatio j p q`。
- 確かさ：[読]。

**C34［F6］一文字の名前が場所によって別のもの**
- `F`：`PlaceData`（抽象・有限素点）／切った Bessel 関数 `F : C(𝔰.G₁, …)`（RealShells、RealBandLimits。そこでは `hF : IsCutBessel …` で、場所のデータは `hF.complexData`）。RealPlaceGauge では `hF : RealPlaceSizes …`。
- `K`：コンパクト集合（docstring）／上界の数（`FloorMassLe` の引数。docstring が断っている）／指数（FiniteDepth、FiniteShells の `K : ℕ`）／核（`hK : IsPairingKernel`）。
- `T`：形式 `T : 𝔰.Form A`／尺度 `T : ℝ`（`positionBall 𝔰 T`）／素点の集合 `T : Finset (FinPlace E)`（FixedLines）。
- `S`：`Size`／殻の集合／部分群／`Filling`。`ρ`：箱の半径／測度／密度。`s`：指数／群の元。`b`：底／階の添字 `b : Fin 𝔰.n`。`k`：核／階数 `𝔰.k`／群の元。`ι`：添字の型／`SieveSystem` の写像。`t`、`τ`、`σ`、`e`：ENNReal の得（抽象）／ℝ（実素点）／群の元。
- 直し方：少なくとも実素点の Bessel 関数を `W♭` か `Wc` に、`positionBall` の尺度を `R` に。
- 確かさ：[読]。

**C35［F6］引数の順が揃っていない**
- `F.weightedSquare j k x g`、`F.weightedSquareSum k x j g`、`F.weightedSquareIntegral j k x`（Correlations:113–128）。`F.depth a x y` の y は「位置」（第二の点は x·y）だが、`F.IsStable l g g' ω` と `S.GaugesDifferLe r g g' l t` の g' は第二の点そのもの。`stableProducts a x y` は内部で `IsStable a x (x * y)`。`depth a g (g⁻¹ * z)`（Depth:613）のように戻す書き方が出る。
- 直し方：「二点 (g, g')」版と「点と位置 (g, x)」版を名前で分ける。
- 確かさ：[読]。

### G. 型の行き来（F8）

**C36［F8］ℕ・ℝ・ℝ≥0∞ の行き来**
- 深さ：`PlaceData.depth : ℝ≥0∞`、`realDepth : ℝ`、橋は `ENNReal.ofReal (realDepth a x (x * y) / π)`（RealPlaceGauge:1319）。`hasDeepVector_of_notMem` の結論は `(.ofReal τ ^ 2)⁻¹`（RealShells:399）。
- モジュラス：`P.modulus : A →* ℝ≥0∞`。`floorModulus` は `modulus g ^ (… : ℕ) * modulus g ^ (2⁻¹ : ℝ)`（自然数冪と実数冪の積、Levels:265）。`headDensity` は `(modulus (p a * q a) ^ (2⁻¹ : ℝ)) ^ d`（Densities:68）。`floorForm` で `(F.headDensity j p q).toReal`（:111）。
- 実素点：尺度 `L : ℝ`、`loss := .ofReal L ^ 2`、ρ、b、t、τ、T : ℝ、s、f : ℕ。上界は `.ofReal (…)` で包む（RealShells:421、:522、:526）。`formConst : ℝ`、`‖(hF.formConst : ℂ)‖ₑ`、`hF.haarRatio.toReal`、`card I * ‖…‖`（ℝ）と `card I * (‖…‖ₑ * …)`（ℝ≥0∞）が並ぶ（RealShells:524、:715）。
- 有限素点：`genIndex : ℝ`、`ENNReal.ofReal √(genIndex ξ.val) ^ t`、`(denomIndex integers ξ.val : ℝ≥0∞)⁻¹ ^ 6`（ℕ から）、`J.cardQuot : ℕ`、`finHeadWeight : ℝ` を `ENNReal.ofReal (finHeadWeight K j p * finHeadWeight K j q)`（FiniteShells:495–497）。`(P.modulus u)⁻¹ = (ENNReal.ofReal √(genIndex u.val)) ^ 2`（BesselVector:303）という橋。`Z.massRatio.toReal`、`F.unipotentMass.toReal`。
- `exists_massIntegral_pi_eq`（FixedLines:729）：`‖t.toReal‖ₑ ^ 2 * t`。docstring に「This factor is `t ^ 3` for finite `t`」と断り書き。
- `IsLargeLatticeData`：`ENNReal.ofReal (1 + 2⁻¹ ^ 𝔰.n)`。FixedLines：`ENNReal.ofReal (S.b ^ 9)`、`ENNReal.ofReal (S.b ^ (6 * 𝔰.k))`、`(#T : ℝ) ≤ S.b`、`S.b ^ 10 ≤ w.q`。
- 殻：高さ `height : ℝ≥0∞` に `2 ^ i`、添字 i : ℕ、`Nat.clog`。
- 直し方：有限素点の指数は `P.modulus`（ℝ≥0∞）一本に揃え、`genIndex`・`denomIndex`・`cardQuot` は橋の補題で一度だけ変換する。実素点は「ℝ≥0 の尺度」を型にする。
- 確かさ：[読]。

### H. そのほか、数学を読む人に分かりにくい所

**C37［そのほか］フォルダの案内（Lengths.lean:17–62）が実際の構成と合っていない所**
- 段 1〜13 は依存の順ではない（「Steps 3 to 6 rest on the gains of step 13, which steps 7 to 12 prepare」と断ってある）。
- 段 5 が挙げる `New.Filling.IsFillingData.exists_intermediateGroup_sieveSystem` はこのフォルダに無い（`MainTerm/FiniteSieveSystem.lean:285`）。
- 案内に出てこないもの：場所のデータの具体化（`RealPlaceGauge`、`StandardLevel`）、有限素点の Bessel 関数（`BesselVector`）、頂上の形式（`FiberMeasures`、`TopCorrelation`、`TopFloor` の `lastEntryDensity`、半正定値性、連続性）、実素点の出口 `cutBesselLocalCorrelation_spec`。出口が `SieveSystem` であることも書いていない。
- 直し方：1.1 の表のような「篩の公理と定理の対応」と、1.3 の依存の順を案内に書く。フォルダを `Frames/Abstract`、`Frames/Real`、`Frames/Finite` に分ける。
- 確かさ：[読]。

**C38［そのほか］docstring と中身のずれ**
- `PlaceData.lastEntryDensity`（TopFloor:563–572）：docstring 自身が「for heads with `q 𝔰.ϱ = t`, although the definition does not read `q 𝔰.ϱ`」。定義は p の最後の成分だけを読むので、p と q について対称でない。
- `fiberPairingSupport`（TopFloor:337）：docstring は「The compact support of the scaled orbital integral」。名前は fiber pairing。
- `dyadicShellIndex`（RealShells:97）：「The index from `exists_mem_dyadicShell`」（無い補題）。`secondBlockIndex`：「The final block of `blockIndices`」（無い定義）。`setLIntegral_orthonormalPart_le` ほか 4 か所「Rewritten using `blockIndices`」。
- `PlaceData.fiberPairing_off_orbit`、`conj_fiberPairing`（TopFloor:72、:117）：「The rewritten orbital pairing …」「Conjugating the rewritten pairing …」— 書き換えの経緯が対象の呼び名になっている。
- `IsCutBessel.norm_floorForm_le`（RealShells:700–708）：「which is the value at the place ℂ of the power in `h_local`」と、説明が仮定の名前を指して回っている。
- `Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq`：docstring は Λ^(1500000 n³ + 1)、主張は `Γ.loss ^ (1500000 * 𝔰.n ^ 3) * … * Γ.loss`（末尾に一つ）。合ってはいるが式の形が違う。
- docstring の無い補題：`le_depth_iff`（Depth:159）、`lengthAt_nonneg`、`lengthAt_smul`、`inducedLength_nonneg`、`realDepth_nonneg`（RealPlaceGauge:1230–1237）、`measurableSet_positionBall`（RealShells:88）、`mem_chosenPlacesAndConj`（FixedLines:69）、`sum_sum_mul_integral`（TopCorrelation:54）、`ofReal_pow_to_ofReal`、`ofReal_mul_to_ofReal`。
- `IsFillingData` の docstring は「3ϱ + 6 further hyperbolic pairs」、型は `𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5`（等しいが字面が違う）。
- 確かさ：[読]。

**C39［そのほか］一般の補題がフォルダの途中に置かれている**
- RealPlaceGauge.lean：`volume_closedBall_pi_complex`、`exists_unitary_mul_submatrix_eq_zero`、`measurePreserving_normSq_prod_compl`、`norm_unitary_conjTranspose_mulVec_le`、`setLIntegral_inv_pow_sphereDensity_le`（`4 * 3 ^ 144`）、`volume_closedBall_eq_ofReal_pi_mul_sq`、`inv_volume_le_of_closedBall_subset`（`t / 36`）、`volume_le_of_subset_closedBall`、`norm_toLp_sq_le`、`ofReal_pow_to_ofReal`（:600–905 に散在）。
- TopCorrelation.lean：`sum_sum_mul_integral` ほか 3、`eventually_forall_apply_add_smul_eq`、`besselOrbitalIntegral_apply`／`_congr`、`integral_prod_prod_prod_prod_symm`（:54–250、:715）。RealBandLimits.lean：`lintegral_add_sq_le`（Minkowski）、`sq_error_mul_ballBound_le`、`one_add_inv_pow_twelve_sq_add_le`。RealShells.lean：`max_pow_le_mul_max_one_pow`、`two_mul_div_pow_le_of_pow_le`、`pi_sq_div_sq_pow_le`、`shell_bound_le_dampedPower`。FiniteShells.lean：`two_pow_clog_le_two_mul`、`modulus_le_half` ほか。FixedLines.lean：`add_inv_pow_mul_mul_pow_le`、`evalFiber`・`toFibers` の一般論（:466–640）。
- 何が起きているか：数の不等式（指数の帳尻合わせ）と一般の測度論が、数学の筋の定理と同じ並びにある。`36`、`3 ^ 144` のような数はここで生まれる。
- 直し方：`Frames/Real/Numerics.lean` のように分け、筋のファイルからは名前の付いた定数だけを見せる。
- 確かさ：[読]。

**C40［そのほか］主張が長く、結論までに仮定が十以上並ぶ定理**
- `integrable_and_integral_succ_eq_mul_floorForm`（Densities:499–515、仮定 10、`Ψ` の定義が仮定の中に 7 行）、`parseval_heisenbergMeasure_le`（QuadricPlancherel:339–356）、`exists_volume_stableProducts_le`（FiniteDepth:515–527、仮定 13）、`identDistrib_unfoldedPairing`（TopCorrelation:650–662、`let` 三つと 6 重の積測度）、`sq_lintegral_mul_comp_weylElem_inv_le_of_section`（Gains:793–810）、`lintegral_indicator_le_of_section`（:719–733、仮定 `hu : u = …` で関数を等式で渡す）。
- 直し方：C13 の述語を入れると半分ほどになる。`identDistrib_unfoldedPairing` は「同分布」を使った Fubini の言い換えで、`floorForm_top_eq_integral` の補助。`private` にするか証明の中へ。
- 確かさ：[読]。

**C41［F4・F5］`IsPairingKernel` の `pairingIntegralBound`**
- 場所：Correlations.lean:71–72 `pairingIntegralBound l := ⨆ g, ⨆ y, ∫⁻ x, ‖k (x * g) (x * y)‖ₑ ∂F.quotientMeasureFrom l` と条件 `pairingIntegralBound_lt_top (l : ℕ) : … < ∞`（:96、「Rewritten from `…exists_lintegral_le`」）。
- 何が起きているか：「一様な上界が存在する」を「上限が有限」に書き換えたもの（F7 の型）。これ自体は読める。ただし TopCorrelation:547 では `F.pairingIntegralBound (frameCorrelation Z.besselVector 1) i < ∞ ∧ ∀ l y₁ y₂, … ≤ … * F.pairingIntegralBound …` と、定数として引き回す連言になっている。
- 直し方：そのままでよいが、`lintegral_enorm_unfoldedPairing_le` は二つの補題に分ける。
- 確かさ：[読]。

**C42［F1］`Size.sum_mem_ofSize` の「r + 1 個まで」**
- 場所：Lengths.lean:122–123 `Fintype.card n ≤ 𝔰.r + 1 → (∀ a, f a ∈ ofSize i) → ∑ a, f a ∈ ofSize (i + 1)`。
- 何が起きているか：実素点では L ≥ ρ ≥ 8r（`eight_mul_r_le_rho`）がこの法則の出どころ **[読]**（`gauge` の `?sum` の場合、RealPlaceGauge:1171–1176）。有限素点では和は大きさを変えないので +1 は不要。つまり「+1」はすべて実素点のためで、C5 の番号の増え方（+3、+4、+6）は有限素点では本当は 0。
- 直し方：`Size` に「和の費用」`addCost : ℕ`（実 1、有限 0）を持たせるか、少なくとも docstring に書く。
- 確かさ：[読]（gauge の定義の本体を読んだ）。

**C43［F3・F6］`unitOrOne` と `update p a (unitOrOne c)`**
- 場所：Densities:630、:681、RealBandLimits:192、:270、:693、TopFloor:590。「p の a 番目を c に替える（c が単数でなければ 1）」。測度 0 の集合での値を埋めるためのもの。
- 直し方：`p.updateEntry a c` のような名前に包み、docstring に「ほとんどすべての c は単数」（`Place.ae_isUnit`）と書く。
- 確かさ：[読]。

**C44［F5・F6］`IsCut`、`IsBessel` と Bessel/Basic の `IsBesselFunction`**
- 場所：Densities.lean:75 `Place.IsBessel W η`（有界・可測・指標）、:82 `PlaceData.IsCut W`、RealBandLimits:288 と Bessel/Basic の `IsBesselFunction rep B`（実素点、型 rep つき）。`isCut_complexData`（RealShells:137）が橋。
- 何が起きているか：「Bessel 関数」の述語が抽象（`Place.IsBessel`）と実素点（`IsBesselFunction`）で別。フォルダの外なので関係は確かめていない。
- 確かさ：[推]。

**C45［F4］`IsShell` の引数 `W`、`p`、`q`**
- 場所：Shells.lean:54。`one_le_height`、`height_ne_top`、`exists_cover` は Γ、S、height だけの条件で、j、p、q、W を使うのは `hasDeepVector` だけ。
- 直し方：「覆い」（`IsCoveredShell Γ S height`）と「遠ければ深い」（`IsDeepBeyond …`）を分ける。前者は実素点・有限素点とも Bessel 関数によらずに示せるはず **[推]**。
- 確かさ：定義は [読]、分けられるかは [推]。

**C46［F7］`Gauge.firstBlockIndex`、`secondBlockIndex`、`PlaceData.freeIndex`：添字を `equivFin` の番号で切る**
- 場所：Levels:193–194、QuadricVolumes:87–92。ι を `Fintype.equivFin ι` で番号付けし、最初の `card ι - 2 * blockRank` 個を X'、次の `blockRank` 個、最後の `blockRank` 個を二つのブロックにする。
- 何が起きているか：数学では「正規直交基底を三つに分ける」だけ。`FreeIndex := Fin (card ι - 2 * F.blockRank)` は自然数の引き算（`two_mul_blockRank_le` が無いと潰れる）。
- 直し方：`PlaceData` の添字を初めから `ι = Free ⊕ Blk ⊕ Blk` の形で持つ。`two_mul_blockRank_le` も `Gauge` から消える（C7）。
- 確かさ：[読]。

**C47［F1］`IsCommonBound` の四つの条件と実素点の 36**
- 場所：Levels:248–260、RealPlaceGauge:676–713、:880–892。実素点の φ は (36/|Oᴴu|²)（`(ENNReal.ofReal (‖…‖ / 36))⁻¹`）。36 は「半径 √t/2 の円板の面積の逆 ≤ 36/t」と「半径 2/√t の円板の面積 ≤ 36/t」（4/π < 36、4π < 36）から **[読]**。
- 直し方：36 を名前の付いた定数に（または 4π に）。
- 確かさ：[読]。

**C48［F5］`Gauge.formMajorant_sq_le…` の四つ（C19 の再掲、補題の整理として）**
- Gains:344、:374、:417、:439。`_of_floorMassLe` は得 1、`_of_hasDeepVector` は得 σ^s（`hV : 1 ≤ V` が要る）、`formMajorant_sq_le` は二つを `σ < 1 →` でまとめたもの、`_zero_…` は j = 0（結論は `(σ ^ s) ^ 2`、V なし）。j = 0 だけ指数が 2 倍で、一般の j の式に j = 0 を入れたものと合わない。
- 直し方：j = 0 を特別扱いする理由（二つの枠が同じ積分になる、`formMajorant_zero_eq`）を主張に出す：「頭なしなら得は二乗」。
- 確かさ：[読]。

---

## 4. 読んだ範囲

読み方：各ファイルから、`theorem`・`lemma` の証明の本体だけを落とした写しを作り（`:=` が括弧の外に出た所で切る）、それを頭から終わりまで読んだ。定義・構造体・instance の本体はそのまま読んだ。したがって下の「全部」は「docstring と主張は全部、証明は読んでいない」の意味。

| ファイル | 行数 | 読んだ範囲 |
|---|---|---|
| Lengths.lean | 652 | 全部の主張を読んだ（冒頭の案内は全文）。`mem_vecsOfSize_mono` の結論だけ写しで切れていて未確認（自明な単調性と推測）。 |
| TwoGauges.lean | 441 | 全部の主張を読んだ。証明は見ていない（60n²・99n² の由来は推測）。 |
| Levels.lean | 852 | 全部の主張を読んだ。 |
| Correlations.lean | 583 | 全部の主張を読んだ。 |
| QuadricVolumes.lean | 601 | 全部の主張を読んだ。 |
| QuadricPlancherel.lean | 418 | 全部の主張を読んだ。 |
| Depth.lean | 935 | 全部の主張を読んだ。証明は :273–296、:356–372、:615–648 を見た。 |
| Densities.lean | 690 | 全部の主張を読んだ。 |
| OneFrame.lean | 829 | 全部の主張を読んだ。証明は定数の行（:544、:808–821）だけ。 |
| Gains.lean | 1017 | 全部の主張を読んだ。証明は :516–567 の一部だけ。 |
| Shells.lean | 287 | 全部の主張を読んだ。証明は :96–238 を読んだ。 |
| RealPlaceGauge.lean | 1339 | 全部の主張を読んだ。`complexData` と `gauge` の定義の本体も読んだ。 |
| RealShells.lean | 789 | 全部の主張を読んだ。 |
| RealBandLimits.lean | 778 | 全部の主張を読んだ。 |
| StandardLevel.lean | 1065 | 全部の主張を読んだ。`gauge` の定義の本体と `isHaarMeasure_groupMeasure` の instance の本体も読んだ。 |
| BesselVector.lean | 694 | 全部の主張を読んだ。 |
| FiberMeasures.lean | 528 | 全部の主張を読んだ。 |
| TopCorrelation.lean | 794 | 全部の主張を読んだ。 |
| TopFloor.lean | 789 | 全部の主張を読んだ。 |
| FiniteDepth.lean | 580 | 全部の主張を読んだ。 |
| FiniteShells.lean | 733 | 全部の主張を読んだ。 |
| FixedLines.lean | 937 | 全部の主張を読んだ。 |

読んでいないもの・確かめていないこと：
- 上に挙げた 8 か所ほどを除く、すべての証明の本体。したがって「この定義はここでしか使われない」「この補題は別の補題の言い換え」といった主張のうち [推] の印のものは、主張と名前からの判断。
- フォルダの外は、`Place`・`TraceOne`（Lib/General/Measure/QuadricDisintegration.lean）、`HyperbolicBasis`・`weylLaw`（Lib/DiscreteSeries/Bruhat/FloorMeasures.lean）、`IntegralPlace`（Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean）、`SieveSystem`・`headWeight`・`dampedPower`（MainTerm/SieveSystem.lean）、`HasLocalBounds`・`IsCutPair`（Bessel/Basic.lean）、`IsFillingData`（MainTerm/FillingLevel.lean）、`exists_intermediateGroup_sieveSystem` の主張（MainTerm/FiniteSieveSystem.lean）の定義だけ。`finHeadWeight`、`IsSolvedIn`、`FourierSqNormLe`、`IsDisintegration`、`quadricMeasure`、`flatChart`、`topEichler`、`cellLaw`、`normalizedOrbitalIntegral`、`besselOrbitalIntegral` の定義は読んでいない（docstring の説明に頼った）。
- 外への渡し先は名前の grep で確かめただけで、使われ方は読んでいない。
- 写しを作る道具は一度作り直した（既定値つきの引数 `(h : … := by …)` の所で主張が切れていたため）。作り直す前に読んだ 7 ファイルのうち、切れていた 8 か所の結論は元のファイルで確かめた。
