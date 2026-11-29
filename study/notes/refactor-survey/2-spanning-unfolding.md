# Spanning/Unfolding のリファクタリング候補（徹底読み）

対象：`grh-snapshot/src/New/Spanning/Unfolding/` の 19 ファイル（15,137 行）。
場所の書き方は `Spanning/` からの相対パスを省いて `Unfolding/` 内のファイル名と行番号（例 `Moments.lean:450`）。

## 0. 読み方

- 各ファイルから「証明の本体だけを落とした骨組み」（冒頭の説明、すべての定義・構造体の全文、すべての `theorem`・`lemma`・`instance` の docstring と主張）を機械的に作り、19 ファイル分（約 8,500 行）を全部読んだ。`lemma` も省いていない。
- 主張が `let …` で始まるもの（18 個）は、元のファイルで結論まで読み直した。骨組みで本体が切れた定義 3 個（`reduceAboveM`、`integralUnitaryLift`、`realCoords`）も元のファイルで読んだ。
- 証明の本体は、数の出どころを確かめるために次のものだけ読んだ：`IsNear.norm_frameProducts_le`、`IsNear.norm_map_leadingMinor_sq_le`、`IsBoxPartitionOfUnity.mem_frameBox`、`IsResidueDomain.isBoxPartitionOfUnity`、`sqrt_secondMoment_compl_besselS_le`、`secondMoment_compl_besselS_le`、`re_sum_coeff_mul_trace_besselTranslate_le`、`hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le`、`isNearIsometry_piTensorElem_comp`、`sum_secondMoment_le`、`card_besselSystem_le_add_pow`、`instance : D.filling.IsAdmissible`。それ以外の証明は読んでいない。
- フォルダの外は、定義を確かめるために次だけ見た：`Bessel/Basic.lean`（`FullOrCut`、`IsDecayMajorant`、`BesselSystem`、`besselLength`、`frameBox`、`scaledBesselLength`）、`RemainingTerms/Size.lean`（`secondMoment`、`linkSecondMoment`）、`RemainingTerms/Box.lean`（`boxedPoints`、`isResidueDomain_residueDomain`、`IsResidueDomain.mem_frameBox`）、`SecondMoment/FewTranslates.lean`（`IsNearIsometry`）、`SecondMoment/SpanningTheorem.lean`（`scaledPoincare`、`hasAmplitudeBlocks_scaledPoincare`、`isNearIsometry_e₀_comp_scaledPoincare`、`sum_hilbertSchmidtNorm_scaledPoincare_sq_le`）、`Bessel/FillingData.lean`（`Data.filling`）、`UpperBound/Objects/Weights.lean`（`columnCount`）。
- 「確かめた」と書いたものはコードの主張か定義を読んだもの。「推測」と書いたものは名前・docstring・算術からの推測。

## 1. 筋のまとめ

### 全体の流れ

1. **データ**（`Setup.lean`）。`Filling E 𝔰`：素数 N = ππ̄、二つの素数 p₀, p₁（M = p₀p₁）、選んだ素点、異なるイデアルの生成元 ϖ、X₀ の水準 `sourceLevel`、各無限素点のベッセル系、実数 b。空間は V =（ϱ 個の双曲平面）⊕ X₀ ⊕ Ez、h(z,z) = −N。枠は f = (e₁,…,e_ϱ,z)。
2. **ポアンカレ級数と展開**（`PoincareSeries.lean`）。V が S に合う（`Fits`）とき、級数を作り、ペテルソン積を振幅の和で書く。
3. **振幅の和の一般論**（`CutoffIntegral.lean`、`AmplitudeSums.lean`、`Packing.lean`、`ReducedPoints.lean`）。収束、切断 W♭ への置き換えの誤差、ベッセル部分群の作用、単位元の塊の値。
4. **項 γ の分類**（`Terms.lean`、`Link.lean`、`Climbing.lean`、`TermStructure.lean`、`ReducedGroups.lean`）。
5. **モーメントの評価**（`SquareExpansion.lean`、`MomentBounds.lean`、`Moments.lean`）。
6. **証明のデータへの適用**（`FrameMass.lean`、`FillingAdmissible.lean`、`BesselFormula.lean`、`SeriesPeriod.lean`）。

### (a) ポアンカレ級数とペテルソン積

- 無限素点のベッセル関数：`besselFn side y i = ∏_v (S.besselSystem v).besselFn side (y v) (i v)`（`Setup.lean:480`）。`side : FullOrCut` は `.full`（W）か `.cut`（W♭）。添字 i は `BesselCoord = ∀ v, (S.besselSystem v).Index`。
- 類：`Classes = DoubleCosets (stdSpace E 𝔰.κ).Γf S.sourceLevel`（U(X₀)(E⁺)\U(X₀)(𝔸_f)/sourceLevel）。代表 h_c = `classRep c = inclHFin c.out`。
- 類ごとの群：`classUnipotent c = besselU ⊓ {u | h_c⁻¹ u h_c ∈ principalLevel}`（𝖴_c(M)）、その枠を固定する部分群 `classUnipotent₀ c`。
- 切断の重み：`classCutoff c = classFixerCutoff c * reducedIndicator`（`Setup.lean:677`）。`classFixerCutoff c` は 𝖴⁰_c(M) についての「和が 1 になる重み」を `choose` で取ったもの、`reducedIndicator` は「枠のグラム・シュミットの係数が `residueDomain` に入る点」の指示関数。𝖴_c(M) についての和が 1（`tsum_classCutoff_eq_one`、`Packing.lean:141`）、𝖴_∞ 上の積分が `unipotentCovolume`（`CutoffIntegral.lean:747`）。
- a = (c, i) の一項：
  `cutBessel a g = if ψ⁻¹(h_c⁻¹ ι(η)) · g_f ∈ stdPrincipalLevel then β_c(y) • W_i(y) else 0`、y = `realHomeomorph g_∞`（`PoincareSeries.lean:266`）。**使っているのは `.full`**。
- 級数：`poincareSeries φ g = ∑_a φ_a * ∑' γ : V.Γ, cutBessel a (γ * g)`（`:318`）。
- 写像：`poincareMap : EuclideanSpace ℂ (Classes × BesselCoord) →ₗ levelSpace (V.formRep (typeKernel l ε)) stdPrincipalLevel`（`:565`）。基底ベクトル a の像が「a の級数」（`poincareBasisForm`）。
- **ペテルソン積**（`petersson_poincare`、`:748`）。k ∈ `stdLevel` の選んだ素点での還元が s のとき、
  `⟪k · 𝒫(e_(c',i')), 𝒫(e_(c,i))⟫ = vol(stdPrincipalLevel) * amplitudeSum .full Set.univ c s c' (i, i')`。
  ここで
  `amplitudeSum side T c s c' = ∑' γ ∈ T ∩ termsOver c s c', amplitude side c c' γ`、
  `amplitude side c c' γ = ∫ y, (β_c(y) β_c'(γ⁻¹y)).toReal • (W(y) ⊗ W(γ⁻¹y)^*)`、
  `termsOver c s c' = {γ ∈ G(E) | h_c⁻¹ γ h_c' ∈ K で還元が s}`。
- 途中の段：`integral_mul_poincareSeries`（展開、`:459`）、`integral_mul_poincareSeries_eq_sum_classes`（折りたたみ、`:633`）、`amplitudeSum_apply_eq_integral_tsum`（和と積分の交換、`:725`）。

### (b) 項 γ の分類

- `termDisc γ = frameDisc N (frameProducts γ)` = |D_{ϱ+1}|² − N²|D_ϱ|²（D_l は Z(γ) = (h(f_j, γf_l)) の首座小行列式）。各無限素点で実で非負（`map_termDisc_eq_norm`）。`termDisc γ = 0 ⇔ 枠の張る空間と γ 枠の張る空間が 0 でない元を共有する`（`Link.lean:951`）。
- `CharsAgree γ`：u γ = γ u'（u, u' ∈ 𝖴(E)）なら有限指標 `unipotentChar` の値が等しい（`Terms.lean:139`）。合わない項だけからなる安定な集合の振幅の和は 0（`Climbing.lean:617`）。有限群側の同じ条件が `Agrees s`（`Setup.lean:770`）で、合わない s の塊は 0（`AmplitudeSums.lean:907`）。
- `PairOccursAt γ c c' a`：枠の旗と γ 枠の旗が、a より上の係数が 0 で a での係数が (c, c') の元を共有する。`NormOnePairOccursFrom j γ`：ある c c̄ = 1 について、すべての a ≥ j で (c, 1) が現れる（`Terms.lean:74, 81`）。
- **胞体の階数** `HasCellRank j γ`（j ≤ ϱ+1）：`NormOnePairOccursFrom j`、`D_j ≠ 0`、「j = ϱ+1 ⇔ termDisc ≠ 0」の三つ。指標が合い termDisc = 0 なら階数がある（`firstNormOnePairIndex_spec`、`Climbing.lean:1325`）、そのとき j + rk(A ∩ γA) = ϱ（`TermStructure.lean:692`）。
- **リンク** `link γ`：A と γA に直交する y についての (y, γ⁻¹y) の中央の座標の対。階数 k+1（`Link.lean:620`）。z_N の座標を入れ替えると正定値空間 X₀ ⊥ Ez⁺ の等長写像 Υ_γ = `linkIsometry γ` のグラフ（`:748`）。`linkedX₀ γ = X₀ ∩ Υ_γ⁻¹X₀` は termDisc ≠ 0 なら余次元 1（`TermStructure.lean:455`）。
- **ベッセル部分群** `besselS`（𝖴 と U(X₀) が生成）。有限群での像 R̄₀ = `reducedImage besselS`、Ū = `reducedImage besselU`、H̄ = `reducedImage besselH`。|R̄| = |H̄||Ū|、|Ū| = `unipotentOrder`（`ReducedGroups.lean`）。
- **残りの項** `remainingTerms`（Γ*）= {termDisc ≠ 0} ∪ {指標が合う ∧ termDisc = 0 ∧ A ≠ γA}（`TermStructure.lean:813`）。
- **有限群側の分類**：`MeetsAt s p`（p を法として枠と s 枠が元を共有）、`meetNorm s`、`vectorFixer`／`fixer`（枠の張る空間のベクトルを固定する s）、`IsOpenElement s`（p₀ の上のある素点で、大きさ n 未満の首座小行列式がどれも 0 でない）、`InScalarCoset ζ s`（s ∈ ζ R̄₀）（`Climbing.lean:245–311`）。
- 分け方：全体 = besselS ∪ besselSᶜ。Ω がスカラー剰余類 ζR̄₀（ζ ≠ 1）を避けるなら、besselSᶜ の塊 = Γ* の塊（`SquareExpansion.lean:534`）。

### (c) 三つのモーメントと「ほぼ等長」

前提は `HasAmplitudeBlocks ρ P`（`Moments.lean:96`）：
`⟪ρ s (P e_y), P e_x⟫ = amplitudeSum .full univ x.1 s y.1 (x.2, y.2) / unipotentCovolume`。
P_s = P* ρ(s) P、r_ψ(s) = `besselTranslate s`（besselS の項だけの塊）と書くと：

| 主張 | 場所 | 形 |
|---|---|---|
| ベッセル部分群の近く | `Moments.lean:450`（塊の形は `SquareExpansion.lean:659`） | `∑_{s : ∃ t ∈ R̄₀, s (i+1) = t (i+1)} ‖P_s − r_ψ(s)‖² ≤ (b^12)⁻¹ * identitySecondMoment` |
| P 自身 | `Moments.lean:484` | `‖P*P − 1‖² ≤ sourceDim / b^12` |
| 全体の第二モーメント | `Moments.lean:571`（塊の形は `MomentBounds.lean:445`） | `∑_{s ∈ Ḡ} ‖P_s‖² ≤ (1 + 9 / b^4) * mainSecondMoment` |
| 悪い型（素数一つ） | `Moments.lean:1147` | `Re x(1) ≤ (b^8)⁻¹/2 ⇒ ‖xP‖² ≤ 2 (b^4)⁻¹ sourceDim` |
| 悪い型（両方） | `Moments.lean:1227` | `‖(1 − e₀)P‖² ≤ 4 (b^4)⁻¹ sourceDim` |
| ほぼ等長 | `Moments.lean:1270` | `IsNearIsometry (e₀ ∘ P) (5 * (b^4)⁻¹)` |

`IsNearIsometry A ε` は「どの部分空間 U でも `dim U − ε dim S ≤ ‖A pr_U‖²`」（`SecondMoment/FewTranslates.lean:155`）。

定理 B への渡り方（`SecondMoment/SpanningTheorem.lean` で確かめた）：
`Data.poincare`（周期を表す形式として定義）＝ `filling_fits.poincareMap ∘ sourceFormCoords`（`SeriesPeriod.lean:781`）→ `scaledPoincare`（定数倍して座標に直したもの）→ `hasAmplitudeBlocks_scaledPoincare`（`petersson_poincare` と `hasAmplitudeBlocks_smul_of_inner_eq` から）→ `isNearIsometry_e₀_comp_scaledPoincare` と `sum_hilbertSchmidtNorm_scaledPoincare_sq_le`。その先（`enough_forms` は `Reduction/ShortAndEnough.lean:453`）は読んでいない。

### (d) 抽象的な `Filling` の主張が `Data.filling` に適用される所

- `Data.filling`（`Bessel/FillingData.lean:467`）がデータ。`besselSystem v := (D.exists_besselSystem v).choose`。
- `filling_fits`（`FillingAdmissible.lean:92`）：`D.filling.Fits (D.spaceY 0) D.paramW D.columnCount (D.gradingY 0) (scalarFin κ (D.latticeScale 0))⁻¹ (toUnits (D.latticeScale 0)) (D.spaceYFiniteChange 0 …)`。
- `instance : D.filling.IsAdmissible`（`:730`）。11 個のフィールドの出どころ：
  - `sourceLevel_eq` ← `D.levelX_zero_eq_comap`
  - `reduction_surjective` ← `filling_reduction_surjective`（`:578`）
  - `norm_deltaE_le` ← `apply_deltaE_mem_Icc`（`FrameMass.lean:92`）
  - `one_le_abs_realM`、`abs_realM_le` ← `le_of_hasLogBound`（κ_v = M|ϖ|_v/2π の大きさ）
  - `N_le` ← `N_le_pow`（`:712`）
  - `mul_identitySecondMoment_le`、`mainSecondMoment_le` ← `mainSecondMoment_div_identitySecondMoment_mem_Icc`（`:679`）
  - `card_besselCoord_le` ← `card_besselCoord_le_pow`（`:182`）
  - `le_relIndex` ← `relIndex_latticeStabilizer`（`:325`、値は (N^k − 1)^f）と `pow_div_le_pow_sub_one`
  - `scaledSiegelConst_le` ← `scaledSiegelConst_le`（`:526`、`FrameMass.lean` の質量の計算を使う）
- 周期との結び付け：`exists_poincareAt_eq_poincareMap_comp`（`SeriesPeriod.lean:727`）→ `besselPoint`、`besselForm`（どちらも `choose`）→ `poincare`。

### (e) 源の保型形式の重さが現れる所

- 抽象的な `Filling` には重さが**現れない**。あるのは各無限素点の `besselSystem v` の `Index`（値の空間の基底）、`rep : U(κ) →* unitaryGroup Index ℂ`（既約）、`deg` だけ。
- 重さが入るのは `Fits` の引数 `kw : InfinitePlace E → ℕ → ℕ` と `l : InfinitePlace E → HCParam ε`、そのフィールド `isDiscreteSeriesBessel v : IsDiscreteSeriesBessel (S.besselSystem v) (l v) (kw v)`（`PoincareSeries.lean:78`）。
- そこから：`exists_weylBesselEquiv`／`weylBesselEquiv : (WeylIndex 𝔰.κ kw → ℂ) ≃ₗ (BesselCoord → ℂ)`（`:950, :994`。`rep` と `schur kw` を結ぶ。`choose`）、`sourceFormCoords : levelSpace (algFormRep kw 0) sourceLevel ≃ₗ EuclideanSpace ℂ (Classes × BesselCoord)`（`:1010`）、`sourceDim_eq_card_mul_finrank`、`finrank_levelSpace_eq_sourceDim`（`:1030`）。
- `BesselFormula.lean`、`SeriesPeriod.lean` では `conjWeylRep kw 0`、`AlgForm 𝔰.κ kw 0`、`algFormRep kw 0 η` として現れる。
- 証明のデータでは `kw = D.columnCount`、`l = D.paramW`。**Sym^a が見えるのは一か所だけ**：`card_besselSystem_le_add_pow`（`FillingAdmissible.lean:144`）の主張 `card (besselSystem v).Index ≤ (D.k + D.a) ^ D.k` と docstring（「次数が高々 a の対称べき」）。証明の中で「`columnCount v` は高さ 2,…,k−1 の列を持たないので、基底は次数 `columnCount v 1` の単項式と一対一」と使っている（証明を読んで確かめた）。`columnCount τ 1 = if τ ∈ D.aPlaces then D.a else 0`（`UpperBound/Objects/Weights.lean:57`）。
- モーメントの評価に重さが効くのは `sourceDim`、`besselDegree`、`card BesselCoord ≤ b^(2kf)`（`IsAdmissible.card_besselCoord_le`）を通してだけ。

---

## 2. 候補（重要な順）

### A. 数と誤差

**A1. 〔F1〕「ほぼ等長」までの誤差の鎖が、段ごとに違う具体的な数で書かれている**
- 場所と主張：
  - `SquareExpansion.lean:574` `sqrt_secondMoment_compl_besselS_le`：`√(secondMoment …besselSᶜ Ω) ≤ √C + (S.b ^ 15)⁻¹ * √S.identitySecondMoment`
  - `SquareExpansion.lean:659` `secondMoment_compl_besselS_le`：`… ≤ (S.b ^ 12)⁻¹ * S.identitySecondMoment`
  - `Moments.lean:450`（同じ `(S.b ^ 12)⁻¹ * S.identitySecondMoment`）、`:464`、`:484`、`:611`（`S.sourceDim / S.b ^ 12`、3 回）
  - `Moments.lean:1075`：仮定 `(x.coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2`、結論 `≤ (S.b ^ 4)⁻¹ * S.sourceDim`
  - `Moments.lean:1147`（`2 * (S.b ^ 4)⁻¹ * S.sourceDim`）、`:1227`（`4 * …`）、`:1270`（`5 * (S.b ^ 4)⁻¹`）。仮定 `(S.b ^ 8)⁻¹ / 2` は 4 回。
- 数の出どころ（証明を読んで確かめた）：
  - `b⁻¹⁵`：リンクの違う対が `b^(−kf) 𝒟_id`、それを `40 ≤ kf` で `b⁻⁴⁰` に緩め、平方根で `b⁻²⁰`。切断 W♭ への置き換えも `b⁻²⁰`。合わせて `2 b⁻²⁰ ≤ b⁻¹⁵`（`2 b⁻⁵ ≤ 1`）。`b⁻⁴⁰`、`b⁻²⁰` は証明の中にしか出ない。
  - `b⁻¹²`：リンクの和が `b^(−3kf) 𝒟_id ≤ b⁻³⁰ 𝒟_id`（`(b³/M)^{kf} (M/b⁶)^{kf}`）、平方根で `b⁻¹⁵`。合わせて `2 b⁻¹⁵`、二乗して `(2b⁻¹⁵)² ≤ b⁻¹²`。
  - `b⁻⁴`（跡）：コーシー・シュワルツ。`∑|x(s)|² = Re x(1) ≤ b⁻⁸/2` と `∑|ψ_U^♮|² ≤ 2` から `√(b⁻⁸/2 · 2) = b⁻⁴`。
  - `4`：素数二つ × `2 b⁻⁴`。
  - `5`：P 自身のほぼ等長を `b⁻⁶`（`‖P*P−1‖² ≤ b⁻¹² D_X`）から `b⁻⁴` に緩めて 1、悪い型の 4 を足す。
- 直し方：(i) `b⁻⁸/2`（悪い型の割合）と `b⁻¹²`（P_s と r_ψ(s) の近さ）を名前のある量にする。(ii) 段を「仮定の誤差が δ なら結論の誤差は …」の形にする。たとえば最後は「`‖P*P − 1‖² ≤ ε² D_X` かつ `‖(1−e₀)P‖² ≤ δ D_X` なら `IsNearIsometry (e₀P) (ε + δ)`」（証明はすでに `h_isom.proj_comp` でその形）、跡は「`Re x(1) ≤ θ` なら `Re tr ≤ √(2θ) D_X`」。そうすれば 5 = 1 + 2·2 が主張から読める。
- 確かさ：コードを読んで確かめた。

**A2. 〔F1〕全体の第二モーメントの鎖：`1 + 9/b⁴`、`1 + 4/b⁴`、`b^(−6k)`、`3/b¹⁰`、`2M^f`、`8M^f`、`/8`**
- 場所：`MomentBounds.lean:445` `sum_secondMoment_le`（`(1 + 9 / S.b ^ 4) * S.mainSecondMoment`）、`:268`（`(1 + 4 / S.b ^ 4) * ((S.b ^ (6 * 𝔰.k))⁻¹ ^ #places * mainSecondMoment)`）、`:206`、`:168`（`8 * M^f * 𝒟_id ≤ (b^(6k))⁻¹^#univ * 𝒟_main`）、`:183`（`… / 8`）、`:155`（`2 * M^f * 𝒟_id`）、`:117`（`b^(5kf)`）、`:334`（`3 * (∑ β) / b^10`）、`:403`（`(b^4)⁻¹ * ∑ β`）、`:312`（`p₀^l √(p₀^r) ≤ b^(6k)`）、`:434`（`le_one_add_nine_mul_of_le_add`）。
- 出どころ：`9` は `M ≤ (1+4x)C + xM`、`x ≤ 1/10` から（`:434` の補題がそのまま）。`b⁻⁴` は「開いていない元」の割合で、n 個の小行列式 × `3/b¹⁰`（推測：`n ≤ b` を使うはず。証明は読んでいない）。`b^(6k)` は証明の中で `set stabFactor : ℝ := S.b ^ (6 * 𝔰.k)` と**名前が付いているのに、主張では生の式**（確かめた）。`8`、`/8`、`2` は場合分けの足し合わせ（推測）。
- 直し方：`stabFactor` を定義に上げる。`sum_not_isOpenElement_le`（固定群の割合が θ なら開いていない元の割合は …）はすでに「仮定→結論」の形に近いので、数を引数にする。
- 確かさ：主張は確かめた。`b⁻⁴`、`8` の内訳は推測。

**A3. 〔F1〕箱と長さの数：`b^26`、`b^27`、`b^(6n+2)`、`b^(6n)`、`b^(37n)`、`b^(134n)`、`b^(270n²)`、`b^(6n²)R²`、`b^(23ϱ)`**
- 場所：`Setup.lean:400`（`frameBoxRadius = b ^ (37 * 𝔰.n)`）、`:418`（`residueDomain`：`‖w v‖ ≤ b ^ 26`）、`:433`（`IsResidueDomain.norm_le`：`b ^ 26`）、`:465`（`IsBoxPartitionOfUnity.mem_frameBox_besselLength`：`frameBox (b ^ 27 * besselLength (y v))`）、`Packing.lean:82`（`≤ b ^ 26`）、`:108, :125, :298, :371, :462`（`besselLength … ≤ b ^ (6 * 𝔰.n + 2) * R`、5 回）、`:380, :469`（`(b ^ (6 * 𝔰.n ^ 2) * R ^ 2) ^ finrank ℝ V`）、`:301`（`(N * (frameBoxRadius * R))⁻¹`）、`:239`（`b ^ (23 * 𝔰.ϱ)`）、`Terms.lean:554`（`b ^ (134 * 𝔰.n)`）、`:577`（`b ^ (270 * 𝔰.n ^ 2)`）。
- 出どころ（証明かコメントで確かめた）：
  - `27 = 26 + 1`：枠ベクトルは ϱ+1 ≤ b 個の直交ベクトルの和で、係数が `b^26` 以下（`RemainingTerms/Box.lean:307` のコメント）。
  - `37n`：`27 + 6n + 2 ≤ 37n`（`Packing.lean:113` のコメント）。
  - `134n = 37n + 37n + 60n`：二つの枠ベクトルの長さと `N ≤ b^(60n)`（`Terms.lean` の証明）。
  - `270n²`：`(l + 134 n l)·2 ≤ 270 n²`（行列式を `l^l` 個の積で押さえる。同上）。
  - `23ϱ`：`|κ_v| ≤ b^23`（`IsAdmissible.abs_realM_le`）の ϱ 乗（推測）。
  - `6n+2` と `6n`：`InCut` と `scaledBesselLength` の定義（`Bessel/Basic.lean`）。出どころは読んでいない。
- 直し方：`cutRadius := b^(6n+2)`、`residueRadius := b^26` のように名前を付け、`frameBoxRadius` を「`b · residueRadius · cutRadius` 以上の数」として導く。`IsNear.norm_frameProducts_le` は「`N · frameBoxRadius²` 以下」と書けば 134 が消える。
- 確かさ：上に書いた通り。

**A4. 〔F1〕`AmplitudeSums.lean` の指数：`r³f`、`3r³f`、`2r³f`、`12n³rf`、`400r²`、`k³f`**
- 場所：`:231`（`… ^ (𝔰.r ^ 3 * numInfPlaces E)`、`2 * b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E)`）、`:321–392`（`IsDecayMajorant` を使う 4 補題。`2 * (𝔰.r ^ 3 * numInfPlaces E)`）、`:421` `cut_exponent_le`（`12 n³ r f + 1 + 400 r² f + 2 k f + k³ f ≤ 2 r³ f`、仮定 `12 n³ + 500 ≤ k < r`）、`:457`、`:495`、`:543`（`classCutoffSumBound`）。結論 `.ofReal (S.unipotentCovolume * (S.b ^ (𝔰.k ^ 3 * numInfPlaces E))⁻¹ / 2)` は `:495`、`:642`、`:755 (c)` に 3 回。
- 出どころ：`:527` のコメントが筋を説明している（「各素点で長さの `3i` 乗の余裕、i = r³f。γ⁻¹y での `i` 乗が和を収束させ、y で展開し、残りの `2i` 乗が `b^(−2i)` を稼ぐ」）。`cut_exponent_le` が損と得の勘定。`3 r³ f` と `400 r²` は `IsDecayMajorant`（`Bessel/Basic.lean:971`）の仮定。
- 直し方：`i := r³ f` を定義にし、「切断の誤差」`ν b^(−k³f)/2` に名前を付ける。三つの主張が同じ量を言っていることが見えるようになる。
- 確かさ：コードを読んで確かめた。

**A5. 〔F1・F4〕`IsAdmissible` の `b^(11kf)`、`(M/b⁶)^(kf)`、`1 + b⁻⁹` と、その出どころ**
- 場所：`Setup.lean:539–558`、`FillingAdmissible.lean:615`（`|log(𝒟_main/𝒟_id) − (f k (log M − 15/2 log b) + log(d (k−1)!^f))| ≤ f k log b / 4`）、`:679`、`Terms.lean:515`（`tailScale ^ 44 * 𝒟_id ≤ 𝒟_main`）。
- 出どころ（主張からの算術）：比は `(M b^(−15/2))^{kf} · d · (k−1)!^f` を `b^(±kf/4)` 倍したもの。下は `M ≥ b^19`、`d ≥ 1` で `19 − 7.5 − 0.25 = 11.25 ≥ 11`。上は `d (k−1)!^f ≤ b^(5kf/4)`（`:194`）で `−7.5 + 0.25 + 1.25 = −6`。`44 = 4·11`（`tailScale = b^(kf/4)`）。`1 + b⁻⁹` は質量の比の誤差 `(2ϱ+1)·2/2^ϱ` と `2f·2/N` の和（`FrameMass.lean:60, :71`）。
- 直し方：`IsAdmissible` には「比が区間に入る」ことだけでなく、区間の端がどこから来るか（M の範囲、d の範囲、`−15/2`）が読める形を残す。少なくとも `11` と `6` を名前のある指数にする。
- 確かさ：主張を読んで算術で確かめた（Lean では確かめていない）。

**A6. 〔F1・F4〕`Filling` のフィールドに、ほかのフィールドから出るものがある**
- 場所：`Setup.lean:95–150`。
- 何が起きているか：`le_levelPrime : b^10 ≤ p_i` と `levelPrime_le : p_i ≤ b^11` から `b^20 ≤ M ≤ b^22` が出るのに、より弱い `le_M : b^19 ≤ M`、`M_le_b_pow : M ≤ b^23` が別のフィールド。`one_le_b` は `thousand_le_b` から、`thousand_mul_le_k` は `pow_le_k` から、`pow_chain` の三つは `ten_pow_five_le_varrho` と `pow_le_k` から出る。
- 直し方：補題にする。A5 の `19`、A3 の `23` がどこから来たかも、そのとき読めるようになる（`19`、`23` は緩めた値）。
- 確かさ：算術で確かめた（Lean では確かめていない）。前回 `Filling` は見てあるとのことなので短く。

**A7. 〔F1〕型の中の数 `6ϱ+13`、`3ϱ+6`**
- 場所：`Moments.lean:826, :879, :943`。`PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)` が三つの補題の引数にそのまま 3 回。docstring は「3ϱ+6 個の双曲対と k − (6ϱ+13) 個の直交ベクトル」。
- 直し方：`S.IsFillingData T F` の側に型を持たせるか、略記を定義する。
- 確かさ：確かめた。数の出どころは読んでいない（`MainTerm` 側）。

**A8. 〔F1〕`FrameMass.lean` と `Terms.lean` のほかの数**
- `FrameMass.lean:118`：`(unitSphereMass l v)⁻¹ ≤ D.x ^ (18 * l)`。`:46`：`≤ 2 / N`。`Terms.lean:495`：`e ≤ 10^5 * n^9 * f ⇒ b^e ≤ tailScale`。`:544`：`C ≤ 10^5 ⇒ C n² ≤ n³`。`SquareExpansion.lean:338`：`40 ≤ k f`。`:641`：`M / b ≤ p_i²`。
- 出どころ：`C n² ≤ n³` は `ϱ ≥ 10^5`。`M/b ≤ p_i²` は `p_j ≤ b^11 ≤ b·p_i`。ほかは読んでいない。
- 確かさ：主張は確かめた。出どころは一部推測。

**A9. 〔F1（良い例）〕`unipotentOrder`**
- `Setup.lean:505`：`M ^ (f * (ϱ * (2k + 2ϱ + 1)))`。`ReducedGroups.lean:355` `card_freeEntry_besselIndex`（自由な成分の数が `ϱ(2k+2ϱ+1)`）と `:375` `card_reducedImage_besselU` が出どころを言っている。数に意味が付いている例。ただし定義は式のまま（B4 を参照）。

### B. 定義の形

**B1. 〔F5〕ポアンカレ写像が七段ある**
- `cutBessel`（`PoincareSeries.lean:266`）→ `poincareBasisSeries_spec`（級数が形式であること、`:513`）→ `poincareBasisForm`（`:553`）→ `poincareMap`（`:565`）→ `coe_poincareMap`（＝`poincareSeries`、`:577`）。別に `Data.poincareAt g t`（`UpperBound/Objects/PoincareMap`、周期を表す形式）→ `exists_poincareAt_eq_poincareMap_comp`（`SeriesPeriod.lean:727`）→ `besselPoint`、`besselForm`（`:765, :769`、`choose`）→ `Data.poincare`（`:775`）→ `poincare_eq_poincareMap_comp`（`:781`）→ `scaledPoincare`（`SpanningTheorem.lean`）。
- 座標も二段：`Fits.sourceFormCoords`（`PoincareSeries.lean:1010`）と `Data.sourceFormCoords`（`FillingAdmissible.lean:112`。中心の元 `latticeScale 0` での平行移動を前に付ける）。
- 何が分かりにくいか：`Data.poincare` の定義は「`choose` で取った点と線形形式での `poincareAt`」で、級数であることは定理。読む側は「ポアンカレ写像＝級数」と思って読むので、定義と説明が逆。
- 直し方：`Data.poincare := filling_fits.poincareMap ∘ sourceFormCoords` を定義にし、「周期を表す」を定理（`∃ g t, poincare = poincareAt g t`）にする。`besselPoint`、`besselForm` は要らなくなる（外で使われていなければ。使われ方は確かめていない）。
- 確かさ：定義と主張は確かめた。置き換えの影響は未確認。

**B2. 〔F2・F7〕同じ (g₀, t) が四回 `∃` され、最後に `choose`**
- `BesselFormula.lean:398` `exists_besselFn_eq_integral`（`∃ (g : GInf E ε) (t : … →ₗ[ℂ] ℂ), …`）、`SeriesPeriod.lean:294` `exists_dotProduct_besselFn_eq_integral`、`:651` `exists_integral_poincareSeries_eq_period`、`:727` `exists_poincareAt_eq_poincareMap_comp`、そして `:765, :770` の `choose`。
- 同じ鎖で `besselMeasureFactor`（`BesselFormula.lean:242`）は「Rewritten … to give the value explicitly」で定数を名前にしたのに、次の定理の docstring は「whose normalisation is absorbed in `t`」。つまり名前を付けた定数がまた `∃` に吸い込まれている。
- `SeriesPeriod.lean:577` `exists_integral_besselMeasure_eq_sum`：`∃ volJ' : ℝ, volJ' ≠ 0 ∧ …`（J' = R(𝔸_f) ∩ J の体積のはずの定数が名無し）。
- 直し方：g₀（局所のベッセル関数の積分表示の基点）と t を、局所の定義から組み立てた名前のある対象にする。`volJ'` は `Y.besselFin ⊓ stdPrincipalLevel` の測度として書く。
- 確かさ：主張は確かめた。g₀、t が局所でどう決まるか（`Lib` 側）は読んでいない。

**B3. 〔F4・F5〕`IsResidueDomain` と `IsBoxPartitionOfUnity`：実例が一つずつしかない抽象**
- `IsResidueDomain D`（`Setup.lean:429`、3 フィールド）：条件 2（可測、`‖w v‖ ≤ b^26`）＋「一意に平行移動できる」を計算の形にしたもの 1（`add_mem_spec : l.val + w ∈ D ↔ l = S.residueShift D w`）。実例は `residueDomain` だけ（`RemainingTerms/Box.lean:152` `isResidueDomain_residueDomain`）。
- `IsBoxPartitionOfUnity c ω`（`Setup.lean:458`、5 フィールド、全部条件）：可測、`ω y ≠ 0 → y v ∈ frameBox (b^27 * besselLength (y v))`、`tsum_mul_eq_one`（「𝖴⁰ の剰余類ごとの和が 1 の重み a なら `∑ a γ * ω(γ y) = 1`」）、`ω ≤ 1`、`besselFixer` 不変。実例は `reducedIndicator` だけ（`Packing.lean:93`。フォルダ外の利用 `RemainingTerms/SchurTest.lean:305`、`Size.lean:496` も `isBoxPartitionOfUnity_reducedIndicator c` を渡している）。
- しかも `reducedIndicator`、`classCutoff`、`boxedPoints` は `residueDomain` を直に使って定義されている（`Setup.lean:451, :677`、`Box.lean:216`）。一般の D や ω は主張の仮定にしか現れない。
- `tsum_mul_eq_one` は「ω の平行移動は 𝖴⁰ を法として和が 1」という意味を、証明で使う形（任意の重み a）で書いたもの。
- 直し方：どちらかに寄せる。(i) 抽象を消して `reducedIndicator` についての補題にする。(ii) 抽象を残すなら、`classCutoff` を「`IsResidueDomain` をみたす D」を引数にして定義し、`b^26`、`b^27` を引数にする。`tsum_mul_eq_one` は「`{γ | γ y ∈ supp ω}` は 𝖴⁰ の剰余類一つで、そこで ω = 1」と書く方が読める（`IsResidueDomain.exists_mul_mem_reducedPoints_iff_rightCoset`、`ReducedPoints.lean:589` がその形）。
- 確かさ：確かめた（フォルダ外の利用は grep で見た範囲）。

**B4. 〔F7〕定義が意味でなく計算結果や証明の都合で書かれているもの**
- `residueDomain := orbitMinima levelMultiples {w | ∀ v, ‖w v‖ ≤ b ^ 26}`（`Setup.lean:417`）。`orbitMinima`（`:410`）は「標準ボレル空間の実数への埋め込み `embeddingReal` の値が軌道の中で最小の点」。意味は「M𝓞_E を法とする代表系で、成分が `b^26` 以下」。
- `residueShift D w := ∑ᶠ l, if l.val + w ∈ D then l else 0`（`:423`）。一意な平行移動を有限和で書いたもの。
- `reducedChar s := ∑ᶠ z ∈ {z | ∃ k, k ∈ besselU ∧ reduction k = s ∧ unipotentChar k = z}, z`（`Moments.lean:733`）。「s に還元される 𝖴 の元での指標の値（無ければ 0）」を、値の集合の有限和で書いたもの。
- `chosenResidueNat p t := ∑ n ∈ range p, if (n : ResField) = t then n else 0`（`Climbing.lean:83`）。剰余の代表の自然数。
- `topFrameIndex x y := sInf {a | ∀ b > a, x b = 0 ∧ y b = 0}`（`Climbing.lean:690`）、`firstNormOnePairIndex γ`（`Nat.find`、`:1312`）。
- `classFixerCutoff c := (exists_cutoff_classUnipotent …).choose`（`Setup.lean:670`）、`weylBesselEquiv := exists_weylBesselEquiv.choose`（`PoincareSeries.lean:994`）、`besselPoint`、`besselForm`（B1）。
- `unipotentCovolume`（`Setup.lean:264`）、`sourceDim`（`:491`）、`unipotentOrder`（`:505`）、`scaledSiegelConst`（`:510`）、`siegelConst`（`:273`）：どれも閉じた式で定義し、意味（余体積であること、次元であること、Ū の位数であること）は後の定理（`CutoffIntegral.lean:747`、`PoincareSeries.lean:1030`、`ReducedGroups.lean:375`）。`sourceDim` の docstring は「源の形式の空間の次元」だが、それが成り立つのは `Fits` のもとでだけ。
- 直し方：有限和や `sInf` の定義は、数学の文（「…をみたす唯一の元」「最小の添字」）を docstring の一行目に書き、定義の形は実装として注記する。`unipotentCovolume` は「行ごとの格子の余体積の積」（`unipotentCovolume_eq_prod`、`CutoffIntegral.lean:422`）で定義した方が式の出どころが読める。
- 確かさ：確かめた。

**B5. 〔F7〕`_spec` で束ねた補題が 26 個**
- `classFixerCutoff_spec`（`Setup.lean:686`）、`classCutoffSumBound_spec`（`AmplitudeSums.lean:555`）、`poincareBasisSeries_spec`（`PoincareSeries.lean:513`）、`hermitianRowVector_spec`、`frameEichler_spec`、`integralUnitaryLift_spec`（`BesselLevelStructure.lean`）、`middleClassBlock_spec`（`CutoffIntegral.lean:191`）、`classEichlerElement_spec`、`classUnipotentFrameQuotient_spec`（`ReducedPoints.lean`）、`unitriangularLift_spec`、`splitInvAdjoint_spec`、`chosenPlaceIdempotent_spec`、`glueInvAdjoint_spec`（`ReducedGroups.lean`）、`chosenResidueSum_spec`、`pairedResidueLift_spec`、`liftAboveM_spec`、`singleResidueLift_spec`、`topFrameIndex_spec`、`firstNormOnePairIndex_spec`（`Climbing.lean`）、`linkPairOfSource_spec`、`movedFrameCoords_spec`（`Link.lean`）、`nonpositiveFrameCoordinates_spec`（`Terms.lean`）、`firstFrameScalar_spec`（`SquareExpansion.lean`）、`besselMeasureFactor_spec`（`BesselFormula.lean`）、`classPointCorrection_spec`、`principalLevelFactors_spec`（`SeriesPeriod.lean`）。
- 目立つもの：
  - `classFixerCutoff_spec` の最初の連言 `S.classCutoff c = S.classFixerCutoff c * S.reducedIndicator` は `classCutoff` の定義そのもの。
  - `firstNormOnePairIndex_spec` は「指標が合い termDisc = 0 なら胞体の階数がある」という分類の要の定理なのに、名前が `_spec`。
  - `firstFrameScalar_spec` は結論が `let ζ := firstFrameScalar γ; ∃ (hζ : ζ * star ζ = 1) (h_int : …), … ∧ InScalarCoset ⟨ζ, h_int⟩ s`。「階数 0 の項はスカラー倍でベッセル部分群に入る」という定理。
  - `frameEichler_spec` の三つ目の連言 `u.val.val = eichlerMap …` も定義の言い直し。
- 直し方：数学の内容がある `_spec` は内容の名前に戻す（`CharsAgree.hasCellRank_firstNormOnePairIndex` など）。連言はフィールドごとの補題に分ける。
- 確かさ：確かめた。

**B6. 〔docstring と中身の不一致〕定義なのに docstring が定理の文**
- `nonpositiveFrameCoordinates`（`Terms.lean:272`）：docstring「e* 成分のないベクトル t は、ある無限素点で X₀ 部分の長さの N 倍が 0 以下なら枠の張る空間に入る」。中身は `t ∘ 𝔰.besselFrame`。名前も証明の仮定（nonpositive）から来ている。
- `middleClassBlock`（`CutoffIntegral.lean:186`）：docstring「E が 5040 乗根を含み S が admissible とする。`classBasis c` は中央の塊 M でだけ単位行列と違い、`det M` の一般化指数は N^(−f)」。中身は `(classBasis c).val.toBlocks₂₂.toBlocks₁₁`。
- `principalLeviFactor`（`SeriesPeriod.lean:379`）：docstring「V が S に合うとする。k が … なら (1, k) = u * Y.inclX (1, a) …」。中身は `(Y.leviPart ⟨(1, k), hk⟩).2`。
- `besselMeasureFactor`（`BesselFormula.lean:242`）、`singleResidueLift`（`Climbing.lean:933`）、`chosenPlaceIdempotent`（`ReducedGroups.lean:235`）、`classCutoffSumBound`（`AmplitudeSums.lean:543`）も同じ型。
- 逆に `_spec` 側の docstring が「Reconstruction from …」「Component identities from …」「The three reduction identities from …」だけで、中身が読めないもの：`nonpositiveFrameCoordinates_spec`、`principalLevelFactors_spec`、`singleResidueLift_spec`、`chosenResidueNat_cast`、`chosenResidueSum_spec`、`pairedResidueLift_spec`、`liftAboveM_spec`、`chosenPlaceIdempotent_spec`、`besselMeasureFactor_spec`。
- 直し方：定義の docstring は「何であるか」、定理の文は `_spec` 側へ。
- 確かさ：確かめた。

**B7. 〔F4〕`HasAmplitudeBlocks` とその周りの繰り返される仮定**
- `HasAmplitudeBlocks ρ P`（`Moments.lean:96`）は構造体でなく、等式一つの `def … : Prop`。選ぶものは ρ と P、条件は一つ。フィールドの内訳は問題ない。
- ただし、これを使う定理は毎回別に `hρ : ∀ (s : S.ResidueGL) (x y : V), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ`（ユニタリ）を取る（`Moments.lean` に 7 回）。`MomentBounds.lean` では `h_posType : ∀ a b, ⟪u a, u b⟫_ℂ = β (a⁻¹ * b)`（正定値型）が 3 回。
- docstring は「P_s の (c, c') の塊は A(c, s, c')/ν の**複素共役**」。式には `star` がなく、内積の引数の順で共役が入っている。式と文を見比べると迷う。
- 直し方：`IsUnitaryRep ρ`、`IsPositiveType β` に名前を付ける。`HasAmplitudeBlocks` の docstring に「`⟪ρ s P e_y, P e_x⟫` は P_s の (x, y) 成分の共役」と一行足す。
- 確かさ：確かめた。

### C. 型と場合分け

**C1. 〔F3〕「M の上の素点」が `(Σ i : Fin 2, S.chosenPlaces i) × Bool`**
- 場所：`BesselLevelStructure.lean:557` `reduceAboveM`（`if x.2 then (reduceAt …).comp (starRingEnd _) else reduceAt …`）、`:549` `idOrInvAdjoint (b : Bool)`（`if b then S.invAdjoint else 1`）、`Climbing.lean:167` `actionAt`、`:173` `FrameVector w := Bool × {v // v ≠ 0}`、`:181` `vectorFixer`、`:245` `MeetsAt`、`:252` `meetNorm`。この型の式は `Climbing.lean` に 19 回、`BesselLevelStructure.lean` に 4 回。`SquareExpansion.lean:269` では引数名が `isConj : Bool`、`:616` では `∏ _ : S.chosenPlaces i × Bool`。
- 同じ集合が `Frames/FixedLines.lean:65` では `chosenPlacesAndConj : Finset (FinPlace E)`（`Moments.lean:941` で使う）。二つの表し方がある。
- `mem_vectorFixer_false`／`mem_vectorFixer_true`、`reduceAboveM_false`／`_true`、`idOrInvAdjoint_true` のように、Bool の値ごとの補題が並ぶ。
- 直し方：`inductive PlaceAboveM | chosen (w) | conj (w)`（または構造体）にして、`reduceAt`、`action` をその上の関数にする。`FrameVector` は「素点 p と、p を法とした枠の張る空間の 0 でないベクトル」。
- 確かさ：確かめた。

**C2. 〔F3〕二つの素数が `Fin 2`、「もう一方の素数」が `i + 1`**
- `Moments.lean:452`：`∑ s with ∃ t ∈ R̄₀, s (i + 1) = t (i + 1)`。docstring は「p_i でない方の素数 p_(i+1) の上で R̄₀ の元と一致する s」。`:782` `trace_besselTranslate_eq_mul_reducedChar {j} (hs : s j = 1)` を `j := i + 1` で使う。`Pi.mulSingle i t`（`:619, :1078`）。
- 役割の非対称：`fixer`、`IsOpenElement` は `chosenPlaces 0` だけ（`Climbing.lean:276, :302`）。`Filling` の定義では p₀ と p₁ は対称なのに、「開いた元」の議論は p₀ だけ、「良い形式」は両方、という使い分けが型から読めない。
- 直し方：`Fin 2` の代わりに名前のある二値（`.open`／`.other` など役割で）にするか、少なくとも `other i` を定義する。
- 確かさ：確かめた。

**C3. 〔F3〕有限群 `ResidueGL` の二つの形**
- `ResidueGL := ∀ (i : Fin 2) (w : S.chosenPlaces i), GL …`（`Setup.lean:185`）。一方 `reduction_finiteEquiv_iff`、`petersson_poincare` は `stdLevel.reduceFamily (fun w : Σ i, S.chosenPlaces i ↦ …) k = Sigma.uncurry s`（`PoincareSeries.lean:229, :754`）、`reducedImageBesselHEquiv` は `∀ p : Σ i, …, GL 𝔰.κ …`（`ReducedGroups.lean:532`）、`SpanningTheorem.lean` は `D.chosenGL` と `Equiv.piCurry`。
- 直し方：どちらかに統一する。
- 確かさ：確かめた。

**C4. 〔F3〕`if … then … else 0` で書いた主張**
- `amplitudeSum_besselS_one_eq_ite`（`AmplitudeSums.lean:929`）：`= (if c = c' ∧ i = j then S.unipotentCovolume else 0 : ℝ)`。`amplitudeSum_besselS_apply`（`SquareExpansion.lean:449`）：`= if c' = d then ν * M i j else 0`。`tsum_cutBessel_classUnipotent`（`PoincareSeries.lean:336`）、`cutBessel_ratEquiv_mul`（`:278`）、`classWeight`（`SeriesPeriod.lean:513`）、`glueInvAdjoint_spec`、`chosenPlaceIdempotent_spec`、`exists_eichler_classUnipotent`（`ReducedPoints.lean:227`、`if` が三重）。
- 直し方：前の二つは「ν 倍の単位行列」「ν • M を c' の所に置いた行列」と行列の等式で書ける。`cutBessel` は `cutBessel_eq_mul_indicator`（`PoincareSeries.lean:618`）の形（指示関数との積）を定義にする方が読める。
- 確かさ：確かめた。

### D. 重複

**D1. 〔F5〕同じ第二モーメントの評価が「作用素の形」と「塊の形」で二度ずつ**
- `(1 + 9/b⁴) 𝒟_main`：`MomentBounds.lean:445` `sum_secondMoment_le`（`secondMoment (amplitudeSum .full univ) {s}` の和）と `Moments.lean:571` `HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le`（`‖P* ρ(s) P‖²` の和）、さらに `SpanningTheorem.lean` の `sum_hilbertSchmidtNorm_scaledPoincare_sq_le`。
- `b⁻¹² 𝒟_id`：`SquareExpansion.lean:659` と `Moments.lean:450`。
- 橋は `hilbertSchmidtNorm_sq_eq_secondMoment`（`Moments.lean:141`）と `hilbertSchmidtNorm_sub_besselTranslate_sq`（`:408`）。
- `secondMoment` の引数は `amplitudeSum .full univ`、`… besselS`、`… besselSᶜ`、`… remainingTerms`、`.cut` 版。別に `linkSecondMoment`（`ℝ≥0∞`、ν² で割らない、`.cut`）。
- 直し方：橋の補題があるので、塊の形だけを定理にし、作用素の形は系として一か所にまとめる。`linkSecondMoment` は `secondMoment` と同じ正規化にする。
- 確かさ：確かめた。

**D2. 〔F5〕旗の共通ベクトルの理論が二つ（E の上と剰余体の上）**
- `PairOccursAt γ c c' a`（`Terms.lean:74`、E の上、γ ∈ T.G）と `PairOccursInColumnsAt P P' μ μ' j`（`Climbing.lean:680`、一般の二つの行列）。docstring（`Climbing.lean:759`）が「`PairOccursAt γ` は `PairOccursInColumnsAt` をこの二つの行列に使ったもの」と言っている。
- 「一段登る」：`pairOccursAt_succ`（`Climbing.lean:776`、`CharsAgree γ`）と `pairOccursInColumnsAt_succ_of_agree`（`:1063`、`Agrees (reduction k)`）。「上まで登る」：`CharsAgree.pairOccursAt_mono`（`:823`）と `PairOccursInColumnsAt.of_le`（`:719`）。
- `CharsAgree`（有理点）と `Agrees`（有限群）も同じ条件の二つの版。
- 直し方：`PairOccursAt` を `PairOccursInColumnsAt (frameImage 1) (frameImage γ)` の略記にし、「指標が合う」を「登れる」という一つの性質（`∀ i, 現れる at i → 現れる at i+1`）にまとめて、二つの場面でそれを示す。
- 確かさ：定義と主張は確かめた。二つの「一段登る」の証明がどこまで同じかは読んでいない。

**D3. 〔F5〕同じ主張の補題**
- `frameImage_mulVec`（`BesselLevelStructure.lean:395`：`frameImage γ *ᵥ x = γ *ᵥ frameImage 1 *ᵥ x`）と `mulVec_frameImage_one_mulVec`（`Climbing.lean:219`：`g *ᵥ frameImage 1 *ᵥ x = frameImage g *ᵥ x`）。左右を入れ替えただけ。
- `orthogonal_isotropicFramePair_iff`（`Link.lean:92`）と `mem_isotropicPerp`（`Link.lean:450`）。後者は前者を `S.ratGram` で言い直したもの。
- ノルムの等式が三つ：`mul_sum_norm_sq_frameImage_mulVec_eq`（`Terms.lean:250`、無限素点ごと）、`norm_sq_middle_part_eq`（`Terms.lean:293`、四つの連言の束）、`mul_dotProduct_comp_indexX₀_eq_sub`（`Link.lean:834`、E の上：`N⟨y₀,y₀⟩ = c' c̄' − N² c_z c̄_z`）。
- `nonpositiveFrameCoordinates t = t ∘ besselFrame`（`Terms.lean:272`）と `movedFrameCoords γ c = (frameImage γ *ᵥ c) ∘ besselFrame`（`Link.lean:854`）。同じ「枠の座標を取り出す」。
- `termDisc` が 0 になる条件：`termDisc_eq_zero_iff_exists`（`Link.lean:899`）、`termDisc_eq_zero_iff`（`:951`）、`disjoint_colSpan_frameImage`（`TermStructure.lean:406`）、`termDisc_pos_or_eq_zero`（`Terms.lean:349`）。
- `tsum_classCutoff_mul_inv_pow_le`（`AmplitudeSums.lean:231`）と `tsum_classCutoff_mul_const_mul_inv_pow_le`（`:438`、定数 A を掛けただけ）。
- `IsBoxPartitionOfUnity.mem_frameBox`（`Packing.lean:104`）と `mem_frameBox_of_classCutoff_ne_zero`（`:122`）。
- `exists_frameImage_eq_of_pairOccursAt`（`Link.lean:148`）と `exists_frameImage_eq_of_normOnePairOccursFrom`（`:174`）。
- `pow_mul_pow_mul_prod_enorm_le`、`pow_mul_prod_enorm_le_majorant`、`pow_mul_prod_enorm_le_bound`（`AmplitudeSums.lean:321–367`）：同じ評価の三つの形。
- 確かさ：主張を読んで確かめた。

**D4. 〔F5〕いくつかの定理をまとめ直しただけの定理**
- `norm_sq_middle_part_eq`（`Terms.lean:293`、直前の四つの補題の連言）、`ker_perpToPositive_and_surjective`（`Link.lean:740`、直前の三つ）、`card_mul_prod_frameMass_le`（`FillingAdmissible.lean:504`、直前の二つの定理の連言で主張も丸ごと再掲）、`mul_star_eq_and_pairOccursAt_of_le`（`Climbing.lean:841`）、`finrank_levelSpace_eq_sourceDim`（`PoincareSeries.lean:1030`、三つの連言で二つ目は `sourceDim_eq_card_mul_finrank` そのもの）、`hasSum_amplitudeSum_of_cutoff`（`AmplitudeSums.lean:755`、(a)(b)(c)）。
- 直し方：束は消して、個々の補題を使う。
- 確かさ：確かめた。

**D5. 〔F5〕同じ空間の別名**
- `isotropicSpan M = colSpan ((frameImage M).submatrix id castSucc)`（`Link.lean:382`）と `flagSpan M j = colSpan ((frameImage M).submatrix id (castLE …))`（`TermStructure.lean:481`）。`isotropicSpan M` は `flagSpan M ϱ`、`colSpan (frameImage M)` は `flagSpan M (ϱ+1)` に当たる（定義から。等式の補題があるかは確かめていない）。
- `isotropicPerp γ`（(A+γA)^⊥、`Link.lean:391`）と `framePerp γ`（(A⁺+γA⁺)^⊥、`TermStructure.lean:75`）、`perpToPositive`（`Link.lean:698`）と `framePerpToX₀`（`TermStructure.lean:90`）、`frameSum`。核と像の定理も対で並ぶ（`ker_perpToPositive`／`ker_framePerpToX₀`、`perpToPositive_surjective`／`range_framePerpToX₀`、`commonIsotropic_le_isotropicPerp`／`commonIsotropic_le_framePerp`）。
- 直し方：`flagSpan` だけにし、A = `flagSpan _ ϱ`、A⁺ = `flagSpan _ (ϱ+1)` と書く。直交補空間も「j までの旗」で一つにできるかもしれない（推測）。
- 確かさ：定義は確かめた。統一できるかは推測。

**D6. 〔F5〕同じ水準の部分群の三つの名前と、行き来の補題の列**
- 標準の基底での `stdPrincipalLevel`（`PoincareSeries.lean:99`）と `stdLevel`、格子の基底での `principalLevel`（`Setup.lean:215`）と `latticeStabilizer`、`unitaryLevel (Ô E) S.ideleM …`（`BesselLevelStructure.lean:691`）、さらに `LocProd T` の上の `unitaryLevel hInt.integers 1 …`（`Moments.lean:883`）。
- 行き来の補題：`mem_stdPrincipalLevel_iff`、`finiteEquiv_mem_latticeStabilizer_iff`、`reduction_finiteEquiv_iff`（`PoincareSeries.lean:217–256`）、`inclXFin_mem_stdLevel_iff`、`inclXFin_mem_stdPrincipalLevel_iff`（`:922, :928`）、`reduction_eq_one_iff`、`principalLevel_eq_unitaryLevel`（`BesselLevelStructure.lean:670, :691`）、`coe_mem_principalLevel_iff_reduction_eq_one`（`ReducedGroups.lean:539`）、`mem_termsOver_reduction_iff`（`BesselLevelStructure.lean:860`）、`mem_principalLevel_iff_mem_termsOver`（`PoincareSeries.lean:691`）、`inv_classPoint_mul_mem_iff`（`SeriesPeriod.lean:202`）、`inclHFin_mem_latticeStabilizer_iff`、`reduction_inclHFin_eq_one_iff`（`Climbing.lean:482, :507`）。
- 直し方：どの基底で考えるかを一つに決め、もう一方は `finiteEquiv` での像として定義する。
- 確かさ：主張は確かめた。

**D7. 〔F5〕`classCutoff` の「和が 1」「積分が ν」が形を変えて何度も**
- 和：`classFixerCutoff_spec`（𝖴⁰、`Setup.lean:686`）、`tsum_classCutoff_eq_one`（𝖴_c、`Packing.lean:141`）、`tsum_classCutoff_ratToInf_mul_eq_one`（σ でずらす、`AmplitudeSums.lean:692`）、`tsum_classCutoff_realHomeomorph`（`Fits` の側、`SeriesPeriod.lean:227`）。
- 積分：`lintegral_classCutoff_eq_measure`（`CutoffIntegral.lean:335`）、`lintegral_classCutoff_eq_unipotentCovolume`（`:747`、`ℝ≥0∞`）、`integral_classCutoff_eq_unipotentCovolume`（`AmplitudeSums.lean:709`、複素数値）、`lintegral_classCutoff_mul_prod`（`AmplitudeSums.lean:159`）。
- 直し方：「`classCutoff c` は 𝖴_c(M) についての `IsCutoff`」という一つの主張にして、ほかはそこから導く。
- 確かさ：主張は確かめた。

**D8. 〔F5〕アイヒラー写像を二度作っている**
- `frameEichler`（`BesselLevelStructure.lean:448`、一般の環、`TraceOne.element`）と `classEichlerCorrection`／`classEichlerElement`（`ReducedPoints.lean:132, :163`、E の上、5040 乗根から作った `quadraticPeriod`、水準 M）。等長性も `frameEichler_isometry` と `conjTranspose_eichler_mul_mul`＋`classEichler_isometry` の二系統。使う所は `exists_eichler_mem_latticeStabilizer`（`Climbing.lean:955`）と `exists_eichler_classUnipotent`（`ReducedPoints.lean:227`）。
- 確かさ：定義は確かめた。一つにできるかは未確認。

### E. 名前

**E1. 〔F6〕「cut」が三つの意味**
- `FullOrCut.cut` ＝ 切断したベッセル関数 W♭（`InCut` の外で 0）。
- `classCutoff`、`IsCutoff` ＝ 群の作用についての和が 1 の重み（商の上の積分を書くため）。
- `cutBessel`（`PoincareSeries.lean:266`）＝ `classCutoff` を掛けて剰余類に制限した関数。**中身は `besselFn .full`**。冒頭の説明も「Only the full (not the cut) function is used」。
- `boxedPoints` の docstring「lie in the cut」は `InCut`。
- 直し方：`cutBessel` を `classBesselTerm` など、`classCutoff` を `classWeight` 系の名前にする（`SeriesPeriod.lean:513` にすでに `classWeight` があるので整理が要る）。
- 確かさ：確かめた。

**E2. 〔F6〕h_c、𝖴⁰／U₀、Λ、κ が別のものを指す**
- h_c：`Setup.lean` では `classRep c`（S.GFin の元）、`SeriesPeriod.lean` の冒頭と docstring では `h.classPoint c`（`Gf E 𝔰.BesselIndex` の元で `ψ⁻¹(ι(η)⁻¹ classRep c)`）。同じファイルの `U_c` の説明は「h_c⁻¹ u h_c ∈ J」。
- `Setup.lean` の 𝖴⁰ は `besselU0`（枠を固定する部分群）。`TermStructure.lean` の docstring の「unipotent group `U₀`」は `besselU` 全体（例：`:717` `mulVec_mem_isotropicSpan_one {u} (hu : u ∈ besselU)` の docstring が「An element `u` of the unipotent group `U₀`」）。`Moments.lean:729` には `Ū₀`。
- Λ：`frameScaleProd`（`Setup.lean` の docstring）、リンクの部分加群（`termsOfLink (Λ : Submodule …)`、`Setup.lean:781`）、格子 Λ₀（`classCoord` の docstring）。
- κ：添字集合 `𝔰.κ` と実数 κ_v = `realM v`（docstring が「no relation to the index set κ」と断っている）。`realM` という名前は中身（M·v(ϖ)/(2πi)）を表していない。
- ベッセル部分群の像：R̄₀（`Moments`、`MomentBounds`）、R̄（`ReducedGroups`）、S̄（`FillingAdmissible.lean:518`「`|S̄| |Ū| n_X c_S`」）。群そのものは `besselS`、R、R₀。
- 小行列式：D_l（`Terms`、`Link`）、δ_l（`TermStructure`、`MomentBounds`）、δ と δ'（`Link.lean:895`）。`termDisc` は gr(γ)（`TermStructure`）、𝗀(γ)（`Terms` の冒頭）。
- 添字：docstring は e₁,…,e_ϱ（1 から）、コードは 0 から。`basisScale` の docstring（`Setup.lean:229`）は「κ_v^(ϱ−a+1)（a = 1,…,ϱ）」、`basisScale_besselFrame`（`:283`）は「κ_v^(ϱ−a)（a = 0,…,ϱ）」。`SquareExpansion` は「first frame vector e₁」＝ `besselFrame 0`。
- 確かさ：確かめた。

**E3. 〔F6〕`Fits` の仮定の名前が `X` と `h`、引数の列が 81 回**
- `PoincareSeries.lean` では `X : S.Fits V l kw Y η fitScale fitChange`、`BesselFormula.lean`、`SeriesPeriod.lean` では `h : …`、`weylBesselEquiv` と `sourceFormCoords` だけ同じファイルの中で `h`。一方 X₀、`D.X 0` は空間。
- `S.Fits V l kw Y η fitScale fitChange` は三つのファイルに 24 + 24 + 33 回。
- 直し方：束ねた構造体（V、l、kw、Y、η、fitScale、fitChange と条件）にして一つの変数にする。
- 確かさ：確かめた（回数は grep）。

**E4. 〔F6〕指標の名前が六つ**
- `selfDualChar`（x ↦ ψ_f(−x/ϖ)）、`unipotentChar u = selfDualChar (M⁻¹ σ(u))`（`Setup.lean:766`。**S.GFin 全体の関数**で、指標になるのは 𝖴 の上だけ。`TermStructure.lean:757` の docstring も「The function ψ_U … is multiplicative on …」）、`reducedChar`（有限群の上、外は 0）、`reducedCharMean`、`besselChar`（`BesselFormula.lean:281`、R(𝔸) の上、アデール全体の指標）、`Y.unipotentChar`（ψ_U、次数付けの側）、`extendedBesselChar`、無限素点の `wave`。
- 関係：`prod_wave_simpleRootSum_ratToInf`（無限部分 = 有限部分の共役、`BesselLevelStructure.lean:295`）、`besselChar_eq_unipotentChar`（`SeriesPeriod.lean:148`）、`extendedBesselChar_toPlaces_eq_reducedChar`（`Moments.lean:824`）。
- `hj_genericConst : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹` は `SeriesPeriod.lean` の 6 つの主張の引数（grep では 16 行）。「S の指標が ψ_U である」という条件なので、名前を付けるか `Fits` に入れる。
- 確かさ：確かめた。

**E5. 〔F6〕「reduced」「near」「frame」「class」**
- reduced：`reducedPoints`／`reducedIndicator`（グラム・シュミットの係数が代表系に入る点）と `reducedImage`／`reducedChar`／`reduction`（素点を法とする還元）。
- near：`IsNear γ`（箱の点を箱の点に移す項）、`IsNearIsometry`、「second moment near the Bessel subgroup」。
- frame：`frameImage`、`frameProducts`、`frameGram`、`realFrameGram`、`frameMatrix`、`framePair`、`frameSum`、`framePerp`、`frameVector`、`frameBox`、`frameBoxRadius`、`frameScaleSq`、`frameScaleProd`、`frameDisc`、`FrameVector`（剰余体の上のベクトル。`frameVector` とは別）、そして `frameMass`（球面の質量の積。枠とは質量公式を通してしか関係しない）。
- class：`classRep`、`classBasis`、`classCoord`、`classCoordX₀`、`classPoint`、`classSection`、`classUnipotent`、`classUnipotent₀`、`classUnipotentToInf`、`classUnipotentToReal`、`classCutoff`、`classFixerCutoff`、`classWeight`、`classPointCorrection`、`classSum`。`classUnipotentToInf`（`CutoffIntegral.lean:279`）と `classUnipotentToReal`（`SeriesPeriod.lean:218`）は同じ「u ↦ u_∞」の二つの版。
- `identitySecondMoment`、`mainSecondMoment` はモーメントではなく、比べる相手の数（`#R̄₀ · D_X` と `D_X²/(deg · mass)`）。`pairCountScale`、`tailScale`、`scaledSiegelConst` も中身が名前から読めない。
- 確かさ：確かめた。

**E6. 〔F6〕一文字の衝突**
- `M`：水準（`S.M : ℕ`）、行列（`isotropicSpan M`、`flagSpan M`、`middleClassBlock` の M、`besselTranslate_apply` の M）、`le_one_add_nine_mul_of_le_add` の実数 M。
- `N`：素数、`amplitudeSum_mul_inv_apply` の行列 N（`SquareExpansion.lean:507`）、色の数（`ReducedPoints.lean:426`）。
- `b`：S.b、添字、`CutoffIntegral.lean:243` の行列 `b`。`k`：𝔰.k、`latticeStabilizer` の元、`Packing.lean:458` の `k : α → S.Classes`。`s`：有限群の元、歪エルミート行列、R(F_∞) の元。`r`：階数、`ResidueGL` の元（`Terms.lean:155`）、スカラー。`T`：項の集合、中央の形式、素点の有限集合。`W`：ベッセル関数、添字の型（`Climbing.lean:946`）、`SeriesPeriod.lean:327` の関数。`P`：ポアンカレ写像、`Parameters`、行列、素点の集合。`x`：`D.x`。
- 確かさ：確かめた。

**E7. 〔F6〕`Agrees` と `CharsAgree`、`IsStable`**
- `Agrees s`（有限群の元）と `CharsAgree γ`（有理点）。docstring ではどちらも「agrees」。名前から版の違いが分からない。`IsStable T` は「𝖴 の両側からの作用で閉じている」で、何について安定かが名前にない。
- 確かさ：確かめた。

### F. 数の型

**F1. 〔F8〕重みと評価が ℝ・ℝ≥0∞・NNReal を行き来する**
- `classCutoff c : … → ENNReal`。`amplitude` と `cutBessel` では `(…).toReal •`（`Setup.lean:700`、`PoincareSeries.lean:268`）、`amplitudeMajorant` は `ENNReal`、`classCutoffSumBound : NNReal`（`.toNNReal` で作るので、上限が ∞ なら 0 になる。有限であることは `_spec` の証明の中）。
- `unipotentCovolume : ℝ` を `.ofReal S.unipotentCovolume` として使う主張が多数（`AmplitudeSums.lean:163, :466, :499, :647, :770`、`CutoffIntegral.lean:752`）。
- `secondMoment : ℝ`（ν² で割る）と `linkSecondMoment : ℝ≥0∞`（割らない）。`sqrt_secondMoment_compl_besselS_le` の仮定は `linkSecondMoment … ≤ .ofReal (C * S.unipotentCovolume ^ 2)`。
- 個数：`encard`（`ℕ∞`）を `ENNReal.ofReal ((b^(6n²) R²)^finrank)` と比べる（`Packing.lean:379`）。`meetNorm : ℕ` を `genIndex : ℝ` と比べる（`Climbing.lean:1109`）。`relIndex : ℕ`（無限なら 0）を実数の下界と比べる（`IsAdmissible.le_relIndex`）。`ENNReal.ofReal (K.relIndex K' ^ card ι)`（`ReducedPoints.lean:450`）。
- 水準：`M : ℕ`、`ideleM : (𝔸f E)ˣ`、`(S.M : E)`、`(S.M : ℂ)`、`(S.M : ℝ)`、`F.levelUnit`、実数 κ_v = `realM v`。
- `sourceDim : ℕ`、`unipotentOrder : ℕ`、`identitySecondMoment : ℝ`（中身は自然数の積）。
- 直し方：余体積と重みは `ℝ≥0` か `ℝ≥0∞` のどちらかに寄せる。`classCutoff` の値は実際には [0,1] に入るはずなので（`reducedIndicator ≤ 1` だが `classFixerCutoff` は `choose` なので上界は主張にない。確かめていない）、実数値にできるかは要確認。
- 確かさ：型は確かめた。

### G. そのほか

**G1. 〔docstring の繰り返し〕`Moments.lean`**
- 「Let `S` be admissible filling data for a unitary group `G` over the CM field `E`, … let `Ḡ = S.ResidueGL` be the product of the general linear groups over the residue fields at the chosen places above the two level primes … Suppose `HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the conjugate of `A(c, s, c') / ν`, …」という 10 行ほどの段落が、16 個の補題・定理の docstring に入っている（grep で「`HasAmplitudeBlocks`: the block」が 16、「product of the general linear groups over the residue fields」が 18）。結論は最後の一、二行だけ。
- `IsFillingData` の説明（「a large lattice datum with 3ϱ+6 hyperbolic pairs …」）も 3 回。うち三つ目だけ `σ(u)` が `τ(u)` になっている（`:934`）。
- `TermStructure.lean`：「for one `ζ` with `ζ ζ̄ = 1`, … share a vector with leading coefficients `ζ` and `1`」が 5 回、`HasCellRank` の定義の言い直しも何度かある。
- `AmplitudeSums.lean`：「Here `b = S.b`, `n = ϱ + 1`, `r` is the rank of `G₁` and `f` the number of infinite places」が何度もくり返される。`IsDecayMajorant` の説明が 4 回。
- 直し方：前提はセクションの冒頭に一度書き、各 docstring は結論だけにする。
- 確かさ：確かめた。

**G2. 〔構造〕ファイルの中身と題名・置き場所**
- `FrameMass.lean` と `FillingAdmissible.lean` は抽象的な `Filling` ではなく `Data`（証明のデータ）についてのファイル。`SeriesPeriod.lean` も末尾（`:714` 以降）は `Data`。抽象的な主張と、データへの適用が同じフォルダに混じっている。
- 一般的な補題が散らばっている：`orbitMinima`（`Setup.lean:410`）、`tsum_integral_apply`、`tsum_mul_inv_pow_le_of_layers`、`lintegral_mul_eq_of_isCutoff`（`AmplitudeSums.lean`）、`mulEquivOfKerEq`、`unitriangularEquiv`、`card_unitriangular`（`ReducedGroups.lean`）、`rank_conjTranspose_eq`、`colSpan_fromCols`（`Link.lean`）、`tsum_le_of_encard_range_le`、`tsum_le_relIndex_pow_mul`、`existsUnique_mul_unitriangular_mem`（`ReducedPoints.lean`）、`le_one_add_nine_mul_of_le_add`（`MomentBounds.lean`）、`sqrt_add_le_sqrt_add_sqrt`、`le_apply_one_of_inner_eq`、`scalarIsometry`（`SquareExpansion.lean`）、`dotProduct_prod_integral`、`unitSignEquiv`（`BesselFormula.lean`）、`kroneckerPi_mulVec_prod`（`PoincareSeries.lean`）。
- `finHeadWeight`（`BesselLevelStructure.lean:358`）はこのファイルの題（水準・アイヒラー写像・強近似）と関係がなく、使うのは `MainTerm` と `Frames`（grep で確かめた）。
- `ReducedPoints.lean` は三つの話（アイヒラー元、色分けの数え上げ、簡約された点）。`Climbing.lean` は「剰余の持ち上げ」「U(X₀) の整性」「合わない項は 0」「旗の共通ベクトル」「胞体の階数」の五つ。`Setup.lean` は `Filling`、`IsAdmissible` のほか、群の写像、箱、切断の重み、振幅まで入っている。
- `classBasis`（`BesselLevelStructure.lean:162`）は `Terms.lean:98` の `classCoord` の docstring から参照されるが、定義は別のファイル。`boxedPoints`（`IsNear` の定義に要る）は `RemainingTerms/Box.lean`。
- 確かさ：確かめた。

**G3. 〔構造〕型クラスの仮定が補題ごとにばらばら**
- `[HasPrimitiveRoot5040 E]`、`[WeilData E]`、`[S.IsAdmissible]` が補題ごとに付いたり `omit` されたりする（例：`Moments.lean` では `omit ok in`、`omit ok [WeilData E] in`、`[WeilData E]` の追加が入り混じる）。どの主張がどの仮定に本当に依るのかは、数学として意味がある情報（たとえば全体の第二モーメントだけ `WeilData` が要る）なのに、docstring の「which carries Weil data」と「which contains a primitive 5040-th root of unity」の書き分けでしか分からない。
- 確かさ：確かめた。

**G4. 〔数学の読みにくさ〕`termsOver` と塊の添字の順**
- `termsOver c s c'` は「h_c⁻¹ γ h_c' ∈ K で還元が s」。`petersson_poincare` は `⟪k𝒫a', 𝒫a⟫ = vol * amplitudeSum … c s c' (i, i')`、`HasAmplitudeBlocks` は `⟪ρ s (P e_y), P e_x⟫ = amplitudeSum … x.1 s y.1 (x.2, y.2) / ν`、`besselTranslate` は `star (amplitudeSum … x.1 s y.1 (x.2, y.2) / ν)` を (x, y) 成分に置く。どれも正しいはずだが、(c, c') と (x, y) と内積の左右の対応を追うのに三つの定義を見比べる必要がある。
- 直し方：`amplitudeSum` を「(c,i),(c',i') を添字とする行列」として一度定義し、`P_s` の行列がその共役転置（か何か）であることを一つの補題にする。
- 確かさ：式は確かめた。対応が正しいかどうかは検証済みの Lean に任せており、自分では追っていない。

**G5. 〔数学の読みにくさ〕`unipotentCovolume` が類に依らないこと**
- `unipotentCovolume` は c を引数に取らない実数で、docstring（`Setup.lean:261`、`:746`）が「for every class c it serves as the covolume」。定理は `lintegral_classCutoff_eq_unipotentCovolume`（`CutoffIntegral.lean:747`）。「類ごとの余体積 ν_c があり、それが c に依らず式で書ける」という二段の主張が、定義の時点で一つに畳まれている（B4 と同じ型）。
- 確かさ：確かめた。

**G6. 〔F4〕`IsAdmissible.scaledSiegelConst_le` は結論の不等式**
- `Setup.lean:555`：`scaledSiegelConst ≤ (1 + b⁻¹^9) * mainSecondMoment * besselDegree * openCellConst^f / volÔ^n * (unipotentCovolume * frameScaleProd / card BesselCoord)^2`。証明のデータでは `FillingAdmissible.lean:526` で、質量公式（`FrameMass.lean`）から導く。抽象の側では、この不等式の意味（ジーゲルの質量公式による主項の比較）が仮定の式からは読めない。
- 前回 `IsAdmissible` は見てあるとのことなので、場所だけ。
- 確かさ：確かめた。

---

## 3. ファイルごとの読了状況

すべて「骨組み（冒頭の説明、定義・構造体の全文、すべての定理・補題の docstring と主張）」を読んだ。証明の本体は 0 節に挙げたもの以外は読んでいない。

| ファイル | 行 | 主張 | 補足 |
|---|---|---|---|
| `Setup.lean` | 790 | 全部読んだ | `exists_cutoff_classUnipotent` は結論まで読み直した |
| `BesselLevelStructure.lean` | 1007 | 全部読んだ | `frameEichler_isometry`、`frameEichler_spec`、`reduceAboveM`、`integralUnitaryLift` は元のファイルで確認 |
| `Terms.lean` | 639 | 全部読んだ | `IsNear.*` の二つは証明も読んだ |
| `Link.lean` | 966 | 全部読んだ | `frameDisc_weylElem_mul` は結論まで確認 |
| `Climbing.lean` | 1348 | 全部読んだ | `pairOccursInColumnsAt_top_of_shared`、`topFrameIndex_common` は結論まで確認 |
| `TermStructure.lean` | 880 | 全部読んだ | |
| `ReducedGroups.lean` | 618 | 全部読んだ | `chosenPlaceIdempotent_spec`、`glueInvAdjoint_spec` は結論まで確認 |
| `ReducedPoints.lean` | 703 | 全部読んだ | 冒頭の説明の 3 行（33–35 行目）は読み飛ばした。`classEichler_isometry`、`classEichlerElement_spec` は結論まで確認。`isBoxPartitionOfUnity` は証明も読んだ |
| `Packing.lean` | 546 | 全部読んだ | `mem_frameBox` は証明も読んだ |
| `CutoffIntegral.lean` | 768 | 全部読んだ | |
| `AmplitudeSums.lean` | 991 | 全部読んだ | |
| `PoincareSeries.lean` | 1045 | 全部読んだ | `cutBessel_ratEquiv_mul`、`poincareBasisSeries_spec` は結論まで確認 |
| `SquareExpansion.lean` | 713 | 全部読んだ | 主定理二つは証明も読んだ。`firstFrameScalar_spec` は結論まで確認 |
| `MomentBounds.lean` | 521 | 全部読んだ | `sum_secondMoment_le` は証明も読んだ |
| `Moments.lean` | 1293 | 全部読んだ | 三つの定理・補題は証明も読んだ |
| `FrameMass.lean` | 300 | 全部読んだ | 二つの補題は結論まで確認 |
| `FillingAdmissible.lean` | 772 | 全部読んだ | `IsAdmissible` の instance と `card_besselSystem_le_add_pow` は証明も読んだ |
| `BesselFormula.lean` | 450 | 全部読んだ | `besselMeasureFactor_spec`、`realCoords` は元のファイルで確認 |
| `SeriesPeriod.lean` | 787 | 全部読んだ | `principalLevelFactors_spec` は結論まで確認 |

読めなかった・確かめなかったこと：

- 0 節に挙げたもの以外の証明の本体。したがって「二つの補題の証明がどこまで同じか」「一つにまとめられるか」（D2、D5、D8）は未確認。
- `Lib` 側の定義（`IsCutoff` は見た。`typeKernel`、`HCParam`、`Grading`、`besselGraph`、`conjWeylRep`、`WeylIndex`、`schur`、`eichlerMap`、`heisenbergElem`、`weylElem`、`floorGroup`、`genIndex`、`PlaceData`、`IsFillingData`、`extendedBesselChar` などは見ていない）。
- `IsDiscreteSeriesBessel` の定義（`Bessel/LargeFunction.lean`）は場所だけ確かめた。
- `enough_forms` 自体と、`SpanningTheorem.lean` の先の渡り方。
- 候補の直し方が、フォルダ外の利用箇所にどう響くか（`besselPoint`、`besselForm`、`IsBoxPartitionOfUnity` は grep で一部見ただけ）。
- 算術で確かめた出どころ（A5、A6）は Lean では確かめていない。
