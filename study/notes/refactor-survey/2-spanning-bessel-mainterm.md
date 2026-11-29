# Spanning の Bessel・MainTerm・Multiplicities・SecondMoment：リファクタリング候補（全主張を読む調査）

対象は `/Users/sugakubunka/LEAN_Projects/grh-lean/grh-snapshot/src/New/Spanning/` の Bessel（12）、MainTerm（10）、Multiplicities（2）、SecondMoment（3）の 27 ファイルです。場所はすべてこのフォルダからの相対パスで、行番号はソースの行です。ソースは書き換えていません。

読み方：証明の本体を落とした写し（docstring、定義の全文、定理の主張だけを残したもの）を作業用フォルダに作り、27 ファイルとも最初から最後まで読みました。写しで主張が途中で切れた 7 か所（`lintegral_indicator_mul_enorm_sq_le`、`norm_floorForm_zero_div_massRatio_le`、`integrable_and_integral_sum_update`、`sieve`、`gramScalar_mul_headDensity`、`prod_bandLimit_eq_gram`、`mul_sum_norm_sum_cosetAmplitude_sq_le`）はソースで結論まで読みました。証明は、数の出どころや使う道具を確かめるために次のものだけ読みました：`exists_besselSystem`、`sieve` の冒頭、`trace_mul_tupleIdem_eq`、`trace_heckeOnGood_eq`、`det_rallisOnGood_eq`、`finrank_goodForms_inf_eigenPart_eq`、`targetDim_eq_finrank_goodForms_spaceW`、`isSpread_goodPoincare`、`re_coeff_one_sub_goodIdempotentAbove_le`、それと Reduction/ShortAndEnough.lean の `enough_forms` の周辺。

確かさの書き方：「確認済み」は定義や主張（上に挙げたものは証明も）を読んで確かめたもの、「推測」は名前・docstring・算術からの推測です。件数は固定文字列の grep で数えた行数で、docstring の行も含みます。前回の報告（`spanning.md`）の候補番号は「前回 n」と書きます。

---

## 1. 筋のまとめ

### (a) Bessel：実素点のベッセル関数と開胞体の評価

**対象**（Average.lean）。ベッセル群 R = 𝖴 ⋊ H を、G₁ × U(κ) の部分群 `Shape.besselGraph`（(g, h) で (embedH h)⁻¹ g ∈ 𝖴 となる組）として持ち、測度 `besselGraphMeasure`（du dh）を載せます。ベッセル関数は
`besselAverage l rep x v y = ∫_R c_λ(x⁻¹ s y) π(s)⁻¹ v ds`（:158）
で、被積分関数 `besselIntegrand`（:152）は `l.dsCoeffInFrame (x⁻¹ * (s.1.1 * y)) • wave (-simpleRootSum s.1.1) • (besselValueRep rep s.1.2⁻¹).1 v` です。

**段 1：停留点**（LargeFunction.lean）。
- `IsSteep.exists_stationary_point`（:404）。仮定：l は steep（境界 B ≥ 1）、u の最低 K 型は一つの座標で a、ほかで 0、`3 * B + a ≤ b ^ 2`、`8 * 𝔰.n * 𝔰.r ≤ b`、l と u は `HasLargeGap excess`、成分は L 以下、`10 ^ 12 ≤ β`、`𝔰.r + 𝔰.k + L ≤ β`、`10 ^ 30 * ((𝔰.r + 𝔰.k) ^ 2 * β.log) ^ 3 ≤ excess`。結論：`∃ x, besselLength x ≤ b ^ (5 * 𝔰.n) ∧ vol{s ∈ R | ‖x⁻¹ s x − 1‖ ≤ 1} ≤ β ^ (20 * (𝔰.r + 𝔰.k) ^ 2) * ‖周期‖`。周期は `∫_R l.laplaceIntegrand u (besselPairHom x) (σ − conj σ)`。
- x は、位置（`IsPosition`）を標準の枠に運ぶ点です：`IsPosition.exists_mul_eq_frameCols_and_besselLength_le`（:244）が `besselLength x ≤ 8 * 𝔰.n * (√𝔰.r * M)` を与え、`mul_sqrt_mul_pow_le_pow`（:378）が `M = (3B + a)^(2n)` のとき `b ^ (5 * 𝔰.n)` 以下であることを示します。
- 平均の性質：`integrable_besselIntegrand`（:572）、`besselAverage_mul`（:585、W(sy) = π(s)W(y)）、`isBesselFunction_besselAverage`（:607）、`convolve_besselAverage`（:627、e_λ = deg·c_λ で再生される）、`formalDegree_mul_integral_norm_sq_besselAverage`（:703、deg‖W‖₂² = ⟪v, W(x)⟫）、`besselBallVolume_le_of_period`（:754、周期の下界を「球の体積 ≤ P·deg·‖W‖₂²」に直す）。

**段 2：減衰と切断**（CutTailBound.lean）。
- `scaledBesselLength_pow_mul_enorm_besselAverage_le`（:163）：`besselLength x ≤ b ^ (5n)`、`i ≤ A` のとき `scaledBesselLength y b ^ i * ‖W y‖ ≤ ∫_R (2/‖x⁻¹ s y‖)^(9r²) ds`。
- 切断：`besselCutoff R t = max 0 (min 1 (2 − 2t/R))`（:218）、`besselCut b F y = besselCutoff (b ^ (6n+2)) (besselLength y) • F y`（:233）。
- `besselAverageMajorant_spec`（:369）：F = c·W、‖F‖₂² = |I| のとき、(F, F♭) に `IsDecayMajorant`（`a ∫ w ≤ b ^ (400 r²) |I|`）。
- `IsDecayMajorant.lintegral_sq_besselCut_sub_le`（:293）：`‖F♭ − F‖₂² ≤ (b⁻¹ ^ (r³ f))² |I|`（b ≥ 2、r ≥ 100、f ≠ 0）。
- `normalizedBesselAverage_spec`（:453）：正規化した平均 F は `convolve F e_λ = F` で、`IsCutPair b f rep (FullOrCut.select F (besselCut b F))`。

**段 3：Schur の評価**（SchurBound.lean）。
- `derivativeKernel_spec`（:180）：語 w ごとの核 X w（X [] = deg·c_λ、X [] * X w = X w、`‖X w‖₂²/deg ≤ ((r+1)⁴(L+r+1+|w|))^(2|w|)`）で、F * X w が F の右微分。
- `IsBesselFunction.lintegral_enorm_sq_integral_inner_translate`（:266）：`∫ |∫⟪F y, F(y g)⟫|² dg = deg⁻¹ ‖F‖₂⁴`。
- `IsBesselFunction.hasSchurBound_of_convolve_eq`（:319）：`(r+1)⁴ (L + r + 1 + 2n²) ≤ B` なら `HasSchurBound F rep B (deg⁻¹ ‖F‖₂²)`。

**組み立て**（FillingData.lean）。`exists_besselSystem`（:344）が、l = `toHCParam ε (D.paramW v)`（隙間 `D.r ^ 7`）、Schur 表現 `rep` と単位ベクトル e（`exists_unitary_schur_rep` :91）、停留点 x を取り、F = `normalizedBesselAverage`、F♭ = `besselCut D.b F`、J = `Floors.cutBesselLocalCorrelation` として `BesselSystem` を作ります。局所評価 `HasLocalBounds` は Frames の `cutBesselLocalCorrelation_spec` から来ます（Frames は担当外で、主張は読んでいません）。Orthonormality.lean は `BesselSystem.orthonormal`（:123、∫ W_i conj W_j = δ_ij）と、切断側の `IsCutPair.lintegral_sq_inner_cut_le`（:197、∫|⟪v, W♭⟫|² ≤ ‖v‖²）です。

**段 4：開胞体の評価**。
- GramSection.lean：Ω = `Shape.openCell`（Z 可逆で |ξ(Z)| < 1、ξ = Z⁻¹ の右下）。`mem_openCell_iff`（:137）で Ω = {0 < 𝗀(Z)}。γ_Z = `gramSection Z`（:585）は `realFrameGram (gramSection Z) = Z`（:630）を満たす切断で、`exists_eq_mul_gramSection_mul`（:659）が Witt による両側剰余類の標準形 γ = u k γ_Z (u' l)⁻¹。大きさ：`IsBoundedInCell.norm_sectionMatrix_le`（:456）`‖γ_Z‖ ≤ T^18`、微分 `≤ T^25`。
- MeanValue.lean：`lintegral_gramSection_le`（:592）：`∫_Ω c_G 𝗀(Z)^(k−1) ∫∫ f(s' γ_Z s) ds ds' dZ ≤ ∫_{G₁} f`。
- SobolevBound.lean：`lintegral_mul_le_of_frameMatrix_le`（:78、G₁ 上の積分を 𝖴∖G₁ 上の積分で抑える）、`lintegral_gramSection_le_of_hasDerivWords`（:427、`P ^ (550 n²) K`）、`lintegral_gramSection_integral_le`（:625、`HasSchurBound F rep P D` から `∫_{fixerBall (P^20)} ‖∫ φ(y) F(γ_Z (uh)⁻¹ y) dy‖² ≤ P ^ (2000 n²) D ∫‖φ‖²`）。
- OpenCellBound.lean：`isBoundedInCell_of_inv_le_gramDiscReal`（:74）、`gramDiscReal_div_two_le_and_isBoundedInCell`（:114）、`exists_isKernelBound_gramSection`（:614）、`BesselSystem.exists_isOpenCellBound`（:699）：`0 < 𝗀(Z(γ))`、y と γ⁻¹y が `frameBox ρ`、`B ≤ ρ` なら、コンパクト A、確率測度 m、有限測度 ν（質量 ≤ `pairingBoundSq γ X.deg ρ |I|`）、枠を固定する t があって、核 W(γ t z) ⊗ conj W(t z) は L²(ν) → L²(m) で縮小。
- OpenCellPairing.lean：`enorm_integral_pairKernel_cut_le`（:244）：全素点の積で、`‖∫ φ · pairKernel X .cut γ‖ ≤ √(∏_v pairingBoundSq) + ∫ ‖φ‖ ‖pairKernel .full − pairKernel .cut‖`。使い先は RemainingTerms/Size.lean:371（grep で確認）。

### (b) MainTerm：主項の評価

- **類の和 → 軌道の和**（GlobalToLocal.lean）。`exists_amplitudeSum_eq_sum_cosetAmplitude`（:387）：𝒯 = `entrySet` の元が T の外で単数、(c, s, c') の上の項がすべて大胞体（D_0, …, D_ϱ ≠ 0）にあり、リンク Λ の和が 0 でないとき、`∃ t σ k, NamesLink … ∧ amplitudeSum .cut (termsOfLink Λ) c s c' = ∑ p : Fin ϱ → entrySet, cosetAmplitude .cut c s c' (w_{(p,t)} σ)`。
- **軌道の和 = クルースターマン和 × 無限素点の軌道積分**。`IsFillingData.cosetAmplitude_eq_kloostermanSum_smul`（:853）と `scaledOrbitalIntegral_smul_eq_cosetAmplitude`（:930）。KloostermanSum.lean の `besselOrbitalIntegral_besselVector_apply`（:226）は「有限ベッセルベクトルの軌道積分の (a, b) 成分 = vol K(M) × `kloostermanSum x s`」。
- **ジーゲルの公式（上界として）**（SiegelTopBound.lean）。`normDensity_indicator_eq_mul`（:186、密度が「T の外のガウス和の積分」×「T での密度」に割れる）、`enorm_normDensity_le_mul_lintegral_normFiberMeasure`（:433、前者を `(1 + b⁻⁶) volÔ^k` で抑える）、`siegel_sum_le_lintegral_sphere`（:748）：`∑_{z ∈ s} Ψ(…) ≤ (1 + b⁻⁶) · #Classes · siegelConst · (∏_v(|t|_v² − N²))^(k−1) · modulus(π_N)⁻¹ · ∫_{球} Ψ`。まとめが `sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity`（:857）：`∑_i r² ‖∑_p cosetAmplitude‖² ≤ (1 + b⁻⁶) · scaledSiegelConst · Re ∑_{p,q} R p q · lastEntryDensity / massRatio`。
- **篩**。抽象は SieveSystem.lean の `SieveSystem`（:63）と積 `SieveSystem.pi`（:151）。GlobalSieve.lean：片側ポアソン和 `sum_ratPoint_le_mul_add_integral_of_fourier_le`（:420、`∑_t F ≤ volÔ/∏r_v² · (ε M + ∫F)`）、一段 `densitySum_succ_le_mul_densitySum_add`（:735、`densitySum (i+1) ≤ poissonConst i · (densitySum i + 2 ε (∑ Λ)²)`）、全段 `densitySum_le`（:752、`≤ (∏ poissonConst) · (massBound + 2 i Γ ε)`）、周波数の和 `boundsDecay_prod`（:822）と Frequencies.lean の `sum_height_inv_cube_le`（:292、`≤ (64·38·e⁴)^f`）、重みの和 `sq_sum_globalWeight_le`（:1107）、結論 `sieve`（:1149）：`Re ∑_{t∈U} ∑_{p,q} (∏_v bandLimit n) · J_T n ≤ (∏_{i<n} poissonConst i) · ((∏_v (1 + b⁻¹⁰)/deg_v) · mass_T + b^(2403 n⁹ f) · decayConst)`。有限素点側の入力は FiniteSieveSystem.lean の `exists_intermediateGroup_sieveSystem`（:285）で、`‖J 0‖ ≤ (1 + b⁻⁶) / (b^(6k))^#Sg`。
- **エネルギーの評価**（EnergyEstimate.lean）。`IsOpenElement.leadingMinor_ne_zero`（:117、開いた s の上の項は大胞体）、`prod_bandLimit_eq_gram`（:452、∏_v bandLimit n が軌道積分のグラム行列）、`gramScalar_mul_headDensity`（:398、スカラー × headDensity = `normalizingConst` × √(∏(|t|²−N²))^(k−1)、積公式）、`sieve_constant_le`（:303）、`sum_norm_sum_cosetAmplitude_sq_le`（:591）、結論 `linkSecondMoment_isOpenElement_le`（:661）：`linkSecondMoment {termDisc ≠ 0} {s ∈ fixer Sg D ∧ IsOpenElement s} ≤ ofReal ((1 + b⁻⁴) · (b^(6k))⁻¹^#Sg · mainSecondMoment · unipotentCovolume²)`。
- **悪い型はまれ**（BadTypes.lean）。`card_not_isAllowedPolynomial_le`（:50、`≤ (1+M+r) q^(r−1)`）、`one_sub_le_card_allowed_mul`（:141）、`card_not_primitive_mul_le`（:166、`≤ exp(−1/(2r(2r log q + 1)))`）、`prod_le_re_tupleIdem_coeff_one`（:208）、結論 `re_coeff_one_sub_sum_tupleIdem_le`（:232）：`Re (1 − ∑_{good c} tupleIdem c).coeff 1 ≤ f ε + exp(−L)`（`(1+M+2r)/q ≤ ε ≤ 1`、`2r(2r log q + 1) L ≤ f`）。使い先は SpanningTheorem.lean:244 だけです（grep で確認）。そこでは ε = (1 + q₂ + 2r)/p_i、L = 9·logB で、結論は `≤ b⁻⁸/2`。

### (c) Multiplicities：Y₀ と W_j で重複度が等しい

- 対象（HeckeEigensystems.lean）：`offLevelGroup`（選んだ素点で 1 の元）、`sphericalAlgebra`（ℂ[G^M] のうち、どの表現でも `chosenLevel` 固定ベクトルを保つ元）、`heckeAlgebra`（:188、**すべての符号 s と空間 V に一斉に働く作用素の族**で、一つの球関数元から来るもの）、`heckeOperator (w, i)`（:288）、`eigenPart V p`（:302）、`heckeOnGood`（:425、e₀ の像への制限。`commute_heckeAlgebra_principalRep` :404 による）。`exists_hecke_proj_eigenPart`（:333）は「q の部分で 1、有限個のほかの固有系で 0」の Hecke 作用素。
- 主張（EqualMultiplicities.lean）：
  - `trace_heckeOnGood_eq`（:331）：V, V' の符号について `D.paramW` が隙間 `D.gap` を持てば、`trace (heckeOnGood V T) = trace (heckeOnGood V' T)`。
  - `det_rallisOnGood_eq`（:400）：`(rallisOnGood V ϑ j).det = (rallisOnGood V' ϑ j).det`。
  - `finrank_goodForms_inf_eigenPart_eq`（:441）：固有系 q ごとに `finrank (goodForms V ⊓ eigenPart V q)` が等しい。
  - `targetDim_eq_finrank_goodForms_spaceW`（:475）：`D.targetDim = finrank (goodForms (spaceW j))`。
- **示し方は跡公式の比較**です（確認済み、証明を読みました）。`trace_heckeOnGood_eq_sum`（:272）で跡を「良い族 c についての `T · e_c` の跡の和」に分け、`trace_mul_tupleIdem_eq`（:298）で各項を比べます。そこでは、c のどれかが原始多項式（`exists_isPrimitivePolynomial` :61）なので試験関数が一つの分裂素点で尖点的（`isCuspidalAt_convIndicator_tupleIdem`）になり、Lib の `trace_eq_of_isCuspidalAt`（Lib/Adelic/TraceFormula/CuspidalComparison.lean:74）を使います。仮定は「無限素点の数が偶数（`D.f_even`）」「階数 ≥ 2」「`HasLargeGap (10 * card n ^ 5)`」です。
- そこから先は線形代数です：`charpoly_heckeOnGood_eq`（冪の跡）→ `det_heckeOnGood_eq`。ラリスの級数は `exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm`（:214）で一つの Hecke 作用素の行列係数になるので、`det_rallisOnGood_eq`。重複度は射影になる Hecke 作用素の跡、次元は T = 1 の跡です（`targetDim_eq_…` の証明は `simpa [trace_one] using D.trace_heckeOnGood_eq (D.spaceY 0) (D.spaceW j) 1`）。
- 使い先（grep）：`det_rallisOnGood_eq` と `targetDim_eq_…` は Determinant/Chain/NormOfChain.lean:134、`goodForms_inf_eigenPart_eq_bot_of_eq_bot` は Congruences/FitTwistsExist.lean:359。

### (d) SecondMoment：少ない平行移動で張る

- 抽象（FewTranslates.lean）。有限群 Γ が T にユニタリに働き、pr₀ は安定な部分空間への直交射影、B : S → T。
  - `IsNearIsometry A ε`（:155）：すべての U ⊆ S で `dim U − ε dim S ≤ ‖A pr_U‖²_HS`。
  - `IsSpread B η`（:45）：W のすべての部分空間 F（次元の割合 α）に対し、ある s で `dim (B s)⁻¹F ≤ ((1+α)/2 + η) dim V`。
  - `isSpread_of_second_moment`（:324）：`IsNearIsometry (pr₀ ∘ B) ε` と `dim T₀ · ∑_s ‖B* s B‖² ≤ #Γ (1+ε) (dim S)²` から `IsSpread (s ↦ pr₀ s B) (3/2 · ε)`。道具は `sq_sum_hilbertSchmidtNorm_orthoProj_comp_le`（:292、コーシー＝シュワルツ。s ↦ ‖B* s B‖² が正型であること）。
  - `IsSpread.exists_few_le_finrank_iSup_range`（:483）：`0 < ε < 1/16` なら `∃ t, #t · dim V ≤ 5/2 (1 + log (16ε)⁻¹) dim W ∧ (1 − 16ε) dim W ≤ dim ⨆_{s∈t} range (B s)`（貪欲法。一歩で余次元が `1 − 2 dim V/(5 dim W)` 倍、:411）。
- 具体（SpanningTheorem.lean）。`hasAmplitudeBlocks_scaledPoincare`（:178）、`bad_types_rare`（:254）、`isNearIsometry_e₀_comp_scaledPoincare`（:267、誤差 `5 b⁻⁴`）、`sum_hilbertSchmidtNorm_scaledPoincare_sq_le`（:280、`(1 + 9/b⁴) mainSecondMoment`）、`targetDim_le_card_mul_besselDegree_mul_mass`（:101、定符号の `spaceW D.m` で数える。ここに (c) の次元の一致が入ります）、`targetDim_mul_sum_hilbertSchmidtNorm_sq_le`（:298）、結論 `isSpread_goodPoincare`（:349）：`IsSpread D.goodPoincare (3/2 * (8 * D.b ^ 2)⁻¹)`。
- 渡し方（Reduction/ShortAndEnough.lean、確認済み）：`exists_le_finrank_iSup_range_normalizedPoincare`（:415）が `D.isSpread_goodPoincare.exists_few_le_finrank_iSup_range` を ε = (8b²)⁻¹ で使い、分岐した source 形式への制限で失う分（`finrank_biSup_range_le`、`f/(N−1) ≤ b⁻⁸`）を引いて、`enough_forms`（:453）の `#t · dim src ≤ 5 d_T log(1 + 2b²)`、`(1 − 4/b²) d_T ≤ dim` になります。16ε = 2/b² と損失 2/b² で 4/b² です。
- PositiveType.lean の `card_mul_sum_det_eq_zero_le`（:157）の使い先は Unfolding/MomentBounds.lean:389 です（grep で確認。前回は推測でした）。

---

## 2. 候補（重要と思う順）

### A. 数の積み上げ（F1）

**1. ベッセル関数の存在：指数が段ごとに積み上がり、主張に直に書かれている**
- 型：F1
- 場所と中身（確認済み。出どころは主張と docstring、`exists_besselSystem` の証明から）：
  - 停留点の長さ `b ^ (5 * 𝔰.n)`：LargeFunction.lean:253 の `8 * 𝔰.n * (√𝔰.r * M)` に M = (3B + a)^(2ϱ+2) ≤ (b²)^(2n) と `8 n r ≤ b` を入れたもの（`mul_sqrt_mul_pow_le_pow` :378）。`5 * 𝔰.n)` は 8 行。
  - 尺度 `b ^ (6 * 𝔰.n)`（`scaledBesselLength`、Basic.lean:861）：5n に「x⁻¹ s y と y の長さの比」の n を足したもの（`besselLength_div_le_half_norm`、CutTailBound.lean:144）。
  - 切断の半径 `b ^ (6 * 𝔰.n + 2)`：`InCut`（Basic.lean:875）にあるのに、`le_scaledBesselLength`（:868）、`IsCutPair.lt_besselLength_of_ne`（:1053）、`besselCut`（CutTailBound.lean:235、:247、:272）、OpenCellPairing.lean:174・:247 は直書き。`b ^ (6 * 𝔰.n + 2)` は 11 行・3 ファイル、`InCut` は 10 行。
  - 減衰の指数 `9 * 𝔰.r ^ 2`（23 行・2 ファイル）：`lintegral_decay_le_besselBallVolume`（LargeFunction.lean:516、`16 ^ (9 r²)`）、`norm_dsCoeffInFrame_le`（:535、`j + 9 r²`）。
  - `b ^ (50 r² + 1) * 2 ^ M`（CutTailBound.lean:69）→ M = 9r² で `b ^ (99 r²)`（:96、仮定が `hM : M = 9 * 𝔰.r ^ 2` という等式）→ `T ^ (9 r²) * b ^ (99 r²)`（:116）。
  - `b ^ (400 r²)`（`IsDecayMajorant`、Basic.lean:987）= 周期の損 `3 * (20 * (r + k) ^ 2)` + 99 r²。これは `besselAverageMajorant_spec` の仮定 `hm : m + 99 * 𝔰.r ^ 2 ≤ 400 * 𝔰.r ^ 2`（CutTailBound.lean:375）と FillingData.lean:279 の `exponent_add_le_mul_sq_r` から読めます。docstring は「`m ≤ 301 r ^ 2`」と書いていて、99 と 400 の関係が見えません。
  - `3 * 𝔰.r ^ 3 * f`（重みの冪）と `b⁻¹ ^ (𝔰.r ^ 3 * f)`（L² の差）。
  - Schur：`b ^ 5`（`BesselSystem.hasSchurBound`）は `(r+1)⁴ (L + r + 1 + 2n²) ≤ B`（SchurBound.lean:325）に D の不等式を入れたもの（FillingData.lean:399–403）。
  - 停留点：`10 ^ 12 ≤ β`、`10 ^ 30 * (…) ^ 3 ≤ excess`、`β ^ (20 (r+k)²)`。β = b³、excess = r⁷（FillingData.lean:295、:303、:356）。
- 直し方：各補題は「x の長さの界 R_x」「減衰の指数」「損 m」を引数に取る形（「仮定がこれなら結論はこれ」）にし、b の冪は `exists_besselSystem` で一度だけ入れる。FillingData.lean にはすでに D の不等式を集めた補題（`exponent_add_le_mul_sq_r`、`rank_add_le_cube`、`rank_sq_mul_log_le`、`liftWeight_add_columnCount_le`）があるので、そこが「数を入れる所」になります。切断の半径は `InCut` の半径に名前を付けて一か所に。

**2. 開胞体の評価：P の冪の鎖（12 → 18・25 → 85 → 275 → 550n² → 2000n² → 10⁵n⁴）**
- 型：F1
- 場所と出どころ（確認済み）：
  - `‖sectionMatrix‖ ≤ P ^ 12`（P ≥ 8、GramSection.lean:260）、微分 `2 * P ^ 12 / r`（:301）。
  - 半径 `(T ^ 6)⁻¹` の球で界が 2T になる（:340–:399）→ `T ^ 18`、`T ^ 25`（:458。(2T)^12 ≤ T^18、2(2T)^12·T^6 ≤ T^25、T ≥ 4）。
  - `‖k‖ ≤ P ^ 20` のとき対数微分 `≤ P ^ 85`（SobolevBound.lean:214）。
  - 一座標の費用 `2 / (P ^ 8)⁻¹ * (1 + (N (Λ P^85))²) * (2 P²) ≤ P ^ 275`（`N Λ ≤ P ^ 44`、:374）。
  - 実座標は 2n² 個なので `P ^ (550 * 𝔰.n ^ 2)`（:438）。Schur の `P ^ (2|w|)`、|w| ≤ 2n² と合わせて `P ^ (2000 * 𝔰.n ^ 2)`（:636）。
  - `M₀ = M ^ (9n)`、`P = (M₀ ^ 5) ^ n` で `P^(2000n²) · M₀^5 · (M · P^20 · P^20)^(2n²) = M^(93600 n⁴ + 2n² + 45n) ≤ M ^ (10 ^ 5 * n ^ 4)`（`scale_mul_le_pow`、OpenCellBound.lean:478。docstring に内訳あり）。これが `pairingBoundSq` の `(ρ ^ (9n) / 𝗀) ^ (10⁵ n⁴)` です。
  - 関連：`P ^ 20` は 27 行・2 ファイル、`(P ^ 6)⁻¹` は 15 行、`2 * 𝔰.n ^ 2` は 20 行・4 ファイル、`8 * (𝔰.ϱ + 1)` は 10 行、`M ^ (8 * 𝔰.n)`・`M ^ (9 * 𝔰.n)`・`R ^ 5`（OpenCellBound.lean:76、:116、:238）。
- 直し方：`lintegral_gramSection_integral_le` などを「定数 C(P, n)」で述べ、`P ^ 20`（箱の半径）、`(P ^ 6)⁻¹`（球の半径）に名前を付ける。`scale_mul_le_pow` のような「最後に一度だけ具体値にする補題」に数を集める。
- 補足：`HasSchurBound` の語の長さ `2 * 𝔰.n ^ 2`（Basic.lean:923）は、ここの実座標の数 2n²（Sobolev を座標ごとに一回）と一致します。定義からは読めず、SobolevBound.lean:435 を見て分かります。

**3. 篩の誤差：2000n⁹ → 2002n⁹f、120n² → 130n⁹f → 400n⁹f、合わせて 2403n⁹f → (1 + b⁻⁴)**
- 型：F1
- 場所と出どころ（確認済み。`sieve` の証明の冒頭の `let` を読みました）：
  - 無限素点の減衰 `scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7)`（`HasLocalBounds`）と有限素点の `frequencyDecay`（GlobalSieve.lean:106、`… * b ^ (n⁹ f)`）。周波数の和で `decayConst * b ^ (2002 * n⁹ * f)`（`boundsDecay_prod` :827）。これが ε。
  - 重み：切り口 `b ^ (60 * 𝔰.n ^ 2)`（`inv_norm_prod_frameScaleSq_le` :918。`N ≤ b^(60n)` から）→ 積は `b ^ (120 n²)` 以下の整数（:982）→ 最大の重み `b ^ (120 n⁸ f i)`（:1012）→ 和 `b ^ (130 n⁹ f)`（:1050）→ ポアソン定数の下界 `b ^ (−100 n² f)`（:1081）→ 二乗和 `b ^ (400 n⁹ f) · ∏ poissonConst`（:1110）。これが Γ。
  - `sieve` の誤差 `b ^ (2403 * n⁹ * f) * decayConst` は 2nΓε（2002 + 400 + 1）。`2403 * 𝔰.n ^ 9` は 9 行・2 ファイル。
  - EnergyEstimate.lean：`scaledSiegelConst * (…) * decayConst ≤ b ^ (n⁹ f) * (dim * identitySecondMoment * unipotentCovolume²)`（:213）、`(1 + b⁻¹⁰)^f ≤ 1 + b⁻⁹`（:131）、`(1 + u⁶)((1 + u⁹)²(1 + u⁶) + u¹⁰) ≤ 1 + u⁴`（:147）、まとめ `sieve_constant_le`（:303）。
  - ジーゲル側の `1 + b⁻¹ ^ 6`：`b⁻¹ ^ 6` は 35 行・3 ファイル。出どころは `Filling.half_pow_le_inv_pow_six : 2⁻¹ ^ 𝔰.ϱ ≤ b⁻¹ ^ 6`（Unfolding/Setup.lean:119。使用は SiegelTopBound.lean:447、FiniteSieveSystem.lean:84）。
  - 得 `b ^ (6 * 𝔰.k)`：18 行・2 ファイル。`n ^ 6`（21 行）、`n ^ 7`（18 行）は `finHeadWeight (𝔰.n ^ 6)`、`dampedPower (𝔰.k - 𝔰.n ^ 7)`。
  - `dampedPower` の `min 1 r ^ 6`（SieveSystem.lean:40）と Frequencies.lean の `(max 1 ‖Φ v ν‖)⁻¹ ^ 6`（高さの −3 乗）の 6 は同じものです（`frequency_term_le`、GlobalSieve.lean:144 が橋）。
- 直し方：`densitySum_le`（:752）はすでに「`massBound + 2 i Γ ε`」という形です。`sieve` も ε、Γ を引数にした形で述べ、`boundsDecay_prod` と `sq_sum_globalWeight_le` を「ε と Γ の具体値」として別に置く。`1 + b⁻⁶`、`1 + b⁻¹⁰`、`1 + b⁻⁴` は「主項の比の誤差」として名前を付け、`one_add_pow_six_mul_add_pow_ten_le_one_add_pow_four` のような合成の補題を誤差の代数として一か所にまとめる。

**4. 第二モーメントから `enough_forms` まで：5b⁻⁴、9b⁻⁴、b⁻⁸/2、(8b²)⁻¹、3/2、16、5/2、4/b²**
- 型：F1（前回 10・11 の続き。出どころを確かめました）
- 場所（確認済み）：
  - `IsNearIsometry … (5 * (D.b ^ 4)⁻¹)`（SpanningTheorem.lean:269）、`(1 + 9 / D.b ^ 4)`（:284、:302）、`(D.b ^ 8)⁻¹ / 2`（:232、:258）、`(1 + (S.b ^ 4)⁻¹)`（EnergyEstimate.lean:311、:608、:665）。
  - `isSpread_goodPoincare` の証明（:357–:366）で、`5 b⁻⁴ ≤ (8b²)⁻¹` と `9/b⁴ ≤ (8b²)⁻¹` を `D.le_of_hasLogBound` で入れて ε₀ = (8b²)⁻¹ にそろえ、結論は `3 / 2 * (8 * D.b ^ 2)⁻¹`。
  - `b⁻⁸/2` は `f ε + exp(−9 logB) ≤ b⁻⁸/2`（:235）。
  - FewTranslates.lean:411・:439・:483 は仮定が `IsSpread B (3 / 2 * ε)` の形で、結論に `16 * ε`、`5 / 2`、`2 … / (5 …)`。
- 直し方：FewTranslates の補題は η で述べる（η < 1/…）。SpanningTheorem は「等長の誤差 ε_isom」「モーメントの誤差 ε_mom」を別々の名前で持ち、(8b²)⁻¹ にそろえるのは `enough_forms` の側で一度だけ。

### B. 構造体・述語・仮定の束（F4）

**5. `SieveSystem`：引数 8、フィールド 6。連言のフィールド、ℕ で添字づけた「頭」、ファイルごとに違う名前**
- 型：F4、F6、F7
- 場所：MainTerm/SieveSystem.lean:63–89
- 内訳（確認済み）：引数は `u ι n J ψ En Λ β`（選ぶもの：写像 u・ι、長さ n、形式 J、指標 ψ、重み Λ、減衰 β、質量の界 En）。フィールドは `psi_zero`、`integrable_and_integral_update`、`posSemidef`、`continuous`、`norm_bot_le`、`norm_le_of_isUnit_sub`。
- 起きていること：
  - `integrable_and_integral_update` は `let f … ; Integrable f ∧ (ξ = 0 → ∫ f = J i p q) ∧ (IsUnit ξ → ‖∫ f‖ ≤ …)` の三連言で、すぐ下の 4 補題（:118、:124、:130、:137）が成分を取り出します。逆に `integrable_and_integral_sum_update`（:254）と `sum_nonneg_and_lowerSemicontinuousAt`（:321）は、証明済みの 3 つ・2 つを束ね直すだけの補題です（docstring も「collects」）。
  - 頭は `ℕ → U`（無限列）で、使うのは 0 … n の成分だけです。
  - 質量の界は、構造体では `En`、同じファイルの変数と冒頭の説明では `B₀`、GlobalSieve では `massBound`・`mass_T`、積の補題では `B₀'`。
  - J の添字は「i ≤ n + 1」。最上段は J (n+1) で、適用では n = ϱ、最上段が `J 𝔰.n`。有限素点側は `if j ≤ 𝔰.ϱ then F.floorForm j … else F.lastEntryDensity …`（FiniteSieveSystem.lean:297）で、ϱ + 1 より上の j もすべて `lastEntryDensity` になります。
- 直し方：再帰・ねじった評価・可積分性を別々のフィールドに。頭を `Fin (n + 1) → U` にするか、少なくとも「最上段」「底」を名前で呼ぶ（`J.top`、`J.mass`）。質量の界の名前を一つに。

**6. 「頭」の表し方が 5 通りあり、同じ `let x … let y …` が 4 つの主張にくり返される**
- 型：F5、F6
- 場所（確認済み）：
  - `ℕ → ℂˣ`（Basic.lean の `normalizedOrbitalIntegral`、`HasLocalBounds`）、`ℕ → (LocProd T)ˣ`（floorForm、lastEntryDensity）、`GlobalHead T`（GlobalSieve.lean:489）、`Fin i → A` と `scaledHead`（:530）、`padTuple (fun a : Fin 𝔰.ϱ ↦ …) t`（Lib の定義）、`headAt v p`（SieveSystem.lean:114）と `(·.1 v) ∘ p`（GlobalSieve.lean:932）。`padTuple` は 46 行・3 ファイル、`unitOrOne` は 34 行・6 ファイル。
  - `let x (v) (p) (t) (i) : ℂˣ := unitOrOne (S.frameScaleSq v i * Φ v (padTuple … t i))` と `let y … := Units.map (ratToPlaces T) ∘ padTuple …` が、`sieve`（GlobalSieve.lean:1158–1162）、`gramScalar_mul_headDensity`（EnergyEstimate.lean:405）、`prod_bandLimit_eq_gram`（:454）、`mul_sum_norm_sum_cosetAmplitude_sq_le`（:526–529）にあります。同じファイルに `scaledEntry`・`scaledHead`（GlobalSieve.lean:525、:530）があるのに、`sieve` の主張はそれを使っていません。
  - `weylElem 𝔰.ϱ p` は p の ϱ 未満の成分しか見ない（`weylElem_padTuple`、GlobalToLocal.lean:328）のに、引数は `ℕ → Eˣ` です。
- 直し方：`S.infHead v p t : ℕ → ℂˣ` と `S.finHead T p t` を定義して 4 か所を書き換える。「頭」は `Fin ϱ → Eˣ` と最後の成分 t の組として一つの型に。

**7. ジーゲルの段の 5 つの主張が、同じ長い仮定の列を持つ**
- 型：F4、F7
- 場所（確認済み）：SiegelTopBound.lean:562（仮定 8）、:647（仮定 13）、:857（仮定 13）、EnergyEstimate.lean:509（仮定 11）、:591（仮定 13）。
- 起きていること：
  - 共通の束が二つあります。(i) 類の族：`c c' : ι → Classes`、`σ`、`n`、`t` と `h_inj`、`hσ : σ i ∈ floorGroup`、`h_tail : frameProducts (σ i) top top = t i`、`h_large`、`hn`、`h_off`。(ii) 重みつきの頭：`a : J → ℕ → Eˣ`、`ρ`、`w`、`R` と `h_head`、`h_weight : ρ p * headDensity … = w`、`hR : ∀ i, R = .gram ℂ fun p ↦ ρ p • besselOrbitalIntegral …`。
  - `hR` は「R はどの i についてもこのグラム行列に等しい」という等式の仮定で、R を名前として入れています。`siegel_constant_eq` の `hC : (…) = C`（SiegelTopBound.lean:331）も同じ型です。
  - `NamesLink`（GlobalToLocal.lean:279、引数 7・フィールド 7）は (i) の一個版で、引数のうち t は σ から（`frameProducts_top_top`）、Λ は σ から（`link_eq`）、s は k から（`reduction_eq`）決まります。選ぶものは σ と k だけです。
- 直し方：(i) を「最後の成分が t の、大胞体の代表」の構造体に、(ii) を「重みつきの頭の族」の構造体にして、5 つの主張を「族と頭を取って不等式を返す」形に。R は `let` か定義に。

**8. 「T が十分大きい」という条件が 5 つの仮定に分かれて通されている。`PlaceData` の型が 18 行に直書き**
- 型：F4、F1
- 場所（確認済み）：
  - `exists_places_integralOff`（FillingLevel.lean:121）は 5 連言（T は星で安定、T₀ の元は T の外で単数、`Fact (ideleM⁻¹ ∈ integralOff T)`、`latticeBasis ∈ intGL …`、`N⁻¹ ∈ ratIntegralOff T`）を返します。使う側は `[Fact (…)]`、`hT_basis`、`hT_N`、`hT₀`／`hA`／`h_entry_units`、`hM_inv` として別々に受け取ります。`ideleM⁻¹` は 30 行・5 ファイル。同じ条件が `Fact (S.ideleM⁻¹.val ∈ integralOff T)`（𝔸f の元）と `hM_inv : (S.M : E)⁻¹ ∈ ratIntegralOff T`（E の元、GlobalSieve.lean:1151）の二つの形で出ます。
  - GlobalToLocal.lean では docstring の前置き「Let `F` be a filling datum at `T` (`hF`): a large lattice datum … Let `M⁻¹` be integral off `T` (`hM_inv`).」が 10 回くり返されます。
  - 型 `PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)`：`6 * 𝔰.ϱ + 13` は 18 行・5 ファイル（前回 18）。
  - `exists_integralPlace`（FillingLevel.lean:436）と `exists_isFillingData`（:573）は P と F を ∃ で返し、以後の主張は任意の P・F について述べられます。
- 直し方：`S.IsLargeFor T T₀` のような一つの述語（または `IsFillingData` のフィールド）に束ねる。`S.PlaceDataAt T` という略記を作り、6ϱ + 13 と 3ϱ + 6 の関係（k + 1 = (k − 6ϱ − 13) + 2(3ϱ + 7)）を一か所で説明する。

**9. `IsCutPair` と `IsDecayMajorant`：優関数が「選ぶもの」の形をしているのに、実際は最小のものに固定されている**
- 型：F4、F5、F7
- 場所（確認済み）：Basic.lean:971（`IsDecayMajorant b f W A a`、6 フィールド）、:991（`cutDecayMajorant`）、:998（`cutDecayBound`）、:1003（`IsDecayMajorant.cutDecay_spec`）、:1056（`IsCutPair.majorant_spec`）、CutTailBound.lean:344–356（`besselAverageDecayKernel`、`besselAverageMajorant`、`besselAverageMajorantBound`）。
- 起きていること：`IsDecayMajorant` は優関数 A と界 a を引数に取りますが、`IsCutPair` のフィールドは A = `cutDecayMajorant`（各点の最小の優関数）、a = その上限、に固定しています。存在の証明は別の優関数 `besselAverageMajorant` で `IsDecayMajorant` を示し、`cutDecay_spec` で最小のものに移します。A・a が決まっているなら、6 フィールドのうち意味があるのは「`(⨆ m) · ∫ m ≤ b ^ (400 r²) · |I|`」と有限性だけです。
- 直し方：`IsCutPair` には「重みつきノルムの上限 × その積分 ≤ …」という一つの不等式を書く。`IsDecayMajorant` は存在の証明の中の道具に戻す。
- 関連（前回 3・22）：`IsCutPair` は 8 フィールド。うち `inCut_of_ne_zero`、`lt_besselLength_of_ne` は W♭ = `besselCut b W` なら定義から出ます（CutTailBound.lean:265、:271 がその補題）。

**10. `Data.filling` のベッセル系：`choose` に入っているのは 3 つの存在だけで、残りはもう定義になっている**
- 型：F7、F2（前回 4 の続き）
- 場所（確認済み、証明を読みました）：FillingData.lean:344–424、:477。
- 起きていること：W = `normalizedBesselAverage x …`（CutTailBound.lean:429）、W♭ = `besselCut D.b F`、J = `Floors.cutBesselLocalCorrelation`、deg = `l.formalDegree` はすべて定義です。存在で取っているのは (i) `IsHCParam` の u、(ii) `exists_unitary_schur_rep` の `rep` と単位ベクトル e、(iii) `exists_stationary_point` の x、の三つです。それなのに全体が `∃ B : BesselSystem …` で、`besselSystem v := (D.exists_besselSystem v).choose` になっています。型の情報は後から `IsDiscreteSeriesBessel.exists_eq_besselAverage : ∃ c x v, …` で言い直されます。
- 直し方：`D.stationaryPoint v`、`D.schurRep v`、`D.schurVector v` を個別に `choose` で取り（または `rep` は Schur 行列の直交化として定義し）、`D.besselSystem v` を定義にする。そうすれば `IsDiscreteSeriesBessel` の ∃ の 2 フィールドは要らなくなります。
- 補足：`normalizedBesselAverage`（CutTailBound.lean:429）は連続性のために証明 `h_cont hv h_gap` を引数に取る定義です。

**11. `IsOpenCellBound`・`IsKernelBound` は定理の結論を束ねた述語で、証人が引数に出ている**
- 型：F4、F5（前回 9 の続き）
- 場所（確認済み）：OpenCellBound.lean:551（引数 `X γ ρ A ν m t`、8 フィールド）、:580（引数 `X g t M C A ν m`、6 フィールド）。
- 起きていること：A、ν、m、t はどれも `exists_isOpenCellBound`（:699）が ∃ で返す証人です。フィールドは全部「条件」で、`measureReal_univ_le`（質量 ≤ `pairingBoundSq`）と `isL2Contraction` は結論の不等式そのものです。`IsKernelBound` の使用は OpenCellBound.lean の中の 3 か所だけです（grep）。
- 直し方：前回 9 のとおり一つにし、「選ぶもの（A, ν, m, t）」をデータの構造体、「評価」を定理に分ける。

**12. `IsBoundedInCell`：一つの P で三つの量を抑える**
- 型：F4
- 場所：GramSection.lean:71（4 フィールド：`mem_openCell`、`norm_inv_le`、`norm_le`、`inv_sqrt_oneSubNormSqInvCorner_le`）。確認済み。
- 起きていること：‖Z⁻¹‖、‖Z‖、1/ν(Z) を同じ P で抑えます。そのため「球の中で P が 2P になる」（:397）、「M^(8n) ≤ T なら」（OpenCellBound.lean:74）のように、冪を上げて丸める補題が続きます。`mem_openCell` は 𝗀(Z) > 0 と同値（:137）で、𝗀 の下界 `M⁻¹ ≤ gramDiscReal Z` を仮定する側（OpenCellBound.lean:75、:115、:236、:509、:615）とは二重の書き方になります。
- 直し方：「Z の大きさ ≤ M²、𝗀(Z) ≥ M⁻¹」という入力の形（OpenCellBound が実際に仮定している形）を述語にして、`IsBoundedInCell` はその帰結として内部に置く。

**13. `IsFillingData`、`UnitarySignFrame`、`IsDiscreteSeriesBessel`、`HasSchurBound`、`HasDerivWords` の内訳**
- 型：F4
- 確認済みの内訳：
  - `IsFillingData`（FillingLevel.lean:98）：`IsLargeLatticeData F` に、等式 2 つ（`psi_eq : P.ψ = S.charOnPlaces T`、`levelUnit_eq : F.levelUnit = S.ideleM.map (evalPlaces T)`）。P.ψ と F.levelUnit は「選ぶもの」の顔をして等式で決まります。
  - `UnitarySignFrame`（LargeFunction.lean:57）：`SignFrame` に `mem_unitary` を足した class。`D.unitarySignFrameY`（FillingData.lean:70）は `Nonempty.some` で取ります。
  - `IsDiscreteSeriesBessel`（LargeFunction.lean:64、4 フィールド）：`deg_eq`（deg が決まる）、∃ のフィールド 2 つ、`integral_dsKernel_mul`。最後のものは `convolve F e_λ = F`（CutTailBound・SchurBound が使う形）を `USign ε` 側の `l.dsKernel` で言い直したもので、橋が `integral_dsKernel_mul_eq_of_convolve_eq`（FillingData.lean:312）。「核で再生される」が二つの形で書かれています。
  - `HasSchurBound`（Basic.lean:910）：`∃ V, W = V [] ∧ ∀ w, (a) ∧ (b) ∧ (c)`。定義の中に ∃ があり、微分の族 V は SchurBound.lean では `convolve F (derivativeKernel l w)` と具体的に分かっています。
  - `HasDerivWords`（SobolevBound.lean:322）：`HasSchurBound` の (b)（等式の形の連鎖律）を不等式の形にしたもの。二つの「語で添字づけた微分の族」が並びます。
- 直し方：`BesselSystem` に「微分の族 V」をデータとして持たせる（または `derivativeKernel` から定義する）と、`HasSchurBound` は ∃ 無しの連言になります。

### C. 二重の定義・ほぼ同じ補題（F5）

**14. 無限素点の軌道積分と、その正規化のスカラーに名前がない**
- 型：F5
- 場所（確認済み）：
  - `besselOrbitalIntegral volume (fun y : InfinitePlace E → 𝔰.G₁ ↦ WithLp.toLp 2 (S.besselFn side y)) (S.ratToInf γ)` が 13 行・4 ファイル（GlobalToLocal.lean:653・:817・:861・:939、SiegelTopBound.lean:572・:663・:875、EnergyEstimate.lean:462 など）。
  - `normalizedOrbitalIntegral`（Basic.lean:929）のスカラー `√c_G * √(‖p_ϱ‖² − 1) ^ (k−1) / |I| * ∏_{a<ϱ} ‖p_a‖ ^ (k + 1 + 2(ϱ − (a+1)))` が、EnergyEstimate.lean:407–409 と :459–461 に展開した形でもう一度書かれています。
- 直し方：`S.orbitalIntegralAtInfinity side γ` と `orbitalScalar 𝔰 I p`（`normalizedOrbitalIntegral = orbitalScalar • besselOrbitalIntegral`）を定義する。

**15. `scaledSiegelConst_eq_and_massRatio_le`：連言の真ん中が定義そのもの**
- 型：F5、F7、docstring とのずれ
- 場所：SiegelTopBound.lean:255–264。確認済み（Unfolding/Setup.lean:510 の定義と見比べました）。
- 起きていること：主張は `let D : ℝ := Nat.card (S.reducedImage besselS) * S.unipotentOrder; 0 < D ∧ S.scaledSiegelConst = D * card S.Classes * S.siegelConst ∧ Z.massRatio ≤ …`。`scaledSiegelConst` の定義は `Nat.card (S.reducedImage besselS) * S.unipotentOrder * card S.Classes * S.siegelConst` なので、二つ目は定義の言い換えです。docstring は「there is a real `D > 0` with two properties」と存在の形で説明しています。
- 直し方：D に名前を付け（`reducedBesselOrder` など）、主張は `massRatio` の不等式だけにする。

**16. 同じ有限素点の対象：`cosetAmplitude` の符号の向き、`entry_mem_entrySet` と `head_and_last_mem_entrySet`、二つの `orbitPoint` の補題**
- 型：F5、F6
- 場所（確認済み）：
  - `cosetAmplitude`（FillingLevel.lean:58）は `x.1 * γ * x.2⁻¹`（u γ u'⁻¹）で和を取り、`hasSum_besselOrbitalIntegral_cosetAmplitude`（GlobalToLocal.lean:642）は `(r w.1)⁻¹ * γ * r' w.2`、`entry_mem_entrySet`（:213）と `isIntegralOff_of_mem_termsOver`（:248）は `u⁻¹ * γ * u'`、`mem_termsOfLink_bigCell`（:360）と `injective_bigCellTerm`（:321）は `u * γ * u'⁻¹`。
  - `entry_mem_entrySet`（:213、a ≤ ϱ の p a）と `head_and_last_mem_entrySet`（:341、a < ϱ の p a と t）はほぼ同じ主張です。
  - `orbitPoint_top_translateByClassReps_inv`（GlobalToLocal.lean:107、𝔸f で）と `orbitPoint_toPlaces_translateByClassReps`（SiegelTopBound.lean:717、T で）。
  - `mem_unitaryLevel_iff`（FillingLevel.lean:262）、`mem_latticeStabilizer_iff`（:288）、`IsFillingData.mem_principalLevel_iff`（GlobalToLocal.lean:516）は「大域の水準 ⇔ T の外で整 ∧ T での水準」の三つの場合。
- 直し方：符号の向きを一つに決める。三つの「iff」は一つ目から系として出す。

**17. Bessel のほぼ同じ補題**
- 型：F5
- 確認済みのもの：
  - `norm_sectionMatrix_le_pow`（GramSection.lean:258）、`IsBoundedInCell.norm_sectionMatrix_le_pow`（:290）、`norm_fderiv_sectionMatrix_le`（:299）、`norm_sectionMatrix_le_and_norm_fderiv_le`（:328、前の二つの連言）、`IsBoundedInCell.norm_sectionMatrix_le`（:456）。
  - `frameCoordinates_spec`（SobolevBound.lean:174）と `frameCoordinates_mapsTo_ball`（:389）：どちらも `MeasurePreserving (fun x ↦ Z + e x)` を含みます。
  - `besselLength_le_of_norm_orthoFrame`（Basic.lean:486）、`besselLength_le_of_dual`（:555）、`IsPosition.exists_mul_eq_frameCols_and_besselLength_le`（LargeFunction.lean:244）：結論はどれも `8 * (ϱ+1) * M`。後の二つは「`V : ℕ → …`、`a + b ≤ 2ϱ` で積が `if a + b = 2ϱ then -1 else 0`」という同じ形の仮定を持ちます。
  - `gram_framePair`（Basic.lean:763、一般の N）と `conjTranspose_framePair_mul_mul`（GramSection.lean:637、N = 1 で `realFrameGram`）。前回 7 の具体例です。
  - `norm_le_of_besselLength_gramSection_mul_le`（OpenCellBound.lean:234）と `norm_inv_mul_le_of_besselLength_le`（:507）。
  - `exists_eq_mul_gramSection_mul`（GramSection.lean:659）と `exists_mul_eq_mul_gramSection_mul`（OpenCellBound.lean:528）：名前が語順だけ違い、後者は前者を「可測な t」の形にしたもの。
  - `piKernel`（OpenCellPairing.lean:54、W(γz) ⊗ W(z)*）と `pairKernel`（:218、W(y) ⊗ W(γ⁻¹y)*）：互いに随伴。主定理 3 つ（:99、:171、:244）は同じ仮定の列（`h_disc`、`hy_box`、`hγy_box`、`h_radius`、`hφ_meas`、`hφ_le`、`hφ_inv`）を持ち、:171 と :244 は核を取り替えただけです。
  - `lintegral_fixerHaar`（MeanValue.lean:69）、`_eq_unipotentOf`（:78）、`_eq_inv`（:86）。
- 直し方：連言だけの補題は消す。`pairKernel` だけを残し、`piKernel` は証明の中に。

**18. 枠の固定群の測度と型が二通り**
- 型：F5
- 場所（確認済み）：`fixerHaar 𝔰`（G₁ 上の測度、MeanValue.lean で使用。定義は Lib）と `Shape.fixerMeasure 𝔰 c`（SobolevBound.lean:141、`U(κ) × besselU0` 上で、定数 `openCellConst * c ^ (k − 1)` を掛けたもの）。型 `U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0` は SobolevBound.lean:142・:151・:155・:264・:436・:633 で直書きされ、略記 `Shape.FixerFactors` は後のファイル（OpenCellBound.lean:424）で初めて定義されます。`gramSectionMeasure`（MeanValue.lean:454）は密度 `sphereDensity k 1 / 2 ^ (ϱ+1) * 𝗀 ^ (k−1)` を持つ三つ目の形です。
- 直し方：`FixerFactors` を先に定義し、測度は「ハール測度」と「密度の定数」を分けて持つ。

**19. 名前の無いくり返し：e_λ、既約性、U(κ)、Multiplicities の型**
- 型：F5
- 件数（確認済み、grep）：
  - 核 `fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g`（冪等な核 e_λ）：18 行・4 ファイル。
  - 既約性 `∀ M, (∀ h, Commute M (rep h)) → M ∈ range (scalar I)`：5 行・3 ファイル（`BesselSystem.irreducible`、Orthonormality.lean:82・:175・:200、FillingData.lean:98）。
  - `U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)`：66 行・11 ファイル。
  - `Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ`：6 行、`Fintype.card (D.Y 1 × D.RowIndex → (D.twistModulus ϑ 1).ResidueRing)`：4 行、`V.formRep (typeKernel D.paramW s)`：16 行、インスタンス引数 `[hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]`：14 行（どれも Multiplicities）。
- 直し方：`l.idempotentKernel`、`IsIrreducibleRep rep`、`𝔰.H`、`D.RallisCoset ϑ`、`D.residueMatrixCount ϑ`、`D.formRep V`、`D.IsRegularFor s`（class）のように名前を付ける。

**20. ラリスの項：係数を割ってから、同じ数を掛け戻す**
- 型：F7、F5
- 場所（確認済み）：EqualMultiplicities.lean:172（`rallisTermCoefficient`：真空係数 ÷ 剰余行列の個数）、:357（`rallisHeckeOperator ϑ p := (同じ個数) • p`、docstring「Undo the residue-ring normalisation」）、:363（`rallisHeckeOperator_spec` の仮定 `hp` にも同じ個数）、:374（`hasSum_rescaled_rallisTerm`）。
- 起きていること：`rallisOperator` と `rallisTerm` の正規化が個数ぶんずれていて、その補正が定義 2 つと補題 2 つに出ます。また、有限和でないため Hecke 作用素 p は `exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm`（:214）で ∃ のままで、`rallisOnGood`（:383）は「p があるので良い形式を保つ」という証明を定義の中に持ちます。
- 直し方：`rallisTerm` の側の正規化を `rallisOperator` に合わせる（担当外の定義なので、どちらを動かすかは未確認）。

### D. 場合分けを値で表している所（F3）

**21. `heckeOperator` と `eigenPart`：分裂していない素点と i > r の成分も添字に入っている**
- 型：F3、F7
- 場所（確認済み）：HeckeEigensystems.lean:288（`heckeOperator (x : FinPlace D.E × ℕ) := if hx : D.IsSplitOffLevel x.1 then … else 0`）、:302（`eigenPart (p : FinPlace D.E × ℕ → ℂ)`）、:460（`heckeEigenvalue y x := inner y (T_x y) / inner y y`）。`FinPlace D.E × ℕ → ℂ` は 14 行・2 ファイル。
- 起きていること：固有系 p は全素点・全自然数で添字づけられ、意味のない成分では作用素が 0 なので、固有部分が 0 でないには p もそこで 0 でなければなりません。`heckeEigenvalue` は「固有値」を内積の商で定義していて（y = 0 では 0 割り）、固有ベクトルでない y にも値が付きます。
- 直し方：添字を `{w // D.IsSplitOffLevel w} × Fin (r + 1)` にする。`heckeEigenvalue` は `heckeEigenvalue_spec` の証明の中に戻す。

**22. `side : FullOrCut` を持ち回るが、主張は `.cut` だけ**
- 型：F3（前回 12 の MainTerm での具体例）
- 場所（確認済み）：`cosetAmplitude side`（FillingLevel.lean:58）。`{side : FullOrCut}` のまま述べる補題：GlobalToLocal.lean:642・:815・:853・:930、SiegelTopBound.lean:562・:647・:857。`.cut` に固定する主張：GlobalToLocal.lean:177・:213・:341・:387、EnergyEstimate.lean:452・:509・:591・:661。MainTerm のコードに `.full` は一度も出ません（grep。docstring を除く）。
- 直し方：MainTerm は W♭ だけで述べる。両方に通じる補題は関数 W を引数に取る。

**23. `if … then … else 0` で外側に値を付けている定義**
- 型：F3、F7
- 確認済みのもの：`gramSection`（GramSection.lean:585、Ω の外では 1）、`sphereMass`（MeanValue.lean:203、r ≤ 0 で 0 の indicator）、`headWeight`（SieveSystem.lean:45、`if ‖δ‖ ≤ R then max 1 ‖δ‖⁻¹ ^ K else 0`）と `globalWeight_scaledHead`（GlobalSieve.lean:951、二重の `if`）、`kloostermanSum`（KloostermanSum.lean:93、`∑'` と `if … else 0`、代表元は `.out`）、`denominatorCosetNumerator`（Frequencies.lean:80、`if hν : 𝔟 ≤ denominator ν then … else 0`）、`extendToAdeles`（GlobalSieve.lean:303）、`unitOrOne`（Lib。`ratToInf_weylElem` FillingLevel.lean:154 などで「0 なら 1」に置き換える）。
- 直し方：`gramSection` は Ω 上の関数（部分型）に。`headWeight` は「切り口の内側か」を述語にして重みと分ける。`kloostermanSum` は条件を満たす組の有限集合の上の和に。

**24. 一つの補題に二つの場合を `∨` で入れている**
- 型：F3
- 場所：FiniteSieveSystem.lean:122–124、`norm_floorForm_div_massRatio_le` の仮定 `hω : (ω = fun x ↦ P.ψ (ξ * …diag ⟨j, _⟩)) ∨ ∃ i, j = i + 1 ∧ ω = 1 ∧ ξ = F.levelUnit⁻¹.1 * ((p i)⁻¹.1 - (q i)⁻¹.1)`。確認済み。
- 起きていること：「ねじった積分の評価」と「最後の成分が違う二つの頭の評価」という `SieveSystem` の二つのフィールドに当たる場合が、一つの仮定の選言になっています。
- 直し方：二つの補題に分ける。

**25. 二つの水準素数を `Fin 2` で持ち、0 番だけが別の役をする**
- 型：F3（前回 13 の関連）
- 場所（確認済み）：`Sg : Finset (S.chosenPlaces 0)`、`d : ∀ w : S.chosenPlaces 0, S.FrameVector w`（FiniteSieveSystem.lean:225・:290、EnergyEstimate.lean:591・:661。後者では同じものが `D` という名前）、`goodIdempotentAbove (i : Fin 2)`（SpanningTheorem.lean:194）、`(i : Fin 2) × D.ChosenPlace i`（EqualMultiplicities.lean:62）。
- 起きていること：ベクトルを固定して得（`b^(6k)` を素点ごとに）を取るのは p₀ の上の素点だけです。「p₀ は得を取る素数、p₁ は …」という役の違いが添字 0・1 に入っています。
- 直し方：`levelPrime 0` に役の名前を付ける（どちらの素数が何のためにあるかは、担当範囲からは p₀ の役しか読めませんでした）。

### E. 名前と記号（F6）

**26. 「胞体」「開」が三つの別の条件を指す**
- 型：F6
- 確認済み：
  - `Shape.openCell`（GramSection.lean:62）：Z が可逆で |ξ(Z)| < 1。⇔ `0 < gramDiscReal Z`（:137）。
  - 「big cell」（GlobalToLocal.lean の冒頭、EnergyEstimate.lean:117）：先頭小行列式 D_0, …, D_ϱ がすべて 0 でない項。定義は無く、仮定 `h_minors` として書かれます（GlobalToLocal.lean:391）。
  - `IsOpenElement s`（剰余での条件）と、`termDisc γ ≠ 0`（`linkSecondMoment {γ | S.termDisc γ ≠ 0} …`）。
  - `IsOpenCellBound`、`pairingBoundSq` の「open cell」は一つ目です。
  - OpenCellBound.lean の後半では、コードの `Ω` が `besselU0` の部分集合を指します（:451。ファイル自身が :148 で断っています）。
- 直し方：大胞体に述語の名前を付け（`S.InBigCell γ`）、三つの関係（開いた s の上の項は大胞体、𝗀 ≠ 0 は別の条件）を一か所に書く。

**27. 「density」「mass」が多くの別の量に付く**
- 型：F6
- 確認済み：
  - density：`lastEntryDensity`（T での最上段の形式）、`entryDensity`（J (i+1) の和、GlobalSieve.lean:544）、`densitySum`（:553）、`headDensity`（成分の modulus の冪の積）、`normDensity`（ジーゲルの局所密度）、`sphereDensity`（球面の面積）。
  - mass：`mass E r`（種の質量）、`massBound`／`mass_T`（J 0 の界）、`massRatio`（vol Z · vol K(g) / fl²）、`massIntegral`（ϰ(Z)）、`unipotentMass`、`sphereMass`。
- 直し方：篩の形式は「段」で呼ぶ（`J.top`、`J.mass`）。`massRatio` は正規化定数の名前に。

**28. 一文字の名前の衝突**
- 型：F6
- 確認済み（主張・定義の中の束縛変数）：
  - `S`：`Filling`／素点の集合（HeckeEigensystems.lean:49）／source の空間（FewTranslates.lean:55）／docstring のベッセル部分群 S。
  - `T`：有限素点の集合／Hecke 作用素／target の空間／実数の界（GramSection.lean:340 など）／`T : 𝔰.Form R`（Basic.lean:665）。
  - `D`：`Data`／Schur の定数 `D : ENNReal`（SobolevBound.lean:626）／`let D : ℝ`（SiegelTopBound.lean:260）／固定するベクトル `D w`（EnergyEstimate.lean:592。FiniteSieveSystem.lean:226 では同じものが `d`）。
  - `b`：大きさのパラメータ／歪元 `b : skewAdjoint`（SiegelTopBound.lean:71）。`B`：ベッセル系（LargeFunction.lean:65）／`BesselSystem 𝔰 B f` の尺度（OpenCellBound.lean:359 など。ほかでは b）／steep の界／Schur の定数／`B : S → T`。ベッセル系の変数名は `B`、`X`、`S.besselSystem v` の三通り。
  - `M`：水準 p₀p₁／実数の界（Basic.lean:192、OpenCellBound.lean の全体）／行列（`irreducible` の M）／許される多項式の M（BadTypes.lean）／語の指数 `M : ℕ`（CutTailBound.lean:67）。
  - `N`：素数／`N = 9 r²`（LargeFunction.lean:513 の docstring）／狭義三角行列（:138）／`N Λ`（SobolevBound.lean:372）。
  - `f`：無限素点の数／減衰の率（`BesselSystem 𝔰 b f`。適用では同じ値 `D.f`）／試験関数／被積分関数。
  - `ρ`：箱の半径／表現／頭の重み `ρ p`（SiegelTopBound.lean:566）。`κ`：添字集合／κ_v = `realM v`／`Fintype κ`（SieveSystem.lean:77）／docstring の `κ = F.headDensity …`（GlobalToLocal.lean:924）。`ι`：`SieveSystem` の写像 `ι : U → C`／添字の型。`p`：頭／素数／固有系／インスタンス名 `[p : UnitarySignFrame 𝔰 ε]`。`k`：𝔰.k／K の元／体。
- 直し方：少なくとも `Filling` を取る主張の中では、S・T・M・N・b・f・k を一つの意味に固定する。

**29. 三つの「隙間」**
- 型：F6
- 確認済み：`HCParam.HasLargeGap A`（「500 N³ + A 以上離れる」、LargeFunction.lean:38 の説明）、`HCParam.HasGap h`（「符号の違う成分は 2h 以上」、EqualMultiplicities.lean:37・:207）、`gapThreshold D.RowIndex (10 * card ^ 5) ≤ D.gap`（:321）。適用の数は `D.r ^ 7`（FillingData.lean:356）と `10 * card n ^ 5`（Lib の跡の比較）。
- 直し方：二つの述語の関係（`HasGap.mono` と `gapThreshold`）を定義の docstring に書き、「D の隙間は r⁷ と 10r⁵ の両方に足りる」という事実を一つの補題にする。定義は担当外なので、関係そのものは未確認です。

**30. 名前が中身を表していない定義・ファイル**
- 型：F6
- 確認済み：
  - `oneSubNormSqInvCorner`（= ν(Z)²）、`invCorner`（= ξ(Z)）。`gramDiscReal`（= 𝗀）との関係は `gramDiscReal_eq_norm_det_sq_mul`（GramSection.lean:125）。
  - `BesselSystem.bandLimit`（篩の形式 J。「帯域」という名前）と `cutBesselLocalCorrelation`（同じものの構成）と `HasLocalBounds`（その性質）。
  - `besselGraph`（群 R）、`besselS`（G₁ の部分群としての 𝖴H）、`besselFixer`（R°）、`besselU0`（𝖴⁰）。docstring は R、S、𝖴H を混ぜて使います（LargeFunction.lean:37 は「s in R」、Basic.lean:16 は「s in besselS」）。
  - `normalizingConst`（EnergyEstimate.lean:170、主項の r）、`poincareScale`、`decayConst`、`poissonConst`、`scaledSiegelConst`、`siegelConst`：どれが何を正規化する定数かは docstring を読まないと分かりません。
  - `goodPoincare`（「#Ḡ · e₀ s P」）、`scaledPoincare`、`levelRepresentation`（`principalRep` を `Sigma.uncurry` でつないだもの。前回 20）。
  - ファイル：Bessel/Basic.lean に格子の基底・`link`・`frameDisc`（大域の対象）が入っています。MainTerm/FillingLevel.lean に `cosetAmplitude`・`entrySet` が入っています。MainTerm/BadTypes.lean は有限体上の多項式の数え上げで、使い先は SecondMoment だけ。SecondMoment/PositiveType.lean の使い先は Unfolding/MomentBounds.lean だけ。SecondMoment/SpanningTheorem.lean は張る定理そのものを含みません（冒頭で断っています）。
- 直し方：ν²、ξ はそのままの名前に。`bandLimit` は `sieveForm` などに。ファイルは使い先に合わせて移す。

**31. 高さ [ν]_v に定義がない**
- 型：F6、F5
- 場所：Frequencies.lean の冒頭は「`∏_v [ν]_v ^ (-3)`」と書きますが、コードには高さの定義が無く、`(max 1 ‖Φ v ν‖)⁻¹ ^ 6` と `(Ideal.absNorm (denominator ν))⁻¹ ^ 3` が毎回展開されます（`(max 1 ‖Φ v` は 12 行・2 ファイル）。確認済み。
- 直し方：`height ν` を定義し、`sum_height_inv_cube_le` を「∑ height⁻³ ≤ (64·38·e⁴)^f」と書く。64（正方形の隅への丸め）、38（格子点の和）、e⁴（ζ_E(2) ≤ exp(2[E:ℚ])、[E:ℚ] = 2f）は docstring から読めます。

### F. 証明の都合の定義（F7）

**32. 「Rewritten from `exists_…`」：存在の証人を定義にして `_spec` を付けたもの**
- 型：F7
- 件数：`Rewritten` は 67 行・18 ファイル、`_spec` は 64 行・16 ファイル（担当範囲）。
- 確認済みの一覧（定義：その `_spec`）：
  - 数学的に意味のある構成になったもの：`normalizedBesselAverage`（CutTailBound.lean:429）、`besselCut`、`derivativeKernel`（SchurBound.lean:166）、`smearWordVector`（:73）、`frameCoordinates`（SobolevBound.lean:165）、`integralOffLift`（FillingLevel.lean:231）、`sphericalHeckeOperator`（HeckeEigensystems.lean:221）、`splitHeckeElement`（:244）、`translatePairingOperator`（EqualMultiplicities.lean:124）、`rallisTermOperator`（:186）。
  - 証明の部品がそのまま名前になったもの：`frameLoweringMatrix`（LargeFunction.lean:133）、`definiteColumnBlock`（:157）、`besselAverageDecayKernel`・`besselAverageMajorant`・`besselAverageMajorantBound`（CutTailBound.lean:344–356）、`besselAverageNormalization`（:422）、`cutDecayMajorant`・`cutDecayBound`（Basic.lean:991・:998）、`cutPairingScalar`（Orthonormality.lean:166）、`gramSectionMulLogDeriv`（SobolevBound.lean:196）、`gramSectionWordDeriv`（:333、中身は `deriv (…) t`）、`PlaceData.unipotentCoset`（KloostermanSum.lean:116、中身は `↑u`）、`integralDenominatorMul`・`denominatorCosetSubgroup`・`denominatorCosetNumerator`・`denominatorCosetLabel`（Frequencies.lean:50–88、証明を引数に取る）、`normalizedSkewHaarMeasure`（FillingLevel.lean:301）、`integralFrameMinor`・`termIntegralTranslate`（EnergyEstimate.lean:70・:76）、`pairingLevel`・`pairingStabilizer`・`pairingCosetFintype`・`pairingCosetSum`（EqualMultiplicities.lean:71–96）、`rallisTermCoefficient`・`rallisHeckeOperator`、`heckeEigenvalue`。
  - `_spec` が `let x := …; A ∧ B ∧ C` の形のもの：`frameLoweringMatrix_spec`、`smearWordVector_spec`、`derivativeKernel_spec`（5 連言）、`normalizedBesselAverage_spec`、`frameCoordinates_spec`、`integralOffLift_spec`（4 連言）、`normalizedSkewHaarMeasure_spec`、`integralIndicator_plancherel`（5 連言）、`cutPairingScalar_spec`。
- 直し方：後者の群は存在定理の証明の中に戻すか、`private` にする。`_spec` の連言は性質ごとの補題に分ける（`derivativeKernel_nil`、`integrable_derivativeKernel`、…）。
- docstring とのずれ：これらの定義の多くは、docstring が元の存在定理の文のままです。たとえば `cutPairingScalar`（「Then the operator `∫ W♭ ⊗ W♭^*` over 𝖴∖G₁ is a scalar `c` between `0` and `1`」。定義は ‖W♭‖₂²/|I|）、`integralOffLift`（「Every element `y` … is the projection of a finite adelic element `x` …」）、`translatePairingOperator`（「There is a spherical Hecke operator `p` …」）、`sphericalHeckeOperator`、`splitHeckeElement`、`frameLoweringMatrix`、`definiteColumnBlock`。「何を定義したか」が一行目にありません。

**33. 等式の仮定で名前を入れている主張**
- 型：F7
- 確認済み：`hM : M = 9 * 𝔰.r ^ 2`（CutTailBound.lean:93）、`hμ : μ = 𝔰.fixerMeasure c` と `hK : K = …`（OpenCellBound.lean:453–454）、`hM₀ : M₀ = M ^ (9 * n)` と `hP : P = (M₀ ^ 5) ^ n`（:478–479）、`hg_eq : ∀ x, g x = s * (gramSection Z * …)`（:618）、`hξ : ξ = ratPoint …`（GlobalSieve.lean:375）、`hC`（SiegelTopBound.lean:331）、`hR`（候補 7）、`hF : ∀ y, F y = c • besselAverage …`（CutTailBound.lean:377）、`hq : Nat.card k = q`・`hr`・`hf`（BadTypes.lean:142・:210・:235）。
- 直し方：値を直接書くか、`let`／`set` にする。

**34. `kPred`：`𝔰.k − 1` を避けるための引数**
- 型：F7
- 場所（確認済み）：EnergyEstimate.lean の `{kPred : ℕ} (hk : 𝔰.k = kPred + 1)` が `prod_poissonConst_eq`（:180）、`sieve_constant_le`（:303）、`gramScalar_mul_headDensity`（:398）、`mul_sum_norm_sum_cosetAmplitude_sq_le`（:509）にあり、`normalizingConst S k`（:170）は k を引数に取りますが、使うのは k = 𝔰.k − 1 だけです。同じファイルの結論や、`pairingBoundSq`・`normalizedOrbitalIntegral`・`siegel_constant_eq` は `𝔰.k - 1` を直接書いています。
- 直し方：`normalizingConst S` を引数無しにし、`1 ≤ 𝔰.k` は `Filling` の条件（`pow_chain` から出る）で済ませる。

**35. `heckeAlgebra`：すべての空間に一斉に働く作用素の族として定義**
- 型：F7
- 場所：HeckeEigensystems.lean:188。確認済み。
- 起きていること：`Subalgebra ℂ (∀ {s} (V : Space D.E D.RowIndex s), End ℂ (D.principalForms V))` で、台は「ある球関数元 a から来る族」。これは「V と V' に同じ作用素を働かせて跡を比べる」ための形で、`sphericalAlgebra` の像です。元の a は ∃ の中にあり、`trace_mul_tupleIdem_eq` の証明は `T.prop` から a を取り出します。
- 直し方：主張を `a ∈ D.sphericalAlgebra` について述べ（「a の V への作用」を関数として定義）、族の型は使わない。数学としては「同じ試験関数」と言えば足ります。

**36. そのほか、証明の都合で決まった形**
- 型：F7
- 確認済み：
  - `sectionMatrix Z W`（GramSection.lean:108）：正則性のために二変数にし、γ_Z は W = Zᴴ での値。
  - `IsSpread`（FewTranslates.lean:45）：定義の中の `let α := finrank F / finrank W`（finrank W = 0 なら 0 と docstring が断る）。
  - `densitySum`（GlobalSieve.lean:553）：ℕ の再帰で、0 段は `![]` の頭。
  - `BoundsDecay`（:518）：すべての a と、`‖c v‖⁻¹ ≤ |realM v| / M` を満たすすべての c について、という形。使うのは c = 2πi/Φ_v(ϖ)（ポアソン和）と c = M（最後の成分が違う頭）の二つだけ（docstring）。
  - `Shape.besselGraph`（Average.lean:46）：半直積 R を G₁ × U(κ) のグラフとして。
  - `extendToAdeles`（GlobalSieve.lean:303）。
  - `unitarySignFrameY`（FillingData.lean:70）：`Nonempty.some` で取る枠。
  - `seal Finset.sum in` などの注釈（Basic.lean:132、Average.lean:133、MeanValue.lean:513、FillingData.lean:333、FillingLevel.lean:492、FiniteSieveSystem.lean:240、EnergyEstimate.lean:202）は検査を通すためのものです。

### G. 数の型の行き来（F8）

**37. ℝ と ℝ≥0∞（と ℝ≥0、ℂ）の行き来**
- 型：F8
- 確認済み：
  - `besselBallVolume : ℝ≥0∞`（LargeFunction.lean:496）と、同じ集合の体積を `.real` で書く `exists_stationary_point`（:415）・`besselBallVolume_le_of_period`（:757）。集合の書き方も `‖(subOnePair …).fst‖ ≤ 1` と `‖(besselPairHom x s).fst − 1‖ ≤ 1` の二通り。
  - `SchurLe W (D : ENNReal)`、`HasSchurBound … (B : ℝ) (D : ENNReal)`、`ENNReal.ofReal (B ^ (2 * w.length)) * D`、`ENNReal.ofReal deg⁻¹ * card Index`（Basic.lean:899–923、:1091）。
  - `pairingBoundSq : ℝ` と `ν.real .univ ≤ …`（OpenCellBound.lean:570）。そのための `toReal_inv_mul_mul_le`（:490）は ω を消すだけの補題です。
  - `sphereMass : ℝ≥0∞` と `sphereDensity : ℝ`（MeanValue.lean:203。sphereMass = sphereDensity / 2）。
  - `Z.massRatio : ℝ≥0∞` を `.toReal` で割る（FiniteSieveSystem.lean:125・:186・:230・:298、SiegelTopBound.lean:884、EnergyEstimate.lean:537）。`norm_div_massRatio_le`（FiniteSieveSystem.lean:94）はその変換の補題。`(F.headDensity …).toReal`、`P.modulus … : ℝ≥0∞`（GlobalToLocal.lean:497・:554）。
  - `Ψ : … → ℝ≥0`、和は `ℝ≥0∞`、右辺は `ENNReal.ofReal (… ).re`（SiegelTopBound.lean:528–534、:763–769）。
  - 篩の形式は ℂ 値で、`.re` を取って不等式（`sieve`、`densitySum`）、または `0 ≤ x`（ComplexOrder、FiniteSieveSystem.lean:230、SieveSystem.lean:269）。
  - `linkSecondMoment … ≤ .ofReal (…)`（EnergyEstimate.lean:663。前回 21）と、同じ界を ℝ で書く `sum_norm_sum_cosetAmplitude_sq_le`（:605）。
  - `besselAverageNormalization`（CutTailBound.lean:422）：`√(card I / (∫⁻ …).toReal)`、そのための `enorm_sqrt_div_sq_mul_eq`（:209）。
  - `scaledBesselLength y b ^ i` を `ENNReal.ofReal` に包んで `‖W y‖ₑ` に掛ける（Basic.lean:979、CutTailBound.lean:166）。
  - `finrank` を ℝ に上げた不等式（FewTranslates.lean:47・:156・:412）。
- 直し方：「L² ノルムの二乗」「体積」は一つの型（ℝ≥0∞ か ℝ）にそろえ、変換は定義の所で一度だけ。質量の比 `massRatio` は実数として定義する。

### H. 定数が ∃ で出てくる所（F2）

**38. 担当範囲では、名無しの数の定数はほとんど無く、∃ されているのは対象**
- 型：F2
- 確認済み：数はどれも主張に直書きです（候補 1〜4）。∃ で出てくるのは次の対象です。
  - 同じ部分群 Z が二度：`exists_intermediateGroup_norm_floorForm_div_le`（FiniteSieveSystem.lean:219）と `exists_intermediateGroup_sieveSystem`（:285）。冒頭の説明は「The subgroup is that of …」と同じ Z だと言いますが、主張は別々の ∃ です。(a) の条件（固定群を含む）は両方にくり返されます。Z は Frames/FixedLines.lean の構成のはずです（担当外、未確認）。
  - `exists_isKernelBound_gramSection`・`exists_isOpenCellBound` の (A, ν, m, t)、`exists_isCompact_enorm_integral_piKernel_le` の (A, t)。
  - `exists_unitary_schur_rep`（FillingData.lean:91）：`∃ rep, (∃ C, …) ∧ 既約 ∧ 連続 ∧ ∃ v, …` の 4 連言。
  - `exists_integralPlace`、`exists_isFillingData`、`exists_places_integralOff`（候補 8）。
  - `exists_step_sum_fiberPairing`（SiegelTopBound.lean:526）の Ψ。
  - `exists_injective_mem_besselU_and_isIntegralOff`（GlobalToLocal.lean:743）：`∃ r, 単射 ∧ … ∧ … ∧ … ∧ …` の 5 連言。
  - `exists_amplitudeSum_eq_sum_cosetAmplitude` の (t, σ, k)。
  - `exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm` の p、`exists_hecke_proj_eigenPart` の T。
- 直し方：Z は「`S.fixer Sg d` の逆像が生成する中間群」として定義し、二つの主張をその Z について述べる。

### I. docstring と中身のずれ、分かりにくい所

**39. ずれと、確かめられなかった食い違い**
- 確認済みのずれ：
  - `besselAverageMajorant_spec`・`normalizedBesselAverage_spec` の docstring「`m ≤ 301 r ^ 2`」と仮定 `m + 99 * 𝔰.r ^ 2 ≤ 400 * 𝔰.r ^ 2`（CutTailBound.lean:364・:375、:446・:460）。同値ですが、形が違います。
  - SieveSystem.lean の冒頭「with bounds `B₀`, `Λ`, `β`」と構造体の引数 `En`（候補 5）。
  - `scaledSiegelConst_eq_and_massRatio_le` の「there is a real `D > 0`」（候補 15）。
  - 存在定理の文のままの定義の docstring（候補 32）。
  - `IsAdmissible` の要約：SiegelTopBound.lean:41 は「…, `besselDegree`, the second moments, the number of Bessel coordinates, an index and the mass」、EnergyEstimate.lean:29 は「b, M and ϖ, κ_v, N, the constant `scaledSiegelConst`, the second moments, the number of Bessel coordinates and an index」、GlobalSieve.lean:32 は「among them `1 ≤ |S.realM v| ≤ b ^ 23` and `N ≤ b ^ (60 n)`」（前回 25b の続き）。
  - OpenCellBound.lean の `BesselSystem 𝔰 B f` の説明は「scale `B`」「`B ≥ 8 r`」で、Basic.lean の「size parameter b」と記号が違います。
  - FiniteSieveSystem.lean:127・:304 の証明の中で、`S.pow_chain` の二つ目の成分（`3 * 𝔰.n ^ 6 + 12 ≤ 𝔰.n ^ 7`）に `half_pow_le_inv_pow_six` という、`Filling` の別のフィールドと同じ名前を付けています（主張ではなく証明の中）。
- 確かめられなかった食い違い（定義が担当外で読んでいないもの）：
  - 双曲対の数。KloostermanSum.lean:21 は「`PlaceData ι T (m + 1)` … a basis of the middle space made of `m + 2` hyperbolic pairs」、FillingLevel.lean:95 と :571 は、第三引数が `𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5`（= 3ϱ + 6）のとき「3ϱ + 6 further hyperbolic pairs and an orthonormal part of size `k - (6ϱ + 13)`」。前者に従うと対は 3ϱ + 7 で、次元の勘定 k + 1 = (k − 6ϱ − 13) + 2(3ϱ + 7) とも合います。どちらの説明が正しいかは `PlaceData`／`HyperbolicBasis` の定義を見ないと決まりません。
  - `IsSteep.exists_stationary_point` の docstring（LargeFunction.lean:401）は周期の位相を「`exp (conj σ - σ)`」と書き、コードは `simpleRootSum s' - conj (simpleRootSum s')` を `laplaceIntegrand` に渡しています（:419）。一方 `besselIntegrand` は `wave (-simpleRootSum …)`。`laplaceIntegrand` が位相をどう使うか（符号を反転するか）は読んでいません。
  - `goodPoincare` の docstring「`#Ḡ · e₀ s P`」（SpanningTheorem.lean:127）。定義は `D.goodProjTranslate s ∘ₗ D.poincare` で、`goodProjTranslate` は担当外です。

**40. 読む人にとって分かりにくい構造**
- 確認済み：
  - 主張の前の変数が毎回くり返される：FiniteSieveSystem.lean の 8 つの補題はどれも `{E : Type} {𝔰 : Shape} [Field E] [CMType E] [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible] {T} [T.StarStable] {P : IntegralPlace (LocProd T)} {F : PlaceData …}` を書き直します。SobolevBound.lean・OpenCellBound.lean は名前空間を開かず `New.RealPlace.…`、`New.…` を宣言名に書きます。
  - `omit [WeilData E] [T.StarStable] in`、`omit [S.IsAdmissible] [Fact …] in` が点在し、どの主張がどの仮定を使うかが宣言ごとに違います（行頭の `omit` は GlobalSieve.lean に 21 行、SiegelTopBound.lean に 7 行）。`[ok : S.IsAdmissible]`（SiegelTopBound.lean:316）というインスタンス名もあります。
  - docstring が主張の全体を英文で言い直す形で、長いものは 20〜30 行（`sieve`、`sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity`、`exists_amplitudeSum_eq_sum_cosetAmplitude`、`lintegral_gramSection_integral_le`）。同じ記号の説明（「`G₁` be the unitary group of `r × r` matrices …」「`IsBoundedInCell` …」）が補題ごとにくり返されます。OpenCellBound.lean では 𝗀 の説明「|det Z|² − |D_ϱ|² … D_ϱ the leading principal minor of order ϱ」が 6 回出ます（`D_ϱ` は 8 行）。
  - 筋の上で要の関係が、補題の名前からは見つけにくい所にあります：Ω = {𝗀 > 0}（`mem_openCell_iff`）、𝗀 = |det|² ν²（`gramDiscReal_eq_norm_det_sq_mul`）、`pairingBoundSq` の指数の内訳（`scale_mul_le_pow`）、2403 の内訳（`sieve` の証明の中の `let`）、`3 * (20 * (r + k) ^ 2) + 99 * r ^ 2 ≤ 400 * r ^ 2`（`exponent_add_le_mul_sq_r`）。
  - `trace_heckeOnGood_eq` から `targetDim_eq_finrank_goodForms_spaceW` までの流れで、`D.targetDim` が「Y₀ の良い形式の次元」であることは定義（担当外）を見ないと分からず、主張は `D.targetDim = finrank (goodForms (spaceW j))` とだけ書かれます。

---

## 3. 読んだ範囲

**全部の主張を読んだファイル（27 のうち 27）**。冒頭の説明、すべての定義・構造体の全文、すべての定理・補題の docstring と主張（結論まで）を読みました。

- Bessel：Average.lean、Basic.lean、CutTailBound.lean、FillingData.lean、GramSection.lean、LargeFunction.lean、MeanValue.lean、OpenCellBound.lean、OpenCellPairing.lean、Orthonormality.lean、SchurBound.lean、SobolevBound.lean。
- MainTerm：BadTypes.lean、EnergyEstimate.lean、FillingLevel.lean、FiniteSieveSystem.lean、Frequencies.lean、GlobalSieve.lean、GlobalToLocal.lean、KloostermanSum.lean、SiegelTopBound.lean、SieveSystem.lean。
- Multiplicities：EqualMultiplicities.lean、HeckeEigensystems.lean。
- SecondMoment：FewTranslates.lean、PositiveType.lean、SpanningTheorem.lean。

**読んでいないもの・限界**

- 証明の本体は、冒頭に挙げた 10 個ほどを除いて読んでいません。したがって「どの仮定が本当に使われているか」「重複に見えるフィールドが本当に導けるか」は確かめていません。
- 担当外の定義は、位置と数行を grep で見ただけです：`scaledSiegelConst`、`identitySecondMoment`、`mainSecondMoment`、`besselDegree`、`tailScale`、`realM`、`frameScaleSq`、`Filling` のフィールド `half_pow_le_inv_pow_six`・`pow_chain`・`ten_pow_five_le_varrho`（Unfolding/Setup.lean）、`padTuple`・`unitOrOne`（Lib/General/Measure/IntegralOperators.lean）、`trace_eq_of_isCuspidalAt` の主張（Lib/Adelic/TraceFormula/CuspidalComparison.lean:74）、`enough_forms` の周辺（Reduction/ShortAndEnough.lean:405–459）。
- 読んでいない担当外の定義（報告の中で「未確認」と書いた所に関わるもの）：`PlaceData`・`HyperbolicBasis`・`IsLargeLatticeData`・`floorForm`・`lastEntryDensity`・`headDensity`・`massRatio`・`finHeadWeight`・`cutBesselLocalCorrelation`（Frames、Unfolding）、`laplaceIntegrand`・`IsSteep`・`IsPosition`・`HasLargeGap`・`HasGap`・`gapThreshold`（Lib、Appendix）、`goodProjTranslate`・`targetDim`・`rallisOperator`・`rallisTerm`（Determinant、UpperBound）、`termsOver`・`amplitude`・`amplitudeSum`・`termsOfLink`・`linkSecondMoment`・`IsOpenElement`・`fixer`（Unfolding、RemainingTerms。前回の報告で定義を見たものを含みます）。
- 件数は固定文字列の grep によるもので、空白の入れ方が違う書き方は数えていません。
- grh-par-*、grh-edit、grh-export、Lib の本体は読んでいません。
