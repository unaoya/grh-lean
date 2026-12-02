# 第 3 部の各段の定理：原稿を作った担当の「確かでない所」と、確かめた宣言の一覧

（サブエージェントの報告の末尾。原稿そのものは mainInequality.tex の第 3 部に入れた。）

## 1. どこまで書けたか

| 段（ラベル） | 書いた定理・補題 | 書いた定義 | 読んだ深さ | 残した todo |
|---|---|---|---|---|
| 写像を作る（sec:PM-map-build） | 4 | 3 | 主張と定義を読んだ。証明は `integral_mul_poincareAt` と `petersson_poincare` だけ読んだ | 1：$G_1$・$\vartheta$・$\mathcal{A}(V)$ への作用の定義、級数と周期の一般の等式 |
| 展開（sec:PM-unfold） | 1（倍率の補題）と、定理 thm:PM-unfold の再掲 | 4（群と還元、項、切り取り、振幅と二次モーメント） | 定義の本文を読んだ。`petersson_poincare` の証明は筋だけ | 1：`gramSchmidtMatrix`、積分の測度 |
| 和を二つに分ける（sec:PM-split） | 4 | 2（ベッセル部分群、$r_\psi$ と $\psi_U$） | 主張を読み、Moments と跡の証明を読んだ | 0 |
| 残りの項（sec:PM-remaining） | 7（出口 3 と、三つの材料、まとめ 3） | 1（項の分類） | 出口の証明を読んだ。三つの材料は主張だけ | 2：材料の中の量の定義、`NormOnePairOccursFrom` |
| 主項（sec:PM-main） | 2（出口）と、五つの段は宣言の要約 | 1（開いた元、固定群） | 出口は主張と証明の筋、五段は主張だけ | 1：五段の中の定義 |
| 組み立て（sec:PM-assemble、-isometry、-moment） | 線形代数 3、ほぼ等長 4、二次モーメント 4 | 2（誤差、因子） | 証明まで読んだ | 0 |
| 実素点（sec:PM-real） | 2（主張だけ） | 5 | 定義を読んだ。二つの定理は主張だけ | 1：`SieveSystem` などの中身 |

## 2. 原稿

## 3. 確かでない所

- **3.1 章の古い名前。**いま 3.1 章が引いている名前のうち、印 10 で変わったものがあります。
  - `BesselSeriesData.Fits.petersson_poincare` は無くなり、`BesselSeriesData.MatchesGradedSpace.petersson_poincare` になりました。
  - `MatchesGradedSpace`、`petersson_poincare` は、名前空間 `BesselSeriesData.` が要ります。
  - def:PM-filling の `IsAdmissible` は、`HasLevelAndSizeBounds` になりました。
- **thm:PM-moment に仮定が一つ抜けています。**Lean は、ほぼ等長に無い `HasBesselLocalBounds` を仮定しています。3.1 章の「定理 thm:PM-isometry のとおり」では、この仮定が落ちます。
- **$\bar{R}_0$ の定義域。**$\bar{R}_0$ は、有理点の $\mathsf{S}(E)$ ではなく、格子の基底での**有限アデール**の $\mathsf{S}(\mathbb{A}_f)$ の、$\bar{\mathsf G}$ への像です（`reducedImage` は `GFin` の部分群を取る）。3.1 章の「ベッセル部分群の像」は、この意味で読む必要があります。
- **書き手の計算。**ベッセル部分群が「枠の列で単冪」になることは、表から私が計算しました。Lean では確かめていません。
- **記号。**次の記号は、私がこの原稿で置いたものです。文書のほかの所との整合は確かめていません。
  - 原稿で置いた文字：$\mathrm{Pl}_i$、$\mathsf{K}$、$K^{\mathrm{std}}(M)$、$\mathsf{E}$、$\mathsf{L}$、$\mathrm{mn}$、$\mathrm{err}_{\mathrm{iso}}$、$\mathrm{fac}_{\mathrm{mom}}$、$\mathcal{T}(c,s,c')$、$\Gamma^*$、$\mathsf{g}$。
  - thm:PM-unfold の「主レベル $K$」は、$K^{\mathrm{std}}(M)$ のことです。
- **データの側。**$\bar{\mathsf{G}}$ の作用 $\rho$ を、標準のレベルの元 $k$ から作る所（`BesselPoincare` の側）は読んでいません。thm:PM-unfold の「したがって」の部分は、主張の組み合わせからの読みです。
- **未読の定義。**主項の五つの段と、三つの材料（大きさ・利得・個数）は、中の定義を読んでいません。式の形は Lean の主張を写しましたが、記号（$\mathrm{ts}$、$G_j$、$d$、$c^+$ など）の中身は未定義のまま、todo に残しました。
- **測度。**$G_\infty$ の上の測度 `volume` が何か（$G_1$ のハール測度の積か）は、読んでいません。
- **環境名。**`lemma` 環境を使いました。文書の前文に、この環境があるかは確かめていません。

## 確かめた Lean の宣言（`show_decl.py` で実在を確認。名前空間 `New.` を除く）

- **写像を作る**：`Data.besselPeriod`、`Data.poincareAt`、`Data.inner_poincareAt`、`Data.integral_mul_poincareAt`、`Data.poincare_eq_poincareMap_comp`、`BesselSeriesData.MatchesGradedSpace`、`BesselSeriesData.stdPrincipalLevel`、`BesselSeriesData.MatchesGradedSpace.cutBessel`、`.poincareSeries`、`.poincareMap`、`.coe_poincareMap`、`.integral_poincareSeries_eq_period_of_average`、`.petersson_poincare`
- **展開**：`BesselSeriesData.ratToInf`、`ratToFin`、`latticeStabilizer`、`principalLevel`、`reducedImage`、`classRep`、`translateByClassReps`、`termsOver`、`classUnipotent`、`classUnipotent₀`、`classFixerCutoff`、`classFixerCutoff_spec`、`classCutoff`、`reducedIndicator`、`reducedPoints`、`residueDomain`、`ratTriangle`、`besselFn`、`besselKernel`、`amplitude`、`amplitudeSum`、`secondMoment`、`HasAmplitudeBlocks`、`hasAmplitudeBlocks_smul_of_inner_eq`、`Shape.Form.besselU`
- **和を二つに分ける**：`Shape.Form.besselS`、`Shape.Form.partialUnitriangularGroup`、`BesselSeriesData.besselTranslate`、`besselTranslate_eq_zero`、`besselTranslate_one`、`besselTranslate_mul`、`adjoint_besselTranslate`、`hilbertSchmidtNorm_besselTranslate_comp`、`trace_besselTranslate`、`trace_besselTranslate_eq_mul_reducedChar`、`sum_norm_reducedCharMean_sq_le`、`re_sum_coeff_mul_trace_besselTranslate_le`、`unipotentChar`、`reducedChar`、`reducedCharMean`、`HasAmplitudeBlocks.adjoint_comp_rep_mul_right`、`HasAmplitudeBlocks.rep_comp_eq_comp_besselTranslate`、`HasAmplitudeBlocks.adjoint_comp_rep_mul_left`、`amplitudeSum_eq_inter_compl_add_inter`、`HasAmplitudeBlocks.hilbertSchmidtNorm_sub_besselTranslate_sq`、`exists_besselS_mem_termsOver`、`IsCentralProj.sum_norm_sq_conv_le`
- **残りの項**：`BesselSeriesData.secondMoment_compl_besselS_le`、`HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sub_besselTranslate_sq_le`、`HasAmplitudeBlocks.hilbertSchmidtNorm_sub_one_sq_le`、`HasAmplitudeBlocks.hilbertSchmidtNorm_sum_smul_sub_besselTranslate_sq_le`、`sqrt_secondMoment_compl_besselS_le`、`AvoidsScalarCosets`、`secondMoment_remainingTerms_le`、`linkSecondMoment_le_of_le_meetNorm`、`secondMoment_sub_cut_le`、`enorm_amplitudeSum_le_tsum_termSize`、`pairDiscriminant_sq_le`、`sum_pairDiscriminant_inv_le`、`termDisc`、`remainingTerms`、`CharsAgree`、`HasCellRank`、`cellRank`、`IsNear`、`boxedPoints`、`termsOfLink`、`linkSecondMoment`、`MeetsAt`、`meetNorm`、`link`
- **主項**：`BesselSeriesData.IsOpenElement`、`vectorFixer`、`fixer`、`InScalarCoset`、`secondMoment_fixer_isOpenElement_le`、`linkSecondMoment_isOpenElement_le`、`secondMoment_univ_eq_secondMoment_compl_besselS`、`exists_amplitudeSum_eq_sum_cosetAmplitude`、`cosetAmplitude`、`IsFillingData.cosetAmplitude_eq_kloostermanSum_smul`、`IsFillingData.siegel_sum_le_lintegral_sphere`、`sum_ratPoint_le_mul_add_integral_of_fourier_le`、`sieve_constant_le`
- **組み立て**：`isNearIsometry_of_hilbertSchmidtNorm_le`、`IsNearIsometry.proj_comp`、`IsNearIsometry`、`hilbertSchmidtNorm_one_sub_mul_comp_sq_le`、`inner_hilbertSchmidtVector_translate`、`BesselSeriesData.nearIsometryError`、`HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp`、`HasAmplitudeBlocks.hilbertSchmidtNorm_asAlgebraHom_comp_sq_le`、`HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le`、`secondMomentFactor`、`sum_secondMoment_le`、`HasAmplitudeBlocks.hilbertSchmidtNorm_sq_eq_secondMoment`、`HasAmplitudeBlocks.hilbertSchmidtNorm_adjoint_comp_sq_le`、`HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le`、`sum_secondMoment_inScalarCoset_le`、`secondMoment_fixer_univ_le`、`sum_not_isOpenElement_le`、`eight_mul_M_pow_mul_identitySecondMoment_le`
- **実素点**：`BesselSystem`、`IsCutPair`、`besselLength`、`InCut`、`HasLocalBounds`、`BesselSeriesData.HasBesselLocalBounds`、`BesselSeriesData.IsDiscreteSeriesBessel`、`DiscreteSeries.IsLaplaceDatum.laplace_method`、`DiscreteSeries.IsSteep.stationaryPeriodPoint_spec`
- **本文で触れただけで、`show_decl.py` では確かめていないもの**（ファイルを grep して見た）：`IsBesselFunction`（`Lib/DiscreteSeries/Bessel/Basic.lean`）、`FullOrCut`（`show_decl` で確認済み）、`piTensorElem`・`IsCentralProj`（確認済み）。
