## grh-snapshot

主不等式 `New.star_inequality`（`New/Reduction/MainInequality.lean:87`）：m·rem ≤ fa(log b)⁵。

- 上界の不等式は**一つの宣言になっていない**。主不等式の証明の中で、A(a) `span_short_integralRamified_eq_top`（短い形式が張る）、A(b) `indexLe_normalizedPoincare`（指数）、B `enough_forms`（十分な数の形式）を組み合わせ、族を選び（Mathlib の `exists_fun_fin_finrank_span_eq`）、余体積と指数に直す（`TwistedLattice.covolumeLe_of_normSqAt_le`、`TwistedLattice.IndexLe.mono`）。
- 下界の不等式は `New.Data.integral_forms_long_of_signedIndexAtLe`（`New/Determinant/Twist/LongForms.lean:214`）：一次独立な族 y が n ≥ (1−4/b²)d、指数 ≤ δ、余体積 ≤ c を満たせば d(main − 3L) ≤ c + 2δ。
- 比べると main が消える。足りない次元の分 n(main+L) ≤ d(main+L) に main ≥ 0（`mainAmount_nonneg`）を使う。この段だけが使う宣言の多くは、その証明（素数の和の粗い評価）。

上界・下界の不等式の中には入らない。上界の側は下界の根を使わず、下界の側も上界の根を使わない

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。）

### 主不等式が直接使う定理

| 定理 | モジュール | 役割 |
|---|---:|---:|
| `New.Data.HasLogBound.pos` | New.Setting.Magnitudes | 共有（上界・下界） |
| `New.Data.compositeLiftLogError_le_errorUnit` | New.UpperBound.Size.CompositeLiftSize | 推論の段だけ |
| `New.Data.exists_le_finrank_iSup_map_goodPoincare` | New.Spanning.EnoughForms | 上界の根 |
| `New.Data.finrank_sourceForm_le_two_mul` | New.AutomorphicForm.RamifiedSourceForms.RamificationProjection | 推論の段だけ |
| `New.Data.gainExponent_eq_zero_of_notMem` | New.UpperBound.GainExponentBounds | 推論の段だけ |
| `New.Data.hasGap_signsY_paramW` | New.YoungDiagram.TargetParameter | 共有（上界・下界） |
| `New.Data.hasLogBound_add` | New.Setting.Magnitudes | 共有（上界・下界） |
| `New.Data.hasLogBound_f` | New.Setting.Magnitudes | 共有（上界・下界） |
| `New.Data.hasLogBound_mul` | New.Setting.Magnitudes | 共有（上界・下界） |
| `New.Data.integralRamified_subset_integralRamifiedAt` | New.UpperBound.ProjectedPoincareIndex | 推論の段だけ |
| `New.Data.integral_forms_long_of_signedIndexAtLe` | New.LowerBound.Twist.LongForms | 下界の根 |
| `New.Data.le_constantBound` | New.Setting.Magnitudes | 共有（上界・下界） |
| `New.Data.le_of_hasLogBound` | New.Setting.Magnitudes | 共有（上界・下界） |
| `New.Data.localSourceExponent_le_allowedLoss_mul_finrank` | New.UpperBound.ProjectedPoincareIndex | 推論の段だけ |
| `New.Data.mainAmount_nonneg` | New.NumberTheory.Size.PrimeSumRemainder | 推論の段だけ |
| `New.Data.normSqAt_targetLattice` | New.ThetaLift.TargetLattice | 共有（下界） |
| `New.Data.prime_of_mem_smallNonsplitPrimes_union` | New.NumberTheory.Size.PrimeLossBounds | 推論の段だけ |
| `New.Data.projectedPoincareClassFactor_le_exp` | New.UpperBound.ProjectedPoincareNorm | 推論の段だけ |
| `New.Data.projectedPoincareClassFactor_pos` | New.UpperBound.ProjectedPoincareNorm | 共有（上界） |
| `New.Data.range_projectedPoincare` | New.UpperBound.ProjectedPoincare | 推論の段だけ |
| `New.Data.scale_inequalities` | New.Setting.Magnitudes | 共有（上界・下界） |
| `New.Data.shortSpanningThreshold_le_exp_errorUnit` | New.AutomorphicForm.RamifiedShortSpanning | 推論の段だけ |
| `New.Data.shortSpanningThreshold_pos` | New.AutomorphicForm.RamifiedShortSpanning | 推論の段だけ |
| `New.Data.signedIndexAtLe_projectedPoincare` | New.UpperBound.ProjectedPoincareIndex | 上界の根 |
| `New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | New.UpperBound.TheoremASpanning | 上界の根 |
| `New.Data.sum_allowedLoss_mul_log_le` | New.NumberTheory.Size.PrimeLossBounds | 推論の段だけ |
| `New.Data.sum_gain_mul_log_sub_sum_gainExponent_mul_log_le` | New.UpperBound.GainExponentBounds | 推論の段だけ |
| `New.Data.targetDim_pos` | New.PoincareMap.NearIsometry.ReductionNearIsometry | 共有（上界） |
| `New.TwistedLattice.SignedIndexAtLe.mono` | New.Lattice.TwistedLattice | 推論の段だけ |
| `New.TwistedLattice.covolumeLe_of_normSqAt_le` | New.Lattice.TwistedLattice | 共有（下界） |

### 推論の段だけが使う宣言（上界・下界の閉包の外）

| 宣言 | モジュール | 種類 | 使う（この中の） |
|---|---:|---:|---:|
| `New.Data.abs_log_M_mul_rootDisc_le` | New.NumberTheory.Fields.FieldSizes.ArithmeticScaleBounds | thm | — |
| `New.Data.card_aPlaces` | New.NumberTheory.Size.PrimeSumRemainder | thm | `Parameters.card_placeClass_eq_one_eq_towerDeg` |
| `New.Data.card_aPlaces_mul_excess_le` | New.NumberTheory.Size.PrimeSumRemainder | thm | `mul_jetSize_sub_mainPrimeSum_sub_le` |
| `New.Data.chainCombinationLogError_le` | New.UpperBound.Size.ChainSize | thm | `_private.New.UpperBound.Size.ChainSize.0.New.Data.jetMapConjugateExponent_sub_rowSize_le` |
| `New.Data.compositeLiftLogError_le_errorUnit` | New.UpperBound.Size.CompositeLiftSize | thm | `card_aPlaces_mul_excess_le`、`chainCombinationLogError_le`、`rowSizeSlack_le_errorUnit_div_two` |
| `New.Data.directionAmount_mem_Icc` | New.NumberTheory.Size.PrimeSumRemainder | thm | `card_aPlaces`、`jetSize_sub_primeSum_mem_Icc`、`towerDeg_le_card_bPlaces_mul` |
| `New.Data.divisibilityError_eq_zero` | New.NumberTheory.Size.PrimeLossBounds | thm | — |
| `New.Data.finrank_sourceForm_le_two_mul` | New.AutomorphicForm.RamifiedSourceForms.RamificationProjection | thm | — |
| `New.Data.gainExponent_eq_zero_of_notMem` | New.UpperBound.GainExponentBounds | thm | `divisibilityError_eq_zero` |
| `New.Data.integralRamified_subset_integralRamifiedAt` | New.UpperBound.ProjectedPoincareIndex | thm | — |
| `New.Data.jetSize_sub_mainPrimeSum_le` | New.NumberTheory.Size.PrimeSumRemainder | thm | `re_logDerivMean_one` |
| `New.Data.jetSize_sub_primeSum_mem_Icc` | New.NumberTheory.Size.PrimeSumRemainder | thm | `primeSum_mem_Icc` |
| `New.Data.lambdaKResidueClass_mul_posPart_le_ite` | New.NumberTheory.Size.PrimeSumRemainder | thm | `lambdaKResidueClass_le_two_mul_vonMangoldt` |
| `New.Data.le_mainAmount` | New.NumberTheory.Size.PrimeSumRemainder | thm | `card_aPlaces`、`directionAmount_mem_Icc` |
| `New.Data.liftQuotient` | New.NumberTheory.Size.PrimeLossBounds | def | — |
| `New.Data.liftQuotient_spec` | New.NumberTheory.Size.PrimeLossBounds | thm | `liftQuotient` |
| `New.Data.localSourceExponent_le_allowedLoss_mul_finrank` | New.UpperBound.ProjectedPoincareIndex | thm | — |
| `New.Data.mainAmount_nonneg` | New.NumberTheory.Size.PrimeSumRemainder | thm | `le_mainAmount` |
| `New.Data.mul_jetSize_sub_mainPrimeSum_sub_le` | New.NumberTheory.Size.PrimeSumRemainder | thm | `abs_log_M_mul_rootDisc_le`、`jetSize_sub_mainPrimeSum_le` |
| `New.Data.primeSum_le` | New.NumberTheory.Size.PrimeSumRemainder | thm | `lambdaKResidueClass_mul_posPart_le_ite`、`sum_vonMangoldt_div_le` |
| `New.Data.primeSum_mem_Icc` | New.NumberTheory.Size.PrimeSumRemainder | thm | `primeSum_le`、`lambdaKResidueClass_nonneg` |
| `New.Data.prime_of_mem_smallNonsplitPrimes_union` | New.NumberTheory.Size.PrimeLossBounds | thm | — |
| `New.Data.projectedPoincareClassFactor_le_exp` | New.UpperBound.ProjectedPoincareNorm | thm | — |
| `New.Data.range_projectedPoincare` | New.UpperBound.ProjectedPoincare | thm | — |
| `New.Data.rowSizeSlack_le_errorUnit_div_two` | New.UpperBound.Size.ChainSize | thm | — |
| `New.Data.shortSpanningThreshold_le_exp_errorUnit` | New.AutomorphicForm.RamifiedShortSpanning | thm | — |
| `New.Data.shortSpanningThreshold_pos` | New.AutomorphicForm.RamifiedShortSpanning | thm | — |
| `New.Data.sum_allowedLoss_mul_log_le` | New.NumberTheory.Size.PrimeLossBounds | thm | `liftQuotient`、`liftQuotient_spec` |
| `New.Data.sum_gain_mul_log_sub_sum_gainExponent_mul_log_le` | New.UpperBound.GainExponentBounds | thm | `prime_of_mem_smallNonsplitPrimes_union`、`sum_allowedLoss_mul_log_le`、`sum_log_smallNonsplitPrimes_union_le` |
| `New.Data.sum_log_smallNonsplitPrimes_union_le` | New.NumberTheory.Size.PrimeLossBounds | thm | — |
| `New.Data.towerDeg_le_card_bPlaces_mul` | New.Setting.AdmissibleData | thm | — |
| `New.Parameters.card_placeClass_eq_one_eq_towerDeg` | New.Setting.FieldsAndPlaces | thm | — |
| `New.TwistedLattice.SignedIndexAtLe.mono` | New.Lattice.TwistedLattice | thm | — |
| `New.lambdaKResidueClass_le_two_mul_vonMangoldt` | New.NumberTheory.Zeros.PrimeError | thm | `one_sub_chiK_mem_Icc` |
| `New.lambdaKResidueClass_nonneg` | New.NumberTheory.Zeros.PrimeError | thm | `one_sub_chiK_mem_Icc` |
| `New.one_sub_chiK_mem_Icc` | New.NumberTheory.Zeros.PrimeError | thm | — |
| `New.re_logDerivMean_one` | New.NumberTheory.Zeros.PrimeError | thm | `re_logDerivMean_one_eq_add_re_logDeriv` |
| `New.re_logDerivMean_one_eq_add_re_logDeriv` | New.NumberTheory.Zeros.PrimeError | thm | — |
| `New.star_inequality` | New.MainInequality | thm | `compositeLiftLogError_le_errorUnit`、`finrank_sourceForm_le_two_mul`、`gainExponent_eq_zero_of_notMem`、`integralRamified_subset_integralRamifiedAt`、`localSourceExponent_le_allowedLoss_mul_finrank`、`mainAmount_nonneg`、`prime_of_mem_smallNonsplitPrimes_union`、`projectedPoincareClassFactor_le_exp`、`range_projectedPoincare`、`shortSpanningThreshold_le_exp_errorUnit`、`shortSpanningThreshold_pos`、`sum_allowedLoss_mul_log_le`、`sum_gain_mul_log_sub_sum_gainExponent_mul_log_le`、`TwistedLattice.SignedIndexAtLe.mono` |
| `New.sum_vonMangoldt_div_le` | New.NumberTheory.Zeros.PrimeError | thm | — |
| `_private.New.UpperBound.Size.ChainSize.0.New.Data.jetMapConjugateExponent_sub_rowSize_le` | New.UpperBound.Size.ChainSize | thm | — |

### 図

主不等式（二重枠）から、上界の根・下界の根（台形）と、推論の段だけが使う補題へ。尺度の比較（`le_of_hasLogBound` など）とインスタンスは省いた（上の表にはある）。

```mermaid
flowchart TD
  n0["N_prime"]
  n1["abs_log_M_mul_rootDisc_le"]
  n2["card_GL_dvd_chosenGroupOrder"]
  n3["card_X"]
  n4["card_Y_le"]
  n5["card_aPlaces"]
  n6["card_aPlaces_mul_excess_le"]
  n7["card_stdClasses_le_exp"]
  n8["chainCombinationLogError_le"]
  n9["chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes"]
  n10["compositeLiftLogError_le_errorUnit"]
  n11["diagramWeight_le_rowMainLength_add_rowSlack"]
  n12["directionAmount_mem_Icc"]
  n13["divisibilityError_eq_zero"]
  n14[/"exists_le_finrank_iSup_map_goodPoincare"/]
  n15["exp_logB"]
  n16["expandedTranslationLogBound_le"]
  n17["f_div_N_sub_one_le"]
  n18["finrank_sourceForm_le_two_mul"]
  n19["gainExponent_eq_zero_of_notMem"]
  n20["gain_eq_zero"]
  n21["hasGap_signsY_paramW"]
  n22["hasLogBound_rootDisc"]
  n23["integralRamified_subset_integralRamifiedAt"]
  n24[\"integral_forms_long_of_signedIndexAtLe"\]
  n25["isLevel_levelX"]
  n26["jetSize_mem_Icc"]
  n27["jetSize_sub_mainPrimeSum_le"]
  n28["jetSize_sub_primeSum_mem_Icc"]
  n29["lambdaKResidueClass_mul_posPart_le_ite"]
  n30["le_finrank_ramifiedSourceForm"]
  n31["le_mainAmount"]
  n32["liftQuotient_spec"]
  n33["localSourceExponent_le_allowedLoss_mul_finrank"]
  n34["localSourceModule_spec"]
  n35["log_M_div_bigOmega_mem_Icc"]
  n36["log_N_mem_Icc_logLevelTarget"]
  n37["mainAmount_nonneg"]
  n38["mul_jetSize_sub_mainPrimeSum_sub_le"]
  n39["n_apply_zero"]
  n40["normSqAt_targetLattice"]
  n41["primeSum_le"]
  n42["primeSum_mem_Icc"]
  n43["prime_of_mem_smallNonsplitPrimes_union"]
  n44["principalLevel_le_levelX"]
  n45["projectedPoincareClassFactor_le_exp"]
  n46["projectedPoincareClassFactor_pos"]
  n47["range_projectedPoincare"]
  n48["rowMainLength_add_rowSlack_le"]
  n49["rowSizeSlack_le_errorUnit_div_two"]
  n50["shortSpanningThreshold_le_exp_errorUnit"]
  n51["shortSpanningThreshold_pos"]
  n52[/"signedIndexAtLe_projectedPoincare"/]
  n53[/"span_setOf_normSqAt_projectedPoincare_le_eq_top"/]
  n54["sum_allowedLoss_mul_log_le"]
  n55["sum_gain_mul_log_sub_sum_gainExponent_mul_log_le"]
  n56["sum_log_smallNonsplitPrimes_union_le"]
  n57["targetDim_pos"]
  n58["towerDeg_le_card_bPlaces_mul"]
  n59["weight_eq"]
  n60["weight_le_b"]
  n61["weight_mem_Icc"]
  n62["Parameters.card_placeClass_eq_one_eq_towerDeg"]
  n63["Parameters.d_prime"]
  n64["Parameters.numInfPlaces_E"]
  n65["TwistedLattice.SignedIndexAtLe.mono"]
  n66["TwistedLattice.covolumeLe_of_normSqAt_le"]
  n67["lambdaKResidueClass_le_two_mul_vonMangoldt"]
  n68["lambdaKResidueClass_nonneg"]
  n69["one_sub_chiK_mem_Icc"]
  n70["re_logDerivMean_one"]
  n71["re_logDerivMean_one_eq_add_re_logDeriv"]
  n72[["star_inequality"]]
  n73["sum_vonMangoldt_div_le"]
  n74["_private.New.UpperBound.Size.ChainSize.0.New.Data.jetMapConjugateExponent_sub_rowSize_le"]
  n1 --> n22
  n5 --> n62
  n6 --> n38
  n8 --> n3
  n8 --> n7
  n8 --> n25
  n8 --> n44
  n8 --> n74
  n10 --> n6
  n10 --> n8
  n10 --> n16
  n10 --> n49
  n12 --> n5
  n12 --> n15
  n12 --> n28
  n12 --> n58
  n12 --> n59
  n12 --> n60
  n18 --> n17
  n18 --> n30
  n19 --> n9
  n19 --> n13
  n19 --> n20
  n27 --> n22
  n27 --> n70
  n28 --> n26
  n28 --> n42
  n29 --> n61
  n29 --> n67
  n31 --> n5
  n31 --> n12
  n33 --> n34
  n37 --> n31
  n38 --> n1
  n38 --> n27
  n38 --> n36
  n41 --> n29
  n41 --> n73
  n42 --> n41
  n42 --> n68
  n43 --> n0
  n45 --> n2
  n45 --> n4
  n45 --> n7
  n49 --> n35
  n50 --> n39
  n51 --> n3
  n51 --> n39
  n51 --> n63
  n54 --> n32
  n55 --> n20
  n55 --> n43
  n55 --> n54
  n55 --> n56
  n62 --> n64
  n67 --> n69
  n68 --> n69
  n70 --> n71
  n72 --> n10
  n72 --> n14
  n72 --> n18
  n72 --> n19
  n72 --> n21
  n72 --> n23
  n72 --> n24
  n72 --> n33
  n72 --> n37
  n72 --> n40
  n72 --> n43
  n72 --> n45
  n72 --> n46
  n72 --> n47
  n72 --> n50
  n72 --> n51
  n72 --> n52
  n72 --> n53
  n72 --> n54
  n72 --> n55
  n72 --> n57
  n72 --> n65
  n72 --> n66
  n74 --> n11
  n74 --> n48
  class n0 shared
  class n1 ded
  class n2 shared
  class n3 shared
  class n4 shared
  class n5 ded
  class n6 ded
  class n7 shared
  class n8 ded
  class n9 shared
  class n10 ded
  class n11 shared
  class n12 ded
  class n13 ded
  class n14 up
  class n15 shared
  class n16 shared
  class n17 shared
  class n18 ded
  class n19 ded
  class n20 shared
  class n21 shared
  class n22 shared
  class n23 ded
  class n24 lo
  class n25 shared
  class n26 shared
  class n27 ded
  class n28 ded
  class n29 ded
  class n30 shared
  class n31 ded
  class n32 ded
  class n33 ded
  class n34 shared
  class n35 shared
  class n36 shared
  class n37 ded
  class n38 ded
  class n39 shared
  class n40 shared
  class n41 ded
  class n42 ded
  class n43 ded
  class n44 shared
  class n45 ded
  class n46 shared
  class n47 ded
  class n48 shared
  class n49 ded
  class n50 ded
  class n51 ded
  class n52 up
  class n53 up
  class n54 ded
  class n55 ded
  class n56 ded
  class n57 shared
  class n58 ded
  class n59 shared
  class n60 shared
  class n61 shared
  class n62 ded
  class n63 shared
  class n64 shared
  class n65 ded
  class n66 shared
  class n67 ded
  class n68 ded
  class n69 ded
  class n70 ded
  class n71 ded
  class n72 star
  class n73 ded
  class n74 ded
  classDef star stroke-width:3px
  classDef up stroke-dasharray:4 2
  classDef lo stroke-dasharray:1 2
  classDef shared opacity:0.7
```

