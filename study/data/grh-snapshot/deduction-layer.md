## grh-snapshot

主不等式 `New.star_inequality`（`New/Reduction/MainInequality.lean:87`）：m·rem ≤ fa(log b)⁵。

- 上界の不等式は**一つの宣言になっていない**。主不等式の証明の中で、A(a) `span_short_integralRamified_eq_top`（短い形式が張る）、A(b) `indexLe_normalizedPoincare`（指数）、B `enough_forms`（十分な数の形式）を組み合わせ、族を選び（Mathlib の `exists_fun_fin_finrank_span_eq`）、余体積と指数に直す（`TwistedLattice.covolumeLe_of_normSqAt_le`、`TwistedLattice.IndexLe.mono`）。
- 下界の不等式は `New.Data.integral_forms_long`（`New/Determinant/Twist/LongForms.lean:214`）：一次独立な族 y が n ≥ (1−4/b²)d、指数 ≤ δ、余体積 ≤ c を満たせば d(main − 3L) ≤ c + 2δ。
- 比べると main が消える。足りない次元の分 n(main+L) ≤ d(main+L) に main ≥ 0（`mainAmount_nonneg`）を使う。この段だけが使う宣言の多くは、その証明（素数の和の粗い評価）。

上界・下界の不等式の中には入らない。上界の側は下界の根を使わず、下界の側も上界の根を使わない

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。）

### 主不等式が直接使う定理

| 定理 | モジュール | 役割 |
|---|---:|---:|
| `New.Data.HasLogBound.pos` | New.Setting.Magnitudes | 共有（上界・下界） |
| `New.Data.exists_le_finrank_iSup_map_goodPoincare` | New.Spanning.EnoughForms | 上界の根 |
| `New.Data.finrank_sourceForm_le_two_mul` | New.AutomorphicForm.RamifiedSourceForms.RamificationProjection | 共有（上界） |
| `New.Data.gainExponent_eq_zero_of_notMem` | New.UpperBound.NormalizedPoincare | 共有（上界） |
| `New.Data.hasGap_signsY_paramW` | New.YoungDiagram.TargetParameter | 共有（上界・下界） |
| `New.Data.hasLogBound_add` | New.Setting.Magnitudes | 共有（上界・下界） |
| `New.Data.hasLogBound_f` | New.Setting.Magnitudes | 共有（上界・下界） |
| `New.Data.hasLogBound_mul` | New.Setting.Magnitudes | 共有（上界・下界） |
| `New.Data.integralRamified_subset_integralRamifiedAt` | New.UpperBound.TheoremAIndex | 共有（上界） |
| `New.Data.integral_forms_long_of_signedIndexAtLe` | New.LowerBound.Twist.LongForms | 共有（下界） |
| `New.Data.le_constantBound` | New.Setting.Magnitudes | 共有（上界・下界） |
| `New.Data.le_of_hasLogBound` | New.Setting.Magnitudes | 共有（上界・下界） |
| `New.Data.localSourceExponent_le_allowedLoss_mul_finrank` | New.UpperBound.TheoremAIndex | 共有（上界） |
| `New.Data.mainAmount_nonneg` | New.NumberTheory.Size.PrimeSumRemainder | 推論の段だけ |
| `New.Data.normSqAt_targetLattice` | New.ThetaLift.TargetLattice | 共有（下界） |
| `New.Data.prime_of_mem_smallNonsplitPrimes_union` | New.NumberTheory.Size.PrimeLossBounds | 共有（上界） |
| `New.Data.projectedPoincareClassFactor_le_exp` | New.UpperBound.ProjectedPoincareNorm | 推論の段だけ |
| `New.Data.projectedPoincareClassFactor_pos` | New.UpperBound.ProjectedPoincareNorm | 推論の段だけ |
| `New.Data.range_projectedPoincare` | New.UpperBound.ProjectedPoincare | 推論の段だけ |
| `New.Data.scale_inequalities` | New.Setting.Magnitudes | 共有（上界・下界） |
| `New.Data.shortSpanningThreshold_le_exp_errorUnit` | New.AutomorphicForm.RamifiedShortSpanning | 推論の段だけ |
| `New.Data.shortSpanningThreshold_pos` | New.AutomorphicForm.RamifiedShortSpanning | 推論の段だけ |
| `New.Data.signedIndexAtLe_projectedPoincare` | New.UpperBound.TheoremAIndex | 推論の段だけ |
| `New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` | New.UpperBound.TheoremASpanning | 共有（上界） |
| `New.Data.sum_allowedLoss_mul_log_le` | New.NumberTheory.Size.PrimeLossBounds | 共有（上界） |
| `New.Data.sum_gain_mul_log_sub_sum_gainExponent_mul_log_le` | New.UpperBound.NormalizedPoincare | 推論の段だけ |
| `New.Data.targetDim_pos` | New.PoincareMap.NearIsometry.ReductionNearIsometry | 共有（上界） |
| `New.TwistedLattice.SignedIndexAtLe.mono` | New.Lattice.TwistedLattice | 推論の段だけ |
| `New.TwistedLattice.covolumeLe_of_normSqAt_le` | New.Lattice.TwistedLattice | 共有（下界） |

### 推論の段だけが使う宣言（上界・下界の閉包の外）

| 宣言 | モジュール | 種類 | 使う（この中の） |
|---|---:|---:|---:|
| `New.Data.card_aPlaces` | New.NumberTheory.Size.PrimeSumRemainder | thm | `Parameters.card_placeClass_eq_one_eq_towerDeg` |
| `New.Data.directionAmount_mem_Icc` | New.NumberTheory.Size.PrimeSumRemainder | thm | `card_aPlaces`、`jetSize_sub_primeSum_mem_Icc`、`towerDeg_le_card_bPlaces_mul` |
| `New.Data.jetSize_sub_primeSum_mem_Icc` | New.NumberTheory.Size.PrimeSumRemainder | thm | `primeSum_mem_Icc` |
| `New.Data.lambdaKResidueClass_mul_posPart_le_ite` | New.NumberTheory.Size.PrimeSumRemainder | thm | `lambdaKResidueClass_le_two_mul_vonMangoldt` |
| `New.Data.le_mainAmount` | New.NumberTheory.Size.PrimeSumRemainder | thm | `card_aPlaces`、`directionAmount_mem_Icc` |
| `New.Data.mainAmount_nonneg` | New.NumberTheory.Size.PrimeSumRemainder | thm | `le_mainAmount` |
| `New.Data.primeSum_le` | New.NumberTheory.Size.PrimeSumRemainder | thm | `lambdaKResidueClass_mul_posPart_le_ite`、`sum_vonMangoldt_div_le` |
| `New.Data.primeSum_mem_Icc` | New.NumberTheory.Size.PrimeSumRemainder | thm | `primeSum_le`、`lambdaKResidueClass_nonneg` |
| `New.Data.projectedPoincareClassFactor_le_exp` | New.UpperBound.ProjectedPoincareNorm | thm | — |
| `New.Data.projectedPoincareClassFactor_pos` | New.UpperBound.ProjectedPoincareNorm | thm | — |
| `New.Data.range_projectedPoincare` | New.UpperBound.ProjectedPoincare | thm | — |
| `New.Data.shortSpanningThreshold_le_exp_errorUnit` | New.AutomorphicForm.RamifiedShortSpanning | thm | — |
| `New.Data.shortSpanningThreshold_pos` | New.AutomorphicForm.RamifiedShortSpanning | thm | — |
| `New.Data.signedIndexAtLe_projectedPoincare` | New.UpperBound.TheoremAIndex | thm | `_private.New.UpperBound.TheoremAIndex.0.New.Data.colengthDvd_comap_zpow_smul_projectedPoincare` |
| `New.Data.sum_gain_mul_log_sub_sum_gainExponent_mul_log_le` | New.UpperBound.NormalizedPoincare | thm | `sum_log_smallNonsplitPrimes_union_le` |
| `New.Data.sum_log_smallNonsplitPrimes_union_le` | New.NumberTheory.Size.PrimeLossBounds | thm | — |
| `New.Data.towerDeg_le_card_bPlaces_mul` | New.Setting.AdmissibleData | thm | — |
| `New.Data.zpow_smul_projectedPoincare_mem_integralVectors` | New.UpperBound.TheoremAIndex | thm | — |
| `New.Parameters.card_placeClass_eq_one_eq_towerDeg` | New.Setting.FieldsAndPlaces | thm | — |
| `New.TwistedLattice.SignedIndexAtLe.mono` | New.Lattice.TwistedLattice | thm | — |
| `New.lambdaKResidueClass_le_two_mul_vonMangoldt` | New.NumberTheory.Zeros.PrimeError | thm | `one_sub_chiK_mem_Icc` |
| `New.lambdaKResidueClass_nonneg` | New.NumberTheory.Zeros.PrimeError | thm | `one_sub_chiK_mem_Icc` |
| `New.one_sub_chiK_mem_Icc` | New.NumberTheory.Zeros.PrimeError | thm | — |
| `New.star_inequality` | New.MainInequality | thm | `mainAmount_nonneg`、`projectedPoincareClassFactor_le_exp`、`projectedPoincareClassFactor_pos`、`range_projectedPoincare`、`shortSpanningThreshold_le_exp_errorUnit`、`shortSpanningThreshold_pos`、`signedIndexAtLe_projectedPoincare`、`sum_gain_mul_log_sub_sum_gainExponent_mul_log_le`、`TwistedLattice.SignedIndexAtLe.mono` |
| `New.sum_vonMangoldt_div_le` | New.NumberTheory.Zeros.PrimeError | thm | — |
| `_private.New.UpperBound.TheoremAIndex.0.New.Data.colengthDvd_comap_zpow_smul_projectedPoincare` | New.UpperBound.TheoremAIndex | thm | `zpow_smul_projectedPoincare_mem_integralVectors` |

### 図

主不等式（二重枠）から、上界の根・下界の根（台形）と、推論の段だけが使う補題へ。尺度の比較（`le_of_hasLogBound` など）とインスタンスは省いた（上の表にはある）。

```mermaid
flowchart TD
  n0["ColengthDvd.comap"]
  n1["ColengthDvd.map"]
  n2["card_GL_dvd_chosenGroupOrder"]
  n3["card_X"]
  n4["card_Y_le"]
  n5["card_aPlaces"]
  n6["card_stdClasses_le_exp"]
  n7["directionAmount_mem_Icc"]
  n8[/"exists_le_finrank_iSup_map_goodPoincare"/]
  n9["exp_logB"]
  n10["finrank_sourceForm_le_two_mul"]
  n11["gainExponent_eq_zero_of_notMem"]
  n12["gain_eq_zero"]
  n13["hasGap_signsY_paramW"]
  n14["integralRamified_subset_integralRamifiedAt"]
  n15["integral_forms_long_of_signedIndexAtLe"]
  n16["jetSize_mem_Icc"]
  n17["jetSize_sub_primeSum_mem_Icc"]
  n18["lambdaKResidueClass_mul_posPart_le_ite"]
  n19["le_mainAmount"]
  n20["localSourceExponent_le_allowedLoss_mul_finrank"]
  n21["localSourceModule_spec"]
  n22["mainAmount_nonneg"]
  n23["mem_integralVectors_targetLattice"]
  n24["n_apply_zero"]
  n25["normSqAt_targetLattice"]
  n26["primeSum_le"]
  n27["primeSum_mem_Icc"]
  n28["prime_of_mem_smallNonsplitPrimes_union"]
  n29["projectedPoincareClassFactor_le_exp"]
  n30["projectedPoincareClassFactor_pos"]
  n31["range_projectedPoincare"]
  n32["shortSpanningThreshold_le_exp_errorUnit"]
  n33["shortSpanningThreshold_pos"]
  n34["signedIndexAtLe_projectedPoincare"]
  n35["span_setOf_normSqAt_projectedPoincare_le_eq_top"]
  n36["sum_allowedLoss_mul_log_le"]
  n37["sum_gain_mul_log_sub_sum_gainExponent_mul_log_le"]
  n38["sum_log_smallNonsplitPrimes_union_le"]
  n39["targetDim_pos"]
  n40["towerDeg_le_card_bPlaces_mul"]
  n41["weight_eq"]
  n42["weight_le_b"]
  n43["weight_mem_Icc"]
  n44["zpow_smul_lowerChainAtLevel_projectedPoincare_mem_integralForm"]
  n45["zpow_smul_projectedPoincare_mem_integralVectors"]
  n46["Parameters.card_placeClass_eq_one_eq_towerDeg"]
  n47["Parameters.d_prime"]
  n48["Parameters.numInfPlaces_E"]
  n49["TwistedLattice.IndexAtLe.signedIndexAtLe_of_zpow_smul"]
  n50["TwistedLattice.SignedIndexAtLe.mono"]
  n51["TwistedLattice.covolumeLe_of_normSqAt_le"]
  n52["TwistedLattice.indexAtLe_card_mul"]
  n53["TwistedLattice.indexAtLe_of_colengthDvd"]
  n54["lambdaKResidueClass_le_two_mul_vonMangoldt"]
  n55["lambdaKResidueClass_nonneg"]
  n56["one_sub_chiK_mem_Icc"]
  n57[["star_inequality"]]
  n58["sum_vonMangoldt_div_le"]
  n59["_private.New.UpperBound.TheoremAIndex.0.New.Data.colengthDvd_comap_zpow_smul_projectedPoincare"]
  n5 --> n46
  n7 --> n5
  n7 --> n9
  n7 --> n17
  n7 --> n40
  n7 --> n41
  n7 --> n42
  n17 --> n16
  n17 --> n27
  n18 --> n43
  n18 --> n54
  n19 --> n5
  n19 --> n7
  n22 --> n19
  n26 --> n18
  n26 --> n58
  n27 --> n26
  n27 --> n55
  n29 --> n2
  n29 --> n4
  n29 --> n6
  n32 --> n24
  n33 --> n3
  n33 --> n24
  n33 --> n47
  n34 --> n1
  n34 --> n49
  n34 --> n52
  n34 --> n53
  n34 --> n59
  n37 --> n12
  n37 --> n28
  n37 --> n36
  n37 --> n38
  n45 --> n23
  n45 --> n44
  n46 --> n48
  n54 --> n56
  n55 --> n56
  n57 --> n8
  n57 --> n10
  n57 --> n11
  n57 --> n13
  n57 --> n14
  n57 --> n15
  n57 --> n20
  n57 --> n22
  n57 --> n25
  n57 --> n28
  n57 --> n29
  n57 --> n30
  n57 --> n31
  n57 --> n32
  n57 --> n33
  n57 --> n34
  n57 --> n35
  n57 --> n36
  n57 --> n37
  n57 --> n39
  n57 --> n50
  n57 --> n51
  n59 --> n0
  n59 --> n21
  n59 --> n45
  class n0 shared
  class n1 shared
  class n2 shared
  class n3 shared
  class n4 shared
  class n5 ded
  class n6 shared
  class n7 ded
  class n8 up
  class n9 shared
  class n10 shared
  class n11 shared
  class n12 shared
  class n13 shared
  class n14 shared
  class n15 shared
  class n16 shared
  class n17 ded
  class n18 ded
  class n19 ded
  class n20 shared
  class n21 shared
  class n22 ded
  class n23 shared
  class n24 shared
  class n25 shared
  class n26 ded
  class n27 ded
  class n28 shared
  class n29 ded
  class n30 ded
  class n31 ded
  class n32 ded
  class n33 ded
  class n34 ded
  class n35 shared
  class n36 shared
  class n37 ded
  class n38 ded
  class n39 shared
  class n40 ded
  class n41 shared
  class n42 shared
  class n43 shared
  class n44 shared
  class n45 ded
  class n46 ded
  class n47 shared
  class n48 shared
  class n49 shared
  class n50 ded
  class n51 shared
  class n52 shared
  class n53 shared
  class n54 ded
  class n55 ded
  class n56 ded
  class n57 star
  class n58 ded
  class n59 ded
  classDef star stroke-width:3px
  classDef up stroke-dasharray:4 2
  classDef lo stroke-dasharray:1 2
  classDef shared opacity:0.7
```

