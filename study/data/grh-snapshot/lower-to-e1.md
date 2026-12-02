## grh-snapshot：下界 C から ①（アルキメデス的な jet の大きさ）へ

根（上界の不等式）：`integral_forms_long`。目標（箱）：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（JetEstimates.Kernels.GaloisJetBounds:316）。

根の閉包（New の中の辺、目標は箱）：New の宣言 8768。そのうち**橋**（根から目標への道の上）15（行数 805）。目標に届く根：`integral_forms_long`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["JetEstimates.HeckeValues"]
    b0["CriticalPair.norm_map_integralAlgebraicPart_le"]
    b1["CriticalPair.sqrt_weylNormSq_pointKernel_le"]
  end
  subgraph s1["LowerBound.AuxiliaryForms"]
    b11["lowerChain_integral_and_weylNormSq_le"]
    b12["norm_lastPathPeriod_le"]
    b13["span_short_lifts_eq_top"]
    b14["sqrt_weylNormSq_lastPathKernel_le"]
  end
  subgraph s2["LowerBound.ComparisonHeights"]
    b8["heightLe_liftDeterminant_ratio"]
  end
  subgraph s3["LowerBound.HeckeValues"]
    b2["algebraicPartMean_spec"]
    b4["exists_isTestForm_le_norm_inner_normalizedPairLift"]
    b6["heightLe_inv_heckeValueProd_div"]
    b7["heightLe_inv_ratio"]
  end
  subgraph s4["LowerBound.Twist"]
    b3["exists_hasSmallRatios_heightLe_liftDeterminant_div"]
    b5["exists_span_isAuxiliaryForm_eq_top"]
    b9[["integral_forms_long"]]
    b10["integral_forms_long_of_signedIndexAtLe"]
  end
  subgraph tg["目標"]
    b15(["sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
  end
  b0 --> b1
  b1 --> b15
  b2 --> b0
  b3 --> b8
  b4 --> b2
  b5 --> b13
  b6 --> b7
  b7 --> b4
  b8 --> b6
  b9 --> b10
  b10 --> b3
  b10 --> b5
  b11 --> b12
  b12 --> b14
  b13 --> b11
  b14 --> b15
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `LowerBound.ComparisonHeights` | 10 | 5175 | integral_forms_long |
| `GoodTwists.FitTwistsExist` | 1 | 3421 | integral_forms_long |
| `LowerBound.AuxiliaryForms` | 48 | 2289 | integral_forms_long |
| `LowerBound.Twist` | 7 | 1418 | integral_forms_long |
| `LowerBound.HeckeValues` | 19 | 1144 | integral_forms_long |
| `JetEstimates.Sharpness` | 5 | 766 | integral_forms_long |
| `ThetaLift.GoodProjectionLifts` | 2 | 645 | integral_forms_long |
| `LowerBound.Chain` | 25 | 634 | integral_forms_long |
| `ThetaLift.TargetLattice` | 2 | 615 | integral_forms_long |
| `GoodTwists.Statement` | 14 | 565 | integral_forms_long |
| `ThetaLift.Chain` | 1 | 565 | integral_forms_long |
| `LowerBound.TwistRatios` | 1 | 561 | integral_forms_long |
| `ThetaLift.RowChain` | 4 | 551 | integral_forms_long |
| `JetEstimates.HeckeValues` | 2 | 475 | integral_forms_long |
| `ThetaLift.PairLifts` | 4 | 456 | integral_forms_long |
| `ThetaLift.GoodLifts` | 1 | 449 | integral_forms_long |
| `AutomorphicForm.GoodFormMultiplicities` | 1 | 405 | integral_forms_long |
| `NumberTheory.Fields` | 43 | 327 | integral_forms_long |
| `ThetaLift.HeckeValues` | 25 | 319 | integral_forms_long |
| `AutomorphicForm.Forms` | 6 | 313 | integral_forms_long |
| `AutomorphicForm.GoodProjection` | 1 | 303 | integral_forms_long |
| `AutomorphicForm.Spaces` | 2 | 291 | integral_forms_long |
| `LowerBound.ComparisonOperator` | 1 | 290 | integral_forms_long |
| `ThetaLift.RowLiftData` | 1 | 282 | integral_forms_long |
| `AutomorphicForm.Levels` | 6 | 232 | integral_forms_long |
| `YoungDiagram.TargetParameter` | 2 | 197 | integral_forms_long |
| `ThetaLift.VacuumDatumCombinations` | 3 | 184 | integral_forms_long |
| `ThetaFunction.Vacuum` | 5 | 164 | integral_forms_long |
| `YoungDiagram.LiftIndicesAndLabels` | 11 | 139 | integral_forms_long |
| `Setting.Magnitudes` | 37 | 139 | integral_forms_long |
| `AutomorphicForm.ChosenLevelPlaces` | 1 | 130 | integral_forms_long |
| `NumberTheory.Size` | 3 | 127 | integral_forms_long |
| `YoungDiagram.Parameters` | 6 | 125 | integral_forms_long |
| `NumberTheory.LValues` | 3 | 84 | integral_forms_long |
| `Setting.AdmissibleData` | 28 | 76 | integral_forms_long |
| `LowerBound.ComparisonData` | 1 | 75 | integral_forms_long |
| `NumberTheory.Twist` | 1 | 69 | integral_forms_long |
| `YoungDiagram.Weights` | 2 | 68 | integral_forms_long |
| `NumberTheory.PrimeSums` | 2 | 62 | integral_forms_long |
| `Lattice.TwistedLattice` | 10 | 54 | integral_forms_long |
| `Setting.LiftIndices` | 1 | 51 | integral_forms_long |
| `ThetaLift.Descent` | 1 | 42 | integral_forms_long |
| `Setting.FieldsAndPlaces` | 13 | 24 | integral_forms_long |
| `JetEstimates.Kernels` | 2 | 21 | integral_forms_long |
| `ThetaLift.AuxiliaryPair` | 15 | 20 | integral_forms_long |
| `Lattice.Heights` | 10 | 10 | integral_forms_long |
| `AutomorphicForm.ShortForms` | 1 | 1 | integral_forms_long |
| `YoungDiagram.RegularParameters` | 1 | 1 | integral_forms_long |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `CriticalPair.sqrt_weylNormSq_pointKernel_le` | JetEstimates.HeckeValues.AlgebraicPartJetBounds:23 | thm | 32 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Archimedean bound for one value of the theta kernel of a flat pair `p = (ν, z)`. |
| `CriticalPair.norm_map_integralAlgebraicPart_le` | JetEstimates.HeckeValues.AlgebraicPartJetBounds:109 | thm | 29 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Archimedean bound for a flat pair. |
| `sqrt_weylNormSq_lastPathKernel_le` | LowerBound.AuxiliaryForms.SpanningForms:335 | thm | 34 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For the trivial twist, the theta kernel `lastPathKernel 1 z j` lifts forms from the `j`-th to the next space of the half `z` of the last path. |
| `norm_lastPathPeriod_le` | LowerBound.AuxiliaryForms.SpanningForms:370 | thm | 68 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Conjugates of `Ξ = lastPathPeriod Ψ y` for the trivial twist. |
| `lowerChain_integral_and_weylNormSq_le` | LowerBound.AuxiliaryForms.SpanningForms:733 | thm | 88 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The explicit scale makes the chains of integral forms integral and bounds the conjugate norms for the trivial twist. |
| `span_short_lifts_eq_top` | LowerBound.AuxiliaryForms.SpanningForms:849 | thm | 21 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Short forms with integral lifts span the forms of principal level, for the given period transfer factors. |
| `heightLe_liftDeterminant_ratio` | LowerBound.ComparisonHeights.LiftVolumeHeight:765 | thm | 56 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The cost of one lift: for a family of twists `ξ_ι = θ ι` as in `IsRegularFamily`, the ratio `Z_j (1) / Z_j (ξ_ι ^ j)` has height at most `d k (log b · denominatorBudget - directionAmount)`. |
| `algebraicPartMean_spec` | LowerBound.HeckeValues.HeckeRatioHeightBounds:733 | thm | 32 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `χ` run over the finite group `tameChars` of characters of `U(1)(𝔸)` of weight zero whose tame part is trivial off the chosen places. |
| `exists_isTestForm_le_norm_inner_normalizedPairLift` | LowerBound.HeckeValues.HeckeRatioHeightBounds:766 | thm | 164 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | A form with small pairing. |
| `heightLe_inv_ratio` | LowerBound.HeckeValues.HeckeRatioHeightBounds:931 | thm | 117 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `θ ι` be `m`-fold twists (characters of weight zero whose first `m` powers are ramified at every place of the modulus), one for each prime `p` and isomorphism `ι : ℂ ≃ ℚ̄_p`. |
| `heightLe_inv_heckeValueProd_div` | LowerBound.HeckeValues.HeckeRatioHeightBounds:1167 | thm | 37 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `θ ι` be `m`-fold twists, one for each prime `p` and isomorphism `ι : ℂ ≃ ℚ̄_p`. |
| `exists_span_isAuxiliaryForm_eq_top` | LowerBound.Twist.LongForms:64 | thm | 49 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | **Auxiliary forms.** There are an integer `e` and numbers `γ ϑ ≠ 0`, for the `m`-fold twists `ϑ`, such that `γ 1 = 1`, the absolute value of `γ ϑ` is the norm `ϑ.normQ` of the modulus of `ϑ` to the power `e / 2` times the numbers `D.turnRat |
| `exists_hasSmallRatios_heightLe_liftDeterminant_div` | LowerBound.Twist.LongForms:147 | thm | 16 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | **Single lifts at good twists.** There is a family of `m`-fold twists `ξ_ι = θ ι`, one for each prime `p` and `ι : ℂ ≃ ℚ̄_p`, with small ratios such that for `1 ≤ j ≤ m` the family `Z_j(1) / Z_j(ξ_ι ^ j)` has height at most `d (f a log⁴ b / |
| `integral_forms_long_of_signedIndexAtLe` | LowerBound.Twist.LongForms:221 | thm | 44 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Theorem C with a signed local index. |
| `integral_forms_long` | LowerBound.Twist.LongForms:266 | thm | 18 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | **Theorem C: integral forms are long.** Let `y_1, …, y_n` be independent target forms with `n ≥ (1 - 4 / b²) d`. |

