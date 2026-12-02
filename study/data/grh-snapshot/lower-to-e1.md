## grh-snapshot：下界 C から ①（アルキメデス的な jet の大きさ）へ

根（上界の不等式）：`integral_forms_long_of_signedIndexAtLe`。目標（箱）：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（JetEstimates.Kernels.GaloisJetBounds:316）。

根の閉包（New の中の辺、目標は箱）：New の宣言 8792。そのうち**橋**（根から目標への道の上）13（行数 767）。目標に届く根：`integral_forms_long_of_signedIndexAtLe`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["JetEstimates.HeckeValues"]
    b0["CriticalPair.norm_map_integralAlgebraicPart_le"]
    b1["CriticalPair.sqrt_weylNormSq_pointKernel_le"]
  end
  subgraph s1["LowerBound.AuxiliaryForms"]
    b9["lowerChain_integral_and_weylNormSq_le"]
    b10["norm_lastPathPeriod_le"]
    b11["span_short_lifts_eq_top"]
    b12["sqrt_weylNormSq_lastPathKernel_le"]
  end
  subgraph s2["LowerBound.ComparisonHeights"]
    b7["heightLe_liftDeterminant_ratio"]
  end
  subgraph s3["LowerBound.HeckeValues"]
    b2["algebraicPartMean_spec"]
    b3["exists_isTestForm_le_norm_inner_normalizedPairLift"]
    b5["heightLe_inv_heckeValueProd_div"]
    b6["heightLe_inv_ratio"]
  end
  subgraph s4["LowerBound.Twist"]
    b4["exists_span_isAuxiliaryForm_eq_top"]
    b8[["integral_forms_long_of_signedIndexAtLe"]]
  end
  subgraph tg["目標"]
    b13(["sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
  end
  b0 --> b1
  b1 --> b13
  b2 --> b0
  b3 --> b2
  b4 --> b11
  b5 --> b6
  b6 --> b3
  b7 --> b5
  b8 --> b4
  b8 --> b7
  b9 --> b10
  b10 --> b12
  b11 --> b9
  b12 --> b13
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `LowerBound.ComparisonHeights` | 10 | 5200 | integral_forms_long_of_signedIndexAtLe |
| `GoodTwists.FitTwistsExist` | 1 | 3442 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.AuxiliaryForms` | 48 | 2302 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.Twist` | 9 | 1430 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.HeckeValues` | 20 | 1153 | integral_forms_long_of_signedIndexAtLe |
| `JetEstimates.Sharpness` | 5 | 774 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.GoodProjectionLifts` | 2 | 652 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.Chain` | 25 | 637 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.TargetLattice` | 2 | 621 | integral_forms_long_of_signedIndexAtLe |
| `GoodTwists.Statement` | 13 | 571 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.Chain` | 1 | 571 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.TwistRatios` | 1 | 564 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.RowChain` | 4 | 557 | integral_forms_long_of_signedIndexAtLe |
| `JetEstimates.HeckeValues` | 2 | 484 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.PairLifts` | 4 | 460 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.GoodLifts` | 1 | 453 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.GoodFormMultiplicities` | 1 | 408 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.Fields` | 43 | 327 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.HeckeValues` | 25 | 323 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.Forms` | 6 | 309 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.ComparisonOperator` | 1 | 289 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.GoodProjection` | 1 | 278 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.Spaces` | 2 | 266 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.RowLiftData` | 1 | 253 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.Levels` | 6 | 235 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.TargetParameter` | 2 | 198 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.VacuumDatumCombinations` | 3 | 188 | integral_forms_long_of_signedIndexAtLe |
| `ThetaFunction.Vacuum` | 5 | 168 | integral_forms_long_of_signedIndexAtLe |
| `Setting.Magnitudes` | 32 | 137 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.ChosenLevelPlaces` | 1 | 130 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.Size` | 3 | 127 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.LiftIndicesAndLabels` | 11 | 108 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.Parameters` | 6 | 94 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.LValues` | 3 | 84 | integral_forms_long_of_signedIndexAtLe |
| `Setting.AdmissibleData` | 28 | 76 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.Twist` | 1 | 69 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.Weights` | 2 | 68 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.PrimeSums` | 2 | 62 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.ComparisonData` | 1 | 56 | integral_forms_long_of_signedIndexAtLe |
| `Setting.LiftIndices` | 1 | 51 | integral_forms_long_of_signedIndexAtLe |
| `Lattice.TwistedLattice` | 6 | 47 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.Descent` | 1 | 42 | integral_forms_long_of_signedIndexAtLe |
| `Setting.FieldsAndPlaces` | 13 | 24 | integral_forms_long_of_signedIndexAtLe |
| `JetEstimates.Kernels` | 2 | 21 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.AuxiliaryPair` | 15 | 20 | integral_forms_long_of_signedIndexAtLe |
| `Lattice.Heights` | 10 | 10 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.ShortForms` | 1 | 1 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.RegularParameters` | 1 | 1 | integral_forms_long_of_signedIndexAtLe |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `CriticalPair.sqrt_weylNormSq_pointKernel_le` | JetEstimates.HeckeValues.AlgebraicPartJetBounds:23 | thm | 32 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Archimedean bound for one value of the theta kernel of a flat pair `p = (ν, z)`. |
| `CriticalPair.norm_map_integralAlgebraicPart_le` | JetEstimates.HeckeValues.AlgebraicPartJetBounds:109 | thm | 29 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Archimedean bound for a flat pair. |
| `sqrt_weylNormSq_lastPathKernel_le` | LowerBound.AuxiliaryForms.SpanningForms:314 | thm | 34 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For the trivial twist, the theta kernel `lastPathKernel 1 z j` lifts forms from the `j`-th to the next space of the half `z` of the last path. |
| `norm_lastPathPeriod_le` | LowerBound.AuxiliaryForms.SpanningForms:349 | thm | 68 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Conjugates of `Ξ = lastPathPeriod Ψ y` for the trivial twist. |
| `lowerChain_integral_and_weylNormSq_le` | LowerBound.AuxiliaryForms.SpanningForms:712 | thm | 88 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The explicit scale makes the chains of integral forms integral and bounds the conjugate norms for the trivial twist. |
| `span_short_lifts_eq_top` | LowerBound.AuxiliaryForms.SpanningForms:828 | thm | 21 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Short forms with integral lifts span the forms of principal level, for the given period transfer factors. |
| `heightLe_liftDeterminant_ratio` | LowerBound.ComparisonHeights.LiftVolumeHeight:791 | thm | 44 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The cost of one lift: for a family of twists `ξ_ι = θ ι` as in `IsRegularFamily`, the ratio `Z_j (1) / Z_j (ξ_ι ^ j)` has height at most `d (liftDeterminantRatioLogError - k directionAmount)`. |
| `algebraicPartMean_spec` | LowerBound.HeckeValues.HeckeRatioHeightBounds:719 | thm | 32 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `χ` run over the finite group `tameChars` of characters of `U(1)(𝔸)` of weight zero whose tame part is trivial off the chosen places. |
| `exists_isTestForm_le_norm_inner_normalizedPairLift` | LowerBound.HeckeValues.HeckeRatioHeightBounds:752 | thm | 164 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | A form with small pairing. |
| `heightLe_inv_ratio` | LowerBound.HeckeValues.HeckeRatioHeightBounds:923 | thm | 123 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `θ ι` be `m`-fold twists (characters of weight zero whose first `m` powers are ramified at every place of the modulus), one for each prime `p` and isomorphism `ι : ℂ ≃ ℚ̄_p`. |
| `heightLe_inv_heckeValueProd_div` | LowerBound.HeckeValues.HeckeRatioHeightBounds:1165 | thm | 37 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `θ ι` be `m`-fold twists, one for each prime `p` and isomorphism `ι : ℂ ≃ ℚ̄_p`. |
| `exists_span_isAuxiliaryForm_eq_top` | LowerBound.Twist.LongForms:67 | thm | 46 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | **Auxiliary forms.** There are an integer `e` and numbers `γ ϑ ≠ 0`, for the `m`-fold twists `ϑ`, such that `γ 1 = 1`, the absolute value of `γ ϑ` is the norm `ϑ.normQ` of the modulus of `ϑ` to the power `e / 2` times the numbers `D.turnRat |
| `integral_forms_long_of_signedIndexAtLe` | LowerBound.Twist.LongForms:191 | thm | 49 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Theorem C with a signed local index. |

