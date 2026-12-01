## grh-snapshot：下界 C から ①（アルキメデス的な jet の大きさ）へ

根（上界の不等式）：`integral_forms_long`。目標（箱）：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（UpperBound.Kernels.JetConjugateBounds:874）。

根の閉包（New の中の辺、目標は箱）：New の宣言 8782。そのうち**橋**（根から目標への道の上）14（行数 782）。目標に届く根：`integral_forms_long`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["Determinant.AuxiliaryForms"]
    b10["lowerChain_integral_and_weylNormSq_le"]
    b11["norm_lastPathPeriod_le"]
    b12["span_short_lifts_eq_top"]
    b13["sqrt_weylNormSq_lastPathKernel_le"]
  end
  subgraph s1["Determinant.Twist"]
    b3["exists_hasSmallRatios_heightLe_liftDeterminant_div"]
    b5["exists_span_isAuxiliaryForm_eq_top"]
    b9[["integral_forms_long"]]
  end
  subgraph s2["OneLift.ComparisonHeights"]
    b8["heightLe_liftDeterminant_ratio"]
  end
  subgraph s3["OneLift.HeckeValues"]
    b0["CriticalPair.norm_map_integralAlgebraicPart_le"]
    b1["CriticalPair.sqrt_weylNormSq_pointKernel_le"]
    b2["algebraicPartMean_spec"]
    b4["exists_isTestForm_le_norm_inner_normalizedPairLift"]
    b6["heightLe_inv_heckeValueProd_div"]
    b7["heightLe_inv_ratio"]
  end
  subgraph tg["目標"]
    b14(["sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
  end
  b0 --> b1
  b1 --> b14
  b2 --> b0
  b3 --> b8
  b4 --> b2
  b5 --> b12
  b6 --> b7
  b7 --> b4
  b8 --> b6
  b9 --> b3
  b9 --> b5
  b10 --> b11
  b11 --> b13
  b12 --> b10
  b13 --> b14
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `OneLift.ComparisonHeights` | 10 | 5180 | integral_forms_long |
| `Congruences.FitTwistsExist` | 1 | 3432 | integral_forms_long |
| `Determinant.AuxiliaryForms` | 48 | 2287 | integral_forms_long |
| `Determinant.Twist` | 26 | 1489 | integral_forms_long |
| `OneLift.HeckeValues` | 46 | 1177 | integral_forms_long |
| `Derivatives.Sharpness` | 5 | 766 | integral_forms_long |
| `OneLift.TwistRatios` | 7 | 745 | integral_forms_long |
| `Determinant.Chain` | 26 | 737 | integral_forms_long |
| `UpperBound.Size` | 6 | 661 | integral_forms_long |
| `UpperBound.Objects` | 19 | 567 | integral_forms_long |
| `Determinant.Multiplicities` | 1 | 405 | integral_forms_long |
| `Foundation.Objects` | 42 | 306 | integral_forms_long |
| `Foundation.Fields` | 38 | 292 | integral_forms_long |
| `OneLift.ComparisonOperator` | 1 | 290 | integral_forms_long |
| `UpperBound.Kernels` | 6 | 188 | integral_forms_long |
| `Derivatives.Vacuum` | 4 | 162 | integral_forms_long |
| `Reduction.Data` | 80 | 156 | integral_forms_long |
| `OneLift.Levels` | 2 | 146 | integral_forms_long |
| `OneLift.ExchangeDataCore` | 1 | 75 | integral_forms_long |
| `Reduction.Lattices` | 16 | 55 | integral_forms_long |
| `OneLift.FalseLifts` | 1 | 42 | integral_forms_long |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `sqrt_weylNormSq_lastPathKernel_le` | Determinant.AuxiliaryForms.SpanningForms:313 | thm | 33 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For the trivial twist, the theta kernel `lastPathKernel 1 z j` lifts forms from the `j`-th to the next space of the half `z` of the last path. |
| `norm_lastPathPeriod_le` | Determinant.AuxiliaryForms.SpanningForms:347 | thm | 68 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Conjugates of `Ξ = lastPathPeriod Ψ y` for the trivial twist. |
| `lowerChain_integral_and_weylNormSq_le` | Determinant.AuxiliaryForms.SpanningForms:710 | thm | 88 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The explicit scale makes the chains of integral forms integral and bounds the conjugate norms for the trivial twist. |
| `span_short_lifts_eq_top` | Determinant.AuxiliaryForms.SpanningForms:826 | thm | 21 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Short forms with integral lifts span the forms of principal level, for the given period transfer factors. |
| `exists_span_isAuxiliaryForm_eq_top` | Determinant.Twist.LongForms:57 | thm | 49 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | **Auxiliary forms.** There are an integer `e` and numbers `γ ϑ ≠ 0`, for the `m`-fold twists `ϑ`, such that `γ 1 = 1`, the absolute value of `γ ϑ` is the norm `ϑ.normQ` of the modulus of `ϑ` to the power `e / 2` times the numbers `D.turnRat |
| `exists_hasSmallRatios_heightLe_liftDeterminant_div` | Determinant.Twist.LongForms:140 | thm | 16 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | **Single lifts at good twists.** There is a family of `m`-fold twists `ξ_ι = θ ι`, one for each prime `l` and `ι : ℂ ≃ ℚ̄_l`, with small ratios such that for `1 ≤ j ≤ m` the family `Z_j(1) / Z_j(ξ_ι ^ j)` has height at most `d (f a log⁴ b / |
| `integral_forms_long` | Determinant.Twist.LongForms:212 | thm | 41 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | **Theorem C: integral forms are long.** Let `y_1, …, y_n` be independent target forms with `n ≥ (1 - 4 / b²) d`. |
| `heightLe_liftDeterminant_ratio` | OneLift.ComparisonHeights.LiftVolumeHeight:766 | thm | 56 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The cost of one lift: for a family of twists `ξ_ι = θ ι` as in `IsRegularFamily`, the ratio `Z_j (1) / Z_j (ξ_ι ^ j)` has height at most `d k (log b · denominatorBudget - directionAmount)`. |
| `CriticalPair.sqrt_weylNormSq_pointKernel_le` | OneLift.HeckeValues.AlgebraicPartSizeCore:21 | thm | 32 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Archimedean bound for one value of the theta kernel of a flat pair `p = (ν, z)`. |
| `CriticalPair.norm_map_integralAlgebraicPart_le` | OneLift.HeckeValues.AlgebraicPartSizeCore:107 | thm | 28 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Archimedean bound for a flat pair. |
| `algebraicPartMean_spec` | OneLift.HeckeValues.TwistedValueHeights:702 | thm | 32 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `χ` run over the finite group `tameChars` of characters of `U(1)(𝔸)` of weight zero whose tame part is trivial off the chosen places. |
| `exists_isTestForm_le_norm_inner_normalizedPairLift` | OneLift.HeckeValues.TwistedValueHeights:735 | thm | 164 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | A form with small pairing. |
| `heightLe_inv_ratio` | OneLift.HeckeValues.TwistedValueHeights:900 | thm | 117 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `θ ι` be `m`-fold twists (characters of weight zero whose first `m` powers are ramified at every place of the modulus), one for each prime `l` and isomorphism `ι : ℂ ≃ ℚ̄_l`. |
| `heightLe_inv_heckeValueProd_div` | OneLift.HeckeValues.TwistedValueHeights:1136 | thm | 37 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `θ ι` be `m`-fold twists, one for each prime `l` and isomorphism `ι : ℂ ≃ ℚ̄_l`. |

