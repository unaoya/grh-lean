## grh-snapshot：下界 C から ①（アルキメデス的な jet の大きさ）へ

根（上界の不等式）：`integral_forms_long`。目標（箱）：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（UpperBound.Kernels.JetConjugatesAndBounds:860）。

根の閉包（New の中の辺、目標は箱）：New の宣言 7995。そのうち**橋**（根から目標への道の上）14（行数 771）。目標に届く根：`integral_forms_long`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["Determinant.AuxiliaryForms"]
    b4["exists_lowerChain_integral_and_weylNormSq_le"]
    b7["exists_span_short_lifts_eq_top"]
    b12["norm_lastPathPeriod_le"]
    b13["sqrt_weylNormSq_lastPathKernel_le"]
  end
  subgraph s1["Determinant.Twist"]
    b2["exists_hasSmallRatios_heightLe_liftDeterminant_div"]
    b6["exists_span_isAuxiliaryForm_eq_top"]
    b11[["integral_forms_long"]]
  end
  subgraph s2["OneLift"]
    b10["heightLe_liftDeterminant_ratio"]
  end
  subgraph s3["OneLift.HeckeValues"]
    b0["CriticalPair.norm_map_integralAlgebraicPart_le"]
    b1["CriticalPair.sqrt_weylNormSq_pointKernel_le"]
    b3["exists_isTestForm_le_norm_inner_trivialLift"]
    b5["exists_root_prod_integralAlgebraicPart"]
    b8["heightLe_inv_heckeValueProd_div"]
    b9["heightLe_inv_ratio"]
  end
  subgraph tg["目標"]
    b14(["sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
  end
  b0 --> b1
  b1 --> b14
  b2 --> b10
  b3 --> b5
  b4 --> b12
  b5 --> b0
  b6 --> b7
  b7 --> b4
  b8 --> b9
  b9 --> b3
  b10 --> b8
  b11 --> b2
  b11 --> b6
  b12 --> b13
  b13 --> b14
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `OneLift.LiftVolumeHeight` | 9 | 4745 | integral_forms_long |
| `Congruences.FitTwistsExist` | 1 | 3128 | integral_forms_long |
| `Determinant.AuxiliaryForms` | 55 | 2076 | integral_forms_long |
| `Determinant.Twist` | 27 | 1329 | integral_forms_long |
| `OneLift.HeckeValues` | 52 | 1228 | integral_forms_long |
| `Reduction.IntegralTargetForms` | 3 | 1054 | integral_forms_long |
| `Derivatives.Sharpness` | 4 | 730 | integral_forms_long |
| `Determinant.Chain` | 7 | 652 | integral_forms_long |
| `UpperBound.Size` | 5 | 633 | integral_forms_long |
| `UpperBound.Objects` | 59 | 598 | integral_forms_long |
| `Spanning.Multiplicities` | 1 | 417 | integral_forms_long |
| `Spanning.Unfolding` | 1 | 330 | integral_forms_long |
| `Reduction.Data` | 96 | 315 | integral_forms_long |
| `OneLift.ComparisonOperator` | 4 | 304 | integral_forms_long |
| `Congruences.GaloisRepresentations` | 1 | 250 | integral_forms_long |
| `Derivatives.Field` | 14 | 242 | integral_forms_long |
| `Reduction.PrimeSums` | 1 | 241 | integral_forms_long |
| `UpperBound.Kernels` | 6 | 176 | integral_forms_long |
| `Derivatives.Vacuum` | 2 | 147 | integral_forms_long |
| `Reduction.Lattices` | 16 | 55 | integral_forms_long |
| `OneLift.TestedForms` | 1 | 42 | integral_forms_long |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `sqrt_weylNormSq_lastPathKernel_le` | Determinant.AuxiliaryForms.SpanningForms:293 | thm | 33 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For the trivial twist, the theta kernel `lastPathKernel 1 z j` lifts forms from the `j`-th to the next space of the half `z` of the last path. |
| `norm_lastPathPeriod_le` | Determinant.AuxiliaryForms.SpanningForms:327 | thm | 68 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Conjugates of `Ξ = lastPathPeriod Ψ y` for the trivial twist. |
| `exists_lowerChain_integral_and_weylNormSq_le` | Determinant.AuxiliaryForms.SpanningForms:672 | thm | 78 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | There are constants `c ϑ` whose modulus is, up to a constant and a fixed power of the norm `ϑ.normQ` of the places of `ϑ`, the product of the ratios `turnRatio`, a restriction map `r` from `gridLevelForms` onto the forms on `Y₀` and a numbe |
| `exists_span_short_lifts_eq_top` | Determinant.AuxiliaryForms.SpanningForms:778 | thm | 28 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The space of forms on `Y₀` of principal level at the chosen places is spanned by auxiliary forms with integral and small lifts. |
| `exists_span_isAuxiliaryForm_eq_top` | Determinant.Twist.LongForms:57 | thm | 49 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | **Auxiliary forms.** There are an integer `e` and numbers `γ ϑ ≠ 0`, for the `m`-fold twists `ϑ`, such that `γ 1 = 1`, the absolute value of `γ ϑ` is the norm `ϑ.normQ` of the modulus of `ϑ` to the power `e / 2` times the numbers `D.turnRat |
| `exists_hasSmallRatios_heightLe_liftDeterminant_div` | Determinant.Twist.LongForms:140 | thm | 16 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | **Single lifts at good twists.** There is a family of `m`-fold twists `ξ_ι = θ ι`, one for each prime `l` and `ι : ℂ ≃ ℚ̄_l`, with small ratios such that for `1 ≤ j ≤ m` the family `Z_j(1) / Z_j(ξ_ι ^ j)` has height at most `d (f a log⁴ b / |
| `integral_forms_long` | Determinant.Twist.LongForms:212 | thm | 41 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | **Theorem C: integral forms are long.** Let `y_1, …, y_n` be independent target forms with `n ≥ (1 - 4 / b²) d`. |
| `CriticalPair.sqrt_weylNormSq_pointKernel_le` | OneLift.HeckeValues.AlgebraicPartSize:50 | thm | 32 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Archimedean bound for one value of the theta kernel of a flat pair `p = (ν, z)`. |
| `CriticalPair.norm_map_integralAlgebraicPart_le` | OneLift.HeckeValues.AlgebraicPartSize:136 | thm | 28 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Archimedean bound for a flat pair. |
| `exists_root_prod_integralAlgebraicPart` | OneLift.HeckeValues.TwistedValueHeights:666 | thm | 30 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `χ` run over the finite group `tameChars` of characters of `U(1)(𝔸)` of weight zero whose tame part is trivial off the chosen places. |
| `exists_isTestForm_le_norm_inner_trivialLift` | OneLift.HeckeValues.TwistedValueHeights:697 | thm | 159 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | A form with small pairing. |
| `heightLe_inv_ratio` | OneLift.HeckeValues.TwistedValueHeights:857 | thm | 114 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `θ ι` be `m`-fold twists (characters of weight zero whose first `m` powers are ramified at every place of the modulus), one for each prime `l` and isomorphism `ι : ℂ ≃ ℚ̄_l`. |
| `heightLe_inv_heckeValueProd_div` | OneLift.HeckeValues.TwistedValueHeights:1091 | thm | 37 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `θ ι` be `m`-fold twists, one for each prime `l` and isomorphism `ι : ℂ ≃ ℚ̄_l`. |
| `heightLe_liftDeterminant_ratio` | OneLift.LiftVolumeHeight:727 | thm | 58 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The cost of one lift: for a family of twists `ξ_ι = θ ι` as in `IsRegularFamily`, the ratio `Z_j (1) / Z_j (ξ_ι ^ j)` has height at most `d k (log b · denominatorBudget - directionAmount)`. |

