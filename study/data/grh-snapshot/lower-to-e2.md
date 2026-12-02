## grh-snapshot：下界 C から ②（大きさ＝L 値）へ

根（上界の不等式）：`integral_forms_long`。目標（箱）：`CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`（ThetaLift.HeckeValues.PairLiftConjugateNorm:277）。

根の閉包（New の中の辺、目標は箱）：New の宣言 8753。そのうち**橋**（根から目標への道の上）7（行数 353）。目標に届く根：`integral_forms_long`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["LowerBound.ComparisonHeights"]
    b4["heightLe_liftDeterminant_ratio"]
  end
  subgraph s1["LowerBound.HeckeValues"]
    b2["heightLe_inv_heckeValueProd_div"]
    b3["heightLe_inv_ratio"]
    b5["heightLe_norm_normalizedPairLift_sq"]
  end
  subgraph s2["LowerBound.Twist"]
    b1["exists_hasSmallRatios_heightLe_liftDeterminant_div"]
    b6[["integral_forms_long"]]
    b7["integral_forms_long_of_signedIndexAtLe"]
  end
  subgraph tg["目標"]
    b0(["CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize"])
  end
  b1 --> b4
  b2 --> b3
  b3 --> b5
  b4 --> b2
  b5 --> b0
  b6 --> b7
  b7 --> b1
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `LowerBound.ComparisonHeights` | 10 | 5175 | integral_forms_long |
| `GoodTwists.FitTwistsExist` | 1 | 3421 | integral_forms_long |
| `LowerBound.Twist` | 8 | 2658 | integral_forms_long |
| `LowerBound.HeckeValues` | 11 | 1579 | integral_forms_long |
| `ThetaLift.TargetLattice` | 2 | 615 | integral_forms_long |
| `JetEstimates.AlgebraicPartIntegrality` | 1 | 601 | integral_forms_long |
| `GoodTwists.Statement` | 14 | 565 | integral_forms_long |
| `ThetaLift.Chain` | 1 | 565 | integral_forms_long |
| `LowerBound.TwistRatios` | 1 | 561 | integral_forms_long |
| `LowerBound.Chain` | 1 | 483 | integral_forms_long |
| `ThetaLift.PairLifts` | 3 | 455 | integral_forms_long |
| `ThetaLift.GoodLifts` | 1 | 449 | integral_forms_long |
| `AutomorphicForm.GoodFormMultiplicities` | 1 | 405 | integral_forms_long |
| `AutomorphicForm.Forms` | 6 | 313 | integral_forms_long |
| `NumberTheory.Fields` | 40 | 309 | integral_forms_long |
| `ThetaLift.HeckeValues` | 11 | 309 | integral_forms_long |
| `AutomorphicForm.Spaces` | 2 | 291 | integral_forms_long |
| `LowerBound.ComparisonOperator` | 1 | 290 | integral_forms_long |
| `ThetaLift.RowLiftData` | 1 | 282 | integral_forms_long |
| `JetEstimates.HeckeValues` | 1 | 217 | integral_forms_long |
| `LowerBound.AuxiliaryForms` | 1 | 207 | integral_forms_long |
| `YoungDiagram.TargetParameter` | 2 | 197 | integral_forms_long |
| `ThetaLift.RowChain` | 2 | 175 | integral_forms_long |
| `ThetaFunction.Vacuum` | 4 | 158 | integral_forms_long |
| `YoungDiagram.LiftIndicesAndLabels` | 10 | 139 | integral_forms_long |
| `AutomorphicForm.Levels` | 2 | 130 | integral_forms_long |
| `NumberTheory.Size` | 3 | 127 | integral_forms_long |
| `Setting.Magnitudes` | 22 | 122 | integral_forms_long |
| `YoungDiagram.Parameters` | 1 | 113 | integral_forms_long |
| `NumberTheory.LValues` | 3 | 84 | integral_forms_long |
| `Setting.AdmissibleData` | 24 | 73 | integral_forms_long |
| `NumberTheory.Twist` | 1 | 69 | integral_forms_long |
| `YoungDiagram.Weights` | 2 | 68 | integral_forms_long |
| `NumberTheory.PrimeSums` | 2 | 62 | integral_forms_long |
| `Lattice.TwistedLattice` | 10 | 54 | integral_forms_long |
| `ThetaLift.Descent` | 1 | 42 | integral_forms_long |
| `Setting.FieldsAndPlaces` | 10 | 24 | integral_forms_long |
| `ThetaLift.AuxiliaryPair` | 7 | 14 | integral_forms_long |
| `Lattice.Heights` | 10 | 10 | integral_forms_long |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `heightLe_liftDeterminant_ratio` | LowerBound.ComparisonHeights.LiftVolumeHeight:765 | thm | 56 | CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize | The cost of one lift: for a family of twists `ξ_ι = θ ι` as in `IsRegularFamily`, the ratio `Z_j (1) / Z_j (ξ_ι ^ j)` has height at most `d k (log b · denominatorBudget - directionAmount)`. |
| `heightLe_inv_ratio` | LowerBound.HeckeValues.HeckeRatioHeightBounds:931 | thm | 117 | CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize | Let `θ ι` be `m`-fold twists (characters of weight zero whose first `m` powers are ramified at every place of the modulus), one for each prime `p` and isomorphism `ι : ℂ ≃ ℚ̄_p`. |
| `heightLe_inv_heckeValueProd_div` | LowerBound.HeckeValues.HeckeRatioHeightBounds:1167 | thm | 37 | CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize | Let `θ ι` be `m`-fold twists, one for each prime `p` and isomorphism `ι : ℂ ≃ ℚ̄_p`. |
| `heightLe_norm_normalizedPairLift_sq` | LowerBound.HeckeValues.LiftHeights:91 | thm | 65 | CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize | Let `p = (ν, z)` be a main pair for `j`, with `m = D.m` the number of lifts, `r = D.r` the rank of the target and `t = 5 r`. |
| `exists_hasSmallRatios_heightLe_liftDeterminant_div` | LowerBound.Twist.LongForms:147 | thm | 16 | CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize | **Single lifts at good twists.** There is a family of `m`-fold twists `ξ_ι = θ ι`, one for each prime `p` and `ι : ℂ ≃ ℚ̄_p`, with small ratios such that for `1 ≤ j ≤ m` the family `Z_j(1) / Z_j(ξ_ι ^ j)` has height at most `d (f a log⁴ b / |
| `integral_forms_long_of_signedIndexAtLe` | LowerBound.Twist.LongForms:221 | thm | 44 | CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize | Theorem C with a signed local index. |
| `integral_forms_long` | LowerBound.Twist.LongForms:266 | thm | 18 | CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize | **Theorem C: integral forms are long.** Let `y_1, …, y_n` be independent target forms with `n ≥ (1 - 4 / b²) d`. |

