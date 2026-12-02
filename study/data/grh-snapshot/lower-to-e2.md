## grh-snapshot：下界 C から ②（大きさ＝L 値）へ

根（上界の不等式）：`integral_forms_long_of_signedIndexAtLe`。目標（箱）：`CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`（ThetaLift.HeckeValues.PairLiftConjugateNorm:277）。

根の閉包（New の中の辺、目標は箱）：New の宣言 8777。そのうち**橋**（根から目標への道の上）5（行数 317）。目標に届く根：`integral_forms_long_of_signedIndexAtLe`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["LowerBound.ComparisonHeights"]
    b3["heightLe_liftDeterminant_ratio"]
  end
  subgraph s1["LowerBound.HeckeValues"]
    b1["heightLe_inv_heckeValueProd_div"]
    b2["heightLe_inv_ratio"]
    b4["heightLe_norm_normalizedPairLift_sq"]
  end
  subgraph s2["LowerBound.Twist"]
    b5[["integral_forms_long_of_signedIndexAtLe"]]
  end
  subgraph tg["目標"]
    b0(["CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize"])
  end
  b1 --> b2
  b2 --> b4
  b3 --> b1
  b4 --> b0
  b5 --> b3
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `LowerBound.ComparisonHeights` | 10 | 5200 | integral_forms_long_of_signedIndexAtLe |
| `GoodTwists.FitTwistsExist` | 1 | 3442 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.Twist` | 10 | 2674 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.HeckeValues` | 12 | 1591 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.TargetLattice` | 2 | 621 | integral_forms_long_of_signedIndexAtLe |
| `JetEstimates.AlgebraicPartIntegrality` | 1 | 609 | integral_forms_long_of_signedIndexAtLe |
| `GoodTwists.Statement` | 13 | 571 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.Chain` | 1 | 571 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.TwistRatios` | 1 | 564 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.Chain` | 1 | 487 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.PairLifts` | 3 | 459 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.GoodLifts` | 1 | 453 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.GoodFormMultiplicities` | 1 | 408 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.HeckeValues` | 11 | 313 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.Fields` | 40 | 309 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.Forms` | 6 | 309 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.ComparisonOperator` | 1 | 289 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.Spaces` | 2 | 266 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.RowLiftData` | 1 | 253 | integral_forms_long_of_signedIndexAtLe |
| `JetEstimates.HeckeValues` | 1 | 217 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.AuxiliaryForms` | 1 | 207 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.TargetParameter` | 2 | 198 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.RowChain` | 2 | 175 | integral_forms_long_of_signedIndexAtLe |
| `ThetaFunction.Vacuum` | 4 | 162 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.Levels` | 2 | 130 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.Size` | 3 | 127 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.LiftIndicesAndLabels` | 10 | 108 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.LValues` | 3 | 84 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.Parameters` | 1 | 82 | integral_forms_long_of_signedIndexAtLe |
| `Setting.Magnitudes` | 6 | 81 | integral_forms_long_of_signedIndexAtLe |
| `Setting.AdmissibleData` | 24 | 73 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.Twist` | 1 | 69 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.Weights` | 2 | 68 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.PrimeSums` | 2 | 62 | integral_forms_long_of_signedIndexAtLe |
| `Lattice.TwistedLattice` | 6 | 47 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.Descent` | 1 | 42 | integral_forms_long_of_signedIndexAtLe |
| `Setting.FieldsAndPlaces` | 10 | 24 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.AuxiliaryPair` | 7 | 14 | integral_forms_long_of_signedIndexAtLe |
| `Lattice.Heights` | 10 | 10 | integral_forms_long_of_signedIndexAtLe |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `heightLe_liftDeterminant_ratio` | LowerBound.ComparisonHeights.LiftVolumeHeight:791 | thm | 44 | CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize | The cost of one lift: for a family of twists `ξ_ι = θ ι` as in `IsRegularFamily`, the ratio `Z_j (1) / Z_j (ξ_ι ^ j)` has height at most `d (liftDeterminantRatioLogError - k directionAmount)`. |
| `heightLe_inv_ratio` | LowerBound.HeckeValues.HeckeRatioHeightBounds:923 | thm | 123 | CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize | Let `θ ι` be `m`-fold twists (characters of weight zero whose first `m` powers are ramified at every place of the modulus), one for each prime `p` and isomorphism `ι : ℂ ≃ ℚ̄_p`. |
| `heightLe_inv_heckeValueProd_div` | LowerBound.HeckeValues.HeckeRatioHeightBounds:1165 | thm | 37 | CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize | Let `θ ι` be `m`-fold twists, one for each prime `p` and isomorphism `ι : ℂ ≃ ℚ̄_p`. |
| `heightLe_norm_normalizedPairLift_sq` | LowerBound.HeckeValues.LiftHeights:90 | thm | 64 | CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize | Let `p = (ν, z)` be a main pair for `j`, with `m = D.m` the number of lifts, `r = D.r` the rank of the target and `t = 5 r`. |
| `integral_forms_long_of_signedIndexAtLe` | LowerBound.Twist.LongForms:191 | thm | 49 | CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize | Theorem C with a signed local index. |

