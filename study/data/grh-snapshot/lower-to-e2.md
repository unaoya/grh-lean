## grh-snapshot：下界 C から ②（大きさ＝L 値）へ

根（上界の不等式）：`integral_forms_long_of_targetIndexNorm_le`。目標（箱）：`CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq`（ThetaLift.PairLifts.PairLiftConjugateNorm:327）。

根の閉包（New の中の辺、目標は箱）：New の宣言 4109。そのうち**橋**（根から目標への道の上）3（行数 228）。目標に届く根：`integral_forms_long_of_targetIndexNorm_le`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["LowerBound"]
    b1[["integral_forms_long_of_targetIndexNorm_le"]]
  end
  subgraph s1["LowerBound.HeckeValues"]
    b2["norm_map_untwistedNormMultiplier_le"]
  end
  subgraph tg["目標"]
    b0(["CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq"])
  end
  b1 --> b2
  b2 --> b0
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `LowerBound.AuxiliaryFormSpanning` | 7 | 2176 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ComparisonOperators` | 7 | 1750 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.HeckeValues` | 20 | 1700 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.RegularFamily` | 12 | 1428 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.AuxiliaryForms` | 4 | 1148 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ChainDeterminants` | 4 | 1100 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ChainVolumeReciprocal` | 7 | 955 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.SingleLiftVolumeReciprocal` | 6 | 827 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.LowerRow` | 6 | 634 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.TheoremC` | 6 | 517 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.PairLifts` | 18 | 467 | integral_forms_long_of_targetIndexNorm_le |
| `AutomorphicForm.FormSpaces` | 7 | 316 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.CarrierForms` | 1 | 291 | integral_forms_long_of_targetIndexNorm_le |
| `AutomorphicForm.Spaces` | 1 | 273 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.Levels` | 12 | 261 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.SingleLifts` | 1 | 260 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.Chain` | 4 | 234 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.Grids` | 2 | 213 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.Twists` | 26 | 169 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaFunction.IntegralVacuum` | 1 | 166 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaFunction.SpaceTheta` | 1 | 159 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.Sizes` | 1 | 155 | integral_forms_long_of_targetIndexNorm_le |
| `AutomorphicForm.Levels` | 2 | 130 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ComparisonGeometry` | 10 | 116 | integral_forms_long_of_targetIndexNorm_le |
| `Setting.Sizes` | 16 | 113 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.Field` | 3 | 89 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.Indices` | 5 | 86 | integral_forms_long_of_targetIndexNorm_le |
| `Setting.Data` | 22 | 69 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.Weights` | 2 | 69 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.PrimeSums` | 2 | 68 | integral_forms_long_of_targetIndexNorm_le |
| `JetEstimates.Sharpness` | 1 | 48 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.DescentPair` | 8 | 42 | integral_forms_long_of_targetIndexNorm_le |
| `Setting.Parameters` | 12 | 24 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaFunction.General` | 2 | 10 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.General` | 2 | 3 | integral_forms_long_of_targetIndexNorm_le |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `norm_map_normalizedMainPairReciprocal_one_le` | LowerBound.HeckeValues.MainPairReciprocal:111 | thm | 14 | CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq | The archimedean bound for the reciprocal at the trivial twist. |
| `norm_map_untwistedNormMultiplier_le` | LowerBound.HeckeValues.UntwistedPairNorm:124 | thm | 55 | CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq | The bound at infinity for the multiplier of the untwisted main lift. |
| `integral_forms_long_of_targetIndexNorm_le` | LowerBound.TheoremC:108 | thm | 159 | CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq | Theorem C. |

