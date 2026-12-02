## grh-snapshot：下界 C から ②（大きさ＝L 値）へ

根（上界の不等式）：`integral_forms_long_of_signedIndexAtLe`。目標（箱）：`CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`（ThetaLift.PairLifts.PairLiftConjugateNorm:277）。

根の閉包（New の中の辺、目標は箱）：New の宣言 6236。そのうち**橋**（根から目標への道の上）3（行数 201）。目標に届く根：`integral_forms_long_of_signedIndexAtLe`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["LowerBound"]
    b1[["integral_forms_long_of_signedIndexAtLe"]]
  end
  subgraph s1["LowerBound.HeckeValues"]
    b2["norm_map_untwistedNormMultiplier_le"]
  end
  subgraph tg["目標"]
    b0(["CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize"])
  end
  b1 --> b2
  b2 --> b0
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `LowerBound.RegularFamily` | 11 | 3560 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.AuxiliaryFormSpanning` | 7 | 2493 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.ComparisonOperators` | 7 | 2061 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.HeckeValues` | 20 | 1778 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.AuxiliaryForms` | 4 | 1485 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.ChainDeterminants` | 4 | 1427 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.ChainDeterminantHeight` | 7 | 1288 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.LiftDeterminantHeight` | 6 | 798 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.LowerRow` | 5 | 620 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.PairLifts` | 10 | 532 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.TheoremC` | 6 | 516 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.Fields` | 37 | 315 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.FormSpaces` | 5 | 312 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.CarrierForms` | 1 | 291 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.Spaces` | 1 | 266 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.SingleLifts` | 1 | 257 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.Chain` | 4 | 238 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.TargetParameter` | 1 | 195 | integral_forms_long_of_signedIndexAtLe |
| `ThetaFunction.IntegralVacuum` | 1 | 164 | integral_forms_long_of_signedIndexAtLe |
| `ThetaFunction.SpaceTheta` | 3 | 161 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.Levels` | 2 | 130 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.ComparisonGeometry` | 10 | 116 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.LiftIndicesAndLabels` | 9 | 106 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.GridNodes` | 1 | 82 | integral_forms_long_of_signedIndexAtLe |
| `Setting.Magnitudes` | 6 | 81 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.Twist` | 1 | 69 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.LValues` | 1 | 69 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.Size` | 2 | 68 | integral_forms_long_of_signedIndexAtLe |
| `Setting.AdmissibleData` | 20 | 67 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.WeightColumns` | 1 | 66 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.WeightParameters` | 1 | 58 | integral_forms_long_of_signedIndexAtLe |
| `JetEstimates.Sharpness` | 1 | 48 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.DescentPair` | 8 | 42 | integral_forms_long_of_signedIndexAtLe |
| `ProductFormula.TwistedLattice` | 9 | 29 | integral_forms_long_of_signedIndexAtLe |
| `ProductFormula.ProductFormula` | 2 | 23 | integral_forms_long_of_signedIndexAtLe |
| `Setting.FieldsAndPlaces` | 1 | 23 | integral_forms_long_of_signedIndexAtLe |
| `Setting.FieldTower` | 10 | 14 | integral_forms_long_of_signedIndexAtLe |
| `ProductFormula.RationalProductFormula` | 1 | 6 | integral_forms_long_of_signedIndexAtLe |
| `ProductFormula.PrimePadicIso` | 5 | 5 | integral_forms_long_of_signedIndexAtLe |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `norm_map_normalizedMainPairReciprocal_one_le` | LowerBound.HeckeValues.InverseRatioHeight:104 | thm | 14 | CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize | The archimedean bound for the reciprocal at the trivial twist. |
| `norm_map_untwistedNormMultiplier_le` | LowerBound.HeckeValues.UntwistedLiftNormHeight:119 | thm | 38 | CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize | The bound at infinity for the multiplier of the untwisted main lift. |
| `integral_forms_long_of_signedIndexAtLe` | LowerBound.TheoremC:104 | thm | 149 | CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize | Theorem C with a signed local index. |

