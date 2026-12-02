## grh-snapshot：下界 C から ②（大きさ＝L 値）へ

根（上界の不等式）：`integral_forms_long_of_targetIndexNorm_le`。目標（箱）：`CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq`（ThetaLift.PairLifts.PairLiftConjugateNorm:333）。

根の閉包（New の中の辺、目標は箱）：New の宣言 6295。そのうち**橋**（根から目標への道の上）3（行数 226）。目標に届く根：`integral_forms_long_of_targetIndexNorm_le`。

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
| `LowerBound.RegularFamily` | 12 | 3576 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.AuxiliaryFormSpanning` | 7 | 2505 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ComparisonOperators` | 7 | 2072 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.HeckeValues` | 20 | 1673 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.AuxiliaryForms` | 4 | 1489 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ChainDeterminants` | 4 | 1448 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ChainVolumeReciprocal` | 7 | 1301 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.SingleLiftVolumeReciprocal` | 6 | 807 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.LowerRow` | 6 | 630 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.PairLifts` | 17 | 534 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.TheoremC` | 6 | 516 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.Fields` | 41 | 318 | integral_forms_long_of_targetIndexNorm_le |
| `AutomorphicForm.FormSpaces` | 7 | 312 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.CarrierForms` | 1 | 291 | integral_forms_long_of_targetIndexNorm_le |
| `AutomorphicForm.Spaces` | 1 | 266 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.SingleLifts` | 1 | 257 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.Chain` | 4 | 238 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.TargetParameter` | 1 | 195 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaFunction.IntegralVacuum` | 1 | 164 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaFunction.SpaceTheta` | 3 | 161 | integral_forms_long_of_targetIndexNorm_le |
| `AutomorphicForm.Levels` | 2 | 130 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ComparisonGeometry` | 10 | 116 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.Indices` | 5 | 83 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.GridNodes` | 1 | 82 | integral_forms_long_of_targetIndexNorm_le |
| `Setting.Magnitudes` | 6 | 81 | integral_forms_long_of_targetIndexNorm_le |
| `Setting.AdmissibleData` | 22 | 69 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.Twist` | 1 | 69 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.LValues` | 1 | 69 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.Size` | 2 | 68 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.Weights` | 2 | 68 | integral_forms_long_of_targetIndexNorm_le |
| `JetEstimates.Sharpness` | 1 | 48 | integral_forms_long_of_targetIndexNorm_le |
| `ProductFormula.ProductFormula` | 2 | 46 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.DescentPair` | 8 | 42 | integral_forms_long_of_targetIndexNorm_le |
| `ProductFormula.TwistedLattice` | 9 | 26 | integral_forms_long_of_targetIndexNorm_le |
| `Setting.FieldsAndPlaces` | 1 | 23 | integral_forms_long_of_targetIndexNorm_le |
| `Setting.FieldTower` | 11 | 16 | integral_forms_long_of_targetIndexNorm_le |
| `ProductFormula.CoordinateMinors` | 1 | 6 | integral_forms_long_of_targetIndexNorm_le |
| `ProductFormula.PrimePadicIso` | 6 | 6 | integral_forms_long_of_targetIndexNorm_le |
| `ProductFormula.RationalProductFormula` | 1 | 6 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.General` | 2 | 3 | integral_forms_long_of_targetIndexNorm_le |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `norm_map_normalizedMainPairReciprocal_one_le` | LowerBound.HeckeValues.MainPairReciprocal:105 | thm | 14 | CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq | The archimedean bound for the reciprocal at the trivial twist. |
| `norm_map_untwistedNormMultiplier_le` | LowerBound.HeckeValues.UntwistedPairNorm:119 | thm | 55 | CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq | The bound at infinity for the multiplier of the untwisted main lift. |
| `integral_forms_long_of_targetIndexNorm_le` | LowerBound.TheoremC:104 | thm | 157 | CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq | Theorem C. |

