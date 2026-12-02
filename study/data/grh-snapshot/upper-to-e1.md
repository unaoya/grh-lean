## grh-snapshot：上界の不等式 A(a) から ①（アルキメデス的な jet の大きさ）へ

根（上界の不等式）：`span_setOf_normSqAt_projectedPoincare_le_eq_top`。目標（箱）：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（JetEstimates.Size.GaloisJetBounds:332）。

根の閉包（New の中の辺、目標は箱）：New の宣言 1000。そのうち**橋**（根から目標への道の上）6（行数 151）。目標に届く根：`span_setOf_normSqAt_projectedPoincare_le_eq_top`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["UpperBound"]
    b0["normSqAt_projectedPoincare_le"]
    b1[["span_setOf_normSqAt_projectedPoincare_le_eq_top"]]
  end
  subgraph s1["UpperBound.Size"]
    b2["weylNormSq_chainCombination_le"]
    b3["weylNormSq_restrictedChain_le"]
  end
  subgraph tg["目標"]
    b4(["sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
  end
  b0 --> b3
  b1 --> b0
  b2 --> b4
  b3 --> b2
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `UpperBound.ProjectedPoincare` | 3 | 708 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `UpperBound.Seesaw` | 1 | 694 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaLift.Chain` | 2 | 634 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaLift.GoodProjectionLifts` | 1 | 583 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaLift.ChainDatumExpansion` | 3 | 578 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `UpperBound.ProjectedPoincareNorm` | 3 | 567 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaLift.RowChain` | 5 | 560 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaLift.ColumnLiftData` | 15 | 437 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.BesselPeriod` | 1 | 399 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.RamifiedShortSpanning` | 2 | 365 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.RamifiedSourceForms` | 2 | 293 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.FormSpaces` | 4 | 284 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.Spaces` | 2 | 278 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `YoungDiagram.RowSize` | 3 | 263 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `NumberTheory.Fields` | 15 | 219 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `UpperBound.Size` | 7 | 214 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaFunction.IntegralVacuum` | 1 | 159 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaFunction.SpaceTheta` | 1 | 157 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.Levels` | 3 | 146 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `NumberTheory.Size` | 7 | 137 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `YoungDiagram.Weights` | 2 | 113 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `YoungDiagram.LiftIndicesAndLabels` | 9 | 106 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaFunction.JetScale` | 1 | 93 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `YoungDiagram.GridNodes` | 1 | 82 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.SourceForms` | 1 | 80 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `Setting.AdmissibleData` | 20 | 71 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `YoungDiagram.WeightColumns` | 2 | 66 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `YoungDiagram.LiftRanks` | 1 | 61 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `YoungDiagram.WeightParameters` | 1 | 58 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `Setting.LiftIndices` | 2 | 52 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `Setting.FieldsAndPlaces` | 1 | 23 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `JetEstimates.Size` | 2 | 21 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaFunction.Galois` | 1 | 15 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `Setting.FieldTower` | 7 | 14 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `Heights.PrimePadicIso` | 3 | 4 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaLift.AdmissibleTranslateCombinations` | 1 | 3 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.General` | 1 | 1 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaLift.Kernels` | 1 | 1 | span_setOf_normSqAt_projectedPoincare_le_eq_top |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `normSqAt_projectedPoincare_le` | UpperBound.ProjectedPoincareNorm:46 | thm | 41 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For a ramified source form bounded pointwise by `exp B` after applying `σ`, the squared norm of its projected lift is at most the exponential of the main term, prime gains, `B`, `compositeLiftLogError` and `log projectedPoincareClassFactor` |
| `translateDatum_mem_conjGrowth` | UpperBound.Size.ChainSize:39 | thm | 14 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | One Heisenberg translate of the normalized vacuum has the jet bound with coefficient norm sum at most one. |
| `weylNormSq_chainCombination_le` | UpperBound.Size.ChainSize:64 | thm | 33 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | At each finite adelic point, the squared norm of the chain with coefficient norm sum at most `exp C` grows from `exp B` by the row sum and `chainCombinationLogError C`. |
| `weylNormSq_restrictedChain_le` | UpperBound.Size.CompositeLiftSize:120 | thm | 33 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For a weak chain datum with coefficient norm sum at most `exp C`, the squared norm of the restricted chain grows from `exp B` by the main exponent and its four explicit error terms. |
| `weylNormSq_compositeLift_le` | UpperBound.Size.CompositeLiftSize:168 | thm | 12 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The squared norm of the composite lift at a finite adelic point is at most `exp (B + mainAmount - m * totalRemainder + 2 * ∑ p, gain p * log p + compositeLiftLogError)`. |
| `span_setOf_normSqAt_projectedPoincare_le_eq_top` | UpperBound.TheoremASpanning:28 | thm | 18 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Integral ramified forms whose projected lifts have squared norm at most `exp (mainAmount - m * totalRemainder + 2 * (∑ p, gain p * log p) + B + compositeLiftLogError + log projectedPoincareClassFactor)` for every translate and complex conju |

