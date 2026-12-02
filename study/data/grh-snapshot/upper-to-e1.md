## grh-snapshot：上界の不等式 A(a) から ①（アルキメデス的な jet の大きさ）へ

根（上界の不等式）：`span_setOf_normSqAt_projectedPoincare_le_eq_top`。目標（箱）：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（JetEstimates.Size.GaloisJetBounds:332）。

根の閉包（New の中の辺、目標は箱）：New の宣言 1010。そのうち**橋**（根から目標への道の上）6（行数 159）。目標に届く根：`span_setOf_normSqAt_projectedPoincare_le_eq_top`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["UpperBound"]
    b0["normSqAt_projectedPoincare_le"]
    b1[["span_setOf_normSqAt_projectedPoincare_le_eq_top"]]
  end
  subgraph s1["UpperBound.Size"]
    b2["weylNormSq_chainCombination_le"]
    b3["weylNormSq_compositeLift_le"]
    b4["weylNormSq_restrictedChain_le"]
  end
  subgraph tg["目標"]
    b5(["sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
  end
  b0 --> b3
  b1 --> b0
  b2 --> b5
  b3 --> b4
  b4 --> b2
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `UpperBound.ProjectedPoincare` | 3 | 712 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `UpperBound.Seesaw` | 3 | 698 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaLift.UpperRow` | 18 | 606 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaLift.LowerRow` | 7 | 595 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `UpperBound.ProjectedPoincareNorm` | 3 | 572 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.PoincareMap` | 1 | 399 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.SourceForms` | 4 | 372 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.FormSpaces` | 6 | 284 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.Spaces` | 2 | 278 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `YoungDiagram.Sizes` | 3 | 263 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `UpperBound.Size` | 8 | 218 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaLift.Characters` | 3 | 201 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.Levels` | 4 | 161 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaFunction.IntegralVacuum` | 1 | 160 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaFunction.SpaceTheta` | 1 | 158 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `NumberTheory.PrimeSums` | 7 | 137 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `YoungDiagram.Weights` | 5 | 116 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaFunction.JetScale` | 1 | 93 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `NumberTheory.Field` | 1 | 86 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `YoungDiagram.Indices` | 6 | 84 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `YoungDiagram.Grids` | 1 | 82 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `Setting.Data` | 22 | 75 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `NumberTheory.Twists` | 8 | 72 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `NumberTheory.Levels` | 3 | 58 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `Setting.Sizes` | 3 | 53 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `Setting.Parameters` | 8 | 24 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `JetEstimates.Size` | 2 | 21 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaFunction.Galois` | 1 | 15 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ProductFormula.PrimePadicIso` | 3 | 4 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaLift.Chains` | 1 | 3 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `YoungDiagram.General` | 2 | 3 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.General` | 1 | 1 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaLift.Kernels` | 1 | 1 | span_setOf_normSqAt_projectedPoincare_le_eq_top |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `normSqAt_projectedPoincare_le` | UpperBound.ProjectedPoincareNorm:46 | thm | 41 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For a ramified source form bounded pointwise by `exp B` after applying `σ`, the squared norm of its projected lift is at most the exponential of the main term, prime gains, `B`, `compositeLiftLogError` and `log projectedPoincareClassFactor` |
| `translateDatum_mem_conjGrowth` | UpperBound.Size.ChainSize:39 | thm | 14 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | One Heisenberg translate of the normalized vacuum has the jet bound with coefficient norm sum at most one. |
| `weylNormSq_chainCombination_le` | UpperBound.Size.ChainSize:64 | thm | 33 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | At each finite adelic point, the squared norm of the chain with coefficient norm sum at most `exp C` grows from `exp B` by the row sum and `chainCombinationLogError C`. |
| `weylNormSq_restrictedChain_le` | UpperBound.Size.CompositeLiftSize:125 | thm | 33 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For a weak chain datum with coefficient norm sum at most `exp C`, the squared norm of the restricted chain grows from `exp B` by the main exponent and its four explicit error terms. |
| `weylNormSq_compositeLift_le` | UpperBound.Size.CompositeLiftSize:173 | thm | 20 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The squared norm of the composite lift at a finite adelic point is at most `exp (B + mainAmount - m * totalRemainder + 2 * ∑ p, gain p * log p + compositeLiftLogError)`. |
| `span_setOf_normSqAt_projectedPoincare_le_eq_top` | UpperBound.TheoremASpanning:28 | thm | 18 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Integral ramified forms whose projected lifts have squared norm at most `exp (mainAmount - m * totalRemainder + 2 * (∑ p, gain p * log p) + B + compositeLiftLogError + log projectedPoincareClassFactor)` for every translate and complex conju |

