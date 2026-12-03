## grh-snapshot：上界の不等式 A(a) から ①（アルキメデス的な jet の大きさ）へ

根（上界の不等式）：`span_setOf_normSqAt_projectedPoincare_le_eq_top`。目標（箱）：`CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（AutomorphicTheory.ThetaFunction.JetEstimates.Size.GaloisJetBounds:342）。

根の閉包（New の中の辺、目標は箱）：New の宣言 638。そのうち**橋**（根から目標への道の上）6（行数 158）。目標に届く根：`span_setOf_normSqAt_projectedPoincare_le_eq_top`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["UpperBound"]
    b1["normSqAt_projectedPoincare_le"]
    b2[["span_setOf_normSqAt_projectedPoincare_le_eq_top"]]
  end
  subgraph s1["UpperBound.Size"]
    b3["weylNormSq_chainCombination_le"]
    b4["weylNormSq_compositeLift_le"]
    b5["weylNormSq_restrictedChain_le"]
  end
  subgraph tg["目標"]
    b0(["CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
  end
  b1 --> b4
  b2 --> b1
  b3 --> b0
  b4 --> b5
  b5 --> b3
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `UpperBound.ProjectedPoincare` | 3 | 449 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `UpperBound.Seesaw` | 3 | 438 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaLift.LowerRow` | 7 | 402 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `UpperBound.ProjectedPoincareNorm` | 3 | 386 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaLift.UpperRow` | 18 | 358 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.PoincareMap` | 1 | 229 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.SourceForms` | 4 | 220 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `YoungDiagram.Sizes` | 3 | 185 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `UpperBound.Size` | 8 | 182 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.FormSpaces` | 6 | 124 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.Spaces` | 2 | 121 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `NumberTheory.Twists` | 11 | 95 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `NumberTheory.PrimeSums` | 7 | 92 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `YoungDiagram.Weights` | 5 | 84 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.Levels` | 4 | 67 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `YoungDiagram.Indices` | 6 | 46 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `YoungDiagram.Grids` | 1 | 45 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `Setting.Data` | 22 | 34 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `NumberTheory.Levels` | 3 | 18 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `Setting.Sizes` | 3 | 13 | span_setOf_normSqAt_projectedPoincare_le_eq_top |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `normSqAt_projectedPoincare_le` | UpperBound.ProjectedPoincareNorm:48 | thm | 39 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For a ramified source form whose conjugated squared Gram norm is at most `exp B` at each point, bound the conjugated squared norm of the projected lift by the exponential of `mainAmount - m * totalRemainder`, twice the logarithmically weigh |
| `translateDatum_mem_conjGrowth` | UpperBound.Size.ChainSize:41 | thm | 14 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | One Heisenberg translate of the normalized vacuum has the jet bound with coefficient norm sum at most one. |
| `weylNormSq_chainCombination_le` | UpperBound.Size.ChainSize:67 | thm | 34 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | At each finite adelic point, the chain has squared norm at most `exp (B + ∑ j, rowSizeSum j + chainCombinationLogError C)` if the source squared norm is bounded by `exp B` and the coefficient norm sum is bounded by `exp C`. |
| `weylNormSq_restrictedChain_le` | UpperBound.Size.CompositeLiftSize:118 | thm | 33 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For a weak chain datum with coefficient norm sum at most `exp C`, the squared norm of the restricted chain grows from `exp B` by the main exponent and its four explicit error terms. |
| `weylNormSq_compositeLift_le` | UpperBound.Size.CompositeLiftSize:152 | thm | 20 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The squared norm of the composite lift at a finite adelic point is at most `exp (B + mainAmount - m * totalRemainder + 2 * ∑ p, gain p * log p + compositeLiftLogError)`. |
| `span_setOf_normSqAt_projectedPoincare_le_eq_top` | UpperBound.TheoremASpanning:30 | thm | 18 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Integral ramified forms whose projected lifts have squared norm at most `exp (mainAmount - m * totalRemainder + 2 * (∑ p, gain p * log p) + B + compositeLiftLogError + log projectedPoincareClassFactor)` for every translate and complex conju |

