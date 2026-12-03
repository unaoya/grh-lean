## grh-snapshot：上界の不等式 A(a) から ①（アルキメデス的な jet の大きさ）へ

根（上界の不等式）：`span_setOf_normSqAt_projectedPoincare_le_eq_top`。目標（箱）：`CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（AutomorphicTheory.ThetaFunction.JetEstimates.Size.GaloisJetBounds:342）。

根の閉包（New の中の辺、目標は箱）：New の宣言 567。そのうち**橋**（根から目標への道の上）1（行数 197）。目標に届く根：`span_setOf_normSqAt_projectedPoincare_le_eq_top`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["UpperBound"]
    b1[["span_setOf_normSqAt_projectedPoincare_le_eq_top"]]
  end
  subgraph tg["目標"]
    b0(["CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
  end
  b1 --> b0
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `UpperBound.Seesaw` | 1 | 432 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaLift.LowerRow` | 9 | 378 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `ThetaLift.UpperRow` | 20 | 330 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `UpperBound.ProjectedPoincare` | 2 | 290 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.PoincareMap` | 1 | 224 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.SourceForms` | 7 | 176 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `YoungDiagram.Sizes` | 8 | 148 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.Levels` | 7 | 132 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.FormSpaces` | 6 | 123 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `AutomorphicForm.Spaces` | 2 | 120 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `Setting.Sizes` | 14 | 95 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `NumberTheory.Twists` | 11 | 95 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `NumberTheory.PrimeSums` | 7 | 92 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `YoungDiagram.Weights` | 7 | 88 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `UpperBound.Size` | 2 | 64 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `UpperBound.ProjectedPoincareNorm` | 2 | 62 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `YoungDiagram.Indices` | 7 | 46 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `YoungDiagram.Grids` | 1 | 45 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `Setting.Data` | 33 | 44 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `NumberTheory.Levels` | 6 | 31 | span_setOf_normSqAt_projectedPoincare_le_eq_top |
| `UpperBound.ChainCoefficientBounds` | 2 | 19 | span_setOf_normSqAt_projectedPoincare_le_eq_top |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `span_setOf_normSqAt_projectedPoincare_le_eq_top` | UpperBound.TheoremASpanning:33 | thm | 197 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Integral ramified forms whose projected lifts have squared norm at most `exp (mainAmount - m * totalRemainder + 2 * (∑ p, gain p * log p) + B + compositeLiftLogError + log projectedPoincareClassFactor)` for every translate and complex conju |

