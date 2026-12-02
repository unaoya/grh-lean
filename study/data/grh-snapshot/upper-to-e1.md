## grh-snapshot：上界の不等式 A(a) から ①（アルキメデス的な jet の大きさ）へ

根（上界の不等式）：`span_short_integralRamified_eq_top`。目標（箱）：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（JetEstimates.Kernels.GaloisJetBounds:316）。

根の閉包（New の中の辺、目標は箱）：New の宣言 2698。そのうち**橋**（根から目標への道の上）8（行数 216）。目標に届く根：`span_short_integralRamified_eq_top`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["UpperBound"]
    b0["normSqAt_projectedPoincare_le"]
    b1["span_setOf_normSqAt_projectedPoincare_le_eq_top"]
    b2[["span_short_integralRamified_eq_top"]]
  end
  subgraph s1["UpperBound.Size"]
    b3["sqrt_weylNormSq_jetMap_le"]
    b4["weylNormSq_chainCombination_le"]
    b5["weylNormSq_compositeLift_le"]
    b6["weylNormSq_restrictedChain_le"]
  end
  subgraph tg["目標"]
    b7(["sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
  end
  b0 --> b5
  b1 --> b0
  b2 --> b1
  b3 --> b7
  b4 --> b3
  b5 --> b6
  b6 --> b4
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `UpperBound.NormalizedPoincare` | 3 | 2531 | span_short_integralRamified_eq_top |
| `UpperBound.ProjectedPoincare` | 3 | 2497 | span_short_integralRamified_eq_top |
| `PoincareMap.PoincareSeries` | 1 | 1624 | span_short_integralRamified_eq_top |
| `ThetaLift.Chain` | 3 | 624 | span_short_integralRamified_eq_top |
| `ThetaLift.ChainDatumExpansion` | 2 | 578 | span_short_integralRamified_eq_top |
| `ThetaLift.GoodProjectionLifts` | 1 | 574 | span_short_integralRamified_eq_top |
| `UpperBound.ProjectedPoincareNorm` | 2 | 557 | span_short_integralRamified_eq_top |
| `ThetaLift.RowChain` | 5 | 551 | span_short_integralRamified_eq_top |
| `ThetaLift.ColumnLiftData` | 14 | 475 | span_short_integralRamified_eq_top |
| `AutomorphicForm.RamifiedShortSpanning` | 2 | 354 | span_short_integralRamified_eq_top |
| `UpperBound.Size` | 3 | 307 | span_short_integralRamified_eq_top |
| `AutomorphicForm.Forms` | 3 | 305 | span_short_integralRamified_eq_top |
| `AutomorphicForm.GoodProjection` | 1 | 303 | span_short_integralRamified_eq_top |
| `NumberTheory.Fields` | 16 | 298 | span_short_integralRamified_eq_top |
| `AutomorphicForm.Spaces` | 1 | 288 | span_short_integralRamified_eq_top |
| `AutomorphicForm.RamifiedSourceForms` | 2 | 288 | span_short_integralRamified_eq_top |
| `YoungDiagram.RowSize` | 7 | 256 | span_short_integralRamified_eq_top |
| `NumberTheory.Size` | 6 | 214 | span_short_integralRamified_eq_top |
| `AutomorphicForm.ClassCounts` | 1 | 207 | span_short_integralRamified_eq_top |
| `ThetaFunction.Vacuum` | 4 | 160 | span_short_integralRamified_eq_top |
| `YoungDiagram.Weights` | 5 | 151 | span_short_integralRamified_eq_top |
| `AutomorphicForm.Levels` | 4 | 146 | span_short_integralRamified_eq_top |
| `YoungDiagram.LiftIndicesAndLabels` | 9 | 137 | span_short_integralRamified_eq_top |
| `Setting.Magnitudes` | 26 | 129 | span_short_integralRamified_eq_top |
| `YoungDiagram.Parameters` | 1 | 113 | span_short_integralRamified_eq_top |
| `YoungDiagram.LiftRanks` | 1 | 97 | span_short_integralRamified_eq_top |
| `AutomorphicForm.SourceForms` | 2 | 80 | span_short_integralRamified_eq_top |
| `Setting.AdmissibleData` | 25 | 76 | span_short_integralRamified_eq_top |
| `Setting.LiftIndices` | 2 | 52 | span_short_integralRamified_eq_top |
| `Setting.FieldsAndPlaces` | 13 | 24 | span_short_integralRamified_eq_top |
| `JetEstimates.Kernels` | 2 | 21 | span_short_integralRamified_eq_top |
| `Lattice.TwistedLattice` | 1 | 4 | span_short_integralRamified_eq_top |
| `ThetaLift.AdmissibleTranslateCombinations` | 1 | 3 | span_short_integralRamified_eq_top |
| `Lattice.Heights` | 2 | 2 | span_short_integralRamified_eq_top |
| `AutomorphicForm.ShortForms` | 1 | 1 | span_short_integralRamified_eq_top |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `span_short_integralRamified_eq_top` | UpperBound.NormalizedPoincare:123 | thm | 20 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | **Theorem A (a).** The source is spanned by forms integral at all finite places with a squared norm bound for every translate and conjugate of the normalized lift. |
| `normSqAt_projectedPoincare_le` | UpperBound.ProjectedPoincareNorm:42 | thm | 36 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For a ramified source form bounded pointwise by `exp B` after applying `σ`, the squared norm of its projected lift is bounded by the main term, the prime gains, and the errors from the source, chain, and projection. |
| `translateDatum_mem_conjGrowth` | UpperBound.Size.ChainSize:37 | thm | 14 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | One Heisenberg translate of the normalized vacuum has the jet bound with coefficient norm sum at most one. |
| `sqrt_weylNormSq_jetMap_le` | UpperBound.Size.ChainSize:52 | thm | 24 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | **One kernel.** Let `j < m`, let `X_j` be the definite hermitian space over `E = D.E` with basis `D.X j`, and let `Gf` denote the finite adelic points of its unitary group. |
| `weylNormSq_chainCombination_le` | UpperBound.Size.ChainSize:77 | thm | 42 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For a weak chain datum `Ψ` for the trivial twist, if the `σ`-conjugate of the source form has squared norm at most `exp B` at every point of `X_0`, the conjugate of its `Ψ`-combination of chains has squared norm at most `exp (B + ∑ j < m, r |
| `weylNormSq_restrictedChain_le` | UpperBound.Size.CompositeLiftSize:93 | thm | 44 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `X_j`, `Y_m` be the hermitian spaces over the CM field `E = D.E` of the chain of `m = D.m` theta lifts; `Gf` denotes finite adelic points of their unitary groups and `D.FormX j` the forms on `X_j`. |
| `weylNormSq_compositeLift_le` | UpperBound.Size.CompositeLiftSize:149 | thm | 20 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | **Size of the composite lift.** Let `Ψ` be a chain datum for the trivial twist and `σ` an automorphism of `ℂ`. |
| `span_setOf_normSqAt_projectedPoincare_le_eq_top` | UpperBound.TheoremASpanning:24 | thm | 16 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The integral ramified forms whose projected lifts satisfy the squared norm bound for every translate and complex conjugate span the ramified source when `exp B` covers the short-basis threshold. |

