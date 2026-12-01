## grh-snapshot：上界の不等式 A(a) から ①（アルキメデス的な jet の大きさ）へ

根（上界の不等式）：`span_short_integralRamified_eq_top`。目標（箱）：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（JetEstimates.Kernels.GaloisJetBounds:882）。

根の閉包（New の中の辺、目標は箱）：New の宣言 2706。そのうち**橋**（根から目標への道の上）5（行数 207）。目標に届く根：`span_short_integralRamified_eq_top`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["UpperBound"]
    b0[["span_short_integralRamified_eq_top"]]
  end
  subgraph s1["UpperBound.Size"]
    b1["sqrt_weylNormSq_jetMap_le"]
    b2["weylNormSq_chainCombination_le"]
    b3["weylNormSq_compositeLift_le"]
    b4["weylNormSq_restrictedChain_le"]
  end
  subgraph tg["目標"]
    b5(["sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
  end
  b0 --> b3
  b1 --> b5
  b2 --> b1
  b3 --> b4
  b4 --> b2
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `UpperBound.NormalizedPoincare` | 5 | 2543 | span_short_integralRamified_eq_top |
| `PoincareMap.PoincareSeries` | 1 | 1624 | span_short_integralRamified_eq_top |
| `ThetaLift.GoodProjectionLifts` | 1 | 644 | span_short_integralRamified_eq_top |
| `ThetaLift.ChainDatumExpansion` | 2 | 580 | span_short_integralRamified_eq_top |
| `ThetaLift.Chain` | 1 | 565 | span_short_integralRamified_eq_top |
| `ThetaLift.ColumnLiftData` | 15 | 518 | span_short_integralRamified_eq_top |
| `ThetaLift.RowChain` | 3 | 477 | span_short_integralRamified_eq_top |
| `AutomorphicForm.RamifiedShortSpanning` | 1 | 363 | span_short_integralRamified_eq_top |
| `UpperBound.Size` | 9 | 354 | span_short_integralRamified_eq_top |
| `AutomorphicForm.Forms` | 2 | 306 | span_short_integralRamified_eq_top |
| `NumberTheory.Fields` | 16 | 296 | span_short_integralRamified_eq_top |
| `AutomorphicForm.Spaces` | 1 | 289 | span_short_integralRamified_eq_top |
| `AutomorphicForm.RamifiedSourceForms` | 2 | 288 | span_short_integralRamified_eq_top |
| `NumberTheory.Size` | 6 | 208 | span_short_integralRamified_eq_top |
| `AutomorphicForm.ClassCounts` | 1 | 207 | span_short_integralRamified_eq_top |
| `JetEstimates.Kernels` | 3 | 157 | span_short_integralRamified_eq_top |
| `ThetaFunction.Vacuum` | 2 | 156 | span_short_integralRamified_eq_top |
| `YoungDiagram.Weights` | 5 | 151 | span_short_integralRamified_eq_top |
| `AutomorphicForm.Levels` | 4 | 146 | span_short_integralRamified_eq_top |
| `Setting.Magnitudes` | 26 | 129 | span_short_integralRamified_eq_top |
| `YoungDiagram.LiftIndicesAndLabels` | 10 | 125 | span_short_integralRamified_eq_top |
| `YoungDiagram.Parameters` | 1 | 113 | span_short_integralRamified_eq_top |
| `YoungDiagram.LiftRanks` | 1 | 97 | span_short_integralRamified_eq_top |
| `AutomorphicForm.SourceForms` | 2 | 80 | span_short_integralRamified_eq_top |
| `Setting.AdmissibleData` | 26 | 77 | span_short_integralRamified_eq_top |
| `Setting.FieldsAndPlaces` | 13 | 24 | span_short_integralRamified_eq_top |
| `ThetaLift.LiftChains` | 3 | 4 | span_short_integralRamified_eq_top |
| `Lattice.TwistedLattice` | 1 | 4 | span_short_integralRamified_eq_top |
| `ThetaLift.AdmissibleTranslateCombinations` | 1 | 3 | span_short_integralRamified_eq_top |
| `Lattice.Heights` | 2 | 2 | span_short_integralRamified_eq_top |
| `AutomorphicForm.ShortForms` | 1 | 1 | span_short_integralRamified_eq_top |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `sqrt_weylNormSq_jetMap_le` | UpperBound.Size.ChainSize:99 | thm | 42 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | **One kernel.** Let `j < m`, let `X_j` be the definite hermitian space over `E = D.E` with basis `D.X j`, and let `Gf` denote the finite adelic points of its unitary group. |
| `weylNormSq_chainCombination_le` | UpperBound.Size.ChainSize:211 | thm | 56 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For a weak chain datum `Ψ` for the trivial twist, if the `σ`-conjugate of the source form has squared norm at most `exp B` at every point of `X_0`, the conjugate of its `Ψ`-combination of chains has squared norm at most `exp (B + ∑ j < m, r |
| `weylNormSq_restrictedChain_le` | UpperBound.Size.CompositeLiftSize:224 | thm | 44 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `X_j`, `Y_m` be the hermitian spaces over the CM field `E = D.E` of the chain of `m = D.m` theta lifts; `Gf` denotes finite adelic points of their unitary groups and `D.FormX j` the forms on `X_j`. |
| `weylNormSq_compositeLift_le` | UpperBound.Size.CompositeLiftSize:269 | thm | 20 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | **Size of the composite lift.** Let `Ψ` be a chain datum for the trivial twist and `σ` an automorphism of `ℂ`. |
| `span_short_integralRamified_eq_top` | UpperBound.TheoremASpanning:28 | thm | 45 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | **Theorem A (a).** The source is spanned by the forms `φ` that are integral at every prime `l` and `l`-adic place of `ℂ` and satisfy `‖Θ₁ s 𝔭 φ‖_σ² ≤ exp (main - m rem + f a log⁴ b)` for all `s` in the finite group `D.chosenGL` and all auto |

