## grh-snapshot：上界の不等式 A(a) から ①（アルキメデス的な jet の大きさ）へ

根（上界の不等式）：`span_short_integralRamified_eq_top`。目標（箱）：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（UpperBound.Kernels.JetConjugateBounds:874）。

根の閉包（New の中の辺、目標は箱）：New の宣言 2705。そのうち**橋**（根から目標への道の上）4（行数 185）。目標に届く根：`span_short_integralRamified_eq_top`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["Reduction"]
    b0[["span_short_integralRamified_eq_top"]]
  end
  subgraph s1["UpperBound.Divisibility"]
    b2["weylNormSq_compositeLift_le"]
    b3["weylNormSq_restrictedChain_le"]
  end
  subgraph s2["UpperBound.Size"]
    b1["sqrt_weylNormSq_jetMap_le"]
  end
  subgraph tg["目標"]
    b4(["sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
  end
  b0 --> b2
  b1 --> b4
  b2 --> b3
  b3 --> b1
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `Reduction.NormalizedPoincare` | 5 | 2543 | span_short_integralRamified_eq_top |
| `Spanning.Unfolding` | 1 | 1624 | span_short_integralRamified_eq_top |
| `UpperBound.Size` | 18 | 777 | span_short_integralRamified_eq_top |
| `UpperBound.Objects` | 28 | 630 | span_short_integralRamified_eq_top |
| `UpperBound.Divisibility` | 4 | 599 | span_short_integralRamified_eq_top |
| `Determinant.Chain` | 1 | 565 | span_short_integralRamified_eq_top |
| `Reduction.RamifiedSources` | 3 | 317 | span_short_integralRamified_eq_top |
| `Foundation.Fields` | 15 | 295 | span_short_integralRamified_eq_top |
| `Foundation.Objects` | 19 | 185 | span_short_integralRamified_eq_top |
| `UpperBound.Kernels` | 3 | 157 | span_short_integralRamified_eq_top |
| `Derivatives.Vacuum` | 2 | 156 | span_short_integralRamified_eq_top |
| `Reduction.Data` | 65 | 143 | span_short_integralRamified_eq_top |
| `Reduction.Lattices` | 3 | 4 | span_short_integralRamified_eq_top |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `span_short_integralRamified_eq_top` | Reduction.TheoremA:25 | thm | 45 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | **Theorem A (a).** The source is spanned by the forms `φ` that are integral at every prime `l` and `l`-adic place of `ℂ` and satisfy `‖Θ₁ s 𝔭 φ‖_σ² ≤ exp (main - m rem + f a log⁴ b)` for all `s` in the finite group `D.chosenGL` and all auto |
| `weylNormSq_restrictedChain_le` | UpperBound.Divisibility.CompositeLiftSize:25 | thm | 78 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `X_j`, `Y_m` be the hermitian spaces over the CM field `E = D.E` of the chain of `m = D.m` theta lifts; `Gf` denotes finite adelic points of their unitary groups and `D.FormX j` the forms on `X_j`. |
| `weylNormSq_compositeLift_le` | UpperBound.Divisibility.CompositeLiftSize:104 | thm | 20 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | **Size of the composite lift.** Let `Ψ` be a chain datum for the trivial twist and `σ` an automorphism of `ℂ`. |
| `sqrt_weylNormSq_jetMap_le` | UpperBound.Size.ArchimedeanBounds:171 | thm | 42 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | **One kernel.** Let `j < m`, let `X_j` be the definite hermitian space over `E = D.E` with basis `D.X j`, and let `Gf` denote the finite adelic points of its unitary group. |

