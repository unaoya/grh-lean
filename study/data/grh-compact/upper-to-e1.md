## grh-compact：上界の不等式から ①（アルキメデス的な jet の大きさ）へ

根（上界の不等式）：`exists_family_covolumeSq_le`。目標（箱）：`norm_jet_le_of_isAdmissibleComb`（Rows.MemberKernels:42）。

根の閉包（New の中の辺、目標は箱）：New の宣言 2213。そのうち**橋**（根から目標への道の上）3（行数 82）。目標に届く根：`exists_family_covolumeSq_le`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["Columns"]
    b2["weylNormSq_Bmu_le"]
  end
  subgraph s1["Endgame"]
    b0[["exists_family_covolumeSq_le"]]
    b1["short_forms"]
  end
  subgraph tg["目標"]
    b3(["norm_jet_le_of_isAdmissibleComb"])
  end
  b0 --> b1
  b1 --> b2
  b2 --> b3
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `Endgame.ShortAndEnough` | 9 | 1889 | exists_family_covolumeSq_le |
| `Seesaw.SeesawTheorem` | 1 | 1249 | exists_family_covolumeSq_le |
| `Filling.FillingTheorem` | 1 | 1000 | exists_family_covolumeSq_le |
| `Columns.LocalStatement` | 1 | 697 | exists_family_covolumeSq_le |
| `Rows.MonomialCoefficientVector` | 2 | 423 | exists_family_covolumeSq_le |
| `Rows.RowVolume` | 1 | 389 | exists_family_covolumeSq_le |
| `Seesaw.GradingsOfY` | 4 | 377 | exists_family_covolumeSq_le |
| `Columns.ChainValuation` | 8 | 364 | exists_family_covolumeSq_le |
| `Trace.GoodIdempotent` | 9 | 320 | exists_family_covolumeSq_le |
| `Exchange.CrudeModularData` | 7 | 295 | exists_family_covolumeSq_le |
| `Seesaw.IndexTypes` | 26 | 267 | exists_family_covolumeSq_le |
| `Columns.SizeEstimates` | 9 | 250 | exists_family_covolumeSq_le |
| `Columns.ColumnDefs` | 8 | 237 | exists_family_covolumeSq_le |
| `Exchange.LValueRatio` | 5 | 235 | exists_family_covolumeSq_le |
| `Seesaw.LiftCharacters` | 1 | 233 | exists_family_covolumeSq_le |
| `Data.Magnitudes` | 44 | 188 | exists_family_covolumeSq_le |
| `Data.Weights` | 3 | 160 | exists_family_covolumeSq_le |
| `Exchange.GridParameters` | 1 | 156 | exists_family_covolumeSq_le |
| `Data.AdmissibleData` | 37 | 133 | exists_family_covolumeSq_le |
| `Curve.LiveSum` | 7 | 132 | exists_family_covolumeSq_le |
| `Curve.IntegralVacuum` | 1 | 90 | exists_family_covolumeSq_le |
| `Curve.PeriodDefs` | 1 | 64 | exists_family_covolumeSq_le |
| `Data.WeilDataOfE` | 1 | 58 | exists_family_covolumeSq_le |
| `Data.Different` | 15 | 24 | exists_family_covolumeSq_le |
| `Core.ModuleIndex` | 3 | 6 | exists_family_covolumeSq_le |
| `Seesaw.AdmissibleComb` | 1 | 4 | exists_family_covolumeSq_le |
| `Seesaw.LatticeAndTorsionDefs` | 1 | 3 | exists_family_covolumeSq_le |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `weylNormSq_Bmu_le` | Columns.LocalStatement:198 | thm | 29 | norm_jet_le_of_isAdmissibleComb | Size bound. |
| `exists_family_covolumeSq_le` | Endgame.LongForms:75 | thm | 18 | norm_jet_le_of_isAdmissibleComb | There are n ≥ (1 − 4/b²)D independent rows, D = dim(rows), of index at most 5D log(1 + b²) fa log³ b, whose untwisted lifts have squared covolume at most exp(n(h_main − m·rem + fa log⁴ b)) at all σ ∈ Aut ℂ. |
| `short_forms` | Endgame.ShortAndEnough:134 | thm | 35 | norm_jet_le_of_isAdmissibleComb | Short forms: for some rational q > 0 and B_s = q·`Data.projectedPoincare` s, (a) the φ in `Data.integralRamified` with ‖Θ₁B_sφ‖²_σ ≤ exp(h_main − m·rem + 𝓑 log b) for all s, σ span the ramified columns; (b) for t ⊆ 𝖦, every finite family in |

