## grh-compact：上界の不等式から標準データの jet の評価へ

根（上界の不等式）：`exists_family_covolumeSq_le`。目標（箱）：`IsGoodDatum.mem_raises`（Columns.LocalStatement:103）。

根の閉包（New の中の辺、目標は箱）：New の宣言 2209。そのうち**橋**（根から目標への道の上）8（行数 153）。目標に届く根：`exists_family_covolumeSq_le`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["Columns"]
    b0["IsGoodDatum.exists_move_markOperator"]
    b3["exists_indexDvd_Bmu_divisible"]
  end
  subgraph s1["Endgame"]
    b2[["exists_family_covolumeSq_le"]]
    b4["short_forms"]
  end
  subgraph tg["目標：標準データの jet の評価"]
    b1(["IsGoodDatum.mem_raises"])
  end
  b0 --> b1
  b2 --> b4
  b3 --> b0
  b4 --> b3
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `Endgame.ShortAndEnough` | 9 | 1889 | exists_family_covolumeSq_le |
| `Seesaw.SeesawTheorem` | 1 | 1249 | exists_family_covolumeSq_le |
| `Filling.FillingTheorem` | 1 | 1000 | exists_family_covolumeSq_le |
| `Columns.LocalStatement` | 5 | 605 | exists_family_covolumeSq_le |
| `Columns.TwistedHeckeType` | 1 | 480 | exists_family_covolumeSq_le |
| `Rows.MonomialCoefficientVector` | 2 | 423 | exists_family_covolumeSq_le |
| `Rows.RowVolume` | 1 | 389 | exists_family_covolumeSq_le |
| `Seesaw.GradingsOfY` | 4 | 377 | exists_family_covolumeSq_le |
| `Columns.ChainValuation` | 5 | 367 | exists_family_covolumeSq_le |
| `Seesaw.LiftCharacters` | 6 | 352 | exists_family_covolumeSq_le |
| `Trace.GoodIdempotent` | 9 | 320 | exists_family_covolumeSq_le |
| `Exchange.CrudeModularData` | 18 | 312 | exists_family_covolumeSq_le |
| `Columns.JetExponentBound` | 12 | 304 | exists_family_covolumeSq_le |
| `Seesaw.IndexTypes` | 23 | 228 | exists_family_covolumeSq_le |
| `Columns.ColumnDefs` | 4 | 210 | exists_family_covolumeSq_le |
| `Columns.SizeEstimates` | 4 | 197 | exists_family_covolumeSq_le |
| `Exchange.LValueRatio` | 3 | 185 | exists_family_covolumeSq_le |
| `Exchange.GridParameters` | 1 | 156 | exists_family_covolumeSq_le |
| `Data.Magnitudes` | 19 | 142 | exists_family_covolumeSq_le |
| `Curve.LiveSum` | 14 | 140 | exists_family_covolumeSq_le |
| `Data.AdmissibleData` | 24 | 121 | exists_family_covolumeSq_le |
| `Data.WeilDataOfE` | 1 | 58 | exists_family_covolumeSq_le |
| `Data.Different` | 10 | 31 | exists_family_covolumeSq_le |
| `Curve.ConjugatesOfJets` | 2 | 25 | exists_family_covolumeSq_le |
| `Seesaw.NamesAtSplitLevel` | 2 | 16 | exists_family_covolumeSq_le |
| `Core.ModuleIndex` | 4 | 6 | exists_family_covolumeSq_le |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `IsGoodDatum.exists_move_markOperator` | Columns.LocalStatement:145 | thm | 35 | IsGoodDatum.mem_raises | For L listing distinct primes of Λ, some linear t commutes on the j-th data with G_f × K_0; for j < m, lifting by t·datum equals lifting after ∏_L Y_l, and Hecke translates off L raise as in `Data.IsGoodDatum.mem_raises`, with ∑_L(δ_p − A_l |
| `IsGoodDatum.gaugeLe_markOperator_pow` | Columns.LocalStatement:181 | thm | 14 | IsGoodDatum.mem_raises | For good Ψ, p prime to the modulus of ϑ, marked Λ, Y the product of the `Data.IsMarked.markOperator` l in a chosen order, and v an integral column, B_μ(Y^m v) has gauge at most p^c everywhere, c = ∑_{j<m} (#Λ·δ_p + `Data.liftLoss` Λ j). |
| `IsGoodDatum.gaugeLe_Bmu_of_isMarked` | Columns.LocalStatement:252 | thm | 9 | IsGoodDatum.mem_raises | For Ψ good, p prime to the twist, Λ full (`Data.IsFullMark`), Y the product of the `Data.IsMarked.markOperator` l, l ∈ Λ, and v an integral column, B_μ(Y^m v) has valuation at least gain(p) − 2·loss(p). |
| `IsGoodDatum.gaugeLe_collisionSum` | Columns.LocalStatement:262 | thm | 7 | IsGoodDatum.mem_raises | Let Ψ be good for ϑ, p < x₁ non-split and prime to the primes of ϑ. |
| `IsGoodDatum.gaugeLe_pow_jetCeil_smul` | Columns.LocalStatement:270 | thm | 7 | IsGoodDatum.mem_raises | Let Ψ be good for ϑ, p < x₁ non-split and prime to the primes of ϑ. |
| `exists_indexDvd_Bmu_divisible` | Columns.LocalStatement:280 | thm | 28 | IsGoodDatum.mem_raises | For an integer β < gain(p) − err(p) + 1 (err = `Data.allowedLoss`; gain omitted unless p < x₁ is non-split), some O_ι-module S of columns has index (`IndexDvd`) dividing p^l, l ≤ err(p)·dim, in the ι-integral columns, and v(B_μφ) ≥ β for ra |
| `exists_family_covolumeSq_le` | Endgame.LongForms:75 | thm | 18 | IsGoodDatum.mem_raises | There are n ≥ (1 − 4/b²)D independent rows, D = dim(rows), of index at most 5D log(1 + b²) fa log³ b, whose untwisted lifts have squared covolume at most exp(n(h_main − m·rem + fa log⁴ b)) at all σ ∈ Aut ℂ. |
| `short_forms` | Endgame.ShortAndEnough:134 | thm | 35 | IsGoodDatum.mem_raises | Short forms: for some rational q > 0 and B_s = q·`Data.projectedPoincare` s, (a) the φ in `Data.integralRamified` with ‖Θ₁B_sφ‖²_σ ≤ exp(h_main − m·rem + 𝓑 log b) for all s, σ span the ramified columns; (b) for t ⊆ 𝖦, every finite family in |

