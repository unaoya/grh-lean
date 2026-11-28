## grh-compact：下界 C から ④（鋭さ）へ

根（上界の不等式）：`integral_forms_long`。目標（箱）：`depth_indicator_jet`（Rows.GluedFormTheta:27）。

根の閉包（New の中の辺、目標は箱）：New の宣言 2584。そのうち**橋**（根から目標への道の上）5（行数 148）。目標に届く根：`integral_forms_long`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["Endgame"]
    b4["heightLe_volume_ratio_sq"]
    b5[["integral_forms_long"]]
  end
  subgraph s1["Rows"]
    b1["heightLe_inv_heckeValueProd_div"]
    b2["heightLe_inv_ratio"]
    b3["heightLe_liftVolume_ratio"]
  end
  subgraph tg["目標"]
    b0(["depth_indicator_jet"])
  end
  b1 --> b2
  b2 --> b0
  b3 --> b1
  b4 --> b3
  b5 --> b4
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `Rows.ComparisonForms` | 7 | 1955 | integral_forms_long |
| `Selmer.FitTwistsExist` | 1 | 1095 | integral_forms_long |
| `Endgame.LongForms` | 1 | 896 | integral_forms_long |
| `Rows.RowVolume` | 4 | 698 | integral_forms_long |
| `Trace.GoodFormTransfer` | 1 | 687 | integral_forms_long |
| `Rows.HeckeValueHeight` | 3 | 477 | integral_forms_long |
| `Rows.Separation` | 6 | 475 | integral_forms_long |
| `Exchange.TriangleLevelExponent` | 7 | 463 | integral_forms_long |
| `Rows.LiftVolumeHeight` | 5 | 434 | integral_forms_long |
| `Selmer.FitTwists` | 13 | 426 | integral_forms_long |
| `Exchange.CostOfSquares` | 1 | 425 | integral_forms_long |
| `Endgame.ShortAndEnough` | 2 | 396 | integral_forms_long |
| `Exchange.CharacterLiftNorm` | 1 | 395 | integral_forms_long |
| `Rows.MonomialCoefficientVector` | 1 | 378 | integral_forms_long |
| `Trace.GoodIdempotent` | 12 | 352 | integral_forms_long |
| `Exchange.AlgebraicPartDefs` | 16 | 300 | integral_forms_long |
| `Rows.LineCoordinates` | 11 | 290 | integral_forms_long |
| `Seesaw.IndexTypes` | 43 | 269 | integral_forms_long |
| `Seesaw.GradingsOfY` | 2 | 244 | integral_forms_long |
| `Data.ChosenPlaceLevels` | 5 | 215 | integral_forms_long |
| `Exchange.LValueRatio` | 7 | 202 | integral_forms_long |
| `Selmer.RankOneDenominator` | 1 | 177 | integral_forms_long |
| `Data.Magnitudes` | 34 | 167 | integral_forms_long |
| `Exchange.GridParameters` | 1 | 156 | integral_forms_long |
| `Columns.SizeEstimates` | 1 | 155 | integral_forms_long |
| `Data.Weights` | 3 | 155 | integral_forms_long |
| `Data.AdmissibleData` | 37 | 136 | integral_forms_long |
| `Curve.LiveSum` | 4 | 128 | integral_forms_long |
| `Exchange.GridModuli` | 1 | 106 | integral_forms_long |
| `Curve.IntegralVacuum` | 2 | 90 | integral_forms_long |
| `Curve.PeriodDefs` | 1 | 64 | integral_forms_long |
| `Data.WeilDataOfE` | 1 | 58 | integral_forms_long |
| `Rows.StackedDeterminants` | 12 | 25 | integral_forms_long |
| `Data.Different` | 10 | 23 | integral_forms_long |
| `Heights.Heights` | 7 | 9 | integral_forms_long |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `heightLe_volume_ratio_sq` | Endgame.LongForms:16 | thm | 17 | depth_indicator_jet | If the twists θ_ι satisfy `Data.IsFitFamily`, the family 𝔷(1)²/𝔷(θ_ι)² of squared ratios of volumes (`Data.𝔷`) has height (`HeightLe`) at most 2D(2fa log⁴ b − h_main), where D is the dimension of the rows and h_main = `Data.mainHeight`. |
| `integral_forms_long` | Endgame.LongForms:60 | thm | 12 | depth_indicator_jet | Integral forms are long: if n ≥ (1 − 4/b²)D independent rows, D = dim(rows), have index at most δ and their untwisted lifts have squared covolume ≤ e^V at all σ ∈ Aut ℂ, then D(h_main − 3fa log⁴ b) ≤ V + 2δ. |
| `heightLe_inv_ratio` | Rows.HeckeValueHeight:149 | thm | 68 | depth_indicator_jet | For m-fold twists θ(ι) satisfying `Data.IsFitFamily`, 1 ≤ j ≤ m and a pair p of rank one for j (`Data.Pair.IsRankOne`), the inverse L-value ratios 1/ρ_p(θ(ι)^j), ρ = `Data.Pair.ratio`, have height (`HeightLe`) at most 6B₀ − 𝖴, 𝖴 = `Data.dir |
| `heightLe_inv_heckeValueProd_div` | Rows.HeckeValueHeight:218 | thm | 20 | depth_indicator_jet | For m-fold twists θ(ι) satisfying `Data.IsFitFamily` and 1 ≤ j ≤ m, the numbers (Γ(θ(ι)^j)/Γ(1))⁻¹, Γ = `Data.heckeValueProd`, have height (`HeightLe`) at most 10m·x^999 + k(6B₀ − 𝖴), 𝖴 = `Data.dirCost`. |
| `heightLe_liftVolume_ratio` | Rows.LiftVolumeHeight:97 | thm | 31 | depth_indicator_jet | For m-fold twists θ(ι) satisfying `Data.IsFitFamily` and 1 ≤ j ≤ m, the volume ratios λ_j(1)/λ_j(θ(ι)^j) (`Data.liftVolume`) have height (`HeightLe`) at most d·k·(B₀·log b − 𝖴), with d the dimension of `Data.rows` and 𝖴 = `Data.dirCost` (si |

