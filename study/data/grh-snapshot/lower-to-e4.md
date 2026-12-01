## grh-snapshot：下界 C から ④（鋭さ）へ

根（上界の不等式）：`integral_forms_long`。目標（箱）：`sharpnessVacuumScale_spec`（Derivatives.Sharpness.BoundAttained:439）。

根の閉包（New の中の辺、目標は箱）：New の宣言 8408。そのうち**橋**（根から目標への道の上）6（行数 431）。目標に届く根：`integral_forms_long`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["Determinant.Twist"]
    b0["exists_hasSmallRatios_heightLe_liftDeterminant_div"]
    b5[["integral_forms_long"]]
  end
  subgraph s1["OneLift.ComparisonHeights"]
    b4["heightLe_liftDeterminant_ratio"]
  end
  subgraph s2["OneLift.HeckeValues"]
    b1["exists_isTestForm_le_norm_inner_normalizedPairLift"]
    b2["heightLe_inv_heckeValueProd_div"]
    b3["heightLe_inv_ratio"]
  end
  subgraph tg["目標"]
    b6(["sharpnessVacuumScale_spec"])
  end
  b0 --> b4
  b1 --> b6
  b2 --> b3
  b3 --> b1
  b4 --> b2
  b5 --> b0
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `OneLift.ComparisonHeights` | 10 | 5180 | integral_forms_long |
| `Congruences.FitTwistsExist` | 1 | 3432 | integral_forms_long |
| `Determinant.Twist` | 27 | 2730 | integral_forms_long |
| `OneLift.HeckeValues` | 35 | 1215 | integral_forms_long |
| `OneLift.TwistRatios` | 7 | 744 | integral_forms_long |
| `Determinant.Chain` | 2 | 642 | integral_forms_long |
| `UpperBound.Objects` | 15 | 432 | integral_forms_long |
| `Determinant.Multiplicities` | 1 | 405 | integral_forms_long |
| `Foundation.Objects` | 25 | 291 | integral_forms_long |
| `OneLift.ComparisonOperator` | 1 | 290 | integral_forms_long |
| `Foundation.Fields` | 36 | 226 | integral_forms_long |
| `Determinant.AuxiliaryForms` | 1 | 207 | integral_forms_long |
| `Derivatives.Sharpness` | 4 | 185 | integral_forms_long |
| `Derivatives.Vacuum` | 4 | 162 | integral_forms_long |
| `OneLift.ExchangeData` | 2 | 146 | integral_forms_long |
| `Reduction.Data` | 59 | 141 | integral_forms_long |
| `UpperBound.Size` | 3 | 127 | integral_forms_long |
| `Reduction.Lattices` | 16 | 55 | integral_forms_long |
| `OneLift.TestedForms` | 1 | 42 | integral_forms_long |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `exists_hasSmallRatios_heightLe_liftDeterminant_div` | Determinant.Twist.LongForms:140 | thm | 16 | sharpnessVacuumScale_spec | **Single lifts at good twists.** There is a family of `m`-fold twists `ξ_ι = θ ι`, one for each prime `l` and `ι : ℂ ≃ ℚ̄_l`, with small ratios such that for `1 ≤ j ≤ m` the family `Z_j(1) / Z_j(ξ_ι ^ j)` has height at most `d (f a log⁴ b / |
| `integral_forms_long` | Determinant.Twist.LongForms:212 | thm | 41 | sharpnessVacuumScale_spec | **Theorem C: integral forms are long.** Let `y_1, …, y_n` be independent target forms with `n ≥ (1 - 4 / b²) d`. |
| `heightLe_liftDeterminant_ratio` | OneLift.ComparisonHeights.LiftVolumeHeight:766 | thm | 56 | sharpnessVacuumScale_spec | The cost of one lift: for a family of twists `ξ_ι = θ ι` as in `IsRegularFamily`, the ratio `Z_j (1) / Z_j (ξ_ι ^ j)` has height at most `d k (log b · denominatorBudget - directionAmount)`. |
| `exists_isTestForm_le_norm_inner_normalizedPairLift` | OneLift.HeckeValues.TwistedValueHeights:735 | thm | 164 | sharpnessVacuumScale_spec | A form with small pairing. |
| `heightLe_inv_ratio` | OneLift.HeckeValues.TwistedValueHeights:900 | thm | 117 | sharpnessVacuumScale_spec | Let `θ ι` be `m`-fold twists (characters of weight zero whose first `m` powers are ramified at every place of the modulus), one for each prime `l` and isomorphism `ι : ℂ ≃ ℚ̄_l`. |
| `heightLe_inv_heckeValueProd_div` | OneLift.HeckeValues.TwistedValueHeights:1136 | thm | 37 | sharpnessVacuumScale_spec | Let `θ ι` be `m`-fold twists, one for each prime `l` and isomorphism `ι : ℂ ≃ ℚ̄_l`. |

