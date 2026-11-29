## grh-snapshot：下界 C から ④（鋭さ）へ

根（上界の不等式）：`integral_forms_long`。目標（箱）：`exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`（Derivatives.Sharpness.BoundAttained:375）。

根の閉包（New の中の辺、目標は箱）：New の宣言 7923。そのうち**橋**（根から目標への道の上）6（行数 427）。目標に届く根：`integral_forms_long`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["Determinant.Twist"]
    b0["exists_hasSmallRatios_heightLe_liftDeterminant_div"]
    b6[["integral_forms_long"]]
  end
  subgraph s1["OneLift"]
    b5["heightLe_liftDeterminant_ratio"]
  end
  subgraph s2["OneLift.HeckeValues"]
    b1["exists_isTestForm_le_norm_inner_trivialLift"]
    b3["heightLe_inv_heckeValueProd_div"]
    b4["heightLe_inv_ratio"]
  end
  subgraph tg["目標"]
    b2(["exists_rpow_neg_localPrimeSumTotal_le_norm_coeff"])
  end
  b0 --> b5
  b1 --> b2
  b3 --> b4
  b4 --> b1
  b5 --> b3
  b6 --> b0
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `OneLift.LiftVolumeHeight` | 10 | 4878 | integral_forms_long |
| `Congruences.FitTwistsExist` | 1 | 3244 | integral_forms_long |
| `Determinant.Twist` | 28 | 2573 | integral_forms_long |
| `OneLift.HeckeValues` | 44 | 1321 | integral_forms_long |
| `Reduction.IntegralTargetForms` | 3 | 1096 | integral_forms_long |
| `Determinant.Chain` | 2 | 631 | integral_forms_long |
| `UpperBound.Objects` | 39 | 481 | integral_forms_long |
| `Spanning.Multiplicities` | 1 | 428 | integral_forms_long |
| `OneLift.ComparisonOperator` | 3 | 367 | integral_forms_long |
| `Reduction.Data` | 72 | 352 | integral_forms_long |
| `Congruences.GaloisRepresentations` | 1 | 334 | integral_forms_long |
| `UpperBound.Size` | 2 | 331 | integral_forms_long |
| `Determinant.AuxiliaryForms` | 1 | 327 | integral_forms_long |
| `Derivatives.Sharpness` | 3 | 326 | integral_forms_long |
| `Derivatives.Field` | 14 | 325 | integral_forms_long |
| `Reduction.PrimeSums` | 1 | 325 | integral_forms_long |
| `Derivatives.Vacuum` | 2 | 152 | integral_forms_long |
| `Reduction.Lattices` | 16 | 55 | integral_forms_long |
| `OneLift.TestedForms` | 1 | 42 | integral_forms_long |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `exists_hasSmallRatios_heightLe_liftDeterminant_div` | Determinant.Twist.LongForms:139 | thm | 16 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff | **Single lifts at good twists.** There is a family of `m`-fold twists `ξ_ι = θ ι`, one for each prime `l` and `ι : ℂ ≃ ℚ̄_l`, with small ratios such that for `1 ≤ j ≤ m` the family `Z_j(1) / Z_j(ξ_ι ^ j)` has height at most `d (f a log⁴ b / |
| `integral_forms_long` | Determinant.Twist.LongForms:211 | thm | 41 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff | **Theorem C: integral forms are long.** Let `y_1, …, y_n` be independent target forms with `n ≥ (1 - 4 / b²) d`. |
| `exists_isTestForm_le_norm_inner_trivialLift` | OneLift.HeckeValues.TwistedValueHeights:738 | thm | 161 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff | A form with small pairing. |
| `heightLe_inv_ratio` | OneLift.HeckeValues.TwistedValueHeights:900 | thm | 116 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff | Let `θ ι` be `m`-fold twists (characters of weight zero whose first `m` powers are ramified at every place of the modulus), one for each prime `l` and isomorphism `ι : ℂ ≃ ℚ̄_l`. |
| `heightLe_inv_heckeValueProd_div` | OneLift.HeckeValues.TwistedValueHeights:1136 | thm | 37 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff | Let `θ ι` be `m`-fold twists, one for each prime `l` and isomorphism `ι : ℂ ≃ ℚ̄_l`. |
| `heightLe_liftDeterminant_ratio` | OneLift.LiftVolumeHeight:746 | thm | 56 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff | The cost of one lift: for a family of twists `ξ_ι = θ ι` as in `IsRegularFamily`, the ratio `Z_j (1) / Z_j (ξ_ι ^ j)` has height at most `d k (log b · denominatorBudget - directionAmount)`. |

