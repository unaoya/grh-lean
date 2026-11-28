## grh-compact：一変数の正規形（compact の対応する補題）

根 `CMLattice.exists_formal_parameter`（New.Curve.FormalParameter:125）。閉包：New の宣言 4（定理 4、行数の合計 167）、Lib の宣言 339、New のモジュール：`Curve.FormalParameter`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["FormalParameter：準備"]
    d0[["exists_formal_parameter"]]
    d1["coeff_subst_tangent"]
    d2["exists_norm_eq_inv_pow_bounds"]
    d3["norm_coeff_le_of_deriv"]
  end
  d0 --> d1
  d0 --> d3
  d3 --> d2
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `exists_norm_eq_inv_pow_bounds` | Curve.FormalParameter:59 | thm | 8 |  |
| `norm_coeff_le_of_deriv` | Curve.FormalParameter:68 | thm | 28 | Let p ≥ 13, q = p^e = Q + 1, e ∈ {1, 2}, ｜ϖ^Q｜² = p^{−e}, m′ = nZ′ with n′, Z′ integral, n(0) = 0, m = O(X³), Z (beyond its constant) in degrees ≡ 1 mod Q, Z_q = −ϖ^{−Q}. |
| `coeff_subst_tangent` | Curve.FormalParameter:117 | thm | 7 | First-order Taylor formula for a substitution tangent to the identity: if Z ≡ X modulo X^{m+1}, then g(Z) ≡ g + g′(0)(Z − X) modulo X^{m+2}. |
| `exists_formal_parameter` | Curve.FormalParameter:125 | thm | 124 | Let p ≥ 13 if (p/d) ≠ 1. |

Lib の入り口：New の宣言が直接使う Lib の宣言 70。フォルダごと：`Lib.CM.LocalHeight`（26）、`Lib.CM.Sigma`（18）、`Lib.General.Algebra`（10）、`Lib.General.NumberTheory`（9）、`Lib.CM.KroneckerLimit`（5）、`Lib.CM.FormalGroup`（2）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `constantCoeff_subst_eq` | Lib.CM.LocalHeight.IntegralParameter:233 | 2 |
| `mem_range_seriesToCp` | Lib.General.Algebra.JetChainRule:14 | 2 |
| `norm_p_eq_inv` | Lib.General.Algebra.AdicRingHomExt:98 | 2 |
| `translatedWpDeriv_zero` | Lib.CM.Sigma.CurveTheta:125 | 1 |
| `rescale_translate_eq_theta_pow_mul` | Lib.CM.LocalHeight.IsogenyIntegrality:135 | 1 |
| `QuadField.chiK_two` | Lib.General.NumberTheory.QuadFieldSplitting:40 | 1 |
| `IsSeriesGenerator.exists_subst_inverse` | Lib.CM.LocalHeight.IntegralParameter:253 | 1 |
| `chiK_cases` | Lib.General.NumberTheory.QuadFieldSplitting:69 | 1 |
| `exists_unit_coeff_degree_le` | Lib.CM.FormalGroup.FormalHeight:167 | 1 |
| `IsSeriesGenerator.rescale_mem` | Lib.CM.LocalHeight.IntegralParameter:276 | 1 |
| `one_le_norm_coeff_translatedWp_nonsplit` | Lib.CM.FormalGroup.FormalHeight:130 | 1 |
| `constantCoeff_rescale` | Lib.CM.LocalHeight.IntegralParameter:228 | 1 |
| `coeff_one_subst` | Lib.CM.LocalHeight.IntegralParameter:241 | 1 |
| `norm_p_lt_one` | Lib.General.Algebra.AdicRingHomExt:100 | 1 |
| `congruencePart_eq_sum` | Lib.CM.LocalHeight.IsogenyIntegrality:125 | 1 |

