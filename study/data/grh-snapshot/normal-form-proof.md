## grh-snapshot：一変数の正規形（命題 6）

根 `New.CMLattice.exponentAtRoot_spec`（AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:821）。閉包：New の宣言 1（定理 1、行数の合計 47）、Lib の宣言 843、New のモジュール：`AutomorphicTheory.ThetaFunction.CurveTheta.Exponent`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["Exponent：Step 4: the unit"]
    d0[["exponentAtRoot_spec"]]
  end
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。15 行未満の定理（合わせて 0 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `exponentAtRoot_spec` | AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:821 | thm | 47 | At the scale root `ϖ`, the rescaled theta series is `W * exp(c_ϖ Ξ)`, with `W` and `Ξ` integral and `c_ϖ = ϖ ^ (p + 1) / p`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 40。フォルダごと：`AutomorphicTheory.ThetaFunction.CurveTheta`（16）、`AutomorphicTheory.ThetaFunction.CM`（12）、`NumberTheory.NumberFields.General`（7）、`AutomorphicTheory.ThetaFunction.NumberTheory`（3）、`Foundations.PowerSeries.General`（2）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `chiK_eq_zero_of_ramified` | AutomorphicTheory.ThetaFunction.NumberTheory.Field.QuadraticPrimeValuations:117 | 1 |
| `ne_two_of_chiK_ne_one` | AutomorphicTheory.ThetaFunction.NumberTheory.Field.QuadraticPrimeValuations:23 | 1 |
| `ramifiedFormalSeries_coeff_two` | AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:746 | 1 |
| `scaledFormalSeries_spec` | AutomorphicTheory.ThetaFunction.CM.FormalGroup.FormalParameter:349 | 1 |
| `two_mul_integralHalfOfOddPrime` | AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:792 | 1 |
| `ne_zero_of_norm_eq_rpow` | AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:92 | 1 |
| `inertExponentTsum_spec` | AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:698 | 1 |
| `ramified_or_inert` | AutomorphicTheory.ThetaFunction.NumberTheory.Field.QuadraticPrimeValuations:121 | 1 |
| `integralThetaFactor_spec` | AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:232 | 1 |
| `partnerExponents_of_inert` | AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeNotation:208 | 1 |
| `ramifiedExponentTsum_spec` | AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:757 | 1 |
| `leastCongruentDegree_pos` | AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:60 | 1 |
| `coeff_exponentSeries_eq_zero_of_lt` | AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:457 | 1 |
| `coeff_seriesToCp` | AutomorphicTheory.ThetaFunction.CM.Integrality.IntegralParameter:68 | 1 |

