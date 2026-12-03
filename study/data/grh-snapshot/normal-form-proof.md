## grh-snapshot：一変数の正規形（命題 6）

根 `ThetaFunction.CMLattice.exponentAtRoot_spec`（AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:823）。閉包：New の宣言 1（定理 1、行数の合計 47）、Lib の宣言 843、New のモジュール：`AutomorphicTheory.ThetaFunction.CurveTheta.Exponent`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["Exponent：Step 4: the unit"]
    d0[["ThetaFunction.CMLattice.exponentAtRoot_spec"]]
  end
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。15 行未満の定理（合わせて 0 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `ThetaFunction.CMLattice.exponentAtRoot_spec` | AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:823 | thm | 47 | At the scale root `ϖ`, the rescaled theta series is `W * exp(c_ϖ Ξ)`, with `W` and `Ξ` integral and `c_ϖ = ϖ ^ (p + 1) / p`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 40。フォルダごと：`AutomorphicTheory.ThetaFunction.CurveTheta`（16）、`AutomorphicTheory.ThetaFunction.CM`（12）、`NumberTheory.NumberFields.General`（7）、`AutomorphicTheory.ThetaFunction.NumberTheory`（3）、`Foundations.PowerSeries.General`（2）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `ThetaFunction.two_mul_integralHalfOfOddPrime` | AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:794 | 1 |
| `ThetaFunction.partnerExponents_of_inert` | AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeNotation:213 | 1 |
| `ThetaFunction.chiK_eq_zero_of_ramified` | AutomorphicTheory.ThetaFunction.NumberTheory.Field.QuadraticPrimeValuations:119 | 1 |
| `ThetaFunction.leastCongruentDegree_pos` | AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:62 | 1 |
| `ThetaFunction.ramifiedFormalSeries_coeff_two` | AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:748 | 1 |
| `ThetaFunction.ne_two_of_chiK_ne_one` | AutomorphicTheory.ThetaFunction.NumberTheory.Field.QuadraticPrimeValuations:25 | 1 |
| `ThetaFunction.CMLattice.ramifiedExponentTsum_spec` | AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:759 | 1 |
| `ThetaFunction.ne_zero_of_norm_eq_rpow` | AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:94 | 1 |
| `ThetaFunction.CMLattice.scaledFormalSeries_spec` | AutomorphicTheory.ThetaFunction.CM.FormalGroup.FormalParameter:351 | 1 |
| `ThetaFunction.CMLattice.coeff_exponentSeries_eq_zero_of_lt` | AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:459 | 1 |
| `ThetaFunction.CMLattice.integralThetaFactor_spec` | AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:234 | 1 |
| `ThetaFunction.CMLattice.inertExponentTsum_spec` | AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:700 | 1 |
| `ThetaFunction.ramified_or_inert` | AutomorphicTheory.ThetaFunction.NumberTheory.Field.QuadraticPrimeValuations:123 | 1 |
| `ThetaFunction.coeff_seriesToCp` | AutomorphicTheory.ThetaFunction.CM.Integrality.IntegralParameter:70 | 1 |

