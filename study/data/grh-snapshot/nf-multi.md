## grh-snapshot：一変数から多変数へ（定理 5）

根 `New.Parameters.hasNormalForm_atRoot`（AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm:374）。閉包：New の宣言 1（定理 1、行数の合計 44）、Lib の宣言 1052、New のモジュール：`AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。箱として扱い中に入らない宣言：`New.CMLattice.exponentAtRoot_spec`。）

```mermaid
flowchart TD
  subgraph s0["NormalForm：The normal form of products of theta functions"]
    d0[["hasNormalForm_atRoot"]]
  end
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根、丸は箱。15 行未満の定理（合わせて 0 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `hasNormalForm_atRoot` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm:374 | thm | 44 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be  |

Lib の入り口：New の宣言が直接使う Lib の宣言 48。フォルダごと：`AutomorphicTheory.ThetaFunction.CM`（11）、`AutomorphicTheory.ThetaFunction.ThetaProducts`（9）、`NumberTheory.CyclotomicTower.Setting`（8）、`NumberTheory.NumberFields.General`（6）、`AutomorphicTheory.ThetaFunction.CurveTheta`（4）、`AutomorphicTheory.ThetaFunction.General`（4）、`Foundations.PowerSeries.General`（4）、`NumberTheory.CyclotomicTower.NumberTheory`（1）、`AutomorphicTheory.ThetaFunction.CMConstants`（1）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `norm_daggerForms_le_one` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm:191 | 1 |
| `scaledFormalSeries_spec` | AutomorphicTheory.ThetaFunction.CM.FormalGroup.FormalParameter:349 | 1 |
| `piPrimeInt_dvd_sum_linearSeries_sub_coupling` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm:200 | 1 |
| `HasNormalForm.of_dvd_sub` | AutomorphicTheory.ThetaFunction.General.CouplingNormalForm:162 | 1 |
| `rescale_thetaProd_eq_mul_expSubst` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm:339 | 1 |
| `constantCoeff_linearSeries` | Foundations.PowerSeries.General.Algebra.IntegralPowerSeries:102 | 1 |
| `rescale_mem_range_of_mem_multiSeriesRing` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm:312 | 1 |
| `piPrimeInt_dvd_natCast` | AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeNotation:345 | 1 |
| `norm_pow_succ_div_mul_piPrimeInt` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm:79 | 1 |
| `dvd_sum_subst_sub_couplingSum` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm:255 | 1 |
| `exponentAtRoot_spec` | AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:821 | 1 |

