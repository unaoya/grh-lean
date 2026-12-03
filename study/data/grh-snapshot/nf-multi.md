## grh-snapshot：一変数から多変数へ（定理 5）

根 `CyclotomicTower.Parameters.hasNormalForm_atRoot`（AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm:382）。閉包：New の宣言 1（定理 1、行数の合計 44）、Lib の宣言 1052、New のモジュール：`AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。箱として扱い中に入らない宣言：`ThetaFunction.CMLattice.exponentAtRoot_spec`。）

```mermaid
flowchart TD
  subgraph s0["NormalForm：The normal form of products of theta functions"]
    d0[["CyclotomicTower.Parameters.hasNormalForm_atRoot"]]
  end
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根、丸は箱。15 行未満の定理（合わせて 0 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `CyclotomicTower.Parameters.hasNormalForm_atRoot` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm:382 | thm | 44 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be  |

Lib の入り口：New の宣言が直接使う Lib の宣言 48。フォルダごと：`AutomorphicTheory.ThetaFunction.CM`（11）、`AutomorphicTheory.ThetaFunction.ThetaProducts`（9）、`NumberTheory.CyclotomicTower.Setting`（8）、`NumberTheory.NumberFields.General`（6）、`AutomorphicTheory.ThetaFunction.CurveTheta`（4）、`AutomorphicTheory.ThetaFunction.General`（4）、`Foundations.PowerSeries.General`（4）、`NumberTheory.CyclotomicTower.NumberTheory`（1）、`AutomorphicTheory.ThetaFunction.CMConstants`（1）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `CyclotomicTower.Parameters.norm_pow_succ_div_mul_piPrimeInt` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm:83 | 1 |
| `FormalSeries.constantCoeff_linearSeries` | Foundations.PowerSeries.General.Algebra.IntegralPowerSeries:104 | 1 |
| `ThetaFunction.CMLattice.rescale_thetaProd_eq_mul_expSubst` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm:344 | 1 |
| `ThetaFunction.piPrimeInt_dvd_natCast` | AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeNotation:350 | 1 |
| `ThetaFunction.CMLattice.exponentAtRoot_spec` | AutomorphicTheory.ThetaFunction.CurveTheta.Exponent:823 | 1 |
| `ThetaFunction.CMLattice.scaledFormalSeries_spec` | AutomorphicTheory.ThetaFunction.CM.FormalGroup.FormalParameter:351 | 1 |
| `CyclotomicTower.Parameters.norm_daggerForms_le_one` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm:195 | 1 |
| `ThetaFunction.dvd_sum_subst_sub_couplingSum` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm:260 | 1 |
| `ThetaFunction.HasNormalForm.of_dvd_sub` | AutomorphicTheory.ThetaFunction.General.CouplingNormalForm:164 | 1 |
| `ThetaFunction.CMLattice.rescale_mem_range_of_mem_multiSeriesRing` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm:317 | 1 |
| `CyclotomicTower.Parameters.piPrimeInt_dvd_sum_linearSeries_sub_coupling` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm:204 | 1 |

