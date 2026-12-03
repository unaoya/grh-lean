## grh-snapshot：一変数 `New.CMLattice.exponentAtRoot_spec` から多変数 `New.Parameters.hasNormalForm_atRoot` へ

この段の New の宣言 1（一変数の正規形は除く）。モジュールごと：

| モジュール | 宣言 | 行数 |
|---|---:|---:|
| `AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm` | 1 | 44 |

この段の閉包の Lib の宣言 1052、そのうち一変数の正規形の閉包に無いもの **242**。フォルダごと：`NumberTheory.NumberFields.ClassField`（50）、`NumberTheory.CyclotomicTower.Setting`（43）、`NumberTheory.NumberFields.Adelic`（31）、`AutomorphicTheory.ThetaFunction.ThetaProducts`（25）、`NumberTheory.CyclotomicTower.NumberTheory`（25）、`Foundations.PowerSeries.General`（21）、`NumberTheory.NumberFields.General`（18）、`AutomorphicTheory.ThetaFunction.General`（18）、`AutomorphicTheory.ThetaFunction.CM`（8）、`AutomorphicTheory.ThetaFunction.CurveTheta`（1）

この段の New の宣言が直接使う、新しい Lib の定理（届く新しい宣言の多い順）：

| Lib の定理 | モジュール | 届く新しい宣言 | 使う New の宣言 |
|---|---:|---:|---:|
| `Parameters.piPrimeInt_dvd_sum_linearSeries_sub_coupling` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm | 192 | `Parameters.hasNormalForm_atRoot` |
| `Parameters.norm_daggerForms_le_one` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm | 69 | `Parameters.hasNormalForm_atRoot` |
| `CMLattice.rescale_mem_range_of_mem_multiSeriesRing` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm | 19 | `Parameters.hasNormalForm_atRoot` |
| `CMLattice.rescale_thetaProd_eq_mul_expSubst` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm | 19 | `Parameters.hasNormalForm_atRoot` |
| `dvd_sum_subst_sub_couplingSum` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm | 14 | `Parameters.hasNormalForm_atRoot` |
| `HasNormalForm.of_dvd_sub` | AutomorphicTheory.ThetaFunction.General.CouplingNormalForm | 13 | `Parameters.hasNormalForm_atRoot` |
| `Parameters.norm_pow_succ_div_mul_piPrimeInt` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm | 12 | `Parameters.hasNormalForm_atRoot` |
| `Parameters.instNumberFieldE` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower | 9 | `Parameters.hasNormalForm_atRoot` |
| `Parameters.instPrimeSevenModEight` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower | 6 | `Parameters.hasNormalForm_atRoot` |
| `constantCoeff_linearSeries` | Foundations.PowerSeries.General.Algebra.IntegralPowerSeries | 2 | `Parameters.hasNormalForm_atRoot` |

大きいもの（届く新しい宣言が 100 以上）に根から届く道：

- `Parameters.hasNormalForm_atRoot` → `Parameters.piPrimeInt_dvd_sum_linearSeries_sub_coupling`

