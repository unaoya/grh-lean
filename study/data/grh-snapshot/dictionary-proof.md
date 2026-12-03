## grh-snapshot：辞書（標準データのテータ級数 = θ の積 × 整な級数）

根 `CyclotomicTower.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`（AutomorphicTheory.ThetaFunction.JetNormalForm:28）。閉包：New の宣言 1（定理 1、行数の合計 76）、Lib の宣言 3025、New のモジュール：`AutomorphicTheory.ThetaFunction.JetNormalForm`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["JetNormalForm：準備"]
    d0[["CyclotomicTower.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul"]]
  end
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。25 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 0 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `CyclotomicTower.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` | AutomorphicTheory.ThetaFunction.JetNormalForm:28 | thm | 76 | Let `f` be standard data of level `δ ≠ 0` on a standard space `V`, that is, an integral combination of images of the integral vacuum under the finite Heisenberg operators of points that `δ` makes integral above `p`, and let `N = δ δ̄`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 82。フォルダごと：`AutomorphicTheory.ThetaFunction.Bridge`（25）、`NumberTheory.CyclotomicTower.Setting`（10）、`AutomorphicTheory.ThetaFunction.Weil`（9）、`NumberTheory.NumberFields.General`（8）、`AutomorphicTheory.Weil.Construction`（8）、`AutomorphicTheory.ThetaFunction.SpaceTheta`（4）、`AutomorphicTheory.ThetaFunction.NumberTheory`（3）、`AutomorphicTheory.ThetaFunction.ThetaProducts`（3）、`NumberTheory.NumberFields.Adelic`（2）、`Representations.UnitaryGroups.Adelic`（2）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `CyclotomicTower.Parameters.mul_neg_sum_mul_conj_mem_cmCurve_lattice` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:295 | 1 |
| `CyclotomicTower.Parameters.finHeisenbergOp_rho_eq_smul` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:342 | 1 |
| `CyclotomicTower.Parameters.isVacuumExpansion_of_fourierRepresentatives` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:457 | 1 |
| `ThetaFunction.exists_isRepresentativeSystem_star_smul` | AutomorphicTheory.ThetaFunction.Weil.ThetaExpansions.FourierInversion:251 | 1 |
| `CyclotomicTower.Parameters.IsVacuumExpansion.mem_finitePart` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:369 | 1 |
| `CyclotomicTower.Parameters.finiteImage_singleCoordDivVector_mem` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:174 | 1 |
| `CyclotomicTower.Parameters.IsVacuumExpansion.isTightFrame` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:367 | 1 |
| `CyclotomicTower.Parameters.exists_rho_finiteImage_family_eq_and_mem_integralAfter` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:199 | 1 |
| `CyclotomicTower.Parameters.squareFrameVector_spec` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:276 | 1 |
| `CyclotomicTower.Parameters.ne_zero_of_prime_coprime` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:155 | 1 |
| `CyclotomicTower.Parameters.IsVacuumExpansion.intVacuum_eq_sum` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:373 | 1 |
| `ThetaFunction.IsTightFrame.finiteImage_mem` | AutomorphicTheory.ThetaFunction.Weil.Construction.TightFrames:37 | 1 |
| `CyclotomicTower.Parameters.mem_formsWithIntegralJetQuotient_of_jetSeries_eq_prod` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:548 | 1 |
| `ThetaFunction.exists_isRepresentativeSystem_inv_smul` | AutomorphicTheory.ThetaFunction.Weil.ThetaExpansions.FourierInversion:242 | 1 |
| `CyclotomicTower.Parameters.mem_integralAfter_of_nsmul_mem` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:161 | 1 |

