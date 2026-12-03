## grh-snapshot：辞書（標準データのテータ級数 = θ の積 × 整な級数）

根 `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`（AutomorphicTheory.ThetaFunction.JetNormalForm:23）。閉包：New の宣言 1（定理 1、行数の合計 76）、Lib の宣言 3025、New のモジュール：`AutomorphicTheory.ThetaFunction.JetNormalForm`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["JetNormalForm：準備"]
    d0[["exists_jetSeries_map_eq_thetaProd_pow_mul"]]
  end
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。25 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 0 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `exists_jetSeries_map_eq_thetaProd_pow_mul` | AutomorphicTheory.ThetaFunction.JetNormalForm:23 | thm | 76 | Let `f` be standard data of level `δ ≠ 0` on a standard space `V`, that is, an integral combination of images of the integral vacuum under the finite Heisenberg operators of points that `δ` makes integral above `p`, and let `N = δ δ̄`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 82。フォルダごと：`AutomorphicTheory.ThetaFunction.Bridge`（25）、`NumberTheory.CyclotomicTower.Setting`（10）、`AutomorphicTheory.ThetaFunction.Weil`（9）、`AutomorphicTheory.Weil.Construction`（8）、`NumberTheory.NumberFields.General`（8）、`AutomorphicTheory.ThetaFunction.SpaceTheta`（4）、`AutomorphicTheory.ThetaFunction.NumberTheory`（3）、`AutomorphicTheory.ThetaFunction.ThetaProducts`（3）、`NumberTheory.NumberFields.Adelic`（2）、`AutomorphicTheory.ThetaFunction.CMConstants`（2）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `exists_isRepresentativeSystem_star_smul` | AutomorphicTheory.ThetaFunction.Weil.ThetaExpansions.FourierInversion:246 | 1 |
| `IsVacuumExpansion.nsmul_mem_stdLattice` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:367 | 1 |
| `IsTightFrame.finiteImage_mem` | AutomorphicTheory.ThetaFunction.Weil.Construction.TightFrames:35 | 1 |
| `squareFrameVector_spec` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:272 | 1 |
| `mul_neg_sum_mul_conj_mem_cmCurve_lattice` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:291 | 1 |
| `IsVacuumExpansion.mem_finitePart` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:365 | 1 |
| `IsTightFrame.isResolution` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:84 | 1 |
| `exists_rho_finiteImage_family_eq_and_mem_integralAfter` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:195 | 1 |
| `IsVacuumExpansion.isTightFrame` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:363 | 1 |
| `rationalTranslationDenominator_spec` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:229 | 1 |
| `mem_formsWithIntegralJetQuotient_of_jetSeries_eq_prod` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:544 | 1 |
| `isVacuumExpansion_of_fourierRepresentatives` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:453 | 1 |
| `Space.entireTheta_vacElem_ne_zero` | AutomorphicTheory.ThetaFunction.Weil.ThetaExpansions.ThetaDictionary:391 | 1 |
| `exists_isRepresentativeSystem_inv_smul` | AutomorphicTheory.ThetaFunction.Weil.ThetaExpansions.FourierInversion:237 | 1 |
| `mem_integralAfter_of_nsmul_mem` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:157 | 1 |

