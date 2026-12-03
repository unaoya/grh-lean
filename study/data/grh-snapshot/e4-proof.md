## grh-snapshot：④ の証明（New の部分）

根 `New.Data.sharpnessVacuumScale_spec`（New.JetEstimates.Sharpness.AdmissibleData:342）。閉包：New の宣言 202（定理 148、行数の合計 1372）、Lib の宣言 3851、New のモジュール：`JetEstimates.Sharpness.AdmissibleData`、`JetEstimates.Sharpness.LevelFrame`、`NumberTheory.Levels.LevelM.ChosenPlaces`、`NumberTheory.PrimeSums.LocalPrimeSums`、`NumberTheory.PrimeSums.NearPairs`、`Setting.Data`、`Setting.Sizes.Field`、`Setting.Sizes.Magnitudes`、`Setting.Sizes.ScaleAndTowerBounds`、`Setting.Sizes.Weights`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["AdmissibleData：準備"]
    d0["Data.powerDegree_add_partnerDegree_le_of_isNearPair"]
    d1["Data.sharpnessVacuumConjugateBound_le"]
    d2[["Data.sharpnessVacuumScale_spec"]]
    d3["Data.sharpnessVacuumScale_spec_of_degreeConditions"]
    d5["_private.New.JetEstimates.Sharpness.AdmissibleData.0.New.Data.fitsSmallPrimeCouplings"]
  end
  subgraph s1["Field：Bounds for the different and the root discriminant at infinity"]
    d4["differentCyclotomicFactor_spec"]
  end
  d2 --> d1
  d2 --> d3
  d3 --> d4
  d3 --> d5
  d5 --> d0
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。30 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 196 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `Data.powerDegree_add_partnerDegree_le_of_isNearPair` | JetEstimates.Sharpness.AdmissibleData:88 | thm | 38 | Let `p ≤ k = D.k` be a prime that does not split in `ℚ(√-d)` and `l` a degree satisfying the local sharpness conditions at the weights `κ(τ) = D.weight τ`. |
| `_private.New.JetEstimates.Sharpness.AdmissibleData.0.New.Data.fitsSmallPrimeCouplings` | JetEstimates.Sharpness.AdmissibleData:127 | thm | 65 |  |
| `Data.sharpnessVacuumConjugateBound_le` | JetEstimates.Sharpness.AdmissibleData:267 | thm | 36 | When each degree is at most `2 * D.b`, the conjugate bound is at most `exp (D.f * D.m / D.k * D.b)`. |
| `Data.sharpnessVacuumScale_spec_of_degreeConditions` | JetEstimates.Sharpness.AdmissibleData:304 | thm | 37 | The local degree conditions give a nonzero scale `t` with conjugates bounded by `sharpnessVacuumConjugateBound`. |
| `Data.sharpnessVacuumScale_spec` | JetEstimates.Sharpness.AdmissibleData:342 | thm | 29 | Sharpness. |
| `differentCyclotomicFactor_spec` | Setting.Sizes.Field:25 | thm | 34 | For the norm `A = differentCyclotomicFactor v` of the derivative of the fixed cyclotomic polynomial, `A > 0`, `｜log A｜ ≤ P.constantBound` and `｜P.deltaE s｜_v = A * towerDeg s * √d`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 142。フォルダごと：`NumberTheory.CyclotomicTower.Setting`（32）、`NumberTheory.NumberFields.General`（19）、`AutomorphicTheory.ThetaFunction.NumberTheory`（19）、`AutomorphicTheory.ThetaFunction.JetEstimates`（12）、`NumberTheory.CyclotomicTower.NumberTheory`（10）、`AutomorphicTheory.ThetaFunction.CM`（9）、`NumberTheory.NumberFields.Adelic`（8）、`AutomorphicTheory.Weil.Construction`（6）、`AutomorphicTheory.ThetaFunction.LeastValuation`（6）、`AutomorphicTheory.Weil.DualPair`（4）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `infinitePlace_apply_deltaE` | NumberTheory.CyclotomicTower.NumberTheory.Field.CyclotomicDifferent:391 | 2 |
| `unitLinearVector_spec` | AutomorphicTheory.ThetaFunction.TightFrames.UnitLinearForm:21 | 2 |
| `pairedOrbitLength_spec` | AutomorphicTheory.ThetaFunction.NumberTheory.Field.CyclotomicFrames:626 | 2 |
| `chiK_eq_one_of_dvd` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower:109 | 2 |
| `isPrimitiveRoot_zeta` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldsAndPlaces:178 | 1 |
| `expand_towerDeg_cyclotomic` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldsAndPlaces:152 | 1 |
| `relDifferentGen_ne_zero` | NumberTheory.CyclotomicTower.NumberTheory.Field.CyclotomicDifferent:228 | 1 |
| `Data.ne_d_of_placeClass_eq` | NumberTheory.CyclotomicTower.NumberTheory.Places.PlaceClasses:17 | 1 |
| `powerDegree_apply_of_notMem` | AutomorphicTheory.ThetaFunction.LeastValuation.Couplings:78 | 1 |
| `partnerDegree_apply` | AutomorphicTheory.ThetaFunction.LeastValuation.Couplings:82 | 1 |
| `powerDegree_apply_of_mem` | AutomorphicTheory.ThetaFunction.LeastValuation.Couplings:74 | 1 |
| `sixty_four_lt_d` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower:103 | 1 |
| `sharpnessVacuumScale_spec_of_tightFrame` | AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.BoundAttained:37 | 1 |
| `modDatum_vacVector` | AutomorphicTheory.Weil.DualPair.LevelModulus:238 | 1 |
| `q₁_mul_d_dvd_q₂` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower:148 | 1 |

