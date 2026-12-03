## grh-snapshot：④ の証明（New の部分）

根 `New.Data.sharpnessVacuumScale_spec`（New.JetEstimates.Sharpness.AdmissibleData:344）。閉包：New の宣言 202（定理 148、行数の合計 1372）、Lib の宣言 3851、New のモジュール：`JetEstimates.Sharpness.AdmissibleData`、`JetEstimates.Sharpness.LevelFrame`、`NumberTheory.Levels.LevelM.ChosenPlaces`、`NumberTheory.PrimeSums.LocalPrimeSums`、`NumberTheory.PrimeSums.NearPairs`、`Setting.Data`、`Setting.Sizes.Field`、`Setting.Sizes.Magnitudes`、`Setting.Sizes.ScaleAndTowerBounds`、`Setting.Sizes.Weights`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["AdmissibleData：準備"]
    d1["Data.powerDegree_add_partnerDegree_le_of_isNearPair"]
    d2["Data.sharpnessVacuumConjugateBound_le"]
    d3[["Data.sharpnessVacuumScale_spec"]]
    d4["Data.sharpnessVacuumScale_spec_of_degreeConditions"]
    d5["_private.New.JetEstimates.Sharpness.AdmissibleData.0.New.Data.fitsSmallPrimeCouplings"]
  end
  subgraph s1["Field：Bounds for the different and the root discriminant at infinity"]
    d0["CyclotomicTower.Parameters.differentCyclotomicFactor_spec"]
  end
  d3 --> d2
  d3 --> d4
  d4 --> d0
  d4 --> d5
  d5 --> d1
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。30 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 196 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `Data.powerDegree_add_partnerDegree_le_of_isNearPair` | JetEstimates.Sharpness.AdmissibleData:90 | thm | 38 | Let `p ≤ k = D.k` be a prime that does not split in `ℚ(√-d)` and `l` a degree satisfying the local sharpness conditions at the weights `κ(τ) = D.weight τ`. |
| `_private.New.JetEstimates.Sharpness.AdmissibleData.0.New.Data.fitsSmallPrimeCouplings` | JetEstimates.Sharpness.AdmissibleData:129 | thm | 65 |  |
| `Data.sharpnessVacuumConjugateBound_le` | JetEstimates.Sharpness.AdmissibleData:269 | thm | 36 | When each degree is at most `2 * D.b`, the conjugate bound is at most `exp (D.f * D.m / D.k * D.b)`. |
| `Data.sharpnessVacuumScale_spec_of_degreeConditions` | JetEstimates.Sharpness.AdmissibleData:306 | thm | 37 | The local degree conditions give a nonzero scale `t` with conjugates bounded by `sharpnessVacuumConjugateBound`. |
| `Data.sharpnessVacuumScale_spec` | JetEstimates.Sharpness.AdmissibleData:344 | thm | 29 | Sharpness. |
| `CyclotomicTower.Parameters.differentCyclotomicFactor_spec` | Setting.Sizes.Field:30 | thm | 34 | For the norm `A = differentCyclotomicFactor v` of the derivative of the fixed cyclotomic polynomial, `A > 0`, `｜log A｜ ≤ P.constantBound` and `｜P.deltaE s｜_v = A * towerDeg s * √d`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 142。フォルダごと：`NumberTheory.CyclotomicTower.Setting`（32）、`NumberTheory.NumberFields.General`（19）、`AutomorphicTheory.ThetaFunction.NumberTheory`（19）、`AutomorphicTheory.ThetaFunction.JetEstimates`（12）、`NumberTheory.CyclotomicTower.NumberTheory`（10）、`AutomorphicTheory.ThetaFunction.CM`（9）、`NumberTheory.NumberFields.Adelic`（8）、`AutomorphicTheory.ThetaFunction.LeastValuation`（6）、`AutomorphicTheory.Weil.Construction`（6）、`AutomorphicTheory.Weil.DualPair`（4）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `CyclotomicTower.Parameters.pairedOrbitLength_spec` | AutomorphicTheory.ThetaFunction.NumberTheory.Field.CyclotomicFrames:638 | 2 |
| `CyclotomicTower.Parameters.unitLinearVector_spec` | AutomorphicTheory.ThetaFunction.TightFrames.UnitLinearForm:26 | 2 |
| `CyclotomicTower.Parameters.chiK_eq_one_of_dvd` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower:111 | 2 |
| `CyclotomicTower.Parameters.infinitePlace_apply_deltaE` | NumberTheory.CyclotomicTower.NumberTheory.Field.CyclotomicDifferent:393 | 2 |
| `Data.ne_d_of_placeClass_eq` | NumberTheory.CyclotomicTower.NumberTheory.Places.PlaceClasses:22 | 1 |
| `ThetaFunction.powerDegree_apply_of_notMem` | AutomorphicTheory.ThetaFunction.LeastValuation.Couplings:80 | 1 |
| `ThetaFunction.partnerDegree_apply` | AutomorphicTheory.ThetaFunction.LeastValuation.Couplings:84 | 1 |
| `ThetaFunction.powerDegree_apply_of_mem` | AutomorphicTheory.ThetaFunction.LeastValuation.Couplings:76 | 1 |
| `CyclotomicTower.Parameters.sixty_four_lt_d` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower:105 | 1 |
| `Weil.modDatum_vacVector` | AutomorphicTheory.Weil.DualPair.LevelModulus:255 | 1 |
| `ThetaFunction.sharpnessVacuumScale_spec_of_tightFrame` | AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.BoundAttained:39 | 1 |
| `CyclotomicTower.Parameters.q₁_mul_d_dvd_q₂` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower:150 | 1 |
| `CyclotomicTower.Parameters.ceilLogQ₁_le` | AutomorphicTheory.ThetaFunction.NumberTheory.Field.CyclotomicFrames:814 | 1 |
| `CyclotomicTower.Parameters.frameCopies_spec` | AutomorphicTheory.ThetaFunction.NumberTheory.Field.CyclotomicFrames:706 | 1 |
| `CyclotomicTower.Parameters.numInfPlaces_E` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldsAndPlaces:160 | 1 |

