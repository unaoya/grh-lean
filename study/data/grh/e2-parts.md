## grh：② 大きさ＝L 値の部品

根 `CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize`（OneLift.HeckeValues.AlgebraicPartSize:330、54 行）。Size of the conjugates of `‖φ‖²`, where `φ = trivialLift H .one` is the normalised theta lift to the definite `U(n)` of the character `ν` of a pair `p = (ν, z)`, without twist.

閉包：New の宣言 448（行数 4890）、Lib の宣言 5108。

### 根が直接使う部品

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `exists_log_norm_inner_trivialLift_eq` | OneLift.HeckeValues.AlgebraicPartSize:279 | 50 | 300 | 3355 | 4910 | 95 | 1797 | `Lib.DiscreteSeries.FlenstedJensen`（210）、`Lib.Adelic.AutomorphicForms`（183）、`Lib.DiscreteSeries.Theta`（179）、`Lib.DiscreteSeries.Haar`（122） | Size of the squared norm of a lift without twist. |
| `CriticalPair.exists_norm_map_inner_trivialLift_eq_mul` | OneLift.HeckeValues.AlgebraicPartSize:212 | 66 | 341 | 3293 | 3311 | 51 | 68 | `Lib.Weil.DualPair`（26）、`Lib.ClassField.HeckeCharacter`（21）、`Lib.GaloisRep.Hilbert90`（5）、`Lib.Weil.Construction`（4） | Let `σ` be an automorphism of `ℂ` over the imaginary quadratic field `K = ℚ(i√d)` of the parameters `P`. |
| `CriticalPair.norm_trivialLift_sq_eq_mul_inner` | OneLift.HeckeValues.AlgebraicPartSize:188 | 23 | 289 | 2356 | 3220 | 3 | 0 |  | Let `p = (ν, z)` be a critical pair with `card n = 2 z ≥ 4` and `ν` of weight `-p.negWeight`, let `ϑ` be a tame character and `J = p.rowLengthSum = ∑ τ, (p.negWeight τ - z)`. |
| `vacuumScale_ne_zero` | Derivatives.Vacuum.IntegralVacuum:355 | 2 | 146 | 1350 | 2200 | 4 | 0 |  |  |
| `bigOmega_pos` | Derivatives.Vacuum.IntegralVacuum:449 | 4 | 15 | 48 | 16 | 0 | 0 |  | The number `bigOmega P s`, which is `exp (chowlaSelbergConst d) * 2π / rootDiscr E`, is positive. |

主張の材料（直接使う定義・構造体）：`CriticalPair`、`CriticalPair.HasEmptyRow`、`CriticalPair.HasLiftRank`、`CriticalPair.lValueData`、`CriticalPair.negWeight`、`CriticalPair.rowLengthSum`、`CriticalPair.trivialLift`、`CriticalPair.z`、`Data`、`DescentPair.FormV`、`DescentPair.columnCount`、`DescentPair.detExp`、`DescentPair.incl`、`DescentPair.residueLevelChar`、`DescentPair.toLevelPlaces`、`E`、`E`、`K`、`LValueData`、`LValueData.descentPair`、`LValueData.rowLength`、`LValueData.toLevelPlaces`、`LValueData.trivialLift`、`M`、`Parameters`、`TameChar.Q`、`TameChar.one`、`bigOmega`、`descentResidueLevel`、`f`、`jetScale`、`jetSize`、`levelPlaces`、`placePerm`、`towerExp`、`vacuumScale`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.CMType.toIsCMField`（Adelic.Adeles.Basic、閉包 4）、`New.CMType.toNumberField`（Adelic.Adeles.Basic、閉包 3）

### 部品 `exists_log_norm_inner_trivialLift_eq` の部品

（OneLift.HeckeValues.AlgebraicPartSize:279、50 行。閉包：New 300、Lib 4910）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `LValueData.inner_trivialLift_self_eq_L` | OneLift.HeckeValues.CharacterLiftNorm:555 | 42 | 143 | 1831 | 4225 | 128 | 4114 | `Lib.Weil.Construction`（437）、`Lib.Weil.MixedModel`（231）、`Lib.ClassField.Places`（227）、`Lib.GLn.SchurModule`（226） | The squared norm of the lift `X.trivialLift`. |
| `LValueData.hookNumber_eq_prod_factorial` | OneLift.HeckeValues.CharacterLift:452 | 11 | 16 | 100 | 116 | 1 | 5 | `Lib.GLn.SchurModule`（5） | The hook number (the Fock pairing of the highest weight polynomial with itself) of the weight `κ` of `X.descentPair`, in rank `card n` at every place, is the product of the `(rowLength τ)!`. |
| `LValueData.hasWeight` | OneLift.HeckeValues.CharacterLift:127 | 1 | 5 | 22 | 89 | 0 | 0 |  |  |

主張の材料（直接使う定義・構造体）：`Data`、`DescentPair.FormV`、`DescentPair.colsMinus`、`DescentPair.colsPlus`、`DescentPair.columnCount`、`DescentPair.detExp`、`DescentPair.incl`、`DescentPair.residueLevelChar`、`DescentPair.toLevelPlaces`、`E`、`LValueData`、`LValueData.descentPair`、`LValueData.rowLength`、`LValueData.tamePart`、`LValueData.toLevelPlaces`、`LValueData.trivialLift`、`LValueData.u1Char`、`Parameters`、`descentResidueLevel`、`f`、`towerExp`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.AutChar.HasWeight.isHeckeOfType`（ClassField.HeckeCharacter.AlgebraicValues、閉包 108）、`New.instNonemptyWeylIndex`（GLn.SchurModule.SchurOrthogonality、閉包 106）、`New.IsHeckeOfType.norm_heckeCoeff_le`（ClassField.HeckeL.ContinuationAtOne、閉包 87）、`New.AutChar.HasWeight.inv`（ClassField.HeckeCharacter.Basic、閉包 82）、`New.linearIndependent_nablaBasis`（GLn.SchurModule.SchurMatrix、閉包 59）、`New.eulerProd_ne_zero_and_abs_log_norm_le`（ClassField.HeckeL.EulerProduct、閉包 21）、`New.Exchange.nablaBasis_eq_one`（GLn.SchurModule.SchurOrthogonality、閉包 11）、`New.CMType.toIsCMField`（Adelic.Adeles.Basic、閉包 4）

### 部品 `CriticalPair.exists_norm_map_inner_trivialLift_eq_mul` の部品

（OneLift.HeckeValues.AlgebraicPartSize:212、66 行。閉包：New 341、Lib 3311）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `LValueData.map_trivialLift` | OneLift.HeckeValues.CharacterLift:712 | 101 | 235 | 2489 | 3179 | 199 | 3042 | `Lib.Weil.Construction`（501）、`Lib.ClassField.Places`（215）、`Lib.Weil.MixedModel`（210）、`Lib.Adelic.Adeles`（199） | Conjugates of the lift. |
| `LValueData.hasWeight` | OneLift.HeckeValues.CharacterLift:127 | 1 | 5 | 22 | 89 | 0 | 0 |  |  |
| `LValueData.unramified` | OneLift.HeckeValues.CharacterLift:132 | 1 | 4 | 34 | 89 | 0 | 0 |  |  |
| `LValueData.one_lt_card` | OneLift.HeckeValues.CharacterLift:130 | 1 | 2 | 19 | 89 | 0 | 0 |  |  |
| `exists_eq_star_map_star_and_placePerm_eq` | OneLift.HeckeValues.AlgebraicPartSize:176 | 11 | 29 | 126 | 55 | 1 | 0 |  | For `σ ∈ Aut(ℂ/K)` the map `star ∘ σ ∘ star` lies in `Aut(ℂ/K)`, and it permutes the infinite places of `P.E s`, the CM field of index `s` in the tower over `K`, as `σ` does (`placePerm`). |
| `apply_Phi_eq_Phi_placePerm` | Derivatives.Field.PrimeDecomposition:54 | 11 | 28 | 115 | 50 | 0 | 0 |  | An automorphism `σ` of `ℂ` over `K` carries the embedding `Φ v : E →+* ℂ` chosen at the infinite place `v` of `E = P.E s` to the embedding chosen at the place `placePerm s σ v`. |

主張の材料（直接使う定義・構造体）：`CriticalPair`、`CriticalPair.HasLiftRank`、`CriticalPair.lValueData`、`CriticalPair.negWeight`、`CriticalPair.rowLengthSum`、`CriticalPair.z`、`Data`、`DescentPair.FormV`、`DescentPair.charV`、`DescentPair.columnCount`、`DescentPair.detExp`、`DescentPair.incl`、`DescentPair.residueLevelChar`、`DescentPair.signs`、`DescentPair.toLevelPlaces`、`E`、`E`、`K`、`LValueData`、`LValueData.descentPair`、`LValueData.rowLength`、`LValueData.tamePart`、`LValueData.toLevelPlaces`、`LValueData.trivialLift`、`LValueData.u1Char`、`Parameters`、`TameChar.Q`、`TameChar.one`、`bigOmega`、`descentResidueLevel`、`jetScale`、`levelPlaces`、`placePerm`、`towerExp`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.LevelPlaces.map_inner_self_eq`（Adelic.AutomorphicForms.PAdicGauge、閉包 574）、`New.map_finMultiplier_mul_conj`（Weil.DualPair.GaloisLaw、閉包 225）、`New.AutChar.HasWeight.exists_conj`（ClassField.HeckeCharacter.Basic、閉包 167）、`New.finMultiplier_ne_zero`（Weil.Construction.FiniteMultiplier、閉包 138）、`New.CMType.toIsCMField`（Adelic.Adeles.Basic、閉包 4）、`New.CMType.toNumberField`（Adelic.Adeles.Basic、閉包 3）

### 閉包の Lib（フォルダごと）

| フォルダ | 宣言 |
|---|---:|
| `Lib.Weil.Construction` | 542 |
| `Lib.Adelic.Adeles` | 291 |
| `Lib.GLn.SchurModule` | 243 |
| `Lib.ClassField.Places` | 239 |
| `Lib.Weil.MixedModel` | 236 |
| `Lib.Adelic.AutomorphicForms` | 224 |
| `Lib.DiscreteSeries.FlenstedJensen` | 220 |
| `Lib.Adelic.Unitary` | 201 |
| `Lib.Weil.DualPair` | 180 |
| `Lib.DiscreteSeries.Theta` | 180 |
| `Lib.CM.Sigma` | 155 |
| `Lib.General.LinearAlgebra` | 128 |
| `Lib.Adelic.Reduction` | 127 |
| `Lib.DiscreteSeries.Haar` | 122 |
| `Lib.Weil.Fock` | 116 |

