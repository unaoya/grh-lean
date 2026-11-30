## grh-snapshot：② 大きさ＝L 値の部品

根 `CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize`（OneLift.HeckeValues.AlgebraicPartSize:363、57 行）。Size of the conjugates of `‖φ‖²`, where `φ = trivialLift H .one` is the normalised theta lift to the definite `U(n)` of the character `ν` of a pair `p = (ν, z)`, without twist.

閉包：New の宣言 470（行数 5101）、Lib の宣言 5478。

### 根が直接使う部品

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `trivialLiftLogConstant_spec` | OneLift.HeckeValues.AlgebraicPartSize:315 | 47 | 252 | 2644 | 4821 | 98 | 1901 | `Lib.Adelic.AutomorphicForms`（189）、`Lib.DiscreteSeries.FlenstedJensen`（142）、`Lib.DiscreteSeries.Haar`（117）、`Lib.DiscreteSeries.Theta`（112） | Uniform bound and identity of `exists_log_norm_inner_trivialLift_eq` for this constant. |
| `CriticalPair.exists_norm_map_inner_trivialLift_eq_mul` | OneLift.HeckeValues.AlgebraicPartSize:224 | 68 | 351 | 3355 | 3560 | 59 | 111 | `Lib.Weil.DualPair`（36）、`Lib.ClassField.HeckeCharacter`（33）、`Lib.CM.ChowlaSelberg`（10）、`Lib.Weil.Construction`（8） | Let `σ` be an automorphism of `ℂ` over the imaginary quadratic field `K = ℚ(i√d)` of the parameters `P`. |
| `CriticalPair.norm_trivialLift_sq_eq_mul_inner` | OneLift.HeckeValues.AlgebraicPartSize:200 | 23 | 300 | 2451 | 3443 | 3 | 0 |  | Let `p = (ν, z)` be a critical pair with `card n = 2 z ≥ 4` and `ν` of weight `-p.negWeight`, let `ϑ` be a tame character and `J = p.rowLengthSum = ∑ τ, (p.negWeight τ - z)`. |
| `vacuumScale_ne_zero` | Derivatives.Vacuum.IntegralVacuum:465 | 2 | 155 | 1433 | 2360 | 4 | 0 |  |  |
| `bigOmega_pos` | Reduction.Data.FieldsAndPlaces:253 | 4 | 16 | 49 | 16 | 0 | 0 |  | The number `bigOmega P s`, which is `exp (chowlaSelbergConst d) * 2π / rootDiscr E`, is positive. |

主張の材料（直接使う定義・構造体）：`CriticalPair`、`CriticalPair.HasEmptyRow`、`CriticalPair.HasLiftRank`、`CriticalPair.lValueData`、`CriticalPair.negWeight`、`CriticalPair.rowLengthSum`、`CriticalPair.trivialLift`、`CriticalPair.z`、`Data`、`DescentPair.FormV`、`DescentPair.columnCount`、`DescentPair.detExp`、`DescentPair.incl`、`DescentPair.residueLevelChar`、`DescentPair.toLevelPlaces`、`E`、`E`、`K`、`LValueData`、`LValueData.descentPair`、`LValueData.rowLength`、`LValueData.toLevelPlaces`、`LValueData.trivialLift`、`M`、`Parameters`、`TameChar.Q`、`TameChar.one`、`bigOmega`、`descentResidueLevel`、`f`、`jetScale`、`jetSize`、`levelPlaces`、`placePerm`、`towerExp`、`trivialLiftLogConstant`、`trivialLiftLogError`、`vacuumScale`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.CMType.toIsCMField`（General.NumberTheory.NumberFieldEmbeddings、閉包 4）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 部品 `trivialLiftLogConstant_spec` の部品

（OneLift.HeckeValues.AlgebraicPartSize:315、47 行。閉包：New 252、Lib 4821）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `LValueData.inner_trivialLift_self_eq_L` | OneLift.HeckeValues.CharacterLiftNorm:537 | 42 | 143 | 1831 | 4526 | 128 | 4413 | `Lib.Weil.Construction`（344）、`Lib.Adelic.Unitary`（242）、`Lib.ClassField.Places`（232）、`Lib.Adelic.AutomorphicForms`（220） | The squared norm of the lift `X.trivialLift`. |
| `LValueData.hookNumber_eq_prod_factorial` | OneLift.HeckeValues.CharacterLift:428 | 11 | 16 | 100 | 118 | 1 | 5 | `Lib.GLn.SchurModule`（5） | The hook number (the Fock pairing of the highest weight polynomial with itself) of the weight `κ` of `X.descentPair`, in rank `card n` at every place, is the product of the `(rowLength τ)!`. |
| `LValueData.hasWeight` | OneLift.HeckeValues.CharacterLift:103 | 1 | 5 | 22 | 91 | 0 | 0 |  |  |

主張の材料（直接使う定義・構造体）：`Data`、`DescentPair.FormV`、`DescentPair.colsMinus`、`DescentPair.colsPlus`、`DescentPair.columnCount`、`DescentPair.detExp`、`DescentPair.incl`、`DescentPair.residueLevelChar`、`DescentPair.toLevelPlaces`、`E`、`LValueData`、`LValueData.descentPair`、`LValueData.rowLength`、`LValueData.tamePart`、`LValueData.toLevelPlaces`、`LValueData.trivialLift`、`LValueData.u1Char`、`Parameters`、`descentResidueLevel`、`f`、`towerExp`、`trivialLiftLogConstant`、`trivialLiftLogError`、`trivialLiftVolumeFactor`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.AutChar.HasWeight.isHeckeOfType`（ClassField.HeckeCharacter.AlgebraicValues、閉包 110）、`New.instNonemptyWeylIndex`（GLn.SchurModule.SchurOrthogonality、閉包 106）、`New.IsHeckeOfType.norm_heckeCoeff_le`（ClassField.HeckeL.ContinuationAtOne、閉包 95）、`New.AutChar.HasWeight.inv`（ClassField.HeckeCharacter.Basic、閉包 84）、`New.linearIndependent_nablaBasis`（GLn.SchurModule.SchurMatrix、閉包 59）、`New.eulerProd_ne_zero_and_abs_log_norm_le`（ClassField.HeckeL.EulerProduct、閉包 22）、`New.Exchange.nablaBasis_eq_one`（GLn.SchurModule.SchurOrthogonality、閉包 11）、`New.FinPlace.one_lt_q`（General.NumberTheory.FinitePlaces、閉包 4）

### 部品 `CriticalPair.exists_norm_map_inner_trivialLift_eq_mul` の部品

（OneLift.HeckeValues.AlgebraicPartSize:224、68 行。閉包：New 351、Lib 3560）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `LValueData.map_trivialLift` | OneLift.HeckeValues.CharacterLift:666 | 110 | 249 | 2637 | 3427 | 213 | 3288 | `Lib.Weil.Construction`（427）、`Lib.ClassField.Places`（240）、`Lib.Adelic.Unitary`（200）、`Lib.Weil.MixedModel`（185） | Conjugates of the lift. |
| `LValueData.hasWeight` | OneLift.HeckeValues.CharacterLift:103 | 1 | 5 | 22 | 91 | 0 | 0 |  |  |
| `LValueData.unramified` | OneLift.HeckeValues.CharacterLift:108 | 1 | 4 | 34 | 91 | 0 | 0 |  |  |
| `LValueData.one_lt_card` | OneLift.HeckeValues.CharacterLift:106 | 1 | 2 | 19 | 91 | 0 | 0 |  |  |
| `starConjugateEmbedding_spec` | OneLift.HeckeValues.AlgebraicPartSize:187 | 12 | 30 | 133 | 55 | 2 | 0 |  | Specification of the expression from `exists_eq_star_map_star_and_placePerm_eq`. |
| `apply_Phi_eq_Phi_placePerm` | Foundation.Fields.PrimeDecomposition:59 | 11 | 28 | 115 | 50 | 0 | 0 |  | An automorphism `σ` of `ℂ` over `K` carries the embedding `Φ v : E →+* ℂ` chosen at the infinite place `v` of `E = P.E s` to the embedding chosen at the place `placePerm s σ v`. |

主張の材料（直接使う定義・構造体）：`CriticalPair`、`CriticalPair.HasLiftRank`、`CriticalPair.lValueData`、`CriticalPair.negWeight`、`CriticalPair.rowLengthSum`、`CriticalPair.z`、`Data`、`DescentPair.FormV`、`DescentPair.charV`、`DescentPair.columnCount`、`DescentPair.detExp`、`DescentPair.incl`、`DescentPair.residueLevelChar`、`DescentPair.signs`、`DescentPair.toLevelPlaces`、`E`、`E`、`K`、`LValueData`、`LValueData.descentPair`、`LValueData.rowLength`、`LValueData.tamePart`、`LValueData.toLevelPlaces`、`LValueData.trivialLift`、`LValueData.u1Char`、`Parameters`、`TameChar.Q`、`TameChar.one`、`bigOmega`、`descentResidueLevel`、`jetScale`、`levelPlaces`、`placePerm`、`starConjugateEmbedding`、`towerExp`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.LevelPlaces.map_inner_self_eq`（Adelic.AutomorphicForms.PAdicGauge、閉包 590）、`New.map_finMultiplier_mul_conj`（Weil.DualPair.GaloisLaw、閉包 277）、`New.AutChar.HasWeight.conjChar_spec`（ClassField.HeckeCharacter.Basic、閉包 188）、`New.finMultiplier_ne_zero`（Weil.Construction.FiniteMultiplier、閉包 187）、`New.CMType.toIsCMField`（General.NumberTheory.NumberFieldEmbeddings、閉包 4）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 閉包の Lib（フォルダごと）

| フォルダ | 宣言 |
|---|---:|
| `Lib.Weil.Construction` | 467 |
| `Lib.Adelic.Unitary` | 253 |
| `Lib.ClassField.Places` | 252 |
| `Lib.Adelic.AutomorphicForms` | 229 |
| `Lib.GLn.SchurModule` | 228 |
| `Lib.General.LinearAlgebra` | 216 |
| `Lib.Weil.MixedModel` | 209 |
| `Lib.Adelic.FiniteAdeles` | 205 |
| `Lib.Weil.DualPair` | 188 |
| `Lib.CM.Integrality` | 174 |
| `Lib.CM.Sigma` | 152 |
| `Lib.DiscreteSeries.FlenstedJensen` | 144 |
| `Lib.Weil.HeisenbergRepresentation` | 135 |
| `Lib.Adelic.Reduction` | 135 |
| `Lib.General.NumberTheory` | 126 |

