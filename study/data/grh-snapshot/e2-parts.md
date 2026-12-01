## grh-snapshot：② 大きさ＝L 値の部品

根 `CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`（JetEstimates.HeckeValues.AlgebraicPartJetBounds:403、60 行）。Size of the conjugates of `‖φ‖²`, where `φ = normalizedPairLift H .one` is the normalised theta lift to the definite `U(n)` of the character `ν` of a pair `p = (ν, z)`, without twist.

閉包：New の宣言 476（行数 5141）、Lib の宣言 5477。

### 根が直接使う部品

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `pairLiftLogConstant_spec` | JetEstimates.HeckeValues.AlgebraicPartJetBounds:352 | 50 | 254 | 2626 | 4821 | 100 | 1899 | `Lib.Adelic.AutomorphicForms`（185）、`Lib.DiscreteSeries.Haar`（117）、`Lib.DiscreteSeries.Theta`（112）、`Lib.DiscreteSeries.FlenstedJensen`（112） | The squared norm of an untwisted pair lift of rank `2 * k` with `2 ≤ k` is nonzero. |
| `CriticalPair.exists_norm_map_inner_jetScaledPairLift_eq_mul` | JetEstimates.HeckeValues.AlgebraicPartJetBounds:311 | 21 | 355 | 3406 | 3561 | 59 | 110 | `Lib.Weil.DualPair`（36）、`Lib.ClassField.HeckeCharacter`（33）、`Lib.CM.ChowlaSelberg`（10）、`Lib.Adelic.FiniteAdeles`（7） | Let `σ` be an automorphism of `ℂ` over the imaginary quadratic field `K = ℚ(i√d)` of the parameters `P`. |
| `CriticalPair.norm_normalizedPairLift_sq_eq_mul_inner` | JetEstimates.HeckeValues.AlgebraicPartJetBounds:221 | 24 | 301 | 2448 | 3444 | 3 | 0 |  | Let `p = (ν, z)` be a critical pair with `card n = 2 z ≥ 4` and `ν` of weight `-p.negWeight`, let `ϑ` be a tame character and `J = p.rowLengthSum = ∑ τ, (p.negWeight τ - z)`. |
| `vacuumScale_ne_zero` | ThetaFunction.Vacuum.IntegralVacuum:450 | 2 | 155 | 1419 | 2359 | 4 | 0 |  |  |
| `apply_Phi_eq_Phi_placePerm` | NumberTheory.Fields.PrimeDecomposition:59 | 11 | 28 | 115 | 50 | 0 | 0 |  | An automorphism `σ` of `ℂ` over `K` carries the embedding `Φ v : E →+* ℂ` chosen at the infinite place `v` of `E = P.E s` to the embedding chosen at the place `placePerm s σ v`. |
| `bigOmega_pos` | Setting.FieldsAndPlaces:253 | 4 | 16 | 49 | 16 | 0 | 0 |  | The number `bigOmega P s`, which is `exp (chowlaSelbergConst d) * 2π / rootDiscr E`, is positive. |

主張の材料（直接使う定義・構造体）：`CriticalPair`、`CriticalPair.HasEmptyRow`、`CriticalPair.HasLiftRank`、`CriticalPair.character`、`CriticalPair.lValueData`、`CriticalPair.negWeight`、`CriticalPair.normalizedPairLift`、`CriticalPair.rowLengthSum`、`CriticalPair.tamePart`、`CriticalPair.z`、`Data`、`DescentPair.FormV`、`DescentPair.columnCount`、`DescentPair.detExp`、`DescentPair.incl`、`DescentPair.residueLevelChar`、`DescentPair.toLevelPlaces`、`E`、`E`、`K`、`LValueData`、`LValueData.conj`、`LValueData.descentPair`、`LValueData.jetScaledPairLift`、`LValueData.pairLift`、`LValueData.rowLength`、`LValueData.tamePart`、`LValueData.toLevelPlaces`、`LValueData.u1Char`、`M`、`Parameters`、`TameChar.Q`、`TameChar.one`、`TameChar.tamePart`、`TameChar.toAutChar`、`bigOmega`、`descentResidueLevel`、`f`、`jetSize`、`levelPlaces`、`pairLiftLogConstant`、`pairLiftLogError`、`placePerm`、`towerExp`、`vacuumScale`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.CMType.toIsCMField`（General.NumberTheory.NumberFieldEmbeddings、閉包 4）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 部品 `pairLiftLogConstant_spec` の部品

（JetEstimates.HeckeValues.AlgebraicPartJetBounds:352、50 行。閉包：New 254、Lib 4821）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `LValueData.inner_pairLift_self_eq_L` | ThetaLift.HeckeValues.CharacterLiftNorm:554 | 42 | 145 | 1820 | 4526 | 130 | 4413 | `Lib.Weil.Construction`（338）、`Lib.ClassField.Places`（232）、`Lib.Adelic.AutomorphicForms`（220）、`Lib.GLn.SchurModule`（217） | The squared norm of the lift `X.pairLift`. |
| `LValueData.hookNumber_eq_prod_factorial` | ThetaLift.HeckeValues.CriticalCharacterPairLift:444 | 11 | 16 | 100 | 118 | 1 | 5 | `Lib.GLn.SchurModule`（5） | The hook number (the Fock pairing of the highest weight polynomial with itself) of the weight `κ` of `X.descentPair`, in rank `card n` at every place, is the product of the `(rowLength τ)!`. |
| `LValueData.hasWeight` | ThetaLift.HeckeValues.CriticalCharacterPairLift:60 | 1 | 5 | 22 | 91 | 0 | 0 |  |  |

主張の材料（直接使う定義・構造体）：`Data`、`DescentPair.FormV`、`DescentPair.colsMinus`、`DescentPair.colsPlus`、`DescentPair.columnCount`、`DescentPair.detExp`、`DescentPair.incl`、`DescentPair.residueLevelChar`、`DescentPair.toLevelPlaces`、`E`、`LValueData`、`LValueData.descentPair`、`LValueData.pairLift`、`LValueData.rowLength`、`LValueData.tamePart`、`LValueData.toLevelPlaces`、`LValueData.u1Char`、`Parameters`、`descentResidueLevel`、`f`、`pairLiftLogConstant`、`pairLiftLogError`、`pairLiftVolumeFactor`、`towerExp`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.AutChar.HasWeight.isHeckeOfType`（ClassField.HeckeCharacter.AlgebraicValues、閉包 110）、`New.instNonemptyWeylIndex`（GLn.SchurModule.SchurOrthogonality、閉包 106）、`New.IsHeckeOfType.norm_heckeCoeff_le`（ClassField.HeckeL.ContinuationAtOne、閉包 95）、`New.AutChar.HasWeight.inv`（ClassField.HeckeCharacter.Basic、閉包 84）、`New.linearIndependent_nablaBasis`（GLn.SchurModule.SchurMatrix、閉包 59）、`New.eulerProd_ne_zero_and_abs_log_norm_le`（ClassField.HeckeL.EulerProduct、閉包 22）、`New.Exchange.nablaBasis_eq_one`（GLn.SchurModule.SchurOrthogonality、閉包 11）、`New.FinPlace.one_lt_q`（General.NumberTheory.FinitePlaces、閉包 4）

### 部品 `CriticalPair.exists_norm_map_inner_jetScaledPairLift_eq_mul` の部品

（JetEstimates.HeckeValues.AlgebraicPartJetBounds:311、21 行。閉包：New 355、Lib 3561）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `CriticalPair.exists_map_inner_jetScaledPairLift_eq_mul` | JetEstimates.HeckeValues.AlgebraicPartJetBounds:246 | 64 | 354 | 3385 | 3561 | 354 | 3561 | `Lib.Weil.Construction`（321）、`Lib.ClassField.Places`（252）、`Lib.Adelic.FiniteAdeles`（194）、`Lib.Weil.MixedModel`（185） | The Galois conjugate of the self-pairing of the jet-scaled lift. |

主張の材料（直接使う定義・構造体）：`CriticalPair`、`CriticalPair.HasLiftRank`、`CriticalPair.lValueData`、`CriticalPair.rowLengthSum`、`Data`、`DescentPair.FormV`、`DescentPair.charV`、`DescentPair.columnCount`、`DescentPair.detExp`、`DescentPair.incl`、`DescentPair.residueLevelChar`、`DescentPair.toLevelPlaces`、`E`、`E`、`K`、`LValueData`、`LValueData.conj`、`LValueData.descentPair`、`LValueData.jetScaledPairLift`、`LValueData.pairLift`、`Parameters`、`TameChar.one`、`bigOmega`、`descentResidueLevel`、`towerExp`

直接使う Lib の定理（閉包の大きい順）：`New.CMType.toIsCMField`（General.NumberTheory.NumberFieldEmbeddings、閉包 4）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 閉包の Lib（フォルダごと）

| フォルダ | 宣言 |
|---|---:|
| `Lib.Weil.Construction` | 355 |
| `Lib.ClassField.Places` | 252 |
| `Lib.GLn.SchurModule` | 228 |
| `Lib.Adelic.AutomorphicForms` | 228 |
| `Lib.Weil.MixedModel` | 209 |
| `Lib.Adelic.FiniteAdeles` | 205 |
| `Lib.General.LinearAlgebra` | 195 |
| `Lib.Weil.DualPair` | 189 |
| `Lib.CM.Integrality` | 174 |
| `Lib.CM.Sigma` | 152 |
| `Lib.Adelic.Unitary` | 149 |
| `Lib.Weil.HeisenbergRepresentation` | 135 |
| `Lib.Adelic.Reduction` | 135 |
| `Lib.General.NumberTheory` | 126 |
| `Lib.Weil.Fock` | 124 |

