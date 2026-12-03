## grh-snapshot：② 大きさ＝L 値の部品

根 `CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq`（ThetaLift.PairLifts.PairLiftConjugateNorm:329、16 行）。The logarithmic difference of normalized untwisted lifts of the same rank.

閉包：New の宣言 150（行数 1715）、Lib の宣言 5829。

### 根が直接使う部品

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `_private.New.ThetaLift.PairLifts.PairLiftConjugateNorm.0.New.Data.CriticalPair.exists_common_log_norm_term` | ThetaLift.PairLifts.PairLiftConjugateNorm:283 | 45 | 149 | 1699 | 5829 | 149 | 5829 | `Representations.UnitaryGroups.Adelic`（602）、`AutomorphicTheory.ThetaFunction.CM`（423）、`NumberTheory.NumberFields.Adelic`（376）、`Foundations.LinearAlgebra.General`（330） | The additive term common to the logarithms for one embedding, rank and level. |

主張の材料（直接使う定義・構造体）：`CriticalPair`、`CriticalPair.HasLiftRank`、`CriticalPair.lValueData`、`CriticalPair.negWeight`、`CriticalPair.normalizedPairLift`、`CriticalPair.z`、`Data`、`E`、`LValueData.conj`、`LValueData.descentPair`、`TameChar.one`、`jetSize`、`pairLiftLogError`、`towerExp`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`NumberFields.CMType.toIsCMField`（NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings、閉包 4）、`NumberFields.CMType.toNumberField`（NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 部品 `pairLiftLogConstant_spec` の部品

（ThetaLift.PairLifts.PairLiftConjugateNorm:251、31 行。閉包：New 60、Lib 4635）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `LValueData.inner_pairLift_self_eq_L` | ThetaLift.PairLifts.CharacterLiftNorm:374 | 40 | 54 | 723 | 4629 | 43 | 4330 | `Representations.UnitaryGroups.Adelic`（589）、`AutomorphicTheory.Weil.Construction`（317）、`Foundations.LinearAlgebra.General`（310）、`NumberTheory.NumberFields.ClassField`（262） | The squared norm of the lift `X.pairLift`. |
| `pairLiftLogError_spec` | ThetaLift.PairLifts.PairLiftConjugateNorm:221 | 24 | 14 | 86 | 296 | 3 | 1 | `NumberTheory.ClassField.HeckeL`（1） | The partial (L)-value is nonzero for (k ge 2). |
| `LValueData.hookNumber_eq_prod_factorial` | ThetaLift.PairLifts.CharacterPairLift:419 | 11 | 12 | 65 | 122 | 1 | 5 | `Representations.SchurModule.General`（5） | The hook number (the Fock pairing of the highest weight polynomial with itself) of the weight `κ` of `X.descentPair`, in rank `card n` at every place, is the product of the `(rowLength τ)!`. |

主張の材料（直接使う定義・構造体）：`LValueData`、`LValueData.descentPair`、`LValueData.pairLift`、`LValueData.rowLength`、`LValueData.toLevelPlaces`、`LValueData.u1Char`、`pairLiftEulerLogBound`、`pairLiftLogConstant`、`pairLiftLogError`、`pairLiftVolumeFactor`

直接使う Lib の定理（閉包の大きい順）：`DiscreteSeries.instNonemptyWeylIndex`（Representations.DiscreteSeries.UnitaryLieActions.SchurOrthogonality、閉包 106）、`NumberFields.FinPlace.one_lt_q`（NumberTheory.NumberFields.General.NumberTheory.FinitePlaces、閉包 4）、`NumberFields.CMType.toIsCMField`（NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings、閉包 4）、`NumberFields.CMType.toNumberField`（NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 部品 `CriticalPair.exists_norm_map_inner_jetScaledPairLift_eq_mul` の部品

（ThetaLift.PairLifts.PairLiftConjugateNorm:189、21 行。閉包：New 103、Lib 3834）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `CriticalPair.exists_map_inner_jetScaledPairLift_eq_mul` | ThetaLift.PairLifts.PairLiftConjugateNorm:124 | 64 | 102 | 955 | 3834 | 102 | 3834 | `AutomorphicTheory.ThetaFunction.CM`（411）、`Representations.UnitaryGroups.Adelic`（372）、`NumberTheory.NumberFields.Adelic`（350）、`AutomorphicTheory.Weil.Construction`（301） | The Galois conjugate of the self-pairing of the jet-scaled lift. |

主張の材料（直接使う定義・構造体）：`CriticalPair`、`CriticalPair.HasLiftRank`、`CriticalPair.lValueData`、`CriticalPair.rowLengthSum`、`Data`、`E`、`LValueData`、`LValueData.conj`、`LValueData.descentPair`、`LValueData.jetScaledPairLift`、`LValueData.pairLift`、`TameChar.one`、`towerExp`

直接使う Lib の定理（閉包の大きい順）：`NumberFields.CMType.toIsCMField`（NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings、閉包 4）、`NumberFields.CMType.toNumberField`（NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 閉包の Lib（フォルダごと）

| フォルダ | 宣言 |
|---|---:|
| `Representations.UnitaryGroups.Adelic` | 602 |
| `AutomorphicTheory.ThetaFunction.CM` | 423 |
| `NumberTheory.NumberFields.Adelic` | 376 |
| `Foundations.LinearAlgebra.General` | 330 |
| `AutomorphicTheory.Weil.Construction` | 326 |
| `NumberTheory.NumberFields.ClassField` | 294 |
| `AutomorphicTheory.AutomorphicForm.Adelic` | 228 |
| `AutomorphicTheory.ThetaLift.SiegelWeil` | 220 |
| `Representations.SchurModule.General` | 200 |
| `NumberTheory.NumberFields.General` | 194 |
| `AutomorphicTheory.Weil.DiscreteSeries` | 168 |
| `AutomorphicTheory.ThetaFunction.Weil` | 148 |
| `AutomorphicTheory.Weil.DualPair` | 133 |
| `AutomorphicTheory.Weil.HeisenbergRepresentation` | 132 |
| `AutomorphicTheory.Weil.Fock` | 124 |

