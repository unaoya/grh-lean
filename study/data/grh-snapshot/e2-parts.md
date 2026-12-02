## grh-snapshot：② 大きさ＝L 値の部品

根 `CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq`（ThetaLift.PairLifts.PairLiftConjugateNorm:325、16 行）。The logarithmic difference of normalized untwisted lifts of the same rank.

閉包：New の宣言 489（行数 5255）、Lib の宣言 5479。

### 根が直接使う部品

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `_private.New.ThetaLift.PairLifts.PairLiftConjugateNorm.0.New.Data.CriticalPair.exists_common_log_norm_term` | ThetaLift.PairLifts.PairLiftConjugateNorm:279 | 45 | 488 | 5239 | 5479 | 488 | 5479 | `Lib.General.LinearAlgebra`（408）、`Lib.Weil.Construction`（353）、`Lib.ClassField.Places`（252）、`Lib.Adelic.AutomorphicForms`（228） | The additive term common to the logarithms for one embedding, rank and level. |

主張の材料（直接使う定義・構造体）：`CriticalPair`、`CriticalPair.HasLiftRank`、`CriticalPair.lValueData`、`CriticalPair.negWeight`、`CriticalPair.normalizedPairLift`、`CriticalPair.z`、`Data`、`DescentPair.FormV`、`DescentPair.columnCount`、`DescentPair.detExp`、`DescentPair.incl`、`DescentPair.residueLevelChar`、`DescentPair.toLevelPlaces`、`E`、`E`、`K`、`LValueData.conj`、`LValueData.descentPair`、`Parameters`、`TameChar.one`、`descentResidueLevel`、`jetSize`、`pairLiftLogError`、`towerExp`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.CMType.toIsCMField`（General.NumberTheory.NumberFieldEmbeddings、閉包 4）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 部品 `pairLiftLogConstant_spec` の部品

（ThetaLift.PairLifts.PairLiftConjugateNorm:247、31 行。閉包：New 152、Lib 4534）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `LValueData.inner_pairLift_self_eq_L` | ThetaLift.PairLifts.CharacterLiftNorm:583 | 40 | 146 | 1810 | 4528 | 131 | 4234 | `Lib.Weil.Construction`（335）、`Lib.General.LinearAlgebra`（300）、`Lib.Adelic.HermitianIsometries`（220）、`Lib.Adelic.AutomorphicForms`（220） | The squared norm of the lift `X.pairLift`. |
| `pairLiftLogError_spec` | ThetaLift.PairLifts.PairLiftConjugateNorm:217 | 24 | 18 | 121 | 291 | 3 | 1 | `Lib.ClassField.HeckeL`（1） | The partial (L)-value is nonzero for (k ge 2). |
| `LValueData.hookNumber_eq_prod_factorial` | ThetaLift.PairLifts.CriticalCharacterPairLift:459 | 11 | 16 | 100 | 118 | 1 | 5 | `Lib.General.LinearAlgebra`（5） | The hook number (the Fock pairing of the highest weight polynomial with itself) of the weight `κ` of `X.descentPair`, in rank `card n` at every place, is the product of the `(rowLength τ)!`. |

主張の材料（直接使う定義・構造体）：`DescentPair.FormV`、`DescentPair.columnCount`、`DescentPair.detExp`、`DescentPair.incl`、`DescentPair.residueLevelChar`、`DescentPair.toLevelPlaces`、`LValueData`、`LValueData.descentPair`、`LValueData.pairLift`、`LValueData.rowLength`、`LValueData.toLevelPlaces`、`LValueData.u1Char`、`descentResidueLevel`、`pairLiftEulerLogBound`、`pairLiftLogConstant`、`pairLiftLogError`、`pairLiftVolumeFactor`

直接使う Lib の定理（閉包の大きい順）：`New.instNonemptyWeylIndex`（DiscreteSeries.UnitaryLieActions.SchurOrthogonality、閉包 106）、`New.FinPlace.one_lt_q`（General.NumberTheory.FinitePlaces、閉包 4）、`New.CMType.toIsCMField`（General.NumberTheory.NumberFieldEmbeddings、閉包 4）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 部品 `CriticalPair.exists_norm_map_inner_jetScaledPairLift_eq_mul` の部品

（ThetaLift.PairLifts.PairLiftConjugateNorm:185、21 行。閉包：New 365、Lib 3561）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `CriticalPair.exists_map_inner_jetScaledPairLift_eq_mul` | ThetaLift.PairLifts.PairLiftConjugateNorm:120 | 64 | 364 | 3503 | 3561 | 364 | 3561 | `Lib.Weil.Construction`（319）、`Lib.General.LinearAlgebra`（275）、`Lib.ClassField.Places`（252）、`Lib.Adelic.FiniteAdeles`（198） | The Galois conjugate of the self-pairing of the jet-scaled lift. |

主張の材料（直接使う定義・構造体）：`CriticalPair`、`CriticalPair.HasLiftRank`、`CriticalPair.lValueData`、`CriticalPair.rowLengthSum`、`Data`、`DescentPair.FormV`、`DescentPair.charV`、`DescentPair.columnCount`、`DescentPair.detExp`、`DescentPair.incl`、`DescentPair.residueLevelChar`、`DescentPair.toLevelPlaces`、`E`、`E`、`K`、`LValueData`、`LValueData.conj`、`LValueData.descentPair`、`LValueData.jetScaledPairLift`、`LValueData.pairLift`、`Parameters`、`TameChar.one`、`bigOmega`、`descentResidueLevel`、`towerExp`

直接使う Lib の定理（閉包の大きい順）：`New.CMType.toIsCMField`（General.NumberTheory.NumberFieldEmbeddings、閉包 4）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 閉包の Lib（フォルダごと）

| フォルダ | 宣言 |
|---|---:|
| `Lib.General.LinearAlgebra` | 408 |
| `Lib.Weil.Construction` | 353 |
| `Lib.ClassField.Places` | 252 |
| `Lib.Adelic.AutomorphicForms` | 228 |
| `Lib.Adelic.HermitianIsometries` | 220 |
| `Lib.Adelic.FiniteAdeles` | 207 |
| `Lib.CM.Integrality` | 174 |
| `Lib.Adelic.Unitary` | 164 |
| `Lib.Weil.DualPair` | 162 |
| `Lib.CM.Sigma` | 152 |
| `Lib.General.Groups` | 142 |
| `Lib.Adelic.Reduction` | 135 |
| `Lib.Weil.HeisenbergRepresentation` | 132 |
| `Lib.General.NumberTheory` | 126 |
| `Lib.Weil.Fock` | 124 |

