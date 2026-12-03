## grh-snapshot：④ 鋭さの部品

根 `sharpnessVacuumScale_spec`（JetEstimates.Sharpness.AdmissibleData:342、29 行）。Sharpness.

閉包：New の宣言 202（行数 1372）、Lib の宣言 3851。

### 根が直接使う部品

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `sharpnessVacuumScale_spec_of_degreeConditions` | JetEstimates.Sharpness.AdmissibleData:304 | 37 | 184 | 1210 | 3850 | 73 | 3515 | `AutomorphicTheory.ThetaFunction.CM`（546）、`NumberTheory.NumberFields.Adelic`（297）、`Representations.UnitaryGroups.Adelic`（295）、`AutomorphicTheory.Weil.Construction`（276） | The local degree conditions give a nonzero scale `t` with conjugates bounded by `sharpnessVacuumConjugateBound`. |
| `IsDegreeInWeightInterval.toSharpnessDegreeConditions` | JetEstimates.Sharpness.AdmissibleData:41 | 7 | 105 | 535 | 333 | 12 | 1 | `NumberTheory.CyclotomicTower.Setting`（1） | The uniform degree window supplies the local conditions for the sharpness argument. |
| `sharpnessVacuumConjugateBound_le` | JetEstimates.Sharpness.AdmissibleData:267 | 36 | 89 | 507 | 335 | 3 | 0 |  | When each degree is at most `2 * D.b`, the conjugate bound is at most `exp (D.f * D.m / D.k * D.b)`. |

主張の材料（直接使う定義・構造体）：`Data`、`E`、`IsDegreeInWeightInterval`、`SharpnessDegreeConditions`、`a`、`b`、`f`、`indicatorDatum`、`k`、`localPrimeSumTotal`、`logB`、`lossFactorCount`、`lossProduct`、`m`、`piM`、`sharpnessVacuumConjugateBound`、`sharpnessVacuumScale`、`towerExp`、`twelveSpace`、`twelveTaylor`、`weight`、`x`、`x₁`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.CMType.toNumberField`（NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 部品 `leastValLE_twelve_of_couplings` の部品

（AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.GeneralCases:229、22 行。閉包：New 1、Lib 2438）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|

主張の材料（直接使う定義・構造体）：

直接使う Lib の定理（閉包の大きい順）：`_private.AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings`（AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.GeneralCases、閉包 2421）、`_private.AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees`（AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.GeneralCases、閉包 2381）、`_private.AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_split`（AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.GeneralCases、閉包 2043）、`New.CMLattice.LeastValLE.mono`（AutomorphicTheory.ThetaFunction.LeastValuation.CoefficientBounds、閉包 207）、`New.Parameters.instNumberFieldE`（NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower、閉包 12）、`New.Parameters.instPrimeSevenModEight`（NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower、閉包 7）、`New.positivePartnerExponents_of_split`（AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeNotation、閉包 7）、`New.chiK_cases`（NumberTheory.NumberFields.General.NumberTheory.ImaginaryQuadraticField、閉包 2）

### 部品 `exists_le_norm_coeff_indicatorDatum` の部品

（AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.IndicatorValuations:176、41 行。閉包：New 1、Lib 2819）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|

主張の材料（直接使う定義・構造体）：

直接使う Lib の定理（閉包の大きい順）：`New.exists_integral_isThetaFunction_twelveTaylor_eq`（AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.IndicatorValuations、閉包 2615）、`New.norm_le_norm_indicatorDatumMax`（AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.IndicatorValuations、閉包 2188）、`New.exists_norm_eq_indicatorDatumNormMax`（AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.IndicatorValuations、閉包 1444）、`New.Space.smul_apply`（AutomorphicTheory.Weil.Construction.AdelicRepresentation、閉包 926）、`New.CMLattice.LeastValLE.exists_monomial`（AutomorphicTheory.ThetaFunction.LeastValuation.CoefficientBounds、閉包 216）、`New.Parameters.instNumberFieldE`（NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower、閉包 12）、`New.coeff_prod_rename_copyEmbedding`（AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.PowerSeriesCopies、閉包 4）、`New.CMType.toIsCMField`（NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings、閉包 4）

### 閉包の Lib（フォルダごと）

| フォルダ | 宣言 |
|---|---:|
| `AutomorphicTheory.ThetaFunction.CM` | 619 |
| `NumberTheory.NumberFields.ClassField` | 299 |
| `NumberTheory.NumberFields.Adelic` | 298 |
| `Representations.UnitaryGroups.Adelic` | 295 |
| `AutomorphicTheory.Weil.Construction` | 276 |
| `NumberTheory.NumberFields.General` | 198 |
| `Foundations.LinearAlgebra.General` | 172 |
| `AutomorphicTheory.Weil.HeisenbergRepresentation` | 120 |
| `AutomorphicTheory.ThetaFunction.Weil` | 117 |
| `NumberTheory.ClassField.GaloisCohomology` | 104 |
| `AutomorphicTheory.ThetaFunction.CurveTheta` | 92 |
| `AutomorphicTheory.ThetaFunction.NumberTheory` | 91 |
| `Foundations.PowerSeries.General` | 87 |
| `AutomorphicTheory.ThetaFunction.Shimura` | 86 |
| `NumberTheory.CyclotomicTower.NumberTheory` | 78 |

