## grh-snapshot：④ 鋭さの部品

根 `sharpnessVacuumScale_spec`（JetEstimates.Sharpness.AdmissibleData:242、38 行）。Sharpness.

閉包：New の宣言 179（行数 1184）、Lib の宣言 3866。

### 根が直接使う部品

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `sharpnessVacuumScale_spec_of_degreeConditions` | JetEstimates.Sharpness.AdmissibleData:180 | 61 | 162 | 1050 | 3861 | 62 | 3524 | `AutomorphicTheory.ThetaFunction.CM`（546）、`NumberTheory.NumberFields.Adelic`（297）、`Representations.UnitaryGroups.Adelic`（295）、`AutomorphicTheory.Weil.Construction`（276） | The local degree conditions give a nonzero scale `t` with conjugates bounded by `sharpnessVacuumConjugateBound`. |
| `sharpnessDegreeConditions_of_degreeInWeightInterval` | JetEstimates.Sharpness.AdmissibleData:23 | 10 | 101 | 517 | 338 | 10 | 4 | `AutomorphicTheory.ThetaFunction.JetEstimates`（3）、`NumberTheory.CyclotomicTower.Setting`（1） | The uniform degree window supplies the local conditions for the sharpness argument. |
| `hasLogBound_f` | Setting.Sizes.Magnitudes:553 | 6 | 48 | 323 | 335 | 0 | 0 |  | `x¹¹ ≤ f ≤ exp P.constantBound * x¹¹ (log b)^{1/5}` for the number `f` of infinite places of the number field `E = P.E D.towerExp` of the data. |
| `scale_inequalities` | Setting.Sizes.Magnitudes:82 | 11 | 14 | 138 | 331 | 0 | 0 |  | The five inequalities between the scales of the data, as one statement. |
| `le_of_hasLogBound` | Setting.Sizes.Magnitudes:428 | 3 | 13 | 148 | 331 | 0 | 0 |  | If `｜F｜ ≤ exp l`, `exp l' ≤ G` and `l < l'`, then `F ≤ G`. |
| `hasLogBound_add` | Setting.Sizes.Magnitudes:290 | 22 | 12 | 160 | 331 | 0 | 0 |  | For sums, the larger of the two exponents is a lower exponent of `F + G`, and that exponent plus `1` is an upper exponent of `F + G`. |
| `hasLogBound_mul` | Setting.Sizes.Magnitudes:275 | 14 | 12 | 152 | 331 | 0 | 0 |  | Exponents of the same kind add under products: if `l` is an exponent of `F` and `l'` one of `G`, then `l + l'` is an exponent of `F * G`. |
| `hasLogBound_natCast` | Setting.Sizes.Magnitudes:230 | 10 | 12 | 148 | 331 | 0 | 0 |  | A non-zero natural number `A` lies between `exp 0` and `exp A`. |
| `le_constantBound` | Setting.Sizes.Magnitudes:61 | 20 | 2 | 27 | 245 | 0 | 0 |  | The constant `P.constantBound`, which bounds the constants that depend only on the parameters `P` (a modulus `q₀ = P.q₀` and a prime `d = P.d`), is at least each of the four numbers `64`, `q₀`, `d` and the totient `φ q₀`. |

主張の材料（直接使う定義・構造体）：`CyclotomicTower.Parameters.constantBound`、`Data`、`E`、`M`、`a`、`b`、`f`、`k`、`localPrimeSumTotal`、`logB`、`logX`、`logX₁`、`lossFactorCount`、`m`、`piM`、`piMBar`、`q₁`、`towerExp`、`weight`、`x`、`x₁`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`ThetaFunction.sharpnessVacuumConjugateBound_le_exp`（AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.VacuumScale、閉包 252）、`NumberFields.CMType.toNumberField`（NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings、閉包 3）、`CyclotomicTower.Parameters.instNeZeroNatQ₀`（NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower、閉包 3）

### 部品 `ThetaFunction.leastValLE_twelve_of_couplings` の部品

（AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.GeneralCases:252、22 行。閉包：New 1、Lib 2438）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|

主張の材料（直接使う定義・構造体）：

直接使う Lib の定理（閉包の大きい順）：`_private.AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.GeneralCases.0.ThetaFunction.leastValLE_twelve_of_smallCouplings`（AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.GeneralCases、閉包 2421）、`_private.AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.GeneralCases.0.ThetaFunction.leastValLE_twelve_of_largeInertDegrees`（AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.GeneralCases、閉包 2381）、`_private.AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.GeneralCases.0.ThetaFunction.leastValLE_twelve_of_split`（AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.GeneralCases、閉包 2043）、`ThetaFunction.CMLattice.LeastValLE.mono`（AutomorphicTheory.ThetaFunction.LeastValuation.CoefficientBounds、閉包 207）、`CyclotomicTower.Parameters.instNumberFieldE`（NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower、閉包 12）、`ThetaFunction.positivePartnerExponents_of_split`（AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeNotation、閉包 7）、`CyclotomicTower.Parameters.instPrimeSevenModEight`（NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower、閉包 7）、`NumberFields.PrimeSevenModEight.toFact`（NumberTheory.NumberFields.General.NumberTheory.ImaginaryQuadraticField、閉包 2）

### 部品 `ThetaFunction.exists_le_norm_coeff_indicatorDatum` の部品

（AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.IndicatorValuations:178、41 行。閉包：New 1、Lib 2819）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|

主張の材料（直接使う定義・構造体）：

直接使う Lib の定理（閉包の大きい順）：`ThetaFunction.exists_integral_isThetaFunction_twelveTaylor_eq`（AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.IndicatorValuations、閉包 2615）、`ThetaFunction.norm_le_norm_indicatorDatumMax`（AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.IndicatorValuations、閉包 2188）、`ThetaFunction.exists_norm_eq_indicatorDatumNormMax`（AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.IndicatorValuations、閉包 1444）、`UnitaryGroups.Space.smul_apply`（AutomorphicTheory.Weil.Construction.AdelicRepresentation、閉包 926）、`ThetaFunction.CMLattice.LeastValLE.exists_monomial`（AutomorphicTheory.ThetaFunction.LeastValuation.CoefficientBounds、閉包 216）、`CyclotomicTower.Parameters.instNumberFieldE`（NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower、閉包 12）、`ThetaFunction.coeff_prod_rename_copyEmbedding`（AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.PowerSeriesCopies、閉包 4）、`NumberFields.CMType.toIsCMField`（NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings、閉包 4）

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

