## grh-snapshot：④ 鋭さの部品

根 `sharpnessVacuumScale_spec`（JetEstimates.Sharpness.AdmissibleData:342、29 行）。Sharpness.

閉包：New の宣言 816（行数 8321）、Lib の宣言 3237。

### 根が直接使う部品

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `sharpnessVacuumScale_spec_of_degreeConditions` | JetEstimates.Sharpness.AdmissibleData:304 | 37 | 799 | 8164 | 3237 | 642 | 2946 | `Lib.Weil.Construction`（287）、`Lib.CM.Integrality`（266）、`Lib.ClassField.Places`（230）、`Lib.Adelic.FiniteAdeles`（187） | The local degree conditions give a nonzero scale `t` with conjugates bounded by `sharpnessVacuumConjugateBound`. |
| `IsDegreeInWeightInterval.toSharpnessDegreeConditions` | JetEstimates.Sharpness.AdmissibleData:41 | 7 | 147 | 731 | 291 | 13 | 0 |  | The uniform degree window supplies the local conditions for the sharpness argument. |
| `sharpnessVacuumConjugateBound_le` | JetEstimates.Sharpness.AdmissibleData:267 | 36 | 133 | 722 | 291 | 3 | 0 |  | When each degree is at most `2 * D.b`, the conjugate bound is at most `exp (D.f * D.m / D.k * D.b)`. |

主張の材料（直接使う定義・構造体）：`Data`、`E`、`E`、`IsDegreeInWeightInterval`、`Parameters`、`SharpnessDegreeConditions`、`a`、`b`、`f`、`indicatorDatum`、`intVacuum`、`k`、`localPrimeSumTotal`、`logB`、`lossFactorCount`、`lossProduct`、`l₀`、`m`、`piM`、`sharpnessVacuumConjugateBound`、`sharpnessVacuumScale`、`towerExp`、`twelveSpace`、`twelveTaylor`、`vacuumScale`、`weight`、`x`、`x₁`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 部品 `leastValLE_twelve_of_couplings` の部品

（JetEstimates.Sharpness.GeneralCases:229、22 行。閉包：New 430、Lib 2010）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings` | JetEstimates.Sharpness.GeneralCases:176 | 52 | 413 | 4518 | 2008 | 4 | 0 |  |  |
| `_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees` | JetEstimates.Sharpness.GeneralCases:140 | 35 | 390 | 4186 | 1991 | 14 | 1 | `Lib.CM.FormalGroup`（1） |  |
| `_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_split` | JetEstimates.Sharpness.GeneralCases:109 | 10 | 150 | 1357 | 1893 | 1 | 0 |  |  |
| `CMLattice.LeastValLE.mono` | ThetaFunction.LeastValuation.CoefficientBounds:92 | 8 | 3 | 30 | 204 | 0 | 0 |  | If `val_n(ν) ≤ r` and `r ≤ r'`, then `val_n(ν) ≤ r'`, where `val_n(ν)` is the least valuation of a coefficient of degree `ν` in a product `∏ (H_c Θ)(z_c)` over `n` copies of the variables. |

主張の材料（直接使う定義・構造体）：`CMLattice.LeastValLE`、`E`、`FitsLargeInertDegrees`、`FitsSmallPrimeCouplings`、`HasSharpnessCouplings`、`HasUnitResolutionForm`、`IsSharpnessLevel`、`K`、`Parameters`、`cmCurve`、`d`、`lossProductAt`、`partnerPerm`、`resolutionForms`、`weightPrimeSum`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.positivePartnerExponents_of_split`（CM.FormalGroup.PrimeNotation、閉包 7）、`New.chiK_cases`（General.NumberTheory.ImaginaryQuadraticField、閉包 2）、`New.PrimeSevenModEight.toFact`（General.NumberTheory.ImaginaryQuadraticField、閉包 2）

### 部品 `exists_le_norm_coeff_indicatorDatum` の部品

（JetEstimates.Sharpness.IndicatorValuations:176、41 行。閉包：New 194、Lib 2625）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `exists_integral_isThetaFunction_twelveTaylor_eq` | JetEstimates.Sharpness.IndicatorValuations:67 | 50 | 138 | 1258 | 2477 | 47 | 418 | `Lib.CM.Integrality`（174）、`Lib.CM.Sigma`（90）、`Lib.General.NumberTheory`（25）、`Lib.CM.KroneckerLimit`（24） | The twelve-copy Taylor series of some `F`, read at `ιₚ`, is the product of the `thetaProd` in each copy times the translated `Y` series at its frame forms to the prescribed powers. |
| `norm_le_norm_indicatorDatumMax` | JetEstimates.Sharpness.IndicatorValuations:118 | 57 | 94 | 670 | 2094 | 3 | 92 | `Lib.Weil.Construction`（45）、`Lib.Adelic.Adeles`（19）、`Lib.Weil.DualPair`（10）、`Lib.Weil.MixedModel`（6） | Fourier inversion bounds the `p`-adic norm of `L F` times the vacuum value and `M ^ (12 * card (P.Φ s))` by the maximum norm of `L` on the residue indicators at `𝔪`. |
| `exists_norm_eq_indicatorDatumNormMax` | JetEstimates.Sharpness.IndicatorValuations:52 | 8 | 90 | 603 | 1354 | 1 | 0 |  | The maximum `indicatorDatumNormMax` is attained at a residue class. |
| `CMLattice.LeastValLE.exists_monomial` | ThetaFunction.LeastValuation.CoefficientBounds:171 | 33 | 11 | 136 | 205 | 10 | 4 | `Lib.CM.Integrality`（4） | Let `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j`. |
| `coeff_prod_rename_copyEmbedding` | JetEstimates.Sharpness.PowerSeriesCopies:42 | 31 | 4 | 44 | 0 | 1 | 0 |  | The coefficient at `copyExponent α` of a product of series, each in the variables of its own copy, is the product of the coefficients at the exponents `α b` of the copies. |
| `copyExponent_apply` | JetEstimates.Sharpness.PowerSeriesCopies:35 | 6 | 3 | 13 | 0 | 0 | 0 |  | The part of `copyExponent α` in the `b`-th copy is `α b`. |

主張の材料（直接使う定義・構造体）：`CMLattice.LeastValLE`、`CMLattice.thetaProd`、`E`、`IsSharpnessLevel`、`K`、`Parameters`、`V₁₂`、`cmCurve`、`copyEmbedding`、`copyExponent`、`d`、`indicatorDatumAt`、`indicatorDatumNormMax`、`intVacuum`、`resolutionForms`、`twelveTaylorAt`、`vacuumScale`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.Space.smul_apply`（Weil.Construction.AdelicRepresentation、閉包 926）、`New.CMType.toIsCMField`（General.NumberTheory.NumberFieldEmbeddings、閉包 4）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）、`New.isIntegral_rat`（General.NumberTheory.NumberFieldEmbeddings、閉包 1）

### 閉包の Lib（フォルダごと）

| フォルダ | 宣言 |
|---|---:|
| `Lib.Weil.Construction` | 287 |
| `Lib.CM.Integrality` | 275 |
| `Lib.ClassField.Places` | 257 |
| `Lib.Adelic.FiniteAdeles` | 188 |
| `Lib.CM.Sigma` | 152 |
| `Lib.Adelic.HermitianIsometries` | 149 |
| `Lib.General.NumberTheory` | 130 |
| `Lib.Weil.HeisenbergRepresentation` | 120 |
| `Lib.Adelic.Unitary` | 115 |
| `Lib.General.Groups` | 112 |
| `Lib.Weil.ThetaExpansions` | 108 |
| `Lib.CM.FormalGroup` | 107 |
| `Lib.ClassField.GaloisCohomology` | 104 |
| `Lib.General.LinearAlgebra` | 97 |
| `Lib.ClassField.Global` | 95 |

