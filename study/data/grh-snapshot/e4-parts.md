## grh-snapshot：④ 鋭さの部品

根 `sharpnessVacuumScale_spec`（JetEstimates.Sharpness.BoundAttained:193、29 行）。Sharpness.

閉包：New の宣言 787（行数 8201）、Lib の宣言 3233。

### 根が直接使う部品

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `sharpnessVacuumScale_spec_of_degreeConditions` | JetEstimates.Sharpness.BoundAttained:120 | 72 | 772 | 8051 | 3233 | 613 | 2941 | `Lib.Weil.Construction`（298）、`Lib.CM.Integrality`（266）、`Lib.ClassField.Places`（230）、`Lib.Adelic.FiniteAdeles`（186） | Sharpness with explicit local degree conditions and the multiplicative conjugate bound. |
| `IsDegreeInWeightInterval.toSharpnessDegreeConditions` | JetEstimates.Sharpness.Cases:75 | 7 | 147 | 728 | 292 | 11 | 0 |  | The uniform degree window supplies the local conditions for the sharpness argument. |
| `sharpnessVacuumConjugateBound_le` | JetEstimates.Sharpness.BoundAttained:84 | 35 | 133 | 719 | 292 | 3 | 0 |  | Degrees at most `2 b` give the numerical exponential bound. |

主張の材料（直接使う定義・構造体）：`Data`、`E`、`E`、`IsDegreeInWeightInterval`、`Parameters`、`SharpnessDegreeConditions`、`a`、`b`、`f`、`indicatorDatum`、`intVacuum`、`k`、`localPrimeSumTotal`、`logB`、`lossFactorCount`、`lossProduct`、`l₀`、`m`、`piM`、`sharpnessVacuumConjugateBound`、`sharpnessVacuumScale`、`towerExp`、`twelveSpace`、`twelveTaylor`、`vacuumScale`、`weight`、`x`、`x₁`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 部品 `leastValLE_twelve` の部品

（JetEstimates.Sharpness.Cases:474、17 行。閉包：New 565、Lib 2018）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `leastValLE_twelve_localPrimeSumTotal_of_le` | JetEstimates.Sharpness.Cases:403 | 70 | 546 | 5369 | 2016 | 89 | 2 | `Lib.CM.FormalGroup`（2） | Let `D` be admissible data for the parameters `P`, with the CM field `E = D.E` and its places `τ ∈ D.Φ`, and `p ≤ k = D.k` a prime that does not split in `ℚ(√-d)`, `d = P.d`, with `ℂ` read in `ℂ_p` by the homomorphism `ιₚ` of `PadicPlace p` |
| `leastValLE_twelve_of_lt` | JetEstimates.Sharpness.Cases:326 | 42 | 424 | 4394 | 1996 | 14 | 1 | `Lib.CM.FormalGroup`（1） | Let `D` be admissible data for the parameters `P` and `p` a prime above `k = D.k = r + 1 - m` that is inert in `ℚ(√-d)`, `d = P.d`. |
| `leastValLE_twelve_of_split` | JetEstimates.Sharpness.Cases:308 | 17 | 169 | 1522 | 1907 | 1 | 1 | `Lib.CM.FormalGroup`（1） | Let `D` be admissible data for the parameters `P`, `p` a prime that splits in `ℚ(√-d)` (`d = P.d`), `w` vectors of `D.E` with multiplicities `c`, and suppose that the linear form of `w i₀` has unit coefficients in `ℂ_p` at all places `τ ∈ D |
| `nat_le_of_hasLogBound` | Setting.Magnitudes:434 | 3 | 54 | 337 | 292 | 2 | 0 |  | If natural numbers `A`, `B` satisfy `A ≤ exp l`, `exp l' ≤ B` and `l < l'`, then `A ≤ B`. |
| `scale_inequalities` | Setting.Magnitudes:80 | 11 | 54 | 324 | 292 | 0 | 0 |  | The five inequalities between the scales of the data, as one statement. |
| `hasLogBound_natCast` | Setting.Magnitudes:228 | 10 | 52 | 334 | 292 | 0 | 0 |  | A non-zero natural number `A` lies between `exp 0` and `exp A`. |
| `le_constantBound` | Setting.Magnitudes:59 | 20 | 16 | 77 | 232 | 0 | 0 |  | The constant `P.constantBound`, which bounds the constants that depend only on the parameters `P` (a modulus `q₀ = P.q₀` and a prime `d = P.d`), is at least each of the four numbers `64`, `q₀`, `d` and the totient `φ q₀`. |
| `CMLattice.LeastValLE.mono` | ThetaFunction.FormalGroup.LeastValuation:363 | 8 | 3 | 30 | 205 | 0 | 0 |  | If `val_n(ν) ≤ r` and `r ≤ r'`, then `val_n(ν) ≤ r'`, where `val_n(ν)` is the least valuation of a coefficient of degree `ν` in a product `∏ (H_c Θ)(z_c)` over `n` copies of the variables. |
| `chiK_eq_neg_one_of_ne` | JetEstimates.Sharpness.Cases:369 | 4 | 1 | 4 | 2 | 1 | 0 |  | For primes `p ≠ d`, the Legendre symbol `chiK d p = (p / d)` is `-1` unless it is `1`. |

主張の材料（直接使う定義・構造体）：`CMLattice.LeastValLE`、`Data`、`E`、`E`、`M`、`Parameters`、`SharpnessDegreeConditions`、`cmCurve`、`constantBound`、`d`、`k`、`localPrimeSumTotal`、`logB`、`logX`、`logX₁`、`lossProduct`、`q₀`、`resolutionForms`、`towerExp`、`Φ`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.QuadField.instFactEqNatHModOfNatOfPrimeSevenModEight`（General.NumberTheory.ImaginaryQuadraticField、閉包 2）、`New.PrimeSevenModEight.toFact`（General.NumberTheory.ImaginaryQuadraticField、閉包 2）、`New.QuadField.instNeZeroNat`（General.NumberTheory.ImaginaryQuadraticField、閉包 1）

### 部品 `exists_le_norm_coeff_indicatorDatum` の部品

（JetEstimates.Sharpness.IndicatorValuations:202、52 行。閉包：New 214、Lib 2627）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `exists_integral_isThetaFunction_twelveTaylor_eq` | JetEstimates.Sharpness.IndicatorValuations:83 | 59 | 159 | 1409 | 2479 | 44 | 394 | `Lib.CM.Integrality`（165）、`Lib.CM.Sigma`（78）、`Lib.CM.KroneckerLimit`（24）、`Lib.General.NumberTheory`（22） | Let `D` be admissible data for the parameters `P`, with `K = P.K = ℚ(√-d)` and `E = D.E` the cyclotomic extension `P.E D.towerExp` of `K`; `D.Φ` is the set of its infinite places `τ`. |
| `norm_le_norm_indicatorDatumMax` | JetEstimates.Sharpness.IndicatorValuations:143 | 58 | 120 | 837 | 2184 | 5 | 92 | `Lib.Weil.Construction`（42）、`Lib.Weil.DualPair`（32）、`Lib.Weil.MixedModel`（6）、`Lib.Weil.ThetaExpansions`（6） | For a complex linear form `L` on `𝒮 D.twelveSpace`, the norm of `ιₚ (M ^ (12 f) * L F * vacElem (finVec y))` is at most `indicatorDatumNormMax D 𝔪 L`. |
| `exists_norm_eq_indicatorDatumNormMax` | JetEstimates.Sharpness.IndicatorValuations:69 | 8 | 107 | 758 | 1518 | 1 | 0 |  | The maximum `indicatorDatumNormMax` is attained at a residue class. |
| `CMLattice.LeastValLE.exists_monomial` | ThetaFunction.FormalGroup.LeastValuation:442 | 33 | 11 | 139 | 206 | 10 | 4 | `Lib.CM.Integrality`（4） | Let `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j`. |
| `coeff_prod_rename_copyEmbedding` | JetEstimates.Sharpness.PowerSeriesCopies:42 | 31 | 4 | 44 | 0 | 1 | 0 |  | The coefficient at `copyExponent α` of a product of series, each in the variables of its own copy, is the product of the coefficients at the exponents `α b` of the copies. |
| `copyExponent_apply` | JetEstimates.Sharpness.PowerSeriesCopies:35 | 6 | 3 | 13 | 0 | 0 | 0 |  | The part of `copyExponent α` in the `b`-th copy is `α b`. |

主張の材料（直接使う定義・構造体）：`CMLattice.LeastValLE`、`CMLattice.thetaProd`、`Data`、`E`、`E`、`K`、`M`、`Parameters`、`cmCurve`、`copyEmbedding`、`copyExponent`、`d`、`f`、`indicatorDatum`、`indicatorDatumNormMax`、`intVacuum`、`piM`、`piMBar`、`resolutionForms`、`towerExp`、`twelveSpace`、`twelveTaylor`、`vacuumScale`、`Φ`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.Space.smul_apply`（Weil.Construction.AdelicRepresentation、閉包 920）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）、`New.isIntegral_rat`（General.NumberTheory.NumberFieldEmbeddings、閉包 1）

### 閉包の Lib（フォルダごと）

| フォルダ | 宣言 |
|---|---:|
| `Lib.Weil.Construction` | 298 |
| `Lib.CM.Integrality` | 275 |
| `Lib.ClassField.Places` | 257 |
| `Lib.Adelic.FiniteAdeles` | 187 |
| `Lib.Weil.MixedModel` | 179 |
| `Lib.CM.Sigma` | 152 |
| `Lib.General.NumberTheory` | 130 |
| `Lib.Weil.HeisenbergRepresentation` | 123 |
| `Lib.ClassField.GaloisCohomology` | 120 |
| `Lib.Weil.ThetaExpansions` | 108 |
| `Lib.CM.FormalGroup` | 107 |
| `Lib.Adelic.Unitary` | 102 |
| `Lib.General.LinearAlgebra` | 99 |
| `Lib.ClassField.Global` | 95 |
| `Lib.General.Algebra` | 92 |

