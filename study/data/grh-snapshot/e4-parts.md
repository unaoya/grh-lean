## grh-snapshot：④ 鋭さの部品

根 `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`（Derivatives.Sharpness.BoundAttained:527、14 行）。The sharpness scale at some finite point with nonzero integral vacuum.

閉包：New の宣言 771（行数 8212）、Lib の宣言 3236。

### 根が直接使う部品

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `sharpnessVacuumScale_spec` | Derivatives.Sharpness.BoundAttained:446 | 80 | 766 | 8166 | 3234 | 612 | 873 | `Lib.Weil.MixedModel`（178）、`Lib.CM.Integrality`（169）、`Lib.CM.FormalGroup`（107）、`Lib.Weil.Construction`（74） | Sharpness. |
| `exists_intVacuum_ne_zero` | Derivatives.Vacuum.IntegralVacuum:549 | 9 | 158 | 1464 | 2363 | 4 | 2 | `Lib.Weil.Construction`（1）、`Lib.Adelic.QuotientMeasure`（1） | For a standard space `V`, there is a finite adelic vector `x` such that the integral vacuum `intVacuum V` is nonzero at the point `finVec x`. |

主張の材料（直接使う定義・構造体）：`Data`、`E`、`E`、`Parameters`、`b`、`f`、`indicatorDatum`、`intVacuum`、`k`、`localPrimeSumTotal`、`m`、`piM`、`sharpnessVacuumScale`、`towerExp`、`twelveSpace`、`twelveTaylor`、`vacuumScale`、`weight`、`x`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.instIsStdProdHomStdSpace`（Weil.ThetaExpansions.ThetaJets、閉包 102）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 部品 `leastValLE_twelve` の部品

（Derivatives.Sharpness.Cases:673、18 行。閉包：New 572、Lib 2019）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `leastValLE_twelve_localPrimeSumTotal_of_le` | Derivatives.Sharpness.Cases:611 | 61 | 556 | 5503 | 2017 | 58 | 2 | `Lib.CM.FormalGroup`（2） | Let `D` be admissible data for the parameters `P`, with the CM field `E = D.E` and its places `τ ∈ D.Φ`, and `p ≤ k = D.k` a prime that does not split in `ℚ(√-d)`, `d = P.d`, with `ℂ` read in `ℂ_p` by the homomorphism `ιₚ` of `PadicPlace p` |
| `leastValLE_twelve_of_lt` | Derivatives.Sharpness.Cases:537 | 39 | 479 | 4692 | 1997 | 13 | 1 | `Lib.CM.FormalGroup`（1） | Let `D` be admissible data for the parameters `P` and `p` a prime above `k = D.k = r + 1 - m` that is inert in `ℚ(√-d)`, `d = P.d`. |
| `leastValLE_twelve_of_split` | Derivatives.Sharpness.Cases:519 | 17 | 167 | 1530 | 1908 | 1 | 1 | `Lib.CM.FormalGroup`（1） | Let `D` be admissible data for the parameters `P`, `p` a prime that splits in `ℚ(√-d)` (`d = P.d`), `w` vectors of `D.E` with multiplicities `c`, and suppose that the linear form of `w i₀` has unit coefficients in `ℂ_p` at all places `τ ∈ D |
| `nat_le_of_hasLogBound` | Reduction.Data.Magnitudes:425 | 7 | 54 | 351 | 292 | 0 | 0 |  | If natural numbers `A`, `B` satisfy `A ≤ exp l`, `exp l' ≤ B` and `l < l'`, then `A ≤ B`. |
| `scale_inequalities` | Reduction.Data.Magnitudes:78 | 11 | 54 | 326 | 292 | 0 | 0 |  | The five inequalities between the scales of the data, as one statement. |
| `hasLogBound_natCast` | Reduction.Data.Magnitudes:219 | 10 | 52 | 336 | 292 | 0 | 0 |  | A non-zero natural number `A` lies between `exp 0` and `exp A`. |
| `le_constantBound` | Reduction.Data.Magnitudes:57 | 20 | 16 | 78 | 232 | 0 | 0 |  | The constant `P.constantBound`, which bounds the constants that depend only on the parameters `P` (a modulus `q₀ = P.q₀` and a prime `d = P.d`), is at least each of the four numbers `64`, `q₀`, `d` and the totient `φ q₀`. |
| `CMLattice.LeastValLE.mono` | Derivatives.Sharpness.LeastValuation:364 | 8 | 3 | 30 | 205 | 0 | 0 |  | If `val_n(ν) ≤ r` and `r ≤ r'`, then `val_n(ν) ≤ r'`, where `val_n(ν)` is the least valuation of a coefficient of degree `ν` in a product `∏ (H_c Θ)(z_c)` over `n` copies of the variables. |
| `chiK_eq_neg_one_of_ne` | Derivatives.Sharpness.Cases:577 | 4 | 1 | 4 | 2 | 1 | 0 |  | For primes `p ≠ d`, the Legendre symbol `chiK d p = (p / d)` is `-1` unless it is `1`. |

主張の材料（直接使う定義・構造体）：`CMLattice.LeastValLE`、`Data`、`E`、`E`、`IsNearWeights`、`M`、`Parameters`、`cmCurve`、`constantBound`、`d`、`k`、`localPrimeSumTotal`、`logB`、`logX`、`logX₁`、`lossProduct`、`q₀`、`resolutionForms`、`towerExp`、`Φ`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.QuadField.instFactEqNatHModOfNatOfPrimeSevenModEight`（General.NumberTheory.ImaginaryQuadraticField、閉包 2）、`New.PrimeSevenModEight.toFact`（General.NumberTheory.ImaginaryQuadraticField、閉包 2）、`New.QuadField.instNeZeroNat`（General.NumberTheory.ImaginaryQuadraticField、閉包 1）

### 部品 `exists_le_norm_coeff_indicatorDatum` の部品

（Derivatives.Sharpness.BoundAttained:333、57 行。閉包：New 210、Lib 2628）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `exists_integral_isThetaFunction_twelveTaylor_eq` | Derivatives.Sharpness.BoundAttained:209 | 59 | 157 | 1399 | 2480 | 43 | 394 | `Lib.CM.Integrality`（165）、`Lib.CM.Sigma`（78）、`Lib.CM.KroneckerLimit`（24）、`Lib.General.NumberTheory`（22） | Let `D` be admissible data for the parameters `P`, with `K = P.K = ℚ(√-d)` and `E = D.E` the cyclotomic extension `P.E D.towerExp` of `K`; `D.Φ` is the set of its infinite places `τ`. |
| `norm_le_norm_indicatorDatumMax` | Derivatives.Sharpness.BoundAttained:269 | 63 | 119 | 844 | 2185 | 4 | 92 | `Lib.Weil.Construction`（42）、`Lib.Weil.DualPair`（32）、`Lib.Weil.MixedModel`（6）、`Lib.Weil.ThetaExpansions`（6） | Let `D` be admissible data for the parameters `P`, with CM field `E = D.E` over `K = P.K`, and let `F` lie in `𝒮 D.twelveSpace`, the Heisenberg model of functions on the adelic `12 × 1` matrices over `E`. |
| `indicatorDatumMaximizer_spec` | Derivatives.Sharpness.BoundAttained:179 | 23 | 108 | 788 | 1519 | 2 | 0 |  | An order containing all residue classes gives a maximizer. |
| `CMLattice.LeastValLE.exists_monomial` | Derivatives.Sharpness.LeastValuation:443 | 34 | 11 | 145 | 206 | 10 | 4 | `Lib.CM.Integrality`（4） | Let `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j`. |
| `coeff_prod_rename_copyEmbedding` | Derivatives.Sharpness.BoundAttained:73 | 24 | 4 | 37 | 0 | 1 | 0 |  | The coefficient at `copyExponent α` of a product of series, each in the variables of its own copy, is the product of the coefficients at the exponents `α b` of the copies. |
| `copyExponent_apply` | Derivatives.Sharpness.BoundAttained:66 | 6 | 3 | 13 | 0 | 0 | 0 |  | The part of `copyExponent α` in the `b`-th copy is `α b`. |

主張の材料（直接使う定義・構造体）：`CMLattice.LeastValLE`、`CMLattice.thetaProd`、`Data`、`E`、`E`、`K`、`M`、`Parameters`、`cmCurve`、`copyEmbedding`、`copyExponent`、`d`、`f`、`indicatorDatum`、`indicatorDatumMaximizer`、`indicatorDatumNormMax`、`intVacuum`、`piM`、`piMBar`、`resolutionForms`、`towerExp`、`twelveSpace`、`twelveTaylor`、`vacuumScale`、`Φ`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.Space.smul_apply`（Weil.Construction.AdelicRepresentation、閉包 921）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）、`New.isIntegral_rat`（General.NumberTheory.NumberFieldEmbeddings、閉包 1）

### 閉包の Lib（フォルダごと）

| フォルダ | 宣言 |
|---|---:|
| `Lib.Weil.Construction` | 299 |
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

