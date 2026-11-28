## grh：④ 鋭さの部品

根 `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`（Derivatives.Sharpness.BoundAttained:371、73 行）。Sharpness.

閉包：New の宣言 676（行数 7373）、Lib の宣言 2989。

### 根が直接使う部品

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `leastValLE_twelve` | Derivatives.Sharpness.Cases:669 | 18 | 570 | 5980 | 2617 | 307 | 254 | `Lib.CM.FormalGroup`（127）、`Lib.General.Algebra`（57）、`Lib.CM.Integrality`（55）、`Lib.General.NumberTheory`（11） | Let `w` be a tight frame of length `M = D.M` with multiplicities `c` such that the form of `w i₀` has unit coefficients, and let `l` be a degree between the weights `κ(τ) = D.weight τ` and `κ(τ) + x ^ 42`. |
| `norm_map_mul_intVacuum_le` | Derivatives.Sharpness.BoundAttained:323 | 45 | 267 | 1951 | 2481 | 8 | 264 | `Lib.Weil.MixedModel`（155）、`Lib.Weil.Construction`（36）、`Lib.Adelic.Unitary`（27）、`Lib.General.Groups`（14） | Let `D` be admissible data for the parameters `P`, with CM field `E = D.E`, whose `f = D.f` infinite places form `D.Φ`. |
| `exists_isTightFrame` | Derivatives.Vacuum.ShortVectors:780 | 26 | 286 | 2625 | 2359 | 61 | 1 | `Lib.PadicComparison.Descent`（1） | Let `D` be data for the parameters `P` (a `Data P`), with field `E = D.E = P.E s` for the exponent `s = D.towerExp`, weight `b = D.b`, and `f = D.f` the number of infinite places of `E`. |
| `exists_le_norm_coeff_indicatorDatum` | Derivatives.Sharpness.BoundAttained:272 | 50 | 187 | 1835 | 2443 | 16 | 90 | `Lib.Weil.DualPair`（39）、`Lib.Weil.MixedModel`（34）、`Lib.Weil.Construction`（12）、`Lib.General.Analysis`（2） | Reduction to the curve. |
| `weight_add_x_pow_le_two_mul_b` | Reduction.Data.LevelAndTwists:72 | 4 | 206 | 1654 | 2203 | 0 | 0 |  | The weight `κ = D.weight σ` satisfies `κ + x⁴² ≤ 2 b`, for the scales `x ≤ b`. |
| `lossProduct_ne_zero` | Derivatives.Sharpness.NearPairs:237 | 1 | 156 | 1468 | 2203 | 0 | 0 |  |  |
| `exists_intVacuum_ne_zero` | Derivatives.Vacuum.IntegralVacuum:426 | 9 | 149 | 1381 | 2203 | 4 | 2 | `Lib.Weil.Construction`（1）、`Lib.Adelic.QuotientMeasure`（1） | For a standard space `V`, there is a finite adelic vector `x` such that the integral vacuum `intVacuum V` is nonzero at the point `finVec x`. |
| `norm_natCast_prod_eq_rpow_neg_sum` | Derivatives.Sharpness.BoundAttained:118 | 7 | 1 | 7 | 3 | 1 | 0 |  | The `p`-adic norm of a product of nonzero natural numbers is `p` to minus the sum of their valuations. |

主張の材料（直接使う定義・構造体）：`CMLattice.LeastValLE`、`Data`、`E`、`E`、`HasUnitLinearForm`、`IsNearWeights`、`M`、`Parameters`、`b`、`cmCurve`、`d`、`f`、`indicatorDatum`、`intVacuum`、`k`、`localPrimeSumTotal`、`lossProduct`、`m`、`piM`、`resolutionForms`、`towerExp`、`twelveSpace`、`twelveTaylor`、`vacuumScale`、`weight`、`x`、`Φ`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.instIsStdProdHomStdSpace`（Weil.Construction.ThetaJets、閉包 100）、`New.Variety.IsAbsIntegrallyClosedLocal.toIsLocalRing`（Cohomology.Etale.Basic、閉包 5）、`New.Variety.instIsAbsIntegrallyClosedLocal`（Cohomology.Etale.Basic、閉包 4）、`New.CMType.toNumberField`（Adelic.Adeles.Basic、閉包 3）

### 部品 `leastValLE_twelve` の部品

（Derivatives.Sharpness.Cases:669、18 行。閉包：New 570、Lib 2617）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `leastValLE_twelve_localPrimeSumTotal_of_le` | Derivatives.Sharpness.Cases:614 | 54 | 554 | 5736 | 2615 | 58 | 2 | `Lib.CM.FormalGroup`（2） | Let `D` be admissible data for the parameters `P`, with the CM field `E = D.E` and its places `τ ∈ D.Φ`, and `p ≤ k = D.k` a prime that does not split in `ℚ(√-d)`, `d = P.d`, with `ℂ` read in `ℂ_p` by the homomorphism `ιₚ` of `PadicPlace p` |
| `leastValLE_twelve_of_lt` | Derivatives.Sharpness.Cases:540 | 39 | 487 | 5026 | 2595 | 13 | 1 | `Lib.CM.FormalGroup`（1） | Let `D` be admissible data for the parameters `P` and `p` a prime above `k = D.k = r + 1 - m` that is inert in `ℚ(√-d)`, `d = P.d`. |
| `leastValLE_twelve_of_split` | Derivatives.Sharpness.Cases:522 | 17 | 209 | 2148 | 2518 | 1 | 1 | `Lib.CM.FormalGroup`（1） | Let `D` be admissible data for the parameters `P`, `p` a prime that splits in `ℚ(√-d)` (`d = P.d`), `w` vectors of `D.E` with multiplicities `c`, and suppose that the linear form of `w i₀` has unit coefficients in `ℂ_p` at all places `τ ∈ D |
| `nat_le_of_hasLogBound` | Reduction.Data.Magnitudes:410 | 2 | 160 | 1485 | 2203 | 0 | 0 |  | If natural numbers `A`, `B` satisfy `A ≤ exp l`, `exp l' ≤ B` and `l < l'`, then `A ≤ B`. |
| `scale_inequalities` | Reduction.Data.Magnitudes:74 | 11 | 157 | 1472 | 2203 | 0 | 0 |  | The five inequalities between the scales of the data, as one statement. |
| `hasLogBound_natCast` | Reduction.Data.Magnitudes:214 | 10 | 155 | 1482 | 2203 | 0 | 0 |  | A non-zero natural number `A` lies between `exp 0` and `exp A`. |
| `le_constantBound` | Reduction.Data.Magnitudes:53 | 20 | 143 | 1353 | 2203 | 0 | 0 |  | The constant `P.constantBound`, which bounds the constants that depend only on the parameters `P` (a modulus `q₀ = P.q₀` and a prime `d = P.d`), is at least each of the four numbers `64`, `q₀`, `d` and the totient `φ q₀`. |
| `CMLattice.LeastValLE.mono` | Derivatives.Sharpness.LeastValuation:278 | 8 | 3 | 30 | 204 | 0 | 0 |  | If `val_n(ν) ≤ r` and `r ≤ r'`, then `val_n(ν) ≤ r'`, where `val_n(ν)` is the least valuation of a coefficient of degree `ν` in a product `∏ (H_c Θ)(z_c)` over `n` copies of the variables. |
| `chiK_eq_neg_one_of_ne` | Derivatives.Sharpness.Cases:580 | 4 | 1 | 4 | 2 | 1 | 0 |  | For primes `p ≠ d`, the Legendre symbol `chiK d p = (p / d)` is `-1` unless it is `1`. |

主張の材料（直接使う定義・構造体）：`CMLattice.LeastValLE`、`Data`、`E`、`E`、`IsNearWeights`、`M`、`Parameters`、`cmCurve`、`constantBound`、`d`、`k`、`localPrimeSumTotal`、`logB`、`logX`、`logX₁`、`lossProduct`、`q₀`、`resolutionForms`、`towerExp`、`Φ`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.PrimeSevenModEight.toFact`（General.NumberTheory.ImaginaryQuadraticField、閉包 2）、`New.QuadField.instFactEqNatHModOfNatOfPrimeSevenModEight`（General.NumberTheory.ImaginaryQuadraticField、閉包 2）、`New.QuadField.instNeZeroNat`（General.NumberTheory.ImaginaryQuadraticField、閉包 1）

### 部品 `exists_le_norm_coeff_indicatorDatum` の部品

（Derivatives.Sharpness.BoundAttained:272、50 行。閉包：New 187、Lib 2443）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `exists_integral_isThetaFunction_twelveTaylor_eq` | Derivatives.Sharpness.BoundAttained:154 | 61 | 174 | 1607 | 2342 | 9 | 130 | `Lib.CM.Integrality`（43）、`Lib.CM.KroneckerLimit`（24）、`Lib.CM.FormalGroup`（18）、`Lib.General.NumberTheory`（14） | Let `D` be admissible data for the parameters `P`, with `K = P.K = ℚ(√-d)` and `E = D.E` the cyclotomic extension `P.E D.towerExp` of `K`; `D.Φ` is the set of its infinite places `τ`. |
| `exists_norm_le_norm_indicatorDatum` | Derivatives.Sharpness.BoundAttained:216 | 55 | 167 | 1546 | 2308 | 4 | 97 | `Lib.Weil.DualPair`（39）、`Lib.Weil.MixedModel`（36）、`Lib.Weil.Construction`（17）、`Lib.General.Analysis`（2） | Let `D` be admissible data for the parameters `P`, with CM field `E = D.E` over `K = P.K`, and let `F` lie in `𝒮 D.twelveSpace`, the Heisenberg model of functions on the adelic `12 × 1` matrices over `E`. |
| `CMLattice.LeastValLE.exists_monomial` | Derivatives.Sharpness.LeastValuation:357 | 28 | 4 | 80 | 205 | 3 | 4 | `Lib.CM.Integrality`（4） | Let `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j`. |
| `coeff_prod_rename_copyEmbedding` | Derivatives.Sharpness.BoundAttained:69 | 24 | 4 | 37 | 0 | 1 | 0 |  | The coefficient at `copyExponent α` of a product of series, each in the variables of its own copy, is the product of the coefficients at the exponents `α b` of the copies. |
| `copyExponent_apply` | Derivatives.Sharpness.BoundAttained:62 | 6 | 3 | 13 | 0 | 0 | 0 |  | The part of `copyExponent α` in the `b`-th copy is `α b`. |

主張の材料（直接使う定義・構造体）：`CMLattice.LeastValLE`、`CMLattice.thetaProd`、`Data`、`E`、`E`、`K`、`M`、`Parameters`、`cmCurve`、`copyEmbedding`、`copyExponent`、`d`、`f`、`indicatorDatum`、`intVacuum`、`piM`、`piMBar`、`resolutionForms`、`towerExp`、`twelveSpace`、`twelveTaylor`、`vacuumScale`、`Φ`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.Space.smul_apply`（Weil.Construction.AdelicRepresentation、閉包 823）、`New.CMType.toNumberField`（Adelic.Adeles.Basic、閉包 3）、`New.isIntegral_rat`（Adelic.Adeles.Basic、閉包 1）

### 閉包の Lib（フォルダごと）

| フォルダ | 宣言 |
|---|---:|
| `Lib.Weil.Construction` | 484 |
| `Lib.Adelic.Adeles` | 272 |
| `Lib.ClassField.Places` | 248 |
| `Lib.Weil.MixedModel` | 200 |
| `Lib.CM.Integrality` | 157 |
| `Lib.CM.Sigma` | 155 |
| `Lib.CM.FormalGroup` | 145 |
| `Lib.Adelic.Unitary` | 116 |
| `Lib.ClassField.GaloisCohomology` | 115 |
| `Lib.Shimura.ComplexTheta` | 99 |
| `Lib.ClassField.Global` | 91 |
| `Lib.General.NumberTheory` | 83 |
| `Lib.General.Algebra` | 82 |
| `Lib.General.Groups` | 77 |
| `Lib.ClassField.HeckeL` | 76 |

