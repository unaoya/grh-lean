## grh-snapshot：④ 鋭さの部品

根 `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`（Derivatives.Sharpness.BoundAttained:375、77 行）。Sharpness.

閉包：New の宣言 728（行数 7695）、Lib の宣言 3063。

### 根が直接使う部品

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `norm_map_mul_intVacuum_le` | Derivatives.Sharpness.BoundAttained:327 | 45 | 274 | 2024 | 2548 | 10 | 270 | `Lib.Weil.MixedModel`（158）、`Lib.Weil.Construction`（38）、`Lib.Adelic.Unitary`（28）、`Lib.General.Groups`（14） | Let `D` be admissible data for the parameters `P`, with CM field `E = D.E`, whose `f = D.f` infinite places form `D.Φ`. |
| `exists_le_norm_coeff_indicatorDatum` | Derivatives.Sharpness.BoundAttained:276 | 50 | 196 | 1880 | 2511 | 16 | 90 | `Lib.Weil.DualPair`（37）、`Lib.Weil.MixedModel`（34）、`Lib.Weil.Construction`（12）、`Lib.General.Analysis`（2） | Reduction to the curve. |
| `leastValLE_twelve` | Derivatives.Sharpness.Cases:680 | 18 | 540 | 5428 | 1886 | 329 | 256 | `Lib.CM.FormalGroup`（129）、`Lib.General.Algebra`（57）、`Lib.CM.Integrality`（55）、`Lib.General.NumberTheory`（11） | Let `w` be a tight frame of length `M = D.M` with multiplicities `c` such that the form of `w i₀` has unit coefficients, and let `l` be a degree between the weights `κ(τ) = D.weight τ` and `κ(τ) + x ^ 42`. |
| `exists_intVacuum_ne_zero` | Derivatives.Vacuum.IntegralVacuum:449 | 9 | 157 | 1424 | 2264 | 4 | 2 | `Lib.Weil.Construction`（1）、`Lib.Adelic.QuotientMeasure`（1） | For a standard space `V`, there is a finite adelic vector `x` such that the integral vacuum `intVacuum V` is nonzero at the point `finVec x`. |
| `levelFrame_spec` | Derivatives.Vacuum.ShortVectors:890 | 29 | 270 | 2155 | 1612 | 84 | 1 | `Lib.General.LinearAlgebra`（1） | Let `D` be data for the parameters `P` (a `Data P`), with field `E = D.E = P.E s` for the exponent `s = D.towerExp`, weight `b = D.b`, and `f = D.f` the number of infinite places of `E`. |
| `weight_add_x_pow_le_two_mul_b` | Reduction.Data.LevelAndTwists:76 | 4 | 102 | 521 | 295 | 0 | 0 |  | The weight `κ = D.weight σ` satisfies `κ + x⁴² ≤ 2 b`, for the scales `x ≤ b`. |
| `lossProduct_ne_zero` | Derivatives.Sharpness.NearPairs:241 | 1 | 53 | 322 | 295 | 0 | 0 |  |  |
| `norm_natCast_prod_eq_rpow_neg_sum` | Derivatives.Sharpness.BoundAttained:122 | 7 | 1 | 7 | 3 | 1 | 0 |  | The `p`-adic norm of a product of nonzero natural numbers is `p` to minus the sum of their valuations. |

主張の材料（直接使う定義・構造体）：`CMLattice.LeastValLE`、`Data`、`E`、`E`、`HasUnitLinearForm`、`IsNearWeights`、`M`、`Parameters`、`b`、`cmCurve`、`d`、`f`、`indicatorDatum`、`intVacuum`、`k`、`levelFrameCopies`、`levelFrameIndex`、`levelFrameVector`、`levelUnitIndex`、`localPrimeSumTotal`、`lossProduct`、`m`、`orbitFrameIndex`、`orbitFramePair`、`pairedOrbitIndex`、`piM`、`q₁`、`q₁`、`resolutionForms`、`towerExp`、`twelveSpace`、`twelveTaylor`、`vacuumScale`、`weight`、`x`、`Φ`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.instIsStdProdHomStdSpace`（Weil.Construction.ThetaJets、閉包 100）、`New.Variety.IsAbsIntegrallyClosedLocal.toIsLocalRing`（General.Algebra.AbsIntegrallyClosed、閉包 5）、`New.Variety.instIsAbsIntegrallyClosedLocal`（Cohomology.Etale.Basic、閉包 4）、`New.CMType.toNumberField`（Adelic.Adeles.Basic、閉包 3）

### 部品 `leastValLE_twelve` の部品

（Derivatives.Sharpness.Cases:680、18 行。閉包：New 540、Lib 1886）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `leastValLE_twelve_localPrimeSumTotal_of_le` | Derivatives.Sharpness.Cases:618 | 61 | 524 | 5184 | 1884 | 58 | 2 | `Lib.CM.FormalGroup`（2） | Let `D` be admissible data for the parameters `P`, with the CM field `E = D.E` and its places `τ ∈ D.Φ`, and `p ≤ k = D.k` a prime that does not split in `ℚ(√-d)`, `d = P.d`, with `ℂ` read in `ℂ_p` by the homomorphism `ιₚ` of `PadicPlace p` |
| `leastValLE_twelve_of_lt` | Derivatives.Sharpness.Cases:544 | 39 | 457 | 4465 | 1864 | 13 | 1 | `Lib.CM.FormalGroup`（1） | Let `D` be admissible data for the parameters `P` and `p` a prime above `k = D.k = r + 1 - m` that is inert in `ℚ(√-d)`, `d = P.d`. |
| `leastValLE_twelve_of_split` | Derivatives.Sharpness.Cases:526 | 17 | 160 | 1437 | 1781 | 1 | 1 | `Lib.CM.FormalGroup`（1） | Let `D` be admissible data for the parameters `P`, `p` a prime that splits in `ℚ(√-d)` (`d = P.d`), `w` vectors of `D.E` with multiplicities `c`, and suppose that the linear form of `w i₀` has unit coefficients in `ℂ_p` at all places `τ ∈ D |
| `nat_le_of_hasLogBound` | Reduction.Data.Magnitudes:425 | 7 | 54 | 351 | 295 | 0 | 0 |  | If natural numbers `A`, `B` satisfy `A ≤ exp l`, `exp l' ≤ B` and `l < l'`, then `A ≤ B`. |
| `scale_inequalities` | Reduction.Data.Magnitudes:78 | 11 | 54 | 326 | 295 | 0 | 0 |  | The five inequalities between the scales of the data, as one statement. |
| `hasLogBound_natCast` | Reduction.Data.Magnitudes:219 | 10 | 52 | 336 | 295 | 0 | 0 |  | A non-zero natural number `A` lies between `exp 0` and `exp A`. |
| `le_constantBound` | Reduction.Data.Magnitudes:57 | 20 | 16 | 78 | 236 | 0 | 0 |  | The constant `P.constantBound`, which bounds the constants that depend only on the parameters `P` (a modulus `q₀ = P.q₀` and a prime `d = P.d`), is at least each of the four numbers `64`, `q₀`, `d` and the totient `φ q₀`. |
| `CMLattice.LeastValLE.mono` | Derivatives.Sharpness.LeastValuation:282 | 8 | 3 | 30 | 204 | 0 | 0 |  | If `val_n(ν) ≤ r` and `r ≤ r'`, then `val_n(ν) ≤ r'`, where `val_n(ν)` is the least valuation of a coefficient of degree `ν` in a product `∏ (H_c Θ)(z_c)` over `n` copies of the variables. |
| `chiK_eq_neg_one_of_ne` | Derivatives.Sharpness.Cases:584 | 4 | 1 | 4 | 2 | 1 | 0 |  | For primes `p ≠ d`, the Legendre symbol `chiK d p = (p / d)` is `-1` unless it is `1`. |

主張の材料（直接使う定義・構造体）：`CMLattice.LeastValLE`、`Data`、`E`、`E`、`IsNearWeights`、`M`、`Parameters`、`cmCurve`、`constantBound`、`d`、`k`、`localPrimeSumTotal`、`logB`、`logX`、`logX₁`、`lossProduct`、`q₀`、`resolutionForms`、`towerExp`、`Φ`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.PrimeSevenModEight.toFact`（General.NumberTheory.ImaginaryQuadraticField、閉包 2）、`New.QuadField.instFactEqNatHModOfNatOfPrimeSevenModEight`（General.NumberTheory.ImaginaryQuadraticField、閉包 2）、`New.QuadField.instNeZeroNat`（General.NumberTheory.ImaginaryQuadraticField、閉包 1）

### 部品 `exists_le_norm_coeff_indicatorDatum` の部品

（Derivatives.Sharpness.BoundAttained:276、50 行。閉包：New 196、Lib 2511）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `exists_integral_isThetaFunction_twelveTaylor_eq` | Derivatives.Sharpness.BoundAttained:158 | 61 | 155 | 1365 | 2372 | 41 | 381 | `Lib.CM.Integrality`（105）、`Lib.CM.Sigma`（77）、`Lib.CM.GoodReduction`（40）、`Lib.CM.KroneckerLimit`（24） | Let `D` be admissible data for the parameters `P`, with `K = P.K = ℚ(√-d)` and `E = D.E` the cyclotomic extension `P.E D.towerExp` of `K`; `D.Φ` is the set of its infinite places `τ`. |
| `exists_norm_le_norm_indicatorDatum` | Derivatives.Sharpness.BoundAttained:220 | 55 | 117 | 824 | 2079 | 5 | 101 | `Lib.Weil.DualPair`（37）、`Lib.Weil.MixedModel`（36）、`Lib.Weil.Construction`（21）、`Lib.General.Analysis`（2） | Let `D` be admissible data for the parameters `P`, with CM field `E = D.E` over `K = P.K`, and let `F` lie in `𝒮 D.twelveSpace`, the Heisenberg model of functions on the adelic `12 × 1` matrices over `E`. |
| `CMLattice.LeastValLE.exists_monomial` | Derivatives.Sharpness.LeastValuation:361 | 28 | 4 | 80 | 205 | 3 | 4 | `Lib.CM.Integrality`（4） | Let `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j`. |
| `coeff_prod_rename_copyEmbedding` | Derivatives.Sharpness.BoundAttained:73 | 24 | 4 | 37 | 0 | 1 | 0 |  | The coefficient at `copyExponent α` of a product of series, each in the variables of its own copy, is the product of the coefficients at the exponents `α b` of the copies. |
| `copyExponent_apply` | Derivatives.Sharpness.BoundAttained:66 | 6 | 3 | 13 | 0 | 0 | 0 |  | The part of `copyExponent α` in the `b`-th copy is `α b`. |

主張の材料（直接使う定義・構造体）：`CMLattice.LeastValLE`、`CMLattice.thetaProd`、`Data`、`E`、`E`、`K`、`M`、`Parameters`、`cmCurve`、`copyEmbedding`、`copyExponent`、`d`、`f`、`indicatorDatum`、`intVacuum`、`piM`、`piMBar`、`resolutionForms`、`towerExp`、`twelveSpace`、`twelveTaylor`、`vacuumScale`、`Φ`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.Space.smul_apply`（Weil.Construction.AdelicRepresentation、閉包 891）、`New.CMType.toNumberField`（Adelic.Adeles.Basic、閉包 3）、`New.isIntegral_rat`（General.NumberTheory.NumberFieldEmbeddings、閉包 1）

### 閉包の Lib（フォルダごと）

| フォルダ | 宣言 |
|---|---:|
| `Lib.Weil.Construction` | 491 |
| `Lib.Adelic.Adeles` | 275 |
| `Lib.ClassField.Places` | 241 |
| `Lib.Weil.MixedModel` | 203 |
| `Lib.CM.Integrality` | 164 |
| `Lib.CM.Sigma` | 151 |
| `Lib.CM.FormalGroup` | 145 |
| `Lib.Adelic.Unitary` | 114 |
| `Lib.ClassField.GaloisCohomology` | 113 |
| `Lib.General.LinearAlgebra` | 104 |
| `Lib.General.NumberTheory` | 98 |
| `Lib.General.Algebra` | 92 |
| `Lib.Shimura.ComplexTheta` | 90 |
| `Lib.ClassField.Global` | 88 |
| `Lib.General.Groups` | 84 |

