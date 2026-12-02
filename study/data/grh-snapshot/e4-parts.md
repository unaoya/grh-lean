## grh-snapshot：④ 鋭さの部品

根 `sharpnessVacuumScale_spec`（JetEstimates.Sharpness.BoundAttained:441、80 行）。Sharpness.

閉包：New の宣言 774（行数 8154）、Lib の宣言 3233。

### 根が直接使う部品

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `norm_map_mul_intVacuum_le` | JetEstimates.Sharpness.BoundAttained:387 | 45 | 281 | 2096 | 2681 | 12 | 305 | `Lib.Weil.MixedModel`（170）、`Lib.Adelic.HermitianIsometries`（28）、`Lib.Weil.Construction`（25）、`Lib.Adelic.Unitary`（19） | Let `D` be admissible data for the parameters `P`, with CM field `E = D.E`, whose `f = D.f` infinite places form `D.Φ`. |
| `exists_le_norm_coeff_indicatorDatum` | JetEstimates.Sharpness.BoundAttained:330 | 56 | 214 | 2088 | 2627 | 24 | 100 | `Lib.Weil.DualPair`（42）、`Lib.Weil.Construction`（40）、`Lib.Weil.MixedModel`（8）、`Lib.General.Analysis`（5） | Reduction to the curve. |
| `leastValLE_twelve` | JetEstimates.Sharpness.Cases:671 | 18 | 575 | 5715 | 2018 | 356 | 276 | `Lib.CM.FormalGroup`（107）、`Lib.CM.Integrality`（97）、`Lib.General.Algebra`（54）、`Lib.General.NumberTheory`（10） | Let `w` be a tight frame of length `M = D.M` with multiplicities `c` such that the form of `w i₀` has unit coefficients, and let `l` be a degree between the weights `κ(τ) = D.weight τ` and `κ(τ) + x ^ 42`. |
| `levelFrame_spec` | ThetaFunction.Vacuum.ShortVectors:894 | 29 | 270 | 2148 | 1723 | 84 | 1 | `Lib.General.LinearAlgebra`（1） | Let `D` be data for the parameters `P` (a `Data P`), with field `E = D.E = P.E s` for the exponent `s = D.towerExp`, weight `b = D.b`, and `f = D.f` the number of infinite places of `E`. |
| `weight_add_x_pow_le_two_mul_b` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:77 | 4 | 102 | 519 | 297 | 0 | 0 |  | The weight `κ = D.weight σ` satisfies `κ + x⁴² ≤ 2 b`, for the scales `x ≤ b`. |
| `lossProduct_ne_zero` | NumberTheory.Size.NearPairs:214 | 1 | 53 | 320 | 292 | 0 | 0 |  |  |
| `norm_natCast_prod_eq_rpow_neg_sum` | JetEstimates.Sharpness.BoundAttained:124 | 7 | 1 | 7 | 3 | 1 | 0 |  | The `p`-adic norm of a product of nonzero natural numbers is `p` to minus the sum of their valuations. |

主張の材料（直接使う定義・構造体）：`CMLattice.LeastValLE`、`Data`、`E`、`E`、`HasUnitLinearForm`、`IsNearWeights`、`M`、`Parameters`、`b`、`cmCurve`、`d`、`f`、`indicatorDatum`、`intVacuum`、`k`、`levelFrameCopies`、`levelFrameIndex`、`levelFrameVector`、`levelUnitIndex`、`localPrimeSumTotal`、`lossProduct`、`m`、`orbitFrameIndex`、`orbitFramePair`、`pairedOrbitIndex`、`piM`、`q₁`、`q₁`、`resolutionForms`、`sharpnessVacuumScale`、`towerExp`、`twelveSpace`、`twelveTaylor`、`vacuumScale`、`weight`、`x`、`Φ`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.Variety.IsAbsIntegrallyClosedLocal.toIsLocalRing`（General.Algebra.AbsIntegrallyClosed、閉包 5）、`New.Variety.instIsAbsIntegrallyClosedLocal`（General.Algebra.AbsIntegrallyClosedLocalInstances、閉包 4）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 部品 `leastValLE_twelve` の部品

（JetEstimates.Sharpness.Cases:671、18 行。閉包：New 575、Lib 2018）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `leastValLE_twelve_localPrimeSumTotal_of_le` | JetEstimates.Sharpness.Cases:610 | 60 | 557 | 5457 | 2016 | 58 | 2 | `Lib.CM.FormalGroup`（2） | Let `D` be admissible data for the parameters `P`, with the CM field `E = D.E` and its places `τ ∈ D.Φ`, and `p ≤ k = D.k` a prime that does not split in `ℚ(√-d)`, `d = P.d`, with `ℂ` read in `ℂ_p` by the homomorphism `ιₚ` of `PadicPlace p` |
| `leastValLE_twelve_of_lt` | JetEstimates.Sharpness.Cases:536 | 39 | 480 | 4657 | 1996 | 13 | 1 | `Lib.CM.FormalGroup`（1） | Let `D` be admissible data for the parameters `P` and `p` a prime above `k = D.k = r + 1 - m` that is inert in `ℚ(√-d)`, `d = P.d`. |
| `leastValLE_twelve_of_split` | JetEstimates.Sharpness.Cases:518 | 17 | 167 | 1513 | 1907 | 1 | 1 | `Lib.CM.FormalGroup`（1） | Let `D` be admissible data for the parameters `P`, `p` a prime that splits in `ℚ(√-d)` (`d = P.d`), `w` vectors of `D.E` with multiplicities `c`, and suppose that the linear form of `w i₀` has unit coefficients in `ℂ_p` at all places `τ ∈ D |
| `nat_le_of_hasLogBound` | Setting.Magnitudes:436 | 7 | 54 | 349 | 292 | 2 | 0 |  | If natural numbers `A`, `B` satisfy `A ≤ exp l`, `exp l' ≤ B` and `l < l'`, then `A ≤ B`. |
| `scale_inequalities` | Setting.Magnitudes:82 | 11 | 54 | 324 | 292 | 0 | 0 |  | The five inequalities between the scales of the data, as one statement. |
| `hasLogBound_natCast` | Setting.Magnitudes:230 | 10 | 52 | 334 | 292 | 0 | 0 |  | A non-zero natural number `A` lies between `exp 0` and `exp A`. |
| `le_constantBound` | Setting.Magnitudes:61 | 20 | 16 | 77 | 237 | 0 | 0 |  | The constant `P.constantBound`, which bounds the constants that depend only on the parameters `P` (a modulus `q₀ = P.q₀` and a prime `d = P.d`), is at least each of the four numbers `64`, `q₀`, `d` and the totient `φ q₀`. |
| `CMLattice.LeastValLE.mono` | ThetaFunction.FormalGroup.LeastValuation:363 | 8 | 3 | 30 | 205 | 0 | 0 |  | If `val_n(ν) ≤ r` and `r ≤ r'`, then `val_n(ν) ≤ r'`, where `val_n(ν)` is the least valuation of a coefficient of degree `ν` in a product `∏ (H_c Θ)(z_c)` over `n` copies of the variables. |
| `chiK_eq_neg_one_of_ne` | JetEstimates.Sharpness.Cases:576 | 4 | 1 | 4 | 2 | 1 | 0 |  | For primes `p ≠ d`, the Legendre symbol `chiK d p = (p / d)` is `-1` unless it is `1`. |

主張の材料（直接使う定義・構造体）：`CMLattice.LeastValLE`、`Data`、`E`、`E`、`IsNearWeights`、`M`、`Parameters`、`cmCurve`、`constantBound`、`d`、`k`、`localPrimeSumTotal`、`logB`、`logX`、`logX₁`、`lossProduct`、`q₀`、`resolutionForms`、`towerExp`、`Φ`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.QuadField.instFactEqNatHModOfNatOfPrimeSevenModEight`（General.NumberTheory.ImaginaryQuadraticField、閉包 2）、`New.PrimeSevenModEight.toFact`（General.NumberTheory.ImaginaryQuadraticField、閉包 2）、`New.QuadField.instNeZeroNat`（General.NumberTheory.ImaginaryQuadraticField、閉包 1）

### 部品 `exists_le_norm_coeff_indicatorDatum` の部品

（JetEstimates.Sharpness.BoundAttained:330、56 行。閉包：New 214、Lib 2627）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `exists_integral_isThetaFunction_twelveTaylor_eq` | JetEstimates.Sharpness.BoundAttained:207 | 59 | 157 | 1390 | 2479 | 43 | 394 | `Lib.CM.Integrality`（165）、`Lib.CM.Sigma`（78）、`Lib.CM.KroneckerLimit`（24）、`Lib.General.NumberTheory`（22） | Let `D` be admissible data for the parameters `P`, with `K = P.K = ℚ(√-d)` and `E = D.E` the cyclotomic extension `P.E D.towerExp` of `K`; `D.Φ` is the set of its infinite places `τ`. |
| `norm_le_norm_indicatorDatumMax` | JetEstimates.Sharpness.BoundAttained:267 | 62 | 119 | 835 | 2184 | 4 | 92 | `Lib.Weil.Construction`（42）、`Lib.Weil.DualPair`（32）、`Lib.Weil.MixedModel`（6）、`Lib.Weil.ThetaExpansions`（6） | Let `D` be admissible data for the parameters `P`, with CM field `E = D.E` over `K = P.K`, and let `F` lie in `𝒮 D.twelveSpace`, the Heisenberg model of functions on the adelic `12 × 1` matrices over `E`. |
| `indicatorDatumMaximizer_spec` | JetEstimates.Sharpness.BoundAttained:179 | 22 | 108 | 778 | 1518 | 2 | 0 |  | An order containing all residue classes gives a maximizer. |
| `CMLattice.LeastValLE.exists_monomial` | ThetaFunction.FormalGroup.LeastValuation:442 | 33 | 11 | 139 | 206 | 10 | 4 | `Lib.CM.Integrality`（4） | Let `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j`. |
| `coeff_prod_rename_copyEmbedding` | JetEstimates.Sharpness.BoundAttained:75 | 24 | 4 | 37 | 0 | 1 | 0 |  | The coefficient at `copyExponent α` of a product of series, each in the variables of its own copy, is the product of the coefficients at the exponents `α b` of the copies. |
| `copyExponent_apply` | JetEstimates.Sharpness.BoundAttained:68 | 6 | 3 | 13 | 0 | 0 | 0 |  | The part of `copyExponent α` in the `b`-th copy is `α b`. |

主張の材料（直接使う定義・構造体）：`CMLattice.LeastValLE`、`CMLattice.thetaProd`、`Data`、`E`、`E`、`K`、`M`、`Parameters`、`cmCurve`、`copyEmbedding`、`copyExponent`、`d`、`f`、`indicatorDatum`、`indicatorDatumMaximizer`、`indicatorDatumNormMax`、`intVacuum`、`piM`、`piMBar`、`resolutionForms`、`towerExp`、`twelveSpace`、`twelveTaylor`、`vacuumScale`、`Φ`、`Φ`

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

