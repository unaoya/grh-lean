## grh-snapshot：④ の証明（New の部分）

根 `New.Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`（New.Derivatives.Sharpness.BoundAttained:375）。閉包：New の宣言 730（定理 569、行数の合計 7755）、Lib の宣言 3275、New のモジュール：`Derivatives.Divisibility.NormalForm`、`Derivatives.Field.ChosenPlaces`、`Derivatives.Field.PrimeDecomposition`、`Derivatives.Field.WeilData`、`Derivatives.FormalGroup.Exponent`、`Derivatives.FormalGroup.FrobeniusCongruence`、`Derivatives.FormalGroup.Resolution`、`Derivatives.FormalGroup.ThetaProducts`、`Derivatives.Sharpness.BoundAttained`、`Derivatives.Sharpness.Cases`、`Derivatives.Sharpness.Couplings`、`Derivatives.Sharpness.LeastValuation`、`Derivatives.Sharpness.NearPairs`、`Derivatives.Sharpness.OneCurve`、`Derivatives.Vacuum.IntegralVacuum`、`Derivatives.Vacuum.ShortVectors`、`Derivatives.Vacuum.TightFrames`、`OneLift.ComparisonOperator.ExchangeData`、`OneLift.ComparisonOperator.ThreeExchanges`、`Reduction.Data.AdmissibleData`、`Reduction.Data.FieldsAndPlaces`、`Reduction.Data.LevelAndTwists`、`Reduction.Data.Magnitudes`、`Reduction.Data.Sizes`、`UpperBound.Objects.Columns`、`UpperBound.Objects.LabelsAndIndexTypes`、`UpperBound.Size.ShortColumns`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["Exponent：Step 2: the functional equation"]
    d3["exists_functional_equation_exponentSeries"]
    d6["exists_smul_negLogThetaPart_sub_rescale_eq"]
    d7["exists_smul_rescale_negLogThetaPart_sub_rescale_eq"]
  end
  subgraph s1["Exponent：Step 3: solving the functional equation"]
    d5["exists_seriesToCp_eq_exponentSeries_of_ramified"]
  end
  subgraph s2["Exponent：Step 4: the unit"]
    d0["exists_eq_exponentSeries_dvd_sub_tsum_of_inert"]
    d1["exists_exponentSeries_tsum_of_ramified"]
    d2["exists_exponent_tsum"]
  end
  subgraph s3["FrobeniusCongruence：The Frobenius congruence for `θ`"]
    d4["exists_rescale_theta_eq_pow_mul_one_add_smul"]
  end
  subgraph s4["FrobeniusCongruence：The coefficient of `z ^ (p - 1)` in `x` at an inert prime"]
    d12["norm_coeff_pow_taylorVia_translatedX_lt_one"]
  end
  subgraph s5["ThetaProducts：Partners of places and couplings"]
    d34["norm_conj_pow_sub_partner_le"]
    d37["norm_pow_sub_conj_partner_le"]
    d38["piPrimeInt_dvd_sum_linearSeries_sub_coupling"]
  end
  subgraph s6["ThetaProducts：The normal form of products of theta functions"]
    d14["rescale_thetaProd_eq_mul_expSubst"]
    d30["exists_hasNormalForm"]
    d43["dvd_sum_subst_sub_couplingSum"]
  end
  subgraph s7["BoundAttained：準備"]
    d15["Data.exists_integral_isThetaFunction_twelveTaylor_eq"]
    d16["Data.exists_le_norm_coeff_indicatorDatum"]
    d17["Data.exists_norm_le_norm_indicatorDatum"]
    d18[["Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff"]]
    d23["Data.norm_map_mul_intVacuum_le"]
  end
  subgraph s8["Cases：The valuation bound on twelve copies"]
    d20["Data.gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add"]
    d21["Data.leastValLE_twelve_localPrimeSumTotal_of_le"]
    d22["Data.leastValLE_twelve_of_lt"]
    d24["Data.padicValNat_factorial_sub_min_le"]
    d25["Data.powerDegree_add_partnerDegree_le_of_isNearPair"]
  end
  subgraph s9["Couplings：The coefficient of a product of couplings in a product of copies"]
    d9["leastValLE_partnerDegree_of_isCouplingFamily"]
    d10["leastValLE_six_of_isCouplingFamily"]
    d26["IsCouplingFamily.norm_coeff_pairExponent"]
    d27["IsCouplingFamily.norm_coeff_powerDegree"]
  end
  subgraph s10["LeastValuation：Least valuations of coefficients of theta products"]
    d8["leastValLE_of_unit_coefficients"]
    d11["leastValLE_zero_of_span"]
    d13["prod_rescale_theta_mem"]
  end
  subgraph s11["OneCurve：準備"]
    d44["exists_monomial_max_norm_coeff"]
    d45["pow_le_of_submultiplicative"]
  end
  subgraph s12["IntegralVacuum：The integral vacuum in rank one"]
    d39["vacuumBoundConst_spec"]
  end
  subgraph s13["ShortVectors：準備"]
    d19["Data.exists_short_isTightFrame_coprime"]
    d28["IsTightFrame.replace_pairs"]
    d32["exists_isTightFrame_factor_eq_add"]
  end
  subgraph s14["TightFrames：The lattice `𝔞₀` and the powers of `ζ`"]
    d33["exists_norm_adeleExtension_alpha_mul_eq_one"]
    d35["norm_iota_periodFactor_eq_one"]
    d36["norm_iota_vacuumRoot"]
  end
  subgraph s15["TightFrames：Jet series as Taylor series along lines"]
    d40["Space.iteratedDeriv_integral_exp_mul_realVac"]
    d41["Space.jetSeries_eq_prod_of_entireTheta_smul"]
    d42["Space.taylor_line_eq_subst_jetSeries"]
  end
  subgraph s16["TightFrames：Vectors built from sections along a tight frame"]
    d29["IsResolutionProduct.norm_iota_apply_le_one"]
    d31["exists_isResolutionProduct_of_isTightFrame"]
  end
  d0 --> d3
  d0 --> d12
  d1 --> d5
  d2 --> d0
  d2 --> d1
  d3 --> d7
  d5 --> d3
  d6 --> d4
  d7 --> d6
  d8 --> d13
  d8 --> d44
  d8 --> d45
  d9 --> d13
  d9 --> d26
  d10 --> d9
  d15 --> d31
  d15 --> d41
  d16 --> d15
  d16 --> d17
  d16 --> d39
  d16 --> d44
  d18 --> d16
  d18 --> d19
  d18 --> d21
  d18 --> d22
  d18 --> d23
  d19 --> d32
  d19 --> d36
  d21 --> d8
  d21 --> d10
  d21 --> d20
  d21 --> d25
  d21 --> d30
  d21 --> d35
  d22 --> d10
  d22 --> d11
  d22 --> d24
  d22 --> d30
  d22 --> d35
  d23 --> d39
  d26 --> d27
  d30 --> d2
  d30 --> d14
  d30 --> d38
  d30 --> d43
  d31 --> d29
  d32 --> d28
  d34 --> d37
  d35 --> d33
  d35 --> d36
  d38 --> d34
  d39 --> d31
  d39 --> d41
  d41 --> d42
  d42 --> d40
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。30 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 684 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `exists_smul_negLogThetaPart_sub_rescale_eq` | Derivatives.FormalGroup.Exponent:298 | thm | 33 | The Frobenius congruence for `g^♭ = C.negLogThetaPart`, the part of `g = -log θ` in the degrees `≡ p + 1` mod `q_p - 1`. |
| `exists_smul_rescale_negLogThetaPart_sub_rescale_eq` | Derivatives.FormalGroup.Exponent:332 | thm | 34 | The Frobenius congruence for `f(z) = g^♭(ϖ z)`. |
| `exists_functional_equation_exponentSeries` | Derivatives.FormalGroup.Exponent:367 | thm | 42 | The functional equation, modulo `π_p`, for the exponent `Ξ₁`. |
| `exists_seriesToCp_eq_exponentSeries_of_ramified` | Derivatives.FormalGroup.Exponent:465 | thm | 48 | Let `p = d`, so that `π_p = piPrimeInt d` is `√-d`, `q_p = primeNorm d p` is `p` and `ρ_p = varpiValuation d p` is `1 / (2 p - 2)`. |
| `exists_eq_exponentSeries_dvd_sub_tsum_of_inert` | Derivatives.FormalGroup.Exponent:643 | thm | 37 | The exponent modulo `π_p` at an inert prime. |
| `exists_exponentSeries_tsum_of_ramified` | Derivatives.FormalGroup.Exponent:682 | thm | 35 | The exponent modulo `π_p` at the ramified prime. |
| `exists_exponent_tsum` | Derivatives.FormalGroup.Exponent:718 | thm | 55 | Let `d ≡ 7` mod `8` be a prime, `C` a lattice with complex multiplication by the ring of integers of `ℚ(√-d)`, and `p` a prime that does not split there. |
| `exists_rescale_theta_eq_pow_mul_one_add_smul` | Derivatives.FormalGroup.FrobeniusCongruence:225 | thm | 33 | The Frobenius congruence. |
| `norm_coeff_pow_taylorVia_translatedX_lt_one` | Derivatives.FormalGroup.FrobeniusCongruence:380 | thm | 36 | Let `d ≡ 7` modulo `8` be a prime and `p = 2 m + 1` a prime that is inert in `ℚ(√-d)`. |
| `norm_pow_sub_conj_partner_le` | Derivatives.FormalGroup.ThetaProducts:136 | thm | 43 | Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s` adjoined, `s` being the level in the tower of these fields. |
| `norm_conj_pow_sub_partner_le` | Derivatives.FormalGroup.ThetaProducts:180 | thm | 30 | Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s` adjoined, `s` being the level in the tower of these fields. |
| `piPrimeInt_dvd_sum_linearSeries_sub_coupling` | Derivatives.FormalGroup.ThetaProducts:243 | thm | 34 | Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s` adjoined, `s` being the tower level, and let `e` be in `I_p° = partnerExponents P.d p`. |
| `dvd_sum_subst_sub_couplingSum` | Derivatives.FormalGroup.ThetaProducts:298 | thm | 53 | Let `π ∣ p`, let `Ξ` be a series in one variable congruent to `∑ λ_{e j} (z ^ p ^ e * z) ^ p ^ j` modulo `π`, the sum over `e ∈ S` and `j` with `λ_{e j} = l e j`, and let `partner e` be a self-map of the set `Φ` of places, with `Γ_e = coupl |
| `rescale_thetaProd_eq_mul_expSubst` | Derivatives.FormalGroup.ThetaProducts:404 | thm | 30 | Let `C` be a lattice with complex multiplication by the integers of `ℚ(√-d)` and a point of order two, and `θ = taylorVia ιₚ C.θ` the Taylor series of its theta function, read in `ℂ_p` by the embedding `ιₚ` of `ℂ`. |
| `exists_hasNormalForm` | Derivatives.FormalGroup.ThetaProducts:439 | thm | 39 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be  |
| `Data.exists_integral_isThetaFunction_twelveTaylor_eq` | Derivatives.Sharpness.BoundAttained:158 | thm | 61 | Let `D` be admissible data for the parameters `P`, with `K = P.K = ℚ(√-d)` and `E = D.E` the cyclotomic extension `P.E D.towerExp` of `K`; `D.Φ` is the set of its infinite places `τ`. |
| `Data.exists_norm_le_norm_indicatorDatum` | Derivatives.Sharpness.BoundAttained:220 | thm | 55 | Let `D` be admissible data for the parameters `P`, with CM field `E = D.E` over `K = P.K`, and let `F` lie in `𝒮 D.twelveSpace`, the Heisenberg model of functions on the adelic `12 × 1` matrices over `E`. |
| `Data.exists_le_norm_coeff_indicatorDatum` | Derivatives.Sharpness.BoundAttained:276 | thm | 50 | Reduction to the curve. |
| `Data.norm_map_mul_intVacuum_le` | Derivatives.Sharpness.BoundAttained:327 | thm | 45 | Let `D` be admissible data for the parameters `P`, with CM field `E = D.E`, whose `f = D.f` infinite places form `D.Φ`. |
| `Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff` | Derivatives.Sharpness.BoundAttained:375 | thm | 73 | Sharpness. |
| `Data.padicValNat_factorial_sub_min_le` | Derivatives.Sharpness.Cases:345 | thm | 30 | Let `p > D.k` be a prime that is inert in `ℚ(√-d)` and let the degrees `l_τ` lie between the weights `κ(τ) = D.weight τ` and `κ(τ) + D.x ^ 42`. |
| `Data.gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add` | Derivatives.Sharpness.Cases:395 | thm | 45 | Comparison with the predicted valuation `S_p = D.localPrimeSumTotal p`, the sum over the places `τ` of `v(π_p) ∑ (κ(τ) / p ^ e - κ(-p ^ e τ))₊` over `e ∈ I_p`, where `κ = D.weight` and `v(π_p)` is `1/2` for `p = d` and `1` otherwise. |
| `Data.powerDegree_add_partnerDegree_le_of_isNearPair` | Derivatives.Sharpness.Cases:460 | thm | 38 | Let `p ≤ k = D.k` be a prime that does not split in `ℚ(√-d)` and `l` a degree between the weights `κ(τ) = D.weight τ` and `κ(τ) + x ^ 42`, `x = D.x`. |
| `Data.leastValLE_twelve_of_lt` | Derivatives.Sharpness.Cases:544 | thm | 39 | Let `D` be admissible data for the parameters `P` and `p` a prime above `k = D.k = r + 1 - m` that is inert in `ℚ(√-d)`, `d = P.d`. |
| `Data.leastValLE_twelve_localPrimeSumTotal_of_le` | Derivatives.Sharpness.Cases:618 | thm | 61 | Let `D` be admissible data for the parameters `P`, with the CM field `E = D.E` and its places `τ ∈ D.Φ`, and `p ≤ k = D.k` a prime that does not split in `ℚ(√-d)`, `d = P.d`, with `ℂ` read in `ℂ_p` by the homomorphism `ιₚ` of `PadicPlace p` |
| `IsCouplingFamily.norm_coeff_powerDegree` | Derivatives.Sharpness.Couplings:246 | thm | 36 | Let `Ξ = ∑ l a b • Γ_a ^ p ^ b` be the coupling sum over odd `a`, where `Γ_a` is the sum of all `z_τ ^ p ^ a * z_(pr a τ)`, with units `l a 0`, and let `Ξ_τ = ∂Ξ / ∂z_(τ⁺)`, `τ⁺ = pr (e τ) τ`, for `τ` in a coupling family `Φ₀` (each `z_τ ^  |
| `IsCouplingFamily.norm_coeff_pairExponent` | Derivatives.Sharpness.Couplings:359 | thm | 61 | Let `Ξ = ∑ l a b • Γ_a ^ p ^ b` be the coupling sum over odd `a`, where `Γ_a` is the sum of all `z_τ ^ p ^ a * z_(pr a τ)`, and let `ν' = powerDegree p Φ₀ e j`, `ν'' = partnerDegree pr Φ₀ e j` be the degrees of `∏ z_τ ^ (p ^ e τ * j τ)` and |
| `leastValLE_partnerDegree_of_isCouplingFamily` | Derivatives.Sharpness.Couplings:502 | thm | 74 | Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, and let `θ`, `y` be the series over `ℂ_[p]` of the normalized theta function `C.θ` and of the function `C.translatedY` of `℘` and `℘'` at `z + t`. |
| `leastValLE_six_of_isCouplingFamily` | Derivatives.Sharpness.Couplings:579 | thm | 52 | Couplings. |
| `prod_rescale_theta_mem` | Derivatives.Sharpness.LeastValuation:390 | thm | 33 | Let `θ` and `y` be the Taylor series of `C.θ` and `C.translatedY`, read in `ℂ_p` through the place `ιₚ`, for a lattice `C` with multiplication by the integers of `ℚ(√-d)`: `C.θ` is its normalized sigma function translated by the marked poin |
| `leastValLE_of_unit_coefficients` | Derivatives.Sharpness.LeastValuation:507 | thm | 39 | If one of the forms `μ_j` has unit coefficients, then `val₆(ν) ≤ γ_p ｜ν｜ - v(ν!)`: some coefficient of degree `ν` in some product `∏ (H_c Θ)(z_c)` over six copies `z_c` of the variables, with `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j` and `H_ |
| `leastValLE_zero_of_span` | Derivatives.Sharpness.LeastValuation:547 | thm | 38 | If each coordinate `z_x`, up to a unit `s`, is a combination `∑ a x j • μ_j z` with coefficients in the ring `valRingCp p` of integers of `ℂ_p`, then `val₆(ν) ≤ 0` in every degree `ν`: some coefficient of degree `ν` in some product `∏ (H_c  |
| `exists_monomial_max_norm_coeff` | Derivatives.Sharpness.OneCurve:45 | thm | 30 | Let the `f i` be finitely many series over `ℂ_p` without constant term (`HasSubst f`), and let `s` be a series. |
| `pow_le_of_submultiplicative` | Derivatives.Sharpness.OneCurve:84 | thm | 33 | Let `0 < b ≤ 1`, and let `c` be a submultiplicative sequence in `[0, 1]` with `c 0 = 1`. |
| `vacuumBoundConst_spec` | Derivatives.Vacuum.IntegralVacuum:238 | thm | 52 | The fixed vacuum bound admits a nonzero scale in each rank-one space. |
| `IsTightFrame.replace_pairs` | Derivatives.Vacuum.ShortVectors:92 | thm | 39 | Let `w` be a tight frame of length `M` with multiplicities `1`, meaning each member is taken once. |
| `exists_isTightFrame_factor_eq_add` | Derivatives.Vacuum.ShortVectors:464 | thm | 39 | Put `f = φ(q₁)` and `β = quadGen d = (1 + √-d) / 2`, and let `j = ceilLogQ₁` be the least integer with `2 ^ j ≥ q₁`. |
| `Data.exists_short_isTightFrame_coprime` | Derivatives.Vacuum.ShortVectors:752 | thm | 31 | Let `D` be data for the parameters `P` (a `Data P`), with weight `b = D.b` and field `E = D.E = K(ζ)`. |
| `exists_norm_adeleExtension_alpha_mul_eq_one` | Derivatives.Vacuum.TightFrames:159 | thm | 30 | Let `φ : E →+* ℂ_[p]` be an embedding of the CM field `E = P.E s`, and let `adeleExtension φ` be its extension to the finite adeles. |
| `norm_iota_vacuumRoot` | Derivatives.Vacuum.TightFrames:264 | thm | 30 | At a `p`-adic place `ιₚ` of `ℂ`, the absolute value of `vacuumRoot` is inverse to that of the finite idele `α = P.α s` of the Weil data at the place of `weightEmbedding ιₚ τ : y ↦ ιₚ (τ ȳ)`, for every `τ` in the CM type. |
| `norm_iota_periodFactor_eq_one` | Derivatives.Vacuum.TightFrames:343 | thm | 30 | If the prime `p` does not divide `q₁ = P.q₁ s`, the order of the roots of unity that generate `E = P.E s` over `K`, then `periodFactor` is a unit at the `p`-adic place `ιₚ` of `ℂ`. |
| `Space.iteratedDeriv_integral_exp_mul_realVac` | Derivatives.Vacuum.TightFrames:438 | thm | 34 | Differentiation under the integral: for `f` in the Schwartz space `𝒮 V` of the hermitian space `V : Space E n 1` over the CM field `E` and a continuous conjugate-linear form `L`, the `k`-th derivative at `0` of `t ↦ ∫ exp (t * L w) * g w` i |
| `Space.taylor_line_eq_subst_jetSeries` | Derivatives.Vacuum.TightFrames:475 | thm | 37 | Let `V` be a hermitian space with all signs `1` and let `f` lie in `V.finitePart`, the span of the translates of the vacuum under the finite Heisenberg operators. |
| `Space.jetSeries_eq_prod_of_entireTheta_smul` | Derivatives.Vacuum.TightFrames:572 | thm | 36 | Let `V` have all signs `1`, so that `xᴴJx` is the identity at the infinite places. |
| `IsResolutionProduct.norm_iota_apply_le_one` | Derivatives.Vacuum.TightFrames:749 | thm | 40 | Let `δ δ̄ = N ≠ 0` for an integer `δ` of `K`, and let `b δ̄` lie in the lattice `C.Λ`. |
| `exists_isResolutionProduct_of_isTightFrame` | Derivatives.Vacuum.TightFrames:850 | thm | 84 | Let `V` be a standard space (signs `1`, point the identity). |

Lib の入り口：New の宣言が直接使う Lib の宣言 476。フォルダごと：`Lib.Weil.Construction`（76）、`Lib.CM.FormalGroup`（65）、`Lib.Adelic.Adeles`（62）、`Lib.General.Algebra`（47）、`Lib.General.NumberTheory`（45）、`Lib.CM.Sigma`（41）、`Lib.CM.Integrality`（25）、`Lib.ClassField.Places`（22）、`Lib.Shimura.ComplexTheta`（18）、`Lib.Weil.DualPair`（9）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `map_star_complex` | Lib.Adelic.Adeles.Basic:385 | 15 |
| `isSeriesGenerator_translatedY` | Lib.CM.FormalGroup.IntegralParameter:265 | 10 |
| `Nat.Coprime.norm_natCast_eq_one` | Lib.General.Algebra.AdicCompletion:129 | 10 |
| `constantCoeff_linearSeries` | Lib.General.Algebra.IntegralPowerSeries:90 | 9 |
| `constantCoeff_negLogTheta` | Lib.CM.Integrality.LogTheta:164 | 8 |
| `isUnit_integer_iff_norm_eq_one` | Lib.General.Algebra.IntegralPowerSeries:86 | 8 |
| `IsTightFrame.finiteImage_mem` | Lib.General.LinearAlgebra.PolarDecomposition:103 | 7 |
| `norm_piPrime_lt_one` | Lib.CM.FormalGroup.PrimeNotation:301 | 7 |
| `chiK_cases` | Lib.General.NumberTheory.ImaginaryQuadraticField:432 | 6 |
| `constantCoeff_taylorVia` | Lib.CM.Sigma.ThetaSections:880 | 6 |
| `IsSeriesGenerator.generator_mem` | Lib.CM.FormalGroup.IntegralParameter:168 | 6 |
| `IsTightFrame.sum_mul_conj` | Lib.General.LinearAlgebra.PolarDecomposition:105 | 6 |
| `hasSubst_translatedY_subst` | Lib.CM.Integrality.LogTheta:497 | 5 |
| `norm_natCast_eq_inv_pow_padicValNat` | Lib.General.Algebra.IntegralPowerSeries:227 | 5 |
| `QuadField.sqrtNegD_coe` | Lib.General.NumberTheory.ImaginaryQuadraticField:106 | 5 |

