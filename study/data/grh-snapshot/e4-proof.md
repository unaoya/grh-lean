## grh-snapshot：④ の証明（New の部分）

根 `New.Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`（New.Derivatives.Sharpness.BoundAttained:382）。閉包：New の宣言 732（定理 547、行数の合計 7792）、Lib の宣言 3184、New のモジュール：`Derivatives.Divisibility.NormalForm`、`Derivatives.FormalGroup.Exponent`、`Derivatives.FormalGroup.FrobeniusCongruence`、`Derivatives.FormalGroup.Resolution`、`Derivatives.FormalGroup.ThetaProducts`、`Derivatives.Sharpness.BoundAttained`、`Derivatives.Sharpness.Cases`、`Derivatives.Sharpness.Couplings`、`Derivatives.Sharpness.LeastValuation`、`Derivatives.Sharpness.NearPairs`、`Derivatives.Sharpness.OneCurve`、`Derivatives.Vacuum.IntegralVacuum`、`Derivatives.Vacuum.ShortVectors`、`Derivatives.Vacuum.TightFrames`、`Foundation.Fields.ChosenPlaces`、`Foundation.Fields.PrimeDecomposition`、`Foundation.Fields.WeilData`、`Reduction.Data.AdmissibleData`、`Reduction.Data.FieldsAndPlaces`、`Reduction.Data.LevelAndTwists`、`Reduction.Data.Magnitudes`、`Reduction.Data.Sizes`、`UpperBound.Size.ShortColumns`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["Exponent：Step 2: the functional equation"]
    d4["exponentCongruenceCoeff_spec"]
    d5["exponentFrobeniusTail_spec"]
    d14["scaledExponentFrobeniusTail_spec"]
  end
  subgraph s1["Exponent：Step 3: solving the functional equation"]
    d3["exists_seriesToCp_eq_exponentSeries_of_ramified"]
  end
  subgraph s2["Exponent：Step 4: the unit"]
    d0["exists_eq_exponentSeries_dvd_sub_tsum_of_inert"]
    d1["exists_exponentSeries_tsum_of_ramified"]
    d2["exists_exponent_tsum"]
  end
  subgraph s3["FrobeniusCongruence：The Frobenius congruence for `θ`"]
    d15["thetaFrobeniusRemainder_spec"]
  end
  subgraph s4["FrobeniusCongruence：The coefficient of `z ^ (p - 1)` in `x` at an inert prime"]
    d11["norm_coeff_pow_taylorVia_translatedX_lt_one"]
  end
  subgraph s5["ThetaProducts：Partners of places and couplings"]
    d37["norm_conj_pow_sub_partner_le"]
    d40["norm_pow_sub_conj_partner_le"]
    d42["piPrimeInt_dvd_sum_linearSeries_sub_coupling"]
  end
  subgraph s6["ThetaProducts：The normal form of products of theta functions"]
    d13["rescale_thetaProd_eq_mul_expSubst"]
    d32["exists_hasNormalForm"]
    d49["dvd_sum_subst_sub_couplingSum"]
  end
  subgraph s7["BoundAttained：準備"]
    d16["Data.exists_integral_isThetaFunction_twelveTaylor_eq"]
    d17["Data.exists_le_norm_coeff_indicatorDatum"]
    d18["Data.exists_norm_le_norm_indicatorDatum"]
    d19[["Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff"]]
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
    d7["leastValLE_partnerDegree_of_isCouplingFamily"]
    d8["leastValLE_six_of_isCouplingFamily"]
    d26["IsCouplingFamily.isLowestTerm_pderiv_couplingSum"]
    d27["IsCouplingFamily.norm_coeff_pairExponent"]
    d28["IsCouplingFamily.norm_coeff_powerDegree"]
  end
  subgraph s10["LeastValuation：Least valuations of coefficients of theta products"]
    d6["leastValLE_of_unit_coefficients"]
    d9["leastValLE_zero_of_span"]
    d12["prod_rescale_theta_mem"]
  end
  subgraph s11["OneCurve：準備"]
    d10["maxDerivPower_spec"]
    d50["exists_monomial_max_norm_coeff"]
    d51["pow_le_of_submultiplicative"]
  end
  subgraph s12["IntegralVacuum：The integral vacuum in rank one"]
    d44["vacuumBoundConst_spec"]
  end
  subgraph s13["ShortVectors：準備"]
    d29["IsTightFrame.pairedFrameLength_spec"]
    d36["frameCopies_spec"]
    d41["pairedOrbitVector_spec"]
    d43["unitLinearVector_spec"]
  end
  subgraph s14["TightFrames：The lattice `𝔞₀` and the powers of `ζ`"]
    d34["exists_norm_adeleExtension_alpha_mul_eq_one"]
    d38["norm_iota_periodFactor_eq_one"]
    d39["norm_iota_vacuumRoot"]
  end
  subgraph s15["TightFrames：Jet series as Taylor series along lines"]
    d46["Space.iteratedDeriv_integral_exp_mul_realVac"]
    d47["Space.jetSeries_eq_prod_of_entireTheta_smul"]
    d48["Space.taylor_line_eq_subst_jetSeries"]
  end
  subgraph s16["TightFrames：Vectors built from sections along a tight frame"]
    d30["IsResolutionProduct.norm_iota_apply_le_one"]
    d33["exists_isResolutionProduct_of_isTightFrame"]
  end
  subgraph s17["ChosenPlaces：Bounds for the different and the root discriminant at infinity"]
    d31["differentCyclotomicFactor_spec"]
  end
  subgraph s18["PrimeDecomposition：The different of E and an imaginary generator"]
    d45["zetaFactorPhase_spec"]
  end
  subgraph s19["PrimeDecomposition：Decomposition of rational primes in E"]
    d35["forall_map_galOfPlaceInt_eq_pow_iff"]
  end
  d0 --> d4
  d0 --> d11
  d1 --> d3
  d2 --> d0
  d2 --> d1
  d3 --> d4
  d4 --> d14
  d5 --> d15
  d6 --> d10
  d6 --> d12
  d6 --> d51
  d7 --> d12
  d7 --> d27
  d8 --> d7
  d10 --> d50
  d14 --> d5
  d16 --> d33
  d16 --> d47
  d17 --> d16
  d17 --> d18
  d17 --> d44
  d17 --> d50
  d19 --> d17
  d19 --> d21
  d19 --> d22
  d19 --> d23
  d19 --> d31
  d19 --> d36
  d19 --> d41
  d19 --> d43
  d21 --> d6
  d21 --> d8
  d21 --> d20
  d21 --> d25
  d21 --> d32
  d21 --> d38
  d22 --> d8
  d22 --> d9
  d22 --> d24
  d22 --> d32
  d22 --> d38
  d23 --> d44
  d27 --> d28
  d28 --> d26
  d31 --> d45
  d32 --> d2
  d32 --> d13
  d32 --> d42
  d32 --> d49
  d33 --> d30
  d37 --> d40
  d38 --> d34
  d38 --> d39
  d40 --> d35
  d41 --> d29
  d42 --> d37
  d43 --> d39
  d44 --> d33
  d44 --> d47
  d47 --> d48
  d48 --> d46
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。30 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 680 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `exponentFrobeniusTail_spec` | Derivatives.FormalGroup.Exponent:329 | thm | 38 | The Frobenius congruence for `g^♭ = C.negLogThetaPart`, the part of `g = -log θ` in the degrees `≡ p + 1` mod `q_p - 1`. |
| `scaledExponentFrobeniusTail_spec` | Derivatives.FormalGroup.Exponent:375 | thm | 39 | The Frobenius congruence for `f(z) = g^♭(ϖ z)`. |
| `exponentCongruenceCoeff_spec` | Derivatives.FormalGroup.Exponent:426 | thm | 45 | The functional equation, modulo `π_p`, for the exponent `Ξ₁`. |
| `exists_seriesToCp_eq_exponentSeries_of_ramified` | Derivatives.FormalGroup.Exponent:525 | thm | 49 | Let `p = d`, so that `π_p = piPrimeInt d` is `√-d`, `q_p = primeNorm d p` is `p` and `ρ_p = varpiValuation d p` is `1 / (2 p - 2)`. |
| `exists_eq_exponentSeries_dvd_sub_tsum_of_inert` | Derivatives.FormalGroup.Exponent:704 | thm | 37 | The exponent modulo `π_p` at an inert prime. |
| `exists_exponentSeries_tsum_of_ramified` | Derivatives.FormalGroup.Exponent:743 | thm | 35 | The exponent modulo `π_p` at the ramified prime. |
| `exists_exponent_tsum` | Derivatives.FormalGroup.Exponent:779 | thm | 55 | Let `d ≡ 7` mod `8` be a prime, `C` a lattice with complex multiplication by the ring of integers of `ℚ(√-d)`, and `p` a prime that does not split there. |
| `thetaFrobeniusRemainder_spec` | Derivatives.FormalGroup.FrobeniusCongruence:237 | thm | 32 | At a non-split prime the correction term is integral and gives the Frobenius congruence. |
| `norm_coeff_pow_taylorVia_translatedX_lt_one` | Derivatives.FormalGroup.FrobeniusCongruence:397 | thm | 36 | Let `d ≡ 7` modulo `8` be a prime and `p = 2 m + 1` a prime that is inert in `ℚ(√-d)`. |
| `norm_pow_sub_conj_partner_le` | Derivatives.FormalGroup.ThetaProducts:136 | thm | 43 | Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s` adjoined, `s` being the level in the tower of these fields. |
| `norm_conj_pow_sub_partner_le` | Derivatives.FormalGroup.ThetaProducts:180 | thm | 30 | Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s` adjoined, `s` being the level in the tower of these fields. |
| `piPrimeInt_dvd_sum_linearSeries_sub_coupling` | Derivatives.FormalGroup.ThetaProducts:243 | thm | 34 | Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s` adjoined, `s` being the tower level, and let `e` be in `I_p° = partnerExponents P.d p`. |
| `dvd_sum_subst_sub_couplingSum` | Derivatives.FormalGroup.ThetaProducts:298 | thm | 53 | Let `π ∣ p`, let `Ξ` be a series in one variable congruent to `∑ λ_{e j} (z ^ p ^ e * z) ^ p ^ j` modulo `π`, the sum over `e ∈ S` and `j` with `λ_{e j} = l e j`, and let `partner e` be a self-map of the set `Φ` of places, with `Γ_e = coupl |
| `rescale_thetaProd_eq_mul_expSubst` | Derivatives.FormalGroup.ThetaProducts:404 | thm | 30 | Let `C` be a lattice with complex multiplication by the integers of `ℚ(√-d)` and a point of order two, and `θ = taylorVia ιₚ C.θ` the Taylor series of its theta function, read in `ℂ_p` by the embedding `ιₚ` of `ℂ`. |
| `exists_hasNormalForm` | Derivatives.FormalGroup.ThetaProducts:439 | thm | 39 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be  |
| `Data.exists_integral_isThetaFunction_twelveTaylor_eq` | Derivatives.Sharpness.BoundAttained:158 | thm | 61 | Let `D` be admissible data for the parameters `P`, with `K = P.K = ℚ(√-d)` and `E = D.E` the cyclotomic extension `P.E D.towerExp` of `K`; `D.Φ` is the set of its infinite places `τ`. |
| `Data.exists_norm_le_norm_indicatorDatum` | Derivatives.Sharpness.BoundAttained:220 | thm | 62 | Let `D` be admissible data for the parameters `P`, with CM field `E = D.E` over `K = P.K`, and let `F` lie in `𝒮 D.twelveSpace`, the Heisenberg model of functions on the adelic `12 × 1` matrices over `E`. |
| `Data.exists_le_norm_coeff_indicatorDatum` | Derivatives.Sharpness.BoundAttained:283 | thm | 50 | Reduction to the curve. |
| `Data.norm_map_mul_intVacuum_le` | Derivatives.Sharpness.BoundAttained:334 | thm | 45 | Let `D` be admissible data for the parameters `P`, with CM field `E = D.E`, whose `f = D.f` infinite places form `D.Φ`. |
| `Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff` | Derivatives.Sharpness.BoundAttained:382 | thm | 77 | Sharpness. |
| `Data.padicValNat_factorial_sub_min_le` | Derivatives.Sharpness.Cases:333 | thm | 30 | Let `p > D.k` be a prime that is inert in `ℚ(√-d)` and let the degrees `l_τ` lie between the weights `κ(τ) = D.weight τ` and `κ(τ) + D.x ^ 42`. |
| `Data.gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add` | Derivatives.Sharpness.Cases:383 | thm | 45 | Comparison with the predicted valuation `S_p = D.localPrimeSumTotal p`, the sum over the places `τ` of `v(π_p) ∑ (κ(τ) / p ^ e - κ(-p ^ e τ))₊` over `e ∈ I_p`, where `κ = D.weight` and `v(π_p)` is `1/2` for `p = d` and `1` otherwise. |
| `Data.powerDegree_add_partnerDegree_le_of_isNearPair` | Derivatives.Sharpness.Cases:448 | thm | 38 | Let `p ≤ k = D.k` be a prime that does not split in `ℚ(√-d)` and `l` a degree between the weights `κ(τ) = D.weight τ` and `κ(τ) + x ^ 42`, `x = D.x`. |
| `Data.leastValLE_twelve_of_lt` | Derivatives.Sharpness.Cases:532 | thm | 39 | Let `D` be admissible data for the parameters `P` and `p` a prime above `k = D.k = r + 1 - m` that is inert in `ℚ(√-d)`, `d = P.d`. |
| `Data.leastValLE_twelve_localPrimeSumTotal_of_le` | Derivatives.Sharpness.Cases:606 | thm | 61 | Let `D` be admissible data for the parameters `P`, with the CM field `E = D.E` and its places `τ ∈ D.Φ`, and `p ≤ k = D.k` a prime that does not split in `ℚ(√-d)`, `d = P.d`, with `ℂ` read in `ℂ_p` by the homomorphism `ιₚ` of `PadicPlace p` |
| `IsCouplingFamily.isLowestTerm_pderiv_couplingSum` | Derivatives.Sharpness.Couplings:226 | thm | 31 | Let `Ξ = ∑ l a b • Γ_a ^ p ^ b` be the coupling sum over odd `a`. |
| `IsCouplingFamily.norm_coeff_powerDegree` | Derivatives.Sharpness.Couplings:268 | thm | 36 | Let `Ξ = ∑ l a b • Γ_a ^ p ^ b` be the coupling sum over odd `a`, where `Γ_a` is the sum of all `z_τ ^ p ^ a * z_(pr a τ)`, with units `l a 0`, and let `Ξ_τ = ∂Ξ / ∂z_(τ⁺)`, `τ⁺ = pr (e τ) τ`, for `τ` in a coupling family `Φ₀` (each `z_τ ^  |
| `IsCouplingFamily.norm_coeff_pairExponent` | Derivatives.Sharpness.Couplings:390 | thm | 64 | Let `Ξ = ∑ l a b • Γ_a ^ p ^ b` be the coupling sum over odd `a`, where `Γ_a` is the sum of all `z_τ ^ p ^ a * z_(pr a τ)`, and let `ν' = powerDegree p Φ₀ e j`, `ν'' = partnerDegree pr Φ₀ e j` be the degrees of `∏ z_τ ^ (p ^ e τ * j τ)` and |
| `leastValLE_partnerDegree_of_isCouplingFamily` | Derivatives.Sharpness.Couplings:536 | thm | 74 | Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, and let `θ`, `y` be the series over `ℂ_[p]` of the normalized theta function `C.θ` and of the function `C.translatedY` of `℘` and `℘'` at `z + t`. |
| `leastValLE_six_of_isCouplingFamily` | Derivatives.Sharpness.Couplings:613 | thm | 52 | Couplings. |
| `prod_rescale_theta_mem` | Derivatives.Sharpness.LeastValuation:390 | thm | 33 | Let `θ` and `y` be the Taylor series of `C.θ` and `C.translatedY`, read in `ℂ_p` through the place `ιₚ`, for a lattice `C` with multiplication by the integers of `ℚ(√-d)`: `C.θ` is its normalized sigma function translated by the marked poin |
| `leastValLE_of_unit_coefficients` | Derivatives.Sharpness.LeastValuation:524 | thm | 43 | If one of the forms `μ_j` has unit coefficients, then `val₆(ν) ≤ γ_p ｜ν｜ - v(ν!)`: some coefficient of degree `ν` in some product `∏ (H_c Θ)(z_c)` over six copies `z_c` of the variables, with `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j` and `H_ |
| `leastValLE_zero_of_span` | Derivatives.Sharpness.LeastValuation:568 | thm | 38 | If each coordinate `z_x`, up to a unit `s`, is a combination `∑ a x j • μ_j z` with coefficients in the ring `valRingCp p` of integers of `ℂ_p`, then `val₆(ν) ≤ 0` in every degree `ν`: some coefficient of degree `ν` in some product `∏ (H_c  |
| `exists_monomial_max_norm_coeff` | Derivatives.Sharpness.OneCurve:45 | thm | 30 | Let the `f i` be finitely many series over `ℂ_p` without constant term (`HasSubst f`), and let `s` be a series. |
| `pow_le_of_submultiplicative` | Derivatives.Sharpness.OneCurve:84 | thm | 33 | Let `0 < b ≤ 1`, and let `c` be a submultiplicative sequence in `[0, 1]` with `c 0 = 1`. |
| `maxDerivPower_spec` | Derivatives.Sharpness.OneCurve:174 | thm | 32 | This power of the translated coordinate attains the greatest derivative norm. |
| `vacuumBoundConst_spec` | Derivatives.Vacuum.IntegralVacuum:244 | thm | 53 | The fixed vacuum bound admits a nonzero scale in each rank-one space. |
| `IsTightFrame.pairedFrameLength_spec` | Derivatives.Vacuum.ShortVectors:95 | thm | 40 | Let `w` be a tight frame of length `M` with multiplicities `1`, meaning each member is taken once. |
| `pairedOrbitVector_spec` | Derivatives.Vacuum.ShortVectors:524 | thm | 31 | Put `f = φ(q₁)` and `β = quadGen d = (1 + √-d) / 2`, and let `j = ceilLogQ₁` be the least integer with `2 ^ j ≥ q₁`. |
| `unitLinearVector_spec` | Derivatives.Vacuum.ShortVectors:618 | thm | 30 | Put `f = φ(q₁)` and `β = (1 + √-d) / 2`, and let `j` be the least integer with `2 ^ j ≥ q₁`. |
| `frameCopies_spec` | Derivatives.Vacuum.ShortVectors:664 | thm | 38 | Let `v` be a tight frame with multiplicities 1 of a length `h` prime to `q₁`. |
| `exists_norm_adeleExtension_alpha_mul_eq_one` | Derivatives.Vacuum.TightFrames:159 | thm | 30 | Let `φ : E →+* ℂ_[p]` be an embedding of the CM field `E = P.E s`, and let `adeleExtension φ` be its extension to the finite adeles. |
| `norm_iota_vacuumRoot` | Derivatives.Vacuum.TightFrames:270 | thm | 30 | At a `p`-adic place `ιₚ` of `ℂ`, the absolute value of `vacuumRoot` is inverse to that of the finite idele `α = P.α s` of the Weil data at the place of `weightEmbedding ιₚ τ : y ↦ ιₚ (τ ȳ)`, for every `τ` in the CM type. |
| `norm_iota_periodFactor_eq_one` | Derivatives.Vacuum.TightFrames:349 | thm | 30 | If the prime `p` does not divide `q₁ = P.q₁ s`, the order of the roots of unity that generate `E = P.E s` over `K`, then `periodFactor` is a unit at the `p`-adic place `ιₚ` of `ℂ`. |
| `Space.iteratedDeriv_integral_exp_mul_realVac` | Derivatives.Vacuum.TightFrames:444 | thm | 34 | Differentiation under the integral: for `f` in the Schwartz space `𝒮 V` of the hermitian space `V : Space E n 1` over the CM field `E` and a continuous conjugate-linear form `L`, the `k`-th derivative at `0` of `t ↦ ∫ exp (t * L w) * g w` i |
| `Space.taylor_line_eq_subst_jetSeries` | Derivatives.Vacuum.TightFrames:481 | thm | 37 | Let `V` be a hermitian space with all signs `1` and let `f` lie in `V.finitePart`, the span of the translates of the vacuum under the finite Heisenberg operators. |
| `Space.jetSeries_eq_prod_of_entireTheta_smul` | Derivatives.Vacuum.TightFrames:570 | thm | 36 | Let `V` have all signs `1`, so that `xᴴJx` is the identity at the infinite places. |
| `IsResolutionProduct.norm_iota_apply_le_one` | Derivatives.Vacuum.TightFrames:733 | thm | 40 | Let `δ δ̄ = N ≠ 0` for an integer `δ` of `K`, and let `b δ̄` lie in the lattice `C.Λ`. |
| `exists_isResolutionProduct_of_isTightFrame` | Derivatives.Vacuum.TightFrames:834 | thm | 89 | Let `V` be a standard space (signs `1`, point the identity). |
| `differentCyclotomicFactor_spec` | Foundation.Fields.ChosenPlaces:369 | thm | 36 | At every infinite place `v` of `E = P.E s`, the generator `δ = P.deltaE s` of the different has `｜δ｜_v = A * towerDeg s * √d` for some `A > 0` with `｜log A｜ ≤ P.constantBound`. |
| `zetaFactorPhase_spec` | Foundation.Fields.PrimeDecomposition:314 | thm | 38 | Each explicitly phased factor is real and its phase has norm one. |
| `forall_map_galOfPlaceInt_eq_pow_iff` | Foundation.Fields.PrimeDecomposition:515 | thm | 39 | Let `E = P.E s`, `p ∤ q₁ = P.q₁ s` be prime, and `φ : 𝓞 E → R` a ring map to characteristic `p`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 485。フォルダごと：`Lib.Weil.Construction`（83）、`Lib.CM.FormalGroup`（74）、`Lib.General.NumberTheory`（58）、`Lib.General.Algebra`（53）、`Lib.Adelic.Adeles`（44）、`Lib.CM.Sigma`（37）、`Lib.CM.Integrality`（26）、`Lib.ClassField.Places`（21）、`Lib.Adelic.Unitary`（11）、`Lib.Shimura.ComplexTheta`（11）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `map_star_complex` | Lib.General.NumberTheory.NumberFieldEmbeddings:104 | 15 |
| `isSeriesGenerator_translatedY` | Lib.CM.FormalGroup.IntegralParameter:256 | 12 |
| `Nat.Coprime.norm_natCast_eq_one` | Lib.General.Algebra.AdicCompletion:162 | 10 |
| `isUnit_integer_iff_norm_eq_one` | Lib.General.Algebra.IntegralPowerSeries:98 | 9 |
| `constantCoeff_linearSeries` | Lib.General.Algebra.IntegralPowerSeries:102 | 9 |
| `constantCoeff_negLogTheta` | Lib.CM.Integrality.LogTheta:164 | 8 |
| `IsSeriesGenerator.generator_mem` | Lib.CM.FormalGroup.IntegralParameter:159 | 8 |
| `norm_piPrime_lt_one` | Lib.CM.FormalGroup.PrimeNotation:315 | 7 |
| `IsTightFrame.finiteImage_mem` | Lib.General.LinearAlgebra.PolarDecomposition:134 | 7 |
| `constantCoeff_taylorVia` | Lib.CM.Sigma.ThetaSections:889 | 6 |
| `rescale_mem_range_seriesToCp` | Lib.CM.FormalGroup.FormalParameter:384 | 6 |
| `IsTightFrame.sum_mul_conj` | Lib.General.LinearAlgebra.PolarDecomposition:136 | 6 |
| `QuadField.sqrtNegD_coe` | Lib.General.NumberTheory.ImaginaryQuadraticField:108 | 5 |
| `hasSubst_translatedY_subst` | Lib.CM.Integrality.LogTheta:497 | 5 |
| `norm_natCast_eq_inv_pow_padicValNat` | Lib.General.Algebra.IntegralPowerSeries:239 | 5 |

