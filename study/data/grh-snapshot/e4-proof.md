## grh-snapshot：④ の証明（New の部分）

根 `New.Data.sharpnessVacuumScale_spec`（New.JetEstimates.Sharpness.BoundAttained:441）。閉包：New の宣言 774（定理 569、行数の合計 8154）、Lib の宣言 3233、New のモジュール：`JetEstimates.Sharpness.BoundAttained`、`JetEstimates.Sharpness.Cases`、`NumberTheory.Fields.ChosenPlaces`、`NumberTheory.Fields.LiftWeightsLevelsAndTwists`、`NumberTheory.Fields.PrimeDecomposition`、`NumberTheory.Fields.PrimePartners`、`NumberTheory.Fields.WeilData`、`NumberTheory.Size.LocalPrimeSums`、`NumberTheory.Size.NearPairs`、`Setting.AdmissibleData`、`Setting.CMConstants.CMCurve`、`Setting.CMConstants.VacuumCMConstants`、`Setting.FieldsAndPlaces`、`Setting.Magnitudes`、`Setting.ScaleAndTowerBounds`、`ThetaFunction.FormalGroup.Couplings`、`ThetaFunction.FormalGroup.Exponent`、`ThetaFunction.FormalGroup.FrobeniusCongruence`、`ThetaFunction.FormalGroup.LeastValuation`、`ThetaFunction.FormalGroup.NormalForm`、`ThetaFunction.FormalGroup.OneCurve`、`ThetaFunction.FormalGroup.Resolution`、`ThetaFunction.FormalGroup.ThetaProducts`、`ThetaFunction.Vacuum.AdelicRepresentatives`、`ThetaFunction.Vacuum.IntegralVacuum`、`ThetaFunction.Vacuum.ShortVectors`、`ThetaFunction.Vacuum.TightFrames`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["BoundAttained：準備"]
    d17["Data.exists_integral_isThetaFunction_twelveTaylor_eq"]
    d18["Data.exists_le_norm_coeff_indicatorDatum"]
    d23["Data.norm_le_norm_indicatorDatumMax"]
    d24["Data.norm_map_mul_intVacuum_le"]
    d27[["Data.sharpnessVacuumScale_spec"]]
  end
  subgraph s1["Cases：Least valuations along a tight frame at non-split primes"]
    d20["Data.hasNormalForm_resolutionForms_atRoot"]
  end
  subgraph s2["Cases：The valuation bound on twelve copies"]
    d19["Data.gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add"]
    d21["Data.leastValLE_twelve_localPrimeSumTotal_of_le"]
    d22["Data.leastValLE_twelve_of_lt"]
    d25["Data.padicValNat_factorial_sub_min_le"]
    d26["Data.powerDegree_add_partnerDegree_le_of_isNearPair"]
  end
  subgraph s3["ChosenPlaces：Bounds for the different and the root discriminant at infinity"]
    d33["differentCyclotomicFactor_spec"]
  end
  subgraph s4["PrimeDecomposition：The different of E and an imaginary generator"]
    d51["zetaFactorPhase_spec"]
  end
  subgraph s5["PrimeDecomposition：Decomposition of rational primes in E"]
    d37["forall_map_galOfPlaceInt_eq_pow_iff"]
  end
  subgraph s6["FieldsAndPlaces：Roots of unity of E and norms to K"]
    d50["zetaExponent_spec"]
  end
  subgraph s7["Couplings：The coefficient of a product of couplings in a product of copies"]
    d6["leastValLE_partnerDegree_of_isCouplingFamily"]
    d7["leastValLE_six_of_isCouplingFamily"]
    d28["IsCouplingFamily.isLowestTerm_pderiv_couplingSum"]
    d29["IsCouplingFamily.norm_coeff_pairExponent"]
    d30["IsCouplingFamily.norm_coeff_powerDegree"]
  end
  subgraph s8["Exponent：Step 2: the functional equation"]
    d2["exponentCongruenceCoeff_spec"]
    d3["exponentFrobeniusTail_spec"]
    d15["scaledExponentFrobeniusTail_spec"]
  end
  subgraph s9["Exponent：Step 3: solving the functional equation"]
    d10["norm_coeff_exponentSeries_sub_le_of_ramified"]
  end
  subgraph s10["Exponent：Step 4: the unit"]
    d1["exponentAtRoot_spec"]
    d4["inertExponentTsum_spec"]
  end
  subgraph s11["FrobeniusCongruence：The Frobenius congruence for `θ`"]
    d16["thetaFrobeniusRemainder_spec"]
  end
  subgraph s12["FrobeniusCongruence：The coefficient of `z ^ (p - 1)` in `x` at an inert prime"]
    d11["norm_coeff_pow_taylorVia_translatedX_lt_one"]
  end
  subgraph s13["LeastValuation：Least valuations of coefficients of theta products"]
    d0["LeastValLE.exists_monomial"]
    d5["leastValLE_of_unit_coefficients"]
    d8["leastValLE_zero_of_span"]
    d13["prod_rescale_theta_mem"]
    d56["padicInt_neg_one_sum_four_squares"]
  end
  subgraph s14["OneCurve：準備"]
    d9["maxDerivPower_spec"]
    d12["norm_factorial_coeff_subst_add_le"]
    d57["pow_le_of_submultiplicative"]
  end
  subgraph s15["ThetaProducts：Partners of places and couplings"]
    d40["norm_conj_pow_sub_partner_le"]
    d43["norm_pow_sub_conj_partner_le"]
    d45["piPrimeInt_dvd_sum_linearSeries_sub_coupling"]
  end
  subgraph s16["ThetaProducts：The normal form of products of theta functions"]
    d14["rescale_thetaProd_eq_mul_expSubst"]
    d39["hasNormalForm_atRoot"]
    d55["dvd_sum_subst_sub_couplingSum"]
  end
  subgraph s17["IntegralVacuum：The integral vacuum in rank one"]
    d36["exists_smul_vac_eq_sum_of_fourierRepresentatives"]
    d48["vacuumBounds_of_fourierExpansion"]
  end
  subgraph s18["ShortVectors：準備"]
    d31["IsTightFrame.pairedFrameLength_spec"]
    d38["frameCopies_spec"]
    d44["pairedOrbitVector_spec"]
    d47["unitLinearVector_spec"]
  end
  subgraph s19["TightFrames：The lattice `𝔞₀` and the powers of `ζ`"]
    d41["norm_iota_periodFactor_eq_one"]
    d42["norm_iota_vacuumRoot"]
    d46["span_vacuumRoot_eq"]
    d49["vacuumRootRepresentative_spec"]
  end
  subgraph s20["TightFrames：Jet series as Taylor series along lines"]
    d52["Space.iteratedDeriv_integral_exp_mul_realVac"]
    d53["Space.jetSeries_eq_prod_of_entireTheta_smul"]
    d54["Space.taylor_line_eq_subst_jetSeries"]
  end
  subgraph s21["TightFrames：Vectors built from sections along a tight frame"]
    d32["IsResolutionProduct.norm_iota_apply_le_one"]
    d34["exists_isResolutionProduct_of_fourierRepresentatives"]
    d35["exists_isResolutionProduct_of_isTightFrame"]
  end
  d1 --> d4
  d1 --> d10
  d2 --> d15
  d3 --> d16
  d4 --> d2
  d4 --> d11
  d5 --> d12
  d5 --> d13
  d5 --> d56
  d5 --> d57
  d6 --> d13
  d6 --> d29
  d6 --> d56
  d7 --> d6
  d10 --> d2
  d12 --> d9
  d15 --> d3
  d17 --> d35
  d17 --> d53
  d18 --> d0
  d18 --> d17
  d18 --> d23
  d18 --> d36
  d18 --> d48
  d20 --> d39
  d20 --> d41
  d21 --> d5
  d21 --> d7
  d21 --> d19
  d21 --> d20
  d21 --> d26
  d22 --> d7
  d22 --> d8
  d22 --> d20
  d22 --> d25
  d23 --> d50
  d24 --> d34
  d24 --> d36
  d24 --> d48
  d24 --> d53
  d27 --> d18
  d27 --> d21
  d27 --> d22
  d27 --> d24
  d27 --> d33
  d27 --> d38
  d27 --> d44
  d27 --> d47
  d29 --> d30
  d30 --> d28
  d32 --> d50
  d33 --> d51
  d34 --> d32
  d35 --> d34
  d38 --> d50
  d39 --> d1
  d39 --> d14
  d39 --> d45
  d39 --> d55
  d40 --> d43
  d41 --> d46
  d42 --> d50
  d43 --> d37
  d44 --> d31
  d44 --> d50
  d45 --> d40
  d46 --> d42
  d46 --> d49
  d47 --> d42
  d48 --> d50
  d53 --> d54
  d54 --> d52
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。30 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 716 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `Data.exists_integral_isThetaFunction_twelveTaylor_eq` | JetEstimates.Sharpness.BoundAttained:207 | thm | 59 | Let `D` be admissible data for the parameters `P`, with `K = P.K = ℚ(√-d)` and `E = D.E` the cyclotomic extension `P.E D.towerExp` of `K`; `D.Φ` is the set of its infinite places `τ`. |
| `Data.norm_le_norm_indicatorDatumMax` | JetEstimates.Sharpness.BoundAttained:267 | thm | 62 | Let `D` be admissible data for the parameters `P`, with CM field `E = D.E` over `K = P.K`, and let `F` lie in `𝒮 D.twelveSpace`, the Heisenberg model of functions on the adelic `12 × 1` matrices over `E`. |
| `Data.exists_le_norm_coeff_indicatorDatum` | JetEstimates.Sharpness.BoundAttained:330 | thm | 56 | Reduction to the curve. |
| `Data.norm_map_mul_intVacuum_le` | JetEstimates.Sharpness.BoundAttained:387 | thm | 45 | Let `D` be admissible data for the parameters `P`, with CM field `E = D.E`, whose `f = D.f` infinite places form `D.Φ`. |
| `Data.sharpnessVacuumScale_spec` | JetEstimates.Sharpness.BoundAttained:441 | thm | 80 | Sharpness. |
| `Data.hasNormalForm_resolutionForms_atRoot` | JetEstimates.Sharpness.Cases:229 | thm | 33 | Let `D` be admissible data for the parameters `P` and `p` a prime that is inert in `K = ℚ(√-d)`. |
| `Data.padicValNat_factorial_sub_min_le` | JetEstimates.Sharpness.Cases:337 | thm | 30 | Let `p > D.k` be a prime that is inert in `ℚ(√-d)` and let the degrees `l_τ` lie between the weights `κ(τ) = D.weight τ` and `κ(τ) + D.x ^ 42`. |
| `Data.gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add` | JetEstimates.Sharpness.Cases:387 | thm | 45 | Comparison with the predicted valuation `S_p = D.localPrimeSumTotal p`, the sum over the places `τ` of `v(π_p) ∑ (κ(τ) / p ^ e - κ(-p ^ e τ))₊` over `e ∈ I_p`, where `κ = D.weight` and `v(π_p)` is `1/2` for `p = d` and `1` otherwise. |
| `Data.powerDegree_add_partnerDegree_le_of_isNearPair` | JetEstimates.Sharpness.Cases:452 | thm | 38 | Let `p ≤ k = D.k` be a prime that does not split in `ℚ(√-d)` and `l` a degree between the weights `κ(τ) = D.weight τ` and `κ(τ) + x ^ 42`, `x = D.x`. |
| `Data.leastValLE_twelve_of_lt` | JetEstimates.Sharpness.Cases:536 | thm | 39 | Let `D` be admissible data for the parameters `P` and `p` a prime above `k = D.k = r + 1 - m` that is inert in `ℚ(√-d)`, `d = P.d`. |
| `Data.leastValLE_twelve_localPrimeSumTotal_of_le` | JetEstimates.Sharpness.Cases:610 | thm | 60 | Let `D` be admissible data for the parameters `P`, with the CM field `E = D.E` and its places `τ ∈ D.Φ`, and `p ≤ k = D.k` a prime that does not split in `ℚ(√-d)`, `d = P.d`, with `ℂ` read in `ℂ_p` by the homomorphism `ιₚ` of `PadicPlace p` |
| `differentCyclotomicFactor_spec` | NumberTheory.Fields.ChosenPlaces:381 | thm | 35 | At every infinite place `v` of `E = P.E s`, the generator `δ = P.deltaE s` of the different has `｜δ｜_v = A * towerDeg s * √d` for some `A > 0` with `｜log A｜ ≤ P.constantBound`. |
| `zetaFactorPhase_spec` | NumberTheory.Fields.PrimeDecomposition:314 | thm | 37 | Each explicitly phased factor is real and its phase has norm one. |
| `forall_map_galOfPlaceInt_eq_pow_iff` | NumberTheory.Fields.PrimeDecomposition:514 | thm | 39 | Let `E = P.E s`, `p ∤ q₁ = P.q₁ s` be prime, and `φ : 𝓞 E → R` a ring map to characteristic `p`. |
| `zetaExponent_spec` | Setting.FieldsAndPlaces:493 | thm | 32 | For parameters `P : Parameters` and a level `s` (both implicit), every root of unity `y` (element of finite order) of the field `P.E s` is a power `ζ P s ^ k` with `k < P.q₁ s`. |
| `IsCouplingFamily.isLowestTerm_pderiv_couplingSum` | ThetaFunction.FormalGroup.Couplings:222 | thm | 31 | Let `Ξ = ∑ l a b • Γ_a ^ p ^ b` be the coupling sum over odd `a`. |
| `IsCouplingFamily.norm_coeff_powerDegree` | ThetaFunction.FormalGroup.Couplings:264 | thm | 36 | Let `Ξ = ∑ l a b • Γ_a ^ p ^ b` be the coupling sum over odd `a`, where `Γ_a` is the sum of all `z_τ ^ p ^ a * z_(pr a τ)`, with units `l a 0`, and let `Ξ_τ = ∂Ξ / ∂z_(τ⁺)`, `τ⁺ = pr (e τ) τ`, for `τ` in a coupling family `Φ₀` (each `z_τ ^  |
| `IsCouplingFamily.norm_coeff_pairExponent` | ThetaFunction.FormalGroup.Couplings:385 | thm | 64 | Let `Ξ = ∑ l a b • Γ_a ^ p ^ b` be the coupling sum over odd `a`, where `Γ_a` is the sum of all `z_τ ^ p ^ a * z_(pr a τ)`, and let `ν' = powerDegree p Φ₀ e j`, `ν'' = partnerDegree pr Φ₀ e j` be the degrees of `∏ z_τ ^ (p ^ e τ * j τ)` and |
| `leastValLE_partnerDegree_of_isCouplingFamily` | ThetaFunction.FormalGroup.Couplings:544 | thm | 76 | Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, and let `θ`, `y` be the series over `ℂ_[p]` of the normalized theta function `C.θ` and of the function `C.translatedY` of `℘` and `℘'` at `z + t`. |
| `leastValLE_six_of_isCouplingFamily` | ThetaFunction.FormalGroup.Couplings:623 | thm | 52 | Couplings. |
| `exponentFrobeniusTail_spec` | ThetaFunction.FormalGroup.Exponent:323 | thm | 38 | The Frobenius congruence for `g^♭ = C.negLogThetaPart`, the part of `g = -log θ` in the degrees `≡ p + 1` mod `q_p - 1`. |
| `scaledExponentFrobeniusTail_spec` | ThetaFunction.FormalGroup.Exponent:369 | thm | 39 | The Frobenius congruence for `f(z) = g^♭(ϖ z)`. |
| `exponentCongruenceCoeff_spec` | ThetaFunction.FormalGroup.Exponent:419 | thm | 45 | The functional equation, modulo `π_p`, for the exponent `Ξ₁`. |
| `norm_coeff_exponentSeries_sub_le_of_ramified` | ThetaFunction.FormalGroup.Exponent:530 | thm | 45 | Let `p = d`, so that `π_p = piPrimeInt d` is `√-d`, `q_p = primeNorm d p` is `p` and `ρ_p = varpiValuation d p` is `1 / (2 p - 2)`. |
| `inertExponentTsum_spec` | ThetaFunction.FormalGroup.Exponent:726 | thm | 37 | The exponent modulo `π_p` at an inert prime. |
| `exponentAtRoot_spec` | ThetaFunction.FormalGroup.Exponent:845 | thm | 45 | At the chosen scale root, theta factors into an integral series times the exponential of the integral exponent. |
| `thetaFrobeniusRemainder_spec` | ThetaFunction.FormalGroup.FrobeniusCongruence:235 | thm | 32 | At a non-split prime the correction term is integral and gives the Frobenius congruence. |
| `norm_coeff_pow_taylorVia_translatedX_lt_one` | ThetaFunction.FormalGroup.FrobeniusCongruence:394 | thm | 36 | Let `d ≡ 7` modulo `8` be a prime and `p = 2 m + 1` a prime that is inert in `ℚ(√-d)`. |
| `padicInt_neg_one_sum_four_squares` | ThetaFunction.FormalGroup.LeastValuation:251 | thm | 62 | For the argument `-1`, four squares can be produced by Hensel lifting a finite residue solution. |
| `LeastValLE.exists_monomial` | ThetaFunction.FormalGroup.LeastValuation:442 | thm | 33 | Let `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j`. |
| `prod_rescale_theta_mem` | ThetaFunction.FormalGroup.LeastValuation:476 | thm | 33 | Let `θ` and `y` be the Taylor series of `C.θ` and `C.translatedY`, read in `ℂ_p` through the place `ιₚ`, for a lattice `C` with multiplication by the integers of `ℚ(√-d)`: `C.θ` is its normalized sigma function translated by the marked poin |
| `leastValLE_of_unit_coefficients` | ThetaFunction.FormalGroup.LeastValuation:591 | thm | 46 | If one of the forms `μ_j` has unit coefficients, then `val₆(ν) ≤ γ_p ｜ν｜ - v(ν!)`: some coefficient of degree `ν` in some product `∏ (H_c Θ)(z_c)` over six copies `z_c` of the variables, with `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j` and `H_ |
| `leastValLE_zero_of_span` | ThetaFunction.FormalGroup.LeastValuation:638 | thm | 38 | If each coordinate `z_x`, up to a unit `s`, is a combination `∑ a x j • μ_j z` with coefficients in the ring `valRingCp p` of integers of `ℂ_p`, then `val₆(ν) ≤ 0` in every degree `ν`: some coefficient of degree `ν` in some product `∏ (H_c  |
| `pow_le_of_submultiplicative` | ThetaFunction.FormalGroup.OneCurve:147 | thm | 33 | Let `0 < b ≤ 1`, and let `c` be a submultiplicative sequence in `[0, 1]` with `c 0 = 1`. |
| `maxDerivPower_spec` | ThetaFunction.FormalGroup.OneCurve:236 | thm | 34 | This power of the translated coordinate attains the greatest derivative norm. |
| `norm_factorial_coeff_subst_add_le` | ThetaFunction.FormalGroup.OneCurve:323 | thm | 31 | The derivative obtained by substituting `z₀ + z₁` is bounded by the product of the one-variable derivative maxima. |
| `norm_pow_sub_conj_partner_le` | ThetaFunction.FormalGroup.ThetaProducts:130 | thm | 43 | Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s` adjoined, `s` being the level in the tower of these fields. |
| `norm_conj_pow_sub_partner_le` | ThetaFunction.FormalGroup.ThetaProducts:174 | thm | 33 | Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s` adjoined, `s` being the level in the tower of these fields. |
| `piPrimeInt_dvd_sum_linearSeries_sub_coupling` | ThetaFunction.FormalGroup.ThetaProducts:240 | thm | 34 | Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s` adjoined, `s` being the tower level, and let `e` be in `I_p° = partnerExponents P.d p`. |
| `dvd_sum_subst_sub_couplingSum` | ThetaFunction.FormalGroup.ThetaProducts:295 | thm | 53 | Let `π ∣ p`, let `Ξ` be a series in one variable congruent to `∑ λ_{e j} (z ^ p ^ e * z) ^ p ^ j` modulo `π`, the sum over `e ∈ S` and `j` with `λ_{e j} = l e j`, and let `partner e` be a self-map of the set `Φ` of places, with `Γ_e = coupl |
| `rescale_thetaProd_eq_mul_expSubst` | ThetaFunction.FormalGroup.ThetaProducts:401 | thm | 30 | Let `C` be a lattice with complex multiplication by the integers of `ℚ(√-d)` and a point of order two, and `θ = taylorVia ιₚ C.θ` the Taylor series of its theta function, read in `ℂ_p` by the embedding `ιₚ` of `ℂ`. |
| `hasNormalForm_atRoot` | ThetaFunction.FormalGroup.ThetaProducts:436 | thm | 44 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be  |
| `exists_smul_vac_eq_sum_of_fourierRepresentatives` | ThetaFunction.Vacuum.IntegralVacuum:86 | thm | 34 | Expand the vacuum with representatives already used for the theta product. |
| `vacuumBounds_of_fourierExpansion` | ThetaFunction.Vacuum.IntegralVacuum:293 | thm | 56 | A supplied Fourier expansion proves integrality and the conjugate bound for its scale. |
| `IsTightFrame.pairedFrameLength_spec` | ThetaFunction.Vacuum.ShortVectors:96 | thm | 40 | Let `w` be a tight frame of length `M` with multiplicities `1`, meaning each member is taken once. |
| `pairedOrbitVector_spec` | ThetaFunction.Vacuum.ShortVectors:528 | thm | 31 | Put `f = φ(q₁)` and `β = quadGen d = (1 + √-d) / 2`, and let `j = ceilLogQ₁` be the least integer with `2 ^ j ≥ q₁`. |
| `unitLinearVector_spec` | ThetaFunction.Vacuum.ShortVectors:622 | thm | 30 | Put `f = φ(q₁)` and `β = (1 + √-d) / 2`, and let `j` be the least integer with `2 ^ j ≥ q₁`. |
| `frameCopies_spec` | ThetaFunction.Vacuum.ShortVectors:668 | thm | 38 | Let `v` be a tight frame with multiplicities 1 of a length `h` prime to `q₁`. |
| `vacuumRootRepresentative_spec` | ThetaFunction.Vacuum.TightFrames:151 | thm | 41 | After multiplication by `α`, the representative is integral and is a unit above `p`. |
| `norm_iota_vacuumRoot` | ThetaFunction.Vacuum.TightFrames:273 | thm | 30 | At a `p`-adic place `ιₚ` of `ℂ`, the absolute value of `vacuumRoot` is inverse to that of the finite idele `α = P.α s` of the Weil data at the place of `weightEmbedding ιₚ τ : y ↦ ιₚ (τ ȳ)`, for every `τ` in the CM type. |
| `span_vacuumRoot_eq` | ThetaFunction.Vacuum.TightFrames:304 | thm | 31 | At a `p`-adic place `ιₚ` of `ℂ` with valuation ring `embValRing`, the number `vacuumRoot` generates the module spanned by `τ(𝔞̄₀)⁻¹`, the set of the `τ ȳ` with `y` in `𝔞₀⁻¹`. |
| `norm_iota_periodFactor_eq_one` | ThetaFunction.Vacuum.TightFrames:354 | thm | 30 | If the prime `p` does not divide `q₁ = P.q₁ s`, the order of the roots of unity that generate `E = P.E s` over `K`, then `periodFactor` is a unit at the `p`-adic place `ιₚ` of `ℂ`. |
| `Space.iteratedDeriv_integral_exp_mul_realVac` | ThetaFunction.Vacuum.TightFrames:449 | thm | 34 | Differentiation under the integral: for `f` in the Schwartz space `𝒮 V` of the hermitian space `V : Space E n 1` over the CM field `E` and a continuous conjugate-linear form `L`, the `k`-th derivative at `0` of `t ↦ ∫ exp (t * L w) * g w` i |
| `Space.taylor_line_eq_subst_jetSeries` | ThetaFunction.Vacuum.TightFrames:486 | thm | 37 | Let `V` be a hermitian space with all signs `1` and let `f` lie in `V.finitePart`, the span of the translates of the vacuum under the finite Heisenberg operators. |
| `Space.jetSeries_eq_prod_of_entireTheta_smul` | ThetaFunction.Vacuum.TightFrames:575 | thm | 36 | Let `V` have all signs `1`, so that `xᴴJx` is the identity at the infinite places. |
| `IsResolutionProduct.norm_iota_apply_le_one` | ThetaFunction.Vacuum.TightFrames:732 | thm | 42 | Let `δ δ̄ = N ≠ 0` for an integer `δ` of `K`, and let `b δ̄` lie in the lattice `C.Λ`. |
| `exists_isResolutionProduct_of_fourierRepresentatives` | ThetaFunction.Vacuum.TightFrames:835 | thm | 79 | Reconstruct the product using the two representative systems at the same period. |
| `exists_isResolutionProduct_of_isTightFrame` | ThetaFunction.Vacuum.TightFrames:915 | thm | 33 | Let `V` be a standard space (signs `1`, point the identity). |

Lib の入り口：New の宣言が直接使う Lib の宣言 476。フォルダごと：`Lib.General.NumberTheory`（61）、`Lib.CM.FormalGroup`（56）、`Lib.General.Algebra`（54）、`Lib.CM.Integrality`（52）、`Lib.Weil.Construction`（42）、`Lib.Adelic.FiniteAdeles`（38）、`Lib.CM.Sigma`（37）、`Lib.Weil.ThetaExpansions`（32）、`Lib.ClassField.Places`（18）、`Lib.Weil.DualPair`（12）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `map_star_complex` | Lib.General.NumberTheory.NumberFieldEmbeddings:104 | 16 |
| `isSeriesGenerator_translatedY` | Lib.CM.Integrality.IntegralParameter:256 | 12 |
| `Nat.Coprime.norm_natCast_eq_one` | Lib.General.Algebra.AdicCompletion:162 | 10 |
| `constantCoeff_linearSeries` | Lib.General.Algebra.IntegralPowerSeries:102 | 9 |
| `IsSeriesGenerator.generator_mem` | Lib.CM.Integrality.IntegralParameter:159 | 8 |
| `constantCoeff_negLogTheta` | Lib.CM.Integrality.LogTheta:164 | 8 |
| `isUnit_integer_iff_norm_eq_one` | Lib.General.Algebra.IntegralPowerSeries:98 | 8 |
| `norm_piPrime_lt_one` | Lib.CM.FormalGroup.PrimeNotation:313 | 7 |
| `scaledFormalSeries_spec` | Lib.CM.FormalGroup.FormalParameter:349 | 7 |
| `IsTightFrame.finiteImage_mem` | Lib.Weil.Construction.TightFrames:35 | 7 |
| `rescale_mem_range_seriesToCp` | Lib.CM.FormalGroup.FormalParameter:377 | 6 |
| `constantCoeff_taylorVia` | Lib.CM.Sigma.ThetaSections:887 | 6 |
| `IsTightFrame.sum_mul_conj` | Lib.Weil.Construction.TightFrames:37 | 6 |
| `QuadField.sqrtNegD_coe` | Lib.General.NumberTheory.ImaginaryQuadraticField:108 | 5 |
| `hasSubst_translatedY_subst` | Lib.CM.Integrality.LogTheta:497 | 5 |

