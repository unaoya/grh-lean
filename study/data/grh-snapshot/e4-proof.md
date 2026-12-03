## grh-snapshot：④ の証明（New の部分）

根 `New.Data.sharpnessVacuumScale_spec`（New.JetEstimates.Sharpness.AdmissibleData:335）。閉包：New の宣言 812（定理 592、行数の合計 8259）、Lib の宣言 3237、New のモジュール：`JetEstimates.Sharpness.AdmissibleData`、`JetEstimates.Sharpness.BoundAttained`、`JetEstimates.Sharpness.GeneralCases`、`JetEstimates.Sharpness.IndicatorValuations`、`JetEstimates.Sharpness.LevelFrame`、`JetEstimates.Sharpness.PowerSeriesCopies`、`JetEstimates.Sharpness.ResolutionForms`、`NumberTheory.Field.CyclotomicDifferent`、`NumberTheory.Field.CyclotomicFrames`、`NumberTheory.Field.FiniteImageTrace`、`NumberTheory.Field.PrimeDecomposition`、`NumberTheory.Field.PrimePartners`、`NumberTheory.Field.PrimeScaleNorm`、`NumberTheory.Field.QuadraticPrimeValuations`、`NumberTheory.Field.WeilData`、`NumberTheory.General.AdelicRepresentatives`、`NumberTheory.Levels.LevelM.ChosenPlaces`、`NumberTheory.Places.PlaceClasses`、`NumberTheory.PrimeSums.LocalPrimeSums`、`NumberTheory.PrimeSums.NearPairs`、`NumberTheory.PrimeSums.PartnerWeightSums`、`Setting.Data`、`Setting.Parameters.FieldTower`、`Setting.Parameters.FieldsAndPlaces`、`Setting.Sizes.Field`、`Setting.Sizes.Magnitudes`、`Setting.Sizes.ScaleAndTowerBounds`、`Setting.Sizes.Weights`、`ThetaFunction.CMConstants.CMCurve`、`ThetaFunction.CMConstants.VacuumCMConstants`、`ThetaFunction.CurveTheta.Exponent`、`ThetaFunction.CurveTheta.FrobeniusCongruence`、`ThetaFunction.CurveTheta.OneCurve`、`ThetaFunction.General.CoefficientMaxima`、`ThetaFunction.General.Copies`、`ThetaFunction.General.CouplingNormalForm`、`ThetaFunction.General.DaggerForms`、`ThetaFunction.General.LineRestriction`、`ThetaFunction.General.LinearSubstitution`、`ThetaFunction.General.QuadraticAutomorphisms`、`ThetaFunction.IntegralVacuum`、`ThetaFunction.JetScale.Periods`、`ThetaFunction.JetScale.VacuumRoot`、`ThetaFunction.LeastValuation`、`ThetaFunction.LeastValuation.CoefficientBounds`、`ThetaFunction.LeastValuation.Couplings`、`ThetaFunction.SpaceTheta.CyclotomicThetaProduct`、`ThetaFunction.SpaceTheta.JetLines`、`ThetaFunction.SpaceTheta.ResolutionProducts`、`ThetaFunction.SpaceTheta.VacuumData`、`ThetaFunction.ThetaProducts.NormalForm`、`ThetaFunction.ThetaProducts.Resolution`、`ThetaFunction.TightFrames.UnitLinearForm`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["AdmissibleData：準備"]
    d17["Data.powerDegree_add_partnerDegree_le_of_isNearPair"]
    d18["Data.sharpnessVacuumConjugateBound_le"]
    d19[["Data.sharpnessVacuumScale_spec"]]
    d20["Data.sharpnessVacuumScale_spec_of_degreeConditions"]
    d53["_private.New.JetEstimates.Sharpness.AdmissibleData.0.New.Data.fitsSmallPrimeCouplings"]
  end
  subgraph s1["BoundAttained：準備"]
    d52["sharpnessVacuumScale_spec_of_tightFrame"]
  end
  subgraph s2["GeneralCases：準備"]
    d54["_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees"]
    d55["_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings"]
  end
  subgraph s3["IndicatorValuations：準備"]
    d46["exists_integral_isThetaFunction_twelveTaylor_eq"]
    d47["exists_le_norm_coeff_indicatorDatum"]
    d49["norm_le_norm_indicatorDatumMax"]
  end
  subgraph s4["PowerSeriesCopies：準備"]
    d44["coeff_prod_rename_copyEmbedding"]
  end
  subgraph s5["CyclotomicFrames：準備"]
    d23["IsTightFrame.pairedFrameLength_spec"]
    d28["frameCopies_spec"]
    d34["pairedOrbitVector_spec"]
  end
  subgraph s6["PrimeDecomposition：Decomposition of rational primes in E"]
    d27["forall_map_galOfPlaceInt_eq_pow_iff"]
  end
  subgraph s7["FieldsAndPlaces：Roots of unity of E and norms to K"]
    d40["zetaExponent_spec"]
  end
  subgraph s8["Field：Bounds for the different and the root discriminant at infinity"]
    d25["differentCyclotomicFactor_spec"]
  end
  subgraph s9["Exponent：Step 2: the functional equation"]
    d2["exponentCongruenceCoeff_spec"]
    d3["exponentFrobeniusTail_spec"]
    d15["scaledExponentFrobeniusTail_spec"]
  end
  subgraph s10["Exponent：Step 3: solving the functional equation"]
    d10["norm_coeff_exponentSeries_sub_le_of_ramified"]
  end
  subgraph s11["Exponent：Step 4: the unit"]
    d1["exponentAtRoot_spec"]
    d4["inertExponentTsum_spec"]
  end
  subgraph s12["FrobeniusCongruence：The Frobenius congruence for `θ`"]
    d16["thetaFrobeniusRemainder_spec"]
  end
  subgraph s13["FrobeniusCongruence：The coefficient of `z ^ (p - 1)` in `x` at an inert prime"]
    d11["norm_coeff_pow_taylorVia_translatedX_lt_one"]
  end
  subgraph s14["OneCurve：準備"]
    d9["maxDerivPower_spec"]
    d12["norm_factorial_coeff_subst_add_le"]
    d51["pow_le_of_submultiplicative"]
  end
  subgraph s15["Copies：準備"]
    d50["padicInt_neg_one_sum_four_squares"]
  end
  subgraph s16["IntegralVacuum：準備"]
    d26["exists_isResolutionProduct_of_isTightFrame"]
  end
  subgraph s17["Periods：準備"]
    d31["norm_iota_vacuumRoot"]
    d32["norm_iota_vacuumRoot_eq_one"]
    d37["span_vacuumRoot_eq"]
    d48["finAdeleRepresentativeModulo_inv_spec"]
  end
  subgraph s18["LeastValuation：準備"]
    d5["leastValLE_of_unit_coefficients"]
    d7["leastValLE_six_of_isCouplingFamily"]
    d8["leastValLE_zero_of_span"]
  end
  subgraph s19["CoefficientBounds：Least valuations of coefficients of theta products"]
    d0["LeastValLE.exists_monomial"]
    d13["prod_rescale_theta_mem"]
  end
  subgraph s20["Couplings：The coefficient of a product of couplings in a product of copies"]
    d6["leastValLE_partnerDegree_of_isCouplingFamily"]
    d21["IsCouplingFamily.norm_coeff_pairExponent"]
    d22["IsCouplingFamily.norm_coeff_powerDegree"]
  end
  subgraph s21["CyclotomicThetaProduct：準備"]
    d30["isThetaProduct_of_fourierRepresentatives"]
  end
  subgraph s22["JetLines：準備"]
    d41["Space.iteratedDeriv_integral_exp_mul_realVac"]
    d42["Space.jetSeries_eq_prod_of_entireTheta_smul"]
    d43["Space.taylor_line_eq_subst_jetSeries"]
  end
  subgraph s23["ResolutionProducts：Vectors built from sections along a tight frame"]
    d24["IsResolutionProduct.norm_iota_apply_le_one"]
    d36["resolutionProductReconstruction_spec"]
  end
  subgraph s24["VacuumData：The integral vacuum in rank one"]
    d39["vacuumBounds_of_fourierExpansion"]
  end
  subgraph s25["NormalForm：Partners of places and couplings"]
    d33["norm_pow_sub_conj_partner_le"]
    d35["piPrimeInt_dvd_sum_linearSeries_sub_coupling"]
  end
  subgraph s26["NormalForm：The normal form of products of theta functions"]
    d14["rescale_thetaProd_eq_mul_expSubst"]
    d29["hasNormalForm_atRoot"]
    d45["dvd_sum_subst_sub_couplingSum"]
  end
  subgraph s27["UnitLinearForm：準備"]
    d38["unitLinearVector_spec"]
  end
  d1 --> d4
  d1 --> d10
  d2 --> d15
  d3 --> d16
  d4 --> d2
  d4 --> d11
  d5 --> d12
  d5 --> d13
  d5 --> d50
  d5 --> d51
  d6 --> d13
  d6 --> d21
  d6 --> d50
  d7 --> d6
  d10 --> d2
  d12 --> d9
  d15 --> d3
  d19 --> d18
  d19 --> d20
  d20 --> d25
  d20 --> d28
  d20 --> d34
  d20 --> d38
  d20 --> d52
  d20 --> d53
  d21 --> d22
  d24 --> d40
  d26 --> d36
  d28 --> d40
  d29 --> d1
  d29 --> d14
  d29 --> d35
  d29 --> d45
  d30 --> d36
  d30 --> d42
  d31 --> d40
  d32 --> d37
  d33 --> d27
  d34 --> d23
  d34 --> d40
  d35 --> d33
  d36 --> d24
  d37 --> d31
  d37 --> d48
  d38 --> d31
  d39 --> d40
  d42 --> d43
  d43 --> d41
  d46 --> d26
  d46 --> d42
  d47 --> d0
  d47 --> d30
  d47 --> d39
  d47 --> d44
  d47 --> d46
  d47 --> d49
  d49 --> d40
  d52 --> d47
  d52 --> d54
  d52 --> d55
  d53 --> d17
  d54 --> d7
  d54 --> d8
  d54 --> d29
  d54 --> d32
  d55 --> d5
  d55 --> d7
  d55 --> d29
  d55 --> d32
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。30 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 756 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `Data.powerDegree_add_partnerDegree_le_of_isNearPair` | JetEstimates.Sharpness.AdmissibleData:84 | thm | 38 | Let `p ≤ k = D.k` be a prime that does not split in `ℚ(√-d)` and `l` a degree satisfying the local sharpness conditions at the weights `κ(τ) = D.weight τ`. |
| `_private.New.JetEstimates.Sharpness.AdmissibleData.0.New.Data.fitsSmallPrimeCouplings` | JetEstimates.Sharpness.AdmissibleData:123 | thm | 67 |  |
| `Data.sharpnessVacuumConjugateBound_le` | JetEstimates.Sharpness.AdmissibleData:264 | thm | 35 | Degrees at most `2 b` give the numerical exponential bound. |
| `Data.sharpnessVacuumScale_spec_of_degreeConditions` | JetEstimates.Sharpness.AdmissibleData:300 | thm | 34 | Sharpness with explicit local degree conditions and the multiplicative conjugate bound. |
| `Data.sharpnessVacuumScale_spec` | JetEstimates.Sharpness.AdmissibleData:335 | thm | 29 | Sharpness. |
| `sharpnessVacuumScale_spec_of_tightFrame` | JetEstimates.Sharpness.BoundAttained:37 | thm | 68 | A tight frame and the local coupling conditions attain the predicted valuation in a residue indicator, with a nonzero normalization whose conjugates are controlled by the vacuum bound. |
| `_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees` | JetEstimates.Sharpness.GeneralCases:132 | thm | 35 |  |
| `_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings` | JetEstimates.Sharpness.GeneralCases:168 | thm | 55 |  |
| `exists_integral_isThetaFunction_twelveTaylor_eq` | JetEstimates.Sharpness.IndicatorValuations:66 | thm | 47 | Build an integral theta vector from twelve products of frame sections at the prescribed level. |
| `norm_le_norm_indicatorDatumMax` | JetEstimates.Sharpness.IndicatorValuations:114 | thm | 56 | Fourier inversion bounds a scaled linear evaluation by the maximum on residue indicators. |
| `exists_le_norm_coeff_indicatorDatum` | JetEstimates.Sharpness.IndicatorValuations:171 | thm | 38 | A valuation attained in twelve independent copies transfers to a coefficient of an indicator datum. |
| `coeff_prod_rename_copyEmbedding` | JetEstimates.Sharpness.PowerSeriesCopies:42 | thm | 31 | The coefficient at `copyExponent α` of a product of series, each in the variables of its own copy, is the product of the coefficients at the exponents `α b` of the copies. |
| `IsTightFrame.pairedFrameLength_spec` | NumberTheory.Field.CyclotomicFrames:158 | thm | 40 | Let `w` be a tight frame of length `M` with multiplicities `1`, meaning each member is taken once. |
| `pairedOrbitVector_spec` | NumberTheory.Field.CyclotomicFrames:590 | thm | 31 | Put `f = φ(q₁)` and `β = quadGen d = (1 + √-d) / 2`, and let `j = ceilLogQ₁` be the least integer with `2 ^ j ≥ q₁`. |
| `frameCopies_spec` | NumberTheory.Field.CyclotomicFrames:692 | thm | 38 | Let `v` be a tight frame with multiplicities 1 of a length `h` prime to `q₁`. |
| `forall_map_galOfPlaceInt_eq_pow_iff` | NumberTheory.Field.PrimeDecomposition:105 | thm | 39 | Let `E = P.E s`, `p ∤ q₁ = P.q₁ s` be prime, and `φ : 𝓞 E → R` a ring map to characteristic `p`. |
| `zetaExponent_spec` | Setting.Parameters.FieldsAndPlaces:292 | thm | 32 | For parameters `P : Parameters` and a level `s` (both implicit), every root of unity `y` (element of finite order) of the field `P.E s` is a power `ζ P s ^ k` with `k < P.q₁ s`. |
| `differentCyclotomicFactor_spec` | Setting.Sizes.Field:25 | thm | 34 | For the norm `A = differentCyclotomicFactor v` of the derivative of the fixed cyclotomic polynomial, `A > 0`, `｜log A｜ ≤ P.constantBound` and `｜P.deltaE s｜_v = A * towerDeg s * √d`. |
| `exponentFrobeniusTail_spec` | ThetaFunction.CurveTheta.Exponent:310 | thm | 30 | The Frobenius congruence for `g^♭ = C.negLogThetaPart`, the part of `g = -log θ` in the degrees `≡ p + 1` mod `q_p - 1`. |
| `scaledExponentFrobeniusTail_spec` | ThetaFunction.CurveTheta.Exponent:349 | thm | 39 | The Frobenius congruence for `f(z) = g^♭(ϖ z)`. |
| `exponentCongruenceCoeff_spec` | ThetaFunction.CurveTheta.Exponent:400 | thm | 46 | The functional equation, modulo `π_p`, for the exponent `Ξ₁`. |
| `norm_coeff_exponentSeries_sub_le_of_ramified` | ThetaFunction.CurveTheta.Exponent:513 | thm | 45 | Let `p = d`, so that `π_p = piPrimeInt d` is `√-d`, `q_p = primeNorm d p` is `p` and `ρ_p = varpiValuation d p` is `1 / (2 p - 2)`. |
| `inertExponentTsum_spec` | ThetaFunction.CurveTheta.Exponent:690 | thm | 37 | The exponent modulo `π_p` at an inert prime. |
| `exponentAtRoot_spec` | ThetaFunction.CurveTheta.Exponent:813 | thm | 47 | At the scale root `ϖ`, the rescaled theta series is `W * exp(c_ϖ Ξ)`, with `W` and `Ξ` integral and `c_ϖ = ϖ ^ (p + 1) / p`. |
| `thetaFrobeniusRemainder_spec` | ThetaFunction.CurveTheta.FrobeniusCongruence:160 | thm | 32 | At a non-split prime the correction term `H` is integral and `θ(π_p z) = θ(z)^q_p (1 + π_p H)`. |
| `norm_coeff_pow_taylorVia_translatedX_lt_one` | ThetaFunction.CurveTheta.FrobeniusCongruence:318 | thm | 36 | Let `d ≡ 7` modulo `8` be a prime and `p = 2 m + 1` a prime that is inert in `ℚ(√-d)`. |
| `pow_le_of_submultiplicative` | ThetaFunction.CurveTheta.OneCurve:42 | thm | 33 | Let `0 < b ≤ 1`, and let `c` be a submultiplicative sequence in `[0, 1]` with `c 0 = 1`. |
| `maxDerivPower_spec` | ThetaFunction.CurveTheta.OneCurve:131 | thm | 34 | This power of the translated coordinate attains the greatest derivative norm. |
| `norm_factorial_coeff_subst_add_le` | ThetaFunction.CurveTheta.OneCurve:218 | thm | 31 | The derivative obtained by substituting `z₀ + z₁` is bounded by the product of the one-variable derivative maxima. |
| `padicInt_neg_one_sum_four_squares` | ThetaFunction.General.Copies:198 | thm | 62 | For the argument `-1`, four squares can be produced by Hensel lifting a finite residue solution. |
| `exists_isResolutionProduct_of_isTightFrame` | ThetaFunction.IntegralVacuum:104 | thm | 33 | Let `V` be a standard space (signs `1`, point the identity). |
| `finAdeleRepresentativeModulo_inv_spec` | ThetaFunction.JetScale.Periods:70 | thm | 32 | If `N a` is integral, the rational representative `y` of `a⁻¹` modulo `p N` satisfies `a y ∈ Ô E` and `｜φ(a y)｜ = 1` for any `p`-adic embedding `φ`, extended to finite adeles. |
| `norm_iota_vacuumRoot` | ThetaFunction.JetScale.Periods:133 | thm | 30 | At a `p`-adic place `ιₚ` of `ℂ`, the absolute value of `vacuumRoot` is inverse to that of the finite idele `α = P.α s` of the Weil data at the place of `weightEmbedding ιₚ τ : y ↦ ιₚ (τ ȳ)`, for every `τ` in the CM type. |
| `span_vacuumRoot_eq` | ThetaFunction.JetScale.Periods:164 | thm | 31 | At a `p`-adic place `ιₚ` of `ℂ` with valuation ring `embValRing`, the number `vacuumRoot` generates the module spanned by `τ(𝔞̄₀)⁻¹`, the set of the `τ ȳ` with `y` in `𝔞₀⁻¹`. |
| `norm_iota_vacuumRoot_eq_one` | ThetaFunction.JetScale.Periods:240 | thm | 30 | If the prime `p` does not divide `q₁ = P.q₁ s`, the order of the roots of unity that generate `E = P.E s` over `K`, then `vacuumRoot` is a unit at the `p`-adic place `ιₚ` of `ℂ`. |
| `leastValLE_six_of_isCouplingFamily` | ThetaFunction.LeastValuation:23 | thm | 52 | Couplings. |
| `leastValLE_of_unit_coefficients` | ThetaFunction.LeastValuation:84 | thm | 46 | If one of the forms `μ_j` has unit coefficients, then `val₆(ν) ≤ γ_p ｜ν｜ - v(ν!)`: some coefficient of degree `ν` in some product `∏ (H_c Θ)(z_c)` over six copies `z_c` of the variables, with `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j` and `H_ |
| `leastValLE_zero_of_span` | ThetaFunction.LeastValuation:131 | thm | 38 | If each coordinate `z_x`, up to a unit `s`, is a combination `∑ a x j • μ_j z` with coefficients in the ring `valRingCp p` of integers of `ℂ_p`, then `val₆(ν) ≤ 0` in every degree `ν`: some coefficient of degree `ν` in some product `∏ (H_c  |
| `LeastValLE.exists_monomial` | ThetaFunction.LeastValuation.CoefficientBounds:171 | thm | 33 | Let `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j`. |
| `prod_rescale_theta_mem` | ThetaFunction.LeastValuation.CoefficientBounds:205 | thm | 33 | Let `θ` and `y` be the Taylor series of `C.θ` and `C.translatedY`, read in `ℂ_p` through the place `ιₚ`, for a lattice `C` with multiplication by the integers of `ℚ(√-d)`: `C.θ` is its normalized sigma function translated by the marked poin |
| `IsCouplingFamily.norm_coeff_powerDegree` | ThetaFunction.LeastValuation.Couplings:262 | thm | 36 | Let `Ξ = ∑ l a b • Γ_a ^ p ^ b` be the coupling sum over odd `a`, where `Γ_a` is the sum of all `z_τ ^ p ^ a * z_(pr a τ)`, with units `l a 0`, and let `Ξ_τ = ∂Ξ / ∂z_(τ⁺)`, `τ⁺ = pr (e τ) τ`, for `τ` in a coupling family `Φ₀` (each `z_τ ^  |
| `IsCouplingFamily.norm_coeff_pairExponent` | ThetaFunction.LeastValuation.Couplings:383 | thm | 64 | Let `Ξ = ∑ l a b • Γ_a ^ p ^ b` be the coupling sum over odd `a`, where `Γ_a` is the sum of all `z_τ ^ p ^ a * z_(pr a τ)`, and let `ν' = powerDegree p Φ₀ e j`, `ν'' = partnerDegree pr Φ₀ e j` be the degrees of `∏ z_τ ^ (p ^ e τ * j τ)` and |
| `leastValLE_partnerDegree_of_isCouplingFamily` | ThetaFunction.LeastValuation.Couplings:533 | thm | 76 | Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, and let `θ`, `y` be the series over `ℂ_[p]` of the normalized theta function `C.θ` and of the function `C.translatedY` of `℘` and `℘'` at `z + t`. |
| `isThetaProduct_of_fourierRepresentatives` | ThetaFunction.SpaceTheta.CyclotomicThetaProduct:163 | thm | 35 | The repeated powers of `ζ` reconstruct the theta product from the given Fourier representatives and any point where the vacuum theta function is nonzero. |
| `Space.iteratedDeriv_integral_exp_mul_realVac` | ThetaFunction.SpaceTheta.JetLines:23 | thm | 34 | Differentiation under the integral: for `f` in the Schwartz space `𝒮 V` of the hermitian space `V : Space E n 1` over the CM field `E` and a continuous conjugate-linear form `L`, the `k`-th derivative at `0` of `t ↦ ∫ exp (t * L w) * g w` i |
| `Space.taylor_line_eq_subst_jetSeries` | ThetaFunction.SpaceTheta.JetLines:60 | thm | 37 | Let `V` be a hermitian space with all signs `1` and let `f` lie in `V.finitePart`, the span of the translates of the vacuum under the finite Heisenberg operators. |
| `Space.jetSeries_eq_prod_of_entireTheta_smul` | ThetaFunction.SpaceTheta.JetLines:129 | thm | 36 | Let `V` have all signs `1`, so that `xᴴJx` is the identity at the infinite places. |
| `IsResolutionProduct.norm_iota_apply_le_one` | ThetaFunction.SpaceTheta.ResolutionProducts:131 | thm | 42 | Let `δ δ̄ = N ≠ 0` for an integer `δ` of `K`, and let `b δ̄` lie in the lattice `C.Λ`. |
| `resolutionProductReconstruction_spec` | ThetaFunction.SpaceTheta.ResolutionProducts:245 | thm | 81 | The Fourier reconstruction is the resolution product, has integral values and satisfies the theta translation law for the lattice scaled by the conjugate of `δ`. |
| `vacuumBounds_of_fourierExpansion` | ThetaFunction.SpaceTheta.VacuumData:91 | thm | 56 | A supplied Fourier expansion proves integrality and the conjugate bound for its scale. |
| `norm_pow_sub_conj_partner_le` | ThetaFunction.ThetaProducts.NormalForm:78 | thm | 43 | Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s` adjoined, `s` being the level in the tower of these fields. |
| `piPrimeInt_dvd_sum_linearSeries_sub_coupling` | ThetaFunction.ThetaProducts.NormalForm:184 | thm | 34 | Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s` adjoined, `s` being the tower level, and let `e` be in `I_p° = partnerExponents P.d p`. |
| `dvd_sum_subst_sub_couplingSum` | ThetaFunction.ThetaProducts.NormalForm:239 | thm | 52 | Let `π ∣ p`, let `Ξ` be a series in one variable congruent to `∑ λ_{e j} (z ^ p ^ e * z) ^ p ^ j` modulo `π`, the sum over `e ∈ S` and `j` with `λ_{e j} = l e j`, and let `partner e` be a self-map of the set `Φ` of places, with `Γ_e = coupl |
| `rescale_thetaProd_eq_mul_expSubst` | ThetaFunction.ThetaProducts.NormalForm:323 | thm | 30 | Let `C` be a lattice with complex multiplication by the integers of `ℚ(√-d)` and a point of order two, and `θ = taylorVia ιₚ C.θ` the Taylor series of its theta function, read in `ℂ_p` by the embedding `ιₚ` of `ℂ`. |
| `hasNormalForm_atRoot` | ThetaFunction.ThetaProducts.NormalForm:358 | thm | 44 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be  |
| `unitLinearVector_spec` | ThetaFunction.TightFrames.UnitLinearForm:21 | thm | 30 | Put `f = φ(q₁)` and `β = (1 + √-d) / 2`, and let `j` be the least integer with `2 ^ j ≥ q₁`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 485。フォルダごと：`Lib.General.NumberTheory`（61）、`Lib.CM.FormalGroup`（56）、`Lib.General.Algebra`（55）、`Lib.CM.Integrality`（55）、`Lib.Weil.Construction`（44）、`Lib.Adelic.FiniteAdeles`（38）、`Lib.CM.Sigma`（37）、`Lib.Weil.ThetaExpansions`（32）、`Lib.ClassField.Places`（18）、`Lib.Shimura.ComplexTheta`（11）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `map_star_complex` | Lib.General.NumberTheory.NumberFieldEmbeddings:104 | 16 |
| `isSeriesGenerator_translatedY` | Lib.CM.Integrality.IntegralParameter:256 | 11 |
| `Nat.Coprime.norm_natCast_eq_one` | Lib.General.Algebra.AdicCompletion:173 | 10 |
| `constantCoeff_negLogTheta` | Lib.CM.Integrality.LogTheta:164 | 8 |
| `isUnit_integer_iff_norm_eq_one` | Lib.General.Algebra.IntegralPowerSeries:98 | 8 |
| `IsSeriesGenerator.generator_mem` | Lib.CM.Integrality.IntegralParameter:159 | 7 |
| `constantCoeff_linearSeries` | Lib.General.Algebra.IntegralPowerSeries:102 | 7 |
| `norm_piPrime_lt_one` | Lib.CM.FormalGroup.PrimeNotation:313 | 7 |
| `scaledFormalSeries_spec` | Lib.CM.FormalGroup.FormalParameter:349 | 7 |
| `IsTightFrame.finiteImage_mem` | Lib.Weil.Construction.TightFrames:35 | 7 |
| `IsTightFrame.sum_mul_conj` | Lib.Weil.Construction.TightFrames:37 | 6 |
| `QuadField.sqrtNegD_coe` | Lib.General.NumberTheory.ImaginaryQuadraticField:108 | 5 |
| `rescale_mem_range_seriesToCp` | Lib.CM.FormalGroup.FormalParameter:377 | 5 |
| `constantCoeff_taylorVia` | Lib.CM.Sigma.ThetaSections:887 | 5 |
| `algebraMap_mem_Ô` | Lib.Adelic.FiniteAdeles.Basic:546 | 5 |

