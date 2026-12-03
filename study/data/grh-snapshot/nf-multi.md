## grh-snapshot：一変数から多変数へ（定理 5）

根 `New.Parameters.hasNormalForm_atRoot`（New.ThetaFunction.ThetaProducts.NormalForm:374）。閉包：New の宣言 182（定理 125、行数の合計 1819）、Lib の宣言 870、New のモジュール：`NumberTheory.Field.CyclotomicDifferent`、`NumberTheory.Field.PrimeDecomposition`、`NumberTheory.Field.PrimePartners`、`NumberTheory.Field.PrimeScaleNorm`、`NumberTheory.Field.QuadraticPrimeValuations`、`Setting.Parameters.FieldTower`、`Setting.Parameters.FieldsAndPlaces`、`ThetaFunction.CMConstants.CMCurve`、`ThetaFunction.CurveTheta.Exponent`、`ThetaFunction.CurveTheta.FrobeniusCongruence`、`ThetaFunction.General.CouplingNormalForm`、`ThetaFunction.General.DaggerForms`、`ThetaFunction.General.LinearSubstitution`、`ThetaFunction.ThetaProducts.NormalForm`、`ThetaFunction.ThetaProducts.Resolution`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。箱として扱い中に入らない宣言：`New.CMLattice.exponentAtRoot_spec`。）

```mermaid
flowchart TD
  subgraph s0["CyclotomicDifferent：The different of E and an imaginary generator"]
    d43["betaKInE"]
    d47["differentIdeal_eq_span_and_adjoin_eq_top"]
    d59["map_differentIdeal_adjoin_eq_span"]
    d69["span_derivative_cyclotomic_dvd_differentIdeal"]
    d70["sqrtNegDInE"]
    d72["zetaInt"]
  end
  subgraph s1["PrimeDecomposition：Decomposition of rational primes in E"]
    d41["IsIdOrConjWithSign"]
    d50["forall_map_galOfPlaceInt_eq_pow_iff"]
    d52["galOfPlaceInt"]
  end
  subgraph s2["PrimePartners：準備"]
    d62["partner"]
  end
  subgraph s3["PrimeScaleNorm：準備"]
    d91["norm_pow_succ_div_mul_piPrimeInt"]
  end
  subgraph s4["QuadraticPrimeValuations：準備"]
    d88["norm_piPrime_le_norm_natCast"]
    d90["norm_piPrime_pow_div_le"]
    d92["reducePiPrime"]
  end
  subgraph s5["FieldTower：準備"]
    d39["Parameters"]
    d40["E"]
    d42["K"]
    d44["chiK_eq_one_of_dvd"]
    d46["d"]
    d48["dvd_d_add_one_div_four_of_dvd_q₁"]
    d54["instAlgebraSubtypeComplexMemIntermediateFieldRatKE"]
    d57["instFieldE"]
    d58["irreducible_cyclotomic"]
    d66["q₀"]
    d67["q₁"]
    d71["toCycloField"]
    d73["Φ"]
    d94["towerDeg"]
  end
  subgraph s6["FieldsAndPlaces：準備"]
    d51["galOfPlace"]
    d55["instCMTypeE"]
    d56["instCommGroupΦ"]
    d64["placeMulEquiv"]
    d65["placeOfInt"]
    d74["ζ"]
  end
  subgraph s7["CMCurve：準備"]
    d45["cmCurve"]
  end
  subgraph s8["Exponent：準備"]
    d76["congruencePart_eq_smul_X_pow_add"]
    d77["congruenceTail"]
    d85["integralCoeffSeries"]
    d87["leastCongruentDegree"]
    d89["norm_piPrime_mul_pow_leastCongruentDegree_div"]
  end
  subgraph s9["Exponent：Step 1: averaging"]
    d3["expSubst_negLogThetaPart_sub_mem"]
    d11["exponentSeries"]
    d16["integralThetaFactor"]
    d19["negLogThetaPart"]
  end
  subgraph s10["Exponent：Step 2: the functional equation"]
    d0["classLeadingCoeff"]
    d1["classRemainder"]
    d2["classRemainder_spec"]
    d5["exponentCongruenceCoeff"]
    d6["exponentCongruenceCoeff_spec"]
    d8["exponentFrobeniusTail"]
    d9["exponentFrobeniusTail_spec"]
    d10["exponentLeadingCoeff"]
    d15["integralSeriesInFormalParameter"]
    d28["scaledExponentFrobeniusTail"]
    d29["scaledExponentFrobeniusTail_spec"]
  end
  subgraph s11["Exponent：Step 3: solving the functional equation"]
    d13["integralExponentOfInert"]
    d14["integralExponentOfRamified"]
    d20["norm_coeff_exponentSeries_sub_le_of_inert"]
    d21["norm_coeff_exponentSeries_sub_le_of_ramified"]
  end
  subgraph s12["Exponent：Step 4: the unit"]
    d4(["箱：exponentAtRoot_spec"])
    d7["exponentCouplingCoefficient"]
    d12["integralExponentAtRoot"]
    d86["integralHalfOfOddPrime"]
  end
  subgraph s13["FrobeniusCongruence：The Frobenius congruence for `θ`"]
    d17["negLogThetaFrobeniusQuotient"]
    d18["negLogThetaFrobeniusQuotient_spec"]
    d22["norm_coeff_smul_negLogTheta_sub_rescale_le"]
    d23["norm_piPrime_mul_coeff_negLogTheta_le_one"]
    d26["rescaledThetaPolynomial"]
    d27["rescaledThetaPolynomial_spec"]
    d31["thetaRescaleQuotientSubOneDivPrime"]
    d32["thetaRescaleQuotientSubOneDivPrime_spec"]
  end
  subgraph s14["CouplingNormalForm：準備"]
    d33["HasNormalForm"]
    d34["HasNormalForm.of_dvd_sub"]
    d78["coupling"]
    d79["couplingSum"]
  end
  subgraph s15["DaggerForms：準備"]
    d80["dagger"]
    d81["daggerForms"]
  end
  subgraph s16["LinearSubstitution：準備"]
    d75["coeff_subst_linearSeries"]
  end
  subgraph s17["NormalForm：Partners of places and couplings"]
    d49["dvd_pow_sub_sum_partner"]
    d60["norm_conj_pow_sub_partner_le"]
    d61["norm_pow_sub_conj_partner_le"]
    d63["piPrimeInt_dvd_sum_linearSeries_sub_coupling"]
    d68["reducePiPrime_galOfPartner_star_eq_pow"]
    d93["ringOfIntegersToValRing"]
  end
  subgraph s18["NormalForm：The normal form of products of theta functions"]
    d24["rescale_mem_range_of_mem_multiSeriesRing"]
    d25["rescale_thetaProd_eq_mul_expSubst"]
    d53[["hasNormalForm_atRoot"]]
    d83["dvd_sum_subst_sub_couplingSum"]
  end
  subgraph s19["Resolution：Resolutions of the identity, integrality above a prime, and products of theta series"]
    d30["thetaProd"]
    d35["IsIntegralAbove"]
    d36["IsIntegralAbove.coprimeDenominator"]
    d37["IsResolution"]
    d38["IsResolution.sum_smul_linearSeries"]
    d82["div_pow_padicValNat_coprime_and_mul_mem_Ô"]
    d84["finiteAdeleCoprimeDenominator"]
  end
  d0 --> d15
  d1 --> d15
  d1 --> d77
  d2 --> d0
  d2 --> d1
  d2 --> d76
  d3 --> d19
  d4 --> d7
  d4 --> d12
  d4 --> d16
  d5 --> d10
  d5 --> d89
  d6 --> d5
  d6 --> d11
  d6 --> d29
  d7 --> d5
  d7 --> d86
  d8 --> d1
  d8 --> d17
  d8 --> d87
  d9 --> d2
  d9 --> d8
  d9 --> d10
  d9 --> d19
  d10 --> d0
  d10 --> d18
  d10 --> d87
  d11 --> d19
  d12 --> d13
  d12 --> d14
  d12 --> d86
  d12 --> d92
  d13 --> d20
  d13 --> d85
  d14 --> d21
  d14 --> d85
  d16 --> d3
  d18 --> d17
  d18 --> d32
  d20 --> d6
  d20 --> d90
  d21 --> d6
  d21 --> d90
  d22 --> d23
  d23 --> d88
  d24 --> d75
  d25 --> d30
  d25 --> d75
  d27 --> d26
  d28 --> d9
  d29 --> d28
  d31 --> d26
  d32 --> d22
  d32 --> d27
  d32 --> d31
  d33 --> d79
  d34 --> d33
  d36 --> d84
  d37 --> d80
  d38 --> d37
  d38 --> d81
  d40 --> d42
  d40 --> d67
  d41 --> d55
  d42 --> d46
  d43 --> d54
  d44 --> d48
  d45 --> d46
  d45 --> d66
  d46 --> d39
  d47 --> d69
  d48 --> d46
  d48 --> d67
  d49 --> d60
  d49 --> d80
  d50 --> d41
  d50 --> d43
  d50 --> d47
  d50 --> d52
  d50 --> d65
  d50 --> d72
  d51 --> d56
  d52 --> d51
  d53 --> d4
  d53 --> d24
  d53 --> d25
  d53 --> d34
  d53 --> d45
  d53 --> d63
  d53 --> d83
  d53 --> d91
  d54 --> d57
  d55 --> d51
  d56 --> d54
  d56 --> d71
  d56 --> d73
  d57 --> d40
  d58 --> d42
  d58 --> d44
  d59 --> d71
  d60 --> d35
  d60 --> d36
  d60 --> d61
  d60 --> d82
  d61 --> d62
  d61 --> d68
  d62 --> d65
  d63 --> d38
  d63 --> d49
  d63 --> d78
  d64 --> d51
  d64 --> d58
  d65 --> d64
  d66 --> d39
  d67 --> d66
  d67 --> d94
  d68 --> d50
  d68 --> d92
  d68 --> d93
  d69 --> d44
  d69 --> d59
  d69 --> d70
  d70 --> d54
  d71 --> d57
  d72 --> d74
  d73 --> d57
  d74 --> d54
  d76 --> d77
  d79 --> d78
  d81 --> d80
  d83 --> d79
  d89 --> d87
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根、丸は箱。15 行未満の定理（合わせて 87 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `zetaInt` | NumberTheory.Field.CyclotomicDifferent:38 | def | 3 | The chosen primitive `q₁`-th root of unity as an element of `𝓞 E`. |
| `betaKInE` | NumberTheory.Field.CyclotomicDifferent:48 | def | 2 | The number `β_K = (1 + √-d) / 2` as an integer of `E`. |
| `sqrtNegDInE` | NumberTheory.Field.CyclotomicDifferent:51 | def | 3 | The integer `√-d = 2 β_K - 1` of `K`, as an element of `𝓞 E`. |
| `map_differentIdeal_adjoin_eq_span` | NumberTheory.Field.CyclotomicDifferent:123 | thm | 25 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. |
| `span_derivative_cyclotomic_dvd_differentIdeal` | NumberTheory.Field.CyclotomicDifferent:149 | thm | 17 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity, and `y` the value at `z` of the derivative of the cyclotomic polynomial of level `q₁`. |
| `differentIdeal_eq_span_and_adjoin_eq_top` | NumberTheory.Field.CyclotomicDifferent:167 | thm | 15 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. |
| `galOfPlaceInt` | NumberTheory.Field.PrimeDecomposition:42 | def | 4 | The ring endomorphism of `𝓞 E` given by the element `σ_v = galOfPlace s v` of `Gal(E/K)` attached to the infinite place `v`. |
| `IsIdOrConjWithSign` | NumberTheory.Field.PrimeDecomposition:69 | def | 4 | The pair `(c, e)` is the identity of `𝓞 E` with the sign `1`, or complex conjugation with the sign `-1`. |
| `forall_map_galOfPlaceInt_eq_pow_iff` | NumberTheory.Field.PrimeDecomposition:105 | thm | 39 | Let `E = P.E s`, `p ∤ q₁ = P.q₁ s` be prime, and `φ : 𝓞 E → R` a ring map to characteristic `p`. |
| `partner` | NumberTheory.Field.PrimePartners:13 | def | 7 | The partner `-p ^ e τ` of an infinite place `τ` of `E`. |
| `norm_pow_succ_div_mul_piPrimeInt` | NumberTheory.Field.PrimeScaleNorm:37 | thm | 21 | Let `p` be non-split in `K = ℚ(√-d)` (`χ_K(p) ≠ 1`) and let `ϖ` have valuation `ρ_p = varpiValuation d p`, which is `1 / (p² - 1)` if `p` is inert and `1 / (2 p - 2)` if `p = d`. |
| `norm_piPrime_le_norm_natCast` | NumberTheory.Field.QuadraticPrimeValuations:76 | thm | 20 | Let `d ≡ 7` modulo `8` and `p` be primes. |
| `norm_piPrime_pow_div_le` | NumberTheory.Field.QuadraticPrimeValuations:137 | thm | 17 | Let `d ≡ 7` mod `8` be a prime and `p` a prime that is non-split in `ℚ(√-d)`. |
| `reducePiPrime` | NumberTheory.Field.QuadraticPrimeValuations:161 | def | 4 | The reduction map `𝒪 → 𝒪 / π_p`, where `𝒪 = valRingCp p` and `π_p = piPrimeInt d`. |
| `Parameters` | Setting.Parameters.FieldTower:26 | inductive | 17 | The fixed parameters: a multiple `q₀` of `1680 = 16 · 3 · 5 · 7` and a prime `d` with `d ≡ q₀/2 - 1 mod q₀`. |
| `q₀` | Setting.Parameters.FieldTower:34 | def | 1 |  |
| `d` | Setting.Parameters.FieldTower:36 | def | 1 |  |
| `towerDeg` | Setting.Parameters.FieldTower:70 | def | 3 | The ratio `q₁ / q₀ = 3 l₀ 2 ^ s`; see `towerDeg_eq`. |
| `q₁` | Setting.Parameters.FieldTower:77 | def | 2 | The order `q₁ = q₀ * towerDeg s` of the root of unity `ζ` that generates `E` over `K`. |
| `dvd_d_add_one_div_four_of_dvd_q₁` | Setting.Parameters.FieldTower:84 | thm | 18 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d ≡ q₀/2 - 1 mod q₀`. |
| `chiK_eq_one_of_dvd` | Setting.Parameters.FieldTower:109 | thm | 19 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d ≡ q₀/2 - 1 mod q₀`. |
| `K` | Setting.Parameters.FieldTower:140 | def | 2 | The imaginary quadratic field K = ℚ(i√d), as a subfield of ℂ. |
| `E` | Setting.Parameters.FieldTower:163 | def | 4 | The field E = K(ζ) obtained from K by adjoining a primitive root of unity ζ of order q₁ = 3^c 2^s q₀. |
| `instAlgebraSubtypeComplexMemIntermediateFieldRatKE` | Setting.Parameters.FieldTower:166 | def | 1 |  |
| `instFieldE` | Setting.Parameters.FieldTower:166 | def | 1 |  |
| `Φ` | Setting.Parameters.FieldTower:168 | def | 3 | The infinite places of the field E = K(ζ) at level s; they carry the group structure of Gal(E/K) (`New.Parameters.galOfPlace`). |
| `irreducible_cyclotomic` | Setting.Parameters.FieldTower:178 | thm | 25 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d`, and let `s` be a natural number. |
| `toCycloField` | Setting.Parameters.FieldTower:204 | def | 9 | A chosen ℚ-algebra embedding of E = K(ζ), ζ of order q₁, into the cyclotomic field ℚ(ζ_{q₁d}). |
| `instCommGroupΦ` | Setting.Parameters.FieldsAndPlaces:69 | def | 13 | The infinite places of E form a commutative group. |
| `galOfPlace` | Setting.Parameters.FieldsAndPlaces:83 | def | 3 | The isomorphism v ↦ σ_v from the group of infinite places of E to Gal(E/K). |
| `placeMulEquiv` | Setting.Parameters.FieldsAndPlaces:87 | def | 4 | The group isomorphism from the group of infinite places of E to (ℤ/q₁)^×. |
| `placeOfInt` | Setting.Parameters.FieldsAndPlaces:92 | def | 4 | The infinite place of E named by the class of the integer ν modulo q₁ if ν is prime to q₁, and the identity place otherwise. |
| `ζ` | Setting.Parameters.FieldsAndPlaces:102 | def | 2 | A chosen primitive q₁-th root of unity ζ in E. |
| `instCMTypeE` | Setting.Parameters.FieldsAndPlaces:105 | def | 5 | The CM type of E: the embedding at the place v is a fixed embedding of E over K composed with the automorphism `New.Parameters.galOfPlace` s v. |
| `cmCurve` | ThetaFunction.CMConstants.CMCurve:21 | def | 5 | The curve `𝓔 = ℂ / Ω₀ 𝓞_K`: a chosen CM lattice that is a complex multiple of `𝓞_K`. |
| `leastCongruentDegree` | ThetaFunction.CurveTheta.Exponent:55 | def | 4 | The least positive degree `i₀ ≡ p + 1` mod `q_p - 1` at a non-split prime: `2` if `p = d`, and `p + 1` if `p` is inert. |
| `congruenceTail` | ThetaFunction.CurveTheta.Exponent:64 | def | 4 | The tail of the residue-class part of a power series after removing its term at degree `i` and shifting down by `i + m`. |
| `congruencePart_eq_smul_X_pow_add` | ThetaFunction.CurveTheta.Exponent:69 | thm | 22 | Let `G` be a series over the ring of integers `𝒪 = valRingCp p` of `ℂ_p`, read over `ℂ_p` by `seriesToCp`, and let `i < m`. |
| `integralCoeffSeries` | ThetaFunction.CurveTheta.Exponent:98 | def | 4 | Read the coefficients of `F` over the valuation ring when their norms are at most one. |
| `norm_piPrime_mul_pow_leastCongruentDegree_div` | ThetaFunction.CurveTheta.Exponent:148 | thm | 21 | Let `d ≡ 7` mod `8` be a prime and `p` a prime with Legendre symbol `chiK d p = (p / d) ≠ 1`. |
| `negLogThetaPart` | ThetaFunction.CurveTheta.Exponent:177 | def | 5 | The series `g^♭`: the part of `g = -log θ` (`C.negLogTheta`) in the degrees `≡ p + 1` mod `q_p - 1`, where `q_p = primeNorm d p` and `θ` is the theta function of `C`, a lattice with complex multiplication by the ring of integers of `ℚ(√-d)` |
| `exponentSeries` | ThetaFunction.CurveTheta.Exponent:183 | def | 4 | The exponent `Ξ₁ = -g^♭(ϖ z) / c_ϖ`, where `g^♭ = C.negLogThetaPart` and `c_ϖ = ϖ ^ (p + 1) / p`. |
| `expSubst_negLogThetaPart_sub_mem` | ThetaFunction.CurveTheta.Exponent:193 | thm | 26 | Let `g = -log θ` and let `g^♭` be its part in the degrees `≡ p + 1` mod `q_p - 1`. |
| `integralThetaFactor` | ThetaFunction.CurveTheta.Exponent:226 | def | 5 | The integral coefficients of `rescale ϖ (expSubst (g^♭ - g))`, with `g^♭ = C.negLogThetaPart` and `g = C.negLogTheta`. |
| `integralSeriesInFormalParameter` | ThetaFunction.CurveTheta.Exponent:251 | def | 6 | The integral series obtained from `H` by substituting `C.inverseFormalParameter`. |
| `classLeadingCoeff` | ThetaFunction.CurveTheta.Exponent:258 | def | 3 | Leading coefficient in the congruence class of `i`. |
| `classRemainder` | ThetaFunction.CurveTheta.Exponent:262 | def | 5 | Remove the term of degree `i` in the congruence class and shift the remaining series down by `i + primeNorm d p - 1`. |
| `classRemainder_spec` | ThetaFunction.CurveTheta.Exponent:268 | thm | 22 | Let `T = C.formalParam` be the formal parameter, the part in the degrees `≡ 1` mod `q_p - 1` of the Taylor series of `C.translatedY`, so that `C.integralSeriesRing = 𝒪[[T]]`. |
| `exponentLeadingCoeff` | ThetaFunction.CurveTheta.Exponent:291 | def | 4 | The coefficient of degree `leastCongruentDegree d p` in the Frobenius quotient written in the formal parameter. |
| `exponentFrobeniusTail` | ThetaFunction.CurveTheta.Exponent:296 | def | 5 | The part of the Frobenius quotient in degrees congruent to `leastCongruentDegree d p` after removing that leading term and dividing by the formal parameter to the power `leastCongruentDegree d p + (primeNorm d p - 1)`. |
| `exponentFrobeniusTail_spec` | ThetaFunction.CurveTheta.Exponent:316 | thm | 32 | The Frobenius congruence for `g^♭ = C.negLogThetaPart`, the part of `g = -log θ` in the degrees `≡ p + 1` mod `q_p - 1`. |
| `scaledExponentFrobeniusTail` | ThetaFunction.CurveTheta.Exponent:349 | def | 7 | Multiply the integral lift of the rescaled Frobenius tail by `Y ^ (i₀ + q_p - 1)`, where `i₀ = leastCongruentDegree d p` and `q_p = primeNorm d p`. |
| `scaledExponentFrobeniusTail_spec` | ThetaFunction.CurveTheta.Exponent:357 | thm | 39 | The Frobenius congruence for `f(z) = g^♭(ϖ z)`. |
| `exponentCongruenceCoeff` | ThetaFunction.CurveTheta.Exponent:397 | def | 10 | The leading coefficient of the Frobenius quotient multiplied by the unit `-π_p * ϖ ^ i₀ / (q_p * (ϖ ^ (p + 1) / p))`, with `i₀ = leastCongruentDegree d p`. |
| `exponentCongruenceCoeff_spec` | ThetaFunction.CurveTheta.Exponent:408 | thm | 46 | The functional equation, modulo `π_p`, for the exponent `Ξ₁`. |
| `norm_coeff_exponentSeries_sub_le_of_inert` | ThetaFunction.CurveTheta.Exponent:484 | thm | 18 | Let `p` be inert in `ℚ(√-d)`, that is, `chiK d p = (p / d) = -1`, so that `π_p = piPrimeInt d` is `p`, `q_p = primeNorm d p` is `p²` and `ρ_p = varpiValuation d p` is `1 / (p² - 1)`. |
| `integralExponentOfInert` | ThetaFunction.CurveTheta.Exponent:503 | def | 7 | At an inert prime, read `exponentSeries ϖ` over the valuation ring. |
| `norm_coeff_exponentSeries_sub_le_of_ramified` | ThetaFunction.CurveTheta.Exponent:521 | thm | 45 | Let `p = d`, so that `π_p = piPrimeInt d` is `√-d`, `q_p = primeNorm d p` is `p` and `ρ_p = varpiValuation d p` is `1 / (2 p - 2)`. |
| `integralExponentOfRamified` | ThetaFunction.CurveTheta.Exponent:567 | def | 9 | At a ramified prime, read `exponentSeries ϖ` over the valuation ring. |
| `integralHalfOfOddPrime` | ThetaFunction.CurveTheta.Exponent:783 | def | 7 | The element `2⁻¹` of the valuation ring at an odd prime. |
| `integralExponentAtRoot` | ThetaFunction.CurveTheta.Exponent:798 | def | 11 | The integral lift of the exponent series at the scale root `ϖ`, using `integralExponentOfRamified` for `p = d` and `integralExponentOfInert` otherwise. |
| `exponentCouplingCoefficient` | ThetaFunction.CurveTheta.Exponent:810 | def | 10 | At an inert prime each coupling coefficient is `λ = exponentCongruenceCoeff hp hϖ`. |
| `exponentAtRoot_spec` | ThetaFunction.CurveTheta.Exponent:821 | thm | 47 | At the scale root `ϖ`, the rescaled theta series is `W * exp(c_ϖ Ξ)`, with `W` and `Ξ` integral and `c_ϖ = ϖ ^ (p + 1) / p`. |
| `rescaledThetaPolynomial` | ThetaFunction.CurveTheta.FrobeniusCongruence:61 | def | 4 | At a non-split prime, this polynomial `R` in the translated Weierstrass coordinate `x` satisfies `R(x(z)) = θ(π_p z) / θ(z)^q_p`. |
| `rescaledThetaPolynomial_spec` | ThetaFunction.CurveTheta.FrobeniusCongruence:66 | thm | 30 | At a non-split prime, `2 deg R < q_p` and `θ(π_p z) = θ(z)^q_p R(x(z))`. |
| `norm_piPrime_mul_coeff_negLogTheta_le_one` | ThetaFunction.CurveTheta.FrobeniusCongruence:111 | thm | 20 | Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split in `ℚ(√-d)`. |
| `norm_coeff_smul_negLogTheta_sub_rescale_le` | ThetaFunction.CurveTheta.FrobeniusCongruence:132 | thm | 23 | Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split in `ℚ(√-d)`. |
| `thetaRescaleQuotientSubOneDivPrime` | ThetaFunction.CurveTheta.FrobeniusCongruence:156 | def | 5 | The rescaled theta quotient `R(x(z))` minus one, divided by `π_p`. |
| `thetaRescaleQuotientSubOneDivPrime_spec` | ThetaFunction.CurveTheta.FrobeniusCongruence:168 | thm | 33 | At a non-split prime the correction term `H` is integral and `θ(π_p z) = θ(z)^q_p (1 + π_p H)`. |
| `negLogThetaFrobeniusQuotient` | ThetaFunction.CurveTheta.FrobeniusCongruence:202 | def | 4 | The quotient `(q_p g(z) - g(π_p z)) / π_p` for the negative logarithm `g = -log θ`. |
| `negLogThetaFrobeniusQuotient_spec` | ThetaFunction.CurveTheta.FrobeniusCongruence:207 | thm | 19 | At a non-split prime the quotient `G` is integral and `q_p g(z) - g(π_p z) = π_p G`. |
| `coupling` | ThetaFunction.General.CouplingNormalForm:58 | def | 4 | The coupling `Γ_e = ∑ z_(τ,i) ^ p ^ e * z_(τ',i)`, summed over all `(τ, i) : Φ × c`, where `τ' = pr e τ` is the partner of `τ`. |
| `couplingSum` | ThetaFunction.General.CouplingNormalForm:63 | def | 5 | The series `Ξ = ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`, where `λ_{e j} = l e j` and `Γ_e` is the coupling for the partner rule `pr`. |
| `HasNormalForm` | ThetaFunction.General.CouplingNormalForm:69 | def | 8 | `F` has the normal form with the given numbers `ϖ` and `λ_{e j} = l e j`: `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral and `c_ϖ = ϖ ^ (p + 1) / p`. |
| `HasNormalForm.of_dvd_sub` | ThetaFunction.General.CouplingNormalForm:162 | thm | 25 | To prove that `F` has the normal form `F(ϖ z) = W exp (c_ϖ Ξ₀)`, where `W` is integral, `c_ϖ = ϖ ^ (p + 1) / p` and `Ξ₀ = couplingSum S pr l`, it is enough to know the exponent modulo a `π` with `‖c_ϖ π‖ ≤ p ^ (-1 / (p - 1))`: it suffices t |
| `dagger` | ThetaFunction.General.DaggerForms:15 | def | 4 | The coefficient at the coordinate `x = (w, c)` of the linear form `y† z = ∑ conj (Φ w (y c)) z (w, c)`, where `Φ w` is the embedding of the CM type at the infinite place `w` and the sum is over all pairs `(w, c)`. |
| `daggerForms` | ThetaFunction.General.DaggerForms:27 | def | 4 | The coefficients of the linear forms `u_j† z` of a family of vectors, read in `ℂ_p` by `ιₚ`. |
| `coeff_subst_linearSeries` | ThetaFunction.General.LinearSubstitution:39 | thm | 17 | The coefficient of `z ^ D` in `g(∑ c_x z_x)` is `c ^ D g⁽ⁿ⁾(0) / D!` with `n = ｜D｜`, where `c ^ D = ∏ c_x ^ D_x`, `D! = ∏ D_x!` and `g⁽ⁿ⁾(0)` is `n!` times the `n`-th coefficient of `g`. |
| `ringOfIntegersToValRing` | ThetaFunction.ThetaProducts.NormalForm:67 | def | 5 | Restrict a map into the `p`-adic complex numbers to the rings of integers. |
| `reducePiPrime_galOfPartner_star_eq_pow` | ThetaFunction.ThetaProducts.NormalForm:88 | thm | 27 | Modulo `π_p`, the map obtained from the partner and conjugation is the `p ^ e`-th power of the map at `τ` on the integers of `P.E s`. |
| `norm_pow_sub_conj_partner_le` | ThetaFunction.ThetaProducts.NormalForm:116 | thm | 21 | Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s` adjoined, `s` being the level in the tower of these fields. |
| `norm_conj_pow_sub_partner_le` | ThetaFunction.ThetaProducts.NormalForm:138 | thm | 29 | Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s` adjoined, `s` being the level in the tower of these fields. |
| `dvd_pow_sub_sum_partner` | ThetaFunction.ThetaProducts.NormalForm:168 | thm | 22 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `e` in `I_p° = partnerExponents P.d p` and `y` a vector over `E` integral above `p`. |
| `piPrimeInt_dvd_sum_linearSeries_sub_coupling` | ThetaFunction.ThetaProducts.NormalForm:200 | thm | 34 | Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s` adjoined, `s` being the tower level, and let `e` be in `I_p° = partnerExponents P.d p`. |
| `dvd_sum_subst_sub_couplingSum` | ThetaFunction.ThetaProducts.NormalForm:255 | thm | 52 | Let `π ∣ p`, let `Ξ` be a series in one variable congruent to `∑ λ_{e j} (z ^ p ^ e * z) ^ p ^ j` modulo `π`, the sum over `e ∈ S` and `j` with `λ_{e j} = l e j`, and let `partner e` be a self-map of the set `Φ` of places, with `Γ_e = coupl |
| `rescale_mem_range_of_mem_multiSeriesRing` | ThetaFunction.ThetaProducts.NormalForm:312 | thm | 26 | Let `d ≡ 7 mod 8` be prime, `C` a lattice with complex multiplication by the integers of `ℚ(√-d)` and a point `t` of order two with `a₁² = 12 ℘(t)`, and `y` the Taylor series at `0`, read in `ℂ_p` by `ιₚ`, of `C.translatedY z = (℘'(z + t) - |
| `rescale_thetaProd_eq_mul_expSubst` | ThetaFunction.ThetaProducts.NormalForm:339 | thm | 30 | Let `C` be a lattice with complex multiplication by the integers of `ℚ(√-d)` and a point of order two, and `θ = taylorVia ιₚ C.θ` the Taylor series of its theta function, read in `ℂ_p` by the embedding `ιₚ` of `ℂ`. |
| `hasNormalForm_atRoot` | ThetaFunction.ThetaProducts.NormalForm:374 | thm | 44 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be  |
| `IsResolution` | ThetaFunction.ThetaProducts.Resolution:56 | def | 8 | The vectors `u j` of `Eⁿ`, taken `m j` times, are a resolution of the identity: `z = ∑ m j (u j† z) u j` for all complex vectors `z` indexed by the pairs `(w, c)`, written in coordinates. |
| `IsIntegralAbove` | ThetaFunction.ThetaProducts.Resolution:65 | def | 5 | The element `y` of the number field `E` is integral at all places above `p`. |
| `div_pow_padicValNat_coprime_and_mul_mem_Ô` | ThetaFunction.ThetaProducts.Resolution:84 | thm | 25 | Removing the entire `p`-part of a nonzero common denominator `M` preserves its ability to clear a family of finite adeles integral at the places above `p`. |
| `finiteAdeleCoprimeDenominator` | ThetaFunction.ThetaProducts.Resolution:110 | def | 5 | Remove the entire `p`-part of a common denominator of a finite family of finite adeles. |
| `IsIntegralAbove.coprimeDenominator` | ThetaFunction.ThetaProducts.Resolution:124 | def | 3 | The prime-to-`p` denominator of a number field element. |
| `IsResolution.sum_smul_linearSeries` | ThetaFunction.ThetaProducts.Resolution:151 | thm | 16 | Let `∑ m_j u_j u_j† = 1` (`IsResolution u m`), where `u j` in `Eⁿ` is read as the complex vector with coordinates `Φ w (u j c)`, and fix `x = (w, c)`. |
| `thetaProd` | ThetaFunction.ThetaProducts.Resolution:168 | def | 9 | The product `∏ θ(μ_j z) ^ m j` of copies of the theta function `C.θ` along linear forms `μ_j`, as a power series with coefficients in `ℂ_p`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 195。フォルダごと：`Lib.CM.FormalGroup`（40）、`Lib.General.NumberTheory`（40）、`Lib.General.Algebra`（37）、`Lib.CM.Integrality`（36）、`Lib.CM.Sigma`（15）、`Lib.ClassField.Places`（11）、`Lib.Adelic.FiniteAdeles`（10）、`Lib.ClassField.GaloisActions`（4）、`Lib.General.Analysis`（2）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `norm_piPrime_lt_one` | Lib.CM.FormalGroup.PrimeNotation:313 | 6 |
| `Nat.Coprime.norm_natCast_eq_one` | Lib.General.Algebra.AdicCompletion:173 | 6 |
| `constantCoeff_negLogTheta` | Lib.CM.Integrality.LogTheta:164 | 6 |
| `piPrimeInt_dvd_natCast` | Lib.CM.FormalGroup.PrimeNotation:345 | 4 |
| `chiK_cases` | Lib.General.NumberTheory.ImaginaryQuadraticField:462 | 4 |
| `isSeriesGenerator_translatedY` | Lib.CM.Integrality.IntegralParameter:256 | 4 |
| `rescale_mem_range_seriesToCp` | Lib.CM.FormalGroup.FormalParameter:377 | 4 |
| `constantCoeff_linearSeries` | Lib.General.Algebra.IntegralPowerSeries:102 | 3 |
| `expSubst_sum` | Lib.General.Algebra.IntegralPowerSeries:230 | 3 |
| `map_I_mul_sqrt_sq` | Lib.General.NumberTheory.PadicLimitsValuation:170 | 3 |
| `PrimeSevenModEight.mod_eight` | Lib.General.NumberTheory.ImaginaryQuadraticField:100 | 3 |
| `dvd_iff_norm_le` | Lib.General.Algebra.SeriesCongruences:332 | 3 |
| `coeff_congruencePart` | Lib.CM.Integrality.IntegralParameter:363 | 3 |
| `map_star_complex` | Lib.General.NumberTheory.NumberFieldEmbeddings:104 | 3 |
| `scaledFormalSeries_spec` | Lib.CM.FormalGroup.FormalParameter:349 | 3 |

