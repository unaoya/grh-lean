## grh-snapshot：一変数の正規形（命題 6）

根 `New.CMLattice.exponentAtRoot_spec`（New.Derivatives.FormalGroup.Exponent:855）。閉包：New の宣言 83（定理 61、行数の合計 1069）、Lib の宣言 756、New のモジュール：`Derivatives.FormalGroup.Exponent`、`Derivatives.FormalGroup.FrobeniusCongruence`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["Exponent：準備"]
    d38["congruencePart_eq_smul_X_pow_add"]
    d39["congruenceTail"]
    d40["integralCoeffSeries"]
    d42["leastFlatDegree"]
    d44["norm_piPrime_mul_pow_leastFlatDegree_div"]
    d45["norm_piPrime_pow_div_le"]
  end
  subgraph s1["Exponent：Step 1: averaging"]
    d4["expSubst_negLogThetaPart_sub_mem"]
    d12["exponentSeries"]
    d18["integralThetaFactor"]
    d19["integralThetaFactor_spec"]
    d22["negLogThetaPart"]
  end
  subgraph s2["Exponent：Step 2: the functional equation"]
    d0["classLeadingCoeff"]
    d1["classRemainder"]
    d2["classRemainder_spec"]
    d6["exponentCongruenceCoeff"]
    d7["exponentCongruenceCoeff_spec"]
    d9["exponentFrobeniusTail"]
    d10["exponentFrobeniusTail_spec"]
    d11["exponentLeadingCoeff"]
    d13["inParameter"]
    d34["scaledExponentFrobeniusTail"]
    d35["scaledExponentFrobeniusTail_spec"]
  end
  subgraph s3["Exponent：Step 3: solving the functional equation"]
    d16["integralExponentOfInert"]
    d17["integralExponentOfRamified"]
    d24["norm_coeff_exponentSeries_sub_le_of_inert"]
    d25["norm_coeff_exponentSeries_sub_le_of_ramified"]
    d46["reducePiPrime"]
  end
  subgraph s4["Exponent：Step 4: the unit"]
    d5[["exponentAtRoot_spec"]]
    d8["exponentCouplingCoefficient"]
    d14["inertExponentTsum_spec"]
    d15["integralExponentAtRoot"]
    d23["norm_coeff_exponentSeries_eq_one"]
    d31["ramifiedExponentTsum_spec"]
    d41["integralHalfOfOddPrime"]
  end
  subgraph s5["FrobeniusCongruence：The Frobenius congruence for `θ`"]
    d20["negLogThetaFrobeniusQuotient"]
    d21["negLogThetaFrobeniusQuotient_spec"]
    d28["norm_coeff_smul_negLogTheta_sub_rescale_le"]
    d30["norm_piPrime_mul_coeff_negLogTheta_le_one"]
    d32["rescaledThetaPolynomial"]
    d33["rescaledThetaPolynomial_spec"]
    d36["thetaFrobeniusRemainder"]
    d37["thetaFrobeniusRemainder_spec"]
    d43["norm_piPrime_le_norm_natCast"]
  end
  subgraph s6["FrobeniusCongruence：The coefficient of `z ^ (p - 1)` in `x` at an inert prime"]
    d3["derivative_pow_mul_derivative_taylorVia_translatedX"]
    d26["norm_coeff_pow_taylorVia_translatedX_lt_one"]
    d27["norm_coeff_pow_taylorVia_translatedX_recursion_lt_one"]
    d29["norm_coeff_taylorVia_translatedX_eq_one"]
  end
  d0 --> d13
  d1 --> d13
  d1 --> d39
  d2 --> d0
  d2 --> d1
  d2 --> d38
  d4 --> d22
  d5 --> d8
  d5 --> d14
  d5 --> d15
  d5 --> d19
  d5 --> d31
  d6 --> d11
  d6 --> d44
  d7 --> d6
  d7 --> d12
  d7 --> d35
  d8 --> d6
  d8 --> d41
  d9 --> d1
  d9 --> d20
  d9 --> d42
  d10 --> d2
  d10 --> d9
  d10 --> d11
  d10 --> d22
  d11 --> d0
  d11 --> d21
  d11 --> d42
  d12 --> d22
  d14 --> d16
  d14 --> d23
  d14 --> d46
  d15 --> d16
  d15 --> d17
  d15 --> d41
  d15 --> d46
  d16 --> d24
  d16 --> d40
  d17 --> d25
  d17 --> d40
  d18 --> d4
  d19 --> d12
  d19 --> d18
  d21 --> d20
  d21 --> d37
  d23 --> d12
  d23 --> d29
  d24 --> d7
  d24 --> d45
  d25 --> d7
  d25 --> d45
  d26 --> d27
  d27 --> d3
  d28 --> d30
  d29 --> d26
  d30 --> d43
  d31 --> d17
  d31 --> d46
  d33 --> d32
  d34 --> d10
  d35 --> d34
  d36 --> d32
  d37 --> d28
  d37 --> d33
  d37 --> d36
  d38 --> d39
  d44 --> d42
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。15 行未満の定理（合わせて 36 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `leastFlatDegree` | Derivatives.FormalGroup.Exponent:54 | def | 3 | The least positive degree `i₀ ≡ p + 1` mod `q_p - 1` at a non-split prime: `2` if `p = d`, and `p + 1` if `p` is inert. |
| `congruenceTail` | Derivatives.FormalGroup.Exponent:61 | def | 4 | The tail of the residue-class part of a power series after removing its term at degree `i` and shifting down by `i + m`. |
| `congruencePart_eq_smul_X_pow_add` | Derivatives.FormalGroup.Exponent:66 | thm | 23 | Let `G` be a series over the ring of integers `𝒪 = valRingCp p` of `ℂ_p`, read over `ℂ_p` by `seriesToCp`, and let `i < m`. |
| `integralCoeffSeries` | Derivatives.FormalGroup.Exponent:96 | def | 5 | The coefficientwise integral series in `exists_seriesToCp_eq_and_C_dvd_sub`. |
| `norm_piPrime_mul_pow_leastFlatDegree_div` | Derivatives.FormalGroup.Exponent:159 | thm | 20 | Let `d ≡ 7` mod `8` be a prime and `p` a prime with Legendre symbol `chiK d p = (p / d) ≠ 1`. |
| `norm_piPrime_pow_div_le` | Derivatives.FormalGroup.Exponent:184 | thm | 17 | Let `d ≡ 7` mod `8` be a prime and `p` a prime that is non-split in `ℚ(√-d)`. |
| `negLogThetaPart` | Derivatives.FormalGroup.Exponent:209 | def | 5 | The series `g^♭`: the part of `g = -log θ` (`C.negLogTheta`) in the degrees `≡ p + 1` mod `q_p - 1`, where `q_p = primeNorm d p` and `θ` is the theta function of `C`, a lattice with complex multiplication by the ring of integers of `ℚ(√-d)` |
| `exponentSeries` | Derivatives.FormalGroup.Exponent:215 | def | 4 | The exponent `Ξ₁ = -g^♭(ϖ z) / c_ϖ`, where `g^♭ = C.negLogThetaPart` and `c_ϖ = ϖ ^ (p + 1) / p`. |
| `expSubst_negLogThetaPart_sub_mem` | Derivatives.FormalGroup.Exponent:224 | thm | 26 | Let `g = -log θ` and let `g^♭` be its part in the degrees `≡ p + 1` mod `q_p - 1`. |
| `integralThetaFactor` | Derivatives.FormalGroup.Exponent:257 | def | 5 | Integral factor in the rescaled theta series. |
| `integralThetaFactor_spec` | Derivatives.FormalGroup.Exponent:263 | thm | 16 | Let `θ` be the Taylor series of `C.θ`, the twisted translate of the sigma function of `C` by the point `C.t` of order two, normalised to `θ(0) = 1` and read in `ℂ_p` by the embedding `ιₚ`. |
| `inParameter` | Derivatives.FormalGroup.Exponent:282 | def | 4 | The coefficients in the formal parameter, before splitting by congruence class. |
| `classLeadingCoeff` | Derivatives.FormalGroup.Exponent:287 | def | 4 | Leading coefficient in the congruence class of `i`. |
| `classRemainder` | Derivatives.FormalGroup.Exponent:292 | def | 4 | The rest of the congruence class after removing the leading power of the parameter. |
| `classRemainder_spec` | Derivatives.FormalGroup.Exponent:297 | thm | 23 | Let `T = C.formalParam` be the formal parameter, the part in the degrees `≡ 1` mod `q_p - 1` of the Taylor series of `C.translatedY`, so that `C.integralSeriesRing = 𝒪[[T]]`. |
| `exponentLeadingCoeff` | Derivatives.FormalGroup.Exponent:321 | def | 3 | The leading coefficient of the congruence-class component of the Frobenius quotient. |
| `exponentFrobeniusTail` | Derivatives.FormalGroup.Exponent:325 | def | 3 | The tail of the same component, expressed in the formal parameter. |
| `exponentFrobeniusTail_spec` | Derivatives.FormalGroup.Exponent:329 | thm | 38 | The Frobenius congruence for `g^♭ = C.negLogThetaPart`, the part of `g = -log θ` in the degrees `≡ p + 1` mod `q_p - 1`. |
| `scaledExponentFrobeniusTail` | Derivatives.FormalGroup.Exponent:368 | def | 6 | Rescale the Frobenius tail and read its coefficients in the valuation ring. |
| `scaledExponentFrobeniusTail_spec` | Derivatives.FormalGroup.Exponent:375 | thm | 39 | The Frobenius congruence for `f(z) = g^♭(ϖ z)`. |
| `exponentCongruenceCoeff` | Derivatives.FormalGroup.Exponent:415 | def | 10 | The integral leading coefficient after normalization in the exponent's functional equation. |
| `exponentCongruenceCoeff_spec` | Derivatives.FormalGroup.Exponent:426 | thm | 45 | The functional equation, modulo `π_p`, for the exponent `Ξ₁`. |
| `norm_coeff_exponentSeries_sub_le_of_inert` | Derivatives.FormalGroup.Exponent:501 | thm | 18 | Let `p` be inert in `ℚ(√-d)`, that is, `chiK d p = (p / d) = -1`, so that `π_p = piPrimeInt d` is `p`, `q_p = primeNorm d p` is `p²` and `ρ_p = varpiValuation d p` is `1 / (p² - 1)`. |
| `integralExponentOfInert` | Derivatives.FormalGroup.Exponent:520 | def | 7 | The exponent series read over the valuation ring at an inert prime. |
| `norm_coeff_exponentSeries_sub_le_of_ramified` | Derivatives.FormalGroup.Exponent:538 | thm | 45 | Let `p = d`, so that `π_p = piPrimeInt d` is `√-d`, `q_p = primeNorm d p` is `p` and `ρ_p = varpiValuation d p` is `1 / (2 p - 2)`. |
| `integralExponentOfRamified` | Derivatives.FormalGroup.Exponent:584 | def | 9 | The exponent series read over the valuation ring at the ramified prime. |
| `reducePiPrime` | Derivatives.FormalGroup.Exponent:611 | def | 4 | The reduction map `𝒪 → 𝒪 / π_p`, where `𝒪 = valRingCp p` and `π_p = piPrimeInt d`. |
| `norm_coeff_exponentSeries_eq_one` | Derivatives.FormalGroup.Exponent:680 | thm | 26 | Let `d ≡ 7` mod `8` be a prime, `C` a lattice stable under the ring of integers of `ℚ(√-d)`, and `p` a prime that is inert there. |
| `inertExponentTsum_spec` | Derivatives.FormalGroup.Exponent:735 | thm | 37 | The exponent modulo `π_p` at an inert prime. |
| `ramifiedExponentTsum_spec` | Derivatives.FormalGroup.Exponent:794 | thm | 25 | The exponent modulo `π_p` at the ramified prime. |
| `integralHalfOfOddPrime` | Derivatives.FormalGroup.Exponent:820 | def | 6 | The inverse of two in the valuation ring at an odd prime. |
| `integralExponentAtRoot` | Derivatives.FormalGroup.Exponent:834 | def | 11 | The integral exponent at a given scale root, computed in the ramified or inert case. |
| `exponentCouplingCoefficient` | Derivatives.FormalGroup.Exponent:846 | def | 8 | The coefficients of the coupling terms in the reduction of the integral exponent. |
| `exponentAtRoot_spec` | Derivatives.FormalGroup.Exponent:855 | thm | 46 | At the chosen scale root, theta factors into an integral series times the exponential of the integral exponent. |
| `norm_piPrime_le_norm_natCast` | Derivatives.FormalGroup.FrobeniusCongruence:108 | thm | 20 | Let `d ≡ 7` modulo `8` and `p` be primes. |
| `rescaledThetaPolynomial` | Derivatives.FormalGroup.FrobeniusCongruence:146 | def | 5 | The polynomial in the translated Weierstrass coordinate obtained by expanding the theta section rescaled by the prime element. |
| `rescaledThetaPolynomial_spec` | Derivatives.FormalGroup.FrobeniusCongruence:152 | thm | 25 | At a non-split prime, the polynomial has degree less than half the prime norm and gives the rescaled theta series after multiplication by the original series to that power. |
| `norm_piPrime_mul_coeff_negLogTheta_le_one` | Derivatives.FormalGroup.FrobeniusCongruence:178 | thm | 28 | Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split in `ℚ(√-d)`. |
| `norm_coeff_smul_negLogTheta_sub_rescale_le` | Derivatives.FormalGroup.FrobeniusCongruence:207 | thm | 23 | Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split in `ℚ(√-d)`. |
| `thetaFrobeniusRemainder` | Derivatives.FormalGroup.FrobeniusCongruence:231 | def | 5 | The correction term in the theta Frobenius congruence, obtained by subtracting one from the polynomial evaluation and dividing by the prime element. |
| `thetaFrobeniusRemainder_spec` | Derivatives.FormalGroup.FrobeniusCongruence:237 | thm | 32 | At a non-split prime the correction term is integral and gives the Frobenius congruence. |
| `negLogThetaFrobeniusQuotient` | Derivatives.FormalGroup.FrobeniusCongruence:270 | def | 5 | The difference of the negative logarithm and its rescaling, divided by the prime element. |
| `negLogThetaFrobeniusQuotient_spec` | Derivatives.FormalGroup.FrobeniusCongruence:276 | thm | 20 | The logarithmic Frobenius quotient at a non-split prime is integral and recovers the difference by multiplication by the prime element. |
| `derivative_pow_mul_derivative_taylorVia_translatedX` | Derivatives.FormalGroup.FrobeniusCongruence:341 | thm | 17 | `(xⁿ x')' = (4 n + 6) xⁿ⁺² + (n + 1) a₁² xⁿ⁺¹ + (4 n + 2) xⁿ` for the Taylor series `x` of `℘(z + t) - ℘(t)`, with coefficients mapped to `K` by `ι`. |
| `norm_coeff_pow_taylorVia_translatedX_recursion_lt_one` | Derivatives.FormalGroup.FrobeniusCongruence:364 | thm | 21 | Let `d ≡ 7` modulo `8` be a prime and `p` a prime that is inert in `ℚ(√-d)`. |
| `norm_coeff_pow_taylorVia_translatedX_lt_one` | Derivatives.FormalGroup.FrobeniusCongruence:397 | thm | 36 | Let `d ≡ 7` modulo `8` be a prime and `p = 2 m + 1` a prime that is inert in `ℚ(√-d)`. |
| `norm_coeff_taylorVia_translatedX_eq_one` | Derivatives.FormalGroup.FrobeniusCongruence:434 | thm | 15 | Let `d ≡ 7` modulo `8` be a prime and `p` a prime that is inert in `ℚ(√-d)`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 125。フォルダごと：`Lib.CM.FormalGroup`（47）、`Lib.General.Algebra`（30）、`Lib.CM.Integrality`（18）、`Lib.CM.Sigma`（17）、`Lib.General.NumberTheory`（10）、`Lib.General.Analysis`（2）、`Lib.CM.GoodReduction`（1）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `Nat.Coprime.norm_natCast_eq_one` | Lib.General.Algebra.AdicCompletion:162 | 7 |
| `constantCoeff_negLogTheta` | Lib.CM.Integrality.LogTheta:164 | 7 |
| `norm_piPrime_lt_one` | Lib.CM.FormalGroup.PrimeNotation:315 | 6 |
| `C_dvd_iff_dvd_coeff` | Lib.General.Algebra.SeriesCongruences:370 | 4 |
| `rescale_mem_range_seriesToCp` | Lib.CM.FormalGroup.FormalParameter:384 | 4 |
| `taylorVia_translatedX_mem_integralSeriesRing` | Lib.CM.FormalGroup.IntegralParameter:282 | 4 |
| `norm_coeff_le_one_of_lt` | Lib.CM.FormalGroup.FormalParameter:411 | 4 |
| `integralCoefficients_spec` | Lib.CM.FormalGroup.IntegralParameter:603 | 3 |
| `derivative_taylorVia_translatedX` | Lib.CM.Sigma.ThetaSections:928 | 3 |
| `map_I_mul_sqrt_sq` | Lib.General.NumberTheory.PadicLimitsValuation:170 | 3 |
| `chiK_cases` | Lib.General.NumberTheory.ImaginaryQuadraticField:463 | 3 |
| `isSeriesGenerator_translatedY` | Lib.CM.FormalGroup.IntegralParameter:256 | 3 |
| `isUnit_integer_iff_norm_eq_one` | Lib.General.Algebra.IntegralPowerSeries:98 | 2 |
| `subst_inverseFormalParameter_mem_range` | Lib.CM.FormalGroup.FormalParameter:212 | 2 |
| `map_primePowerSeries` | Lib.General.Algebra.SeriesCongruences:55 | 2 |

