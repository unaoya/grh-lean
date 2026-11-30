## grh-snapshot：一変数の正規形（命題 6）

根 `New.CMLattice.exists_exponent_tsum`（New.Derivatives.FormalGroup.Exponent:779）。閉包：New の宣言 73（定理 56、行数の合計 1015）、Lib の宣言 770、New のモジュール：`Derivatives.FormalGroup.Exponent`、`Derivatives.FormalGroup.FrobeniusCongruence`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["Exponent：準備"]
    d34["congruencePart_eq_smul_X_pow_add"]
    d35["congruenceTail"]
    d36["integralCoeffSeries"]
    d37["leastFlatDegree"]
    d39["norm_piPrime_mul_pow_leastFlatDegree_div"]
    d40["norm_piPrime_pow_div_le"]
  end
  subgraph s1["Exponent：Step 1: averaging"]
    d9["expSubst_negLogThetaPart_sub_mem"]
    d15["exponentSeries"]
    d17["integralThetaFactor"]
    d18["integralThetaFactor_spec"]
    d21["negLogThetaPart"]
  end
  subgraph s2["Exponent：Step 2: the functional equation"]
    d0["classLeadingCoeff"]
    d1["classRemainder"]
    d2["classRemainder_spec"]
    d10["exponentCongruenceCoeff"]
    d11["exponentCongruenceCoeff_spec"]
    d12["exponentFrobeniusTail"]
    d13["exponentFrobeniusTail_spec"]
    d14["exponentLeadingCoeff"]
    d16["inParameter"]
    d30["scaledExponentFrobeniusTail"]
    d31["scaledExponentFrobeniusTail_spec"]
  end
  subgraph s3["Exponent：Step 3: solving the functional equation"]
    d7["exists_seriesToCp_eq_exponentSeries_of_inert"]
    d8["exists_seriesToCp_eq_exponentSeries_of_ramified"]
    d41["reducePiPrime"]
  end
  subgraph s4["Exponent：Step 4: the unit"]
    d4["exists_eq_exponentSeries_dvd_sub_tsum_of_inert"]
    d5["exists_exponentSeries_tsum_of_ramified"]
    d6[["exists_exponent_tsum"]]
    d22["norm_coeff_exponentSeries_eq_one"]
  end
  subgraph s5["FrobeniusCongruence：The Frobenius congruence for `θ`"]
    d19["negLogThetaFrobeniusQuotient"]
    d20["negLogThetaFrobeniusQuotient_spec"]
    d25["norm_coeff_smul_negLogTheta_sub_rescale_le"]
    d27["norm_piPrime_mul_coeff_negLogTheta_le_one"]
    d28["rescaledThetaPolynomial"]
    d29["rescaledThetaPolynomial_spec"]
    d32["thetaFrobeniusRemainder"]
    d33["thetaFrobeniusRemainder_spec"]
    d38["norm_piPrime_le_norm_natCast"]
  end
  subgraph s6["FrobeniusCongruence：The coefficient of `z ^ (p - 1)` in `x` at an inert prime"]
    d3["derivative_pow_mul_derivative_taylorVia_translatedX"]
    d23["norm_coeff_pow_taylorVia_translatedX_lt_one"]
    d24["norm_coeff_pow_taylorVia_translatedX_recursion_lt_one"]
    d26["norm_coeff_taylorVia_translatedX_eq_one"]
  end
  d0 --> d16
  d1 --> d16
  d1 --> d35
  d2 --> d0
  d2 --> d1
  d2 --> d34
  d4 --> d7
  d4 --> d22
  d4 --> d41
  d5 --> d8
  d5 --> d41
  d6 --> d4
  d6 --> d5
  d6 --> d18
  d7 --> d11
  d7 --> d36
  d7 --> d40
  d8 --> d11
  d8 --> d36
  d8 --> d40
  d9 --> d21
  d10 --> d14
  d10 --> d39
  d11 --> d10
  d11 --> d15
  d11 --> d31
  d12 --> d1
  d12 --> d19
  d12 --> d37
  d13 --> d2
  d13 --> d12
  d13 --> d14
  d13 --> d21
  d14 --> d0
  d14 --> d20
  d14 --> d37
  d15 --> d21
  d17 --> d9
  d18 --> d15
  d18 --> d17
  d20 --> d19
  d20 --> d33
  d22 --> d15
  d22 --> d26
  d23 --> d24
  d24 --> d3
  d25 --> d27
  d26 --> d23
  d27 --> d38
  d29 --> d28
  d30 --> d13
  d31 --> d30
  d32 --> d28
  d33 --> d25
  d33 --> d29
  d33 --> d32
  d34 --> d35
  d39 --> d37
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。15 行未満の定理（合わせて 31 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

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
| `exists_seriesToCp_eq_exponentSeries_of_inert` | Derivatives.FormalGroup.Exponent:501 | thm | 23 | Let `p` be inert in `ℚ(√-d)`, that is, `chiK d p = (p / d) = -1`, so that `π_p = piPrimeInt d` is `p`, `q_p = primeNorm d p` is `p²` and `ρ_p = varpiValuation d p` is `1 / (p² - 1)`. |
| `exists_seriesToCp_eq_exponentSeries_of_ramified` | Derivatives.FormalGroup.Exponent:525 | thm | 49 | Let `p = d`, so that `π_p = piPrimeInt d` is `√-d`, `q_p = primeNorm d p` is `p` and `ρ_p = varpiValuation d p` is `1 / (2 p - 2)`. |
| `reducePiPrime` | Derivatives.FormalGroup.Exponent:580 | def | 4 | The reduction map `𝒪 → 𝒪 / π_p`, where `𝒪 = valRingCp p` and `π_p = piPrimeInt d`. |
| `norm_coeff_exponentSeries_eq_one` | Derivatives.FormalGroup.Exponent:649 | thm | 26 | Let `d ≡ 7` mod `8` be a prime, `C` a lattice stable under the ring of integers of `ℚ(√-d)`, and `p` a prime that is inert there. |
| `exists_eq_exponentSeries_dvd_sub_tsum_of_inert` | Derivatives.FormalGroup.Exponent:704 | thm | 37 | The exponent modulo `π_p` at an inert prime. |
| `exists_exponentSeries_tsum_of_ramified` | Derivatives.FormalGroup.Exponent:743 | thm | 35 | The exponent modulo `π_p` at the ramified prime. |
| `exists_exponent_tsum` | Derivatives.FormalGroup.Exponent:779 | thm | 55 | Let `d ≡ 7` mod `8` be a prime, `C` a lattice with complex multiplication by the ring of integers of `ℚ(√-d)`, and `p` a prime that does not split there. |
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

Lib の入り口：New の宣言が直接使う Lib の宣言 128。フォルダごと：`Lib.CM.FormalGroup`（46）、`Lib.General.Algebra`（33）、`Lib.CM.Integrality`（18）、`Lib.CM.Sigma`（17）、`Lib.General.NumberTheory`（10）、`Lib.General.Analysis`（2）、`Lib.CM.GoodReduction`（1）、`Lib.Cohomology.Etale`（1）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `constantCoeff_negLogTheta` | Lib.CM.Integrality.LogTheta:164 | 7 |
| `Nat.Coprime.norm_natCast_eq_one` | Lib.General.Algebra.AdicCompletion:162 | 7 |
| `norm_piPrime_lt_one` | Lib.CM.FormalGroup.PrimeNotation:315 | 6 |
| `rescale_mem_range_seriesToCp` | Lib.CM.FormalGroup.FormalParameter:384 | 4 |
| `C_dvd_iff_dvd_coeff` | Lib.General.Algebra.SeriesCongruences:370 | 4 |
| `taylorVia_translatedX_mem_integralSeriesRing` | Lib.CM.FormalGroup.IntegralParameter:282 | 4 |
| `norm_coeff_le_one_of_lt` | Lib.CM.FormalGroup.FormalParameter:411 | 4 |
| `derivative_taylorVia_translatedX` | Lib.CM.Sigma.ThetaSections:928 | 3 |
| `isUnit_integer_iff_norm_eq_one` | Lib.General.Algebra.IntegralPowerSeries:98 | 3 |
| `chiK_cases` | Lib.General.NumberTheory.ImaginaryQuadraticField:447 | 3 |
| `isSeriesGenerator_translatedY` | Lib.CM.FormalGroup.IntegralParameter:256 | 3 |
| `integralCoefficients_spec` | Lib.CM.FormalGroup.IntegralParameter:603 | 3 |
| `map_I_mul_sqrt_sq` | Lib.General.NumberTheory.PadicLimitsValuation:170 | 3 |
| `coeff_one_negLogTheta` | Lib.CM.Integrality.LogTheta:175 | 2 |
| `dvd_iff_norm_le` | Lib.General.Algebra.SeriesCongruences:332 | 2 |

