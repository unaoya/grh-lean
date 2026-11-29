## grh-snapshot：一変数の正規形（命題 6）

根 `New.CMLattice.exists_exponent_tsum`（New.Derivatives.FormalGroup.Exponent:766）。閉包：New の宣言 70（定理 58、行数の合計 987）、Lib の宣言 740、New のモジュール：`Derivatives.FormalGroup.Exponent`、`Derivatives.FormalGroup.FrobeniusCongruence`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["Exponent：準備"]
    d29["congruencePart_eq_smul_X_pow_add"]
    d30["congruenceTail"]
    d31["integralCoeffSeries"]
    d32["leastFlatDegree"]
    d34["norm_piPrime_mul_pow_leastFlatDegree_div"]
    d35["norm_piPrime_pow_div_le"]
  end
  subgraph s1["Exponent：Step 1: averaging"]
    d15["expSubst_negLogThetaPart_sub_mem"]
    d16["exponentSeries"]
    d18["integralCoefficients"]
    d19["integralThetaFactor"]
    d20["integralThetaFactor_spec"]
    d22["negLogThetaPart"]
  end
  subgraph s2["Exponent：Step 2: the functional equation"]
    d0["classLeadingCoeff"]
    d1["classRemainder"]
    d2["classRemainder_spec"]
    d7["exists_functional_equation_exponentSeries"]
    d13["exists_smul_negLogThetaPart_sub_rescale_eq"]
    d14["exists_smul_rescale_negLogThetaPart_sub_rescale_eq"]
    d17["inParameter"]
    d21["inverseParameter"]
  end
  subgraph s3["Exponent：Step 3: solving the functional equation"]
    d11["exists_seriesToCp_eq_exponentSeries_of_inert"]
    d12["exists_seriesToCp_eq_exponentSeries_of_ramified"]
    d36["reducePiPrime"]
  end
  subgraph s4["Exponent：Step 4: the unit"]
    d4["exists_eq_exponentSeries_dvd_sub_tsum_of_inert"]
    d5["exists_exponentSeries_tsum_of_ramified"]
    d6[["exists_exponent_tsum"]]
    d23["norm_coeff_exponentSeries_eq_one"]
  end
  subgraph s5["FrobeniusCongruence：The Frobenius congruence for `θ`"]
    d8["exists_negLogTheta_frobenius_congruence"]
    d9["exists_rescale_theta_eq_pow_mul_aeval"]
    d10["exists_rescale_theta_eq_pow_mul_one_add_smul"]
    d26["norm_coeff_smul_negLogTheta_sub_rescale_le"]
    d28["norm_piPrime_mul_coeff_negLogTheta_le_one"]
    d33["norm_piPrime_le_norm_natCast"]
  end
  subgraph s6["FrobeniusCongruence：The coefficient of `z ^ (p - 1)` in `x` at an inert prime"]
    d3["derivative_pow_mul_derivative_taylorVia_translatedX"]
    d24["norm_coeff_pow_taylorVia_translatedX_lt_one"]
    d25["norm_coeff_pow_taylorVia_translatedX_recursion_lt_one"]
    d27["norm_coeff_taylorVia_translatedX_eq_one"]
  end
  d0 --> d17
  d1 --> d17
  d1 --> d30
  d2 --> d0
  d2 --> d1
  d2 --> d29
  d4 --> d11
  d4 --> d23
  d4 --> d36
  d5 --> d12
  d5 --> d36
  d6 --> d4
  d6 --> d5
  d6 --> d20
  d7 --> d14
  d7 --> d16
  d7 --> d34
  d8 --> d10
  d10 --> d9
  d10 --> d26
  d11 --> d7
  d11 --> d31
  d11 --> d35
  d12 --> d7
  d12 --> d31
  d12 --> d35
  d13 --> d2
  d13 --> d8
  d13 --> d22
  d13 --> d32
  d14 --> d13
  d15 --> d22
  d16 --> d22
  d17 --> d18
  d17 --> d21
  d19 --> d15
  d19 --> d18
  d20 --> d16
  d20 --> d19
  d23 --> d16
  d23 --> d27
  d24 --> d25
  d25 --> d3
  d26 --> d28
  d27 --> d24
  d28 --> d33
  d29 --> d30
  d34 --> d32
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。15 行未満の定理（合わせて 33 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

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
| `integralCoefficients` | Derivatives.FormalGroup.Exponent:257 | def | 5 | Read a series known to have integral coefficients over the valuation ring. |
| `integralThetaFactor` | Derivatives.FormalGroup.Exponent:268 | def | 5 | Integral factor in the rescaled theta series. |
| `integralThetaFactor_spec` | Derivatives.FormalGroup.Exponent:274 | thm | 16 | Let `θ` be the Taylor series of `C.θ`, the twisted translate of the sigma function of `C` by the point `C.t` of order two, normalised to `θ(0) = 1` and read in `ℂ_p` by the embedding `ιₚ`. |
| `inverseParameter` | Derivatives.FormalGroup.Exponent:293 | def | 4 | Inverse coordinate of the normalized formal parameter. |
| `inParameter` | Derivatives.FormalGroup.Exponent:306 | def | 4 | The coefficients in the formal parameter, before splitting by congruence class. |
| `classLeadingCoeff` | Derivatives.FormalGroup.Exponent:311 | def | 4 | Leading coefficient in the congruence class of `i`. |
| `classRemainder` | Derivatives.FormalGroup.Exponent:316 | def | 4 | The rest of the congruence class after removing the leading power of the parameter. |
| `classRemainder_spec` | Derivatives.FormalGroup.Exponent:321 | thm | 23 | Let `T = C.formalParam` be the formal parameter, the part in the degrees `≡ 1` mod `q_p - 1` of the Taylor series of `C.translatedY`, so that `C.integralSeriesRing = 𝒪[[T]]`. |
| `exists_smul_negLogThetaPart_sub_rescale_eq` | Derivatives.FormalGroup.Exponent:345 | thm | 34 | The Frobenius congruence for `g^♭ = C.negLogThetaPart`, the part of `g = -log θ` in the degrees `≡ p + 1` mod `q_p - 1`. |
| `exists_smul_rescale_negLogThetaPart_sub_rescale_eq` | Derivatives.FormalGroup.Exponent:380 | thm | 34 | The Frobenius congruence for `f(z) = g^♭(ϖ z)`. |
| `exists_functional_equation_exponentSeries` | Derivatives.FormalGroup.Exponent:415 | thm | 42 | The functional equation, modulo `π_p`, for the exponent `Ξ₁`. |
| `exists_seriesToCp_eq_exponentSeries_of_inert` | Derivatives.FormalGroup.Exponent:487 | thm | 25 | Let `p` be inert in `ℚ(√-d)`, that is, `chiK d p = (p / d) = -1`, so that `π_p = piPrimeInt d` is `p`, `q_p = primeNorm d p` is `p²` and `ρ_p = varpiValuation d p` is `1 / (p² - 1)`. |
| `exists_seriesToCp_eq_exponentSeries_of_ramified` | Derivatives.FormalGroup.Exponent:513 | thm | 48 | Let `p = d`, so that `π_p = piPrimeInt d` is `√-d`, `q_p = primeNorm d p` is `p` and `ρ_p = varpiValuation d p` is `1 / (2 p - 2)`. |
| `reducePiPrime` | Derivatives.FormalGroup.Exponent:567 | def | 4 | The reduction map `𝒪 → 𝒪 / π_p`, where `𝒪 = valRingCp p` and `π_p = piPrimeInt d`. |
| `norm_coeff_exponentSeries_eq_one` | Derivatives.FormalGroup.Exponent:636 | thm | 26 | Let `d ≡ 7` mod `8` be a prime, `C` a lattice stable under the ring of integers of `ℚ(√-d)`, and `p` a prime that is inert there. |
| `exists_eq_exponentSeries_dvd_sub_tsum_of_inert` | Derivatives.FormalGroup.Exponent:691 | thm | 37 | The exponent modulo `π_p` at an inert prime. |
| `exists_exponentSeries_tsum_of_ramified` | Derivatives.FormalGroup.Exponent:730 | thm | 35 | The exponent modulo `π_p` at the ramified prime. |
| `exists_exponent_tsum` | Derivatives.FormalGroup.Exponent:766 | thm | 54 | Let `d ≡ 7` mod `8` be a prime, `C` a lattice with complex multiplication by the ring of integers of `ℚ(√-d)`, and `p` a prime that does not split there. |
| `norm_piPrime_le_norm_natCast` | Derivatives.FormalGroup.FrobeniusCongruence:109 | thm | 20 | Let `d ≡ 7` modulo `8` and `p` be primes. |
| `exists_rescale_theta_eq_pow_mul_aeval` | Derivatives.FormalGroup.FrobeniusCongruence:147 | thm | 24 | Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split in `ℚ(√-d)`. |
| `norm_piPrime_mul_coeff_negLogTheta_le_one` | Derivatives.FormalGroup.FrobeniusCongruence:172 | thm | 28 | Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split in `ℚ(√-d)`. |
| `norm_coeff_smul_negLogTheta_sub_rescale_le` | Derivatives.FormalGroup.FrobeniusCongruence:201 | thm | 23 | Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split in `ℚ(√-d)`. |
| `exists_rescale_theta_eq_pow_mul_one_add_smul` | Derivatives.FormalGroup.FrobeniusCongruence:225 | thm | 33 | The Frobenius congruence. |
| `exists_negLogTheta_frobenius_congruence` | Derivatives.FormalGroup.FrobeniusCongruence:259 | thm | 20 | The logarithm of the Frobenius congruence. |
| `derivative_pow_mul_derivative_taylorVia_translatedX` | Derivatives.FormalGroup.FrobeniusCongruence:324 | thm | 17 | `(xⁿ x')' = (4 n + 6) xⁿ⁺² + (n + 1) a₁² xⁿ⁺¹ + (4 n + 2) xⁿ` for the Taylor series `x` of `℘(z + t) - ℘(t)`, with coefficients mapped to `K` by `ι`. |
| `norm_coeff_pow_taylorVia_translatedX_recursion_lt_one` | Derivatives.FormalGroup.FrobeniusCongruence:347 | thm | 21 | Let `d ≡ 7` modulo `8` be a prime and `p` a prime that is inert in `ℚ(√-d)`. |
| `norm_coeff_pow_taylorVia_translatedX_lt_one` | Derivatives.FormalGroup.FrobeniusCongruence:380 | thm | 36 | Let `d ≡ 7` modulo `8` be a prime and `p = 2 m + 1` a prime that is inert in `ℚ(√-d)`. |
| `norm_coeff_taylorVia_translatedX_eq_one` | Derivatives.FormalGroup.FrobeniusCongruence:417 | thm | 15 | Let `d ≡ 7` modulo `8` be a prime and `p` a prime that is inert in `ℚ(√-d)`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 119。フォルダごと：`Lib.CM.FormalGroup`（37）、`Lib.General.Algebra`（34）、`Lib.CM.Integrality`（17）、`Lib.CM.Sigma`（17）、`Lib.General.NumberTheory`（10）、`Lib.General.Analysis`（2）、`Lib.Cohomology.Etale`（1）、`Lib.CM.GoodReduction`（1）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `constantCoeff_negLogTheta` | Lib.CM.Integrality.LogTheta:164 | 7 |
| `Nat.Coprime.norm_natCast_eq_one` | Lib.General.Algebra.AdicCompletion:162 | 7 |
| `norm_piPrime_lt_one` | Lib.CM.FormalGroup.PrimeNotation:303 | 6 |
| `C_dvd_iff_dvd_coeff` | Lib.General.Algebra.SeriesCongruences:370 | 4 |
| `taylorVia_translatedX_mem_integralSeriesRing` | Lib.CM.FormalGroup.IntegralParameter:282 | 4 |
| `norm_coeff_le_one_of_lt` | Lib.CM.FormalGroup.FormalParameter:302 | 4 |
| `rescale_mem_range_seriesToCp` | Lib.CM.FormalGroup.FormalParameter:276 | 3 |
| `isUnit_integer_iff_norm_eq_one` | Lib.General.Algebra.IntegralPowerSeries:98 | 3 |
| `isSeriesGenerator_translatedY` | Lib.CM.FormalGroup.IntegralParameter:256 | 3 |
| `map_I_mul_sqrt_sq` | Lib.General.NumberTheory.PadicLimitsValuation:170 | 3 |
| `derivative_taylorVia_translatedX` | Lib.CM.Sigma.ThetaSections:920 | 3 |
| `chiK_cases` | Lib.General.NumberTheory.ImaginaryQuadraticField:446 | 3 |
| `constantCoeff_formalParam` | Lib.CM.FormalGroup.FormalParameter:126 | 2 |
| `mem_integralSeriesRing_iff_exists_subst_formalParam` | Lib.CM.FormalGroup.FormalParameter:132 | 2 |
| `coeff_one_negLogTheta` | Lib.CM.Integrality.LogTheta:175 | 2 |

