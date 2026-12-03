## grh-snapshot：一変数の正規形 `exponentAtRoot_spec` の仮定の使われ方

### 仮定を直接使う宣言（根の閉包の中）

| 仮定 | Lean | 閉包に入るか | 直接使う宣言 |
|---|---:|---:|---:|
| d ≡ 7 (mod 8) | `PrimeSevenModEight.mod_eight` | ○ | `QuadField.chiK_two`（Lib.General.NumberTheory.ImaginaryQuadraticField）<br>`leastCongruentDegree_lt`（New.ThetaFunction.CurveTheta.Exponent） |
| Λ は O_K で安定 | `mul_mem_of_quadInt` | ○ | `exists_int_twistedTranslate_theta_eq_neg_one_zpow`（Lib.CM.Sigma.ThetaSections）<br>`exists_rescale_sigma_sq_eq`（Lib.CM.FormalGroup.InseparableDegree）<br>`exists_rescale_theta_eq_pow_mul_of_mem_quadInt`（Lib.CM.FormalGroup.InseparableDegree）<br>`expSubst_sub_rescale_mem_of_mem_quadInt`（Lib.CM.Integrality.LogTheta）<br>`isOrderTwo_mul_t`（Lib.CM.Integrality.GoodReduction）<br>`isTorsion_t_div`（Lib.CM.FormalGroup.InseparableDegree）<br>`latticeModule`（Lib.CM.Integrality.GoodReduction）<br>`latticeScaleAndIdeal`（Lib.CM.Integrality.GoodReduction）<br>`latticeScaleAndIdeal_spec`（Lib.CM.Integrality.GoodReduction）<br>`multiplier_eq_canonicalMultiplier`（Lib.CM.Sigma.ThetaSections）<br>`multiplier_quadGen_mul`（Lib.CM.Sigma.ThetaSections）<br>`rescale_translatedY_mem_of_mem_normPairClosure`（Lib.CM.Integrality.LogTheta）<br>`rescale_translatedY_mem_of_mem_quadInt`（Lib.CM.FormalGroup.InseparableDegree）<br>`rescaledThetaPolynomial_spec`（New.ThetaFunction.CurveTheta.FrobeniusCongruence） |
| ωt, ω̄t ∉ Λ | `quadGen_mul_t_notMem` | ○ | `isOrderTwo_mul_t`（Lib.CM.Integrality.GoodReduction）<br>`mul_mem_or_mul_sub_t_mem`（Lib.CM.Sigma.ThetaSections）<br>`multiplier_quadGen_mul`（Lib.CM.Sigma.ThetaSections） |
| 2t ∈ Λ | `two_t_mem` | ○ | `exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）<br>`isOrderTwo_mul_t`（Lib.CM.Integrality.GoodReduction）<br>`isOrderTwo_t`（Lib.CM.Integrality.GoodReduction）<br>`isTorsion_t_div`（Lib.CM.FormalGroup.InseparableDegree）<br>`mul_mem_iff_of_halfIdeal`（Lib.CM.Integrality.GoodReduction）<br>`mul_mem_or_mul_sub_t_mem`（Lib.CM.Sigma.ThetaSections）<br>`multiplier_eq_neg_sigmaSign`（Lib.CM.Sigma.ThetaSections）<br>`norm_det_squarePair_halvingPoint`（Lib.CM.Integrality.IntegralSections）<br>`norm_torsionValue_sigma_halvingPoint`（Lib.CM.Integrality.IntegralSections）<br>`norm_torsionValue_sigma_sq_t`（Lib.CM.FormalGroup.InseparableDegree）<br>`norm_torsionValue_theta_halvingPoint`（Lib.CM.Integrality.IntegralSections）<br>`scaledDisc_sum_prod`（Lib.CM.Integrality.GoodReduction）<br>`scaledDisc_two_isogeny`（Lib.CM.Integrality.GoodReduction）<br>`sigma_add_two_t`（Lib.CM.Sigma.ThetaSections）<br>`translatedX_mul_translatedX_add_t`（Lib.CM.Sigma.ThetaSections）<br>`translatedX_neg`（Lib.CM.Sigma.ThetaSections）<br>`translatedY_sub_translatedY_neg`（Lib.CM.Integrality.IntegralSections）<br>`translatedY_zero`（Lib.CM.Sigma.Basic）<br>`twistedTranslate_t_sigma_zero_pow_four`（Lib.CM.Integrality.Doubling）<br>`two_pow_mul_two_t_mem`（Lib.CM.Integrality.IntegralSections）<br>`_private.Lib.CM.Integrality.IntegralSections.0.New.CMLattice.deriv_translatedX_halvingNode_ne_zero`（Lib.CM.Integrality.IntegralSections） |
| t ∉ Λ | `t_notMem` | ○ | `analyticAt_translatedX_zero`（Lib.CM.Sigma.ThetaSections）<br>`analyticAt_translatedY_zero`（Lib.CM.Sigma.ThetaSections）<br>`deriv_translatedY_zero`（Lib.CM.Sigma.ThetaSections）<br>`deriv_θ_ne_zero`（Lib.CM.Sigma.ThetaSections）<br>`exists_mul_sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）<br>`g₃_eq`（Lib.CM.Sigma.ThetaSections）<br>`isOrderTwo_t`（Lib.CM.Integrality.GoodReduction）<br>`monomialSection_neg_t_ne_zero`（Lib.CM.Sigma.ThetaSections）<br>`multiplier_eq_neg_sigmaSign`（Lib.CM.Sigma.ThetaSections）<br>`scaledDisc_t`（Lib.CM.Integrality.GoodReduction）<br>`scaledDisc_two_isogeny`（Lib.CM.Integrality.GoodReduction）<br>`sigma_add_two_t`（Lib.CM.Sigma.ThetaSections）<br>`sigma_sq_eq_translatedX_mul_theta_sq`（Lib.CM.Sigma.ThetaSections）<br>`squarePair_ne_zero`（Lib.CM.Integrality.TorsionValues）<br>`taylorAtZero_congr`（Lib.CM.Sigma.ThetaSections）<br>`theta_add_mul_theta_sub`（Lib.CM.Sigma.ThetaSections）<br>`theta_eq_zero_iff`（Lib.CM.Sigma.ThetaSections）<br>`theta_neg`（Lib.CM.Sigma.ThetaSections）<br>`theta_sq`（Lib.CM.Sigma.ThetaSections）<br>`theta_zero`（Lib.CM.Sigma.ThetaSections）<br>`translatedY_zero`（Lib.CM.Sigma.Basic）<br>`twistedTranslate_t_sigma_zero_ne_zero`（Lib.CM.Integrality.Doubling）<br>`twistedTranslate_t_sigma_zero_pow_four`（Lib.CM.Integrality.Doubling）<br>`_private.Lib.CM.Integrality.IntegralSections.0.New.CMLattice.deriv_translatedX_halvingNode_ne_zero`（Lib.CM.Integrality.IntegralSections）<br>`_private.Lib.CM.Integrality.IntegralSections.0.New.CMLattice.halvingNode_notMem_lattice`（Lib.CM.Integrality.IntegralSections）<br>`_private.Lib.CM.Integrality.IntegralSections.0.New.CMLattice.translatedX_halvingNode_injective`（Lib.CM.Integrality.IntegralSections） |
| ℘''(t) = 2（g₂ の式） | `g₂_eq` | ○ | `deriv_translatedX_sq`（Lib.CM.Sigma.ThetaSections）<br>`deriv_translatedY_eq`（Lib.CM.Sigma.ThetaSections）<br>`scaledDisc_t`（Lib.CM.Integrality.GoodReduction） |
| a₁² = 12℘(t) | `a₁_sq` | ○ | `deriv_translatedX_sq`（Lib.CM.Sigma.ThetaSections）<br>`deriv_translatedY_eq`（Lib.CM.Sigma.ThetaSections）<br>`scaledDisc_t`（Lib.CM.Integrality.GoodReduction） |

### 要の補題の閉包に入る仮定

| 補題 | d ≡ 7 (mod 8) | Λ は O_K で安定 | ωt, ω̄t ∉ Λ | 2t ∈ Λ | t ∉ Λ | ℘''(t) = 2（g₂ の式） | a₁² = 12℘(t) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `norm_disc_eq_one` | · | ○ | ○ | ○ | ○ | ○ | ○ |
| `norm_a₁_le_one` | · | ○ | ○ | ○ | ○ | ○ | ○ |
| `expSubst_sub_rescale_mem` | · | ○ | ○ | ○ | ○ | ○ | ○ |
| `exists_rescale_theta_eq_pow_mul_of_mem_quadInt` | · | ○ | ○ | ○ | ○ | ○ | ○ |
| `insepDegree_piPrime_le` | ○ | ○ | ○ | ○ | ○ | ○ | ○ |
| `scaledFormalSeries_spec` | ○ | ○ | ○ | ○ | ○ | ○ | ○ |
| `thetaRescaleQuotientSubOneDivPrime_spec` | ○ | ○ | ○ | ○ | ○ | ○ | ○ |
| `expSubst_negLogThetaPart_sub_mem` | ○ | ○ | ○ | ○ | ○ | ○ | ○ |
| `exponentCongruenceCoeff_spec` | ○ | ○ | ○ | ○ | ○ | ○ | ○ |
| `norm_coeff_taylorVia_translatedX_eq_one` | ○ | ○ | ○ | ○ | ○ | ○ | ○ |

### d ≡ 7 (mod 8) が要の補題に届く道

- `insepDegree_piPrime_le` → `exists_mul_conj_eq_pow` → `QuadField.q_eq_iff_chiK_ne_neg_one` → `QuadField.chiK_two` → `PrimeSevenModEight.mod_eight`
- `scaledFormalSeries_spec` → `constantCoeff_formalParam` → `isSeriesGenerator_formalParam` → `rescale_translatedY_mem_of_pow_eq_one` → `mem_normPairClosure_of_pow_eq_one` → `mem_normPairClosure_of_pow_eq` → `QuadField.exists_map_eq_and_map_star_eq_pow` → `QuadField.chiK_two` → `PrimeSevenModEight.mod_eight`
- `thetaRescaleQuotientSubOneDivPrime_spec` → `norm_piPrime_le_rpow` → `ne_two_of_chiK_ne_one` → `QuadField.chiK_two` → `PrimeSevenModEight.mod_eight`
- `expSubst_negLogThetaPart_sub_mem` → `expSubst_rescale_sub_mem_of_pow_eq_one` → `mem_normPairClosure_of_pow_eq_one` → `mem_normPairClosure_of_pow_eq` → `QuadField.exists_map_eq_and_map_star_eq_pow` → `QuadField.chiK_two` → `PrimeSevenModEight.mod_eight`
- `exponentCongruenceCoeff_spec` → `scaledExponentFrobeniusTail` → `exponentFrobeniusTail_spec` → `leastCongruentDegree_lt` → `PrimeSevenModEight.mod_eight`
- `norm_coeff_taylorVia_translatedX_eq_one` → `ne_two_of_chiK_ne_one` → `QuadField.chiK_two` → `PrimeSevenModEight.mod_eight`

