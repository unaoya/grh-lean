## grh-snapshot：② が使う L 値・保型形式の Lib の定理

根 `Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize`。閉包の New の宣言が直接使う、`Lib.SiegelWeil`・`Lib.ClassField.HeckeL`・`Lib.DiscreteSeries`・`Lib.Adelic.AutomorphicForms`・`Lib.Weil.CompactLift.RallisFormula` の定理：48。閉包の大きい順。

| Lib の定理 | モジュール | 閉包 | 使う New の宣言 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `SiegelWeil.IsSharp.petersson_lift_eq_integral` | SiegelWeil.RallisInner.SharpData | 2863 | `inner_thetaLift_constForm_self` | Inner product formula. |
| `Space.classSum_gramForm_eq_mul_petersson` | Adelic.AutomorphicForms.AutomorphicAsAlgebraic | 1505 | `inner_eq_petersson` | Let `V` be standard (all signs `+1`, point the identity), `l` twice the Harish-Chandra parameter of `(κ, e)`, `K` a level and `χ` a character of `K` whose values have finite order. |
| `Space.toAlgForm_formRep` | Adelic.AutomorphicForms.AutomorphicAsAlgebraic | 1462 | `thetaLift` | For `l` twice the Harish-Chandra parameter of `(κ, e)`, the isomorphism `New.Space.toAlgForm` from forms of type `typeKernel l s` on a standard space to smooth algebraic forms of weight `(κ, e)` commutes with right translation by `G_f`. |
| `Space.ofAlgForm_toAlgForm` | Adelic.AutomorphicForms.AutomorphicAsAlgebraic | 1456 | `ofAlgForm_thetaLift` | Let `V` be a standard space and `l` twice the Harish-Chandra parameter of `(κ, e)`. |
| `Space.isForm_ofAlgForm` | Adelic.AutomorphicForms.AutomorphicAsAlgebraic | 1424 | `isForm_const_one`、`isForm_normalizedDescent` | Let `V` be standard (all its signs `s` are +1 and its point is the identity matrix) and `l` twice the Harish-Chandra parameter of `(κ, e)`. |
| `Space.integral_mul_eq_classIntegral` | Adelic.AutomorphicForms.AutomorphicAsAlgebraic | 1255 | `normalizedDescent_eq_smul_star_lift_swap` | Let `V` be standard, `l` twice the Harish-Chandra parameter of `(κ, e)`, `φ` an algebraic form, `K` a level and `Φ` automorphic. |
| `SiegelWeil.IsSharpFn.isSharp` | SiegelWeil.RallisInner.SharpData | 1212 | `isSharp_blockDatum` | The coefficient of a sharp datum. |
| `LevelPlaces.map_inner_self_eq` | Adelic.AutomorphicForms.PAdicGauge | 1103 | `exists_norm_map_inner_trivialLift_eq_mul` | Let φ, ψ be forms of the level cut out by H, σ ∈ Aut ℂ, p a permutation of the infinite places carrying the diagrams κ of φ to those of ψ, and write p also for the induced bijection of the coordinate indices. |
| `Space.IsForm.memLp` | Adelic.AutomorphicForms.Basic | 1063 | `integrable_smul_vectorKernelForm` |  |
| `LevelPlaces.LevelForm.innerAt_eq_stdClassSum` | Adelic.AutomorphicForms.PAdicGauge | 1061 | `inner_eq_petersson`、`normalizedDescent_eq_inner_vectorKernelForm` | For a CM field `E`, level places `S`, a subgroup `H` of the product of the groups `GL n` over the residue fields at the places of `S`, a character `χ` and weight `(κ, e)`, let `φ φ'` be level forms and `σ` an automorphism of `ℂ`. |
| `LevelPlaces.instFiniteDimensionalComplexLevelForm` | Adelic.AutomorphicForms.PAdicGauge | 1011 | `integrable_smul_vectorKernelForm`、`thetaLift_eq_integral`、`trivialLift_eq_smul_thetaLift` |  |
| `Space.IsAutomorphic.mem_rapidFunctions` | Adelic.AutomorphicForms.Basic | 953 | `inner_thetaLift_constForm_self` | On a definite space (all signs `s i` are equal) every automorphic function F (continuous, left Γ-invariant, with a level) has rapid decay (｜F｜·ht^B is bounded for every B), so it lies in `rapidFunctions`. |
| `Space.IsForm.smul_add_smul` | Adelic.AutomorphicForms.Basic | 895 | `isForm_normalizedDescent` | A linear combination aF + bF' of two forms F, F' of type e (bounded automorphic functions on G fixed by convolution with e if e is integrable) is a form of type e. |
| `Space.IsForm.toIsAutomorphic` | Adelic.AutomorphicForms.Basic | 879 | `trivialLift_eq_smul_thetaLift` |  |
| `Space.IsAutomorphic.conj` | Adelic.AutomorphicForms.Basic | 866 | `normalizedDescent_eq_smul_star_lift_swap` |  |
| `Space.isAutomorphic_const` | Adelic.AutomorphicForms.Basic | 865 | `inner_thetaLift_constForm_self` |  |
| `Space.IsAutomorphic.continuous` | Adelic.AutomorphicForms.Basic | 865 | `trivialLift_eq_smul_thetaLift` |  |
| `Space.IsAutomorphic.rat_mul` | Adelic.AutomorphicForms.Basic | 865 | `trivialLift_eq_smul_thetaLift` |  |
| `algFormCoeff_apply` | Adelic.AutomorphicForms.SmoothAlgebraicForms | 864 | `isForm_const_one` |  |
| `Space.weightRep_apply` | Adelic.AutomorphicForms.SmoothAlgebraicForms | 861 | `conjKernel_equivariant`、`vectorKernel_equivariant` |  |
| `vacuumSum_eq_L_div_eulerProd` | SiegelWeil.RallisInner.SharpData | 585 | `inner_trivialLift_self_eq_L` | The Euler product in rank one. |
| `SiegelWeil.rallisSeries_const` | SiegelWeil.UnramifiedSeries.RallisSeries | 174 | `inner_thetaLift_constForm_self` | Translations fix a constant function, so its series is the constant times the sum of the coefficients of the vacuum. |
| `instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume` | DiscreteSeries.Haar.TotalMass | 173 | `integral_fockInner_realPairWeil`、`trivialLift_eq_smul_thetaLift` | For all signs equal to one, the unitary group of the sign matrix `signMatrix 1`, which equals `1` by `signMatrix_one`, has total mass one. |
| `LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall` | Adelic.AutomorphicForms.PAdicGauge | 129 | `kernelForm`、`vectorKernelForm` |  |
| `IsHeckeOfType.norm_heckeCoeff_le` | ClassField.HeckeL.ContinuationAtOne | 125 | `trivialLiftLogConstant_spec` |  |
| `IsJointHarmonic.exists_eq_smul_of_row_weight` | DiscreteSeries.Theta.FockJointHarmonics | 111 | `lowestKType_eq_staircaseWeight` | Let `Φ` be a joint harmonic for `T`, `l`, `l'`: a nonzero polynomial, with `l` and `l'` matching, that is `K`-highest for the row and column actions with the weights of the two lowest `K`-types, and termwise harmonic for `T` and `T.swap`. |
| `LevelPlaces.isOfFinOrder_level_char` | Adelic.AutomorphicForms.PAdicGauge | 106 | `conjKernel_equivariant`、`vectorKernel_equivariant` | The character `χ` of the finite group `H`, read on the level, has values of finite order. |
| `IsMatch.exists_isJointHarmonic` | DiscreteSeries.Theta.LocalCorrespondence | 86 | `lowestKType_eq_staircaseWeight` | If the parameters `l = 2λ`, `l' = 2λ'` match, there is a joint harmonic. |
| `IsJointHarmonic.isJointHighest` | DiscreteSeries.Theta.FockDualPair | 40 | `lowestKType_eq_staircaseWeight` |  |
| `FockDualPair.IsJointHighest.isKHighest_cols` | DiscreteSeries.Theta.FockDualPair | 32 | `lowestKType_eq_staircaseWeight` |  |
| `eulerProd_ne_zero_and_abs_log_norm_le` | ClassField.HeckeL.EulerProduct | 21 | `trivialLiftLogConstant_spec` | If `‖a v‖ ≤ 1` for all `v` and `s ≥ σ ≥ 2` are real, the Euler product with coefficients `a` is nonzero at `s`, and the logarithm of its modulus has absolute value at most `2 * [K : ℚ] * 2 ^ (2 - σ)`. |
| `eulerProd_erase` | ClassField.HeckeL.EulerProduct | 20 | `eulerProd_indicator_placeSign` | For `‖a v‖ ≤ 1`, a finite set `Q` of primes and `P s = ∏ w ∈ Q, (1 - a w * q_w ^ (-s))`: `P` is analytic at the real point `1`, `P 1 ≠ 0`, and for real `s > 1` setting the coefficients at `Q` to zero multiplies the Euler product by `P s`. |
| `eulerProd_eq_exp_neg_tsum_log_of_norm_le_one` | ClassField.HeckeL.EulerProduct | 17 | `eulerProd_placeSign_ne_zero` | For `‖a v‖ ≤ 1` and real `s > 1`, `New.eulerProd a s` is the exponential of minus the sum of the logarithms of the Euler factors `1 - a v * q ^ (-s)`. |
| `IsHCParam.lowestKType_eq` | Adelic.AutomorphicForms.SmoothAlgebraicForms | 16 | `isJointHighest_productOfMinors` | Let `κ` give column multiplicities at each place w (κ_w(h) columns of height h) and let `e` give an integer e_w at each w, and suppose l is twice the Harish-Chandra parameter of the weight (κ, e). |
| `LevelPlaces.isConjApart_chosenPlace` | Adelic.AutomorphicForms.PAdicGauge | 16 | `isSharp_blockDatum`、`stdLevelIndex_chosenLevel` | The chosen places are pairwise distinct, and none is the conjugate of itself or of another. |
| `LevelPlaces.apart` | Adelic.AutomorphicForms.PAdicGauge | 13 | `bijective_map_levelResidueAt`、`charV_detFin_eq_prod`、`eulerProd_indicator_placeSign`、`exists_reductionGL_eq_submatrix_of_blockFn_ne_zero`… |  |
| `placeSign_factor_mul` | SiegelWeil.RallisInner.SharpData | 13 | `eulerProd_indicator_placeSign` | At a place `w` that differs from its conjugate `w̄`, the signs `placeSign` of `w` and `w̄` are opposite, so `(1 - ε_w̄ x) (1 - ε_w x) = 1 - x ^ 2`. |
| `norm_placeSign_le` | SiegelWeil.RallisInner.SharpData | 12 | `eulerProd_indicator_placeSign`、`eulerProd_placeSign_ne_zero` |  |
| `two_mul_lowestKType` | DiscreteSeries.FlenstedJensen.Defs | 10 | `abs_targetParameter_sub_lowestKType_le_and_eq` | For a parameter `l = 2λ` of some gap `h` (distinct entries congruent to `n - 1` mod 2, those at indices with different signs `ε` at least `2h` apart), twice `Λ = New.HCParam.lowestKType l` is `l + 2ρ_n - 2ρ_c`. |
| `IsHCParam.eq_hcParameter` | Adelic.AutomorphicForms.SmoothAlgebraicForms | 10 | `decreasingPosition_paramV` | Here `hcParameter κ e N w p` = 2μ_p + N − 1 − 2p is entry p of twice μ + ρ in rank N, for the highest weight μ_p = e_w + Σ_{p<h<N} κ_w(h) at the place `w`. |
| `levelSpace_smoothFormRep_apply` | Adelic.AutomorphicForms.HeckeEigenforms | 8 | `normalizedDescent_eq_smul_star_lift_swap` | Let `φ : G → W` be a smooth form (left equivariant for `e` and `ρ`, with open right stabiliser) on which `K` acts by right translation through `χ`. |
| `isHCParam_hcParameter` | Adelic.AutomorphicForms.SmoothAlgebraicForms | 7 | `isHCParam_paramV` | Index the entries of the decreasing sequence `hcParameter κ e (card n) w` by `n` through the enumeration `Fintype.equivFin n`. |
| `IsBlockRule.hasGap_left` | DiscreteSeries.Theta.BlockRule | 6 | `isJointHighest_productOfMinors` |  |
| `mem_blockDiagAlg_one` | DiscreteSeries.Holomorphic.MaximalCompactMinors | 5 | `realPairWeil_one_polyVector` | For the constant signs `1` there is one block, so every matrix is block diagonal. |
| `hcParameter_strictAnti` | Adelic.AutomorphicForms.SmoothAlgebraicForms | 5 | `decreasingPosition_paramV` |  |
| `mem_smoothFunctions_of_eigen` | Adelic.AutomorphicForms.HeckeEigenforms | 5 | `kernelForm`、`vectorKernelForm` | Let `K` be an open subgroup of `G` and `χ` a character of `K` that is trivial near `1` (given as a `Fact`). |
| `Exchange.negCount_one_and_neg_one` | DiscreteSeries.FlenstedJensen.Defs | 4 | `charW_hasWeight`、`fitsParams_descentPair`、`map_pairWeilFinite_blockDatum` |  |
| `HCParam.HasGap.injective` | DiscreteSeries.FlenstedJensen.Defs | 3 | `isJointHighest_productOfMinors` |  |

