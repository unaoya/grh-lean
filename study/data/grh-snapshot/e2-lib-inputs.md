## grh-snapshot：② が使う L 値・保型形式の Lib の定理

根 `Data.CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq`。閉包の New の宣言が直接使う、`AutomorphicTheory.ThetaLift.SiegelWeil`・`NumberTheory.ClassField.HeckeL`・`Lib.DiscreteSeries`・`AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms`・`AutomorphicTheory.ThetaLift.Weil.CompactLift.RallisFormula` の定理：23。閉包の大きい順。

| Lib の定理 | モジュール | 閉包 | 使う New の宣言 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `SiegelWeil.IsSharp.petersson_lift_eq_integral` | AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.SharpData | 2934 | `inner_thetaLift_constForm_self` | Inner product formula. |
| `LevelPlaces.LevelForm.inner_eq_petersson` | AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms | 1129 | `inner_thetaLift_constForm_self` | On a standard space `V` with signs `s`, let `l` be twice the Harish-Chandra parameter of the weight `(κ, e)`. |
| `Space.isForm_ofAlgForm` | AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.AutomorphicAsAlgebraic | 933 | `isForm_const_one` | Let `V` be standard (all its signs `s` are +1 and its point is the identity matrix) and `l` twice the Harish-Chandra parameter of `(κ, e)`. |
| `vacuumSum_eq_L_div_eulerProd` | AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.SharpData | 621 | `inner_pairLift_self_eq_L` | The Euler product in rank one. |
| `LevelPlaces.map_inner_self_eq` | AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms | 592 | `exists_map_inner_jetScaledPairLift_eq_mul` | Let φ, ψ be forms of the level cut out by H, σ ∈ Aut ℂ, p a permutation of the infinite places carrying the diagrams κ of φ to those of ψ, and write p also for the induced bijection of the coordinate indices. |
| `LevelPlaces.instFiniteDimensionalComplexLevelForm` | AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms | 486 | `pairLift_eq_smul_thetaLiftOfOne` |  |
| `Space.IsAutomorphic.mem_rapidAutomorphicForm` | AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.Basic | 303 | `inner_thetaLift_constForm_self` | On a definite space (all signs `s i` are equal) every automorphic function F (continuous, left Γ-invariant, with a level) has rapid decay (｜F｜·ht^B is bounded for every B), so it lies in `RapidAutomorphicForm`. |
| `SiegelWeil.rallisSeries_const` | AutomorphicTheory.ThetaLift.SiegelWeil.UnramifiedSeries.RallisSeries | 226 | `inner_thetaLift_constForm_self` | Translations fix a constant function, so its series is the constant times the sum of the coefficients of the vacuum. |
| `algFormCoeff_apply` | AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms | 225 | `isForm_const_one` |  |
| `Space.IsForm.toIsAutomorphic` | AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.Basic | 140 | `pairLift_eq_smul_thetaLiftOfOne` |  |
| `LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall` | AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms | 131 | `kernelForm` |  |
| `Space.IsAutomorphic.continuous` | AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.Basic | 119 | `pairLift_eq_smul_thetaLiftOfOne` |  |
| `Space.IsAutomorphic.rat_mul` | AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.Basic | 119 | `pairLift_eq_smul_thetaLiftOfOne` |  |
| `Space.isAutomorphic_const` | AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.Basic | 119 | `inner_thetaLift_constForm_self` |  |
| `IsHeckeOfType.norm_heckeCoeff_le` | NumberTheory.ClassField.HeckeL.ContinuationAtOne | 95 | `pairLiftLogError_spec` |  |
| `eulerProd_ne_zero_and_abs_log_norm_le` | NumberTheory.ClassField.HeckeL.EulerProduct | 22 | `pairLiftLogError_spec` | If `‖a v‖ ≤ 1` for all `v` and `s ≥ σ ≥ 2` are real, the Euler product with coefficients `a` is nonzero at `s`, and the logarithm of its modulus has absolute value at most `2 * [K : ℚ] * 2 ^ (2 - σ)`. |
| `eulerProd_erase` | NumberTheory.ClassField.HeckeL.EulerProduct | 21 | `eulerProd_indicator_placeSign` | For `‖a v‖ ≤ 1`, a finite set `Q` of primes and `P s = ∏ w ∈ Q, (1 - a w * q_w ^ (-s))`: `P` is analytic at the real point `1`, `P 1 ≠ 0`, and for real `s > 1` setting the coefficients at `Q` to zero multiplies the Euler product by `P s`. |
| `eulerProd_eq_exp_neg_tsum_log_of_norm_le_one` | NumberTheory.ClassField.HeckeL.EulerProduct | 18 | `eulerProd_placeSign_ne_zero` | For `‖a v‖ ≤ 1` and real `s > 1`, `New.eulerProd a s` is the exponential of minus the sum of the logarithms of the Euler factors `1 - a v * q ^ (-s)`. |
| `LevelPlaces.isConjApart_chosenPlace` | AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms | 15 | `stdLevelIndex_chosenLevel` | The chosen places are pairwise distinct, and none is the conjugate of itself or of another. |
| `LevelPlaces.apart` | AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms | 12 | `eulerProd_indicator_placeSign`、`map_pairLift`、`map_pairWeilFinite_blockDatum`、`relIndex_descentResidueLevel` |  |
| `placeSign_factor_mul` | AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.SharpData | 12 | `eulerProd_indicator_placeSign` | At a place `w` that differs from its conjugate `w̄`, the signs `placeSign` of `w` and `w̄` are opposite, so `(1 - ε_w̄ x) (1 - ε_w x) = 1 - x ^ 2`. |
| `norm_placeSign_le` | AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.SharpData | 11 | `eulerProd_indicator_placeSign`、`eulerProd_placeSign_ne_zero` |  |
| `mem_smoothFunctions_of_eigen` | AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms | 5 | `kernelForm` | Let `K` be an open subgroup of `G` and `χ` a character of `K` that is trivial near `1` (given as a `Fact`). |

