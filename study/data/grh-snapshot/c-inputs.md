## grh-snapshot：integral_forms_long_of_signedIndexAtLe の直接の入力

根 `integral_forms_long_of_signedIndexAtLe`（LowerBound.Twist.LongForms:191）。根の閉包（New の中の辺）：New の宣言 8794。直接使う New の宣言 74、Lib・Mathlib の宣言 20。

| 入力 | 場所 | 種類 | 閉包（New） | この入力だけ | sqrt_weylNormSq_schurJet_le_ | exists_log_norm_map_norm_sq_ | sharpnessVacuumScale_spec | exists_isRegularFamily | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `heightLe_liftDeterminant_ratio` | LowerBound.ComparisonHeights.LiftVolumeHeight:791 | thm | 5866 | 3920 | ○ | ○ | ○ |  | The cost of one lift: for a family of twists `ξ_ι = θ ι` as in `IsRegularFamily`, the ratio `Z_j (1) / Z_j (ξ_ι ^ j)` has height at most `d (liftDeterminantRatioLogError - k directionAmount)`. |
| `exists_isRegularFamily` | GoodTwists.FitTwistsExist:562 | thm | 3442 | 1890 |  |  |  | ○ | **Twists with few congruences.** All data `D` have a regular family of `m`-fold twists `θ κ`, one for each pair `κ` of a prime `ℓ` and an isomorphism `ℂ ≃ ℚ̄_ℓ`. |
| `exists_span_isAuxiliaryForm_eq_top` | LowerBound.Twist.LongForms:67 | thm | 2422 | 552 | ○ |  |  |  | **Auxiliary forms.** There are an integer `e` and numbers `γ ϑ ≠ 0`, for the `m`-fold twists `ϑ`, such that `γ 1 = 1`, the absolute value of `γ ϑ` is the norm `ϑ.normQ` of the modulus of `ϑ` to the power `e / 2` times the numbers `D.turnRat |
| `heightLe_chainDeterminant_one_div` | LowerBound.Twist.LongForms:159 | thm | 1394 | 95 |  |  |  |  | **The inverse ratio.** Let the family of `m`-fold twists `ξ_ι = θ ι`, one for each `ι : ℂ ≃ ℚ̄_p`, have small ratios, and suppose that for `1 ≤ j ≤ m` the family `D.liftDeterminant 1 j / D.liftDeterminant ξ_ι j` of quotients of Gram determi |
| `injective_lift_targetLattice` | LowerBound.Twist.TargetLatticeVolume:28 | thm | 1165 | 1 |  |  |  |  | For every `m`-fold twist `ϑ`, the map `D.targetLattice.lift ϑ` is injective on the target forms `D.TargetForm`. |
| `normSqAt_targetLattice` | ThetaLift.TargetLattice:84 | thm | 621 | 1 |  |  |  |  | Let `y` be a target form, `σ ∈ Aut ℂ`, and `φ = Θ₁ y` the lift of `y` to an algebraic form on `Y_m` for the trivial twist, of level `K`. |
| `targetLattice` | ThetaLift.TargetLattice:45 | def・主張 | 610 | 4 |  |  |  |  | The target forms `D.TargetForm` as a twisted lattice. |
| `IsAuxiliaryForm.normSqAt_lift_le` | LowerBound.Twist.LongForms:61 | thm | 579 | 1 |  |  |  |  |  |
| `IsAuxiliaryForm.smul_lift_mem_integralForm` | LowerBound.Twist.LongForms:57 | thm | 579 | 1 |  |  |  |  |  |
| `IsAuxiliaryForm` | LowerBound.Twist.LongForms:51 | inductive | 578 | 1 |  |  |  |  | A target form `y` is auxiliary for the scalars `γ ϑ`, one for each `m`-fold twist `ϑ`, if its lifts `γ ϑ • D.Θ ϑ y` are integral at primes not dividing `ϑ.normQ` and every conjugate of its lift `D.Θ 1 y` has squared norm at most `exp B`. |
| `Θ` | ThetaLift.Chain.RowChainLift:28 | def | 571 | 86 |  |  |  |  | The map ι_ϑ (`New.Data.lowerChainAtLevel`) restricted to the target forms, that is to the good forms on Y₀. |
| `IsRegularFamily.toHasSmallRatios` | GoodTwists.Statement:117 | thm | 561 | 1 |  |  |  |  |  |
| `IsRegularFamily` | GoodTwists.Statement:114 | inductive | 560 | 51 |  |  |  |  | A family of `m`-fold twists `θ ι`, one for each prime `ℓ` and `ι : ℂ ≃ ℚ̄_ℓ`, is regular if it has small ratios (`HasSmallRatios`) and, for `1 ≤ j ≤ m`, the `j`-th powers `(θ ι).powTwist j` have denominators within the budget `denominatorBu |

閉包が 500 未満の入力（61）：`Data`（45）、`ChosenPlace`（54）、`E`（47）、`HasSmallRatios.coprime`（93）、`HasSmallRatios.heightLe_inv_rpow_mul_prod_turnRatio`（333）、`LiftIndex`（47）、`MFoldTwist`（61）、`MFoldTwist.toTwist`（62）、`PrincipalForm`（91）、`RowIndex`（55）、`TameChar.normQ`（56）、`TargetForm`（280）、`Twist.toTameChar`（58）、`Y`（57）、`auxiliaryFormLogNormSqBound`（50）、`auxiliaryScalarInverseNormSqHeightBound`（51）、`chainDeterminantRatioScalarLogBound`（51）、`chosenGL`（68）、`chosenLevel`（56）、`chosenPlace`（55）、`columnsY`（66）、`e₀`（79）、`hasGap_signsY_paramW`（195）、`instDecidableEqRowIndex`（56）、`instFiniteComplexSubtypeFormERowIndexOfHCParamWMemSubmodulePrincipalForm`（131）、`instFintypeRowIndex`（56）、`instNumberFieldE`（48）、`instOneMFoldTwist`（63）、`lastEntry`（58）、`lastLevelChar`（175）、`lastResidueLevel`（148）、`levelPlaces`（129）、`liftDeterminantRatioLogError`（65）、`m`（46）、`mainAmount`（66）、`paramW`（80）、`principalRep`（159）、`signsY`（82）、`spaceY`（263）、`t`（47）、`targetDim`（281）、`towerExp`（46）、`turnRatio`（207）、`x₁`（47）、`HeightLe`（4）、`HeightLe.mono`（5）、`HeightLe.pow`（9）、`Parameters`（1）、`Parameters.instCMTypeE`（23）、`Parameters.instFieldE`（8）、`PrimePadicIso`（1）、`PrimePadicIso.iso`（3）、`PrimePadicIso.place`（4）、`PrimePadicIso.prime`（2）、`TwistedLattice.CovolumeLe`（17）、`TwistedLattice.SignedIndexAtLe`（15）、`TwistedLattice.covolume_add_index_nonneg_of_signedIndexAtLe`（47）、`TwistedLattice.normSqAt`（17）、`TwistedLattice.volume`（12）、`decEqBlockIndex`（2）、`instFintypeBlockIndex`（2）

目印：`Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`、`CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`、`sharpnessVacuumScale_spec`、`exists_isRegularFamily`

### 入力どうしの重なり（閉包の共通部分の New の宣言の数）

|  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 `heightLe_liftDeterminant_ratio` | — | 1542 | 1536 | 974 | 837 | 505 | 505 | 480 | 480 | 480 | 475 | 561 | 560 |
| 2 `exists_isRegularFamily` | 1542 | — | 1160 | 902 | 782 | 452 | 452 | 427 | 427 | 427 | 422 | 560 | 560 |
| 3 `exists_span_isAuxiliaryForm_eq_top` | 1536 | 1160 | — | 1159 | 1150 | 603 | 603 | 578 | 578 | 578 | 571 | 431 | 431 |
| 4 `heightLe_chainDeterminant_one_div` | 974 | 902 | 1159 | — | 1146 | 596 | 596 | 576 | 576 | 576 | 571 | 508 | 508 |
| 5 `injective_lift_targetLattice` | 837 | 782 | 1150 | 1146 | — | 614 | 610 | 577 | 577 | 577 | 571 | 425 | 425 |
| 6 `normSqAt_targetLattice` | 505 | 452 | 603 | 596 | 614 | — | 610 | 577 | 577 | 577 | 571 | 413 | 413 |
| 7 `targetLattice` | 505 | 452 | 603 | 596 | 610 | 610 | — | 577 | 577 | 577 | 571 | 413 | 413 |
| 8 `normSqAt_lift_le` | 480 | 427 | 578 | 576 | 577 | 577 | 577 | — | 578 | 578 | 571 | 412 | 412 |
| 9 `smul_lift_mem_integralForm` | 480 | 427 | 578 | 576 | 577 | 577 | 577 | 578 | — | 578 | 571 | 412 | 412 |
| 10 `IsAuxiliaryForm` | 480 | 427 | 578 | 576 | 577 | 577 | 577 | 578 | 578 | — | 571 | 412 | 412 |
| 11 `Θ` | 475 | 422 | 571 | 571 | 571 | 571 | 571 | 571 | 571 | 571 | — | 409 | 409 |
| 12 `toHasSmallRatios` | 561 | 560 | 431 | 508 | 425 | 413 | 413 | 412 | 412 | 412 | 409 | — | 560 |
| 13 `IsRegularFamily` | 560 | 560 | 431 | 508 | 425 | 413 | 413 | 412 | 412 | 412 | 409 | 560 | — |

