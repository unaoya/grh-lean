## grh-snapshot：heightLe_liftDeterminant_ratio の直接の入力

根 `heightLe_liftDeterminant_ratio`（OneLift.ComparisonHeights.LiftVolumeHeight:772）。根の閉包（New の中の辺）：New の宣言 5830。直接使う New の宣言 101、Lib・Mathlib の宣言 13。

| 入力 | 場所 | 種類 | 閉包（New） | この入力だけ | sqrt_weylNormSq_schurJet_le_ | exists_log_norm_map_norm_sq_ | exists_rpow_neg_localPrimeSu | exists_isRegularFamily | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `isComparisonOperator_comparisonOp` | OneLift.ComparisonHeights.LiftVolumeHeight:582 | thm | 5103 | 3788 |  |  |  |  | The operators `U_ϑ = comparisonOp j ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`, one for each twist `ϑ`, satisfy `IsComparisonOperator`. |
| `heightLe_inv_heckeValueProd_div` | OneLift.HeckeValues.TwistedValueHeights:1141 | thm | 1778 | 595 | ○ | ○ |  |  | Let `θ ι` be `m`-fold twists, one for each prime `l` and isomorphism `ι : ℂ ≃ ℚ̄_l`. |
| `IsComparisonOperator.norm_map_det_liftCompression_le` | OneLift.ComparisonHeights.LiftVolumeHeight:739 | thm | 622 | 46 |  |  |  |  | Let `U` be a comparison operator on the forms on `V_j`, the target of the `j`-th lift, and `pr U_1 = liftCompression U 1` its compression to the range of the untwisted lift. |
| `IsComparisonOperator.norm_padic_det_liftCompression_le` | OneLift.ComparisonHeights.LiftVolumeHeight:694 | thm | 562 | 3 |  |  |  |  | Let `ϑ` be a twist, ramified at a finite set `Q` of places with product of norms `ϑ.normQ`, and `ι` an isomorphism of `ℂ` with `ℚ̄_l` for a prime `l` that does not divide `ϑ.normQ`. |
| `IsComparisonOperator.comparisonDet_spec` | OneLift.ComparisonHeights.LiftVolumeHeight:664 | thm | 556 | 3 |  |  |  |  | Let `Θ_ϑ = D.goodLift ϑ j` be the theta lift at the twist `ϑ` to the forms on `V_j`. |
| `IsRegularFamily.denominatorBound_spec` | Determinant.Twist.FitTwists:244 | thm | 555 | 1 |  |  |  |  |  |
| `IsRegularFamily.toHasSmallRatios` | Determinant.Twist.FitTwists:241 | thm | 555 | 1 |  |  |  |  |  |
| `IsRegularFamily` | Determinant.Twist.FitTwists:238 | inductive・主張 | 554 | 1 |  |  |  |  | A family of `m`-fold twists `θ ι`, one for each prime `ℓ` and `ι : ℂ ≃ ℚ̄_ℓ`, is regular if it has small ratios (`HasSmallRatios`) and, for `1 ≤ j ≤ m`, the `j`-th powers `(θ ι).powTwist j` have denominators within the budget `denominatorBu |
| `IsDenominatorBound` | Determinant.Twist.FitTwists:199 | inductive | 536 | 1 |  |  |  |  | The reals `γ ℓ`, one for each prime `ℓ`, bound the logarithms of the denominators (`HasDenominatorsLe`) for the `j`-th powers of the twists `θ ι`, and their sum stays within the budget `denominatorBudget`. |
| `HasDenominatorsLe.clearsProjection` | Determinant.Twist.FitTwists:188 | thm | 525 | 1 |  |  |  |  |  |
| `HasDenominatorsLe` | Determinant.Twist.FitTwists:178 | inductive | 524 | 30 |  |  |  |  | At `ι` and for the twist `ϑ`, two bounds hold. |
| `comparisonOp` | OneLift.ComparisonHeights.LiftVolumeHeight:208 | def | 523 | 111 |  |  |  |  | The operator `U_ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`. |
| `IsComparisonOperator.ratio_ne_zero` | OneLift.ComparisonHeights.LiftVolumeHeight:186 | thm | 512 | 1 |  |  |  |  |  |
| `IsComparisonOperator` | OneLift.ComparisonHeights.LiftVolumeHeight:179 | inductive | 511 | 1 |  |  |  |  | A comparison operator for the lift from `W_j`: a family of operators `U_ϑ` on the forms on `V_j` through which the lifts `Θ_ϑ = D.goodLift ϑ j` at the twists `ϑ` are compared with the untwisted one. |

閉包が 500 未満の入力（87）：`Data`（45）、`E`（47）、`HasSmallRatios.coprime`（93）、`LiftIndex`（47）、`MFoldTwist`（61）、`MFoldTwist.powTwist`（70）、`MFoldTwist.toTwist`（62）、`RowIndex`（55）、`TameChar`（54）、`TameChar.one`（60）、`TameChar.pow`（62）、`Twist`（57）、`Twist.toTameChar`（58）、`a`（48）、`b`（47）、`comparisonDet`（478）、`denominatorBudget`（58）、`descentPair`（281）、`directionAmount`（62）、`errorUnit`（54）、`f`（49）、`goodForms`（194）、`goodLift`（445）、`hasGap_paramW`（196）、`hasLogBound_add`（52）、`hasLogBound_f`（92）、`hasLogBound_mul`（52）、`heckeValueProd`（290）、`instDecidableEqRowIndex`（56）、`instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms`（135）、`instFintypeRowIndex`（56）、`instHasLogBoundCastRealAHAddLogBLogX`（66）、`instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg`（91）、`instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue`（60）、`instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue`（60）、`instHasLogBoundExp`（47）、`instHasLogBoundHDivRealHAddOfInv`（53）、`instHasLogBoundHPowRealNatHMulCast`（52）、`instHasLogBoundLogBLog`（58）、`instHasLogBoundOfNatRealIteEqBoolTrue`（53）、`instHasLogLowerInvRealNegOfHasLogUpper`（53）、`instHasLogUpperInvRealNegOfHasLogLower`（53）、`instOneMFoldTwist`（63）、`instOneTwist`（58）、`k`（48）、`le_constantBound`（16）、`le_of_hasLogBound`（53）、`liftCompression`（476）、`liftDeterminant`（479）、`logB`（46）、`logX`（46）、`logX₁`（46）、`m`（46）、`mFoldTwist_one_pow`（72）、`paramW`（110）、`principalForms`（120）、`r`（46）、`regularDenominatorBound`（82）、`scale_inequalities`（54）、`signsW`（105）、`spaceW`（108）、`t`（47）、`targetDim`（305）、`targetDim_eq_finrank_goodForms_spaceW`（404）、`towerExp`（46）、`x₁`（47）、`DescentPair.FormV`（14）、`DescentPair.columnCount`（4）、`DescentPair.detExp`（3）、`DescentPair.incl`（2）、`DescentPair.residueLevelChar`（9）、`DescentPair.toLevelPlaces`（2）、`HeightLe`（4）、`HeightLe.mono`（5）、`HeightLe.mul`（5）、`HeightLe.of_mul_le`（5）、`HeightLe.pow`（9）、`Parameters`（1）、`Parameters.constantBound`（12）、`Parameters.d`（2）、`Parameters.instCMTypeE`（23）、`Parameters.instFieldE`（8）、`Parameters.q₀`（2）、`PrimePadicIso`（1）、`PrimePadicIso.iso`（3）、`PrimePadicIso.prime`（2）、`descentResidueLevel`（3）

目印：`Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`、`CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize`、`exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`、`exists_isRegularFamily`

### 入力どうしの重なり（閉包の共通部分の New の宣言の数）

|  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 `isComparisonOperator_comparisonOp` | — | 1113 | 572 | 551 | 551 | 498 | 498 | 498 | 495 | 492 | 492 | 523 | 511 | 511 |
| 2 `heightLe_inv_heckeValueProd_div` | 1113 | — | 545 | 548 | 544 | 555 | 555 | 554 | 536 | 524 | 524 | 412 | 509 | 509 |
| 3 `norm_map_det_liftCompression_le` | 572 | 545 | — | 555 | 552 | 492 | 492 | 492 | 491 | 490 | 490 | 336 | 511 | 511 |
| 4 `norm_padic_det_liftCompression_le` | 551 | 548 | 555 | — | 552 | 495 | 495 | 495 | 495 | 491 | 491 | 335 | 511 | 511 |
| 5 `comparisonDet_spec` | 551 | 544 | 552 | 552 | — | 491 | 491 | 491 | 491 | 490 | 490 | 335 | 511 | 511 |
| 6 `denominatorBound_spec` | 498 | 555 | 492 | 495 | 491 | — | 554 | 554 | 536 | 524 | 524 | 316 | 491 | 491 |
| 7 `toHasSmallRatios` | 498 | 555 | 492 | 495 | 491 | 554 | — | 554 | 536 | 524 | 524 | 316 | 491 | 491 |
| 8 `IsRegularFamily` | 498 | 554 | 492 | 495 | 491 | 554 | 554 | — | 536 | 524 | 524 | 316 | 491 | 491 |
| 9 `IsDenominatorBound` | 495 | 536 | 491 | 495 | 491 | 536 | 536 | 536 | — | 524 | 524 | 314 | 491 | 491 |
| 10 `clearsProjection` | 492 | 524 | 490 | 491 | 490 | 524 | 524 | 524 | 524 | — | 524 | 313 | 490 | 490 |
| 11 `HasDenominatorsLe` | 492 | 524 | 490 | 491 | 490 | 524 | 524 | 524 | 524 | 524 | — | 313 | 490 | 490 |
| 12 `comparisonOp` | 523 | 412 | 336 | 335 | 335 | 316 | 316 | 316 | 314 | 313 | 313 | — | 315 | 315 |
| 13 `ratio_ne_zero` | 511 | 509 | 511 | 511 | 511 | 491 | 491 | 491 | 491 | 490 | 490 | 315 | — | 511 |
| 14 `IsComparisonOperator` | 511 | 509 | 511 | 511 | 511 | 491 | 491 | 491 | 491 | 490 | 490 | 315 | 511 | — |

