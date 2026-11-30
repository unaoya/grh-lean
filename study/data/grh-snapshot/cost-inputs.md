## grh-snapshot：heightLe_liftDeterminant_ratio の直接の入力

根 `heightLe_liftDeterminant_ratio`（OneLift.LiftVolumeHeight:771）。根の閉包（New の中の辺）：New の宣言 5593。直接使う New の宣言 101、Lib・Mathlib の宣言 13。

| 入力 | 場所 | 種類 | 閉包（New） | この入力だけ | sqrt_weylNormSq_schurJet_le_ | exists_log_norm_map_norm_sq_ | exists_rpow_neg_localPrimeSu | exists_isRegularFamily | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `isComparisonOperator_comparisonOp` | OneLift.LiftVolumeHeight:581 | thm | 4900 | 3628 |  |  |  |  | The operators `U_ϑ = comparisonOp j ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`, one for each twist `ϑ`, satisfy `IsComparisonOperator`. |
| `heightLe_inv_heckeValueProd_div` | OneLift.HeckeValues.TwistedValueHeights:1136 | thm | 1710 | 561 | ○ | ○ | ○ |  | Let `θ ι` be `m`-fold twists, one for each prime `l` and isomorphism `ι : ℂ ≃ ℚ̄_l`. |
| `IsComparisonOperator.norm_map_det_liftCompression_le` | OneLift.LiftVolumeHeight:738 | thm | 611 | 46 |  |  |  |  | Let `U` be a comparison operator on the forms on `V_j`, the target of the `j`-th lift, and `pr U_1 = liftCompression U 1` its compression to the range of the untwisted lift. |
| `IsComparisonOperator.norm_padic_det_liftCompression_le` | OneLift.LiftVolumeHeight:693 | thm | 551 | 3 |  |  |  |  | Let `ϑ` be a twist, ramified at a finite set `Q` of places with product of norms `ϑ.normQ`, and `ι` an isomorphism of `ℂ` with `ℚ̄_l` for a prime `l` that does not divide `ϑ.normQ`. |
| `IsRegularFamily.denominatorBound_spec` | Determinant.Twist.FitTwists:244 | thm | 546 | 1 |  |  |  |  |  |
| `IsRegularFamily.toHasSmallRatios` | Determinant.Twist.FitTwists:241 | thm | 546 | 1 |  |  |  |  |  |
| `IsComparisonOperator.comparisonDet_spec` | OneLift.LiftVolumeHeight:663 | thm | 545 | 3 |  |  |  |  | Let `Θ_ϑ = D.goodLift ϑ j` be the theta lift at the twist `ϑ` to the forms on `V_j`. |
| `IsRegularFamily` | Determinant.Twist.FitTwists:238 | inductive・主張 | 545 | 1 |  |  |  |  | A family of `m`-fold twists `θ ι`, one for each prime `ℓ` and `ι : ℂ ≃ ℚ̄_ℓ`, is regular if it has small ratios (`HasSmallRatios`) and, for `1 ≤ j ≤ m`, the `j`-th powers `(θ ι).powTwist j` have denominators within the budget `denominatorBu |
| `IsDenominatorBound` | Determinant.Twist.FitTwists:199 | inductive | 527 | 1 |  |  |  |  | The reals `γ ℓ`, one for each prime `ℓ`, bound the logarithms of the denominators (`HasDenominatorsLe`) for the `j`-th powers of the twists `θ ι`, and their sum stays within the budget `denominatorBudget`. |
| `HasDenominatorsLe.clearsProjection` | Determinant.Twist.FitTwists:188 | thm | 516 | 1 |  |  |  |  |  |
| `HasDenominatorsLe` | Determinant.Twist.FitTwists:178 | inductive | 515 | 30 |  |  |  |  | At `ι` and for the twist `ϑ`, two bounds hold. |
| `comparisonOp` | OneLift.LiftVolumeHeight:207 | def | 507 | 107 |  |  |  |  | The operator `U_ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`. |
| `IsComparisonOperator.ratio_ne_zero` | OneLift.LiftVolumeHeight:185 | thm | 503 | 1 |  |  |  |  |  |
| `IsComparisonOperator` | OneLift.LiftVolumeHeight:178 | inductive | 502 | 1 |  |  |  |  | A comparison operator for the lift from `W_j`: a family of operators `U_ϑ` on the forms on `V_j` through which the lifts `Θ_ϑ = D.goodLift ϑ j` at the twists `ϑ` are compared with the untwisted one. |

閉包が 500 未満の入力（87）：`Data`（45）、`E`（47）、`HasSmallRatios.coprime`（93）、`LiftIndex`（47）、`MFoldTwist`（61）、`MFoldTwist.powTwist`（70）、`MFoldTwist.toTwist`（62）、`RowIndex`（55）、`TameChar`（54）、`TameChar.one`（60）、`TameChar.pow`（62）、`Twist`（57）、`Twist.toTameChar`（58）、`a`（48）、`b`（47）、`comparisonDet`（469）、`denominatorBudget`（58）、`descentPair`（272）、`directionAmount`（62）、`errorUnit`（54）、`f`（49）、`goodForms`（194）、`goodLift`（436）、`hasGap_paramW`（196）、`hasLogBound_add`（52）、`hasLogBound_f`（92）、`hasLogBound_mul`（52）、`heckeValueProd`（281）、`instDecidableEqRowIndex`（56）、`instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms`（135）、`instFintypeRowIndex`（56）、`instHasLogBoundCastRealAHAddLogBLogX`（66）、`instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg`（91）、`instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue`（60）、`instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue`（60）、`instHasLogBoundExp`（47）、`instHasLogBoundHDivRealHAddOfInv`（53）、`instHasLogBoundHPowRealNatHMulCast`（52）、`instHasLogBoundLogBLog`（58）、`instHasLogBoundOfNatRealIteEqBoolTrue`（53）、`instHasLogLowerInvRealNegOfHasLogUpper`（53）、`instHasLogUpperInvRealNegOfHasLogLower`（53）、`instOneMFoldTwist`（63）、`instOneTwist`（58）、`k`（48）、`le_constantBound`（16）、`le_of_hasLogBound`（53）、`liftCompression`（467）、`liftDeterminant`（470）、`logB`（46）、`logX`（46）、`logX₁`（46）、`m`（46）、`mFoldTwist_one_pow`（72）、`paramW`（110）、`principalForms`（120）、`r`（46）、`regularDenominatorBound`（82）、`scale_inequalities`（54）、`signsW`（105）、`spaceW`（108）、`t`（47）、`targetDim`（300）、`targetDim_eq_finrank_goodForms_spaceW`（399）、`towerExp`（46）、`x₁`（47）、`DescentPair.FormV`（14）、`DescentPair.columnCount`（4）、`DescentPair.detExp`（3）、`DescentPair.incl`（2）、`DescentPair.residueLevelChar`（9）、`DescentPair.toLevelPlaces`（2）、`HeightLe`（4）、`HeightLe.mono`（5）、`HeightLe.mul`（5）、`HeightLe.of_mul_le`（5）、`HeightLe.pow`（9）、`Parameters`（1）、`Parameters.constantBound`（12）、`Parameters.d`（2）、`Parameters.instCMTypeE`（23）、`Parameters.instFieldE`（8）、`Parameters.q₀`（2）、`PrimePadicIso`（1）、`PrimePadicIso.iso`（3）、`PrimePadicIso.prime`（2）、`descentResidueLevel`（3）

目印：`Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`、`CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize`、`exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`、`exists_isRegularFamily`

### 入力どうしの重なり（閉包の共通部分の New の宣言の数）

|  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 `isComparisonOperator_comparisonOp` | — | 1079 | 561 | 540 | 489 | 489 | 540 | 489 | 486 | 483 | 483 | 507 | 502 | 502 |
| 2 `heightLe_inv_heckeValueProd_div` | 1079 | — | 534 | 537 | 546 | 546 | 533 | 545 | 527 | 515 | 515 | 400 | 500 | 500 |
| 3 `norm_map_det_liftCompression_le` | 561 | 534 | — | 544 | 483 | 483 | 541 | 483 | 482 | 481 | 481 | 325 | 502 | 502 |
| 4 `norm_padic_det_liftCompression_le` | 540 | 537 | 544 | — | 486 | 486 | 541 | 486 | 486 | 482 | 482 | 324 | 502 | 502 |
| 5 `denominatorBound_spec` | 489 | 546 | 483 | 486 | — | 545 | 482 | 545 | 527 | 515 | 515 | 307 | 482 | 482 |
| 6 `toHasSmallRatios` | 489 | 546 | 483 | 486 | 545 | — | 482 | 545 | 527 | 515 | 515 | 307 | 482 | 482 |
| 7 `comparisonDet_spec` | 540 | 533 | 541 | 541 | 482 | 482 | — | 482 | 482 | 481 | 481 | 324 | 502 | 502 |
| 8 `IsRegularFamily` | 489 | 545 | 483 | 486 | 545 | 545 | 482 | — | 527 | 515 | 515 | 307 | 482 | 482 |
| 9 `IsDenominatorBound` | 486 | 527 | 482 | 486 | 527 | 527 | 482 | 527 | — | 515 | 515 | 305 | 482 | 482 |
| 10 `clearsProjection` | 483 | 515 | 481 | 482 | 515 | 515 | 481 | 515 | 515 | — | 515 | 304 | 481 | 481 |
| 11 `HasDenominatorsLe` | 483 | 515 | 481 | 482 | 515 | 515 | 481 | 515 | 515 | 515 | — | 304 | 481 | 481 |
| 12 `comparisonOp` | 507 | 400 | 325 | 324 | 307 | 307 | 324 | 307 | 305 | 304 | 304 | — | 306 | 306 |
| 13 `ratio_ne_zero` | 502 | 500 | 502 | 502 | 482 | 482 | 502 | 482 | 482 | 481 | 481 | 306 | — | 502 |
| 14 `IsComparisonOperator` | 502 | 500 | 502 | 502 | 482 | 482 | 502 | 482 | 482 | 481 | 481 | 306 | 502 | — |

