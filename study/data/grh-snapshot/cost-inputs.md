## grh-snapshot：heightLe_liftDeterminant_ratio の直接の入力

根 `heightLe_liftDeterminant_ratio`（OneLift.ComparisonHeights.LiftVolumeHeight:766）。根の閉包（New の中の辺）：New の宣言 5850。直接使う New の宣言 108、Lib・Mathlib の宣言 20。

| 入力 | 場所 | 種類 | 閉包（New） | この入力だけ | sqrt_weylNormSq_schurJet_le_ | exists_log_norm_map_norm_sq_ | sharpnessVacuumScale_spec | exists_isRegularFamily | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `isComparisonOperator_comparisonOp` | OneLift.ComparisonHeights.LiftVolumeHeight:576 | thm | 5116 | 3799 |  |  |  |  | The operators `U_ϑ = comparisonOp j ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`, one for each twist `ϑ`, satisfy `IsComparisonOperator`. |
| `heightLe_inv_heckeValueProd_div` | OneLift.HeckeValues.TwistedValueHeights:1136 | thm | 1788 | 602 | ○ | ○ | ○ |  | Let `θ ι` be `m`-fold twists, one for each prime `l` and isomorphism `ι : ℂ ≃ ℚ̄_l`. |
| `IsComparisonOperator.norm_map_det_liftCompression_le` | OneLift.ComparisonHeights.LiftVolumeHeight:733 | thm | 624 | 46 |  |  |  |  | Let `U` be a comparison operator on the forms on `V_j`, the target of the `j`-th lift, and `pr U_1 = liftCompression U 1` its compression to the range of the untwisted lift. |
| `IsComparisonOperator.norm_padic_det_liftCompression_le` | OneLift.ComparisonHeights.LiftVolumeHeight:688 | thm | 566 | 3 |  |  |  |  | Let `ϑ` be a twist, ramified at a finite set `Q` of places with product of norms `ϑ.normQ`, and `ι` an isomorphism of `ℂ` with `ℚ̄_l` for a prime `l` that does not divide `ϑ.normQ`. |
| `IsComparisonOperator.comparisonDet_spec` | OneLift.ComparisonHeights.LiftVolumeHeight:658 | thm | 560 | 3 |  |  |  |  | Let `Θ_ϑ = D.goodLift ϑ j` be the theta lift at the twist `ϑ` to the forms on `V_j`. |
| `IsRegularFamily.denominatorBound_spec` | Determinant.Twist.Statement:120 | thm | 558 | 1 |  |  |  |  |  |
| `IsRegularFamily.toHasSmallRatios` | Determinant.Twist.Statement:118 | thm | 558 | 1 |  |  |  |  |  |
| `IsRegularFamily` | Determinant.Twist.Statement:115 | inductive・主張 | 557 | 1 |  |  |  |  | A family of `m`-fold twists `θ ι`, one for each prime `ℓ` and `ι : ℂ ≃ ℚ̄_ℓ`, is regular if it has small ratios (`HasSmallRatios`) and, for `1 ≤ j ≤ m`, the `j`-th powers `(θ ι).powTwist j` have denominators within the budget `denominatorBu |
| `IsDenominatorBound` | Determinant.Twist.Statement:77 | inductive | 540 | 1 |  |  |  |  | The reals `γ ℓ`, one for each prime `ℓ`, bound the logarithms of the denominators (`HasDenominatorsLe`) for the `j`-th powers of the twists `θ ι`, and their sum stays within the budget `denominatorBudget`. |
| `HasDenominatorsLe.clearsProjection` | Determinant.Twist.Statement:66 | thm | 529 | 1 |  |  |  |  |  |
| `HasDenominatorsLe` | Determinant.Twist.Statement:56 | inductive | 528 | 30 |  |  |  |  | At `ι` and for the twist `ϑ`, two bounds hold. |
| `comparisonOp` | OneLift.ComparisonHeights.LiftVolumeHeight:207 | def | 525 | 111 |  |  |  |  | The operator `U_ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`. |
| `IsComparisonOperator.ratio_ne_zero` | OneLift.ComparisonHeights.LiftVolumeHeight:185 | thm | 516 | 1 |  |  |  |  |  |
| `IsComparisonOperator` | OneLift.ComparisonHeights.LiftVolumeHeight:178 | inductive | 515 | 1 |  |  |  |  | A comparison operator for the lift from `W_j`: a family of operators `U_ϑ` on the forms on `V_j` through which the lifts `Θ_ϑ = D.goodLift ϑ j` at the twists `ϑ` are compared with the untwisted one. |

閉包が 500 未満の入力（94）：`Data`（45）、`ChosenPlace`（54）、`E`（47）、`GoodForm`（197）、`HasSmallRatios.coprime`（93）、`LiftIndex`（47）、`MFoldTwist`（61）、`MFoldTwist.powTwist`（70）、`MFoldTwist.toTwist`（62）、`PrincipalForm`（122）、`RowIndex`（55）、`TameChar`（54）、`TameChar.one`（60）、`TameChar.pow`（62）、`Twist`（57）、`Twist.toTameChar`（58）、`a`（48）、`b`（47）、`chosenGL`（68）、`chosenLevel`（56）、`chosenPlace`（55）、`comparisonDet`（482）、`denominatorBudget`（58）、`descentPair`（282）、`directionAmount`（62）、`errorUnit`（54）、`e₀`（79）、`f`（49）、`goodLift`（449）、`hasGap_paramW`（197）、`hasLogBound_add`（52）、`hasLogBound_f`（92）、`hasLogBound_mul`（52）、`heckeValueProd`（290）、`instDecidableEqRowIndex`（56）、`instFiniteComplexSubtypeFormERowIndexOfHCParamWMemSubmodulePrincipalForm`（137）、`instFintypeRowIndex`（56）、`instHasLogBoundCastRealAHAddLogBLogX`（66）、`instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg`（91）、`instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue`（60）、`instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue`（60）、`instHasLogBoundExp`（47）、`instHasLogBoundHDivRealHAddOfInv`（53）、`instHasLogBoundHPowRealNatHMulCast`（52）、`instHasLogBoundLogBLog`（58）、`instHasLogBoundOfNatRealIteEqBoolTrue`（53）、`instHasLogLowerInvRealNegOfHasLogUpper`（53）、`instHasLogUpperInvRealNegOfHasLogLower`（53）、`instNumberFieldE`（48）、`instOneMFoldTwist`（63）、`instOneTwist`（58）、`k`（48）、`le_constantBound`（16）、`le_of_hasLogBound`（53）、`liftCompression`（480）、`liftDeterminant`（483）、`logB`（46）、`logX`（46）、`logX₁`（46）、`m`（46）、`mFoldTwist_one_pow`（72）、`paramW`（111）、`principalRep`（190）、`r`（46）、`regularDenominatorBound`（82）、`scale_inequalities`（54）、`signsW`（106）、`spaceW`（109）、`t`（47）、`targetDim`（307）、`targetDim_eq_finrank_goodForm_spaceW`（405）、`towerExp`（46）、`x₁`（47）、`DescentPair.FormV`（14）、`DescentPair.columnCount`（4）、`DescentPair.detExp`（3）、`DescentPair.incl`（2）、`DescentPair.residueLevelChar`（9）、`DescentPair.toLevelPlaces`（2）、`HeightLe`（4）、`HeightLe.mono`（5）、`HeightLe.mul`（5）、`HeightLe.of_mul_le`（5）、`HeightLe.pow`（9）、`Parameters`（1）、`Parameters.constantBound`（12）、`Parameters.d`（2）、`Parameters.instCMTypeE`（23）、`Parameters.instFieldE`（8）、`Parameters.q₀`（2）、`PrimePadicIso`（1）、`PrimePadicIso.iso`（3）、`PrimePadicIso.prime`（2）、`descentResidueLevel`（3）

目印：`Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`、`CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`、`sharpnessVacuumScale_spec`、`exists_isRegularFamily`

### 入力どうしの重なり（閉包の共通部分の New の宣言の数）

|  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 `isComparisonOperator_comparisonOp` | — | 1116 | 574 | 555 | 555 | 501 | 501 | 501 | 499 | 496 | 496 | 525 | 515 | 515 |
| 2 `heightLe_inv_heckeValueProd_div` | 1116 | — | 548 | 552 | 548 | 558 | 558 | 557 | 540 | 528 | 528 | 414 | 513 | 513 |
| 3 `norm_map_det_liftCompression_le` | 574 | 548 | — | 559 | 556 | 495 | 495 | 495 | 495 | 494 | 494 | 337 | 515 | 515 |
| 4 `norm_padic_det_liftCompression_le` | 555 | 552 | 559 | — | 556 | 499 | 499 | 499 | 499 | 495 | 495 | 337 | 515 | 515 |
| 5 `comparisonDet_spec` | 555 | 548 | 556 | 556 | — | 495 | 495 | 495 | 495 | 494 | 494 | 337 | 515 | 515 |
| 6 `denominatorBound_spec` | 501 | 558 | 495 | 499 | 495 | — | 557 | 557 | 540 | 528 | 528 | 317 | 495 | 495 |
| 7 `toHasSmallRatios` | 501 | 558 | 495 | 499 | 495 | 557 | — | 557 | 540 | 528 | 528 | 317 | 495 | 495 |
| 8 `IsRegularFamily` | 501 | 557 | 495 | 499 | 495 | 557 | 557 | — | 540 | 528 | 528 | 317 | 495 | 495 |
| 9 `IsDenominatorBound` | 499 | 540 | 495 | 499 | 495 | 540 | 540 | 540 | — | 528 | 528 | 316 | 495 | 495 |
| 10 `clearsProjection` | 496 | 528 | 494 | 495 | 494 | 528 | 528 | 528 | 528 | — | 528 | 315 | 494 | 494 |
| 11 `HasDenominatorsLe` | 496 | 528 | 494 | 495 | 494 | 528 | 528 | 528 | 528 | 528 | — | 315 | 494 | 494 |
| 12 `comparisonOp` | 525 | 414 | 337 | 337 | 337 | 317 | 317 | 317 | 316 | 315 | 315 | — | 317 | 317 |
| 13 `ratio_ne_zero` | 515 | 513 | 515 | 515 | 515 | 495 | 495 | 495 | 495 | 494 | 494 | 317 | — | 515 |
| 14 `IsComparisonOperator` | 515 | 513 | 515 | 515 | 515 | 495 | 495 | 495 | 495 | 494 | 494 | 317 | 515 | — |

