## grh-snapshot：heightLe_liftDeterminant_ratio の直接の入力

根 `heightLe_liftDeterminant_ratio`（LowerBound.ComparisonHeights.LiftVolumeHeight:784）。根の閉包（New の中の辺）：New の宣言 5849。直接使う New の宣言 106、Lib・Mathlib の宣言 19。

| 入力 | 場所 | 種類 | 閉包（New） | この入力だけ | sqrt_weylNormSq_schurJet_le_ | exists_log_norm_map_norm_sq_ | sharpnessVacuumScale_spec | exists_isRegularFamily | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `isComparisonOperator_comparisonOp` | LowerBound.ComparisonHeights.LiftVolumeHeight:575 | thm | 5114 | 3800 |  |  |  |  | The operators `U_ϑ = comparisonOp j ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`, one for each twist `ϑ`, satisfy `IsComparisonOperator`. |
| `heightLe_inv_heckeValueProd_div` | LowerBound.HeckeValues.HeckeRatioHeightBounds:1175 | thm | 1785 | 602 | ○ | ○ | ○ |  | Let `θ ι` be `m`-fold twists, one for each prime `p` and isomorphism `ι : ℂ ≃ ℚ̄_p`. |
| `_private.New.LowerBound.ComparisonHeights.LiftVolumeHeight.0.New.Data.heightLe_det_liftCompression_div` | LowerBound.ComparisonHeights.LiftVolumeHeight:765 | thm | 640 | 53 |  |  |  |  | Assemble the archimedean bound of the fixed denominator and the projection bounds at each finite place into a height bound for the quotient. |
| `IsComparisonOperator.comparisonDet_spec` | LowerBound.ComparisonHeights.LiftVolumeHeight:657 | thm | 561 | 3 |  |  |  |  | Let `Θ_ϑ = D.goodLift ϑ j` be the theta lift at the twist `ϑ` to the forms on `V_j`. |
| `IsRegularFamily.denominatorBound_spec` | GoodTwists.Statement:119 | thm | 559 | 1 |  |  |  |  |  |
| `IsRegularFamily.toHasSmallRatios` | GoodTwists.Statement:117 | thm | 559 | 1 |  |  |  |  |  |
| `IsRegularFamily` | GoodTwists.Statement:114 | inductive・主張 | 558 | 1 |  |  |  |  | A family of `m`-fold twists `θ ι`, one for each prime `ℓ` and `ι : ℂ ≃ ℚ̄_ℓ`, is regular if it has small ratios (`HasSmallRatios`) and, for `1 ≤ j ≤ m`, the `j`-th powers `(θ ι).powTwist j` have denominators within the budget `denominatorBu |
| `IsDenominatorBound` | GoodTwists.Statement:77 | inductive | 541 | 1 |  |  |  |  | The reals `γ ℓ`, one for each prime `ℓ`, bound the logarithms of the denominators (`HasDenominatorsLe`) for the `j`-th powers of the twists `θ ι`, and their sum stays within the budget `denominatorBudget`. |
| `HasDenominatorsLe.clearsProjection` | GoodTwists.Statement:66 | thm | 530 | 1 |  |  |  |  |  |
| `HasDenominatorsLe` | GoodTwists.Statement:56 | inductive | 529 | 30 |  |  |  |  | At `ι` and for the twist `ϑ`, two bounds hold. |
| `comparisonOp` | LowerBound.ComparisonHeights.LiftVolumeHeight:207 | def | 522 | 111 |  |  |  |  | The operator `U_ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`. |
| `IsComparisonOperator.ratio_ne_zero` | LowerBound.ComparisonHeights.LiftVolumeHeight:185 | thm | 517 | 1 |  |  |  |  |  |
| `IsComparisonOperator` | LowerBound.ComparisonHeights.LiftVolumeHeight:178 | inductive | 516 | 1 |  |  |  |  | A comparison operator for the lift from `W_j`: a family of operators `U_ϑ` on the forms on `V_j` through which the lifts `Θ_ϑ = D.goodLift ϑ j` at the twists `ϑ` are compared with the untwisted one. |

閉包が 500 未満の入力（93）：`Data`（45）、`ChosenPlace`（54）、`E`（47）、`GoodForm`（197）、`HasSmallRatios.coprime`（93）、`LiftIndex`（47）、`MFoldTwist`（61）、`MFoldTwist.powTwist`（70）、`MFoldTwist.toTwist`（62）、`PrincipalForm`（122）、`RowIndex`（55）、`TameChar`（54）、`TameChar.one`（60）、`TameChar.pow`（62）、`Twist`（57）、`Twist.toTameChar`（58）、`a`（48）、`b`（47）、`chosenGL`（68）、`chosenLevel`（56）、`chosenPlace`（55）、`comparisonDet`（483）、`denominatorBudget`（58）、`descentPair`（282）、`directionAmount`（62）、`errorUnit`（54）、`e₀`（79）、`f`（49）、`goodLift`（450）、`hasGap_paramW`（198）、`hasLogBound_add`（52）、`hasLogBound_f`（92）、`hasLogBound_mul`（52）、`heckeValueProd`（290）、`instDecidableEqRowIndex`（56）、`instFiniteComplexSubtypeFormERowIndexOfHCParamWMemSubmodulePrincipalForm`（137）、`instFintypeRowIndex`（56）、`instHasLogBoundCastRealAHAddLogBLogX`（66）、`instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg`（91）、`instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue`（60）、`instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue`（60）、`instHasLogBoundExp`（47）、`instHasLogBoundHDivRealHAddOfInv`（53）、`instHasLogBoundHPowRealNatHMulCast`（52）、`instHasLogBoundLogBLog`（58）、`instHasLogBoundOfNatRealIteEqBoolTrue`（53）、`instHasLogLowerInvRealNegOfHasLogUpper`（53）、`instHasLogUpperInvRealNegOfHasLogLower`（53）、`instNumberFieldE`（48）、`instOneMFoldTwist`（63）、`instOneTwist`（58）、`k`（48）、`le_constantBound`（16）、`le_of_hasLogBound`（53）、`liftCompression`（481）、`liftDeterminant`（484）、`logB`（46）、`logX`（46）、`logX₁`（46）、`m`（46）、`mFoldTwist_one_pow`（72）、`paramW`（111）、`principalRep`（190）、`r`（46）、`regularDenominatorBound`（82）、`scale_inequalities`（54）、`signsW`（106）、`spaceW`（109）、`t`（47）、`targetDim`（306）、`targetDim_eq_finrank_goodForm_spaceW`（406）、`towerExp`（46）、`x₁`（47）、`DescentPair.FormV`（14）、`DescentPair.columnCount`（4）、`DescentPair.detExp`（3）、`DescentPair.incl`（2）、`DescentPair.residueLevelChar`（9）、`DescentPair.toLevelPlaces`（2）、`HeightLe`（4）、`HeightLe.mono`（5）、`HeightLe.mul`（5）、`HeightLe.pow`（9）、`Parameters`（1）、`Parameters.constantBound`（12）、`Parameters.d`（2）、`Parameters.instCMTypeE`（23）、`Parameters.instFieldE`（8）、`Parameters.q₀`（2）、`PrimePadicIso`（1）、`PrimePadicIso.iso`（3）、`PrimePadicIso.prime`（2）、`descentResidueLevel`（3）

目印：`Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`、`CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`、`sharpnessVacuumScale_spec`、`exists_isRegularFamily`

### 入力どうしの重なり（閉包の共通部分の New の宣言の数）

|  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 `isComparisonOperator_comparisonOp` | — | 1113 | 577 | 556 | 502 | 502 | 502 | 500 | 497 | 497 | 522 | 516 | 516 |
| 2 `heightLe_inv_heckeValueProd_div` | 1113 | — | 560 | 549 | 559 | 559 | 558 | 541 | 529 | 529 | 411 | 514 | 514 |
| 3 `heightLe_det_liftCompression_div` | 577 | 560 | — | 557 | 506 | 506 | 506 | 505 | 496 | 496 | 334 | 516 | 516 |
| 4 `comparisonDet_spec` | 556 | 549 | 557 | — | 496 | 496 | 496 | 496 | 495 | 495 | 334 | 516 | 516 |
| 5 `denominatorBound_spec` | 502 | 559 | 506 | 496 | — | 558 | 558 | 541 | 529 | 529 | 314 | 496 | 496 |
| 6 `toHasSmallRatios` | 502 | 559 | 506 | 496 | 558 | — | 558 | 541 | 529 | 529 | 314 | 496 | 496 |
| 7 `IsRegularFamily` | 502 | 558 | 506 | 496 | 558 | 558 | — | 541 | 529 | 529 | 314 | 496 | 496 |
| 8 `IsDenominatorBound` | 500 | 541 | 505 | 496 | 541 | 541 | 541 | — | 529 | 529 | 313 | 496 | 496 |
| 9 `clearsProjection` | 497 | 529 | 496 | 495 | 529 | 529 | 529 | 529 | — | 529 | 312 | 495 | 495 |
| 10 `HasDenominatorsLe` | 497 | 529 | 496 | 495 | 529 | 529 | 529 | 529 | 529 | — | 312 | 495 | 495 |
| 11 `comparisonOp` | 522 | 411 | 334 | 334 | 314 | 314 | 314 | 313 | 312 | 312 | — | 314 | 314 |
| 12 `ratio_ne_zero` | 516 | 514 | 516 | 516 | 496 | 496 | 496 | 496 | 495 | 495 | 314 | — | 516 |
| 13 `IsComparisonOperator` | 516 | 514 | 516 | 516 | 496 | 496 | 496 | 496 | 495 | 495 | 314 | 516 | — |

