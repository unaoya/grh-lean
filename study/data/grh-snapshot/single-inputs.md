## grh-snapshot：heightLe_liftDeterminant_ratio の直接の入力

根 `heightLe_liftDeterminant_ratio`（LowerBound.ComparisonHeights.LiftVolumeHeight:791）。根の閉包（New の中の辺）：New の宣言 5866。直接使う New の宣言 86、Lib・Mathlib の宣言 19。

| 入力 | 場所 | 種類 | 閉包（New） | この入力だけ | sqrt_weylNormSq_schurJet_le_ | exists_log_norm_map_norm_sq_ | sharpnessVacuumScale_spec | exists_isRegularFamily | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `isComparisonOperator_comparisonOp` | LowerBound.ComparisonHeights.LiftVolumeHeight:576 | thm | 5127 | 3803 |  |  |  |  | The operators `U_ϑ = comparisonOp j ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`, one for each twist `ϑ`, satisfy `IsComparisonOperator`. |
| `heightLe_inv_heckeValueProd_div` | LowerBound.HeckeValues.HeckeRatioHeightBounds:1165 | thm | 1798 | 602 | ○ | ○ | ○ |  | Let `θ ι` be `m`-fold twists, one for each prime `p` and isomorphism `ι : ℂ ≃ ℚ̄_p`. |
| `_private.New.LowerBound.ComparisonHeights.LiftVolumeHeight.0.New.Data.heightLe_det_liftCompression_div` | LowerBound.ComparisonHeights.LiftVolumeHeight:766 | thm | 645 | 53 |  |  |  |  | Assemble the archimedean bound of the fixed denominator and the projection bounds at each finite place into a height bound for the quotient. |
| `IsComparisonOperator.comparisonDet_spec` | LowerBound.ComparisonHeights.LiftVolumeHeight:658 | thm | 566 | 3 |  |  |  |  | Let `Θ_ϑ = D.goodLift ϑ j` be the theta lift at the twist `ϑ` to the forms on `V_j`. |
| `IsRegularFamily.denominatorBound_spec` | GoodTwists.Statement:127 | thm | 564 | 3 |  |  |  |  | The local bounds for the `j`-th powers satisfy `D.IsDenominatorBound θ j D.regularDenominatorBound`. |
| `IsRegularFamily.toHasSmallRatios` | GoodTwists.Statement:117 | thm | 561 | 1 |  |  |  |  |  |
| `IsRegularFamily` | GoodTwists.Statement:114 | inductive・主張 | 560 | 1 |  |  |  |  | A family of `m`-fold twists `θ ι`, one for each prime `ℓ` and `ι : ℂ ≃ ℚ̄_ℓ`, is regular if it has small ratios (`HasSmallRatios`) and, for `1 ≤ j ≤ m`, the `j`-th powers `(θ ι).powTwist j` have denominators within the budget `denominatorBu |
| `IsDenominatorBound` | GoodTwists.Statement:77 | inductive | 544 | 1 |  |  |  |  | The reals `γ ℓ`, one for each prime `ℓ`, bound the logarithms of the denominators (`HasDenominatorsLe`) for the `j`-th powers of the twists `θ ι`, and their sum stays within the budget `denominatorBudget`. |
| `HasDenominatorsLe.clearsProjection` | GoodTwists.Statement:66 | thm | 533 | 1 |  |  |  |  |  |
| `HasDenominatorsLe` | GoodTwists.Statement:56 | inductive | 532 | 30 |  |  |  |  | At `ι` and for the twist `ϑ`, two bounds hold. |
| `comparisonOp` | LowerBound.ComparisonHeights.LiftVolumeHeight:208 | def | 532 | 111 |  |  |  |  | The operator `U_ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`. |
| `IsComparisonOperator.ratio_ne_zero` | LowerBound.ComparisonHeights.LiftVolumeHeight:186 | thm | 522 | 1 |  |  |  |  |  |
| `IsComparisonOperator` | LowerBound.ComparisonHeights.LiftVolumeHeight:179 | inductive | 521 | 1 |  |  |  |  | A comparison operator for the lift from `W_j`: a family of operators `U_ϑ` on the forms on `V_j` through which the lifts `Θ_ϑ = D.goodLift ϑ j` at the twists `ϑ` are compared with the untwisted one. |

閉包が 500 未満の入力（73）：`Data`（45）、`ChosenPlace`（54）、`E`（47）、`GoodForm`（166）、`HasSmallRatios.coprime`（93）、`LiftIndex`（47）、`MFoldTwist`（61）、`MFoldTwist.powTwist`（70）、`MFoldTwist.toTwist`（62）、`PrincipalForm`（91）、`RowIndex`（55）、`TameChar`（54）、`TameChar.one`（60）、`TameChar.pow`（62）、`Twist`（57）、`Twist.toTameChar`（58）、`a`（48）、`b`（47）、`chosenGL`（68）、`chosenLevel`（56）、`chosenPlace`（55）、`comparisonDet`（486）、`denominatorBudget`（58）、`descentPair`（253）、`directionAmount`（62）、`errorUnit`（54）、`e₀`（79）、`f`（49）、`goodLift`（453）、`hasGap_paramW`（198）、`heckeValueProd`（289）、`instDecidableEqRowIndex`（56）、`instFiniteComplexSubtypeFormERowIndexOfHCParamWMemSubmodulePrincipalForm`（131）、`instFintypeRowIndex`（56）、`instNumberFieldE`（48）、`instOneMFoldTwist`（63）、`instOneTwist`（58）、`k`（48）、`liftCompression`（484）、`liftDeterminant`（487）、`liftDeterminantRatioLogError`（65）、`logB`（46）、`m`（46）、`mFoldTwist_one_pow`（72）、`mainPairInverseRatioLogError`（64）、`paramW`（80）、`principalRep`（159）、`r`（46）、`regularDenominatorBound`（82）、`signsW`（75）、`spaceW`（78）、`t`（47）、`targetDim`（281）、`targetDim_eq_finrank_goodForm_spaceW`（408）、`towerExp`（46）、`x₁`（47）、`DescentPair.FormV`（14）、`DescentPair.columnCount`（4）、`DescentPair.detExp`（3）、`DescentPair.incl`（2）、`DescentPair.residueLevelChar`（9）、`DescentPair.toLevelPlaces`（2）、`HeightLe`（4）、`HeightLe.mono`（5）、`HeightLe.mul`（5）、`HeightLe.pow`（9）、`Parameters`（1）、`Parameters.instCMTypeE`（23）、`Parameters.instFieldE`（8）、`PrimePadicIso`（1）、`PrimePadicIso.iso`（3）、`PrimePadicIso.prime`（2）、`descentResidueLevel`（3）

目印：`Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`、`CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`、`sharpnessVacuumScale_spec`、`exists_isRegularFamily`

### 入力どうしの重なり（閉包の共通部分の New の宣言の数）

|  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 `isComparisonOperator_comparisonOp` | — | 1123 | 582 | 561 | 505 | 505 | 505 | 503 | 500 | 500 | 532 | 521 | 521 |
| 2 `heightLe_inv_heckeValueProd_div` | 1123 | — | 565 | 554 | 564 | 561 | 560 | 544 | 532 | 532 | 421 | 519 | 519 |
| 3 `heightLe_det_liftCompression_div` | 582 | 565 | — | 562 | 509 | 509 | 509 | 508 | 499 | 499 | 339 | 521 | 521 |
| 4 `comparisonDet_spec` | 561 | 554 | 562 | — | 499 | 499 | 499 | 499 | 498 | 498 | 339 | 521 | 521 |
| 5 `denominatorBound_spec` | 505 | 564 | 509 | 499 | — | 560 | 560 | 544 | 532 | 532 | 317 | 499 | 499 |
| 6 `toHasSmallRatios` | 505 | 561 | 509 | 499 | 560 | — | 560 | 543 | 532 | 532 | 317 | 499 | 499 |
| 7 `IsRegularFamily` | 505 | 560 | 509 | 499 | 560 | 560 | — | 543 | 532 | 532 | 317 | 499 | 499 |
| 8 `IsDenominatorBound` | 503 | 544 | 508 | 499 | 544 | 543 | 543 | — | 532 | 532 | 316 | 499 | 499 |
| 9 `clearsProjection` | 500 | 532 | 499 | 498 | 532 | 532 | 532 | 532 | — | 532 | 315 | 498 | 498 |
| 10 `HasDenominatorsLe` | 500 | 532 | 499 | 498 | 532 | 532 | 532 | 532 | 532 | — | 315 | 498 | 498 |
| 11 `comparisonOp` | 532 | 421 | 339 | 339 | 317 | 317 | 317 | 316 | 315 | 315 | — | 319 | 319 |
| 12 `ratio_ne_zero` | 521 | 519 | 521 | 521 | 499 | 499 | 499 | 499 | 498 | 498 | 319 | — | 521 |
| 13 `IsComparisonOperator` | 521 | 519 | 521 | 521 | 499 | 499 | 499 | 499 | 498 | 498 | 319 | 521 | — |

