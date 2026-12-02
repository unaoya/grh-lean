## grh-snapshot：heightLe_liftDeterminant_ratio の直接の入力

根 `heightLe_liftDeterminant_ratio`（LowerBound.LiftDeterminantHeight:80）。根の閉包（New の中の辺）：New の宣言 2873。直接使う New の宣言 102、Lib・Mathlib の宣言 20。

| 入力 | 場所 | 種類 | 閉包（New） | この入力だけ | sqrt_weylNormSq_schurJet_le_ | exists_log_norm_map_norm_sq_ | sharpnessVacuumScale_spec | exists_isRegularFamily | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `isComparisonOperator_comparisonOp` | LowerBound.ComparisonOperators.OperatorHeight:553 | thm | 2029 | 711 |  |  |  |  | The operators `U_ϑ = comparisonOp j L ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`, one for each twist `ϑ`, satisfy `IsComparisonOperator`. |
| `heightLe_inv_heckeValueProd_div` | LowerBound.HeckeValues.InverseRatioHeight:200 | thm | 1861 | 638 | ○ | ○ | ○ |  | Let `θ ι` be `m`-fold twists, one for each prime `p` and isomorphism `ι : ℂ ≃ ℚ̄_p`. |
| `_private.New.LowerBound.LiftDeterminantHeight.0.New.Data.heightLe_det_liftCompression_div` | LowerBound.LiftDeterminantHeight:55 | thm | 653 | 53 |  |  |  |  | Assemble the archimedean bound of the fixed denominator and the projection bounds at each finite place into a height bound for the quotient. |
| `HasPrimewiseTwistBounds.hasDenominatorsLe` | LowerBound.RegularFamily.Statement:88 | thm | 597 | 1 |  |  |  |  |  |
| `HasPrimewiseTwistBounds.toHasCoprimeModuliAndInverseRatioBounds` | LowerBound.RegularFamily.Statement:84 | thm | 597 | 1 |  |  |  |  |  |
| `HasPrimewiseTwistBounds` | LowerBound.RegularFamily.Statement:80 | inductive・主張 | 596 | 1 |  |  |  |  | A family satisfying the three local bounds: one for the inverse ratio, one for the projection to all lifts, and one for the pairings at the main pairs. |
| `HasProjectionAndPairingBounds.clearsProjection` | LowerBound.RegularFamily.Statement:56 | thm | 584 | 1 |  |  |  |  |  |
| `IsComparisonOperator.comparisonDet_spec` | LowerBound.ComparisonOperators.OperatorHeight:643 | thm | 572 | 3 |  |  |  |  | Let `Θ_ϑ = D.goodLift ϑ j` be the theta lift at the twist `ϑ` to the forms on `V_j`. |
| `IsComparisonOperator.ratio_ne_zero` | LowerBound.ComparisonOperators.OperatorHeight:153 | thm | 526 | 1 |  |  |  |  |  |
| `IsComparisonOperator` | LowerBound.ComparisonOperators.OperatorHeight:146 | inductive | 525 | 1 |  |  |  |  | A comparison operator for the lift from `W_j`: a family of operators `U_ϑ` on the forms on `V_j` through which the lifts `Θ_ϑ = D.goodLift ϑ j` at the twists `ϑ` are compared with the untwisted one. |
| `comparisonOp` | LowerBound.ComparisonOperators.OperatorHeight:175 | def | 511 | 55 |  |  |  |  | The operator `U_ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`. |

閉包が 500 未満の入力（91）：`Data`（45）、`CarrierIndex`（47）、`ChosenPlace`（54）、`E`（47）、`FirstFactorIndex`（59）、`FlatIndex`（47）、`GoodForm`（166）、`HasCoprimeModuliAndInverseRatioBounds.coprime`（91）、`LiftIndex`（47）、`MFoldTwist`（61）、`MFoldTwist.powTwist`（70）、`MFoldTwist.toTwist`（62）、`PadIndex`（48）、`PrincipalForm`（91）、`RowIndex`（55）、`SecondFactorIndex`（56）、`ShortRowBases`（55）、`ShortRowBases.IsShort`（56）、`TameChar`（54）、`TameChar.one`（60）、`TameChar.pow`（62）、`Twist`（57）、`Twist.toTameChar`（58）、`a`（48）、`b`（47）、`chosenGL`（68）、`chosenLevel`（56）、`chosenPlace`（55）、`comparisonDet`（490）、`descentPair`（257）、`directionAmount`（62）、`errorUnit`（54）、`exists_shortRowBases`（81）、`e₀`（79）、`f`（49）、`goodLift`（457）、`hasGap_paramW`（198）、`heckeValueProd`（291）、`instDecidableEqRowIndex`（56）、`instFiniteComplexSubtypeFormERowIndexOfHCParamWMemSubmodulePrincipalForm`（131）、`instFintypeRowIndex`（56）、`instNumberFieldE`（48）、`instOneMFoldTwist`（63）、`instOneTwist`（58）、`k`（48）、`liftCompression`（488）、`liftDeterminant`（491）、`liftDeterminantRatioLogError`（65）、`logB`（46）、`m`（46）、`mFoldTwist_one_pow`（72）、`mainPairInverseRatioLogError`（64）、`mainPairProjectionPairingLogBound`（84）、`paramW`（80）、`principalRep`（159）、`projectionDenominatorLogBudget`（58）、`r`（46）、`regularProjectionLogBound`（83）、`regularProjectionLogSumBound`（71）、`regularProjectionLogSumBound_le_projectionDenominatorLogBudget`（330）、`regularRatioLogBound`（50）、`signsW`（75）、`spaceW`（78）、`sum_regularProjectionLogBound_le`（95）、`t`（47）、`targetDim`（284）、`targetDim_eq_finrank_goodForm_spaceW`（411）、`towerExp`（46）、`x₁`（47）、`DescentPair.FormV`（14）、`DescentPair.columnCount`（4）、`DescentPair.detExp`（3）、`DescentPair.incl`（2）、`DescentPair.residueLevelChar`（9）、`DescentPair.toLevelPlaces`（2）、`HeightLe`（4）、`HeightLe.mono`（5）、`HeightLe.mul`（5）、`HeightLe.pow`（9）、`LevelPlaces.chosenModulusSq`（1）、`Parameters`（1）、`Parameters.instCMTypeE`（23）、`Parameters.instFieldE`（8）、`PrimePadicIso`（1）、`PrimePadicIso.iso`（3）、`PrimePadicIso.prime`（2）、`Rows.DividedSplitting.IsGlued`（21）、`Rows.GluingLattices`（270）、`Rows.exists_gluingLattices`（363）、`Rows.splittingV`（318）、`descentResidueLevel`（3）

目印：`Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`、`CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`、`sharpnessVacuumScale_spec`、`exists_isRegularFamily`

### 入力どうしの重なり（閉包の共通部分の New の宣言の数）

|  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 `isComparisonOperator_comparisonOp` | — | 1107 | 588 | 548 | 548 | 548 | 546 | 567 | 525 | 525 | 511 |
| 2 `heightLe_inv_heckeValueProd_div` | 1107 | — | 545 | 597 | 597 | 596 | 583 | 532 | 495 | 495 | 426 |
| 3 `heightLe_det_liftCompression_div` | 588 | 545 | — | 485 | 485 | 485 | 477 | 568 | 525 | 525 | 344 |
| 4 `hasDenominatorsLe` | 548 | 597 | 485 | — | 596 | 596 | 583 | 474 | 474 | 474 | 389 |
| 5 `toHasCoprimeModuliAndInverseRatioBounds` | 548 | 597 | 485 | 596 | — | 596 | 583 | 474 | 474 | 474 | 389 |
| 6 `HasPrimewiseTwistBounds` | 548 | 596 | 485 | 596 | 596 | — | 583 | 474 | 474 | 474 | 389 |
| 7 `clearsProjection` | 546 | 583 | 477 | 583 | 583 | 583 | — | 474 | 474 | 474 | 389 |
| 8 `comparisonDet_spec` | 567 | 532 | 568 | 474 | 474 | 474 | 474 | — | 525 | 525 | 344 |
| 9 `ratio_ne_zero` | 525 | 495 | 525 | 474 | 474 | 474 | 474 | 525 | — | 525 | 323 |
| 10 `IsComparisonOperator` | 525 | 495 | 525 | 474 | 474 | 474 | 474 | 525 | 525 | — | 323 |
| 11 `comparisonOp` | 511 | 426 | 344 | 389 | 389 | 389 | 389 | 344 | 323 | 323 | — |

