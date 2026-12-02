## grh-snapshot：integral_forms_long_of_signedIndexAtLe の直接の入力

根 `integral_forms_long_of_signedIndexAtLe`（LowerBound.TheoremC:52）。根の閉包（New の中の辺）：New の宣言 6194。直接使う New の宣言 82、Lib・Mathlib の宣言 20。

| 入力 | 場所 | 種類 | 閉包（New） | この入力だけ | sqrt_weylNormSq_schurJet_le_ | exists_log_norm_map_norm_sq_ | sharpnessVacuumScale_spec | exists_isRegularFamily | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `exists_isRegularFamily` | LowerBound.RegularFamily:25 | thm | 3529 | 1946 |  |  |  | ○ | At every prime and embedding, the members of the family satisfy the specified local allowances for inverse ratios, projections to all lifts and main-pair pairings. |
| `heightLe_liftDeterminant_ratio` | LowerBound.LiftDeterminantHeight:80 | thm | 2873 | 1161 | ○ | ○ | ○ |  | The cost of one lift: for a family of twists `ξ_ι = θ ι` as in `HasPrimewiseTwistBounds`, the ratio `Z_j (1) / Z_j (ξ_ι ^ j)` has height at most `d (liftDeterminantRatioLogError - k directionAmount)`. |
| `span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` | LowerBound.AuxiliaryFormSpanning:43 | thm | 2486 | 444 | ○ |  |  |  | The normalized first-path scalar is nonzero, is one at the trivial twist, and has the prescribed modulus. |
| `exists_firstPathPeriodTransfer` | LowerBound.AuxiliaryForms.SpanningForms:437 | thm | 1482 | 11 |  |  |  |  | The analytic period transfer provides the factors and the proportionality at the restriction point. |
| `heightLe_chainDeterminant_one_div` | LowerBound.ChainDeterminantHeight:46 | thm | 1463 | 96 |  |  |  |  | **The inverse ratio.** Let the family of `m`-fold twists `ξ_ι = θ ι`, one for each `ι : ℂ ≃ ℚ̄_p`, have small ratios, and suppose that for `1 ≤ j ≤ m` the family `D.liftDeterminant 1 j / D.liftDeterminant ξ_ι j` of quotients of Gram determi |
| `injective_lift_targetLattice` | LowerBound.ChainDeterminants.TargetLatticeVolume:28 | thm | 1206 | 1 |  |  |  |  | For every `m`-fold twist `ϑ`, the map `D.targetLattice.lift ϑ` is injective on the target forms `D.TargetForm`. |
| `IsFirstPathPeriodTransfer` | LowerBound.AuxiliaryForms.SpanningForms:431 | def | 789 | 221 |  |  |  |  | The proportionality at the fixed restriction point after the period transfer. |
| `normSqAt_targetLattice` | ThetaLift.LowerRow.TargetLattice:84 | thm | 620 | 1 |  |  |  |  | Let `y` be a target form, `σ ∈ Aut ℂ`, and `φ = Θ₁ y` the lift of `y` to an algebraic form on `Y_m` for the trivial twist, of level `K`. |
| `targetLattice` | ThetaLift.LowerRow.TargetLattice:45 | def・主張 | 609 | 4 |  |  |  |  | The target forms `D.TargetForm` as a twisted lattice. |
| `HasPrimewiseTwistBounds.toHasCoprimeModuliAndInverseRatioBounds` | LowerBound.RegularFamily.Statement:84 | thm | 597 | 1 |  |  |  |  |  |
| `HasPrimewiseTwistBounds` | LowerBound.RegularFamily.Statement:80 | inductive | 596 | 46 |  |  |  |  | A family satisfying the three local bounds: one for the inverse ratio, one for the projection to all lifts, and one for the pairings at the main pairs. |
| `IsAuxiliaryForm.normSqAt_lift_le` | LowerBound.AuxiliaryFormSpanning:34 | thm | 577 | 1 |  |  |  |  |  |
| `IsAuxiliaryForm.smul_lift_mem_integralForm` | LowerBound.AuxiliaryFormSpanning:30 | thm | 577 | 1 |  |  |  |  |  |
| `IsAuxiliaryForm` | LowerBound.AuxiliaryFormSpanning:24 | inductive | 576 | 1 |  |  |  |  | A target form `y` is auxiliary for the scalars `γ ϑ`, one for each `m`-fold twist `ϑ`, if its lifts `γ ϑ • D.Θ ϑ y` are integral at primes not dividing `ϑ.normQ` and every conjugate of its lift `D.Θ 1 y` has squared norm at most `exp B`. |
| `Θ` | ThetaLift.LowerRow.RowChainLift:28 | def | 569 | 69 |  |  |  |  | The map ι_ϑ (`New.Data.lowerChainAtLevel`) restricted to the target forms, that is to the good forms on Y₀. |

閉包が 500 未満の入力（67）：`Data`（45）、`ChosenPlace`（54）、`E`（47）、`HasAbsUpToNormPower`（65）、`HasAbsUpToSomeNormPower`（66）、`HasCoprimeModuliAndInverseRatioBounds.coprime`（91）、`HasCoprimeModuliAndInverseRatioBounds.heightLe_inv_rpow_mul_prod_turnRatio`（399）、`LiftIndex`（47）、`MFoldTwist`（61）、`MFoldTwist.toTwist`（62）、`PrincipalForm`（91）、`RowIndex`（55）、`TameChar.normQ`（56）、`TargetForm`（283）、`Twist.toTameChar`（58）、`Y`（57）、`auxiliaryFormLogNormSqBound`（50）、`auxiliaryScalarInverseNormSqHeightBound`（51）、`chainDeterminantRatioScalarLogBound`（51）、`chosenGL`（68）、`chosenLevel`（56）、`chosenPlace`（55）、`columnsY`（66）、`e₀`（79）、`firstPathScalarRatio`（64）、`hasGap_signsY_paramW`（195）、`instDecidableEqRowIndex`（56）、`instFiniteComplexSubtypeFormERowIndexOfHCParamWMemSubmodulePrincipalForm`（131）、`instFintypeRowIndex`（56）、`instNumberFieldE`（48）、`instOneMFoldTwist`（63）、`lastEntry`（58）、`lastLevelChar`（176）、`lastResidueLevel`（148）、`levelPlaces`（129）、`liftDeterminantRatioLogError`（65）、`m`（46）、`mainAmount`（66）、`mainPairProjectionPairingLogBound`（84）、`paramW`（80）、`principalRep`（159）、`regularProjectionLogBound`（83）、`regularRatioLogBound`（50）、`signsY`（82）、`spaceY`（266）、`t`（47）、`targetDim`（284）、`towerExp`（46）、`turnRatio`（210）、`x₁`（47）、`HeightLe`（4）、`HeightLe.mono`（5）、`HeightLe.pow`（9）、`Parameters`（1）、`Parameters.instCMTypeE`（23）、`Parameters.instFieldE`（8）、`PrimePadicIso`（1）、`PrimePadicIso.iso`（3）、`PrimePadicIso.place`（4）、`PrimePadicIso.prime`（2）、`TwistedLattice.CovolumeLe`（17）、`TwistedLattice.SignedIndexAtLe`（15）、`TwistedLattice.covolume_add_index_nonneg_of_signedIndexAtLe`（47）、`TwistedLattice.normSqAt`（17）、`TwistedLattice.volume`（12）、`decEqBlockIndex`（2）、`instFintypeBlockIndex`（2）

目印：`Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`、`CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`、`sharpnessVacuumScale_spec`、`exists_isRegularFamily`

### 入力どうしの重なり（閉包の共通部分の New の宣言の数）

|  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 `exists_isRegularFamily` | — | 1582 | 1177 | 879 | 942 | 812 | 490 | 448 | 448 | 596 | 596 | 422 | 422 | 422 | 417 |
| 2 `heightLe_liftDeterminant_ratio` | 1582 | — | 1276 | 936 | 1031 | 868 | 542 | 502 | 502 | 597 | 596 | 476 | 476 | 476 | 471 |
| 3 `span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` | 1177 | 1276 | — | 1471 | 1214 | 1191 | 789 | 602 | 602 | 476 | 476 | 576 | 576 | 576 | 569 |
| 4 `exists_firstPathPeriodTransfer` | 879 | 936 | 1471 | — | 930 | 926 | 789 | 494 | 494 | 451 | 451 | 474 | 474 | 474 | 472 |
| 5 `heightLe_chainDeterminant_one_div` | 942 | 1031 | 1214 | 930 | — | 1190 | 490 | 598 | 598 | 483 | 483 | 574 | 574 | 574 | 569 |
| 6 `injective_lift_targetLattice` | 812 | 868 | 1191 | 926 | 1190 | — | 486 | 613 | 609 | 404 | 404 | 575 | 575 | 575 | 569 |
| 7 `IsFirstPathPeriodTransfer` | 490 | 542 | 789 | 789 | 490 | 486 | — | 467 | 467 | 436 | 436 | 467 | 467 | 467 | 465 |
| 8 `normSqAt_targetLattice` | 448 | 502 | 602 | 494 | 598 | 613 | 467 | — | 609 | 384 | 384 | 575 | 575 | 575 | 569 |
| 9 `targetLattice` | 448 | 502 | 602 | 494 | 598 | 609 | 467 | 609 | — | 384 | 384 | 575 | 575 | 575 | 569 |
| 10 `toHasCoprimeModuliAndInverseRatioBounds` | 596 | 597 | 476 | 451 | 483 | 404 | 436 | 384 | 384 | — | 596 | 384 | 384 | 384 | 381 |
| 11 `HasPrimewiseTwistBounds` | 596 | 596 | 476 | 451 | 483 | 404 | 436 | 384 | 384 | 596 | — | 384 | 384 | 384 | 381 |
| 12 `normSqAt_lift_le` | 422 | 476 | 576 | 474 | 574 | 575 | 467 | 575 | 575 | 384 | 384 | — | 576 | 576 | 569 |
| 13 `smul_lift_mem_integralForm` | 422 | 476 | 576 | 474 | 574 | 575 | 467 | 575 | 575 | 384 | 384 | 576 | — | 576 | 569 |
| 14 `IsAuxiliaryForm` | 422 | 476 | 576 | 474 | 574 | 575 | 467 | 575 | 575 | 384 | 384 | 576 | 576 | — | 569 |
| 15 `Θ` | 417 | 471 | 569 | 472 | 569 | 569 | 465 | 569 | 569 | 381 | 381 | 569 | 569 | 569 | — |

