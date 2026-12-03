## grh-snapshot：norm_padic_normalizedLiftVolumeReciprocal_le の直接の入力

根 `norm_padic_normalizedLiftVolumeReciprocal_le`（LowerBound.SingleLiftVolumeReciprocal:129）。根の閉包（New の中の辺）：New の宣言 708。直接使う New の宣言 45、Lib・Mathlib の宣言 12。

| 入力 | 場所 | 種類 | 閉包（New） | この入力だけ | sqrt_weylNormSq_schurJet_le_ | log_norm_map_norm_sq_normali | sharpnessVacuumScale_spec | exists_isRegularFamily | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `normalizedLiftVolumeReciprocal` | LowerBound.SingleLiftVolumeReciprocal:67 | def・主張 | 606 | 1 |  |  |  |  | The normalized reciprocal of a single lift is `(liftCompression U ϑ).det * normalizedHeckeValueReciprocal j G ϑ ^ D.targetDim`. |
| `IsComparisonOperator.norm_padic_det_liftCompression_le` | LowerBound.ComparisonOperators.OperatorHeight:681 | thm | 598 | 48 |  |  |  |  | Let `ϑ` be a twist, ramified at a finite set `Q` of places with product of norms `ϑ.normQ`, and `ι` an isomorphism of `ℂ` with `ℚ̄_p` for a prime `p` that does not divide `ϑ.normQ`. |
| `IsComparisonOperator` | LowerBound.ComparisonOperators.OperatorHeight:149 | inductive・主張 | 546 | 4 |  |  |  |  | A comparison operator for the lift from `W_j`: a family of operators `U_ϑ` on the forms on `V_j` through which the lifts `Θ_ϑ = D.goodLift ϑ j` at the twists `ϑ` are compared with the untwisted one. |
| `liftCompression` | LowerBound.ComparisonOperators.OperatorHeight:635 | def | 509 | 1 |  |  |  |  | For operators `U_ϑ` on the forms on `V_j`, the operator `pr U_ϑ` on the lifts (the range of `D.goodLift ϑ j`), with `pr` the orthogonal projection to them. |

閉包が 500 未満の入力（41）：`Data`（45）、`ClearsProjection`（489）、`CriticalPair.ratio`（69）、`E`（47）、`GoodForm`（166）、`LiftIndex`（47）、`PrincipalForm`（94）、`RowIndex`（55）、`TameChar.normQ`（56）、`Twist`（57）、`Twist.toTameChar`（58）、`descentPair`（260）、`exchangePairAtPoint`（292）、`goodLift`（472）、`heckeMainIndices`（50）、`heckeRatioSign`（293）、`instDecidableEqRowIndex`（56）、`instFintypeRowIndex`（56）、`k`（48）、`lowerExchangeRatioIndices`（48）、`m`（46）、`norm_padic_normalizedHeckeValueReciprocal_le`（310）、`normalizedHeckeValueReciprocal`（307）、`paramW`（83）、`r`（46）、`signsW`（78）、`spaceW`（81）、`t`（47）、`targetDim`（288）、`targetDim_eq_finrank_goodForm_spaceW`（430）、`towerExp`（46）、`DescentPair.FormV`（14）、`DescentPair.columnCount`（4）、`DescentPair.detExp`（3）、`DescentPair.incl`（2）、`DescentPair.residueLevelChar`（9）、`DescentPair.toLevelPlaces`（2）、`Parameters`（1）、`Parameters.instCMTypeE`（23）、`Parameters.instFieldE`（8）、`descentResidueLevel`（3）

目印：`Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`、`CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq`、`sharpnessVacuumScale_spec`、`exists_isRegularFamily`

### 入力どうしの重なり（閉包の共通部分の New の宣言の数）

|  | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|
| 1 `normalizedLiftVolumeReciprocal` | — | 530 | 529 | 509 |
| 2 `norm_padic_det_liftCompression_le` | 530 | — | 546 | 509 |
| 3 `IsComparisonOperator` | 529 | 546 | — | 508 |
| 4 `liftCompression` | 509 | 509 | 508 | — |

