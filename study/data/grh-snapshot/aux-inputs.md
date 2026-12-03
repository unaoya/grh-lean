## grh-snapshot：span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer の直接の入力

根 `span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer`（LowerBound.AuxiliaryFormSpanning:45）。根の閉包（New の中の辺）：New の宣言 2173。直接使う New の宣言 59、Lib・Mathlib の宣言 28。

| 入力 | 場所 | 種類 | 閉包（New） | この入力だけ | sqrt_weylNormSq_schurJet_le_ | log_norm_map_norm_sq_normali | sharpnessVacuumScale_spec | exists_isRegularFamily | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `span_short_lifts_eq_top` | LowerBound.AuxiliaryForms.SpanningForms:168 | thm | 2122 | 1116 | ○ |  |  |  | Short forms with integral lifts span the forms of principal level, for the given period transfer factors. |
| `IsFirstPathPeriodTransfer` | LowerBound.AuxiliaryForms.LowerChainPairings:43 | def・主張 | 810 | 319 |  |  |  |  | The proportionality at the fixed restriction point after the period transfer. |
| `normSqAt_goodProjTranslate_le` | ThetaLift.LowerRow.GoodProjectionLifts:259 | thm | 683 | 25 |  |  |  |  | Size of the good part, for the trivial twist, `σ ∈ Aut ℂ` and `s ∈ 𝖦`. |
| `IsAuxiliaryForm` | LowerBound.AuxiliaryFormSpanning:26 | inductive・主張 | 602 | 2 |  |  |  |  | A target form `y` is auxiliary for the scalars `γ ϑ`, one for each `m`-fold twist `ϑ`, if its lifts `γ ϑ • D.Θ ϑ y` are integral at primes not dividing `ϑ.normQ` and every conjugate of its lift `D.Θ 1 y` has squared norm at most `exp B`. |
| `goodProjTranslate_mem_integralForm` | ThetaLift.LowerRow.GoodProjectionLifts:42 | thm | 600 | 1 |  |  |  |  | If `c • lowerChainAtLevel ϑ z` is integral at `j`, so is `c • lowerChainAtLevel ϑ` applied to the underlying form of `D.goodProjTranslate s z`. |
| `lowerChainAtLevel` | ThetaLift.LowerRow.RowChain:361 | def | 588 | 25 |  |  |  |  | The map ι_μ with its target restricted to the space of algebraic forms on Y_m with level J_m (`New.Data.lastLevel`) and the character `New.Data.lastLevelChar`. |

閉包が 500 未満の入力（53）：`Data`（45）、`ChosenPlace`（54）、`E`（47）、`HasAbsUpToNormPower`（65）、`HasAbsUpToNormPower.norm_div_eq`（74）、`InitIndex`（51）、`IsRamifiedRatio.apply_one`（108）、`IsRamifiedRatio.nonneg`（85）、`MFoldTwist`（61）、`MFoldTwist.toTwist`（62）、`PrincipalForm`（94）、`RowIndex`（55）、`TameChar.normQ`（56）、`TameChar.one`（60）、`TargetForm`（287）、`Twist.toTameChar`（58）、`Y`（57）、`auxiliaryFormLogNormSqBound`（50）、`b`（47）、`chosenGL`（68）、`chosenPlace`（55）、`columnsY`（67）、`e₀`（76）、`firstPathScalarRatio`（64）、`goodProjTranslate`（285）、`instDecidableEqRowIndex`（56）、`instFintypeChosenPlace`（61）、`instFintypeRowIndex`（56）、`instIsCMFieldE`（50）、`instNumberFieldE`（48）、`instOneMFoldTwist`（63）、`isRamifiedRatio_turnRatio`（309）、`lastEntry`（58）、`lastLevelChar`（180）、`lastResidueLevel`（149）、`levelPlaces`（129）、`lowerChain`（496）、`m`（46）、`n`（50）、`paramW`（83）、`principalRep`（162）、`shape`（54）、`signsY`（88）、`spaceY`（273）、`t`（47）、`towerExp`（46）、`turnRatio`（210）、`x`（47）、`Parameters`（1）、`Parameters.instCMTypeE`（23）、`Parameters.instFieldE`（8）、`decEqBlockIndex`（2）、`instFintypeBlockIndex`（2）

目印：`Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`、`CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq`、`sharpnessVacuumScale_spec`、`exists_isRegularFamily`

### 入力どうしの重なり（閉包の共通部分の New の宣言の数）

|  | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| 1 `span_short_lifts_eq_top` | — | 810 | 647 | 595 | 588 | 588 |
| 2 `IsFirstPathPeriodTransfer` | 810 | — | 487 | 484 | 477 | 477 |
| 3 `normSqAt_goodProjTranslate_le` | 647 | 487 | — | 594 | 599 | 588 |
| 4 `IsAuxiliaryForm` | 595 | 484 | 594 | — | 591 | 588 |
| 5 `goodProjTranslate_mem_integralForm` | 588 | 477 | 599 | 591 | — | 588 |
| 6 `lowerChainAtLevel` | 588 | 477 | 588 | 588 | 588 | — |

