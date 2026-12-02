## grh-snapshot：span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer の直接の入力

根 `span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer`（LowerBound.AuxiliaryFormSpanning:43）。根の閉包（New の中の辺）：New の宣言 2476。直接使う New の宣言 62、Lib・Mathlib の宣言 25。

| 入力 | 場所 | 種類 | 閉包（New） | この入力だけ | sqrt_weylNormSq_schurJet_le_ | exists_log_norm_map_norm_sq_ | sharpnessVacuumScale_spec | exists_isRegularFamily | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `span_short_lifts_eq_top` | LowerBound.AuxiliaryForms.SpanningForms:829 | thm | 2419 | 1445 | ○ |  |  |  | Short forms with integral lifts span the forms of principal level, for the given period transfer factors. |
| `IsFirstPathPeriodTransfer` | LowerBound.AuxiliaryForms.SpanningForms:431 | def・主張 | 791 | 317 |  |  |  |  | The proportionality at the fixed restriction point after the period transfer. |
| `normSqAt_goodProjTranslate_le` | ThetaLift.GoodProjectionLifts:212 | thm | 655 | 25 |  |  |  |  | Size of the good part, for the trivial twist, `σ ∈ Aut ℂ` and `s ∈ 𝖦`. |
| `IsAuxiliaryForm` | LowerBound.AuxiliaryFormSpanning:24 | inductive・主張 | 581 | 2 |  |  |  |  | A target form `y` is auxiliary for the scalars `γ ϑ`, one for each `m`-fold twist `ϑ`, if its lifts `γ ϑ • D.Θ ϑ y` are integral at primes not dividing `ϑ.normQ` and every conjugate of its lift `D.Θ 1 y` has squared norm at most `exp B`. |
| `goodProjTranslate_mem_integralForm` | ThetaLift.GoodProjectionLifts:39 | thm | 574 | 1 |  |  |  |  | Passage to the good part keeps integrality. |
| `lowerChainAtLevel` | ThetaLift.RowChain:455 | def | 560 | 25 |  |  |  |  | The map ι_μ with its target restricted to the space of algebraic forms on Y_m with level J_m (`New.Data.lastLevel`) and the character `New.Data.lastLevelChar`. |

閉包が 500 未満の入力（56）：`Data`（45）、`ChosenPlace`（54）、`E`（47）、`HasAbsUpToNormPower`（65）、`HasAbsUpToNormPower.norm_div_eq`（74）、`InitIndex`（51）、`IsRamifiedRatio.apply_one`（108）、`IsRamifiedRatio.nonneg`（85）、`MFoldTwist`（61）、`MFoldTwist.toTwist`（62）、`PrincipalForm`（91）、`RowIndex`（55）、`TameChar.normQ`（56）、`TameChar.one`（60）、`TargetForm`（283）、`Twist.toTameChar`（58）、`Y`（57）、`auxiliaryFormLogNormSqBound`（50）、`b`（47）、`chosenGL`（68）、`chosenPlace`（55）、`columnsY`（66）、`e₀`（79）、`firstPathScalarRatio`（64）、`goodProjTranslate`（281）、`instDecidableEqRowIndex`（56）、`instFintypeChosenPlace`（61）、`instFintypeRowIndex`（56）、`instIsCMFieldE`（50）、`instNumberFieldE`（48）、`instOneMFoldTwist`（63）、`isRamifiedRatio_turnRatio`（309）、`lastEntry`（58）、`lastLevelChar`（176）、`lastResidueLevel`（148）、`levelPlaces`（129）、`lowerChain`（472）、`m`（46）、`n`（50）、`paramW`（80）、`principalRep`（159）、`shape`（54）、`signsY`（82）、`spaceY`（266）、`t`（47）、`towerExp`（46）、`turnRatio`（210）、`x`（47）、`Parameters`（1）、`Parameters.instCMTypeE`（23）、`Parameters.instFieldE`（8）、`PrimePadicIso`（1）、`PrimePadicIso.place`（4）、`PrimePadicIso.prime`（2）、`decEqBlockIndex`（2）、`instFintypeBlockIndex`（2）

目印：`Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`、`CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`、`sharpnessVacuumScale_spec`、`exists_isRegularFamily`

### 入力どうしの重なり（閉包の共通部分の New の宣言の数）

|  | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| 1 `span_short_lifts_eq_top` | — | 791 | 617 | 567 | 560 | 560 |
| 2 `IsFirstPathPeriodTransfer` | 791 | — | 470 | 467 | 460 | 460 |
| 3 `normSqAt_goodProjTranslate_le` | 617 | 470 | — | 569 | 573 | 560 |
| 4 `IsAuxiliaryForm` | 567 | 467 | 569 | — | 566 | 560 |
| 5 `goodProjTranslate_mem_integralForm` | 560 | 460 | 573 | 566 | — | 560 |
| 6 `lowerChainAtLevel` | 560 | 460 | 560 | 560 | 560 | — |

