## grh-snapshot：exists_span_isAuxiliaryForm_eq_top の直接の入力

根 `exists_span_isAuxiliaryForm_eq_top`（LowerBound.Twist.LongForms:67）。根の閉包（New の中の辺）：New の宣言 2422。直接使う New の宣言 63、Lib・Mathlib の宣言 25。

| 入力 | 場所 | 種類 | 閉包（New） | この入力だけ | sqrt_weylNormSq_schurJet_le_ | exists_log_norm_map_norm_sq_ | sharpnessVacuumScale_spec | exists_isRegularFamily | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `span_short_lifts_eq_top` | LowerBound.AuxiliaryForms.SpanningForms:828 | thm | 2355 | 812 | ○ |  |  |  | Short forms with integral lifts span the forms of principal level, for the given period transfer factors. |
| `exists_firstPathPeriodTransfer` | LowerBound.AuxiliaryForms.SpanningForms:436 | thm | 1434 | 11 |  |  |  |  | The analytic period transfer provides the factors and the proportionality at the restriction point. |
| `IsFirstPathPeriodTransfer` | LowerBound.AuxiliaryForms.SpanningForms:430 | def | 784 | 314 |  |  |  |  | The proportionality at the fixed restriction point after the period transfer. |
| `normSqAt_goodProjTranslate_le` | ThetaLift.GoodProjectionLifts:212 | thm | 651 | 25 |  |  |  |  | Size of the good part, for the trivial twist, `σ ∈ Aut ℂ` and `s ∈ 𝖦`. |
| `IsAuxiliaryForm` | LowerBound.Twist.LongForms:51 | inductive・主張 | 578 | 2 |  |  |  |  | A target form `y` is auxiliary for the scalars `γ ϑ`, one for each `m`-fold twist `ϑ`, if its lifts `γ ϑ • D.Θ ϑ y` are integral at primes not dividing `ϑ.normQ` and every conjugate of its lift `D.Θ 1 y` has squared norm at most `exp B`. |
| `goodProjTranslate_mem_integralForm` | ThetaLift.GoodProjectionLifts:39 | thm | 571 | 1 |  |  |  |  | Passage to the good part keeps integrality. |
| `lowerChainAtLevel` | ThetaLift.RowChain:455 | def | 557 | 20 |  |  |  |  | The map ι_μ with its target restricted to the space of algebraic forms on Y_m with level J_m (`New.Data.lastLevel`) and the character `New.Data.lastLevelChar`. |

閉包が 500 未満の入力（56）：`Data`（45）、`ChosenPlace`（54）、`E`（47）、`HasAbsUpToNormPower`（64）、`HasAbsUpToNormPower.norm_div_eq`（72）、`HasAbsUpToSomeNormPower`（65）、`InitIndex`（51）、`IsRamifiedRatio.apply_one`（107）、`IsRamifiedRatio.nonneg`（85）、`MFoldTwist`（61）、`MFoldTwist.toTwist`（62）、`PrincipalForm`（91）、`RowIndex`（55）、`TameChar.normQ`（56）、`TameChar.one`（60）、`TargetForm`（280）、`Twist.toTameChar`（58）、`Y`（57）、`auxiliaryFormLogNormSqBound`（50）、`b`（47）、`chosenGL`（68）、`chosenPlace`（55）、`columnsY`（66）、`e₀`（79）、`goodProjTranslate`（278）、`instDecidableEqRowIndex`（56）、`instFintypeChosenPlace`（61）、`instFintypeRowIndex`（56）、`instIsCMFieldE`（50）、`instNumberFieldE`（48）、`instOneMFoldTwist`（63）、`isRamifiedRatio_turnRatio`（305）、`lastEntry`（58）、`lastLevelChar`（175）、`lastResidueLevel`（148）、`levelPlaces`（129）、`lowerChain`（469）、`m`（46）、`n`（50）、`paramW`（80）、`principalRep`（159）、`shape`（54）、`signsY`（82）、`spaceY`（263）、`t`（47）、`towerExp`（46）、`turnRatio`（207）、`x`（47）、`Parameters`（1）、`Parameters.instCMTypeE`（23）、`Parameters.instFieldE`（8）、`PrimePadicIso`（1）、`PrimePadicIso.place`（4）、`PrimePadicIso.prime`（2）、`decEqBlockIndex`（2）、`instFintypeBlockIndex`（2）

目印：`Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`、`CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`、`sharpnessVacuumScale_spec`、`exists_isRegularFamily`

### 入力どうしの重なり（閉包の共通部分の New の宣言の数）

|  | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 `span_short_lifts_eq_top` | — | 1423 | 784 | 613 | 564 | 557 | 557 |
| 2 `exists_firstPathPeriodTransfer` | 1423 | — | 784 | 497 | 469 | 462 | 462 |
| 3 `IsFirstPathPeriodTransfer` | 784 | 784 | — | 466 | 463 | 456 | 456 |
| 4 `normSqAt_goodProjTranslate_le` | 613 | 497 | 466 | — | 566 | 570 | 557 |
| 5 `IsAuxiliaryForm` | 564 | 469 | 463 | 566 | — | 563 | 557 |
| 6 `goodProjTranslate_mem_integralForm` | 557 | 462 | 456 | 570 | 563 | — | 557 |
| 7 `lowerChainAtLevel` | 557 | 462 | 456 | 557 | 557 | 557 | — |

