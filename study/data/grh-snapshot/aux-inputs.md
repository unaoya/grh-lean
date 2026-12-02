## grh-snapshot：exists_span_isAuxiliaryForm_eq_top の直接の入力

根 `exists_span_isAuxiliaryForm_eq_top`（LowerBound.Twist.LongForms:64）。根の閉包（New の中の辺）：New の宣言 2413。直接使う New の宣言 77、Lib・Mathlib の宣言 26。

| 入力 | 場所 | 種類 | 閉包（New） | この入力だけ | sqrt_weylNormSq_schurJet_le_ | exists_log_norm_map_norm_sq_ | sharpnessVacuumScale_spec | exists_isRegularFamily | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `span_short_lifts_eq_top` | LowerBound.AuxiliaryForms.SpanningForms:844 | thm | 2345 | 813 | ○ |  |  |  | Short forms with integral lifts span the forms of principal level, for the given period transfer factors. |
| `exists_firstPathPeriodTransfer` | LowerBound.AuxiliaryForms.SpanningForms:452 | thm | 1422 | 11 |  |  |  |  | The analytic period transfer provides the factors and the proportionality at the restriction point. |
| `IsFirstPathPeriodTransfer` | LowerBound.AuxiliaryForms.SpanningForms:446 | def | 774 | 310 |  |  |  |  | The proportionality at the fixed restriction point after the period transfer. |
| `normSqAt_goodProjTranslate_le` | ThetaLift.GoodProjectionLifts:212 | thm | 645 | 25 |  |  |  |  | Size of the good part, for the trivial twist, `σ ∈ Aut ℂ` and `s ∈ 𝖦`. |
| `IsAuxiliaryForm` | LowerBound.Twist.LongForms:51 | inductive・主張 | 573 | 2 |  |  |  |  | A target form `y` is auxiliary for the scalars `γ ϑ`, one for each `m`-fold twist `ϑ`, if its lifts `γ ϑ • D.Θ ϑ y` are integral at primes not dividing `ϑ.normQ` and every conjugate of its lift `D.Θ 1 y` has squared norm at most `exp (2 x₁² |
| `goodProjTranslate_mem_integralForm` | ThetaLift.GoodProjectionLifts:39 | thm | 566 | 1 |  |  |  |  | Passage to the good part keeps integrality. |
| `lowerChainAtLevel` | ThetaLift.RowChain:455 | def | 552 | 20 |  |  |  |  | The map ι_μ with its target restricted to the space of algebraic forms on Y_m with level J_m (`New.Data.lastLevel`) and the character `New.Data.lastLevelChar`. |

閉包が 500 未満の入力（70）：`Data`（45）、`ChosenPlace`（54）、`E`（47）、`HasAbsUpToNormPower`（64）、`HasAbsUpToNormPower.normDivExponent_spec`（74）、`InitIndex`（51）、`IsRamifiedRatio.apply_one`（107）、`IsRamifiedRatio.nonneg`（85）、`MFoldTwist`（61）、`MFoldTwist.toTwist`（62）、`PrincipalForm`（122）、`RowIndex`（55）、`TameChar.normQ`（56）、`TameChar.one`（60）、`TargetForm`（305）、`Twist.toTameChar`（58）、`Y`（57）、`b`（47）、`chosenGL`（68）、`chosenPlace`（55）、`columnsY`（66）、`e₀`（79）、`goodProjTranslate`（303）、`hasLogBound_add`（52）、`hasLogBound_mul`（52）、`instDecidableEqRowIndex`（56）、`instFintypeChosenPlace`（61）、`instFintypeRowIndex`（56）、`instHasLogBoundExp`（47）、`instHasLogBoundHPowRealNatHMulCast`（52）、`instHasLogBoundOfNatRealIteEqBoolTrue`（53）、`instIsCMFieldE`（50）、`instNumberFieldE`（48）、`instOneMFoldTwist`（63）、`isRamifiedRatio_turnRatio`（303）、`lastEntry`（58）、`lastLevelChar`（175）、`lastResidueLevel`（148）、`le_constantBound`（16）、`le_of_hasLogBound`（53）、`levelPlaces`（129）、`logB`（46）、`logX`（46）、`logX₁`（46）、`lowerChain`（469）、`m`（46）、`n`（50）、`normDivExponent`（67）、`paramW`（111）、`principalRep`（190）、`scale_inequalities`（54）、`shape`（54）、`signsY`（113）、`spaceY`（288）、`t`（47）、`towerExp`（46）、`turnRatio`（207）、`x`（47）、`x₁`（47）、`Parameters`（1）、`Parameters.constantBound`（12）、`Parameters.d`（2）、`Parameters.instCMTypeE`（23）、`Parameters.instFieldE`（8）、`Parameters.q₀`（2）、`PrimePadicIso`（1）、`PrimePadicIso.place`（4）、`PrimePadicIso.prime`（2）、`decEqBlockIndex`（2）、`instFintypeBlockIndex`（2）

目印：`Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`、`CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`、`sharpnessVacuumScale_spec`、`exists_isRegularFamily`

### 入力どうしの重なり（閉包の共通部分の New の宣言の数）

|  | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 `span_short_lifts_eq_top` | — | 1411 | 774 | 607 | 559 | 552 | 552 |
| 2 `exists_firstPathPeriodTransfer` | 1411 | — | 774 | 490 | 462 | 455 | 455 |
| 3 `IsFirstPathPeriodTransfer` | 774 | 774 | — | 460 | 457 | 450 | 450 |
| 4 `normSqAt_goodProjTranslate_le` | 607 | 490 | 460 | — | 561 | 565 | 552 |
| 5 `IsAuxiliaryForm` | 559 | 462 | 457 | 561 | — | 558 | 552 |
| 6 `goodProjTranslate_mem_integralForm` | 552 | 455 | 450 | 565 | 558 | — | 552 |
| 7 `lowerChainAtLevel` | 552 | 455 | 450 | 552 | 552 | 552 | — |

