## grh-snapshot：テータ持ち上げの位置

中心（Lib）：`Kernel`（Lib.Weil.CompactLift.ThetaKernelDefs:114）、`Kernel.lift`（Lib.Weil.CompactLift.ThetaKernelDefs:172）、`thetaKernel`（Lib.Weil.CompactLift.ThetaKernelDefs:354）。
一般論：Lib のフォルダ `Lib.Weil.CompactLift`（宣言 35、モジュール 2）。

- `Kernel`：An abstract theta kernel with data in S.
- `Kernel.lift`：The theta lift with datum Φ.
- `thetaKernel`：The theta kernel of the definite pair `stdSpace E n`, `stdSpace E n'`, for characters `a`, `b` of weights `ea`, `eb` and a subgroup `K` of the finite points.

### 1. 中心を直接使う New の宣言：54（主張・型に出る 38、中身だけ 16）

| フォルダ | 主張・型に出る | 中身だけ |
|---|---:|---:|
| `ThetaLift.Chain` | 12 | 4 |
| `ThetaLift.LiftChains` | 14 | 0 |
| `UpperBound.Divisibility` | 2 | 4 |
| `UpperBound.Seesaw` | 1 | 3 |
| `JetEstimates.Kernels` | 4 | 0 |
| `ThetaLift.RamifiedLiftVanishing` | 2 | 1 |
| `ThetaLift.ColumnLiftData` | 1 | 1 |
| `LowerBound.AuxiliaryForms` | 1 | 1 |
| `JetEstimates.AlgebraicPartIntegrality` | 0 | 1 |
| `ThetaLift.ChainDatumExpansion` | 0 | 1 |
| `ThetaLift.HeckeValues` | 1 | 0 |

中心を使う New の定義（13。New の中で持ち上げを作る所）：

| 定義 | 場所 | docstring の最初の文 |
|---|---:|---:|
| `lastPathKernel` | LowerBound.AuxiliaryForms.LastPath:705 | The theta kernel of the edge from `(z, j, m)` to `(z, j + 1, m)`, for the characters `gridChar` at the two ends and the level at `(z, j, m)`. |
| `Kernel.conjGrowth` | ThetaLift.Chain.KernelConjugateGrowth:23 | Data whose jet maps after all Weil translates multiply the conjugated Gram norm by at most `c`. |
| `Kernel.raises` | ThetaLift.Chain.KernelGauge:30 | The data `Φ` whose kernel multiplies the `p`-adic gauge by at most `c`: for all `g`, `h` and `ξ`, the gauge at `h * d'` of `jetMap (ω (g, h) Φ) ξ` is at most `max c 0` times the gauge at `g * d` of `ξ`. |
| `liftAtN` | ThetaLift.Chain.LiftsAtLevelPrime:67 | The lift from `X_j` to `X_{j+1}` by `v` with the function `Ψ` at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, as a linear map in `Ψ`. |
| `chainOfTensor` | ThetaLift.ColumnLiftData:644 | The chain of double lifts of a form on `X_0`, as a linear function of the tensor of data. |
| `liftKernel` | ThetaLift.ColumnLiftData:495 | The theta kernel of lift j + 1, for a character ϑ of U(1)(𝔸) of weight 0 with given tame part (`New.Data.TameChar`). |
| `LValueData.liftKernel` | ThetaLift.HeckeValues.CriticalCharacterPairLift:181 | The theta kernel `New.thetaKernel` between the standard spaces of ranks `1` and `card n`, for the weight and the characters of `X`, with derivatives scaled by `1`. |
| `IsJointlyInvariant` | ThetaLift.LiftChains:162 | Joint invariance: the tensor ∑_{x∈s} L_x ⊗ Φ_{x,m−1} ⊗ ⋯ ⊗ Φ_{x,0} is unchanged by the joint action of every tuple a with a_j ∈ K_j and a_j = 1 for j ≥ m, as tested against all linear maps β from S_{m−1} ⊗ ⋯ ⊗ S_0 to the Weyl module `WeylIn |
| `chain` | ThetaLift.LiftChains:55 | The chain of j theta lifts with data Φ_0, …, Φ_{j−1}. |
| `doubleLiftChain` | ThetaLift.LiftChains:136 | The chain of p pairs of theta lifts, the i-th pair with datum Φ_i in S_{2i} ⊗ S_{2i+1}: a linear map from forms of stage 0 to forms of stage 2p. |
| `kernelProduct` | ThetaLift.LiftChains:181 | The product of the first `m` kernels, applied to the value of `φ` at `g 0`. |
| `tensorChainEvaluation` | ThetaLift.LiftChains:149 | Fix `φ` and `g`. |
| `twoKernelAction` | ThetaLift.LiftChains:142 | For a_j in `Gf E (n j)`, the operator ω(a_{2i}, a_{2i+1}) ⊗ ω(a_{2i+1}, a_{2i+2}) on the space S_{2i} ⊗ S_{2i+1}. |

### 2. 中心に依存する New の宣言（推移的）：247（New 全体 11442 の 2%）

| フォルダ（New） | 中心に依存 | フォルダの宣言 | 割合 |
|---|---:|---:|---:|
| `ThetaLift.HeckeValues` | 35 | 117 | 30% |
| `ThetaLift.Chain` | 25 | 44 | 57% |
| `LowerBound.AuxiliaryForms` | 23 | 353 | 7% |
| `UpperBound.Divisibility` | 16 | 26 | 62% |
| `ThetaLift.ColumnLiftData` | 16 | 55 | 29% |
| `LowerBound.HeckeValues` | 14 | 41 | 34% |
| `ThetaLift.LiftChains` | 14 | 18 | 78% |
| `GoodTwists.Statement` | 11 | 18 | 61% |
| `UpperBound.Seesaw` | 11 | 88 | 12% |
| `ThetaLift.PairLifts` | 10 | 16 | 62% |
| `GoodTwists.Selmer` | 7 | 528 | 1% |
| `ThetaLift.ChainDatumExpansion` | 7 | 29 | 24% |
| `JetEstimates.Kernels` | 6 | 28 | 21% |
| `JetEstimates.AlgebraicPartIntegrality` | 6 | 6 | 100% |
| `UpperBound.Size` | 6 | 19 | 32% |
| `Main` | 5 | 5 | 100% |
| `UpperBound.ProjectedPoincareIndex` | 5 | 7 | 71% |
| `UpperBound.ProjectedPoincare` | 5 | 5 | 100% |
| `GoodTwists.FitTwistsExist` | 4 | 22 | 18% |
| `ThetaLift.RamifiedLiftVanishing` | 4 | 5 | 80% |
| `OneSidedBound` | 4 | 9 | 44% |
| `LowerBound.Twist` | 2 | 13 | 15% |
| `JetEstimates.HeckeValues` | 2 | 4 | 50% |
| `JetEstimates.Divisibility` | 2 | 91 | 2% |
| `UpperBound.ProjectedPoincareNorm` | 2 | 6 | 33% |
| `MainInequality` | 1 | 1 | 100% |
| `UpperBound.TheoremASpanning` | 1 | 1 | 100% |
| `LowerBound.ComparisonHeights` | 1 | 41 | 2% |
| `LowerBound.TwistRatios` | 1 | 1 | 100% |
| `GoodTwists.GaloisRepresentations` | 1 | 191 | 1% |

### 3. New の中の具体的な持ち上げ

| 持ち上げ | 宣言 | 場所 | 直接使う New | 推移的に依存する New | 依存する主な部品 |
|---|---:|---:|---:|---:|---:|
| 上界の鎖の核 | `liftKernel` | ThetaLift.ColumnLiftData:495 | 54 | 105 | 合成持ち上げの整除性、合成持ち上げの大きさ、A(a)、A(b)、主不等式 |
| 鎖 | `chain` | ThetaLift.LiftChains:55 | 16 | 66 | 合成持ち上げの整除性、合成持ち上げの大きさ、A(a)、A(b)、下界 C、主不等式 |
| 核の積 | `kernelProduct` | ThetaLift.LiftChains:181 | 7 | 45 | 合成持ち上げの整除性、合成持ち上げの大きさ、A(a)、A(b)、下界 C、主不等式 |
| 合成持ち上げ | `compositeLift` | ThetaLift.ColumnLiftData:649 | 15 | 31 | 合成持ち上げの整除性、合成持ち上げの大きさ、A(a)、A(b)、主不等式 |
| 下の鎖 | `lowerChain` | ThetaLift.RowChain:227 | 23 | 62 | A(a)、A(b)、下界 C、主不等式 |
| ② の階数 1 の核 | `LValueData.liftKernel` | ThetaLift.HeckeValues.CriticalCharacterPairLift:181 | 2 | 100 | ② 大きさ＝L 値、下界 C、主不等式 |
| ② の持ち上げ | `LValueData.pairLift` | ThetaLift.HeckeValues.CriticalCharacterPairLift:237 | 31 | 88 | ② 大きさ＝L 値、下界 C、主不等式 |
| 行列式の側の持ち上げ | `DescentPair.thetaLift` | ThetaLift.Norms.AdjointThetaLift:207 | 20 | 130 | ② 大きさ＝L 値、下界 C、主不等式 |

### 4. 証明の主な部品は中心と一般論に依存するか

| 部品 | 宣言 | 中心に依存 | 一般論の宣言の数（閉包の中） |
|---|---:|---:|---:|
| ⓪ 正規形（多変数） | `hasNormalForm_atRoot` | — | 0 |
| ① 大きさ | `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` | — | 4 |
| ② 大きさ＝L 値 | `CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize` | ○ | 18 |
| ③ 標準データの jet | `norm_schurJet_jetSeries_le_of_charges` | — | 0 |
| ③ の勘定 | `norm_jet_minorProd_le_of_charges` | — | 0 |
| ③′ 持ち上げ一本 | `mem_raises_predictedDivisibility` | ○ | 15 |
| ④ 鋭さ | `sharpnessVacuumScale_spec` | — | 0 |
| 定理「衝突だけが失う」 | `le_divisibilityBound` | — | 0 |
| 合成持ち上げの整除性 | `localSourceModule_spec` | ○ | 24 |
| 合成持ち上げの大きさ | `weylNormSq_compositeLift_le` | ○ | 21 |
| A(a) | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | ○ | 30 |
| A(b) | `signedIndexAtLe_projectedPoincare` | ○ | 33 |
| B | `exists_le_finrank_iSup_map_goodPoincare` | — | 1 |
| 下界 C | `integral_forms_long_of_signedIndexAtLe` | ○ | 30 |
| 主不等式 | `star_inequality` | ○ | 34 |

### 5. jet の核の持ち上げが本物のテータ持ち上げを計算すること（`isThetaLift_thetaKernel`、Lib.Weil.CompactLift.DefiniteThetaLift:354）

Let `(κ, e)` go up from rank `n > 0` to rank `n' > 0` along `eb`, let `a o n` and `a o n'` be characters at the ranks `n` and `n'` of weights `ea` and `eb` (with residue-field characters `ψ o`, `ψ' o` at the finite places), let `c ≠ 0` and 

これに依存する New の宣言：31。フォルダ：`UpperBound.Seesaw`（9）、`UpperBound.ProjectedPoincare`（5）、`Main`（5）、`OneSidedBound`（4）、`UpperBound.ProjectedPoincareIndex`（4）、`UpperBound.ProjectedPoincareNorm`（2）、`UpperBound.TheoremASpanning`（1）、`MainInequality`（1）

直接使う New の宣言：`exists_unfoldStage_eq_algFormCoeff_of_sourceFn`（UpperBound.Seesaw.UnfoldingStages:307）

主な部品のうち依存するもの：A(a)、A(b)、主不等式

