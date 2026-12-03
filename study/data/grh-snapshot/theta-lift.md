## grh-snapshot：テータ持ち上げの位置

中心（Lib）：`ThetaLift.Kernel`（AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs:122）、`ThetaLift.Kernel.lift`（AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs:180）、`ThetaLift.thetaKernel`（AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs:362）。
一般論：Lib のフォルダ `AutomorphicTheory.ThetaLift.Weil.CompactLift`（宣言 35、モジュール 2）。

- `ThetaLift.Kernel`：An abstract theta kernel with data in S.
- `ThetaLift.Kernel.lift`：The theta lift with datum Φ.
- `ThetaLift.thetaKernel`：The theta kernel of the definite pair `stdSpace E n`, `stdSpace E n'`, for characters `a`, `b` of weights `ea`, `eb` and a subgroup `K` of the finite points.

### 1. 中心を直接使う New の宣言：37（主張・型に出る 18、中身だけ 19）

| フォルダ | 主張・型に出る | 中身だけ |
|---|---:|---:|
| `ThetaLift.UpperRow` | 9 | 7 |
| `UpperBound.Divisibility` | 5 | 7 |
| `UpperBound.Seesaw` | 1 | 3 |
| `LowerBound.AuxiliaryForms` | 1 | 1 |
| `ThetaLift.PairLifts` | 1 | 1 |
| `UpperBound.SpanningSignatures` | 1 | 0 |

中心を使う New の定義（5。New の中で持ち上げを作る所）：

| 定義 | 場所 | docstring の最初の文 |
|---|---:|---:|
| `lastPathKernel` | LowerBound.AuxiliaryForms.LastPathData:675 | The theta kernel of the edge from `(z, j, m)` to `(z, j + 1, m)`, for the characters `gridChar` at the two ends and the level at `(z, j, m)`. |
| `LValueData.liftKernel` | ThetaLift.PairLifts.CharacterPairLift:129 | The theta kernel `ThetaLift.thetaKernel` between the standard spaces of ranks `1` and `card n`, for the weight and the characters of `X`, with derivatives scaled by `1`. |
| `chainOfTensor` | ThetaLift.UpperRow.ColumnLiftData:353 | The composite of the `ϱ + 1` double lifts of a form on `X_0`, as a linear map on the tensor of their data. |
| `liftKernel` | ThetaLift.UpperRow.ColumnLiftData:206 | The theta kernel of lift j + 1, for a character ϑ of U(1)(𝔸) of weight 0 with given tame part (`New.Data.TameChar`). |
| `liftAtN` | ThetaLift.UpperRow.LiftsAtLevelPrime:70 | The lift from `X_j` to `X_{j+1}` by `v` with the function `Ψ` at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, as a linear map in `Ψ`. |

### 2. 中心に依存する New の宣言（推移的）：241（New 全体 3735 の 6%）

| フォルダ（New） | 中心に依存 | フォルダの宣言 | 割合 |
|---|---:|---:|---:|
| `ThetaLift.PairLifts` | 66 | 168 | 39% |
| `ThetaLift.UpperRow` | 46 | 152 | 30% |
| `UpperBound.Divisibility` | 25 | 126 | 20% |
| `LowerBound.AuxiliaryForms` | 24 | 363 | 7% |
| `LowerBound.HeckeValues` | 23 | 69 | 33% |
| `LowerBound.RegularFamily` | 19 | 188 | 10% |
| `UpperBound.Seesaw` | 11 | 105 | 10% |
| `Main` | 5 | 5 | 100% |
| `UpperBound.Size` | 4 | 18 | 22% |
| `OneSidedBound` | 4 | 9 | 44% |
| `UpperBound.StandardSpanningComponents` | 3 | 8 | 38% |
| `UpperBound.ProjectedPoincareMinors` | 2 | 7 | 29% |
| `UpperBound.ProjectedPoincareIndex` | 1 | 3 | 33% |
| `MainInequality.MainInequality` | 1 | 1 | 100% |
| `UpperBound.SpanningSignatures` | 1 | 10 | 10% |
| `LowerBound.AuxiliaryFormSpanning` | 1 | 7 | 14% |
| `UpperBound.TheoremASpanning` | 1 | 1 | 100% |
| `LowerBound.TheoremC` | 1 | 7 | 14% |
| `UpperBound.ProjectedPoincare` | 1 | 5 | 20% |
| `UpperBound.ProjectedPoincareLocalBounds` | 1 | 4 | 25% |
| `UpperBound.ProjectedPoincareNorm` | 1 | 5 | 20% |

### 3. New の中の具体的な持ち上げ

| 持ち上げ | 宣言 | 場所 | 直接使う New | 推移的に依存する New | 依存する主な部品 |
|---|---:|---:|---:|---:|---:|
| 上界の鎖の核 | `liftKernel` | ThetaLift.UpperRow.ColumnLiftData:206 | 58 | 102 | 合成持ち上げの整除性、合成持ち上げの大きさ、A(a)、A(b)、主不等式 |
| 鎖 | `ThetaLift.chain` | AutomorphicTheory.ThetaLift.Chains.LiftChains:60 | 16 | 65 | 合成持ち上げの整除性、合成持ち上げの大きさ、A(a)、A(b)、下界 C、主不等式 |
| 核の積 | `ThetaLift.kernelProduct` | AutomorphicTheory.ThetaLift.Chains.LiftChains:197 | 4 | 43 | 合成持ち上げの整除性、合成持ち上げの大きさ、A(a)、A(b)、下界 C、主不等式 |
| 合成持ち上げ | `compositeLift` | ThetaLift.UpperRow.ColumnLiftData:360 | 11 | 27 | 合成持ち上げの整除性、合成持ち上げの大きさ、A(a)、A(b)、主不等式 |
| 下の鎖 | `lowerChain` | ThetaLift.LowerRow.RowChain:164 | 25 | 61 | A(a)、A(b)、下界 C、主不等式 |
| ② の階数 1 の核 | `LValueData.liftKernel` | ThetaLift.PairLifts.CharacterPairLift:129 | 2 | 114 | ② 大きさ＝L 値、下界 C、主不等式 |
| ② の持ち上げ | `LValueData.pairLift` | ThetaLift.PairLifts.CharacterPairLift:197 | 39 | 99 | ② 大きさ＝L 値、下界 C、主不等式 |
| 行列式の側の持ち上げ | `ThetaLift.DescentPair.thetaLift` | AutomorphicTheory.ThetaLift.DescentPair.ThetaLift:123 | 13 | 120 | ② 大きさ＝L 値、下界 C、主不等式 |

### 4. 証明の主な部品は中心と一般論に依存するか

| 部品 | 宣言 | 中心に依存 | 一般論の宣言の数（閉包の中） |
|---|---:|---:|---:|
| ⓪ 正規形（多変数） | `CyclotomicTower.Parameters.hasNormalForm_atRoot` | — | 0 |
| ① 大きさ | `CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` | — | 4 |
| ② 大きさ＝L 値 | `CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq` | ○ | 18 |
| ③ 標準データの jet | `CyclotomicTower.Parameters.norm_schurJet_jetSeries_le_of_charges` | — | 0 |
| ③ の勘定 | `CyclotomicTower.Parameters.norm_jet_minorProd_le_of_charges` | — | 0 |
| ③′ 持ち上げ一本 | `CyclotomicTower.Parameters.mem_raises_predictedDivisibility_factorialLoss` | ○ | 15 |
| ④ 鋭さ | `sharpnessVacuumScale_spec` | — | 0 |
| 合成持ち上げの整除性 | `localSourceModule_gauge` | ○ | 24 |
| 合成持ち上げの大きさ | `weylNormSq_compositeLift_le` | ○ | 21 |
| A(a) | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | ○ | 21 |
| A(b) | `targetIndexNorm_projectedPoincare_le` | ○ | 24 |
| B | `MatrixAlgebra.exists_few_translates_finrank_map_ge` | — | 0 |
| 下界 C | `integral_forms_long_of_targetIndexNorm_le` | ○ | 30 |
| 主不等式 | `star_inequality` | ○ | 34 |

### 5. jet の核の持ち上げが本物のテータ持ち上げを計算すること（`ThetaLift.isThetaLift_thetaKernel`、AutomorphicTheory.ThetaLift.Weil.CompactLift.DefiniteThetaLift:358）

Let `(κ, e)` go up from rank `n > 0` to rank `n' > 0` along `eb`, let `a o n` and `a o n'` be characters at the ranks `n` and `n'` of weights `ea` and `eb` (with residue-field characters `ψ o`, `ψ' o` at the finite places), let `c ≠ 0` and 

これに依存する New の宣言：19。フォルダ：`UpperBound.Seesaw`（8）、`Main`（5）、`OneSidedBound`（4）、`UpperBound.StandardSpanningComponents`（1）、`MainInequality.MainInequality`（1）

直接使う New の宣言：`exists_unfoldStage_eq_algFormCoeff_of_sourceFn`（UpperBound.Seesaw.UnfoldingStageEvaluation:306）

主な部品のうち依存するもの：主不等式

