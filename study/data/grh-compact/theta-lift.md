## grh-compact：テータ持ち上げの位置

中心（Lib）：`Kernel`（Lib.Weil.CompactLift.BranchingPeriod:45）、`Kernel.lift`（Lib.Weil.CompactLift.BranchingPeriod:71）、`thetaKernel`（Lib.Weil.CompactLift.BranchingPeriod:131）。
一般論：Lib のフォルダ `Lib.Weil.CompactLift`（宣言 35、モジュール 2）。

- `Kernel`：An abstract theta kernel: a smooth representation ω of G × G' on data S and a linear map from S to Hom(V, V') equivariant for the rational points Γ × Γ'.
- `Kernel.lift`：The theta lift with datum Φ: φ goes to the smooth form h ↦ ∫ jetMatrix(ω(g,h)Φ)(φ(g)) dg over Γ\G, Γ the rational points, with vol K = 1.
- `thetaKernel`：The theta kernel of the definite pair I_n, I_{n′}: finite data 𝒲_f with action `pairWeilFinite`, each f giving the matrix of jets of T_c f along S_κ.

### 1. 中心を直接使う New の宣言：28（主張・型に出る 18、中身だけ 10）

| フォルダ | 主張・型に出る | 中身だけ |
|---|---:|---:|
| `Seesaw.NamesAtSplitLevel` | 8 | 0 |
| `Curve.ConjugatesOfJets` | 5 | 0 |
| `Columns.LocalStatement` | 1 | 3 |
| `Seesaw.UnfoldingStages` | 0 | 2 |
| `Exchange.TriangleLevelExponent` | 0 | 1 |
| `Columns.TwistedHeckeType` | 0 | 1 |
| `Exchange.GridMove` | 1 | 0 |
| `Seesaw.GoodDatumExists` | 1 | 0 |
| `Exchange.CrudeRows` | 0 | 1 |
| `Exchange.GridFirstColumns` | 0 | 1 |
| `Exchange.CrudeModularData` | 1 | 0 |
| `Seesaw.SeesawTheorem` | 0 | 1 |
| `Exchange.AlgebraicPartDefs` | 1 | 0 |

中心を使う New の定義（8。New の中で持ち上げを作る所）：

| 定義 | 場所 | docstring の最初の文 |
|---|---:|---:|
| `Kernel.raises` | Curve.ConjugatesOfJets:98 | The additive monoid of data Φ such that, for all g, h, ξ, the gauge of ker(ω(g,h)Φ)ξ at hd' is at most max(c,0) times the gauge of ξ at gd. |
| `LValueData.liftKernel` | Exchange.AlgebraicPartDefs:126 | The theta kernel `thetaKernel` from I_1 to I_n for the weight and characters of the auxiliary pair of X, with scale 1 and level all of U(1)(𝔸_f). |
| `liftKernel` | Exchange.CrudeModularData:37 | The theta kernel of lift j + 1, from forms on X_j to forms on X_{j+1} at the levels `Data.columnLevel`, for the character μ_{j+1} twisted by ϑ^{j+1} and scale conj(`Data.piG`)·`jetScale`. |
| `endKernel` | Exchange.GridMove:190 | The theta kernel of weight `Data.endWeightData` and scale per from the node (j, m) to (j+1, m) of grid z, between algebraic forms of the levels `Data.endLevel`; per = `Parameters.jetScale`. |
| `IsJointlyInvariant` | Seesaw.NamesAtSplitLevel:298 | Joint invariance: the tensor ∑_{x∈s} L_x ⊗ Φ_{x,m−1} ⊗ ⋯ ⊗ Φ_{x,0} is unchanged by the joint action of every tuple a with a_j ∈ K_j and a_j = 1 for j ≥ m. |
| `chain` | Seesaw.NamesAtSplitLevel:267 | The chain of j theta lifts with data Φ_0, …, Φ_{j−1}: the composite linear map from smooth forms of stage 0 to smooth forms of stage j. |
| `chain₂` | Seesaw.NamesAtSplitLevel:279 | The chain of p pairs of theta lifts, the i-th pair with datum Φ_i in S_{2i} ⊗ S_{2i+1}: a linear map from forms of stage 0 to forms of stage 2p. |
| `twoKernelAction` | Seesaw.NamesAtSplitLevel:283 | The operator ω(a_{2i}, a_{2i+1}) ⊗ ω(a_{2i+1}, a_{2i+2}) on S_{2i} ⊗ S_{2i+1}, the data of two consecutive kernels. |

### 2. 中心に依存する New の宣言（推移的）：136（New 全体 3105 の 4%）

| フォルダ（New） | 中心に依存 | フォルダの宣言 | 割合 |
|---|---:|---:|---:|
| `Exchange.AlgebraicPartDefs` | 11 | 44 | 25% |
| `Columns.LocalStatement` | 10 | 12 | 83% |
| `Exchange.TriangleLevelExponent` | 8 | 18 | 44% |
| `Seesaw.NamesAtSplitLevel` | 8 | 71 | 11% |
| `Columns.ChainValuation` | 7 | 36 | 19% |
| `Exchange.CrudeRows` | 7 | 7 | 100% |
| `Rows.HeckeValueHeight` | 6 | 8 | 75% |
| `Main` | 5 | 5 | 100% |
| `Curve.ConjugatesOfJets` | 5 | 12 | 42% |
| `Exchange.CostOfSquares` | 5 | 7 | 71% |
| `Exchange.GridMove` | 5 | 49 | 10% |
| `Exchange.CrudeModularData` | 4 | 26 | 15% |
| `Selmer.FitTwists` | 4 | 36 | 11% |
| `Endgame.ShortAndEnough` | 4 | 13 | 31% |
| `Endgame.LongForms` | 4 | 4 | 100% |
| `Columns.TwistedHeckeType` | 3 | 5 | 60% |
| `Seesaw.SeesawTheorem` | 3 | 3 | 100% |
| `Main` | 3 | 5 | 60% |
| `Selmer.RankOneDenominator` | 3 | 6 | 50% |
| `Exchange.GridFirstColumns` | 2 | 11 | 18% |
| `Seesaw.UnfoldingStages` | 2 | 7 | 29% |
| `Exchange.AlgebraicPartConjugates` | 2 | 2 | 100% |
| `Filling.FillingTheorem` | 2 | 3 | 67% |
| `Exchange.CharacterLiftNorm` | 2 | 13 | 15% |
| `Selmer.ValueFamilies` | 2 | 6 | 33% |
| `Exchange.RowLadder` | 2 | 2 | 100% |
| `Rows.Separation` | 1 | 13 | 8% |
| `Filling.RowDimension` | 1 | 2 | 50% |
| `Selmer.TwistForRows` | 1 | 1 | 100% |
| `Rows.ComparisonForms` | 1 | 17 | 6% |

### 3. New の中の具体的な持ち上げ

| 持ち上げ | 宣言 | 場所 | 直接使う New | 推移的に依存する New | 依存する主な部品 |
|---|---:|---:|---:|---:|---:|
| 上界の鎖の核 | `liftKernel` | Exchange.CrudeModularData:37 | 19 | 43 | ③′ 持ち上げ一本、A（a と b）、B、上界の不等式、主不等式 |
| 鎖 | `chain` | Seesaw.NamesAtSplitLevel:267 | 16 | 49 | ③′ 持ち上げ一本、A（a と b）、B、上界の不等式、下界 C、主不等式 |
| B_μ（合成持ち上げ） | `Bμ` | Exchange.CrudeModularData:60 | 13 | 23 | A（a と b）、B、上界の不等式、主不等式 |
| ② の階数 1 の核 | `LValueData.liftKernel` | Exchange.AlgebraicPartDefs:126 | 2 | 77 | ② 大きさ＝L 値、B、上界の不等式、下界 C、主不等式 |
| ② の持ち上げ | `LValueData.trivialLift` | Exchange.AlgebraicPartDefs:148 | 18 | 70 | ② 大きさ＝L 値、B、上界の不等式、下界 C、主不等式 |

### 4. 証明の主な部品は中心と一般論に依存するか

| 部品 | 宣言 | 中心に依存 | 一般論の宣言の数（閉包の中） |
|---|---:|---:|---:|
| ⓪ 正規形 | `thetaProducts_normal_form` | — | 0 |
| ① 大きさ | `norm_jet_le_of_isAdmissibleComb` | — | 4 |
| ② 大きさ＝L 値 | `Pair.log_norm_map_norm_sq_trivialLift` | ○ | 17 |
| ③ の勘定（シューア jet） | `norm_schurJet_le` | — | 0 |
| ③′ 持ち上げ一本 | `IsGoodDatum.mem_raises` | ○ | 20 |
| ④ 鋭さ | `depth_indicator_jet` | — | 0 |
| A（a と b） | `short_forms` | ○ | 26 |
| B | `enough_forms` | ○ | 28 |
| 上界の不等式 | `exists_family_covolumeSq_le` | ○ | 29 |
| 下界 C | `integral_forms_long` | ○ | 31 |
| 主不等式 | `star_inequality` | ○ | 34 |

### 5. jet の核の持ち上げが本物のテータ持ち上げを計算すること（`isThetaLift_thetaKernel`、Lib.Weil.CompactLift.RallisFormula:89）

For ranks 0 < ｜n｜ < ｜n′｜, weights as in `IsLiftWeight`, a level K, a scale c ≠ 0 and characters of weights ea, eb, the lifts by the kernels `thetaKernel` are theta lifts in the sense of `Space.IsThetaLift`.

これに依存する New の宣言：18。フォルダ：`Main`（5）、`Endgame.ShortAndEnough`（4）、`Main`（3）、`Seesaw.SeesawTheorem`（3）、`Seesaw.UnfoldingStages`（2）、`Endgame.LongForms`（1）

直接使う New の宣言：`unfoldStage_even`（Seesaw.UnfoldingStages:34）

主な部品のうち依存するもの：A（a と b）、B、上界の不等式、主不等式

