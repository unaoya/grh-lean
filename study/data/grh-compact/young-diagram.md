## grh-compact：ヤング図形の位置

図形そのもの：`κ`（New.Curve.LiveSum:75）。The number of columns of height h at τ: a for h = 1 at tops, w_1(τ) − ⌊(k+t+1)/2⌋ for h = k, 𝗁 − (t+1) for h > k, h ≡ k mod t+1, else 0.

一般論：Lib のフォルダ `Lib.GLn.SchurModule`（宣言 143、モジュール 11）。

### 1. 図形を直接使う宣言：85（主張・型に出る 68、中身だけ 17）

| フォルダ | 主張・型に出る | 中身だけ |
|---|---:|---:|
| `Columns.ChainValuation` | 12 | 1 |
| `Columns.LocalStatement` | 11 | 0 |
| `Exchange.CrudeModularData` | 6 | 2 |
| `Seesaw.LiftCharacters` | 6 | 1 |
| `Columns.ColumnDefs` | 5 | 1 |
| `Endgame.ShortAndEnough` | 5 | 0 |
| `Seesaw.UnfoldingStages` | 5 | 0 |
| `Columns.TwistedHeckeType` | 4 | 0 |
| `Columns.JetExponentBound` | 1 | 3 |
| `Filling.DegreeBounds` | 1 | 2 |
| `Seesaw.SeesawTheorem` | 3 | 0 |
| `Filling.FillingTheorem` | 2 | 1 |
| `Seesaw.BesselGeneric` | 2 | 0 |
| `Curve.LiveSum` | 1 | 1 |
| `Filling.FillingData` | 1 | 1 |
| `Columns.MarkedPrimeType` | 1 | 0 |
| `Columns.SizeEstimates` | 1 | 0 |
| `Endgame.LongForms` | 0 | 1 |
| `Seesaw.GoodDatumExists` | 1 | 0 |
| `Filling.RowDimension` | 0 | 1 |
| `Filling.FillingAdmissible` | 0 | 1 |
| `Exchange.AlgebraicPartDefs` | 0 | 1 |

図形を中身に使う定義（25）：

| 定義 | 場所 | docstring の最初の文 |
|---|---:|---:|
| `centralRep` | Columns.ChainValuation:191 | The representation of the norm-one finite adeles U(1)(𝔸_f) on columns, by right translation by scalar matrices. |
| `ramifiedColumns` | Columns.ChainValuation:200 | The ramified columns: the image on columns of ∏_{w∣π}(1 − z_w), z_w the translation by the scalar `Data.centralGen` at w. |
| `ramifyingOp` | Columns.ChainValuation:195 | For a set s of primes dividing π, the operator ∏_{w∈s}(1 − z_w) on columns, z_w the translation by the scalar `Data.centralGen` at w. |
| `Column` | Columns.ColumnDefs:69 | The space of columns: algebraic forms on X_0 of weight (κ, 0) fixed by the level `Data.columnLevel` of stage 0. |
| `Stage` | Columns.ColumnDefs:73 | The space of smooth algebraic forms on X_j of weight (κ, e_j), with e_j = `Data.lastEntry` j. |
| `branchExp` | Columns.ColumnDefs:76 | The branching exponent n_τ: the sum over heights 1 ≤ h < 𝗇_m of κ_τ(h) − `Data.keptColumns` h, plus the determinant exponent `Data.lastEntry` at stage m. |
| `branching` | Columns.ColumnDefs:56 | An integer matrix from weight κ on X_m to weight `Data.columnsY` on Y_m, chosen with the branching properties (GL_{n+1} to GL_n) of `exists_branching_matrix`. |
| `restrictToY` | Columns.ColumnDefs:91 | The restriction of algebraic forms from X_m to Y_m: restrict to points diag(h,1), apply the branching matrix, and multiply by ∏_τ τ(π̄)^{−n_τ}. |
| `IsMarked.markOperator` | Columns.JetExponentBound:106 | For p < x₁ and a marked prime l, the O_ι-linear operator p^{A_l} T_{l,𝔯} on columns, with A_l = `Data.markExponent` and 𝔯 least with m ≤ p^𝔯. |
| `jetExponent` | Columns.JetExponentBound:113 | The number (1/(p−1) − ρ_p)L − ((1 − (p/d))/2)·C − fn³(⌊log_p L⌋ + 1), L the boxes in columns of height below n, C a sum of coupling counts `couplingCount`; compare `norm_schurJet_le`. |
| `columnsY` | Curve.LiveSum:91 | Columns of height h at τ of the weight on Y_m: c(h) + (κ_τ(h+1) − c(h+1)), c = `keptColumns`. |
| `integralRamified` | Endgame.ShortAndEnough:123 | The set of ramified columns that are integral (`integralFormsAt` with d = 1) at every place ι above l, for every prime l. |
| `projectedPoincare` | Endgame.ShortAndEnough:118 | For s in the finite group 𝖦, the linear map ｜𝖦｜·e₀ s P i_N from the ramified columns to the rows, P the Poincaré series `Data.poincare`. |
| `scaledInclusion` | Endgame.ShortAndEnough:114 | The map i_N from the ramified columns to the columns: the inclusion times the non-zero constant chosen from the seesaw identity `Data.seesaw`. |
| `Bμ` | Exchange.CrudeModularData:60 | The map B_μ from columns to algebraic forms on Y_m: the combination ∑_x Ψ(x)·(chain of m lifts with the data of x), followed by the restriction `Data.restrictToY`. |
| `chainComb` | Exchange.CrudeModularData:55 | The linear map ∑_x Ψ(x)·C_x from smooth forms of stage 0 to stage j, where C_x is the chain (`chain`) of j theta lifts with data Φ x. |
| `integralColumns` | Exchange.CrudeModularData:88 | The O_ι-module of integral columns: the forms φ in `Data.Column` whose value φ(g) has gauge (`weylGauge`) at most 1 at g, for every g. |
| `liftKernel` | Exchange.CrudeModularData:37 | The theta kernel of lift j + 1, from forms on X_j to forms on X_{j+1} at the levels `Data.columnLevel`, for the character μ_{j+1} twisted by ϑ^{j+1} and scale conj(`Data.piG`)·`jetScale`. |
| `lowBoxes` | Exchange.CrudeModularData:104 | The number of boxes in the columns counted by `Data.lowColumns` j τ: the sum of h·κ_τ(h) over h < n_{j+1}, h ≠ 1. |
| `lowColumns` | Exchange.CrudeModularData:100 | The number of columns at τ of height below n_{j+1} and different from 1: the sum of κ_τ(h) over h < n_{j+1}, h ≠ 1. |
| `filling` | Filling.FillingData:125 | The filling data `Filling` attached to the admissible data D: its level N with π̄, primes g₀, g₁ with chosen places, ϖ, and Bessel systems chosen from `Data.exists_besselSystem`. |
| `poincare` | Filling.FillingTheorem:11 | The Poincaré series 𝒫 as a linear map from columns on X₀ to forms of parameter ς and level g on Y₀, chosen to realise `Filling.Fits.poincare`. |
| `columnCoords` | Seesaw.BesselGeneric:24 | The isomorphism that translates a column on X₀ by the central element `Data.latticeScale` 0, then takes its values at the class representatives in the coordinates of `Filling.Fits.columnCoords`. |
| `nonInducedRep` | Seesaw.LiftCharacters:73 | The representation of the general linear group over ∏_{w∈S} E_w on smooth forms of stage j, by right translation through the conjugated embedding `Data.conjEmbedGL`. |
| `unfoldStage` | Seesaw.UnfoldingStages:18 | The function P_k on U(Y_k)(𝔸): P₀ = 𝖶_φ is the Poincaré series of φ over the rational points of the Bessel subgroup, and P_{k+1} comes from P_k by the unfolding step `Grading.unfoldStep` at the point (ξ_k, y_k). |

### 2. 図形に依存する宣言（推移的）：123（New 123、New 全体 3105 の 4%）

| フォルダ（New） | 図形に依存 | フォルダの宣言 | 割合 |
|---|---:|---:|---:|
| `Columns.ChainValuation` | 15 | 36 | 42% |
| `Columns.LocalStatement` | 12 | 12 | 100% |
| `Exchange.CrudeModularData` | 8 | 26 | 31% |
| `Seesaw.LiftCharacters` | 7 | 16 | 44% |
| `Seesaw.UnfoldingStages` | 6 | 7 | 86% |
| `Columns.ColumnDefs` | 6 | 18 | 33% |
| `Endgame.ShortAndEnough` | 6 | 13 | 46% |
| `Main` | 5 | 5 | 100% |
| `Columns.JetExponentBound` | 5 | 26 | 19% |
| `Columns.TwistedHeckeType` | 4 | 5 | 80% |
| `Endgame.LongForms` | 4 | 4 | 100% |
| `Seesaw.GradingsOfY` | 4 | 33 | 12% |
| `Main` | 3 | 5 | 60% |
| `Rows.MonomialCoefficientVector` | 3 | 5 | 60% |
| `Filling.DegreeBounds` | 3 | 4 | 75% |
| `Filling.FillingAdmissible` | 3 | 3 | 100% |
| `Seesaw.SeesawTheorem` | 3 | 3 | 100% |
| `Filling.FillingData` | 3 | 7 | 43% |
| `Rows.RowVolume` | 3 | 8 | 38% |
| `Filling.FillingTheorem` | 3 | 3 | 100% |
| `Seesaw.BesselGeneric` | 2 | 7 | 29% |
| `Exchange.ChainNorms` | 2 | 3 | 67% |
| `Curve.LiveSum` | 2 | 20 | 10% |
| `Filling.RowDimension` | 1 | 2 | 50% |
| `Exchange.CharacterLiftNorm` | 1 | 13 | 8% |

### 3. 証明の主な部品は図形と一般論に依存するか

| 部品 | 宣言 | 図形に依存 | 一般論に依存 | 一般論の宣言の数（閉包の中） |
|---|---:|---:|---:|---:|
| ⓪ 正規形 | `thetaProducts_normal_form` | — | — | 0 |
| ① 大きさ | `norm_jet_le_of_isAdmissibleComb` | — | ○ | 84 |
| ② 大きさ＝L 値 | `Pair.log_norm_map_norm_sq_trivialLift` | — | ○ | 126 |
| ③ の勘定（シューア jet） | `norm_schurJet_le` | — | ○ | 36 |
| ③′ 持ち上げ一本 | `IsGoodDatum.mem_raises` | ○ | ○ | 63 |
| ④ 鋭さ | `depth_indicator_jet` | — | — | 0 |
| A（a と b） | `short_forms` | ○ | ○ | 136 |
| B | `enough_forms` | ○ | ○ | 134 |
| 上界の不等式 | `exists_family_covolumeSq_le` | ○ | ○ | 136 |
| 下界 C | `integral_forms_long` | ○ | ○ | 140 |
| 主不等式 | `star_inequality` | ○ | ○ | 141 |

### 4. 一般論 `Lib.GLn.SchurModule` を直接使う New の宣言：228

| フォルダ | 数 |
|---|---:|
| `Columns.ChainValuation` | 15 |
| `Columns.LocalStatement` | 11 |
| `Exchange.AlgebraicPartDefs` | 11 |
| `Rows.MemberKernels` | 11 |
| `Exchange.GridMove` | 10 |
| `Rows.ComparisonForms` | 9 |
| `Forms.AuxiliaryPair` | 8 |
| `Selmer.FitTwists` | 7 |
| `Curve.ConjugatesOfJets` | 7 |
| `Seesaw.LiftCharacters` | 7 |
| `Seesaw.NamesAtSplitLevel` | 7 |
| `Exchange.CharacterLiftNorm` | 6 |
| `Rows.StackedDeterminants` | 6 |
| `Rows.MonomialCoefficientVector` | 5 |
| `Columns.ColumnDefs` | 5 |
| `Seesaw.UnfoldingStages` | 5 |
| `Seesaw.GradingsOfY` | 5 |
| `Endgame.ShortAndEnough` | 5 |
| `Rows.HeckeValueHeight` | 4 |
| `Exchange.TriangleLevelExponent` | 4 |

よく使われる一般論のモジュール（New からの直接の使用の延べ数）：`WeightRepBasic`（497）、`SchurOrthogonality`（60）、`SchurMatrix`（58）、`Gram`（41）、`RationalRep`（39）、`Nabla`（34）、`Hook`（19）、`SchurContinuous`（1）

