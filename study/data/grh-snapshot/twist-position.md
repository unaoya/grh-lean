## grh-snapshot：ひねりの位置

### 1. 芯の宣言

| 宣言 | 場所 | 種類 | 注記 | docstring の最初の文 | 直接使う宣言 |
|---|---:|---:|---:|---:|---:|
| `TameChar` | NumberTheory.Twists.TameCharacters:39 | inductive | U(1) のアデールの、重さ 0 の保型指標で、有限個の素点の集合 Q の外で分岐の部分が自明なもの。自明な指標を含む | A character of U(1)(𝔸) of weight 0 whose tame part is supported on a finite set Q of places. | 447 |
| `Twist` | NumberTheory.Twists.TameCharacters:61 | inductive | そのうち、Q のどの素点でも実際に分岐しているもの（ひねり） | A twist: a tame character (`New.Data.TameChar`) whose tame part is non-trivial at every place of its set Q. | 224 |
| `MFoldTwist` | NumberTheory.Twists.TameCharacters:105 | inductive | そのうち、1 ≤ n ≤ m の冪がどれも Q で分岐しているもの（m 重のひねり）。鎖の j 本目に ϑ^j を使うため | An m-fold twist: a twist ϑ whose tame part has `tamePart w ^ n ≠ 1` for all w in Q and 1 ≤ n ≤ m. | 408 |

### 2. ひねりを直接使う宣言：976（主張・型に出る 923、中身だけ 53）

種類ごと：thm 706、def 257、inductive 13

| フォルダ | 使う宣言 | うち主張に出る |
|---|---:|---:|
| `LowerBound.AuxiliaryForms` | 183 | 173 |
| `LowerBound.ChainDeterminants` | 88 | 83 |
| `LowerBound.ComparisonOperators` | 80 | 69 |
| `LowerBound.RegularFamily` | 74 | 70 |
| `LowerBound.GridPaths` | 69 | 68 |
| `ThetaLift.UpperRow` | 66 | 66 |
| `UpperBound.Seesaw` | 65 | 63 |
| `ThetaLift.LowerRow` | 50 | 50 |
| `NumberTheory.Twists` | 43 | 43 |
| `ThetaLift.PairLifts` | 41 | 39 |
| `ThetaLift.SingleLifts` | 34 | 34 |
| `LowerBound.CarrierForms` | 31 | 28 |
| `LowerBound.HeckeValues` | 28 | 27 |
| `LowerBound.Chain` | 28 | 27 |
| `UpperBound.Divisibility` | 22 | 22 |
| `LowerBound.ComparisonGeometry` | 21 | 9 |
| `AutomorphicForm.Levels` | 19 | 19 |
| `LowerBound.ChainVolumeReciprocal` | 9 | 9 |
| `LowerBound.SingleLiftVolumeReciprocal` | 5 | 5 |
| `LowerBound.AuxiliaryFormSpanning` | 5 | 5 |
| `UpperBound.StandardSpanningComponents` | 3 | 3 |
| `UpperBound.ProjectedPoincareMinors` | 3 | 3 |
| `UpperBound.ProjectedPoincareLocalBounds` | 2 | 2 |
| `MainInequality.MainInequality` | 1 | 0 |
| `NumberTheory.Marked` | 1 | 1 |
| `UpperBound.TheoremASpanning` | 1 | 1 |
| `LowerBound.TheoremC` | 1 | 1 |
| `UpperBound.ProjectedPoincareIndex` | 1 | 1 |
| `UpperBound.ProjectedPoincare` | 1 | 1 |
| `UpperBound.ProjectedPoincareNorm` | 1 | 1 |

### 3. ひねりを引数や値に持つ定義：254（使う宣言が多い順に 30 個）

| 定義 | 場所 | 種類 | 使う宣言 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `Twist.toTameChar` | NumberTheory.Twists.TameCharacters:63 | def | 311 |  |
| `TameChar.Q` | NumberTheory.Twists.TameCharacters:46 | def | 188 |  |
| `TameChar.normQ` | NumberTheory.Twists.TameCharacters:58 | def | 171 | The product of the norms of the places in the finite set Q of the tame character ϑ. |
| `gridModulus` | LowerBound.GridPaths.PathData:135 | def | 160 | The modulus `ϖ^{natB} Q` of the twist `ϑ`: the product of the chosen places to the power `D.natB`, times the product of the places of `ϑ`. |
| `levelPlaces` | AutomorphicForm.Levels.TwistLevels:45 | def | 158 | The system of places (`New.LevelPlaces`) formed by the chosen places above p₀, p₁ and the places of the modulus Q of ϑ. |
| `descentPair` | ThetaLift.SingleLifts.DescentPairOfData:32 | def | 158 | The j-th descent pair (`New.DescentPair`) for ϑ: W = W_j of rank r, V = I_{r+t}, the character μ_j⁰ϑ of weight −w_j, and the places `New.Data.levelPlaces`. |
| `MFoldTwist.toTwist` | NumberTheory.Twists.TameCharacters:107 | def | 141 |  |
| `TameChar.toAutChar` | NumberTheory.Twists.TameCharacters:44 | def | 112 |  |
| `instOneTwist` | NumberTheory.Twists.TameCharacters:67 | def | 107 | The trivial twist, with empty set Q and trivial tame part. |
| `EdgeTuple` | LowerBound.GridPaths.PathData:556 | def | 102 | A matrix modulo `𝔪` for each pair of nodes, where `𝔪` is `New.Data.gridModulus` of the twist `ϑ`. |
| `TameChar.one` | NumberTheory.Twists.TameCharacters:82 | def | 96 | The trivial character, as a tame character with empty set Q and trivial tame part. |
| `instOneMFoldTwist` | NumberTheory.Twists.TameCharacters:111 | def | 86 | The trivial twist is an m-fold twist, since its set Q is empty. |
| `twistModulus` | AutomorphicForm.Levels.TwistLevels:72 | def | 84 | The modulus `ϖ^c Q` if `b` is `true` (the default) and `ϖ^c` if `b` is `false`. |
| `TameChar.tamePart` | NumberTheory.Twists.TameCharacters:48 | def | 79 |  |
| `triangleModulus` | LowerBound.GridPaths.PathData:161 | def | 66 | The modulus at the nodes `(0, b)` of grid `z` (the triangle of that grid), used for the transposed lifts `New.Data.pointTransposedLift` between them: `𝔪₀ = ϖ Q`, with `Q` the product of the places of `ϑ`, if `z` is false, and `𝔟 = ϖ ^ D.nat |
| `CriticalPair.lValueData` | ThetaLift.PairLifts.CharacterLiftNorm:102 | def | 64 | The lift data `New.LValueData` for the pair `p = (ν, z)` twisted by the tame character `ϑ`, when `n` has `2 z ≥ 4` elements: the chosen places together with the set `Q` of `ϑ`, the row lengths `c τ - z` and the character `ν ϑ`. |
| `levelY` | AutomorphicForm.Levels.TwistLevels:99 | def | 63 | The level of `Y_j` is `levelOf (D.levelPlaces ϑ).placeAt ⊥`: the elements reducing to `1` at each chosen place and at each place in the tame support `ϑ.Q`. |
| `TameChar.pow` | NumberTheory.Twists.TameCharacters:93 | def | 61 | For a tame character ϑ and a natural number n, the tame character ϑⁿ, with the same set Q and tame part `ϑ.tamePart ^ n`. |
| `liftKernel` | ThetaLift.UpperRow.ColumnLiftData:204 | def | 58 | The theta kernel of lift j + 1, for a character ϑ of U(1)(𝔸) of weight 0 with given tame part (`New.Data.TameChar`). |
| `liftTamePart` | NumberTheory.Twists.LiftCharacters:48 | def | 55 | The family of residue field characters ω_w^j ψ_w, with ω = `D.chiMLocal` and ψ = `ϑ.tamePart`; it is the tame part of μ_j⁰ϑ. |
| `gridChar` | LowerBound.GridPaths.PathData:236 | def | 55 | The character of U(1)(𝔸) of an edge of index `l` at an end of index type `n`. |
| `lastResidueLevel` | ThetaLift.LowerRow.RowResidueLevel:19 | def | 51 | The group of reductions that cuts out the level on Y_m: the families in ∏_w GL(Y_m mod w), w over the level places, that are 1 at the chosen places above p₀, p₁ (the left summand) and block upper triangular at the places of Q (the right sum |
| `liftChar` | NumberTheory.Twists.LiftCharacters:45 | def | 50 | For a tame character ϑ and a natural number j, the character μ_j⁰ϑ of U(1)(𝔸). |
| `chainChar` | NumberTheory.Twists.LiftCharacters:68 | def | 44 | For a tame character ϑ and a natural number j, the character μ_j⁰ϑ^j of U(1)(𝔸), used for lift j of a chain. |
| `goodLift` | ThetaLift.SingleLifts.TwistGoodLifts:29 | def | 41 | The theta lift `New.Data.singleLift` for the tame character `ϑ` and index `j`, restricted to the good forms. |
| `NodeFamily` | LowerBound.GridPaths.PathData:561 | def | 40 | An invertible matrix modulo `𝔪` for each node. |
| `CriticalPair.ratio` | NumberTheory.Twists.LValues.CriticalPairRatio:27 | def | 39 | For a pair `p = (ν, z)`, a tame character `ϑ` and a sign `s` (by default `1`), the ratio `｜L(z, (ν ϑ^s)⁻¹)｜ / ｜L(z, ν⁻¹)｜`, as a complex number. |
| `Rows.splittingV` | LowerBound.ComparisonOperators.GluingData:174 | def | 38 | The splitting `V_j = V″ ⊕ V°` of the basis, for the pair `descentPair ϑ j`. |
| `lastLevelChar` | ThetaLift.LowerRow.RowResidueLevel:78 | def | 38 | The character of the level on Y_m: k ↦ ∏_w ∏_{l<m} ψ_{l,w}(det k_w^{(l+1)}), where w runs over all level places (the chosen ones above p₀, p₁ and those of Q), k_w^{(l+1)} is the diagonal block l + 1 of the component k_w (`New.blockHom`) and |
| `triangleGLCard` | LowerBound.GridPaths.PathData:250 | def | 36 | The order of the general linear group of the node `(0, n)` modulo `triangleModulus z ϑ`. |

### 4. ひねりに依存する宣言（推移的）：1132（New 1132、New 全体 6232 の 18%）

| フォルダ | フォルダの宣言 | うち依存する | 割合（%） |
|---|---:|---:|---:|
| `LowerBound.AuxiliaryForms` | 363 | 201 | 55 |
| `LowerBound.ComparisonOperators` | 174 | 120 | 69 |
| `LowerBound.ChainDeterminants` | 145 | 91 | 63 |
| `LowerBound.RegularFamily` | 188 | 74 | 39 |
| `LowerBound.GridPaths` | 158 | 71 | 45 |
| `UpperBound.Seesaw` | 105 | 68 | 65 |
| `ThetaLift.UpperRow` | 152 | 67 | 44 |
| `ThetaLift.LowerRow` | 72 | 58 | 81 |
| `LowerBound.ComparisonGeometry` | 210 | 52 | 25 |
| `ThetaLift.PairLifts` | 168 | 51 | 30 |
| `NumberTheory.Twists` | 95 | 45 | 47 |
| `LowerBound.CarrierForms` | 64 | 41 | 64 |
| `ThetaLift.SingleLifts` | 42 | 38 | 90 |
| `LowerBound.HeckeValues` | 69 | 33 | 48 |
| `LowerBound.Chain` | 31 | 28 | 90 |
| `UpperBound.Divisibility` | 126 | 22 | 17 |
| `AutomorphicForm.Levels` | 42 | 21 | 50 |
| `NumberTheory.Marked` | 58 | 1 | 2 |
| `NumberTheory.DataExistence` | 130 | 0 | 0 |
| `ThetaLift.EdgePairs` | 262 | 0 | 0 |
| `JetEstimates.Divisibility` | 79 | 0 | 0 |
| `ThetaFunction.SpaceTheta` | 78 | 0 | 0 |
| `NumberTheory.PrimeSums` | 127 | 0 | 0 |
| `BesselPoincare.FrameMass` | 22 | 0 | 0 |
| `ThetaLift.DescentPair` | 196 | 0 | 0 |
| `ThetaLift.Chains` | 86 | 0 | 0 |
| `LinearAlgebra.LeviSchur` | 85 | 0 | 0 |
| `YoungDiagram.Weights` | 67 | 0 | 0 |
| `Setting.Parameters` | 68 | 0 | 0 |
| `DiscreteSeries.Laplace` | 74 | 0 | 0 |
| `AutomorphicForm.Spaces` | 90 | 0 | 0 |
| `JetEstimates.Sharpness` | 77 | 0 | 0 |
| `NumberTheory.Levels` | 186 | 0 | 0 |
| `LinearAlgebra.HilbertSchmidt` | 25 | 0 | 0 |
| `YoungDiagram.General` | 95 | 0 | 0 |
| `NumberTheory.Field` | 217 | 0 | 0 |
| `LinearAlgebra.Colength` | 21 | 0 | 0 |
| `YoungDiagram.Indices` | 28 | 0 | 0 |
| `ThetaFunction.Galois` | 27 | 0 | 0 |
| `AutomorphicForm.SourceForms` | 90 | 0 | 0 |
| `NumberTheory.Zeros` | 38 | 0 | 0 |
| `Setting.Sizes` | 126 | 0 | 0 |
| `DiscreteSeries.Minors` | 83 | 0 | 0 |
| `YoungDiagram.Sizes` | 33 | 0 | 0 |
| `AutomorphicForm.FormSpaces` | 86 | 0 | 0 |
| `DiscreteSeries.StationaryPeriod` | 41 | 0 | 0 |
| `YoungDiagram.Grids` | 94 | 0 | 0 |
| `ThetaLift.Kernels` | 34 | 0 | 0 |
| `ThetaFunction.Bridge` | 36 | 0 | 0 |
| `LinearAlgebra.WeightedTriangleChains` | 33 | 0 | 0 |
| `BesselPoincare.LocalBesselSystems` | 28 | 0 | 0 |
| `AutomorphicForm.General` | 103 | 0 | 0 |
| `Setting.Data` | 85 | 0 | 0 |
| `ThetaFunction.CurveTheta` | 92 | 0 | 0 |
| `DiscreteSeries.Positions` | 110 | 0 | 0 |
| `ThetaFunction.General` | 82 | 0 | 0 |
| `LowerBound.FalseLifts` | 157 | 0 | 0 |
| `YoungDiagram.Parameters` | 51 | 0 | 0 |
| `NumberTheory.Polynomials` | 32 | 0 | 0 |
| `DiscreteSeries.LaplaceMethod` | 24 | 0 | 0 |
| `ThetaFunction.LeastValuation` | 60 | 0 | 0 |
| `BesselPoincare.LevelAndVolume` | 27 | 0 | 0 |
| `ThetaFunction.ThetaProducts` | 42 | 0 | 0 |
| `NumberTheory.General` | 48 | 0 | 0 |
| `LinearAlgebra.InterlacingGeometry` | 29 | 0 | 0 |
| `ThetaFunction.JetScale` | 24 | 0 | 0 |

### 5. 主な部品とひねり

| 部品 | 宣言 | 主張に現れる | 直接使う | 閉包に入る | 閉包の中で直接使う宣言 |
|---|---:|---:|---:|---:|---:|
| 主不等式 | `star_inequality` |  | ○ | ○ | 959 |
| A(a) 短い保型形式 | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | ○ | ○ | ○ | 77 |
| A(b) 指数 | `targetIndexNorm_projectedPoincare_le` | ○ | ○ | ○ | 150 |
| B 十分な数 | `exists_few_translates_finrank_map_ge` |  |  |  | 0 |
| シーソー恒等式 | `seesaw_identity` |  | ○ | ○ | 129 |
| 合成持ち上げの大きさ | `weylNormSq_compositeLift_le` |  |  | ○ | 34 |
| 合成持ち上げの整除性 | `localSourceModule_gauge` | ○ | ○ | ○ | 100 |
| 下界 C | `integral_forms_long_of_targetIndexNorm_le` | ○ | ○ | ○ | 775 |
| 素数ごとのひねり（積公式） | `norm_padic_mul_det_gram_one_le_of_volume_mul_eq` |  |  |  | 0 |
| 体積の比 | `norm_padic_normalizedChainVolumeReciprocal_le` | ○ | ○ | ○ | 23 |
| 一本の持ち上げの体積の比 | `norm_padic_normalizedLiftVolumeReciprocal_le` | ○ | ○ | ○ | 45 |
| 主な組の L 値の比 | `norm_padic_normalizedMainPairReciprocal_le` | ○ | ○ | ○ | 66 |
| 良いひねりの族 | `exists_isRegularFamily` | ○ | ○ | ○ | 159 |
| 補助の保型形式 | `span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` | ○ | ○ | ○ | 396 |
| ① 大きさの上界 | `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` |  |  |  | 0 |
| ② 大きさ ＝ L 値 | `log_norm_map_norm_sq_normalizedPairLift_sub_eq` |  |  | ○ | 17 |
| ⓪ 正規形（多変数） | `hasNormalForm_atRoot` |  |  |  | 0 |
| ③ 付値の下界 | `norm_schurJet_jetSeries_le_of_charges` |  |  |  | 0 |
| ④ 鋭さ | `sharpnessVacuumScale_spec` |  |  |  | 0 |

