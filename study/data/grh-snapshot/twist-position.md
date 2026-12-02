## grh-snapshot：ひねりの位置

### 1. 芯の宣言

| 宣言 | 場所 | 種類 | 注記 | docstring の最初の文 | 直接使う宣言 |
|---|---:|---:|---:|---:|---:|
| `TameChar` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:234 | inductive | U(1) のアデールの、重さ 0 の保型指標で、有限個の素点の集合 Q の外で分岐の部分が自明なもの。自明な指標を含む | A character of U(1)(𝔸) of weight 0 whose tame part is supported on a finite set Q of places. | 438 |
| `Twist` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:256 | inductive | そのうち、Q のどの素点でも実際に分岐しているもの（ひねり） | A twist: a tame character (`New.Data.TameChar`) whose tame part is non-trivial at every place of its set Q. | 223 |
| `MFoldTwist` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:353 | inductive | そのうち、1 ≤ n ≤ m の冪がどれも Q で分岐しているもの（m 重のひねり）。鎖の j 本目に ϑ^j を使うため | An m-fold twist: a twist ϑ whose tame part has `tamePart w ^ n ≠ 1` for all w in Q and 1 ≤ n ≤ m. | 397 |

### 2. ひねりを直接使う宣言：955（主張・型に出る 898、中身だけ 57）

種類ごと：thm 690、def 252、inductive 13

| フォルダ | 使う宣言 | うち主張に出る |
|---|---:|---:|
| `LowerBound.AuxiliaryForms` | 182 | 172 |
| `LowerBound.ChainDeterminants` | 83 | 78 |
| `LowerBound.ComparisonOperators` | 79 | 67 |
| `LowerBound.RegularFamily` | 74 | 70 |
| `UpperBound.Seesaw` | 65 | 63 |
| `LowerBound.GridPaths` | 64 | 63 |
| `ThetaLift.UpperRow` | 62 | 62 |
| `ThetaLift.LowerRow` | 46 | 46 |
| `ThetaLift.PairLifts` | 41 | 39 |
| `NumberTheory.Fields` | 34 | 34 |
| `ThetaLift.SingleLifts` | 33 | 33 |
| `LowerBound.CarrierForms` | 31 | 28 |
| `LowerBound.Chain` | 28 | 27 |
| `LowerBound.HeckeValues` | 27 | 26 |
| `UpperBound.Divisibility` | 23 | 22 |
| `AutomorphicForm.Levels` | 19 | 19 |
| `LowerBound.ComparisonGeometry` | 19 | 7 |
| `LowerBound.ChainVolumeReciprocal` | 9 | 9 |
| `NumberTheory.LValues` | 8 | 8 |
| `LowerBound.SingleLiftVolumeReciprocal` | 5 | 5 |
| `LowerBound.AuxiliaryFormSpanning` | 5 | 5 |
| `NumberTheory.Twist` | 4 | 4 |
| `UpperBound.ProjectedPoincareLocalBounds` | 3 | 2 |
| `UpperBound.ProjectedPoincareMinors` | 3 | 3 |
| `UpperBound.ProjectedPoincareIndex` | 2 | 1 |
| `UpperBound.ProjectedPoincareNorm` | 2 | 2 |
| `MainInequality.MainInequality` | 1 | 0 |
| `UpperBound.TheoremASpanning` | 1 | 1 |
| `LowerBound.TheoremC` | 1 | 1 |
| `UpperBound.ProjectedPoincare` | 1 | 1 |

### 3. ひねりを引数や値に持つ定義：249（使う宣言が多い順に 30 個）

| 定義 | 場所 | 種類 | 使う宣言 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `Twist.toTameChar` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:258 | def | 311 |  |
| `TameChar.Q` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:241 | def | 189 |  |
| `TameChar.normQ` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:253 | def | 174 | The product of the norms of the places in the finite set Q of the tame character ϑ. |
| `descentPair` | ThetaLift.SingleLifts.DescentPairOfData:29 | def | 157 | The j-th descent pair (`New.DescentPair`) for ϑ: W = W_j of rank r, V = I_{r+t}, the character μ_j⁰ϑ of weight −w_j, and the places `New.Data.levelPlaces`. |
| `gridModulus` | LowerBound.GridPaths.PathData:132 | def | 156 | The modulus `ϖ^{natB} Q` of the twist `ϑ`: the product of the chosen places to the power `D.natB`, times the product of the places of `ϑ`. |
| `levelPlaces` | AutomorphicForm.Levels.TwistLevels:41 | def | 155 | The system of places (`New.LevelPlaces`) formed by the chosen places above p₀, p₁ and the places of the modulus Q of ϑ. |
| `MFoldTwist.toTwist` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:355 | def | 142 |  |
| `TameChar.toAutChar` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:239 | def | 112 |  |
| `instOneTwist` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:262 | def | 108 | The trivial twist, with empty set Q and trivial tame part. |
| `EdgeTuple` | LowerBound.GridPaths.PathData:546 | def | 101 | A matrix modulo `𝔪` for each pair of nodes, where `𝔪` is `New.Data.gridModulus` of the twist `ϑ`. |
| `TameChar.one` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:277 | def | 98 | The trivial character, as a tame character with empty set Q and trivial tame part. |
| `instOneMFoldTwist` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:363 | def | 89 | The trivial twist is an m-fold twist, since its set Q is empty. |
| `twistModulus` | AutomorphicForm.Levels.TwistLevels:68 | def | 84 | The modulus `ϖ^c Q` if `b` is `true` (the default) and `ϖ^c` if `b` is `false`. |
| `TameChar.tamePart` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:243 | def | 79 |  |
| `CriticalPair.lValueData` | ThetaLift.PairLifts.CharacterLiftNorm:96 | def | 63 | The lift data `New.LValueData` for the pair `p = (ν, z)` twisted by the tame character `ϑ`, when `n` has `2 z ≥ 4` elements: the chosen places together with the set `Q` of `ϑ`, the row lengths `c τ - z` and the character `ν ϑ`. |
| `TameChar.pow` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:342 | def | 63 | For a tame character ϑ and a natural number n, the tame character ϑⁿ, with the same set Q and tame part `ϑ.tamePart ^ n`. |
| `levelY` | AutomorphicForm.Levels.TwistLevels:95 | def | 62 | The subgroup of the lattice stabiliser K₀ for Y_j of elements reducing to 1 at every level place: the chosen places and the places of the modulus Q of ϑ. |
| `triangleModulus` | LowerBound.GridPaths.PathData:164 | def | 62 | The modulus at the nodes `(0, b)` of grid `z` (the triangle of that grid), used for the transposed lifts `New.Data.pointTransposedLift` between them: `𝔪₀ = ϖ Q`, with `Q` the product of the places of `ϑ`, if `z` is false, and `𝔟 = ϖ ^ D.nat |
| `liftKernel` | ThetaLift.UpperRow.ColumnLiftData:202 | def | 56 | The theta kernel of lift j + 1, for a character ϑ of U(1)(𝔸) of weight 0 with given tame part (`New.Data.TameChar`). |
| `liftTamePart` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:311 | def | 55 | The family of residue field characters ω_w^j ψ_w, with ω = `D.chiMLocal` and ψ = `ϑ.tamePart`; it is the tame part of μ_j⁰ϑ. |
| `gridChar` | LowerBound.GridPaths.PathData:239 | def | 54 | The character of U(1)(𝔸) of an edge of index `l` at an end of index type `n`. |
| `liftChar` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:308 | def | 53 | For a tame character ϑ and a natural number j, the character μ_j⁰ϑ of U(1)(𝔸). |
| `lastResidueLevel` | ThetaLift.LowerRow.RowChain:155 | def | 50 | The group of reductions that cuts out the level on Y_m: the families in ∏_w GL(Y_m mod w), w over the level places, that are 1 at the chosen places above p₀, p₁ (the left summand) and block upper triangular at the places of Q (the right sum |
| `chainChar` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:359 | def | 44 | For a tame character ϑ and a natural number j, the character μ_j⁰ϑ^j of U(1)(𝔸), used for lift j of a chain. |
| `goodLift` | ThetaLift.SingleLifts.TwistGoodLifts:29 | def | 43 | The theta lift `New.Data.singleLift` for the tame character `ϑ` and index `j`, restricted to the good forms. |
| `CriticalPair.ratio` | NumberTheory.LValues.TwistRatio.CriticalPairRatio:27 | def | 39 | For a pair `p = (ν, z)`, a tame character `ϑ` and a sign `s` (by default `1`), the ratio `｜L(z, (ν ϑ^s)⁻¹)｜ / ｜L(z, ν⁻¹)｜`, as a complex number. |
| `NodeFamily` | LowerBound.GridPaths.PathData:551 | def | 38 | An invertible matrix modulo `𝔪` for each node. |
| `lastLevelChar` | ThetaLift.LowerRow.RowChain:377 | def | 37 | The character of the level on Y_m: k ↦ ∏_w ∏_{l<m} ψ_{l,w}(det k_w^{(l+1)}), where w runs over all level places (the chosen ones above p₀, p₁ and those of Q), k_w^{(l+1)} is the diagonal block l + 1 of the component k_w (`New.blockHom`) and |
| `Rows.splittingV` | LowerBound.ComparisonOperators.GluingData:148 | def | 36 | The splitting `V_j = V″ ⊕ V°` of the basis, for the pair `descentPair ϑ j`. |
| `Corner.IsTurn` | LowerBound.AuxiliaryForms.TurnedPathData:86 | inductive | 35 | The conditions under which the corner is a turn of a path whose other edges are `w`, for the twist `ϑ`. |

### 4. ひねりに依存する宣言（推移的）：1100（New 1100、New 全体 11976 の 9%）

| フォルダ | フォルダの宣言 | うち依存する | 割合（%） |
|---|---:|---:|---:|
| `LowerBound.AuxiliaryForms` | 360 | 200 | 56 |
| `LowerBound.ComparisonOperators` | 162 | 110 | 68 |
| `LowerBound.ChainDeterminants` | 149 | 86 | 58 |
| `LowerBound.RegularFamily` | 188 | 74 | 39 |
| `UpperBound.Seesaw` | 105 | 68 | 65 |
| `LowerBound.GridPaths` | 160 | 66 | 41 |
| `ThetaLift.UpperRow` | 147 | 63 | 43 |
| `ThetaLift.LowerRow` | 68 | 54 | 79 |
| `ThetaLift.PairLifts` | 165 | 51 | 31 |
| `LowerBound.ComparisonGeometry` | 187 | 46 | 25 |
| `LowerBound.CarrierForms` | 64 | 41 | 64 |
| `ThetaLift.SingleLifts` | 46 | 37 | 80 |
| `NumberTheory.Fields` | 783 | 36 | 5 |
| `LowerBound.HeckeValues` | 67 | 32 | 48 |
| `LowerBound.Chain` | 31 | 28 | 90 |
| `UpperBound.Divisibility` | 92 | 23 | 25 |
| `AutomorphicForm.Levels` | 40 | 21 | 52 |
| `NumberTheory.LValues` | 20 | 8 | 40 |
| `UpperBound.Size` | 21 | 6 | 29 |
| `PoincareMap.LocalDensities` | 800 | 0 | 0 |
| `ThetaLift.EdgePairs` | 262 | 0 | 0 |
| `JetEstimates.Divisibility` | 80 | 0 | 0 |
| `ThetaFunction.SpaceTheta` | 79 | 0 | 0 |
| `ElementaryDivisors.Averaging` | 56 | 0 | 0 |
| `PoincareMap.RemainingTerms` | 670 | 0 | 0 |
| `GoodTwists.Denominators` | 111 | 0 | 0 |
| `GoodTwists.AuxiliaryHecke` | 141 | 0 | 0 |
| `NumberTheory.Size` | 132 | 0 | 0 |
| `Exchange.MatchedFunctions` | 85 | 0 | 0 |
| `BesselPoincare.FrameMass` | 21 | 0 | 0 |
| `ThetaLift.DescentPair` | 192 | 0 | 0 |
| `ThetaLift.Chains` | 86 | 0 | 0 |
| `LinearAlgebra.LeviSchur` | 85 | 0 | 0 |
| `GoodTwists.Selmer` | 463 | 0 | 0 |
| `PoincareMap.MainTerm` | 256 | 0 | 0 |
| `YoungDiagram.Weights` | 56 | 0 | 0 |
| `GoodTwists.LiftRepresentations` | 244 | 0 | 0 |
| `PoincareMap.Data` | 250 | 0 | 0 |
| `GoodTwists.Lifting` | 476 | 0 | 0 |
| `Exchange.EqualRankPeriod` | 47 | 0 | 0 |
| `Setting.FieldTower` | 40 | 0 | 0 |
| `GoodTwists.LocalLoss` | 69 | 0 | 0 |
| `PoincareMap.RealPlace` | 425 | 0 | 0 |
| `AutomorphicForm.Spaces` | 88 | 0 | 0 |
| `JetEstimates.Sharpness` | 78 | 0 | 0 |
| `Exchange.TopOfTower` | 138 | 0 | 0 |
| `ElementaryDivisors.DeepForms` | 42 | 0 | 0 |
| `PoincareMap.Terms` | 498 | 0 | 0 |
| `LinearAlgebra.HilbertSchmidt` | 25 | 0 | 0 |
| `YoungDiagram.Indices` | 26 | 0 | 0 |
| `PoincareMap.Series` | 130 | 0 | 0 |
| `GoodTwists.Ribet` | 157 | 0 | 0 |
| `YoungDiagram.General` | 51 | 0 | 0 |
| `GoodTwists.PrimeTriangles` | 151 | 0 | 0 |
| `ProductFormula.Colength` | 20 | 0 | 0 |
| `Exchange.PlaneDescent` | 39 | 0 | 0 |
| `PoincareMap.Abstract` | 36 | 0 | 0 |
| `DiscreteSeries.Laplace` | 72 | 0 | 0 |
| `ThetaFunction.Galois` | 28 | 0 | 0 |
| `AutomorphicForm.SourceForms` | 96 | 0 | 0 |
| `NumberTheory.Zeros` | 38 | 0 | 0 |
| `Setting.Magnitudes` | 94 | 0 | 0 |
| `ElementaryDivisors.Setting` | 63 | 0 | 0 |
| `AutomorphicForm.FormSpaces` | 86 | 0 | 0 |
| `DiscreteSeries.StationaryPeriod` | 36 | 0 | 0 |
| `YoungDiagram.Parameters` | 57 | 0 | 0 |
| `ElementaryDivisors.BoundedDefect` | 24 | 0 | 0 |
| `ThetaLift.Kernels` | 37 | 0 | 0 |
| `LinearAlgebra.MinorNorm` | 28 | 0 | 0 |
| `Exchange.DefiniteSpace` | 60 | 0 | 0 |
| `ProductFormula.TwistedLattice` | 24 | 0 | 0 |
| `ThetaFunction.Bridge` | 36 | 0 | 0 |
| `LinearAlgebra.WeightedTriangleChains` | 33 | 0 | 0 |
| `PoincareMap.AmplitudeBlocks` | 52 | 0 | 0 |
| `BesselPoincare.LocalBesselSystems` | 28 | 0 | 0 |
| `AutomorphicForm.General` | 96 | 0 | 0 |
| `Setting.AdmissibleData` | 84 | 0 | 0 |
| `Exchange.Squares` | 94 | 0 | 0 |
| `ThetaFunction.CurveTheta` | 87 | 0 | 0 |
| `DiscreteSeries.Positions` | 106 | 0 | 0 |
| `ThetaFunction.General` | 64 | 0 | 0 |
| `LowerBound.FalseLifts` | 156 | 0 | 0 |
| `NumberTheory.Polynomials` | 32 | 0 | 0 |
| `DiscreteSeries.LaplaceMethod` | 22 | 0 | 0 |
| `ThetaFunction.LeastValuation` | 61 | 0 | 0 |
| `ElementaryDivisors.Pieri` | 86 | 0 | 0 |
| `BesselPoincare.LevelAndVolume` | 26 | 0 | 0 |
| `YoungDiagram.GridNodes` | 26 | 0 | 0 |
| `DiscreteSeries.Minors` | 83 | 0 | 0 |
| `ElementaryDivisors.General` | 50 | 0 | 0 |
| `Setting.FieldsAndPlaces` | 28 | 0 | 0 |
| `ThetaFunction.ThetaProducts` | 45 | 0 | 0 |
| `ElementaryDivisors.Pairing` | 28 | 0 | 0 |
| `LinearAlgebra.InterlacingGeometry` | 29 | 0 | 0 |
| `ThetaFunction.JetScale` | 21 | 0 | 0 |

### 5. 主な部品とひねり

| 部品 | 宣言 | 主張に現れる | 直接使う | 閉包に入る | 閉包の中で直接使う宣言 |
|---|---:|---:|---:|---:|---:|
| 主不等式 | `star_inequality` |  | ○ | ○ | 936 |
| A(a) 短い保型形式 | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | ○ | ○ | ○ | 74 |
| A(b) 指数 | `targetIndexNorm_projectedPoincare_le` | ○ | ○ | ○ | 143 |
| B 十分な数 | `exists_few_translates_finrank_map_ge` |  |  |  | 0 |
| シーソー恒等式 | `seesaw_identity` |  | ○ | ○ | 128 |
| 合成持ち上げの大きさ | `weylNormSq_compositeLift_le` |  |  | ○ | 34 |
| 合成持ち上げの整除性 | `localSourceModule_spec` | ○ | ○ | ○ | 97 |
| 下界 C | `integral_forms_long_of_targetIndexNorm_le` | ○ | ○ | ○ | 753 |
| 素数ごとのひねり（積公式） | `norm_padic_mul_det_gram_one_le_of_volume_mul_eq` |  |  |  | 0 |
| 体積の比 | `norm_padic_normalizedChainVolumeReciprocal_le` | ○ | ○ | ○ | 23 |
| 一本の持ち上げの体積の比 | `norm_padic_normalizedLiftVolumeReciprocal_le` | ○ | ○ | ○ | 45 |
| 主な組の L 値の比 | `norm_padic_normalizedMainPairReciprocal_le` | ○ | ○ | ○ | 65 |
| 良いひねりの族 | `exists_isRegularFamily` | ○ | ○ | ○ | 159 |
| 補助の保型形式 | `span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` | ○ | ○ | ○ | 380 |
| ① 大きさの上界 | `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` |  |  |  | 0 |
| ② 大きさ ＝ L 値 | `log_norm_map_norm_sq_normalizedPairLift_sub_eq` |  |  | ○ | 17 |
| ⓪ 正規形（多変数） | `hasNormalForm_atRoot` |  |  |  | 0 |
| ③ 付値の下界 | `norm_schurJet_jetSeries_le_of_charges` |  |  |  | 0 |
| ④ 鋭さ | `sharpnessVacuumScale_spec` |  |  |  | 0 |

