## grh-snapshot：ひねりの位置

### 1. 芯の宣言

| 宣言 | 場所 | 種類 | 注記 | docstring の最初の文 | 直接使う宣言 |
|---|---:|---:|---:|---:|---:|
| `TameChar` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:267 | inductive | U(1) のアデールの、重さ 0 の保型指標で、有限個の素点の集合 Q の外で分岐の部分が自明なもの。自明な指標を含む | A character of U(1)(𝔸) of weight 0 whose tame part is supported on a finite set Q of places. | 431 |
| `Twist` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:289 | inductive | そのうち、Q のどの素点でも実際に分岐しているもの（ひねり） | A twist: a tame character (`New.Data.TameChar`) whose tame part is non-trivial at every place of its set Q. | 204 |
| `MFoldTwist` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:380 | inductive | そのうち、1 ≤ n ≤ m の冪がどれも Q で分岐しているもの（m 重のひねり）。鎖の j 本目に ϑ^j を使うため | An m-fold twist: a twist ϑ whose tame part has `tamePart w ^ n ≠ 1` for all w in Q and 1 ≤ n ≤ m. | 390 |

### 2. ひねりを直接使う宣言：926（主張・型に出る 870、中身だけ 56）

種類ごと：thm 667、def 246、inductive 13

| フォルダ | 使う宣言 | うち主張に出る |
|---|---:|---:|
| `LowerBound.AuxiliaryForms` | 181 | 172 |
| `LowerBound.ChainDeterminants` | 85 | 80 |
| `LowerBound.ComparisonOperators` | 79 | 67 |
| `UpperBound.Seesaw` | 65 | 63 |
| `LowerBound.GridPaths` | 62 | 61 |
| `LowerBound.RegularFamily` | 60 | 55 |
| `NumberTheory.Fields` | 33 | 33 |
| `LowerBound.CarrierForms` | 31 | 28 |
| `ThetaLift.HeckeValues` | 29 | 26 |
| `LowerBound.Chain` | 28 | 27 |
| `ThetaLift.Chain` | 28 | 28 |
| `ThetaLift.RowChain` | 28 | 28 |
| `UpperBound.Divisibility` | 22 | 22 |
| `ThetaLift.Norms` | 20 | 20 |
| `LowerBound.ComparisonGeometry` | 19 | 7 |
| `ThetaLift.RowLiftData` | 18 | 18 |
| `LowerBound.HeckeValues` | 17 | 16 |
| `AutomorphicForm.Levels` | 16 | 16 |
| `ThetaLift.ColumnLiftData` | 16 | 16 |
| `ThetaLift.ChainDatumExpansion` | 11 | 11 |
| `GoodTwists.Statement` | 10 | 10 |
| `ThetaLift.PairLifts` | 9 | 9 |
| `NumberTheory.LValues` | 8 | 8 |
| `LowerBound.AuxiliaryFormSpanning` | 6 | 6 |
| `ThetaLift.RamifiedLiftVanishing` | 5 | 5 |
| `ThetaLift.TargetLattice` | 5 | 5 |
| `UpperBound.ProjectedPoincareIndex` | 5 | 4 |
| `ThetaLift.GoodLifts` | 5 | 5 |
| `GoodTwists.LiftRepresentations` | 5 | 5 |
| `NumberTheory.Twist` | 4 | 4 |
| `UpperBound.ProjectedPoincareNorm` | 2 | 2 |
| `LowerBound.LiftDeterminantHeight` | 2 | 2 |
| `AutomorphicForm.ChosenLevelPlaces` | 2 | 2 |
| `LowerBound.ChainDeterminantHeight` | 2 | 2 |
| `ThetaLift.GoodProjectionLifts` | 2 | 2 |
| `MainInequality.MainInequality` | 1 | 0 |
| `UpperBound.TheoremASpanning` | 1 | 1 |
| `LowerBound.TwistRatios` | 1 | 1 |
| `ThetaLift.RankTwistSpaceCharacter` | 1 | 1 |
| `LowerBound.TheoremC` | 1 | 1 |
| `UpperBound.ProjectedPoincare` | 1 | 1 |

### 3. ひねりを引数や値に持つ定義：242（使う宣言が多い順に 30 個）

| 定義 | 場所 | 種類 | 使う宣言 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `Twist.toTameChar` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:291 | def | 301 |  |
| `TameChar.Q` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:274 | def | 186 |  |
| `TameChar.normQ` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:286 | def | 163 | The product of the norms of the places in the finite set Q of the tame character ϑ. |
| `gridModulus` | LowerBound.GridPaths.PathData:132 | def | 156 | The modulus `ϖ^{natB} Q` of the twist `ϑ`: the product of the chosen places to the power `D.natB`, times the product of the places of `ϑ`. |
| `levelPlaces` | AutomorphicForm.Levels.TwistLevels:41 | def | 155 | The system of places (`New.LevelPlaces`) formed by the chosen places above p₀, p₁ and the places of the modulus Q of ϑ. |
| `descentPair` | ThetaLift.RowLiftData:65 | def | 152 | The j-th descent pair (`New.DescentPair`) for ϑ: W = W_j of rank r, V = I_{r+t}, the character μ_j⁰ϑ of weight −w_j, and the places `New.Data.levelPlaces`. |
| `MFoldTwist.toTwist` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:382 | def | 140 |  |
| `TameChar.toAutChar` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:272 | def | 114 |  |
| `instOneTwist` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:295 | def | 99 | The trivial twist, with empty set Q and trivial tame part. |
| `EdgeTuple` | LowerBound.GridPaths.PathData:541 | def | 98 | A matrix modulo `𝔪` for each pair of nodes, where `𝔪` is `New.Data.gridModulus` of the twist `ϑ`. |
| `TameChar.one` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:310 | def | 93 | The trivial character, as a tame character with empty set Q and trivial tame part. |
| `twistModulus` | AutomorphicForm.Levels.TwistLevels:59 | def | 84 | The modulus `ϖ^c Q` if `b` is `true` (the default) and `ϖ^c` if `b` is `false`. |
| `instOneMFoldTwist` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:390 | def | 83 | The trivial twist is an m-fold twist, since its set Q is empty. |
| `TameChar.tamePart` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:276 | def | 80 |  |
| `triangleModulus` | LowerBound.GridPaths.PathData:164 | def | 63 | The modulus at the nodes `(0, b)` of grid `z` (the triangle of that grid), used for the transposed lifts `New.Data.pointTransposedLift` between them: `𝔪₀ = ϖ Q`, with `Q` the product of the places of `ϑ`, if `z` is false, and `𝔟 = ϖ ^ D.nat |
| `levelY` | AutomorphicForm.Levels.TwistLevels:86 | def | 62 | The subgroup of the lattice stabiliser K₀ for Y_j of elements reducing to 1 at every level place: the chosen places and the places of the modulus Q of ϑ. |
| `TameChar.pow` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:369 | def | 62 | For a tame character ϑ and a natural number n, the tame character ϑⁿ, with the same set Q and tame part `ϑ.tamePart ^ n`. |
| `gridChar` | LowerBound.GridPaths.PathData:239 | def | 55 | The character of U(1)(𝔸) of an edge of index `l` at an end of index type `n`. |
| `liftChar` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:341 | def | 53 | For a tame character ϑ and a natural number j, the character μ_j⁰ϑ of U(1)(𝔸). |
| `liftTamePart` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:344 | def | 53 | The family of residue field characters ω_w^j ψ_w, with ω = `D.chiMLocal` and ψ = `ϑ.tamePart`; it is the tame part of μ_j⁰ϑ. |
| `liftKernel` | ThetaLift.ColumnLiftData:495 | def | 53 | The theta kernel of lift j + 1, for a character ϑ of U(1)(𝔸) of weight 0 with given tame part (`New.Data.TameChar`). |
| `CriticalPair.lValueData` | ThetaLift.HeckeValues.CharacterLiftNorm:94 | def | 52 | The lift data `New.LValueData` for the pair `p = (ν, z)` twisted by the tame character `ϑ`, when `n` has `2 z ≥ 4` elements: the chosen places together with the set `Q` of `ϑ`, the row lengths `c τ - z` and the character `ν ϑ`. |
| `lastResidueLevel` | ThetaLift.RowChain:177 | def | 51 | The group of reductions that cuts out the level on Y_m: the families in ∏_w GL(Y_m mod w), w over the level places, that are 1 at the chosen places above p₀, p₁ (the left summand) and block upper triangular at the places of Q (the right sum |
| `chainChar` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:386 | def | 44 | For a tame character ϑ and a natural number j, the character μ_j⁰ϑ^j of U(1)(𝔸), used for lift j of a chain. |
| `goodLift` | ThetaLift.GoodLifts.TwistGoodLifts:28 | def | 39 | The theta lift `New.Data.singleLift` for the tame character `ϑ` and index `j`, restricted to the good forms. |
| `lastLevelChar` | ThetaLift.RowChain:406 | def | 37 | The character of the level on Y_m: k ↦ ∏_w ∏_{l<m} ψ_{l,w}(det k_w^{(l+1)}), where w runs over all level places (the chosen ones above p₀, p₁ and those of Q), k_w^{(l+1)} is the diagonal block l + 1 of the component k_w (`New.blockHom`) and |
| `NodeFamily` | LowerBound.GridPaths.PathData:546 | def | 36 | An invertible matrix modulo `𝔪` for each node. |
| `Rows.splittingV` | LowerBound.ComparisonOperators.GluingData:147 | def | 36 | The splitting `V_j = V″ ⊕ V°` of the basis, for the pair `descentPair ϑ j`. |
| `Corner.IsTurn` | LowerBound.AuxiliaryForms.TurnedPathData:86 | inductive | 35 | The conditions under which the corner is a turn of a path whose other edges are `w`, for the twist `ϑ`. |
| `triangleGLCard` | LowerBound.GridPaths.PathData:253 | def | 32 | The order of the general linear group of the node `(0, n)` modulo `triangleModulus z ϑ`. |

### 4. ひねりに依存する宣言（推移的）：1068（New 1068、New 全体 11674 の 9%）

| フォルダ | フォルダの宣言 | うち依存する | 割合（%） |
|---|---:|---:|---:|
| `LowerBound.AuxiliaryForms` | 359 | 199 | 55 |
| `LowerBound.ComparisonOperators` | 162 | 110 | 68 |
| `LowerBound.ChainDeterminants` | 148 | 88 | 59 |
| `UpperBound.Seesaw` | 93 | 68 | 73 |
| `LowerBound.GridPaths` | 155 | 64 | 41 |
| `LowerBound.RegularFamily` | 127 | 60 | 47 |
| `LowerBound.ComparisonGeometry` | 186 | 46 | 25 |
| `LowerBound.CarrierForms` | 64 | 41 | 64 |
| `ThetaLift.HeckeValues` | 136 | 36 | 26 |
| `NumberTheory.Fields` | 670 | 35 | 5 |
| `ThetaLift.Chain` | 82 | 29 | 35 |
| `ThetaLift.RowChain` | 38 | 29 | 76 |
| `LowerBound.Chain` | 31 | 28 | 90 |
| `ThetaLift.Norms` | 85 | 24 | 28 |
| `UpperBound.Divisibility` | 75 | 22 | 29 |
| `LowerBound.HeckeValues` | 43 | 19 | 44 |
| `AutomorphicForm.Levels` | 78 | 18 | 23 |
| `ThetaLift.RowLiftData` | 29 | 18 | 62 |
| `ThetaLift.ColumnLiftData` | 55 | 16 | 29 |
| `ThetaLift.ChainDatumExpansion` | 29 | 11 | 38 |
| `NumberTheory.LValues` | 20 | 8 | 40 |
| `GoodTwists.LiftRepresentations` | 260 | 5 | 2 |
| `PoincareMap.LocalDensities` | 793 | 0 | 0 |
| `ThetaLift.EdgePairs` | 245 | 0 | 0 |
| `JetEstimates.Divisibility` | 82 | 0 | 0 |
| `ThetaFunction.Vacuum` | 255 | 0 | 0 |
| `ElementaryDivisors.FrobeniusFactors` | 42 | 0 | 0 |
| `PoincareMap.RemainingTerms` | 561 | 0 | 0 |
| `GoodTwists.Denominators` | 106 | 0 | 0 |
| `GoodTwists.FirstOrder` | 439 | 0 | 0 |
| `NumberTheory.Size` | 124 | 0 | 0 |
| `Exchange.MatchedFunctions` | 82 | 0 | 0 |
| `BesselPoincare.FrameMass` | 21 | 0 | 0 |
| `Lattice.TwistedLatticeIndex` | 37 | 0 | 0 |
| `ThetaLift.AuxiliaryPair` | 93 | 0 | 0 |
| `GoodTwists.Selmer` | 464 | 0 | 0 |
| `PoincareMap.MainTerm` | 255 | 0 | 0 |
| `YoungDiagram.WeightParameters` | 32 | 0 | 0 |
| `PoincareMap.Data` | 248 | 0 | 0 |
| `GoodTwists.Lifting` | 480 | 0 | 0 |
| `Lattice.Sublattices` | 108 | 0 | 0 |
| `Exchange.EqualRankPeriod` | 43 | 0 | 0 |
| `Setting.FieldTower` | 40 | 0 | 0 |
| `GoodTwists.LocalLoss` | 68 | 0 | 0 |
| `ThetaLift.Descent` | 44 | 0 | 0 |
| `PoincareMap.RealPlace` | 420 | 0 | 0 |
| `Lattice.GradedLattices` | 23 | 0 | 0 |
| `Exchange.TopOfTower` | 135 | 0 | 0 |
| `PoincareMap.Terms` | 495 | 0 | 0 |
| `ElementaryDivisors.DeepForms` | 47 | 0 | 0 |
| `LinearAlgebra.HilbertSchmidt` | 25 | 0 | 0 |
| `GoodTwists.LocalExponents` | 31 | 0 | 0 |
| `PoincareMap.Series` | 127 | 0 | 0 |
| `ThetaFunction.FormalGroup` | 271 | 0 | 0 |
| `Lattice.Colength` | 20 | 0 | 0 |
| `Exchange.PlaneDescent` | 39 | 0 | 0 |
| `PoincareMap.Abstract` | 34 | 0 | 0 |
| `DiscreteSeries.Laplace` | 72 | 0 | 0 |
| `AutomorphicForm.RamifiedSourceForms` | 53 | 0 | 0 |
| `NumberTheory.Zeros` | 35 | 0 | 0 |
| `Setting.Magnitudes` | 94 | 0 | 0 |
| `Lattice.StandardLines` | 33 | 0 | 0 |
| `ElementaryDivisors.TwistingData` | 40 | 0 | 0 |
| `YoungDiagram.LiftIndicesAndLabels` | 39 | 0 | 0 |
| `DiscreteSeries.StationaryPeriod` | 36 | 0 | 0 |
| `ElementaryDivisors.LeviSchurAlgebra` | 35 | 0 | 0 |
| `ElementaryDivisors.DefectLatticePoints` | 30 | 0 | 0 |
| `JetEstimates.Sharpness` | 62 | 0 | 0 |
| `ThetaLift.AdmissibleTranslateCombinations` | 42 | 0 | 0 |
| `Exchange.DefiniteSpace` | 57 | 0 | 0 |
| `PoincareMap.AmplitudeBlocks` | 45 | 0 | 0 |
| `BesselPoincare.LocalBesselSystems` | 29 | 0 | 0 |
| `Setting.AdmissibleData` | 84 | 0 | 0 |
| `Exchange.Squares` | 94 | 0 | 0 |
| `DiscreteSeries.Positions` | 106 | 0 | 0 |
| `LowerBound.FalseLifts` | 154 | 0 | 0 |
| `YoungDiagram.InsertBlock` | 41 | 0 | 0 |
| `ElementaryDivisors.LargeDegreeBounds` | 21 | 0 | 0 |
| `DiscreteSeries.LaplaceMethod` | 22 | 0 | 0 |
| `AutomorphicForm.Spaces` | 25 | 0 | 0 |
| `AutomorphicForm.HeckeEigensystems` | 46 | 0 | 0 |
| `ElementaryDivisors.RootSubstitutions` | 58 | 0 | 0 |
| `BesselPoincare.LevelAndVolume` | 26 | 0 | 0 |
| `YoungDiagram.GridNodes` | 27 | 0 | 0 |
| `ThetaLift.LiftLawsModuloN` | 24 | 0 | 0 |
| `DiscreteSeries.Minors` | 83 | 0 | 0 |
| `AutomorphicForm.HeckeEdges` | 43 | 0 | 0 |
| `ElementaryDivisors.RootLemma` | 25 | 0 | 0 |
| `Setting.FieldsAndPlaces` | 28 | 0 | 0 |
| `ElementaryDivisors.Edges` | 30 | 0 | 0 |
| `ElementaryDivisors.PieriCone` | 25 | 0 | 0 |

### 5. 主な部品とひねり

| 部品 | 宣言 | 主張に現れる | 直接使う | 閉包に入る | 閉包の中で直接使う宣言 |
|---|---:|---:|---:|---:|---:|
| 主不等式 | `star_inequality` |  | ○ | ○ | 909 |
| A(a) 短い保型形式 | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | ○ | ○ | ○ | 73 |
| A(b) 指数 | `signedIndexAtLe_projectedPoincare` | ○ | ○ | ○ | 142 |
| B 十分な数 | `exists_few_translates_finrank_map_ge` |  |  |  | 0 |
| シーソー恒等式 | `seesaw_identity` |  | ○ | ○ | 127 |
| 合成持ち上げの大きさ | `weylNormSq_compositeLift_le` |  |  | ○ | 34 |
| 合成持ち上げの整除性 | `localSourceModule_spec` | ○ | ○ | ○ | 96 |
| 下界 C | `integral_forms_long_of_signedIndexAtLe` | ○ | ○ | ○ | 729 |
| 素数ごとのひねり（積公式） | `covolume_add_index_nonneg_of_signedIndexAtLe` |  |  |  | 0 |
| 体積の比 | `heightLe_chainDeterminant_one_div` | ○ | ○ | ○ | 202 |
| 一本の持ち上げの体積の比 | `heightLe_liftDeterminant_ratio` | ○ | ○ | ○ | 249 |
| 主な組の L 値の比 | `heightLe_inv_ratio` | ○ | ○ | ○ | 93 |
| 良いひねりの族 | `exists_isRegularFamily` | ○ | ○ | ○ | 154 |
| 補助の保型形式 | `span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` | ○ | ○ | ○ | 377 |
| ① 大きさの上界 | `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` |  |  |  | 0 |
| ② 大きさ ＝ L 値 | `exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize` |  |  | ○ | 17 |
| ⓪ 正規形（多変数） | `hasNormalForm_atRoot` |  |  |  | 0 |
| ③ 付値の下界 | `norm_schurJet_jetSeries_le_of_charges` |  |  |  | 0 |
| ④ 鋭さ | `sharpnessVacuumScale_spec` |  |  |  | 0 |

