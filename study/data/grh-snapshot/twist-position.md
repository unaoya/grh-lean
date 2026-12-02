## grh-snapshot：ひねりの位置

### 1. 芯の宣言

| 宣言 | 場所 | 種類 | 注記 | docstring の最初の文 | 直接使う宣言 |
|---|---:|---:|---:|---:|---:|
| `TameChar` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:262 | inductive | U(1) のアデールの、重さ 0 の保型指標で、有限個の素点の集合 Q の外で分岐の部分が自明なもの。自明な指標を含む | A character of U(1)(𝔸) of weight 0 whose tame part is supported on a finite set Q of places. | 418 |
| `Twist` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:284 | inductive | そのうち、Q のどの素点でも実際に分岐しているもの（ひねり） | A twist: a tame character (`New.Data.TameChar`) whose tame part is non-trivial at every place of its set Q. | 251 |
| `MFoldTwist` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:375 | inductive | そのうち、1 ≤ n ≤ m の冪がどれも Q で分岐しているもの（m 重のひねり）。鎖の j 本目に ϑ^j を使うため | An m-fold twist: a twist ϑ whose tame part has `tamePart w ^ n ≠ 1` for all w in Q and 1 ≤ n ≤ m. | 384 |

### 2. ひねりを直接使う宣言：964（主張・型に出る 906、中身だけ 58）

種類ごと：thm 704、def 245、inductive 15

| フォルダ | 使う宣言 | うち主張に出る |
|---|---:|---:|
| `LowerBound.AuxiliaryForms` | 177 | 168 |
| `LowerBound.Chain` | 159 | 152 |
| `LowerBound.ComparisonOperator` | 95 | 74 |
| `UpperBound.Seesaw` | 62 | 62 |
| `GoodTwists.GaloisRepresentations` | 41 | 39 |
| `NumberTheory.Fields` | 33 | 33 |
| `GoodTwists.Selmer` | 32 | 29 |
| `GoodTwists.FirstOrder` | 29 | 29 |
| `ThetaLift.Chain` | 28 | 28 |
| `LowerBound.ComparisonHeights` | 28 | 26 |
| `ThetaLift.RowChain` | 28 | 28 |
| `ThetaLift.Norms` | 20 | 20 |
| `ThetaLift.RowLiftData` | 18 | 18 |
| `LowerBound.HeckeValues` | 17 | 16 |
| `ThetaLift.HeckeValues` | 17 | 17 |
| `UpperBound.Divisibility` | 16 | 16 |
| `AutomorphicForm.Levels` | 16 | 16 |
| `ThetaLift.ColumnLiftData` | 16 | 16 |
| `GoodTwists.Statement` | 15 | 15 |
| `ThetaLift.ChainDatumExpansion` | 11 | 11 |
| `LowerBound.Multiplicities` | 11 | 11 |
| `LowerBound.ComparisonData` | 10 | 4 |
| `LowerBound.Twist` | 10 | 10 |
| `GoodTwists.FitTwistsExist` | 9 | 8 |
| `ThetaLift.PairLifts` | 9 | 9 |
| `NumberTheory.LValues` | 9 | 9 |
| `JetEstimates.AlgebraicPartIntegrality` | 6 | 5 |
| `ThetaLift.RamifiedLiftVanishing` | 5 | 5 |
| `ThetaLift.TargetLattice` | 5 | 5 |
| `UpperBound.ProjectedPoincareIndex` | 5 | 4 |
| `ThetaLift.GoodLifts` | 5 | 5 |
| `NumberTheory.Twist` | 4 | 4 |
| `JetEstimates.Kernels` | 2 | 2 |
| `UpperBound.ProjectedPoincareNorm` | 2 | 2 |
| `AutomorphicForm.ChosenLevelPlaces` | 2 | 2 |
| `ThetaLift.GoodProjectionLifts` | 2 | 2 |
| `UpperBound.ProjectedPoincare` | 2 | 1 |
| `JetEstimates.Divisibility` | 2 | 2 |
| `JetEstimates.HeckeValues` | 2 | 0 |
| `MainInequality` | 1 | 0 |
| `UpperBound.TheoremASpanning` | 1 | 1 |
| `LowerBound.TwistRatios` | 1 | 1 |
| `ThetaLift.RankTwistSpaceCharacter` | 1 | 1 |

### 3. ひねりを引数や値に持つ定義：243（使う宣言が多い順に 30 個）

| 定義 | 場所 | 種類 | 使う宣言 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `Twist.toTameChar` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:286 | def | 320 |  |
| `TameChar.Q` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:269 | def | 190 |  |
| `TameChar.normQ` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:281 | def | 159 | The product of the norms of the places in the finite set Q of the tame character ϑ. |
| `gridModulus` | LowerBound.Chain.PathData:121 | def | 154 | The modulus `ϖ^{natB} Q` of the twist `ϑ`: the product of the chosen places to the power `D.natB`, times the product of the places of `ϑ`. |
| `levelPlaces` | AutomorphicForm.Levels.TwistLevels:41 | def | 153 | The system of places (`New.LevelPlaces`) formed by the chosen places above p₀, p₁ and the places of the modulus Q of ϑ. |
| `descentPair` | ThetaLift.RowLiftData:65 | def | 149 | The j-th descent pair (`New.DescentPair`) for ϑ: W = W_j of rank r, V = I_{r+t}, the character μ_j⁰ϑ of weight −w_j, and the places `New.Data.levelPlaces`. |
| `MFoldTwist.toTwist` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:377 | def | 138 |  |
| `TameChar.toAutChar` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:267 | def | 108 |  |
| `EdgeTuple` | LowerBound.Chain.PathData:518 | def | 98 | A matrix modulo `𝔪` for each pair of nodes, where `𝔪` is `New.Data.gridModulus` of the twist `ϑ`. |
| `instOneTwist` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:290 | def | 91 | The trivial twist, with empty set Q and trivial tame part. |
| `TameChar.one` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:305 | def | 89 | The trivial character, as a tame character with empty set Q and trivial tame part. |
| `twistModulus` | AutomorphicForm.Levels.TwistLevels:59 | def | 87 | The modulus `ϖ^c Q` if `b` is `true` (the default) and `ϖ^c` if `b` is `false`. |
| `TameChar.tamePart` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:271 | def | 83 |  |
| `instOneMFoldTwist` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:385 | def | 79 | The trivial twist is an m-fold twist, since its set Q is empty. |
| `triangleModulus` | LowerBound.Chain.PathData:147 | def | 61 | The modulus at the nodes `(0, b)` of grid `z` (the triangle of that grid), used for the transposed lifts `New.Data.pointTransposedLift` between them: `𝔪₀ = ϖ Q`, with `Q` the product of the places of `ϑ`, if `z` is false, and `𝔟 = ϖ ^ D.nat |
| `levelY` | AutomorphicForm.Levels.TwistLevels:86 | def | 58 | The subgroup of the lattice stabiliser K₀ for Y_j of elements reducing to 1 at every level place: the chosen places and the places of the modulus Q of ϑ. |
| `TameChar.pow` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:364 | def | 56 | For a tame character ϑ and a natural number n, the tame character ϑⁿ, with the same set Q and tame part `ϑ.tamePart ^ n`. |
| `gridChar` | LowerBound.Chain.PathData:221 | def | 55 | The character of U(1)(𝔸) of an edge of index `l` at an end of index type `n`. |
| `liftKernel` | ThetaLift.ColumnLiftData:495 | def | 54 | The theta kernel of lift j + 1, for a character ϑ of U(1)(𝔸) of weight 0 with given tame part (`New.Data.TameChar`). |
| `liftTamePart` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:339 | def | 53 | The family of residue field characters ω_w^j ψ_w, with ω = `D.chiMLocal` and ψ = `ϑ.tamePart`; it is the tame part of μ_j⁰ϑ. |
| `chainChar` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:381 | def | 53 | For a tame character ϑ and a natural number j, the character μ_j⁰ϑ^j of U(1)(𝔸), used for lift j of a chain. |
| `Selmer.IsLiftSetting` | GoodTwists.GaloisRepresentations.SelmerHypotheses:583 | inductive | 51 | The descent pair `O` with the labels `c` is a lift setting for the twist `ϑ`. |
| `lastResidueLevel` | ThetaLift.RowChain:177 | def | 51 | The group of reductions that cuts out the level on Y_m: the families in ∏_w GL(Y_m mod w), w over the level places, that are 1 at the chosen places above p₀, p₁ (the left summand) and block upper triangular at the places of Q (the right sum |
| `CriticalPair.lValueData` | ThetaLift.HeckeValues.CharacterLiftNorm:93 | def | 49 | The lift data `New.LValueData` for the pair `p = (ν, z)` twisted by the tame character `ϑ`, when `n` has `2 z ≥ 4` elements: the chosen places together with the set `Q` of `ϑ`, the row lengths `c τ - z` and the character `ν ϑ`. |
| `liftChar` | NumberTheory.Fields.LiftWeightsLevelsAndTwists:336 | def | 41 | For a tame character ϑ and a natural number j, the character μ_j⁰ϑ of U(1)(𝔸). |
| `TameChar.invAvatar` | GoodTwists.GaloisRepresentations.SelmerHypotheses:140 | def | 39 | The ℓ-adic avatar, through ι, of the base change to E of ϑ⁻¹: a character of the absolute Galois group of E with values in ℚ̄_ℓ. |
| `goodLift` | ThetaLift.GoodLifts.TwistGoodLifts:28 | def | 39 | The theta lift `New.Data.singleLift` for the tame character `ϑ` and index `j`, restricted to the good forms. |
| `lastLevelChar` | ThetaLift.RowChain:406 | def | 37 | The character of the level on Y_m: k ↦ ∏_w ∏_{l<m} ψ_{l,w}(det k_w^{(l+1)}), where w runs over all level places (the chosen ones above p₀, p₁ and those of Q), k_w^{(l+1)} is the diagonal block l + 1 of the component k_w (`New.blockHom`) and |
| `NodeFamily` | LowerBound.Chain.PathData:523 | def | 36 | An invertible matrix modulo `𝔪` for each node. |
| `Corner.IsTurn` | LowerBound.AuxiliaryForms.Turns:122 | inductive | 35 | The conditions under which the corner is a turn of a path whose other edges are `w`, for the twist `ϑ`. |

### 4. ひねりに依存する宣言（推移的）：1104（New 1104、New 全体 11442 の 10%）

| フォルダ | フォルダの宣言 | うち依存する | 割合（%） |
|---|---:|---:|---:|
| `LowerBound.AuxiliaryForms` | 353 | 195 | 55 |
| `LowerBound.Chain` | 333 | 164 | 49 |
| `LowerBound.ComparisonOperator` | 349 | 140 | 40 |
| `UpperBound.Seesaw` | 88 | 65 | 74 |
| `GoodTwists.GaloisRepresentations` | 191 | 41 | 21 |
| `NumberTheory.Fields` | 625 | 35 | 6 |
| `LowerBound.ComparisonHeights` | 41 | 34 | 83 |
| `GoodTwists.Selmer` | 528 | 32 | 6 |
| `GoodTwists.FirstOrder` | 561 | 29 | 5 |
| `ThetaLift.Chain` | 44 | 29 | 66 |
| `ThetaLift.RowChain` | 38 | 29 | 76 |
| `LowerBound.ComparisonData` | 55 | 25 | 45 |
| `ThetaLift.Norms` | 78 | 24 | 31 |
| `ThetaLift.HeckeValues` | 117 | 20 | 17 |
| `LowerBound.HeckeValues` | 41 | 19 | 46 |
| `AutomorphicForm.Levels` | 76 | 18 | 24 |
| `ThetaLift.RowLiftData` | 29 | 18 | 62 |
| `UpperBound.Divisibility` | 26 | 16 | 62 |
| `ThetaLift.ColumnLiftData` | 55 | 16 | 29 |
| `ThetaLift.ChainDatumExpansion` | 29 | 11 | 38 |
| `GoodTwists.FitTwistsExist` | 22 | 9 | 41 |
| `JetEstimates.Divisibility` | 91 | 2 | 2 |
| `JetEstimates.Kernels` | 28 | 2 | 7 |
| `PoincareMap.LocalDensities` | 696 | 0 | 0 |
| `ThetaLift.EdgePairs` | 245 | 0 | 0 |
| `ThetaFunction.Vacuum` | 246 | 0 | 0 |
| `PoincareMap.Terms` | 786 | 0 | 0 |
| `ElementaryDivisors.FrobeniusFactors` | 42 | 0 | 0 |
| `PoincareMap.RemainingTerms` | 851 | 0 | 0 |
| `Spanning.MainTerm` | 250 | 0 | 0 |
| `NumberTheory.Size` | 124 | 0 | 0 |
| `Exchange.MatchingPartners` | 35 | 0 | 0 |
| `PoincareMap.PoincareSeries` | 227 | 0 | 0 |
| `Lattice.TwistedLattice` | 49 | 0 | 0 |
| `ThetaLift.AuxiliaryPair` | 93 | 0 | 0 |
| `YoungDiagram.Weights` | 59 | 0 | 0 |
| `GoodTwists.Lifting` | 480 | 0 | 0 |
| `Setting.FieldsAndPlaces` | 68 | 0 | 0 |
| `GoodTwists.LocalLoss` | 110 | 0 | 0 |
| `ThetaLift.Descent` | 43 | 0 | 0 |
| `PoincareMap.BesselFunctions` | 555 | 0 | 0 |
| `Lattice.GradedLattices` | 21 | 0 | 0 |
| `Exchange.LargeTriple` | 51 | 0 | 0 |
| `ElementaryDivisors.DeepForms` | 48 | 0 | 0 |
| `PoincareMap.Abstract` | 48 | 0 | 0 |
| `ThetaFunction.FormalGroup` | 270 | 0 | 0 |
| `Exchange.RealVectors` | 56 | 0 | 0 |
| `Lattice.Colength` | 20 | 0 | 0 |
| `Exchange.RemovingPlanes` | 22 | 0 | 0 |
| `AutomorphicForm.RamifiedSourceForms` | 47 | 0 | 0 |
| `NumberTheory.Zeros` | 35 | 0 | 0 |
| `Setting.Magnitudes` | 93 | 0 | 0 |
| `Lattice.StandardLines` | 33 | 0 | 0 |
| `ElementaryDivisors.TwistingData` | 40 | 0 | 0 |
| `YoungDiagram.LiftIndicesAndLabels` | 34 | 0 | 0 |
| `ElementaryDivisors.LeviSchurAlgebra` | 35 | 0 | 0 |
| `Exchange.StableSpacesStandardData` | 24 | 0 | 0 |
| `LowerBound.Exchange` | 89 | 0 | 0 |
| `YoungDiagram.Parameters` | 71 | 0 | 0 |
| `ElementaryDivisors.DefectLatticePoints` | 30 | 0 | 0 |
| `JetEstimates.Sharpness` | 57 | 0 | 0 |
| `ThetaLift.AdmissibleTranslateCombinations` | 42 | 0 | 0 |
| `Exchange.ExplicitMatching` | 41 | 0 | 0 |
| `Spanning.LocalDensities` | 90 | 0 | 0 |
| `PoincareMap.SecondMoment` | 45 | 0 | 0 |
| `Exchange.TheoremForPartners` | 33 | 0 | 0 |
| `Setting.AdmissibleData` | 84 | 0 | 0 |
| `Exchange.ConeImage` | 25 | 0 | 0 |
| `YoungDiagram.InsertBlock` | 41 | 0 | 0 |
| `ElementaryDivisors.LargeDegreeBounds` | 21 | 0 | 0 |
| `AutomorphicForm.Spaces` | 25 | 0 | 0 |
| `LowerBound.FalseLifts` | 134 | 0 | 0 |
| `AutomorphicForm.HeckeEigensystems` | 46 | 0 | 0 |
| `ElementaryDivisors.RootSubstitutions` | 59 | 0 | 0 |
| `Spanning.SecondMoment` | 25 | 0 | 0 |
| `ThetaLift.LiftLawsModuloN` | 24 | 0 | 0 |
| `AutomorphicForm.HeckeEdges` | 43 | 0 | 0 |
| `ElementaryDivisors.RootLemma` | 25 | 0 | 0 |
| `ElementaryDivisors.Edges` | 30 | 0 | 0 |
| `ElementaryDivisors.PieriCone` | 25 | 0 | 0 |

### 5. 主な部品とひねり

| 部品 | 宣言 | 主張に現れる | 直接使う | 閉包に入る | 閉包の中で直接使う宣言 |
|---|---:|---:|---:|---:|---:|
| 主不等式 | `star_inequality` |  | ○ | ○ | 950 |
| A(a) 短い保型形式 | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | ○ | ○ | ○ | 161 |
| A(b) 指数 | `signedIndexAtLe_projectedPoincare` | ○ | ○ | ○ | 228 |
| B 十分な数 | `exists_le_finrank_iSup_map_goodPoincare` |  |  |  | 0 |
| シーソー恒等式 | `seesaw_identity` | ○ | ○ | ○ | 124 |
| 合成持ち上げの大きさ | `weylNormSq_compositeLift_le` |  |  | ○ | 35 |
| 合成持ち上げの整除性 | `localSourceModule_spec` | ○ | ○ | ○ | 95 |
| 下界 C | `integral_forms_long_of_signedIndexAtLe` | ○ | ○ | ○ | 773 |
| 素数ごとのひねり（積公式） | `covolume_add_index_nonneg_of_signedIndexAtLe` |  |  |  | 0 |
| 体積の比 | `heightLe_chainDeterminant_one_div` | ○ | ○ | ○ | 203 |
| 一本の持ち上げの体積の比 | `heightLe_liftDeterminant_ratio` | ○ | ○ | ○ | 254 |
| 主な組の L 値の比 | `heightLe_inv_ratio` | ○ | ○ | ○ | 96 |
| 良いひねりの族 | `exists_isRegularFamily` | ○ | ○ | ○ | 197 |
| 補助の保型形式 | `exists_span_isAuxiliaryForm_eq_top` | ○ | ○ | ○ | 378 |
| ① 大きさの上界 | `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` |  |  |  | 0 |
| ② 大きさ ＝ L 値 | `exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize` |  |  | ○ | 16 |
| ⓪ 正規形（多変数） | `hasNormalForm_atRoot` |  |  |  | 0 |
| ③ 付値の下界 | `norm_schurJet_jetSeries_le_of_charges` |  |  |  | 0 |
| ④ 鋭さ | `sharpnessVacuumScale_spec` |  |  |  | 0 |

