## grh-snapshot：ひねりの位置

### 1. 芯の宣言

| 宣言 | 場所 | 種類 | 注記 | docstring の最初の文 | 直接使う宣言 |
|---|---:|---:|---:|---:|---:|
| `TameChar` | NumberTheory.Twists.TameCharacters:41 | inductive | U(1) のアデールの、重さ 0 の保型指標で、有限個の素点の集合 Q の外で分岐の部分が自明なもの。自明な指標を含む | A character of U(1)(𝔸) of weight 0 whose tame part is supported on a finite set Q of places. | 345 |
| `Twist` | NumberTheory.Twists.TameCharacters:63 | inductive | そのうち、Q のどの素点でも実際に分岐しているもの（ひねり） | A twist: a tame character (`New.Data.TameChar`) whose tame part is non-trivial at every place of its set Q. | 201 |
| `MFoldTwist` | NumberTheory.Twists.TameCharacters:107 | inductive | そのうち、1 ≤ n ≤ m の冪がどれも Q で分岐しているもの（m 重のひねり）。鎖の j 本目に ϑ^j を使うため | An m-fold twist: a twist ϑ whose tame part has `tamePart w ^ n ≠ 1` for all w in Q and 1 ≤ n ≤ m. | 270 |

### 2. ひねりを直接使う宣言：719（主張・型に出る 673、中身だけ 46）

種類ごと：thm 516、def 194、inductive 9

| フォルダ | 使う宣言 | うち主張に出る |
|---|---:|---:|
| `LowerBound.AuxiliaryForms` | 104 | 100 |
| `LowerBound.RegularFamily` | 74 | 70 |
| `LowerBound.ChainDeterminants` | 64 | 59 |
| `ThetaLift.UpperRow` | 59 | 59 |
| `LowerBound.ComparisonOperators` | 58 | 47 |
| `NumberTheory.Twists` | 43 | 43 |
| `ThetaLift.PairLifts` | 41 | 39 |
| `ThetaLift.LowerRow` | 37 | 37 |
| `LowerBound.GridPaths` | 35 | 34 |
| `LowerBound.CarrierForms` | 30 | 28 |
| `ThetaLift.SingleLifts` | 27 | 27 |
| `LowerBound.HeckeValues` | 26 | 25 |
| `LowerBound.Chain` | 26 | 25 |
| `LowerBound.ComparisonGeometry` | 21 | 9 |
| `AutomorphicForm.Levels` | 18 | 18 |
| `UpperBound.Seesaw` | 16 | 14 |
| `UpperBound.Divisibility` | 10 | 10 |
| `LowerBound.ChainVolumeBounds` | 9 | 9 |
| `LowerBound.AuxiliaryFormSpanning` | 5 | 5 |
| `LowerBound.SingleLiftVolumeReciprocal` | 4 | 4 |
| `LowerBound.ChainVolumeReciprocal` | 3 | 3 |
| `LowerBound.TheoremC` | 3 | 3 |
| `MainInequality.MainInequality` | 1 | 0 |
| `NumberTheory.Marked` | 1 | 1 |
| `UpperBound.TheoremASpanning` | 1 | 1 |
| `MainInequality.Application` | 1 | 1 |
| `UpperBound.ProjectedPoincare` | 1 | 1 |
| `UpperBound.ProjectedPoincareLocalBounds` | 1 | 1 |

### 3. ひねりを引数や値に持つ定義：191（使う宣言が多い順に 30 個）

| 定義 | 場所 | 種類 | 使う宣言 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `Twist.toTameChar` | NumberTheory.Twists.TameCharacters:65 | def | 300 |  |
| `TameChar.Q` | NumberTheory.Twists.TameCharacters:48 | def | 195 |  |
| `MFoldTwist.toTwist` | NumberTheory.Twists.TameCharacters:109 | def | 150 |  |
| `TameChar.normQ` | NumberTheory.Twists.TameCharacters:60 | def | 147 | The product of the norms of the places in the finite set Q of the tame character ϑ. |
| `levelPlaces` | AutomorphicForm.Levels.TwistLevels:48 | def | 130 | The system of places (`AutomorphicForm.LevelPlaces`) formed by the chosen places above p₀, p₁ and the places of the modulus Q of ϑ. |
| `descentPair` | ThetaLift.SingleLifts.DescentPairOfData:34 | def | 128 | The j-th descent pair (`ThetaLift.DescentPair`) for ϑ: W = W_j of rank r, V = I_{r+t}, the character μ_j⁰ϑ of weight −w_j, and the places `New.Data.levelPlaces`. |
| `TameChar.tamePart` | NumberTheory.Twists.TameCharacters:50 | def | 117 |  |
| `TameChar.toAutChar` | NumberTheory.Twists.TameCharacters:46 | def | 115 |  |
| `gridModulus` | LowerBound.GridPaths.PathData:144 | def | 102 | The modulus `ϖ^{natB} Q` of the twist `ϑ`: the product of the chosen places to the power `D.natB`, times the product of the places of `ϑ`. |
| `triangleModulus` | LowerBound.GridPaths.PathData:170 | def | 95 | The modulus at the nodes `(0, b)` of grid `z` (the triangle of that grid), used for the transposed lifts `New.Data.pointTransposedLift` between them: `𝔪₀ = ϖ Q`, with `Q` the product of the places of `ϑ`, if `z` is false, and `𝔟 = ϖ ^ D.nat |
| `instOneTwist` | NumberTheory.Twists.TameCharacters:69 | def | 93 | The trivial twist, with empty set Q and trivial tame part. |
| `TameChar.one` | NumberTheory.Twists.TameCharacters:84 | def | 83 | The trivial character, as a tame character with empty set Q and trivial tame part. |
| `twistModulus` | AutomorphicForm.Levels.TwistLevels:75 | def | 80 | The modulus `ϖ^c Q` if `b` is `true` (the default) and `ϖ^c` if `b` is `false`. |
| `instOneMFoldTwist` | NumberTheory.Twists.TameCharacters:113 | def | 70 | The trivial twist is an m-fold twist, since its set Q is empty. |
| `CriticalPair.lValueData` | ThetaLift.PairLifts.CharacterLiftNorm:104 | def | 65 | The lift data `New.LValueData` for the pair `p = (ν, z)` twisted by the tame character `ϑ`, when `n` has `2 z ≥ 4` elements: the chosen places together with the set `Q` of `ϑ`, the row lengths `c τ - z` and the character `ν ϑ`. |
| `TameChar.pow` | NumberTheory.Twists.TameCharacters:95 | def | 56 | For a tame character ϑ and a natural number n, the tame character ϑⁿ, with the same set Q and tame part `ϑ.tamePart ^ n`. |
| `gridChar` | LowerBound.GridPaths.PathData:239 | def | 55 | The character of U(1)(𝔸) of an edge of index `l` at an end of index type `n`. |
| `liftTamePart` | NumberTheory.Twists.LiftCharacters:50 | def | 51 | The family of residue field characters ω_w^j ψ_w, with ω = `D.chiMLocal` and ψ = `ϑ.tamePart`; it is the tame part of μ_j⁰ϑ. |
| `liftChar` | NumberTheory.Twists.LiftCharacters:47 | def | 50 | For a tame character ϑ and a natural number j, the character μ_j⁰ϑ of U(1)(𝔸). |
| `reduceToTriangle` | LowerBound.GridPaths.PathData:195 | def | 46 | Reduction from the residue ring of `New.Data.gridModulus` = ϖ^b Q to that of `New.Data.triangleModulus`, which is ϖQ for z false and ϖ^b for z true, with b = `D.natB`. |
| `liftKernel` | ThetaLift.UpperRow.ColumnLiftData:206 | def | 44 | The theta kernel of lift j + 1, for a character ϑ of U(1)(𝔸) of weight 0 with given tame part (`New.Data.TameChar`). |
| `CriticalPair.ratio` | NumberTheory.Twists.LValues.CriticalPairRatio:29 | def | 39 | For a pair `p = (ν, z)`, a tame character `ϑ` and a sign `s` (by default `1`), the ratio `｜L(z, (ν ϑ^s)⁻¹)｜ / ｜L(z, ν⁻¹)｜`, as a complex number. |
| `CriticalPair.normalizedPairLift` | ThetaLift.PairLifts.CharacterLiftNorm:121 | def | 35 | The lift `φ` of `ν ϑ`, an algebraic form on the definite `U(n)` with the weight, level and level character of the descent datum `(lValueData H ϑ).descentPair` (the space `ThetaLift.DescentPair.FormV`). |
| `lastResidueLevel` | ThetaLift.LowerRow.RowResidueLevel:21 | def | 34 | The group of reductions that cuts out the level on Y_m: the families in ∏_w GL(Y_m mod w), w over the level places, that are 1 at the chosen places above p₀, p₁ (the left summand) and block upper triangular at the places of Q (the right sum |
| `chainChar` | NumberTheory.Twists.LiftCharacters:70 | def | 34 | For a tame character ϑ and a natural number j, the character μ_j⁰ϑ^j of U(1)(𝔸), used for lift j of a chain. |
| `triangleGLCard` | LowerBound.GridPaths.PathData:248 | def | 33 | The order of the general linear group of the node `(0, n)` modulo `triangleModulus z ϑ`. |
| `Rows.splittingV` | LowerBound.ComparisonOperators.GluingData:166 | def | 33 | The splitting `V_j = V″ ⊕ V°` of the basis, for the pair `descentPair ϑ j`. |
| `goodLift` | ThetaLift.SingleLifts.TwistGoodLifts:31 | def | 29 | The theta lift `New.Data.singleLift` for the tame character `ϑ` and index `j`, restricted to the good forms. |
| `CriticalPair.integralAlgebraicPart` | ThetaLift.PairLifts.CharacterLiftNorm:149 | def | 28 | The multiple `n_L L^alg(z, ν ϑ)` of `algPart H ϑ` by the natural number `n_L = chosenGroupOrder * denomBound ^ 2`. |
| `lastLevelChar` | ThetaLift.LowerRow.RowResidueLevel:33 | def | 28 | The character of the level on Y_m: k ↦ ∏_w ∏_{l<m} ψ_{l,w}(det k_w^{(l+1)}), where w runs over all level places (the chosen ones above p₀, p₁ and those of Q), k_w^{(l+1)} is the diagonal block l + 1 of the component k_w (`MatrixAlgebra.bloc |

### 4. ひねりに依存する宣言（推移的）：854（New 854、New 全体 2850 の 30%）

| フォルダ | フォルダの宣言 | うち依存する | 割合（%） |
|---|---:|---:|---:|
| `LowerBound.AuxiliaryForms` | 179 | 114 | 64 |
| `LowerBound.ComparisonOperators` | 132 | 97 | 73 |
| `LowerBound.RegularFamily` | 190 | 74 | 39 |
| `LowerBound.ChainDeterminants` | 93 | 65 | 70 |
| `ThetaLift.UpperRow` | 131 | 60 | 46 |
| `LowerBound.ComparisonGeometry` | 108 | 53 | 49 |
| `ThetaLift.PairLifts` | 166 | 49 | 30 |
| `NumberTheory.Twists` | 85 | 45 | 53 |
| `ThetaLift.LowerRow` | 50 | 43 | 86 |
| `LowerBound.CarrierForms` | 64 | 41 | 64 |
| `LowerBound.GridPaths` | 119 | 37 | 31 |
| `LowerBound.HeckeValues` | 64 | 31 | 48 |
| `ThetaLift.SingleLifts` | 32 | 28 | 88 |
| `LowerBound.Chain` | 31 | 27 | 87 |
| `AutomorphicForm.Levels` | 40 | 20 | 50 |
| `UpperBound.Seesaw` | 44 | 18 | 41 |
| `UpperBound.Divisibility` | 76 | 10 | 13 |
| `NumberTheory.Marked` | 58 | 1 | 2 |
| `NumberTheory.PrimeSums` | 118 | 0 | 0 |
| `NumberTheory.DataExistence` | 130 | 0 | 0 |
| `YoungDiagram.Weights` | 67 | 0 | 0 |
| `YoungDiagram.Indices` | 28 | 0 | 0 |
| `Setting.Sizes` | 126 | 0 | 0 |
| `YoungDiagram.Sizes` | 33 | 0 | 0 |
| `AutomorphicForm.FormSpaces` | 83 | 0 | 0 |
| `AutomorphicForm.SourceForms` | 81 | 0 | 0 |
| `YoungDiagram.Grids` | 94 | 0 | 0 |
| `Setting.Data` | 85 | 0 | 0 |
| `YoungDiagram.General` | 40 | 0 | 0 |
| `ThetaLift.Kernels` | 23 | 0 | 0 |
| `NumberTheory.Levels` | 93 | 0 | 0 |
| `AutomorphicForm.Spaces` | 31 | 0 | 0 |

### 5. 主な部品とひねり

| 部品 | 宣言 | 主張に現れる | 直接使う | 閉包に入る | 閉包の中で直接使う宣言 |
|---|---:|---:|---:|---:|---:|
| 主不等式 | `star_inequality` |  | ○ | ○ | 708 |
| A(a) 短い保型形式 | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | ○ | ○ | ○ | 61 |
| A(b) 指数 | `coordinateMinorNorm_le_of_colengthNorm` |  |  |  | 0 |
| B 十分な数 | `exists_few_translates_finrank_map_ge` |  |  |  | 0 |
| シーソー恒等式 | `seesaw_identity` |  | ○ | ○ | 78 |
| 合成持ち上げの大きさ | `weylNormSq_le_exp` |  |  |  | 0 |
| 合成持ち上げの整除性 | `localSourceModule_gauge` | ○ | ○ | ○ | 83 |
| 下界 C | `mul_totalRemainder_le_of_short_target_family` | ○ | ○ | ○ | 598 |
| 素数ごとのひねり（積公式） | `norm_padic_mul_det_gram_one_le_of_volume_mul_eq` |  |  |  | 0 |
| 体積の比 | `norm_padic_chainVolumeReciprocalAtVacuumPoint_le` | ○ | ○ | ○ | 106 |
| 一本の持ち上げの体積の比 | `normalizedLiftVolumeReciprocal_mul_normDet_sq` | ○ | ○ | ○ | 50 |
| 主な組の L 値の比 | `norm_padic_normalizedMainPairReciprocal_le` | ○ | ○ | ○ | 66 |
| 良いひねりの族 | `exists_isRegularFamily` | ○ | ○ | ○ | 159 |
| 補助の保型形式 | `span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` | ○ | ○ | ○ | 262 |
| ① 大きさの上界 | `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` |  |  |  | 0 |
| ② 大きさ ＝ L 値 | `log_norm_map_norm_sq_normalizedPairLift_sub_eq` |  |  | ○ | 17 |
| ⓪ 正規形（多変数） | `hasNormalForm_atRoot` |  |  |  | 0 |
| ③ 付値の下界 | `norm_schurJet_jetSeries_le_of_charges` |  |  |  | 0 |
| ④ 鋭さ | `sharpnessVacuumScale_spec` |  |  |  | 0 |

