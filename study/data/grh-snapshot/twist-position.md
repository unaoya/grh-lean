## grh-snapshot：ひねりの位置

### 1. 芯の宣言

| 宣言 | 場所 | 種類 | 注記 | docstring の最初の文 | 直接使う宣言 |
|---|---:|---:|---:|---:|---:|
| `TameChar` | Foundation.Fields.LevelAndTwists:261 | inductive | U(1) のアデールの、重さ 0 の保型指標で、有限個の素点の集合 Q の外で分岐の部分が自明なもの。自明な指標を含む | A character of U(1)(𝔸) of weight 0 whose tame part is supported on a finite set Q of places. | 368 |
| `Twist` | Foundation.Fields.LevelAndTwists:283 | inductive | そのうち、Q のどの素点でも実際に分岐しているもの（ひねり） | A twist: a tame character (`New.Data.TameChar`) whose tame part is non-trivial at every place of its set Q. | 310 |
| `MFoldTwist` | Foundation.Fields.LevelAndTwists:374 | inductive | そのうち、1 ≤ n ≤ m の冪がどれも Q で分岐しているもの（m 重のひねり）。鎖の j 本目に ϑ^j を使うため | An m-fold twist: a twist ϑ whose tame part has `tamePart w ^ n ≠ 1` for all w in Q and 1 ≤ n ≤ m. | 382 |

### 2. ひねりを直接使う宣言：969（主張・型に出る 912、中身だけ 57）

種類ごと：thm 705、def 249、inductive 15

| フォルダ | 使う宣言 | うち主張に出る |
|---|---:|---:|
| `Determinant.AuxiliaryForms` | 178 | 169 |
| `Determinant.Chain` | 162 | 155 |
| `OneLift.ComparisonOperator` | 97 | 76 |
| `UpperBound.Seesaw` | 84 | 84 |
| `UpperBound.Divisibility` | 70 | 70 |
| `UpperBound.Objects` | 58 | 58 |
| `Congruences.GaloisRepresentations` | 46 | 44 |
| `OneLift.HeckeValues` | 42 | 38 |
| `Determinant.Twist` | 35 | 35 |
| `Congruences.Selmer` | 32 | 29 |
| `Congruences.FirstOrder` | 29 | 29 |
| `OneLift.ComparisonHeights` | 27 | 25 |
| `Foundation.Fields` | 26 | 26 |
| `Determinant.Norms` | 20 | 20 |
| `OneLift.TwistRatios` | 18 | 18 |
| `Determinant.Multiplicities` | 13 | 13 |
| `OneLift.ExchangeDataCore` | 10 | 4 |
| `Congruences.FitTwistsExist` | 9 | 8 |
| `Reduction.TheoremA` | 4 | 4 |
| `Reduction.NormalizedPoincare` | 3 | 2 |
| `UpperBound.Size` | 2 | 2 |
| `OneLift.Levels` | 2 | 2 |
| `Reduction.MainInequality` | 1 | 0 |
| `Reduction.RamifiedSources` | 1 | 1 |

### 3. ひねりを引数や値に持つ定義：247（使う宣言が多い順に 30 個）

| 定義 | 場所 | 種類 | 使う宣言 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `Twist.toTameChar` | Foundation.Fields.LevelAndTwists:285 | def | 375 |  |
| `TameChar.Q` | Foundation.Fields.LevelAndTwists:268 | def | 187 |  |
| `TameChar.normQ` | Foundation.Fields.LevelAndTwists:280 | def | 159 | The product of the norms of the places in the finite set Q of the tame character ϑ. |
| `gridModulus` | Determinant.Chain.PathData:68 | def | 153 | The modulus `ϖ^{natB} Q` of the twist `ϑ`: the product of the chosen places to the power `D.natB`, times the product of the places of `ϑ`. |
| `descentPair` | UpperBound.Objects.RowLiftData:27 | def | 149 | The j-th descent pair (`New.DescentPair`) for ϑ: W = W_j of rank r, V = I_{r+t}, the character μ_j⁰ϑ of weight −w_j, and the places `New.Data.levelPlaces`. |
| `levelPlaces` | UpperBound.Objects.TwistLevels:24 | def | 147 | The system of places (`New.LevelPlaces`) formed by the chosen places above p₀, p₁ and the places of the modulus Q of ϑ. |
| `MFoldTwist.toTwist` | Foundation.Fields.LevelAndTwists:376 | def | 140 |  |
| `TameChar.toAutChar` | Foundation.Fields.LevelAndTwists:266 | def | 108 |  |
| `EdgeTuple` | Determinant.Chain.PathData:477 | def | 97 | A matrix modulo `𝔪` for each pair of nodes, where `𝔪` is `New.Data.gridModulus` of the twist `ϑ`. |
| `instOneTwist` | Foundation.Fields.LevelAndTwists:289 | def | 93 | The trivial twist, with empty set Q and trivial tame part. |
| `twistModulus` | UpperBound.Objects.TwistLevels:42 | def | 87 | The modulus `ϖ^c Q` if `b` is `true` (the default) and `ϖ^c` if `b` is `false`. |
| `TameChar.tamePart` | Foundation.Fields.LevelAndTwists:270 | def | 85 |  |
| `instOneMFoldTwist` | Foundation.Fields.LevelAndTwists:384 | def | 81 | The trivial twist is an m-fold twist, since its set Q is empty. |
| `TameChar.one` | Foundation.Fields.LevelAndTwists:304 | def | 76 | The trivial character, as a tame character with empty set Q and trivial tame part. |
| `triangleModulus` | Determinant.Chain.PathData:94 | def | 61 | The modulus at the nodes `(0, b)` of grid `z` (the triangle of that grid), used for the transposed lifts `New.Data.pointTransposedLift` between them: `𝔪₀ = ϖ Q`, with `Q` the product of the places of `ϑ`, if `z` is false, and `𝔟 = ϖ ^ D.nat |
| `levelY` | UpperBound.Objects.TwistLevels:69 | def | 58 | The subgroup of the lattice stabiliser K₀ for Y_j of elements reducing to 1 at every level place: the chosen places and the places of the modulus Q of ϑ. |
| `TameChar.pow` | Foundation.Fields.LevelAndTwists:363 | def | 57 | For a tame character ϑ and a natural number n, the tame character ϑⁿ, with the same set Q and tame part `ϑ.tamePart ^ n`. |
| `gridChar` | Determinant.Chain.PathData:180 | def | 55 | The character of U(1)(𝔸) of an edge of index `l` at an end of index type `n`. |
| `liftKernel` | UpperBound.Objects.ColumnLiftData:640 | def | 55 | The theta kernel of lift j + 1, for a character ϑ of U(1)(𝔸) of weight 0 with given tame part (`New.Data.TameChar`). |
| `liftTamePart` | Foundation.Fields.LevelAndTwists:338 | def | 54 | The family of residue field characters ω_w^j ψ_w, with ω = `D.chiMLocal` and ψ = `ϑ.tamePart`; it is the tame part of μ_j⁰ϑ. |
| `chainChar` | Foundation.Fields.LevelAndTwists:380 | def | 54 | For a tame character ϑ and a natural number j, the character μ_j⁰ϑ^j of U(1)(𝔸), used for lift j of a chain. |
| `Selmer.IsLiftSetting` | Congruences.GaloisRepresentations.SelmerHypotheses:638 | inductive | 51 | The descent pair `O` with the labels `c` is a lift setting for the twist `ϑ`. |
| `CriticalPair.lValueData` | OneLift.HeckeValues.CharacterLiftNorm:77 | def | 49 | The lift data `New.LValueData` for the pair `p = (ν, z)` twisted by the tame character `ϑ`, when `n` has `2 z ≥ 4` elements: the chosen places together with the set `Q` of `ϑ`, the row lengths `c τ - z` and the character `ν ϑ`. |
| `liftChar` | Foundation.Fields.LevelAndTwists:335 | def | 41 | For a tame character ϑ and a natural number j, the character μ_j⁰ϑ of U(1)(𝔸). |
| `lastResidueLevel` | UpperBound.Objects.RowChain:130 | def | 40 | The group of reductions that cuts out the level on Y_m: the families in ∏_w GL(Y_m mod w), w over the level places, that are 1 at the chosen places above p₀, p₁ (the left summand) and block upper triangular at the places of Q (the right sum |
| `TameChar.invAvatar` | Congruences.GaloisRepresentations.SelmerHypotheses:139 | def | 39 | The ℓ-adic avatar, through ι, of the base change to E of ϑ⁻¹: a character of the absolute Galois group of E with values in ℚ̄_ℓ. |
| `goodLift` | Determinant.Twist.GoodLifts:28 | def | 39 | The theta lift `New.Data.singleLift` for the tame character `ϑ` and index `j`, restricted to the good forms. |
| `NodeFamily` | Determinant.Chain.PathData:482 | def | 36 | An invertible matrix modulo `𝔪` for each node. |
| `Corner.IsTurn` | Determinant.AuxiliaryForms.Turns:122 | inductive | 35 | The conditions under which the corner is a turn of a path whose other edges are `w`, for the twist `ϑ`. |
| `triangleGLCard` | Determinant.Chain.PathData:194 | def | 31 | The order of the general linear group of the node `(0, n)` modulo `triangleModulus z ϑ`. |

### 4. ひねりに依存する宣言（推移的）：1096（New 1096、New 全体 11427 の 10%）

| フォルダ | フォルダの宣言 | うち依存する | 割合（%） |
|---|---:|---:|---:|
| `Determinant.AuxiliaryForms` | 371 | 196 | 53 |
| `Determinant.Chain` | 340 | 167 | 49 |
| `OneLift.ComparisonOperator` | 404 | 143 | 35 |
| `UpperBound.Seesaw` | 487 | 88 | 18 |
| `UpperBound.Divisibility` | 327 | 71 | 22 |
| `UpperBound.Objects` | 258 | 58 | 22 |
| `OneLift.HeckeValues` | 177 | 48 | 27 |
| `Congruences.GaloisRepresentations` | 199 | 46 | 23 |
| `Determinant.Twist` | 42 | 35 | 83 |
| `OneLift.ComparisonHeights` | 39 | 33 | 85 |
| `Congruences.Selmer` | 539 | 32 | 6 |
| `Congruences.FirstOrder` | 534 | 29 | 5 |
| `Foundation.Fields` | 260 | 28 | 11 |
| `OneLift.ExchangeDataCore` | 55 | 25 | 45 |
| `Determinant.Norms` | 69 | 24 | 35 |
| `OneLift.TwistRatios` | 27 | 21 | 78 |
| `Determinant.Multiplicities` | 76 | 13 | 17 |
| `Congruences.FitTwistsExist` | 20 | 9 | 45 |
| `UpperBound.Size` | 134 | 4 | 3 |
| `Reduction.Data` | 369 | 0 | 0 |
| `Spanning.Frames` | 639 | 0 | 0 |
| `Derivatives.Divisibility` | 86 | 0 | 0 |
| `Derivatives.Vacuum` | 243 | 0 | 0 |
| `Spanning.Unfolding` | 964 | 0 | 0 |
| `UpperBound.ElementaryDivisors` | 558 | 0 | 0 |
| `Spanning.RemainingTerms` | 669 | 0 | 0 |
| `Spanning.MainTerm` | 318 | 0 | 0 |
| `Derivatives.Sharpness` | 212 | 0 | 0 |
| `Determinant.Exchange` | 380 | 0 | 0 |
| `Reduction.Lattices` | 84 | 0 | 0 |
| `Foundation.Objects` | 443 | 0 | 0 |
| `UpperBound.Kernels` | 80 | 0 | 0 |
| `Congruences.Lifting` | 479 | 0 | 0 |
| `Congruences.LocalLoss` | 116 | 0 | 0 |
| `Spanning.Archimedean` | 145 | 0 | 0 |
| `OneLift.FalseLifts` | 159 | 0 | 0 |
| `Spanning.Bessel` | 413 | 0 | 0 |
| `Spanning.SecondMoment` | 121 | 0 | 0 |
| `Derivatives.FormalGroup` | 155 | 0 | 0 |
| `Appendix.DiscreteSeries` | 320 | 0 | 0 |
| `Reduction.Zeros` | 36 | 0 | 0 |

### 5. 主な部品とひねり

| 部品 | 宣言 | 主張に現れる | 直接使う | 閉包に入る | 閉包の中で直接使う宣言 |
|---|---:|---:|---:|---:|---:|
| 主不等式 | `star_inequality` |  | ○ | ○ | 958 |
| A(a) 短い保型形式 | `span_short_integralRamified_eq_top` | ○ | ○ | ○ | 166 |
| A(b) 指数 | `indexLe_normalizedPoincare` | ○ | ○ | ○ | 228 |
| B 十分な数 | `exists_le_finrank_iSup_map_goodPoincare` |  |  |  | 0 |
| シーソー恒等式 | `seesaw_identity` | ○ | ○ | ○ | 128 |
| 合成持ち上げの大きさ | `weylNormSq_compositeLift_le` | ○ | ○ | ○ | 36 |
| 合成持ち上げの整除性 | `localSourceModule_spec` | ○ | ○ | ○ | 93 |
| 下界 C | `integral_forms_long` | ○ | ○ | ○ | 780 |
| 素数ごとのひねり（積公式） | `covolume_add_index_nonneg` |  |  |  | 0 |
| 体積の比 | `heightLe_chainDeterminant_one_div` | ○ | ○ | ○ | 209 |
| 一本の持ち上げの体積の比 | `heightLe_liftDeterminant_ratio` | ○ | ○ | ○ | 251 |
| 主な組の L 値の比 | `heightLe_inv_ratio` | ○ | ○ | ○ | 94 |
| 良いひねりの族 | `exists_isRegularFamily` | ○ | ○ | ○ | 203 |
| 補助の保型形式 | `exists_span_isAuxiliaryForm_eq_top` | ○ | ○ | ○ | 378 |
| ① 大きさの上界 | `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` |  |  |  | 0 |
| ② 大きさ ＝ L 値 | `exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize` |  |  | ○ | 16 |
| ⓪ 正規形（多変数） | `hasNormalForm_atRoot` |  |  |  | 0 |
| ③ 付値の下界 | `norm_jet_minorProd_jetSeries_le` |  |  |  | 0 |
| ④ 鋭さ | `sharpnessVacuumScale_spec` |  |  |  | 0 |

