## grh-snapshot：ひねりの位置

### 1. 芯の宣言

| 宣言 | 場所 | 種類 | 注記 | docstring の最初の文 | 直接使う宣言 |
|---|---:|---:|---:|---:|---:|
| `TameChar` | Reduction.Data.LevelAndTwists:261 | inductive | U(1) のアデールの、重さ 0 の保型指標で、有限個の素点の集合 Q の外で分岐の部分が自明なもの。自明な指標を含む | A character of U(1)(𝔸) of weight 0 whose tame part is supported on a finite set Q of places. | 363 |
| `Twist` | Reduction.Data.LevelAndTwists:283 | inductive | そのうち、Q のどの素点でも実際に分岐しているもの（ひねり） | A twist: a tame character (`New.Data.TameChar`) whose tame part is non-trivial at every place of its set Q. | 308 |
| `MFoldTwist` | Reduction.Data.LevelAndTwists:374 | inductive | そのうち、1 ≤ n ≤ m の冪がどれも Q で分岐しているもの（m 重のひねり）。鎖の j 本目に ϑ^j を使うため | An m-fold twist: a twist ϑ whose tame part has `tamePart w ^ n ≠ 1` for all w in Q and 1 ≤ n ≤ m. | 370 |

### 2. ひねりを直接使う宣言：951（主張・型に出る 898、中身だけ 53）

種類ごと：thm 698、def 238、inductive 15

| フォルダ | 使う宣言 | うち主張に出る |
|---|---:|---:|
| `Determinant.AuxiliaryForms` | 222 | 215 |
| `OneLift.ComparisonOperator` | 109 | 82 |
| `Determinant.Chain` | 106 | 100 |
| `UpperBound.Seesaw` | 79 | 79 |
| `UpperBound.Objects` | 62 | 62 |
| `UpperBound.Divisibility` | 62 | 62 |
| `OneLift.HeckeValues` | 60 | 56 |
| `Congruences.GaloisRepresentations` | 48 | 46 |
| `Congruences.Selmer` | 30 | 28 |
| `Congruences.FirstOrder` | 29 | 29 |
| `Determinant.Twist` | 28 | 28 |
| `OneLift.LiftVolumeHeight` | 27 | 25 |
| `Reduction.Data` | 26 | 26 |
| `Determinant.Norms` | 22 | 22 |
| `Spanning.Multiplicities` | 11 | 11 |
| `Congruences.FitTwistsExist` | 9 | 8 |
| `Reduction.ShortAndEnough` | 8 | 7 |
| `Reduction.IntegralTargetForms` | 7 | 7 |
| `UpperBound.Size` | 5 | 5 |
| `Reduction.MainInequality` | 1 | 0 |

### 3. ひねりを引数や値に持つ定義：240（使う宣言が多い順に 30 個）

| 定義 | 場所 | 種類 | 使う宣言 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `Twist.toTameChar` | Reduction.Data.LevelAndTwists:285 | def | 373 |  |
| `TameChar.Q` | Reduction.Data.LevelAndTwists:268 | def | 183 |  |
| `TameChar.normQ` | Reduction.Data.LevelAndTwists:280 | def | 158 | The product of the norms of the places in the finite set Q of the tame character ϑ. |
| `gridModulus` | Determinant.AuxiliaryForms.PathData:69 | def | 152 | The modulus `ϖ^{natB} Q` of the twist `ϑ`: the product of the chosen places to the power `D.natB`, times the product of the places of `ϑ`. |
| `descentPair` | UpperBound.Objects.Rows:367 | def | 148 | The j-th descent pair (`New.DescentPair`) for ϑ: W = W_j of rank r, V = I_{r+t}, the character μ_j⁰ϑ of weight −w_j, and the places `New.Data.levelPlaces`. |
| `levelPlaces` | UpperBound.Objects.Rows:92 | def | 146 | The system of places (`New.LevelPlaces`) formed by the chosen places above p₀, p₁ and the places of the modulus Q of ϑ. |
| `MFoldTwist.toTwist` | Reduction.Data.LevelAndTwists:376 | def | 140 |  |
| `TameChar.toAutChar` | Reduction.Data.LevelAndTwists:266 | def | 106 |  |
| `EdgeTuple` | Determinant.AuxiliaryForms.PathData:458 | def | 96 | A matrix modulo `𝔪` for each pair of nodes, where `𝔪` is `New.Data.gridModulus` of the twist `ϑ`. |
| `instOneTwist` | Reduction.Data.LevelAndTwists:289 | def | 91 | The trivial twist, with empty set Q and trivial tame part. |
| `twistModulus` | UpperBound.Objects.Rows:110 | def | 86 | The modulus `ϖ^c Q` if `b` is `true` (the default) and `ϖ^c` if `b` is `false`. |
| `TameChar.tamePart` | Reduction.Data.LevelAndTwists:270 | def | 82 |  |
| `instOneMFoldTwist` | Reduction.Data.LevelAndTwists:384 | def | 78 | The trivial twist is an m-fold twist, since its set Q is empty. |
| `TameChar.one` | Reduction.Data.LevelAndTwists:304 | def | 73 | The trivial character, as a tame character with empty set Q and trivial tame part. |
| `triangleModulus` | Determinant.AuxiliaryForms.PathData:95 | def | 61 | The modulus at the nodes `(0, b)` of grid `z` (the triangle of that grid), used for the transposed lifts `New.Data.pointTransposedLift` between them: `𝔪₀ = ϖ Q`, with `Q` the product of the places of `ϑ`, if `z` is false, and `𝔟 = ϖ ^ D.nat |
| `levelY` | UpperBound.Objects.Rows:422 | def | 58 | The subgroup of the lattice stabiliser K₀ for Y_j of elements reducing to 1 at every level place: the chosen places and the places of the modulus Q of ϑ. |
| `liftKernel` | UpperBound.Objects.Columns:878 | def | 56 | The theta kernel of lift j + 1, for a character ϑ of U(1)(𝔸) of weight 0 with given tame part (`New.Data.TameChar`). |
| `TameChar.pow` | Reduction.Data.LevelAndTwists:363 | def | 56 | For a tame character ϑ and a natural number n, the tame character ϑⁿ, with the same set Q and tame part `ϑ.tamePart ^ n`. |
| `gridChar` | Determinant.AuxiliaryForms.PathData:169 | def | 55 | The character of U(1)(𝔸) of an edge of index `l` at an end of index type `n`. |
| `liftTamePart` | Reduction.Data.LevelAndTwists:338 | def | 53 | The family of residue field characters ω_w^j ψ_w, with ω = `D.chiMLocal` and ψ = `ϑ.tamePart`; it is the tame part of μ_j⁰ϑ. |
| `chainChar` | Reduction.Data.LevelAndTwists:380 | def | 52 | For a tame character ϑ and a natural number j, the character μ_j⁰ϑ^j of U(1)(𝔸), used for lift j of a chain. |
| `Selmer.IsLiftSetting` | Congruences.GaloisRepresentations.SelmerHypotheses:661 | inductive | 51 | The descent pair `O` with the labels `c` is a lift setting for the twist `ϑ`. |
| `CriticalPair.lValueData` | OneLift.HeckeValues.CharacterLiftNorm:86 | def | 48 | The lift data `New.LValueData` for the pair `p = (ν, z)` twisted by the tame character `ϑ`, when `n` has `2 z ≥ 4` elements: the chosen places together with the set `Q` of `ϑ`, the row lengths `c τ - z` and the character `ν ϑ`. |
| `liftChar` | Reduction.Data.LevelAndTwists:335 | def | 41 | For a tame character ϑ and a natural number j, the character μ_j⁰ϑ of U(1)(𝔸). |
| `goodLift` | Determinant.Twist.FitTwists:107 | def | 39 | The theta lift `New.Data.singleLift` for the tame character `ϑ` and index `j`, restricted to the good forms. |
| `lastResidueLevel` | UpperBound.Objects.RowChain:129 | def | 39 | The group of reductions that cuts out the level on Y_m: the families in ∏_w GL(Y_m mod w), w over the level places, that are 1 at the chosen places above p₀, p₁ (the left summand) and block upper triangular at the places of Q (the right sum |
| `TameChar.invAvatar` | Congruences.GaloisRepresentations.SelmerHypotheses:138 | def | 38 | The ℓ-adic avatar, through ι, of the base change to E of ϑ⁻¹: a character of the absolute Galois group of E with values in ℚ̄_ℓ. |
| `NodeFamily` | Determinant.AuxiliaryForms.PathData:463 | def | 36 | An invertible matrix modulo `𝔪` for each node. |
| `Corner.IsTurn` | Determinant.AuxiliaryForms.Turns:122 | inductive | 35 | The conditions under which the corner is a turn of a path whose other edges are `w`, for the twist `ϑ`. |
| `HasAbsUpToNormPower` | Determinant.Chain.Moduli:125 | def | 33 | `c` has absolute value `f` up to a norm power: `‖c ϑ‖² = C (Nm Q)ᵏ (f ϑ)²` for all `m`-fold twists `ϑ`, with `Q` the modulus of `ϑ` and with a real `C` and an integer `k` that do not depend on `ϑ`. |

### 4. ひねりに依存する宣言（推移的）：1065（New 1065、New 全体 10935 の 10%）

| フォルダ | フォルダの宣言 | うち依存する | 割合（%） |
|---|---:|---:|---:|
| `Determinant.AuxiliaryForms` | 481 | 233 | 48 |
| `OneLift.ComparisonOperator` | 415 | 172 | 41 |
| `Determinant.Chain` | 226 | 109 | 48 |
| `UpperBound.Seesaw` | 501 | 83 | 17 |
| `OneLift.HeckeValues` | 197 | 68 | 35 |
| `UpperBound.Divisibility` | 308 | 63 | 20 |
| `UpperBound.Objects` | 636 | 62 | 10 |
| `Congruences.GaloisRepresentations` | 183 | 48 | 26 |
| `Congruences.Selmer` | 485 | 30 | 6 |
| `OneLift.LiftVolumeHeight` | 36 | 30 | 83 |
| `Congruences.FirstOrder` | 522 | 29 | 6 |
| `Reduction.Data` | 424 | 28 | 7 |
| `Determinant.Twist` | 44 | 28 | 64 |
| `Determinant.Norms` | 68 | 24 | 35 |
| `Reduction.ShortAndEnough` | 30 | 14 | 47 |
| `Spanning.Multiplicities` | 73 | 11 | 15 |
| `Congruences.FitTwistsExist` | 20 | 9 | 45 |
| `UpperBound.Size` | 109 | 7 | 6 |
| `UpperBound.ElementaryDivisors` | 528 | 0 | 0 |
| `Spanning.Frames` | 792 | 0 | 0 |
| `Spanning.RemainingTerms` | 671 | 0 | 0 |
| `Derivatives.FormalGroup` | 103 | 0 | 0 |
| `Spanning.Unfolding` | 945 | 0 | 0 |
| `Congruences.Lifting` | 474 | 0 | 0 |
| `Spanning.Bessel` | 411 | 0 | 0 |
| `Derivatives.Sharpness` | 193 | 0 | 0 |
| `Spanning.MainTerm` | 257 | 0 | 0 |
| `Determinant.Exchange` | 342 | 0 | 0 |
| `Derivatives.Vacuum` | 231 | 0 | 0 |
| `OneLift.FalseLifts` | 146 | 0 | 0 |
| `Appendix.DiscreteSeries` | 326 | 0 | 0 |
| `Derivatives.Field` | 169 | 0 | 0 |
| `Derivatives.Divisibility` | 115 | 0 | 0 |
| `Spanning.SecondMoment` | 63 | 0 | 0 |
| `Reduction.Lattices` | 82 | 0 | 0 |
| `Congruences.LocalLoss` | 124 | 0 | 0 |
| `Reduction.Zeros` | 36 | 0 | 0 |
| `UpperBound.Kernels` | 76 | 0 | 0 |
| `OneLift.TestedForms` | 39 | 0 | 0 |
| `Reduction.PrimeSums` | 22 | 0 | 0 |

### 5. 主な部品とひねり

| 部品 | 宣言 | 主張に現れる | 直接使う | 閉包に入る | 閉包の中で直接使う宣言 |
|---|---:|---:|---:|---:|---:|
| 主不等式 | `star_inequality` |  | ○ | ○ | 937 |
| A(a) 短い保型形式 | `span_short_integralRamified_eq_top` | ○ | ○ | ○ | 161 |
| A(b) 指数 | `indexLe_normalizedPoincare` | ○ | ○ | ○ | 223 |
| B 十分な数 | `enough_forms` |  |  | ○ | 124 |
| シーソー恒等式 | `seesaw_identity` | ○ | ○ | ○ | 123 |
| 合成持ち上げの大きさ | `weylNormSq_compositeLift_le` | ○ | ○ | ○ | 36 |
| 合成持ち上げの整除性 | `localSourceModule_spec` | ○ | ○ | ○ | 93 |
| 下界 C | `integral_forms_long` | ○ | ○ | ○ | 764 |
| 素数ごとのひねり（積公式） | `covolume_add_index_nonneg` |  |  |  | 0 |
| 体積の比 | `heightLe_chainDeterminant_one_div` | ○ | ○ | ○ | 207 |
| 一本の持ち上げの体積の比 | `heightLe_liftDeterminant_ratio` | ○ | ○ | ○ | 250 |
| 主な組の L 値の比 | `heightLe_inv_ratio` | ○ | ○ | ○ | 93 |
| 良いひねりの族 | `exists_isRegularFamily` | ○ | ○ | ○ | 200 |
| 補助の保型形式 | `exists_span_isAuxiliaryForm_eq_top` | ○ | ○ | ○ | 366 |
| ① 大きさの上界 | `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` |  |  |  | 0 |
| ② 大きさ ＝ L 値 | `exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize` |  |  | ○ | 16 |
| ⓪ 正規形（多変数） | `exists_hasNormalForm` |  |  |  | 0 |
| ③ 付値の下界 | `norm_jet_minorProd_jetSeries_le` |  |  |  | 0 |
| ④ 鋭さ | `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff` |  |  |  | 0 |

