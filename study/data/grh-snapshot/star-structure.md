# `New.star_inequality` から Lib に着くまで：New の中の依存の構造

生成：`study/tools/star_structure.py`。機械の集計。枝の役割の名前（A・B・C など）は GUIDE と `New/Main.lean` の冒頭のコメントによる。

## 1. 規模

- `New.star_inequality` から New の中だけをたどって届く New の宣言：2518
- New の葉（New の宣言を一つも使わず、Lib と Mathlib だけを使う）：119
- Lib を直接使う New の宣言：0（0%）。Lib との境は下の端ではなく、全体に広がっている
- New の中での高さ（New の葉まで下る最長の段数）：`New.star_inequality` が 47

## 2. 枝

支配木で `New.star_inequality` の直下にある枝（New の宣言 10 以上）。枝の中の宣言は、その頂点の証明のためだけにある。

各列：**頂点**＝枝の中の New の宣言の数（頂点を含む。枝は、この頂点を頂点とする部分グラフ）。**中の辺**＝枝の中の宣言どうしの辺。**New へ**＝枝から枝の外の New の宣言（共有の土台など）への辺の本数／相手の宣言の数。**Lib へ**＝枝から Lib の宣言への辺の本数／相手の宣言の数。**深さ**＝頂点から New の辺だけを下って New の葉に着くまでの最長の段数（道は枝の外も通る）。主定理から使われる宣言の中では、枝の外から枝の中へ入る辺は、頂点へのものしか無い。

| 枝の頂点 | 役割 | 頂点 | 中の辺 | New へ（辺／相手） | Lib へ（辺／相手） | 深さ | 主な概念 | 主な Lib のフォルダ（辺） |
|---|---|---:|---:|---:|---:|---:|---|---|
| `New.Data.mul_totalRemainder_le_of_short_target_family` |  | 1365 | 8892 | 15351／340 | 0／0 | 46 |  |  |
| `New.Data.exists_targetMinorCoordinates_projectedPoincare` |  | 221 | 612 | 2674／271 | 0／0 | 41 |  |  |
| `New.Data.seesaw_identity` | シーソー恒等式 | 91 | 239 | 1498／142 | 0／0 | 37 |  |  |
| `New.Data.instHasLevelAndSizeBoundsEFilling` |  | 16 | 25 | 446／120 | 0／0 | 31 |  |  |
| `New.Data.sum_allowedLoss_mul_log_le` |  | 15 | 18 | 211／94 | 0／0 | 16 |  |  |
| `New.Data.le_finrank_ramifiedSourceForm` |  | 13 | 24 | 178／37 | 0／0 | 28 |  |  |
| `New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` |  | 10 | 9 | 284／177 | 0／0 | 34 |  |  |
| `New.Data.trace_heckeOnGood_eq` |  | 10 | 13 | 178／51 | 0／0 | 21 |  |  |

**`New.Data.mul_totalRemainder_le_of_short_target_family`**（New.MainInequality.Application.VolumeProductFormula）：Apply the short-family lattice bound with the normalized chain reciprocal and the auxiliary forms of Theorem C. The loss from the volume is the sum of the archimedean and primewise bounds.

**`New.Data.exists_targetMinorCoordinates_projectedPoincare`**（New.UpperBound.ProjectedPoincareLocalBounds）：If `p` is prime to the twist modulus norm `ϑ.normQ`, Theorem A(b) bounds the target minor norm by `p ^ (#t * ProductFormula.primeSourceColength κ p - n * gainExponent p)`. The coordinates evaluate the lifted form at class representatives integral above `p`. At each twist the same representatives work for all embeddings over `p`, including conjugate embeddings.

**`New.Data.seesaw_identity`**（New.UpperBound.Seesaw.SeesawIdentity）：**Seesaw identity**. Let `D` be admissible data, with field `E = D.E`, number of lifts `m = D.m`, and hermitian spaces `X_j` (upper chain) and `Y_j` over `E`. Let `t` be a linear form on the values of forms on `X_0` and `g` an archimedean point of `U(Y_0)`. Then there is a number `c ≠ 0` such that every tame character `ϑ` has a chain datum `Ψ` with `lowerChain ϑ (𝒫 φ) = c • compositeLift ϑ Ψ φ` for all ramified source forms `φ` on `X_0`, where `𝒫 = D.poincareAt g t` is the Poincaré map from forms on `X_0` to forms on `Y_0`. The datum `Ψ` is a finitely supported function on `D.Translations`, the tuples of finite adelic matrices, one for each lift of the upper chain; its glued tensor is the sum of `Ψ x` times the vacuum data translated by `x`, and `compositeLift ϑ Ψ` is the upper chain from `X_0` to `X_m` with this tensor as data, restricted to `Y_m`. That `Ψ` is a chain datum (`IsChainDatum`) means that its support is admissible and supported at the level, its values are integral away from the modulus of `ϑ` and bounded if this is empty, and its glued tensor is invariant under the levels of the `X_j`.

**`New.Data.instHasLevelAndSizeBoundsEFilling`**（New.BesselPoincare.LevelAndVolume）：The filling data of `D` satisfy the standing hypotheses `PoincareMap.BesselSeriesData.HasLevelAndSizeBounds`: the level is the preimage of the principal level, reduction is onto, and the size inequalities hold.

**`New.Data.sum_allowedLoss_mul_log_le`**（New.UpperBound.Divisibility.PrimeLossTotals）：The level term and the three small-prime sums together fit in the error budget.

**`New.Data.le_finrank_ramifiedSourceForm`**（New.AutomorphicForm.SourceForms.RamificationDimensions）：The ramified source forms have dimension at least `1 - f / (N - 1)` times the dimension of all source forms, where `f` is the number of infinite places of `E`.

**`New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top`**（New.UpperBound.TheoremASpanning）：Integral ramified forms whose projected lifts have squared norm at most `exp (mainAmount - m * totalRemainder + 2 * (∑ p, gain p * log p) + B + compositeLiftLogError + log projectedPoincareClassFactor)` for every translate and complex conjugate span the ramified source when `exp B` covers the short-basis threshold.

**`New.Data.trace_heckeOnGood_eq`**（New.AutomorphicForm.FormSpaces.GoodFormMultiplicities）：Let the parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`. Then a spherical Hecke operator away from `M` has the same trace on the good forms of `V` and of `V'`.

## 3. 共有の部分

どの枝にも支配されない New の宣言 776（小さい枝を含む）。二つ以上の枝から使われる。どの枝の組から届くかで分ける。

| 届く枝の組 | 宣言 | 主な概念 | 主な Lib のフォルダ |
|---|---:|---|---|
| ・・シーソー恒等式・ | 131 |  |  |
| ・・シーソー恒等式・・・・ | 74 |  |  |
| ・・シーソー恒等式・・ | 67 |  |  |
| ・・シーソー恒等式・・・・・ | 65 |  |  |
| ・ | 63 |  |  |
| （どの枝からも届かない：star_inequality が直接使う） | 47 |  |  |
| ・シーソー恒等式・ | 38 |  |  |
| ・ | 27 |  |  |
| （どの枝からも届かない：star_inequality が直接使う） | 27 |  |  |
| ・シーソー恒等式・・ | 24 |  |  |
| ・・シーソー恒等式・・・・ | 20 |  |  |
| （どの枝からも届かない：star_inequality が直接使う） | 16 |  |  |
| ・・シーソー恒等式・・・ | 16 |  |  |
| （どの枝からも届かない：star_inequality が直接使う） | 16 |  |  |
| ・ | 15 |  |  |
| ・・ | 15 |  |  |
| ・ | 13 |  |  |
| ・ | 11 |  |  |
| ・・シーソー恒等式・・・ | 9 |  |  |
| ・・ | 8 |  |  |
| ・ | 7 |  |  |
| シーソー恒等式・ | 7 |  |  |
| ・・・ | 6 |  |  |
| ・シーソー恒等式 | 6 |  |  |
| ・シーソー恒等式 | 5 |  |  |
| ・シーソー恒等式・・・ | 4 |  |  |
| （どの枝からも届かない：star_inequality が直接使う） | 4 |  |  |
| ・・シーソー恒等式・・・・ | 3 |  |  |
| ・・・ | 3 |  |  |
| ・・ | 3 |  |  |
| ・・・・ | 3 |  |  |
| ・・ | 2 |  |  |
| ・・ | 2 |  |  |
| ・・シーソー恒等式・・ | 2 |  |  |
| ・シーソー恒等式・・ | 2 |  |  |
| ・ | 2 |  |  |
| ・・シーソー恒等式・・ | 2 |  |  |
| ・・シーソー恒等式・・・ | 2 |  |  |
| ・・ | 1 |  |  |
| ・・・ | 1 |  |  |
| ・シーソー恒等式・ | 1 |  |  |
| ・・シーソー恒等式・・・ | 1 |  |  |
| ・・ | 1 |  |  |
| ・・・ | 1 |  |  |
| ・・・ | 1 |  |  |
| ・・シーソー恒等式 | 1 |  |  |
| ・ | 1 |  |  |

## 4. 枝と共有の部分の間の辺

支配木の性質から、外から枝の中へ入る辺は、枝の頂点へのものしか無い。枝から共有の部分へ出る辺の本数：

| 枝 | 共有の部分への辺 | 他の枝の頂点への辺 |
|---|---:|---:|
|  | 15349 | 2 |
|  | 2674 | 0 |
| シーソー恒等式 | 1498 | 0 |
|  | 446 | 0 |
|  | 211 | 0 |
|  | 178 | 0 |
|  | 284 | 0 |
|  | 178 | 0 |

## 5. 枝の頂点どうしの関係

`New.star_inequality` が直接使う枝：（`New.Data.mul_totalRemainder_le_of_short_target_family`）、（`New.Data.exists_targetMinorCoordinates_projectedPoincare`）、シーソー恒等式（`New.Data.seesaw_identity`）、（`New.Data.instHasLevelAndSizeBoundsEFilling`）、（`New.Data.sum_allowedLoss_mul_log_le`）、（`New.Data.le_finrank_ramifiedSourceForm`）、（`New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top`）。
ほかの枝は、二つ以上の枝から使われるので、支配木では `star_inequality` の直下に出る（道具の枝）。

| 枝の頂点 | この頂点を直接使う宣言 | その枝から届く他の枝の頂点（推移的に簡約） |
|---|---|---|
|  | `New.star_inequality` |  |
|  | `New.star_inequality` |  |
| シーソー恒等式 | `New.star_inequality` |  |
|  | `New.Data.hasAmplitudeBlocks_scaledPoincare`、`New.Data.isNearIsometry_e₀_comp_scaledPoincare`、`New.Data.map_scaledPoincare_eq_range_projectedPoincareAt`、`New.Data.poincareAt_besselPoint_besselForm`、`New.Data.poincare_eq_poincareMap_comp`、`New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` ほか |  |
|  | `New.Data.sum_gain_mul_log_sub_sum_gainExponent_mul_log_le`、`New.star_inequality` |  |
|  | `New.star_inequality` |  |
|  | `New.star_inequality` |  |
|  | `New.Data.charpoly_heckeOnGood_eq`、`New.Data.finrank_goodForm_inf_eigenPart_eq`、`New.Data.targetDim_eq_finrank_goodForm_spaceW` |  |

## 6. 大きい枝の中（支配木で二段下まで）

各行は、その枝の中で支配する宣言が 10 以上のもの。数は支配する New の宣言の数（自身を含む）。主張は docstring の先頭。

### ：`New.Data.mul_totalRemainder_le_of_short_target_family`（1365）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.Data.exists_normalizedChainVolume_at_goodTwists` | 528 | LowerBound.TheoremC | The normalized reciprocal is obtained from the same comparison data at every twist. Its archimedean and finite estimates use the chain log bounds. |
| 2 | `New.Rows.periodLift_injective` | 80 | LowerBound.ComparisonOperators.GluingMaps | The map `periodLift j` from good forms on `W_j` to tuples of forms on `V°` is injective. |
| 2 | `New.Data.mainPairTestCoefficient_spec` | 78 | LowerBound.HeckeValues.TestFormPairings | If `y` is a nonzero point of the integral vacuum, the test coefficient is nonzero, has the stated bound at infinity, and bounds a test-form pairing at each prime and twist of coprime modulus. The coefficient is the produ… |
| 2 | `New.Data.chainDeterminant_eq_pow_mul_prod_liftDeterminant_of_target_ne_zero` | 38 | LowerBound.ChainDeterminants.RallisProductDeterminant | The chain Gram determinant factors into the stage Gram determinants and the prescribed power of the twist modulus and Hecke ratios. The positive constant is given by the chain and stage determinants at the trivial twist. |
| 2 | `New.Data.norm_map_chainVolumeReciprocalAtVacuumPoint_one_le` | 27 | LowerBound.ChainVolumeBounds | At the trivial twist, the archimedean bound is the sum of the bounds for the stage reciprocals. |
| 2 | `New.Rows.isIntegralAndSmall_firstFactor` | 27 | LowerBound.ComparisonOperators.FirstFactorPairings | The values of the first factor `φ″_{ϑ,i}` are integral away from the level of `ϑ`, and, if `Q` is empty, their conjugates have squared norm at most `exp (f m b log² b)` (`IsIntegralAndSmall`). |
| 2 | `New.Data.comparisonOp_isOrthogonalToFalseLifts` | 14 | LowerBound.ComparisonOperators.OperatorHeight | The comparison operator sends the range of the lift to forms orthogonal to the false lifts. Here the adjoint of the gluing map on a lift is determined by the common period map. |
| 2 | `New.Data.normSqAt_comparisonOp_le` | 14 | LowerBound.ComparisonOperators.OperatorHeight | Let `φ` be a form on `V_j`, the target of the `j`-th lift at the trivial twist `1`, and `φ.normSqAt σ` the weighted sum over classes of the squared norms of its values after applying an automorphism `σ` of `ℂ`. The opera… |
| 2 | `New.Data.norm_padic_chainVolumeReciprocalAtVacuumPoint_le` | 12 | LowerBound.ChainVolumeBounds | Evaluate the reciprocal at the good twist of coprime modulus supplied at the finite place. The bound accounts for the stages and the chain scalar. |
| 2 | `New.Rows.twistFactor_mul_inner_adjoint_glue` | 11 | LowerBound.ComparisonOperators.GluingMaps | Let `y` be a good form on `W_j` and `ζ` a tuple of forms on `V°`. Take the inner product of `ζ` with the adjoint of the gluing map `glue j ϑ L` at the theta lift of `y`, and multiply it by `c ϑ`, the scalar that carries … |
| 1 | `New.Data.exists_spanningAuxiliaryForms_at_goodTwists` | 265 | LowerBound.TheoremC | The normalized first-path scalar gives a spanning set of auxiliary forms. Its inverse squared modulus is bounded at each of the supplied good twists. |
| 2 | `New.Data.span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` | 83 | LowerBound.AuxiliaryFormSpanning | The normalized first-path scalar is nonzero, is one at the trivial twist, and has the prescribed modulus. Its auxiliary forms span the target space. The former `exists_span_isAuxiliaryForm_eq_top` bundled the scalar and … |
| 2 | `New.Data.exists_transfersPeriods_of_turn` | 49 | LowerBound.AuxiliaryForms.DiagonalTurns | One turn. For `i, j < m` there are numbers `c ϑ ≠ 0`, of absolute value `turnRatio i j` up to a constant and a power of `Nm Q`, with `Q` the modulus of `ϑ`, such that for every turn at `(i, j)` path data `Ψ'` on the old … |
| 2 | `New.Data.isBranchingPairing_lastPathBranching` | 10 | LowerBound.AuxiliaryForms.LastPathData | The normalized integer branching matrix is a branching pairing for the weights and parameters at the nodes `(true, m, m)` and `(false, m, m)`. |
| 2 | `New.Data.isPathDatum_firstPathDatum` | 10 | LowerBound.AuxiliaryForms.GridFirstColumns | Put `m = D.m`. The function `Ψ⁰ = firstPathDatum ϑ`, the weighted sum of the translates of the indicator `firstPointDatum`, is a path datum on the first path, the edges from `(z, 0, i)` to `(z, 0, i + 1)` with `i < m`. I… |
| 1 | `New.exists_isRegularFamily` | 184 | LowerBound.RegularFamily | At every prime and embedding, the members of the family satisfy the specified local allowances for inverse ratios, projections to all lifts and main-pair pairings. |
| 2 | `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 183 | LowerBound.RegularFamily.TwistAtOnePrime | At the specified prime and embedding there is an `m`-fold twist with prime-to-`p` modulus, the inverse-ratio bound, and the separate bounds for the projection and the main-pair pairing. |
| 1 | `New.Data.exists_isTriangle` | 41 | LowerBound.ChainDeterminants.ChainGramForms | There are linear maps `d`, the descents, from `(i, n + 1)` to `(i + 1, n)` with the following properties. With the theta lifts `triangleLift` from `(i, n)` to `(i, n + 1)`, the group orders `triangleGLCard` as weights an… |
| 2 | `New.Data.exists_triangleTransposedLift_adjoint_comm` | 19 | LowerBound.ChainDeterminants.ChainGramForms | The second commutation relation in adjoint form, in the triangle `z = false` (the twisted one), for `i + n + 1 < D.m`, the number of lifts of the data `D`. The transposed lifts `triangleTransposedLift` go from `(i, j + 1… |
| 1 | `New.Data.chainReciprocalLogBound_add_sum_le` | 21 | LowerBound.ChainVolumeBounds | Sum the finite-place costs and combine the prime sum with the archimedean jet sizes. |
| 1 | `New.LValueData.inner_pairLift_self_eq_L` | 16 | ThetaLift.PairLifts.CharacterLiftNorm | The squared norm of the lift `X.pairLift`. Here `X` consists of chosen and twist places, row lengths, and a character `μ = X.u1Char` of `U(1)(𝔸)` of weight `-(X.rowLength τ + k)` at each infinite place `τ`, whose tame pa… |
| 1 | `New.Data.fitsParams_descentPair` | 14 | ThetaLift.SingleLifts.DescentPairOfData | The doubled parameter 2ς = `D.paramW` on W_j fits the j-th descent pair (W_j, V_j), that is: * it corresponds to the doubled parameter `paramV` on V_j; * at every infinite place, `numbering c` is the position, counted fr… |
| 2 | `New.Data.paramsCorrespond_descentPair` | 13 | ThetaLift.SingleLifts.DescentPairOfData | Let `ϑ` be a tame character and 1 ≤ j ≤ m. The doubled parameter 2ς = `D.paramW` on W_j (signs `D.signsW j`) and the doubled parameter `paramV` of the j-th descent pair `D.descentPair ϑ j` on V_j (all signs +) correspond… |
| 1 | `New.Data.triangleFirstLiftRallis_spec` | 12 | LowerBound.ChainDeterminants.FirstTriangleLift | Injectivity and inner product formula for `a = triangleFirstLift z ϑ i`, which copies a form from the corner `(0, 0)` of the triangle `z` to `(i, 0)` and lifts it to `(i, 1)`. Here `i < D.m`, the number of lifts of the d… |
| 1 | `New.Rows.modKernelScale_spec` | 10 | ThetaLift.Kernels.DefiniteKernelSize | The normalization is nonzero, clears denominators and satisfies the bound with the actual residue and jet factors. |

頂点の直下のうち、支配する宣言が 10 未満のもの：226 個（計 273 宣言）。

### ：`New.Data.exists_targetMinorCoordinates_projectedPoincare`（221）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.Data.localSourceModule_gauge` | 140 | UpperBound.Divisibility.LocalDivisibility | For `p` prime to the twist modulus norm `ϑ.normQ`, the composite lift of a ramified form in the local source module satisfies `GaugeLe 1 (p ^ (allowedLoss p - gain p))` for the chain datum. This is the gauge component of… |
| 2 | `New.Data.IsWeakChainDatum.gaugeLe_chain_on_fullMarkModule` | 57 | UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation | On the source module `Y ^ m M + p ^ j_p M`, the chain at the terminal rank has gauge at most `p` raised to the diagram comparison loss plus the nonnegative part of the marked neighbor loss, less the gain, when `p` is pri… |
| 2 | `New.Data.gaugeLe_terminalChain_at_N` | 57 | UpperBound.Divisibility.LevelPrime.ValuationAtLevel | **The prime `N`, valuation.** Let `m` be the number of lifts and `M` the principal level of the data `D`. Let `ϑ` be a twist, a character of `U(1)` of weight `0` whose tame part is non-trivial exactly on the finite set `… |
| 2 | `New.Data.le_divisibilityBound_sub_liftDiagramLoss` | 15 | UpperBound.Divisibility.GainComparison | The lower bound for one lift at a small nonsplit prime subtracts the collision sum and the diagram comparison loss. The restored gain counts the a-places whose rows were erased. |
| 1 | `New.Data.exists_exceptionalSourceCoordinates` | 37 | UpperBound.Divisibility.ExceptionalPrimes.ExceptionalMinorCoordinates | At a small exceptional prime, take the maximal minor of the augmentation of the matrix of the marked Hecke product. Its reciprocal measures the colength on the full integral source, and bounds the minor norm on the ramif… |
| 2 | `New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator` | 31 | UpperBound.Divisibility.ExceptionalPrimes.MarkOperator | Let `Λ` be a marked set of finite places above `p`, let `l ∈ Λ`, and let `j₀` be a natural number. The scaled Hecke operator at `l` acts on `D.SourceForm`, the forms of weight `D.columnCount` and level `D.levelX 0`; it i… |
| 1 | `New.Data.exists_sourceCoordinates_at_levelPrime` | 14 | UpperBound.Divisibility.SourceMinorCoordinates | At the level prime `p = D.N`, the adapted source coordinates have colength norm at most `p ^ (allowedLoss p * finrank ℂ SourceForm)` on the integral ramified source. Their coordinate lattice maps into the local source mo… |

頂点の直下のうち、支配する宣言が 10 未満のもの：25 個（計 29 宣言）。

**A＋B について**：Lean では A と B を一つの定理 `exists_family_covolumeSq_le` にまとめている（`New/Main.lean` の冒頭のコメント）。全部の辺の見方では、B の `Data.enough_forms` 自身が支配するのは 2 宣言だけで、B が使う filling とシーソー恒等式は C からも届くので枝の外に出る。存在定理を `choose` する辺と `finrank_rows_ne_zero` の辺を除くと、それらも A＋B の枝に入る（`edge-kinds.md`）。

