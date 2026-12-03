# `New.star_inequality` から Lib に着くまで：New の中の依存の構造

生成：`study/tools/star_structure.py`。機械の集計。枝の役割の名前（A・B・C など）は GUIDE と `New/Main.lean` の冒頭のコメントによる。

## 1. 規模

- `New.star_inequality` から New の中だけをたどって届く New の宣言：3424
- New の葉（New の宣言を一つも使わず、Lib と Mathlib だけを使う）：228
- Lib を直接使う New の宣言：0（0%）。Lib との境は下の端ではなく、全体に広がっている
- New の中での高さ（New の葉まで下る最長の段数）：`New.star_inequality` が 50

## 2. 枝

支配木で `New.star_inequality` の直下にある枝（New の宣言 10 以上）。枝の中の宣言は、その頂点の証明のためだけにある。

各列：**頂点**＝枝の中の New の宣言の数（頂点を含む。枝は、この頂点を頂点とする部分グラフ）。**中の辺**＝枝の中の宣言どうしの辺。**New へ**＝枝から枝の外の New の宣言（共有の土台など）への辺の本数／相手の宣言の数。**Lib へ**＝枝から Lib の宣言への辺の本数／相手の宣言の数。**深さ**＝頂点から New の辺だけを下って New の葉に着くまでの最長の段数（道は枝の外も通る）。主定理から使われる宣言の中では、枝の外から枝の中へ入る辺は、頂点へのものしか無い。

| 枝の頂点 | 役割 | 頂点 | 中の辺 | New へ（辺／相手） | Lib へ（辺／相手） | 深さ | 主な概念 | 主な Lib のフォルダ（辺） |
|---|---|---:|---:|---:|---:|---:|---|---|
| `New.Data.integral_forms_long_of_targetIndexNorm_le` |  | 2001 | 12355 | 16988／333 | 0／0 | 49 |  |  |
| `New.Data.exists_targetMinorCoordinates_projectedPoincare` |  | 266 | 722 | 3350／284 | 0／0 | 44 |  |  |
| `New.Data.seesaw_identity` | シーソー恒等式 | 147 | 403 | 2532／150 | 0／0 | 38 |  |  |
| `New.Data.instHasLevelAndSizeBoundsEFilling` |  | 50 | 101 | 808／120 | 0／0 | 32 |  |  |
| `New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` |  | 34 | 36 | 739／196 | 0／0 | 38 |  |  |
| `New.Data.sum_allowedLoss_mul_log_le` |  | 24 | 31 | 398／99 | 0／0 | 19 |  |  |
| `New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` |  | 14 | 19 | 251／69 | 0／0 | 32 |  |  |
| `New.Data.le_finrank_ramifiedSourceForm` |  | 11 | 22 | 157／38 | 0／0 | 28 |  |  |
| `New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le` |  | 11 | 10 | 283／95 | 0／0 | 37 |  |  |
| `New.Data.trace_heckeOnGood_eq` |  | 10 | 13 | 178／51 | 0／0 | 21 |  |  |

**`New.Data.integral_forms_long_of_targetIndexNorm_le`**（New.LowerBound.TheoremC）：Theorem C. For a linearly independent family of length `n`, suppose the coordinates define the target lattice at each allowed twist and its full-family minor norm is bounded by `p ^ e p`. Suppose the conjugate Gram determinants have norm at most `exp c` and `∑ p ∈ U, e p * log p ≤ δ` holds on every finite prime set `U` containing `S`. Then the target dimension times the main amount after the lift and chain errors is at most `c + 2 * δ` plus the codimension times the sum of the auxiliary form norm and inverse scalar log bounds.

**`New.Data.exists_targetMinorCoordinates_projectedPoincare`**（New.UpperBound.ProjectedPoincareLocalBounds）：If `p` is prime to the twist modulus norm `ϑ.normQ`, Theorem A(b) bounds the target minor norm by `p ^ (#t * primeSourceColength κ p - n * gainExponent p)`. The coordinates evaluate the lifted form at class representatives integral above `p`. At each twist the same representatives work for all embeddings over `p`, including conjugate embeddings.

**`New.Data.seesaw_identity`**（New.UpperBound.Seesaw.SeesawIdentity）：**Seesaw identity**. Let `D` be admissible data, with field `E = D.E`, number of lifts `m = D.m`, and hermitian spaces `X_j` (upper chain) and `Y_j` over `E`. Let `t` be a linear form on the values of forms on `X_0` and `g` an archimedean point of `U(Y_0)`. Then there is a number `c ≠ 0` such that every tame character `ϑ` has a chain datum `Ψ` with `lowerChain ϑ (𝒫 φ) = c • compositeLift ϑ Ψ φ` for all ramified source forms `φ` on `X_0`, where `𝒫 = D.poincareAt g t` is the Poincaré map from forms on `X_0` to forms on `Y_0`. The datum `Ψ` is a finitely supported function on `D.Translations`, the tuples of finite adelic matrices, one for each lift of the upper chain; its glued tensor is the sum of `Ψ x` times the vacuum data translated by `x`, and `compositeLift ϑ Ψ` is the upper chain from `X_0` to `X_m` with this tensor as data, restricted to `Y_m`. That `Ψ` is a chain datum (`IsChainDatum`) means that its support is admissible and supported at the level, its values are integral away from the modulus of `ϑ` and bounded if this is empty, and its glued tensor is invariant under the levels of the `X_j`.

**`New.Data.instHasLevelAndSizeBoundsEFilling`**（New.BesselPoincare.LevelAndVolume）：The filling data of `D` satisfy the standing hypotheses `PoincareMap.BesselSeriesData.HasLevelAndSizeBounds`: the level is the preimage of the principal level, reduction is onto, and the size inequalities hold.

**`New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top`**（New.UpperBound.TheoremASpanning）：Integral ramified forms whose projected lifts have squared norm at most `exp (mainAmount - m * totalRemainder + 2 * (∑ p, gain p * log p) + B + compositeLiftLogError + log projectedPoincareClassFactor)` for every translate and complex conjugate span the ramified source when `exp B` covers the short-basis threshold.

**`New.Data.sum_allowedLoss_mul_log_le`**（New.UpperBound.Divisibility.PrimeLossTotals）：The level term and the three small-prime sums together fit in the error budget.

**`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq`**（New.ThetaLift.UpperRow.ChainDatumExpansion）：Every chain datum `Ψ` has a weak chain datum `Ψ'`, obtained by expanding the gluing, such that on every source form `φ` (a form on `X_0` of level `D.levelX 0`) the two composite lifts agree: `compositeLift ϑ Ψ φ`, which lifts `φ` through the double lifts with the glued tensor of `Ψ` as data and restricts the result from `X_m` to its subspace `Y_m`, equals `restrictedChain ϑ Ψ' φ`, the combination `Ψ'` of chains of `m` single lifts, restricted in the same way.

**`New.Data.le_finrank_ramifiedSourceForm`**（New.AutomorphicForm.SourceForms.RamificationDimensions）：The ramified source forms have dimension at least `1 - f / (N - 1)` times the dimension of all source forms, where `f` is the number of infinite places of `E`.

**`New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le`**（New.MainInequality.Application.SecondMoment）：The second moment with the bound for the dimension of the target: `D.targetDim` times the sum over `s` in `D.chosenGL` of `‖L* s L‖²` is at most `#D.chosenGL secondMomentFactor D.b D.filling.sourceDim²`. Here `L = D.scaledPoincare` is the Poincaré map times `D.poincareScale`, and `L*` is its adjoint. `‖·‖` is the Hilbert–Schmidt norm, `D.b` is the scale `b` of the data, and `D.filling.sourceDim` is the dimension of the source.

**`New.Data.trace_heckeOnGood_eq`**（New.AutomorphicForm.FormSpaces.GoodFormMultiplicities）：Let the parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`. Then a spherical Hecke operator away from `M` has the same trace on the good forms of `V` and of `V'`.

## 3. 共有の部分

どの枝にも支配されない New の宣言 855（小さい枝を含む）。二つ以上の枝から使われる。どの枝の組から届くかで分ける。

| 届く枝の組 | 宣言 | 主な概念 | 主な Lib のフォルダ |
|---|---:|---|---|
| ・・シーソー恒等式・・ | 88 |  |  |
| ・・シーソー恒等式・・・・・・ | 71 |  |  |
| ・ | 69 |  |  |
| ・・シーソー恒等式・・・・・・・ | 63 |  |  |
| ・・シーソー恒等式・・・ | 54 |  |  |
| ・・シーソー恒等式・ | 46 |  |  |
| （どの枝からも届かない：star_inequality が直接使う） | 40 |  |  |
| ・シーソー恒等式・・ | 34 |  |  |
| ・・ | 33 |  |  |
| （どの枝からも届かない：star_inequality が直接使う） | 26 |  |  |
| （どの枝からも届かない：star_inequality が直接使う） | 26 |  |  |
| ・ | 25 |  |  |
| ・シーソー恒等式・・ | 20 |  |  |
| ・・シーソー恒等式・・・・・・ | 17 |  |  |
| （どの枝からも届かない：star_inequality が直接使う） | 15 |  |  |
| ・・ | 13 |  |  |
| ・・ | 13 |  |  |
| ・・シーソー恒等式・・・・ | 12 |  |  |
| ・・シーソー恒等式・・・・・ | 12 |  |  |
| ・ | 12 |  |  |
| ・ | 11 |  |  |
| ・・ | 10 |  |  |
| （どの枝からも届かない：star_inequality が直接使う） | 10 |  |  |
| ・シーソー恒等式・ | 9 |  |  |
| ・シーソー恒等式 | 9 |  |  |
| ・ | 8 |  |  |
| ・・・ | 8 |  |  |
| シーソー恒等式・・ | 7 |  |  |
| ・・・・ | 6 |  |  |
| ・シーソー恒等式 | 6 |  |  |
| ・ | 6 |  |  |
| ・シーソー恒等式・・・・・ | 5 |  |  |
| ・・シーソー恒等式・・・・・ | 5 |  |  |
| ・・シーソー恒等式・・・・ | 5 |  |  |
| ・ | 4 |  |  |
| ・・シーソー恒等式・・・・ | 4 |  |  |
| ・・シーソー恒等式・・・・・ | 3 |  |  |
| ・・・・ | 3 |  |  |
| ・・・ | 3 |  |  |
| ・・シーソー恒等式・・・・・ | 3 |  |  |
| ・シーソー恒等式・・ | 3 |  |  |
| ・・シーソー恒等式・・・・・ | 3 |  |  |
| ・・・・・ | 3 |  |  |
| ・シーソー恒等式・・・・ | 3 |  |  |
| ・・・ | 2 |  |  |
| ・・ | 2 |  |  |
| ・・ | 2 |  |  |
| ・・シーソー恒等式・・・ | 2 |  |  |
| ・シーソー恒等式・・・ | 2 |  |  |
| ・・シーソー恒等式・・・・・・ | 2 |  |  |
| ・・シーソー恒等式・・・・・ | 2 |  |  |
| シーソー恒等式・ | 2 |  |  |
| ・シーソー恒等式・・・ | 2 |  |  |
| ・・・ | 1 |  |  |
| ・・・ | 1 |  |  |
| ・シーソー恒等式・ | 1 |  |  |
| ・・シーソー恒等式・・・・ | 1 |  |  |
| ・・シーソー恒等式・・・・ | 1 |  |  |
| ・・・ | 1 |  |  |
| ・・・・ | 1 |  |  |
| ・・・・ | 1 |  |  |
| ・シーソー恒等式・・・ | 1 |  |  |
| ・・シーソー恒等式 | 1 |  |  |
| ・ | 1 |  |  |

## 4. 枝と共有の部分の間の辺

支配木の性質から、外から枝の中へ入る辺は、枝の頂点へのものしか無い。枝から共有の部分へ出る辺の本数：

| 枝 | 共有の部分への辺 | 他の枝の頂点への辺 |
|---|---:|---:|
|  | 16986 | 2 |
|  | 3348 | 2 |
| シーソー恒等式 | 2532 | 0 |
|  | 808 | 0 |
|  | 738 | 1 |
|  | 398 | 0 |
|  | 251 | 0 |
|  | 157 | 0 |
|  | 282 | 1 |
|  | 178 | 0 |

## 5. 枝の頂点どうしの関係

`New.star_inequality` が直接使う枝：（`New.Data.integral_forms_long_of_targetIndexNorm_le`）、（`New.Data.exists_targetMinorCoordinates_projectedPoincare`）、シーソー恒等式（`New.Data.seesaw_identity`）、（`New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top`）、（`New.Data.sum_allowedLoss_mul_log_le`）、（`New.Data.le_finrank_ramifiedSourceForm`）、（`New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le`）。
ほかの枝は、二つ以上の枝から使われるので、支配木では `star_inequality` の直下に出る（道具の枝）。

| 枝の頂点 | この頂点を直接使う宣言 | その枝から届く他の枝の頂点（推移的に簡約） |
|---|---|---|
|  | `New.star_inequality` |  |
|  | `New.star_inequality` |  |
| シーソー恒等式 | `New.star_inequality` |  |
|  | `New.Data.hasAmplitudeBlocks_scaledPoincare`、`New.Data.isNearIsometry_e₀_comp_scaledPoincare`、`New.Data.poincareAt_besselPoint_besselForm`、`New.Data.poincare_eq_poincareMap_comp`、`New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` |  |
|  | `New.star_inequality` |  |
|  | `New.Data.sum_gain_mul_log_sub_sum_gainExponent_mul_log_le`、`New.star_inequality` |  |
|  | `New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark`、`New.Data.localSourceModule_gauge`、`New.Data.weylNormSq_compositeLift_le` |  |
|  | `New.star_inequality` |  |
|  | `New.star_inequality` | 、 |
|  | `New.Data.charpoly_heckeOnGood_eq`、`New.Data.finrank_goodForm_inf_eigenPart_eq`、`New.Data.targetDim_eq_finrank_goodForm_spaceW` |  |

## 6. 大きい枝の中（支配木で二段下まで）

各行は、その枝の中で支配する宣言が 10 以上のもの。数は支配する New の宣言の数（自身を含む）。主張は docstring の先頭。

### ：`New.Data.integral_forms_long_of_targetIndexNorm_le`（2001）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.Data.isComparisonOperator_comparisonOp` | 300 | LowerBound.ComparisonOperators.OperatorHeight | The operators `U_ϑ = comparisonOp j L ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`, one for each twist `ϑ`, satisfy `IsComparisonOperator`. Here `glue_ϑ = glue j ϑ L` builds a form on `V_j` from a tuple of forms o… |
| 2 | `New.Rows.periodLift_injective` | 93 | LowerBound.ComparisonOperators.GluingMaps | The map `periodLift j` from good forms on `W_j` to tuples of forms on `V°` is injective. |
| 2 | `New.Rows.isIntegralAndSmall_firstFactor` | 27 | LowerBound.ComparisonOperators.FirstFactorPairings | The values of the first factor `φ″_{ϑ,i}` are integral away from the level of `ϑ`, and, if `Q` is empty, their conjugates have squared norm at most `exp (f m b log² b)` (`IsIntegralAndSmall`). |
| 2 | `New.Rows.twistFactor_mul_inner_adjoint_glue` | 24 | LowerBound.ComparisonOperators.GluingMaps | Let `y` be a good form on `W_j` and `ζ` a tuple of forms on `V°`. Take the inner product of `ζ` with the adjoint of the gluing map `glue j ϑ L` at the theta lift of `y`, and multiply it by `c ϑ`, the scalar that carries … |
| 2 | `New.Data.isOrthogonalToFalseLifts_comparisonOp` | 19 | LowerBound.ComparisonOperators.OperatorHeight | Let `D` be the data of the chain of lifts, `1 ≤ j ≤ D.m` and `ϑ` a twist. Let `z` be a lift: a form on `V_j` in the range of the theta lift `D.goodLift ϑ j` of the good forms on `W_j`; `D.descentPair ϑ j` is the datum of… |
| 2 | `New.Data.hasWeightNormSqLeIf_stackedDetProd` | 17 | LowerBound.ComparisonGeometry.LineCoordinates | At the `j`-th lift, take the product of the determinants of the constant rows `constantRows j i Y` stacked over variables with rows `FirstFactorIndex j`, as a polynomial in the first `D.posRank j` columns. Specialise the… |
| 2 | `New.Data.normSqAt_comparisonOp_le` | 16 | LowerBound.ComparisonOperators.OperatorHeight | Let `φ` be a form on `V_j`, the target of the `j`-th lift at the trivial twist `1`, and `φ.normSqAt σ` the weighted sum over classes of the squared norms of its values after applying an automorphism `σ` of `ℂ`. The opera… |
| 1 | `New.exists_isRegularFamily` | 184 | LowerBound.RegularFamily | At every prime and embedding, the members of the family satisfy the specified local allowances for inverse ratios, projections to all lifts and main-pair pairings. |
| 2 | `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 183 | LowerBound.RegularFamily.TwistAtOnePrime | At the specified prime and embedding there is an `m`-fold twist with prime-to-`p` modulus, the inverse-ratio bound, and the separate bounds for the projection and the main-pair pairing. |
| 1 | `New.Data.span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` | 172 | LowerBound.AuxiliaryFormSpanning | The normalized first-path scalar is nonzero, is one at the trivial twist, and has the prescribed modulus. Its auxiliary forms span the target space. The former `exists_span_isAuxiliaryForm_eq_top` bundled the scalar and … |
| 2 | `New.Data.span_short_lifts_eq_top` | 169 | LowerBound.AuxiliaryForms.SpanningForms | Short forms with integral lifts span the forms of principal level, for the given period transfer factors. |
| 1 | `New.Rows.stdClassSum_gramForm_kernelVector_eq_zero` | 142 | LowerBound.FalseLifts.PeriodVanishing | The case of `stdClassSum_gramForm_eq_zero` in which `ϑ h` is `kernelVector O b 𝔪 Ψ κ g h`, the vector of the values at `(g, h)` of the conjugate theta kernels of the pair `O.W, I_l`, one for each basis polynomial of weig… |
| 2 | `New.Rows.stdClassSum_gramForm_eq_zero` | 138 | LowerBound.FalseLifts.KernelPeriodVanishing | Let the archimedean parameter `l₀` on `W` correspond to the parameter `O.paramV` on `I_n` (`O.FitsParams`), and let the residue characters `O.tamePart` be nontrivial at the twist places. Let the algebraic form `Ξ` on `U(… |
| 1 | `New.Data.exists_transfersPeriods_first_last` | 126 | LowerBound.AuxiliaryForms.DiagonalTurns | There are numbers `c ϑ ≠ 0` whose absolute value is the product over `i, j < m` of `turnRatio i j ϑ`, up to a constant and a power of `Nm Q`, with `Q` the modulus of the twist `ϑ`, such that path data `Ψ'` on the first p… |
| 2 | `New.Data.exists_transfersPeriods_of_turn` | 99 | LowerBound.AuxiliaryForms.DiagonalTurns | One turn. For `i, j < m` there are numbers `c ϑ ≠ 0`, of absolute value `turnRatio i j` up to a constant and a power of `Nm Q`, with `Q` the modulus of `ϑ`, such that for every turn at `(i, j)` path data `Ψ'` on the old … |
| 2 | `New.Data.firstLastPathDatum_spec` | 23 | LowerBound.AuxiliaryForms.DiagonalTurns | The recursion transfers the periods with the product of the supplied single-turn factors. |
| 1 | `New.Data.mainPairTestCoefficient_spec` | 103 | LowerBound.HeckeValues.TestFormPairings | If `y` is a nonzero point of the integral vacuum, the test coefficient is nonzero, has the stated bound at infinity, and bounds a test-form pairing at each prime and twist of coprime modulus. The coefficient is the produ… |
| 2 | `New.Data.sharpnessVacuumScale_spec` | 65 | JetEstimates.Sharpness.AdmissibleData | Sharpness. Let `D` be admissible data for the parameters `P`, with `K = ℚ(√-d)` for the prime `d = P.d` and `E = D.E = P.E D.towerExp` the extension of `K` by the roots of unity of order `q₁ = D.q₁`. For degrees `l` with… |
| 2 | `New.Data.monomialKernelTestForm_spec` | 19 | LowerBound.HeckeValues.TestFormPairings | Seesaw factorisation. Let `p` be a prime with a chosen embedding `ℂ → ℂ_p`. Let `mainPair` be a main pair for `j` with point `z = mainPair.z`, and let `X` be the lift data of `mainPair` at the twist `ϑ`, with `p` prime t… |
| 1 | `New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant` | 69 | LowerBound.ChainDeterminants.RallisProductDeterminant | There are a constant `C > 0` and an integer `e` such that for every `m`-fold twist `ϑ` `det (Θ* Θ) = (C (Nm Q) ^ (e / 2) ∏_{1 ≤ i < j ≤ m} quotientRatio i j ϑ) ^ d ∏_{1 ≤ j ≤ m} λ_j`. Here `Θ = D.Θ ϑ` is the chain of lif… |
| 2 | `New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct` | 22 | LowerBound.ChainDeterminants.RallisProductDeterminant | **Norm of the chain.** For an `m`-fold twist `ϑ` let `Θ = D.Θ ϑ` be the chain of lifts from forms on `Y₀` to forms on `Y_m`, restricted to the target forms. There are a constant `C > 0`, an integer `e` and numbers `c ϑ` … |
| 2 | `New.Data.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm` | 18 | LowerBound.ChainDeterminants.RallisHeckeOperator | Let the doubled parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`: at each infinite place its entries are distinct and have the parity of `card D.RowIndex - 1`, and entries with different signs are a… |
| 2 | `New.Data.normDet_goodLift_sq_eq` | 12 | LowerBound.ChainDeterminants.RallisProductDeterminant | For `j : D.LiftIndex`, so `1 ≤ j ≤ m`, there is a constant `A ≠ 0` with the following property. For every tame character `ϑ`, let `u = D.goodLift ϑ j` be the lift `singleLift` restricted to the good forms on `W_j = D.spa… |
| 1 | `New.Data.exists_isTriangle` | 57 | LowerBound.ChainDeterminants.ChainGramForms | There are linear maps `d`, the descents, from `(i, n + 1)` to `(i + 1, n)` with the following properties. With the theta lifts `triangleLift` from `(i, n)` to `(i, n + 1)`, the group orders `triangleGLCard` as weights an… |
| 2 | `New.Data.exists_triangleTransposedLift_adjoint_comm` | 26 | LowerBound.ChainDeterminants.ChainGramForms | The second commutation relation in adjoint form, in the triangle `z = false` (the twisted one), for `i + n + 1 < D.m`, the number of lifts of the data `D`. The transposed lifts `triangleTransposedLift` go from `(i, j + 1… |
| 1 | `New.Rows.exists_gluingLattices` | 28 | LowerBound.ComparisonOperators.GluingData | Every residue matrix can be assigned an admissible lattice. Build the family by inserting each matrix in the finite residue space. |
| 2 | `New.Rows.DividedSplitting.exists_isGlued` | 27 | LowerBound.ComparisonGeometry.GluedLattices | Let `V.ε : N ⊕ m ≃ n` split the indices, let `ϖ` generate the product of the chosen places of `O`, and write `ι_e` for the inclusion matrix of `e`. For every `a × N` matrix `s` modulo `ϖ²` there is a divided lattice `L` … |
| 1 | `New.Data.norm_map_normalizedMainPairReciprocal_one_le` | 23 | LowerBound.HeckeValues.MainPairReciprocal | The archimedean bound for the reciprocal at the trivial twist. |
| 2 | `New.Data.norm_map_untwistedNormMultiplier_le` | 22 | LowerBound.HeckeValues.UntwistedPairNorm | The bound at infinity for the multiplier of the untwisted main lift. Taking the quotient cancels the common rank-dependent factor in the squared norms. |
| 1 | `_private.New.LowerBound.TheoremC.0.New.Data.chainReciprocalExponent_add_sum_le` | 20 | LowerBound.TheoremC | Sum the finite-place costs and combine the prime sum with the archimedean jet sizes. |
| 1 | `New.Data.isBranchingPairing_lastPathBranching` | 17 | LowerBound.AuxiliaryForms.LastPathData | The matrix `lastPathBranching` is a branching pairing for the weights and parameters at the nodes `(true, m, m)` and `(false, m, m)`. |
| 1 | `New.LValueData.inner_pairLift_self_eq_L` | 16 | ThetaLift.PairLifts.CharacterLiftNorm | The squared norm of the lift `X.pairLift`. Here `X` consists of chosen and twist places, row lengths, and a character `μ = X.u1Char` of `U(1)(𝔸)` of weight `-(X.rowLength τ + k)` at each infinite place `τ`, whose tame pa… |
| 1 | `New.Data.fitsParams_descentPair` | 14 | ThetaLift.SingleLifts.DescentPairOfData | The doubled parameter 2ς = `D.paramW` on W_j fits the j-th descent pair (W_j, V_j), that is: * it corresponds to the doubled parameter `paramV` on V_j; * at every infinite place, `numbering c` is the position, counted fr… |
| 2 | `New.Data.paramsCorrespond_descentPair` | 13 | ThetaLift.SingleLifts.DescentPairOfData | Let `ϑ` be a tame character and 1 ≤ j ≤ m. The doubled parameter 2ς = `D.paramW` on W_j (signs `D.signsW j`) and the doubled parameter `paramV` of the j-th descent pair `D.descentPair ϑ j` on V_j (all signs +) correspond… |
| 1 | `New.Data.triangleFirstLiftRallis_spec` | 13 | LowerBound.ChainDeterminants.FirstTriangleLift | Injectivity and inner product formula for `a = triangleFirstLift z ϑ i`, which copies a form from the corner `(0, 0)` of the triangle `z` to `(i, 0)` and lifts it to `(i, 1)`. Here `i < D.m`, the number of lifts of the d… |
| 1 | `New.Data.exists_firstPathPeriodTransfer` | 11 | LowerBound.AuxiliaryForms.LowerChainPairings | The analytic period transfer provides the factors and the proportionality at the restriction point. |
| 2 | `New.Data.gridPeriodsProportionalTo_lastPathPeriod` | 10 | LowerBound.AuxiliaryForms.LastPathPeriods | The last-path period factors through the finite pairing sum with the explicit real coefficient. Formerly `isProportional_lastPathPeriod`. |
| 1 | `New.Data.isPathDatum_firstPathDatum` | 11 | LowerBound.AuxiliaryForms.GridFirstColumns | Put `m = D.m`. The function `Ψ⁰ = firstPathDatum ϑ`, the weighted sum of the translates of the indicator `firstPointDatum`, is a path datum on the first path, the edges from `(z, 0, i)` to `(z, 0, i + 1)` with `i < m`. I… |
| 1 | `New.Data.norm_map_normalizedLiftVolumeReciprocal_one_le` | 11 | LowerBound.SingleLiftVolumeReciprocal | The archimedean bound for the normalized lift reciprocal, with the trivial twist throughout. |
| 1 | `New.Rows.modKernelScale_spec` | 10 | ThetaLift.Kernels.DefiniteKernelSize | The normalization is nonzero, clears denominators and satisfies the bound with the actual residue and jet factors. |

頂点の直下のうち、支配する宣言が 10 未満のもの：581 個（計 673 宣言）。

### ：`New.Data.exists_targetMinorCoordinates_projectedPoincare`（266）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.Data.targetIndexNorm_projectedPoincare_le` | 166 | UpperBound.ProjectedPoincareMinors | For projected Poincaré forms at an allowed twist, bound the full-family minor norm by `p` raised to the source colength bound times `t.card`, minus the integer gain times `n`. Each translate in `t` contributes the source… |
| 2 | `New.Data.zpow_smul_projectedPoincare_lift_mem_lattice` | 164 | UpperBound.ProjectedPoincareMinors | The normalized projected lift of a vector in the local source module is integral at each allowed twist. The scaling is the same for all twists at the prime of `ι`. |
| 1 | `New.Data.exists_sourceColengthNorms` | 71 | UpperBound.ProjectedPoincareLocalBounds | The local source coordinates can be chosen at all embeddings with bounds `κ ι` on their colength norms. At each rational prime `p`, the supremum `primeSourceColengthNorm κ p` is finite, and its logarithmic colength is at… |
| 2 | `New.Data.exists_localSourceModule_colengthNorm` | 69 | UpperBound.ProjectedPoincareLocalBounds | At an embedding over `p`, source coordinates exist with colength norm at most `p ^ (allowedLoss p * finrank ℂ SourceForm)` on the integral ramified source. Their coordinate lattice maps into the local source module. This… |

頂点の直下のうち、支配する宣言が 10 未満のもの：26 個（計 28 宣言）。

**A＋B について**：Lean では A と B を一つの定理 `exists_family_covolumeSq_le` にまとめている（`New/Main.lean` の冒頭のコメント）。全部の辺の見方では、B の `Data.enough_forms` 自身が支配するのは 2 宣言だけで、B が使う filling とシーソー恒等式は C からも届くので枝の外に出る。存在定理を `choose` する辺と `finrank_rows_ne_zero` の辺を除くと、それらも A＋B の枝に入る（`edge-kinds.md`）。

