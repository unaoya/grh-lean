# `New.star_inequality` から Lib に着くまで：New の中の依存の構造

生成：`study/tools/star_structure.py`。機械の集計。枝の役割の名前（A・B・C など）は GUIDE と `New/Main.lean` の冒頭のコメントによる。

## 1. 規模

- `New.star_inequality` から New の中だけをたどって届く New の宣言：9824
- New の葉（New の宣言を一つも使わず、Lib と Mathlib だけを使う）：1162
- Lib を直接使う New の宣言：7960（81%）。Lib との境は下の端ではなく、全体に広がっている
- New の中での高さ（New の葉まで下る最長の段数）：`New.star_inequality` が 86

## 2. 枝

支配木で `New.star_inequality` の直下にある枝（New の宣言 10 以上）。枝の中の宣言は、その頂点の証明のためだけにある。

各列：**頂点**＝枝の中の New の宣言の数（頂点を含む。枝は、この頂点を頂点とする部分グラフ）。**中の辺**＝枝の中の宣言どうしの辺。**New へ**＝枝から枝の外の New の宣言（共有の土台など）への辺の本数／相手の宣言の数。**Lib へ**＝枝から Lib の宣言への辺の本数／相手の宣言の数。**深さ**＝頂点から New の辺だけを下って New の葉に着くまでの最長の段数（道は枝の外も通る）。主定理から使われる宣言の中では、枝の外から枝の中へ入る辺は、頂点へのものしか無い。

| 枝の頂点 | 役割 | 頂点 | 中の辺 | New へ（辺／相手） | Lib へ（辺／相手） | 深さ | 主な概念 | 主な Lib のフォルダ（辺） |
|---|---|---:|---:|---:|---:|---:|---|---|
| `New.Data.integral_forms_long` | C：整な形式は長い | 3883 | 22929 | 23323／574 | 65150／3227 | 85 |  | Adelic 21414、PadicHodge 11940、Weil 9076、ClassField 8470 |
| `New.Data.exists_err_gaugeLe_compositeLift` |  | 924 | 4832 | 4612／336 | 4691／474 | 70 |  | Adelic 2646、General 692、Weil 578、GLn 498 |
| `New.Data.seesaw_identity` | シーソー恒等式 | 418 | 1632 | 3176／200 | 7311／703 | 69 |  | Adelic 4067、Weil 2709、General 409、GLn 46 |
| `New.Data.enough_forms` | B：十分な形式 | 403 | 993 | 3204／456 | 6634／462 | 81 |  | Adelic 2893、General 2885、DiscreteSeries 409、SiegelWeil 339 |
| `New.Filling.enorm_amplitudeSum_mul_le` |  | 339 | 1021 | 1487／234 | 4748／304 | 40 |  | General 3144、DiscreteSeries 963、Adelic 610、Shimura 23 |
| `New.Data.exists_besselSystem` | ベッセルの系 | 222 | 685 | 1069／265 | 3986／394 | 58 |  | General 2519、DiscreteSeries 1160、Adelic 125、Weil 79 |
| `New.Filling.sum_termSize_mul_le` |  | 178 | 368 | 1238／180 | 2408／189 | 41 |  | General 1196、Adelic 1172、DiscreteSeries 33、SiegelWeil 5 |
| `New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective` |  | 177 | 355 | 147／35 | 597／112 | 19 |  | General 335、DiscreteSeries 234、Adelic 21、Shimura 7 |
| `New.Parameters.exists_hasNormalForm` |  | 77 | 152 | 103／41 | 731／148 | 26 |  | General 404、CM 289、Adelic 29、Cohomology 8 |
| `New.Data.exists_poincareAt_eq_poincareMap_comp` |  | 68 | 154 | 796／157 | 2068／257 | 68 |  | Adelic 840、General 753、Weil 300、DiscreteSeries 140 |
| `New.Filling.nonempty_linkSplitting` |  | 66 | 115 | 667／157 | 991／105 | 33 |  | General 544、Adelic 438、DiscreteSeries 9 |
| `New.DiscreteSeries.IsSteep.exists_isStationary` |  | 55 | 196 | 19／12 | 34／12 | 8 |  | General 19、DiscreteSeries 13、Shimura 2 |
| `New.Data.instIsAdmissibleEFilling` |  | 52 | 100 | 1216／200 | 474／108 | 67 |  | Adelic 241、General 180、DiscreteSeries 18、GLn 17 |
| `New.Filling.sqrt_secondMoment_compl_besselS_le` |  | 48 | 56 | 540／157 | 696／87 | 44 |  | General 425、Adelic 239、DiscreteSeries 28、Shimura 2 |
| `New.Floors.Gauge.lintegral_le_of_shells` |  | 42 | 75 | 402／112 | 817／108 | 23 |  | General 667、DiscreteSeries 142、Adelic 7、Base 1 |
| `New.Data.span_short_integralRamified_eq_top` | A：短い形式（張る） | 40 | 56 | 1036／250 | 310／108 | 77 |  | Adelic 199、GLn 56、General 29、Weil 24 |
| `New.Data.isNearIsometry_e₀_comp_scaledPoincare` |  | 39 | 53 | 632／206 | 628／144 | 77 |  | Adelic 271、General 255、Shimura 25、LocalGL 24 |
| `New.Filling.lintegral_classCutoff_eq_unipotentCovolume` |  | 34 | 83 | 224／46 | 634／98 | 30 |  | General 388、Adelic 148、DiscreteSeries 49、Shimura 45 |
| `New.Filling.pairDiscriminant_sq_le` |  | 30 | 58 | 252／78 | 386／44 | 37 |  | General 209、Adelic 176、Base 1 |
| `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` |  | 28 | 50 | 233／47 | 352／106 | 41 |  | Weil 118、Adelic 115、General 56、CM 52 |
| `New.Filling.exists_lifts_linkDiscSq_le` |  | 23 | 39 | 257／66 | 438／78 | 26 |  | General 279、Adelic 147、DiscreteSeries 10、ClassField 2 |
| `New.Parameters.exists_isTightFrame_coprime` |  | 21 | 27 | 223／52 | 129／43 | 32 |  | Adelic 79、General 35、Weil 7、CM 7 |
| `New.Parameters.norm_jet_le_of_isVacuumCombination` |  | 19 | 18 | 172／45 | 362／150 | 41 |  | Weil 178、Adelic 139、General 27、ClassField 9 |
| `New.Filling.exists_isFillingData` |  | 19 | 19 | 57／39 | 626／196 | 16 |  | General 269、Adelic 252、SiegelWeil 59、DiscreteSeries 36 |
| `New.Parameters.norm_jet_jetSeries_le_one` |  | 18 | 28 | 41／26 | 192／84 | 42 |  | CM 100、General 52、Adelic 18、ClassField 9 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` |  | 18 | 27 | 251／84 | 440／74 | 24 |  | General 268、Adelic 83、SiegelWeil 60、DiscreteSeries 29 |
| `New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq` |  | 18 | 39 | 381／117 | 147／49 | 61 |  | Adelic 75、Weil 55、General 16、GLn 1 |
| `New.Filling.card_reducedImage_besselU` |  | 17 | 25 | 42／20 | 148／43 | 17 |  | General 92、Adelic 55、DiscreteSeries 1 |
| `New.Data.indexLe_normalizedPoincare` | A：短い形式（指数） | 16 | 15 | 399／109 | 184／46 | 78 |  | Adelic 137、General 38、GLn 9 |
| `New.Floors.Gauge.lintegral_mul_invDepthWeight_le` |  | 15 | 19 | 126／54 | 338／80 | 17 |  | General 244、DiscreteSeries 92、Adelic 2 |
| `New.Filling.isLatticeOfRank_and_pairDiscriminant_le` |  | 12 | 12 | 182／80 | 241／57 | 34 |  | General 152、Adelic 83、DiscreteSeries 6 |
| `New.Filling.HasCellRank.finrank_linkedX₀_add_sub` |  | 12 | 12 | 87／36 | 166／23 | 29 |  | General 110、Adelic 55、DiscreteSeries 1 |
| `New.Filling.isBoxPartitionOfUnity_reducedIndicator` |  | 11 | 10 | 101／54 | 200／74 | 27 |  | General 116、Adelic 65、DiscreteSeries 19 |
| `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` |  | 10 | 11 | 173／76 | 263／72 | 20 |  | General 178、DiscreteSeries 80、Adelic 5 |
| `New.Parameters.exists_isJetConjugation` |  | 10 | 9 | 139／42 | 168／74 | 34 |  | Weil 85、Adelic 49、CM 22、General 12 |
| `New.Data.trace_heckeOnGood_eq` |  | 10 | 13 | 215／65 | 115／50 | 59 |  | Adelic 95、DiscreteSeries 8、LocalGL 5、General 5 |
| `New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` |  | 10 | 12 | 128／54 | 197／38 | 16 |  | General 170、DiscreteSeries 25、Adelic 2 |

**`New.Data.integral_forms_long`**（New.Determinant.Twist.LongForms）：**Theorem C: integral forms are long.** Let `y_1, …, y_n` be independent target forms with `n ≥ (1 - 4 / b²) d`. Suppose that `y` has index at most `δ`: there are `δ_l ≥ 0` with `∑ δ_l log l ≤ δ` such that for each `ι` an `ι`-integral matrix, with determinant of valuation at most `δ_l`, takes `y` to forms integral at `ι`. Suppose that `y` has covolume at most `c`: the Gram determinant of every conjugate of the untwisted lift `D.Θ 1 y` is at most `exp c` in absolute value. Then `c + 2 δ ≥ d (D.mainAmount - 3 f a log⁴ b)`.

**`New.Data.exists_err_gaugeLe_compositeLift`**（New.UpperBound.Divisibility.LocalDivisibility）：**Divisibility of the composite lift.** There are real numbers `err p` with these properties. * (a) Each `err p` is non-negative. * (b) If `p ≠ N`, and `chiK d p = 1` (split primes) or `x₁ ≤ p`, then `err p = 0`. * (c) Every finite sum `∑ err p * log p` is at most `errorUnit`. * (d) For every prime `p` and every embedding `ιₚ` of `ℂ` in `ℂ_p`, the module of integral ramified source forms has a submodule `S`, over the ring `embValRing` of numbers that `ιₚ` sends to `p`-adic integers, of index dividing `p ^ l` for a natural number `l ≤ err p * dim`, such that the composite lift of every source form in `S` has valuation at least `gain p - err p`, for all twists `ϑ` of level prime to `p` and all chain data `Ψ`. Here `dim` is the dimension of the space of source forms, `N` the level, `x₁` the second cut-off and `chiK d` the quadratic character `χ_K` of the prime parameter `d`.

**`New.Data.seesaw_identity`**（New.UpperBound.Seesaw.SeesawIdentity）：**Seesaw identity**. Let `D` be admissible data, with field `E = D.E`, number of lifts `m = D.m`, and hermitian spaces `X_j` (upper chain) and `Y_j` over `E`. Let `t` be a linear form on the values of forms on `X_0` and `g` an archimedean point of `U(Y_0)`. Then there is a number `c ≠ 0` such that every twist `ϑ` has a chain datum `Ψ` with `lowerChain ϑ (𝒫 φ) = c • compositeLift ϑ Ψ φ` for all ramified source forms `φ` on `X_0`, where `𝒫 = D.poincareAt g t` is the Poincaré map from forms on `X_0` to forms on `Y_0`. The datum `Ψ` is a finitely supported function on `D.Translations`, the tuples of finite adelic matrices, one for each lift of the upper chain; its glued tensor is the sum of `Ψ x` times the vacuum data translated by `x`, and `compositeLift ϑ Ψ` is the upper chain from `X_0` to `X_m` with this tensor as data, restricted to `Y_m`. That `Ψ` is a chain datum (`IsChainDatum`) means that its support is admissible and supported at the level, its values are integral away from the modulus of `ϑ` and bounded if this is empty, and its glued tensor is invariant under the levels of the `X_j`.

**`New.Data.enough_forms`**（New.Reduction.ShortAndEnough）：**Theorem B**, the bound on the dimension spanned by few translates. The target has dimension `d_T = D.targetDim ≥ 1`, and there is a set `t` of elements of the finite group `D.chosenGL` with `#t · dim src ≤ 5 d_T log (1 + 2 b²)` such that the spaces `s 𝔭 src`, `s ∈ t`, span at least `(1 - 4 / b²) d_T` dimensions. Here `b = D.b = exp D.logB` is the weight at the `b`-places, `src` is the space of ramified source forms and `s 𝔭` is `D.normalizedPoincare s`.

**`New.Filling.enorm_amplitudeSum_mul_le`**（New.Spanning.RemainingTerms.Sum）：Let `E` be a CM field with a primitive root of unity of order 5040, and let `S` be data of the filling theorem over `E` that satisfy the standing hypotheses `S.IsAdmissible`. Let `T`, `T'` be subsets of `Γ* = S.remainingTerms` that are stable, that is, invariant on both sides under the rational points of the Bessel unipotent group. The product of the norms of the sums of the amplitudes of their terms over `(c, s, c')` is at most the sum, over a near representative of `T` and one of `T'`, of the square of the covolume `S.unipotentCovolume` times the product of the two sizes. A rational point `γ` lies over `(c, s, c')` if `h_c⁻¹ γ h_c'` (`h_c = S.classRep c`) is integral with reduction `s`. Its amplitude is the integral over the archimedean points `y` of `β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^*`, where `β_c = S.classCutoff c` and `W` is the cut Bessel function, the Bessel function times a cutoff in the length `besselLength` at each infinite place. A near representative of `T` over `(c, s, c')` is a `γ ∈ T` over `(c, s, c')` that is near (some archimedean point `y` and `γ⁻¹ y` are both reduced and of bounded size, `S.boxedPoints`), is the chosen element of its double coset under the groups `S.classUnipotent₀` and has a cell rank; there are none unless `S.Agrees s`. The size `S.termSize c c' γ` is `τ² (D_j / (n_p G ^ k)) ^ (1 / 2)`, where `j = S.cellRank γ` is the index of the cell of `γ`, `D_j = S.cellRankSecondMoment j`, `G = S.levelGauge j c c' γ` is its gauge, `n_p = S.pairCountScale` and `τ = S.tailScale`.

**`New.Data.exists_besselSystem`**（New.Spanning.Bessel.FillingData）：**Bessel functions at a real place**: for each infinite place `v : D.Φ` of the field of `D` there is a Bessel system `B : BesselSystem D.shape D.b D.f`. Such a system is a full Bessel function on the group G₁, the unitary group of the hermitian form of the shape `D.shape`, together with a cut version of bounded support, and the two satisfy the bounds listed in `BesselSystem`. It is built for the shape `D.shape` of the hermitian space Y₀ of `D`, with size parameter `D.b`, and the number `D.f` of infinite places sets the rate of decay. Its type (`IsDiscreteSeriesBessel`) is `(D.paramW v, D.columnCount v)`: the doubled parameter of the discrete series whose Bessel function is the full function, and the numbers of columns of each height in the weight of the representation on the values.

**`New.Filling.sum_termSize_mul_le`**（New.Spanning.RemainingTerms.Sum）：Let `S` be data of the filling theorem that satisfy the standing hypotheses `S.IsAdmissible`. For all classes `c`, `c'` let `P c c'` be a set of near pairs over `c`, `c'`. Suppose that for each pair, with a common lattice of corank `l` and discriminant `d`, there are `η > 0` and `D` such that `(d η)²` is at most the product of the two gauges, `D` bounds the constants `S.cellRankSecondMoment` of both cell ranks, and `τ ^ (l + 6) D η ^ (-k) ≤ B`, where `τ = S.tailScale`, `k = 𝔰.k` and `B ≥ 0`. Then the products of the sizes `S.termSize` of the two terms add up to at most `τ B`.

**`New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective`**（New.Appendix.DiscreteSeries.PositionGroup）：**The period over a group that maps onto the group of a position.** Let `(v, i₀)` be a stationary position of `U(η)` in `U(ε)` for the parameters `l = 2 λ` and `k = 2 λ'`: the columns `v₁, …, v_{d + 1}` of `v` are independent, their products vanish except that the last has norm `±1`, `i₀` is an isometry into their orthogonal complement and the identity on the common coordinates `X` (placed by `e`, `e'`), the weight `μ = l.lowestKType`, as a diagonal matrix, takes `v_j` to `v_{j + 1}`, and `i₀† μ i₀` is `μ' = k.lowestKType`. Let `l` be steep with `B ≥ 1`: on `X` the signs are `+1` and `μ = 0`, and off `X` the signs alternate and `μ` decreases strictly in `[-3 B, -B]`. Let `μ'` vanish on `X`, where the signs are `+1`, be nonnegative, and be at most `3 B` unless `U(η)` is compact. Let `HasLargeGap h` hold for `l` and `k`: the entries are distinct, of the parity of the dimension minus one, and entries of `λ` (resp. `λ'`) of opposite signs differ by at least `500 (dimension)³ + h`, the dimension being `card n` (resp. `card m`). Let `L` bound the entries of `l` and `k`, `N = card n + card m`, `β ≥ 10 ^ 12`, `β ≥ N + L` and `h ≥ 10 ^ 30 (N² log β)³`. Let `j : S →* U(ε) × U(η)` and write `j s = (g, g')`. Let `s ↦ g` be proper and onto `positionGroup ε v`, let `g - 1` take each `v_j` into the span of the earlier ones, with `σ s` the sum of the coefficients of `v_j` in `(g - 1) v_{j + 1}`, and let `g` act by `g'` on the image of `i₀` modulo `v₁, …, v_d`. For a right invariant measure `ν` on `S` that is finite on compact sets, the volume of the set where `‖g‖, ‖g'‖ ≤ β + 1` is at most `β ^ (20 N²)` times the norm of the integral of `laplaceIntegrand = c_l g * conj (c_k g') * exp (conj (σ s) - σ s)`, with the discrete series coefficients `c_l`, `c_k`.

**`New.Parameters.exists_hasNormalForm`**（New.Derivatives.FormalGroup.ThetaProducts）：Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be the product of `τ` with the class of `-p ^ e` in the group `Gal(E/K) = (ℤ/q₁)ˣ` of places. There are `ϖ` of valuation `ρ_p = varpiValuation P.d p` and integers `λ_{e j}` of `ℂ_p`, with the `λ_{e 0}` for odd `e` units if `p` is inert, such that the following holds. Take any resolution of the identity by vectors `u_j` of `Eⁿ`, taken `m_j` times and integral above `p`. Then the product `∏ θ(u_j† z) ^ m_j` times an integral series in the `y(u_j† z)` has the normal form.

**`New.Data.exists_poincareAt_eq_poincareMap_comp`**（New.Spanning.Unfolding.SeriesPeriod）：Let `D` be admissible data for the parameters `P`. They give the CM field `D.E`, the hermitian spaces `X₀` and `Y₀`, the source forms and the filling data `D.filling` with their Bessel function. For a real point `g` of the unitary group of `Y₀` and a linear form `t` on the space of values of the source forms, `D.poincareAt g t φ` is the form on `Y₀` of the chosen type and level whose Petersson product with every such form is the Bessel period of the source form `φ` (Riesz representation). There are `g` and `t` such that, for every `φ`, it is the Poincaré series of the Bessel function with the coefficients `D.sourceFormCoords φ`: the values at the class representatives of the translate of `φ` by the central element `D.latticeScale 0`, in the coordinates of the Bessel function.

**`New.Filling.nonempty_linkSplitting`**（New.Spanning.RemainingTerms.Cut）：**The splitting.** Let `γ` be a term of cell rank `j` over the classes `c`, `c'` with reduction `s`, where `s` is compatible with the unipotent character (`S.Agrees s`). Let `x` be a natural number that is at most the norm `S.meetNorm s` of the product of the places with `S.MeetsAt s`, and that is `1` unless `j = ϱ + 1` and the links of `γ` and `γ'` are equal. Then there is a `LinkSplitting`, which consists of the following. Its `complCols` are a basis of a complement of the intersection of the two links in the link of `γ`, of rank `S.linkCorank γ γ'`, the codimension of the intersection. Its `complLattice` is a lattice in the complement whose basis vectors have integral lifts modulo the intersection. The part `S.commonPart c c' γ γ'` of the lattice `L_γ` of the term that is common to the two links is a full lattice in `commonLink γ γ'`. Finally `(t * d * x) ^ 2 * D ≤ 𝗀* ^ 2`. Here `t` is the torsion index `S.torsionIndex` of the matrix of `γ` in the bases of the lattices of `c` and `c'`, `d` is the discriminant of the common part, `D` is the squared discriminant of the lattice in the complement, and the gauge `𝗀* = S.levelGauge j c c' γ` is a power of the congruence level `M` times `S.minorGauge j c c' γ / (S.N ^ f * S.minorNorm j γ)` times the larger of `S.termDiscNorm γ` and `S.N ^ f * S.minorNorm j γ`, with `f` the number of infinite places.

**`New.DiscreteSeries.IsSteep.exists_isStationary`**（New.Appendix.DiscreteSeries.StationaryPosition）：**The stationary position.** Let `l` be steep for `(X, L, B)` with `B ≥ 1`: on `X` the signs `ε` are `+1` and the weight `μ` of its lowest `K`-type is `0`, and on the other `L` coordinates the signs are `+, -, …` and `μ` decreases strictly in `[-3 B, -B]`. Let the weight `μ'` of the lowest `K`-type of `k` vanish on `X`, where the signs `η` are `+1`, and increase strictly in `[0, B']` on the other `L'` coordinates, where the signs are `+, -, …`. Let `B' ≥ 0` and `L = L' + 2 d + 1`. Then there is a stationary position `(v, i₀)` with `j₀ = d + 1` vectors. Moreover `v_{j₀}` has the norm `(-1) ^ L'`, and the entries of the `v_j`, of `i₀` and of `μ ^ a v₁` for `a ≤ 2 d` have modulus at most `(3 B + B') ^ L`.

**`New.Data.instIsAdmissibleEFilling`**（New.Spanning.Unfolding.FillingAdmissible）：The filling data of `D` satisfy the standing hypotheses `New.Filling.IsAdmissible`: the level is the preimage of the principal level, reduction is onto, and the size inequalities hold.

**`New.Filling.sqrt_secondMoment_compl_besselS_le`**（New.Spanning.Unfolding.SquareExpansion）：Let `E` contain a primitive `5040`-th root of unity, let the filling `S` be admissible (`IsAdmissible`), and let `Ω` avoid the cosets of the reduction of the Bessel subgroup by the roots of unity `ζ ≠ 1`. For each block over `Ω` and each link, sum the amplitudes for the cut Bessel function of the terms with that link and nonzero `termDisc`; let the squared norms of these sums (`linkSecondMoment`) add up to at most `C unipotentCovolume²`, with `C ≥ 0` and the positive constant `unipotentCovolume` that stands for the covolume of the unipotent lattice at a class. Then the second moment over `Ω` of the terms off the Bessel subgroup, for the full Bessel function, has square root at most `C^(1/2) + b⁻¹⁵ 𝒟_id^(1/2)`, where `b = S.b` and `𝒟_id = identitySecondMoment` is the order of the reduction of the Bessel subgroup times the number `sourceDim` of pairs of a class and a coordinate.

**`New.Floors.Gauge.lintegral_le_of_shells`**（New.Spanning.Frames.Shells）：**The sum over the shells.** Let each `S i` be a shell of height `2 ^ i` for the gauge `Γ` and `p`, `q`. Let the `S i` cover the support of `f`. Let `j ≤ 𝔰.ϱ`, and let `p`, `q` be heads of length `j` (`Γ.IsHead`). Let `W` be a cut Bessel function (`F.IsCut W`), and let `V ≥ 1` with `F.FloorMassLe j V 1`. Suppose `f x ≤ F.formMajorant j p q W x` for all `x`. Suppose also that if `e < 1`, then `f x ^ 2 ≤ (V * e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q W x` for `x ∈ F.positions`. Let `9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ F.volumeExponent`. Then `F.headDensity j p q` times the integral of `f` over `T.G` is at most `V * min 1 e ^ r * Γ.loss ^ (4 * 10 ^ 8 * 𝔰.n ^ 4) * F.shellNormalization W`.

**`New.Data.span_short_integralRamified_eq_top`**（New.Reduction.ShortAndEnough）：**Theorem A (a).** The source is spanned by the forms `φ` that are integral at every prime `l` and `l`-adic place of `ℂ` and satisfy `‖Θ₁ s 𝔭 φ‖_σ² ≤ exp (main - m rem + f a log⁴ b)` for all `s` in the finite group `D.chosenGL` and all automorphisms `σ` of `ℂ`. Here `s 𝔭 = D.normalizedPoincare s` maps the source to the target, `Θ₁ = D.Θ 1` is the chain of `m = D.m` lifts for the trivial twist, and `‖·‖_σ²` is the squared norm of the conjugate form. In the bound: * `main = D.mainAmount` is `m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`, summed over all infinite places `τ`, where `k = D.k` is the rank of the source, `κ` the weight, `s_∞ = D.jetSize` the size of a derivative of given order and `s_fin = D.primeSum` the prime sum for its divisibility; * `rem = D.totalRemainder` is `∑ (s_fin(a, τ) - s_main)`, summed over the `a`-places `τ`, with the main part `s_main = D.mainPrimeSum`; * `f = D.f` is the number of infinite places, `a = D.a` is the long order `x b`, and `log b = D.logB` is the logarithm of the weight `b`.

**`New.Data.isNearIsometry_e₀_comp_scaledPoincare`**（New.Spanning.SecondMoment.SpanningTheorem）：**Good forms.** The composite `e₀ P` of the scaled Poincaré map `P = D.scaledPoincare` with the projector `e₀ = D.e₀` onto the good forms on `Y₀` is almost an isometry in mean square (`IsNearIsometry`): `‖e₀ P pr_U‖² ≥ dim U - 5 b⁻⁴ D_X` for every subspace `U` of the source. Here `‖·‖` is the Hilbert–Schmidt norm, `pr_U` the orthogonal projection onto `U`, `b = D.b`, and `D_X` is the dimension of the source.

**`New.Filling.lintegral_classCutoff_eq_unipotentCovolume`**（New.Spanning.Unfolding.CutoffIntegral）：Let `E` contain a primitive 5040th root of unity and let `S` be admissible. For every class `c` and archimedean point `y`, the integral of the cutoff `u ↦ S.classCutoff c (u y)` over the real unipotent group 𝖴_∞, for the product of the Haar measures `New.Shape.besselHaar`, is the number `S.unipotentCovolume`, which depends neither on `c` nor on `y`. A case of the covolume computation for Heisenberg radicals, with a fixed product Haar measure in place of Tate's self-dual measures.

**`New.Filling.pairDiscriminant_sq_le`**（New.Spanning.RemainingTerms.Gain）：**Gain.** Let `γ`, `γ'` be rational terms of cell ranks `j`, `j'` over one block: two classes `c`, `c'` and an element `s` of `S.ResidueGL` to which both reduce after translation to the lattices of the classes. Let `s` agree and let `x` be at most `S.meetNorm s`, the product of the norms of the places at which `s` meets (modulo such a place the spans of the frame and of its image under `s` share a nonzero vector). The common lattice `S.pairLattice` is the part of `L_γ ∩ L_γ'` in `commonLink γ γ'`, the subspace of `X₀` common to the two links, for the lattices `L_γ`, `L_γ'` of the terms. Its discriminant is at most `(2 / M) ^ (c⁺ f)` times the geometric mean of the gauges `S.levelGauge`, each the larger of `S.N ^ f * minorNorm` and `termDiscNorm`, divided by the two isotropic row indices, times `M ^ (2 min(ϱ, j) f)`, `j'` for `γ'`. Here `M = S.M` is the level, `c⁺ = S.linkCorank γ γ'` is the codimension in each link of the intersection of the two, and `f` is the number of infinite places. The bound may be divided by `x` if `c⁺ = 0` and `γ` has the top rank `𝔰.ϱ < j`. The inequality is stated squared.

**`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`**（New.Derivatives.Vacuum.StandardDataProducts）：Let `f` be standard data of level `δ ≠ 0` on a standard space `V`, that is, an integral combination of images of the integral vacuum under the finite Heisenberg operators of points that `δ` makes integral above `p`, and let `N = δ δ̄`. There are vectors `u j` with multiplicities `m j` forming a resolution of the identity (`IsResolution u m`), with each `finiteImage (u j)` integral at the places above `p`. For these, the Taylor series of the theta function of `f` at `δ̄ (areaScale / cmPeriod) z`, read in `ℂ_p` through `ιₚ`, is `(∏ θ(u_j† z) ^ m j) ^ N` times an integral series in the parameters of the curve at the forms `u_j† z`.

**`New.Filling.exists_lifts_linkDiscSq_le`**（New.Spanning.RemainingTerms.LinkLattice）：Let `γ` be a rational element of cell rank `j` whose adelic form `k = S.translateByClassReps c c' γ` keeps the standard lattice `Λ₀` and has the image `t` under the reduction map `S.reduction` to the finite group `S.ResidueGL`. Let the columns of `v` be a basis of the link of `γ`, and let `A` be the span of the isotropic `e₁, …, e_ϱ`. Let `w` be the product of three lattice indices: `isotropicRowsIndex j k`, the same for `k⁻¹`, and `torsionIndex k`. Then for some invertible finite-adelic `e` the columns of `v e` have integral lifts, and the squared discriminant `linkDiscSq` of their lattice, times `w ^ 2`, is at most the square of `S.minorNorm j γ`, which is `Nm (S.subframeMinor j γ) / N ^ (2 f)` for `-N` the norm of the last frame vector and `f` the number of infinite places. Moreover `w ≠ 0`, that is, the three indices are finite.

**`New.Parameters.exists_isTightFrame_coprime`**（New.Derivatives.Vacuum.ShortVectors）：Let `E = P.E s = K(ζ)`, where `K = ℚ(√-d)` and `ζ = P.ζ s` is a primitive root of unity of order `q₁ = P.q₁ s`. Put `β = (1 + √-d) / 2` and let `j` be the least integer with `2 ^ j ≥ q₁`. The vectors `e i = dualVector i`, `i < φ(q₁)`, are `conj β ^ j` times the basis of `E/K` dual to the powers of `ζ` under the trace. A tight frame of length `h` is a finite family `v` in the lattice `𝔞₀ = E ∩ α Ô`, with `α` the idele of the Weil data, such that `∑ i, σ(v i) conj (τ(v i)) = h δ(σ, τ)` on the CM type. There is such a frame whose length `h` is `dualResolutionFactor = q₁ (1 + ∑ i, ∑ τ, ｜τ(e i)｜ ^ 2) + β ^ j + conj β ^ j`, is prime to `q₁`, and which contains the vector `ζ e (φ(q₁) - 1)`.

**`New.Parameters.norm_jet_le_of_isVacuumCombination`**（New.UpperBound.Kernels.JetConjugatesAndBounds）：Size of jets. Let `f = ∑ r x • (translate by x of the integral vacuum)` be a finite combination, on the space of maps between the standard hermitian spaces of ranks `n` and `n'` over `P.E s`, with `∑ ‖τ (r x)‖ ≤ B` for every automorphism `τ` of `ℂ`. Move it by the points `g` and `h` of the finite adelic unitary groups under the Weil representation `pairWeil` of the dual pair, twisted by automorphic characters `a` and `b`, and take the Taylor series of its theta function at scale `c * P.jetScale s`. The jet along `Q` is `Q(∂)` of this series at `0`. If `0 ≤ A`, `‖σ c‖ ^ 2 / P.bigOmega s ≤ T`, and `‖σ Q(z)‖ ≤ A * exp (w + L R)` whenever `∑ ‖σ z_i‖ ^ 2 ≤ T (2 L + 2) R`, then the conjugate by `σ` of the jet has norm at most `P.jetSizeBound s n n' B L w * A`.

**`New.Filling.exists_isFillingData`**（New.Spanning.MainTerm.FillingLevel）：Let `ϱ = 𝔰.ϱ` be the number of hyperbolic planes, `k = 𝔰.k` the dimension of the definite summand `X₀`, and `S.latticeMiddle` the Gram matrix of `X₀ ⊕ E z` in the lattice basis. The product of the completions at a conjugation-stable finite set `T` is a finite place `P` with a place datum `F`, with 3ϱ + 6 further hyperbolic pairs and an orthonormal part of size `k - (6ϱ + 13)`, that satisfies `New.Filling.IsFillingData`.

**`New.Parameters.norm_jet_jetSeries_le_one`**（New.Derivatives.Vacuum.Divisibility）：**Integrality of the derivatives.** Let `E = P.E s` be the cyclotomic extension at level `s` of `K = P.K = ℚ(√-d)`, and `V` a hermitian space over `E` with all signs `+1` and the identity matrix as adelic point (`IsStd`). Standard data of level `δ ≠ 0` at `p` (`standardData`) are the combinations, with coefficients in the ring `embValRing` of complex numbers that are integral in `ℂ_[p]`, of the translates of the integral vacuum in `𝒮 V` by the adelic points `x` such that `δ * x` is integral above `p`. Let `f` be such data and let `F` be the Taylor series at `0` of the theta function of `f` at `conj δ * d * jetScale * z`. For a polynomial `Q` with coefficients in `embValRing`, in variables indexed by (infinite place of `E`, coordinate), the derivative `Q(∂) F` at `0` (`jet`) has norm at most one in `ℂ_[p]`.

**`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le`**（New.Spanning.Frames.FiniteShells）：The sum over the shells at the finite places. Let `F` be a large lattice datum with level unit `g = F.levelUnit`, let `Γ = h.gauge α` be the gauge of scale `α`, let `p`, `q` be heads of length `j ≤ 𝔰.ϱ` for `Γ`, let `g⁻¹` have size 1 if `j ≠ 0`, and let `r + 10⁸ 𝔰.n⁴ ≤ 𝔰.k`. Let `f` lie below the majorant `F.formMajorant` of `p`, `q` and the Bessel vector of `Z` and, if `e < 1`, have a square at most `(e ^ s)²` times `Γ.weightedSquareProduct` at every position, where `s = F.volumeExponent`. Then `F.headDensity j p q` times the integral of `f` is at most `min 1 e ^ r · Z.massRatio · Γ.loss ^ (10⁹ 𝔰.n⁴)`.

**`New.Data.IsChainDatum.exists_isWeakChainDatum_compositeLift_eq`**（New.UpperBound.Divisibility.ChainDatumExpansion）：Every chain datum `Ψ` has a weak chain datum `Ψ'`, obtained by expanding the gluing, such that on every source form `φ` (a form on `X_0` of level `D.levelX 0`) the two composite lifts agree: `compositeLift ϑ Ψ φ`, which lifts `φ` through the double lifts with the glued tensor of `Ψ` as data and restricts the result from `X_m` to its subspace `Y_m`, equals `restrictedChain ϑ Ψ' φ`, the combination `Ψ'` of chains of `m` single lifts, restricted in the same way.

**`New.Filling.card_reducedImage_besselU`**（New.Spanning.Unfolding.ReducedGroups）：The order of `Ū = S.reducedImage besselU`, the reduction of the integral points of the Bessel unipotent group, is `S.unipotentOrder = M ^ (f ϱ (2k + 2ϱ + 1))`. Here `M` is the product of the two level primes, `f` the number of infinite places of `E`, `k` the dimension of `X₀` and `ϱ` the number of hyperbolic planes.

**`New.Data.indexLe_normalizedPoincare`**（New.Reduction.ShortAndEnough）：**Theorem A (b).** A finite family `y` of target forms `s 𝔭 φ = D.normalizedPoincare s φ`, with `s` in a set `t` of translates and `φ` in the source `src = D.ramifiedSourceForms` integral at every `ι`, has logarithmic index at most `δ = #t · dim src · 2 f a log³ b` in the target lattice.

**`New.Floors.Gauge.lintegral_mul_invDepthWeight_le`**（New.Spanning.Frames.Depth）：Let the head p of length j ≤ ϱ be adapted, x a position and j ≤ b. Let Φ be measurable, left invariant under `partialUnitriangularGroup b` and zero off the points near at b. Integrate Φ(g) times the inverse weight at `weylElem j p * g` against the convolution of the Heisenberg measures of the floors below j with a measure ρ. The result is at most the product over a < j of the `F.floorModulus a (p a)⁻¹`, times `Γ.floorsConst`, times the integral of Φ against ρ.

**`New.Filling.isLatticeOfRank_and_pairDiscriminant_le`**（New.Spanning.RemainingTerms.Gain）：Let `γ`, `γ'` lie in `S.termsOver c s c'` and have cell ranks `j`, `j'` (`S.HasCellRank`), where `s` agrees (`S.Agrees`, a condition on the unipotent character). Then `L₁₂ = S.pairLattice c c' γ γ'`, the part of `L_γ ∩ L_γ'` in `commonLink γ γ'`, is a full lattice in that subspace, and its discriminant `S.pairDiscriminant` is at most that of `S.commonPart`, the part of `L_γ` there, times the torsion index of `γ'`, the index of `Λ ∩ A + k (Λ ∩ A)` in `Λ ∩ (A + k A)` for `k = S.translateByClassReps c c' γ'`.

**`New.Filling.HasCellRank.finrank_linkedX₀_add_sub`**（New.Spanning.Unfolding.TermStructure）：If `γ` has the cell rank `j`, then `finrank E (linkedX₀ γ) + (j - ϱ) = 𝔰.k`, the dimension of `X₀`. So `X₀^γ` has corank `1` in `X₀` for `j = ϱ + 1` and corank `0` otherwise.

**`New.Filling.isBoxPartitionOfUnity_reducedIndicator`**（New.Spanning.Unfolding.Packing）：The indicator of the reduced points for the chosen set of representatives is a partition of unity in boxes (`IsBoxPartitionOfUnity`) for every class `c`.

**`New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads`**（New.Spanning.Frames.Gains）：Let `W` be a cut Bessel function, `p` a head of length j = i + 1 ≤ ϱ, `q` a second sequence of units, `x` a position and `F.groupMeasure` a Haar measure, and let `ξ = (1 / p_i - 1 / q_i) / F.levelUnit` be a unit. Then the square of the L¹ norm `F.formIntegrandL1Norm j p q W x 1` of the form integrand with weight `1` at `x` is at most `(P.kernelBound / P.modulus ξ) ^ card F.FreeIndex` times `Γ.weightedSquareProduct j p q W x`, the product of the second moments of the two correlations with `Γ.floorsConst ^ 3` and the squares of the `F.floorModulus a (p a)⁻¹` over a < j.

**`New.Parameters.exists_isJetConjugation`**（New.UpperBound.Kernels.JetConjugatesAndBounds）：Galois conjugates of jets. Let `V` be a hermitian space over `E P s` that is standard: its signs `ε` at the infinite places are `+1` and its point, an adelic basis that diagonalizes the form, is the identity matrix. Let `σ` be an automorphism of `ℂ` over `K`. Then there are a scale `t`, a finite adele `b` and a `σ`-semilinear map `L` with the laws of `New.Parameters.IsJetConjugation`. First, `｜t｜² = 1/Ω` for `Ω = P.bigOmega s = exp (γ - Re L'/L(1, χ_K)) * 2π / rd_E`, with `γ` Euler's constant, `χ_K` the quadratic character of `K` and `rd_E` the root discriminant of `E`. Next, `L` keeps the span `V.finitePart` of the finite translates of the vacuum; there it takes translation by `x` to translation by `b x`, and the jets of `L f` at scale `t` are the `σ`-conjugates of those of `f` at scale `P.jetScale s`. Finally `σ (selfDualAddChar z) = selfDualAddChar (b b̄ z)`.

**`New.Data.trace_heckeOnGood_eq`**（New.Spanning.Multiplicities.EqualMultiplicities）：Let the parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`. Then a spherical Hecke operator away from `M` has the same trace on the good forms of `V` and of `V'`.

**`New.Floors.Gauge.pivotL1Norm_sq_le_of_deep`**（New.Spanning.Frames.Gains）：**Gain from a deep vector.** Let `x` be a position and `k` a pairing kernel (`F.IsPairingKernel`), and suppose that for each `σ` in `floorGroup l` with k(σ g, σ g x) ≠ 0 some vector from floor `l` on has depth at least `ε⁻¹` at `σ g`. Then the square of `F.pivotL1Norm`, the integral over floor `l` of the modulus of the correlation from floor `l + 1` on, is at most `ε ^ F.volumeExponent` times `Γ.floorsConst` times the sum of the weighted squared correlations from floor `l` on, divided by the weight `F.depthWeight` of length `l`.

## 3. 共有の部分

どの枝にも支配されない New の宣言 2441（小さい枝を含む）。二つ以上の枝から使われる。どの枝の組から届くかで分ける。

| 届く枝の組 | 宣言 | 主な概念 | 主な Lib のフォルダ |
|---|---:|---|---|
| C：整な形式は長い・B：十分な形式・ | 107 |  | General 781、Adelic 721、DiscreteSeries 121 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・A：短い形式（張る）・・A：短い形式（指数） | 92 |  | Adelic 131、ClassField 42、General 3 |
| C：整な形式は長い・シーソー恒等式・B：十分な形式・A：短い形式（張る）・A：短い形式（指数） | 91 |  | Adelic 198、Weil 136、DiscreteSeries 31 |
| C：整な形式は長い・B：十分な形式・ベッセルの系・・・・A：短い形式（張る）・・・A：短い形式（指数）・・・ | 84 |  | General 914、DiscreteSeries 50、Adelic 2 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・ベッセルの系・・・A：短い形式（張る）・・・A：短い形式（指数）・ | 81 |  | General 16、Adelic 3、Shimura 2 |
| C：整な形式は長い・B：十分な形式・・・ | 63 |  | General 572、Adelic 301、DiscreteSeries 78 |
| C：整な形式は長い・B：十分な形式・・ | 61 |  | General 916、Adelic 268、SiegelWeil 203 |
| C：整な形式は長い・B：十分な形式・・・・・・ | 57 |  | Adelic 259、General 254 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・ベッセルの系・・・A：短い形式（張る）・・・A：短い形式（指数） | 56 |  | Adelic 5、General 1 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・ベッセルの系・・・・A：短い形式（張る）・・・・・・・A：短い形式（指数）・・ | 55 |  | General 60、ClassField 21、Adelic 19 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・・・A：短い形式（張る）・・・A：短い形式（指数） | 55 |  | Adelic 104、General 15 |
| C：整な形式は長い・B：十分な形式・・・・・・・・ | 52 |  | General 373、Adelic 152、DiscreteSeries 3 |
| C：整な形式は長い・・B：十分な形式・A：短い形式（張る）・A：短い形式（指数） | 50 |  | Adelic 247、Weil 106、General 89 |
| C：整な形式は長い・B：十分な形式・ベッセルの系・・・・A：短い形式（張る）・・・A：短い形式（指数）・ | 48 |  | General 758、DiscreteSeries 202、Adelic 13 |
| C：整な形式は長い・シーソー恒等式・B：十分な形式・ベッセルの系・・・A：短い形式（張る）・・A：短い形式（指数） | 45 |  | General 10、DiscreteSeries 9、Weil 4 |
| C：整な形式は長い・B：十分な形式・・・・ | 43 |  | General 261、Adelic 145、DiscreteSeries 17 |
| C：整な形式は長い・B：十分な形式・ベッセルの系・・・A：短い形式（張る）・・A：短い形式（指数） | 43 |  | General 543、DiscreteSeries 173、Adelic 15 |
| C：整な形式は長い・B：十分な形式・ベッセルの系・・・・A：短い形式（張る）・・・A：短い形式（指数）・・ | 42 |  | General 646、DiscreteSeries 114、Adelic 9 |
| C：整な形式は長い・A：短い形式（張る） | 42 |  | Adelic 277、GLn 100、General 63 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・ベッセルの系・・・A：短い形式（張る）・・・・・・A：短い形式（指数）・・ | 42 |  | Weil 207、Adelic 129、CM 105 |
| C：整な形式は長い・B：十分な形式・・・・A：短い形式（張る）・・A：短い形式（指数） | 40 |  | General 414、Adelic 221、DiscreteSeries 70 |
| C：整な形式は長い・B：十分な形式・ベッセルの系・・・・A：短い形式（張る）・・A：短い形式（指数） | 39 |  | General 69、DiscreteSeries 5、Adelic 3 |
| ・シーソー恒等式・B：十分な形式・A：短い形式（張る）・・A：短い形式（指数） | 39 |  | Adelic 98、Weil 67、GLn 49 |
| C：整な形式は長い・B：十分な形式・・・・・・・・ | 39 |  | General 326、Adelic 164 |
| C：整な形式は長い・B：十分な形式・・・・・A：短い形式（張る）・・・A：短い形式（指数）・ | 37 |  | General 228、Adelic 103、DiscreteSeries 33 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・・・A：短い形式（張る）・・・A：短い形式（指数）・ | 37 |  | Adelic 31、General 26 |
| C：整な形式は長い・B：十分な形式・・A：短い形式（張る）・・A：短い形式（指数） | 36 |  | Adelic 527、General 395、DiscreteSeries 61 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・ベッセルの系・・・A：短い形式（張る）・・・・・・・A：短い形式（指数）・・ | 36 |  | Adelic 96、General 34、ClassField 14 |
| C：整な形式は長い・B：十分な形式・・・・・・・・・ | 34 |  | General 292、Adelic 88、DiscreteSeries 1 |
| C：整な形式は長い・B：十分な形式・・・A：短い形式（張る）・・A：短い形式（指数） | 32 |  | General 245、Adelic 234、DiscreteSeries 34 |
| C：整な形式は長い・A：短い形式（張る）・A：短い形式（指数） | 31 |  | Adelic 267、Weil 31、General 30 |
| ・シーソー恒等式・B：十分な形式・A：短い形式（張る）・A：短い形式（指数） | 31 |  | Adelic 294、Weil 25、ClassField 19 |
| C：整な形式は長い・B：十分な形式・・・・・・・ | 27 |  | General 216、Adelic 101 |
| C：整な形式は長い・シーソー恒等式・B：十分な形式・・・A：短い形式（張る）・・A：短い形式（指数） | 26 |  | Adelic 101、General 19、Weil 18 |
| C：整な形式は長い・B：十分な形式・ベッセルの系・・・・A：短い形式（張る）・・・A：短い形式（指数）・・ | 25 |  | General 288、DiscreteSeries 45、Adelic 1 |
| C：整な形式は長い・B：十分な形式・・・・・・・ | 22 |  | General 151、Adelic 83、DiscreteSeries 1 |
| C：整な形式は長い・B：十分な形式・・・・・・A：短い形式（張る）・・・・・A：短い形式（指数）・・ | 21 |  | General 163、Adelic 116、DiscreteSeries 8 |
| C：整な形式は長い・B：十分な形式・・ベッセルの系・・・・・・A：短い形式（張る）・・・・・・・A：短い形式（指数）・・・ | 21 |  | General 123、DiscreteSeries 30、Adelic 1 |
| C：整な形式は長い・B：十分な形式・・ベッセルの系・・・・A：短い形式（張る）・・A：短い形式（指数） | 21 |  | General 160、DiscreteSeries 32、Adelic 2 |
| C：整な形式は長い・B：十分な形式・ベッセルの系・・・・A：短い形式（張る）・・・A：短い形式（指数） | 20 |  | General 253、DiscreteSeries 22、Adelic 1 |
| C：整な形式は長い・B：十分な形式・ベッセルの系・・・A：短い形式（張る）・・・A：短い形式（指数）・ | 19 |  | General 153、DiscreteSeries 11 |
| C：整な形式は長い・A：短い形式（指数） | 19 |  | Adelic 98、General 19、GLn 11 |
| C：整な形式は長い・B：十分な形式・・・・・A：短い形式（張る）・・A：短い形式（指数） | 19 |  | General 166、Adelic 108、DiscreteSeries 15 |
| ・B：十分な形式・A：短い形式（張る）・A：短い形式（指数） | 18 |  | Adelic 60、General 15、Weil 13 |
| C：整な形式は長い・B：十分な形式・・ | 17 |  | General 109、Adelic 67、DiscreteSeries 11 |
| C：整な形式は長い・B：十分な形式・・・・・・A：短い形式（張る）・・・A：短い形式（指数）・ | 15 |  | Adelic 66、General 56、DiscreteSeries 2 |
| （どの枝からも届かない：star_inequality が直接使う） | 15 |  | General 6、Adelic 1 |
| C：整な形式は長い・B：十分な形式・ | 15 |  | Adelic 124、Weil 5 |
| B：十分な形式・A：短い形式（張る）・A：短い形式（指数） | 14 |  | Adelic 148、General 14、GLn 10 |
| C：整な形式は長い・・B：十分な形式・・A：短い形式（張る）・A：短い形式（指数） | 14 |  | General 25、CM 10、Adelic 5 |
| C：整な形式は長い・B：十分な形式・・ベッセルの系・・・・・A：短い形式（張る）・・・A：短い形式（指数）・ | 13 |  | General 94、DiscreteSeries 29、Adelic 1 |
| C：整な形式は長い・B：十分な形式・ベッセルの系・・・A：短い形式（張る）・・・A：短い形式（指数） | 13 |  | General 157、DiscreteSeries 18、Adelic 1 |
| C：整な形式は長い・B：十分な形式・・・・・・・A：短い形式（張る）・・・・・・A：短い形式（指数）・・ | 13 |  | General 75、Adelic 45、DiscreteSeries 1 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・A：短い形式（張る）・A：短い形式（指数） | 13 |  | Adelic 78、Weil 53、General 16 |
| C：整な形式は長い・B：十分な形式・・・・A：短い形式（張る）・・・A：短い形式（指数）・ | 12 |  | General 108、Adelic 26、DiscreteSeries 24 |
| C：整な形式は長い・A：短い形式（張る）・ | 11 |  | Weil 64、Adelic 44、General 3 |
| C：整な形式は長い・B：十分な形式・・・・ | 11 |  | General 85、Adelic 75 |
| C：整な形式は長い | 10 |  | Adelic 26、GLn 4、General 2 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・・・・A：短い形式（張る）・・・A：短い形式（指数）・ | 10 |  | General 12、Adelic 2、ClassField 2 |
| C：整な形式は長い・B：十分な形式・ベッセルの系・・・・・A：短い形式（張る）・・A：短い形式（指数） | 10 |  | DiscreteSeries 9、General 6 |
| C：整な形式は長い・B：十分な形式・・・・A：短い形式（張る）・・・A：短い形式（指数） | 10 |  | General 87、Adelic 67、DiscreteSeries 9 |
| C：整な形式は長い・B：十分な形式・・・・・A：短い形式（張る）・・A：短い形式（指数） | 10 |  | General 85、Adelic 63、DiscreteSeries 1 |
| B：十分な形式・A：短い形式（指数） | 9 |  | Adelic 142、Shimura 19、GLn 18 |
| C：整な形式は長い・B：十分な形式 | 9 |  | Adelic 20、DiscreteSeries 10、Shimura 6 |
| ・B：十分な形式・A：短い形式（張る）・・A：短い形式（指数） | 9 |  | Adelic 29、Weil 21、General 13 |
| C：整な形式は長い・シーソー恒等式・B：十分な形式・・A：短い形式（張る）・・A：短い形式（指数） | 9 |  | Adelic 113、Weil 24、General 18 |
| C：整な形式は長い・B：十分な形式・・ | 9 |  | Adelic 106、General 96、DiscreteSeries 6 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・ベッセルの系・・・A：短い形式（張る）・・・・・・A：短い形式（指数）・ | 9 |  | Weil 28、Adelic 21、CM 17 |
| C：整な形式は長い・B：十分な形式・・・・・・・A：短い形式（張る）・・・・・・・A：短い形式（指数）・・ | 9 |  | General 51、Adelic 14 |
| C：整な形式は長い・B：十分な形式・ベッセルの系・・・A：短い形式（張る）・・A：短い形式（指数）・ | 9 |  | General 115、DiscreteSeries 23 |
| C：整な形式は長い・シーソー恒等式・B：十分な形式・・・A：短い形式（張る）・・・A：短い形式（指数）・ | 8 |  | Adelic 13、General 6 |
| C：整な形式は長い・B：十分な形式・・・・・・・A：短い形式（張る）・・・・A：短い形式（指数）・・ | 8 |  | General 63、Adelic 44、DiscreteSeries 3 |
| C：整な形式は長い・B：十分な形式・・・・・・・A：短い形式（張る）・・・・・A：短い形式（指数）・・ | 8 |  | General 44、Adelic 29、DiscreteSeries 1 |
| C：整な形式は長い・B：十分な形式・A：短い形式（張る）・・A：短い形式（指数）・ | 8 |  | Adelic 27、LocalGL 4 |
| C：整な形式は長い・B：十分な形式・・・・・・A：短い形式（張る）・・・・A：短い形式（指数）・ | 8 |  | Adelic 63、General 8 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・・・A：短い形式（張る）・・A：短い形式（指数） | 7 |  | Adelic 15 |
| C：整な形式は長い・・B：十分な形式・A：短い形式（張る）・・・・A：短い形式（指数） | 7 |  | Adelic 13、General 6、CM 2 |
| C：整な形式は長い・・B：十分な形式・A：短い形式（張る）・・A：短い形式（指数） | 6 |  | Adelic 22、Weil 18、General 16 |
| C：整な形式は長い・シーソー恒等式・B：十分な形式・A：短い形式（張る）・・A：短い形式（指数）・ | 6 |  | Adelic 33、General 15、CM 7 |
| C：整な形式は長い・シーソー恒等式・B：十分な形式・・・A：短い形式（張る）・・A：短い形式（指数）・ | 6 |  | Adelic 20、DiscreteSeries 4、General 3 |
| C：整な形式は長い・B：十分な形式・ベッセルの系・・・・A：短い形式（張る）・・・・A：短い形式（指数）・・・ | 6 |  | General 80、DiscreteSeries 6 |
| C：整な形式は長い・B：十分な形式・・・・・ | 6 |  | Adelic 29、General 21 |
| A：短い形式（張る） | 6 |  | General 3 |
| C：整な形式は長い・B：十分な形式・A：短い形式（張る）・・A：短い形式（指数） | 6 |  | Adelic 85、General 16、GLn 4 |
| C：整な形式は長い・B：十分な形式・・・ | 5 |  | General 61、Adelic 19、SiegelWeil 16 |
| C：整な形式は長い・A：短い形式（張る）・・ | 5 |  | Weil 21、Adelic 12、General 3 |
| C：整な形式は長い・・B：十分な形式・ベッセルの系・・・A：短い形式（張る）・・A：短い形式（指数） | 5 |  |  |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・・・・A：短い形式（張る）・・・・A：短い形式（指数）・・ | 5 |  | Adelic 10 |
| C：整な形式は長い・B：十分な形式・・・ | 5 |  | General 30、Adelic 25 |
| C：整な形式は長い・B：十分な形式・・・・・・・A：短い形式（張る）・・・・・・A：短い形式（指数）・・ | 5 |  | Adelic 10、General 6 |
| C：整な形式は長い・B：十分な形式・・・・・・A：短い形式（張る）・・A：短い形式（指数） | 5 |  | General 29、Adelic 23、DiscreteSeries 5 |
| C：整な形式は長い・・B：十分な形式・・A：短い形式（張る）・・・A：短い形式（指数） | 4 |  | Adelic 8、General 4、CM 4 |
| C：整な形式は長い・B：十分な形式・・・・・・・A：短い形式（張る）・・・・・A：短い形式（指数）・・・ | 4 |  | General 15、Adelic 4 |
| C：整な形式は長い・・B：十分な形式・・・A：短い形式（張る）・・A：短い形式（指数） | 4 |  | Adelic 33、General 4、Shimura 2 |
| C：整な形式は長い・B：十分な形式・ベッセルの系・・・・A：短い形式（張る）・・・A：短い形式（指数）・ | 4 |  | General 52、DiscreteSeries 6 |
| C：整な形式は長い・B：十分な形式・・・・・A：短い形式（張る）・・・A：短い形式（指数）・ | 3 |  | General 24、Adelic 16 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・A：短い形式（張る）・・・・A：短い形式（指数）・ | 3 |  | General 1、Weil 1、Adelic 1 |
| C：整な形式は長い・B：十分な形式・・・・・・A：短い形式（張る）・・・・A：短い形式（指数）・・ | 3 |  | General 33、Adelic 24 |
| A：短い形式（張る）・A：短い形式（指数） | 3 |  | Adelic 44、General 7、GLn 3 |
| C：整な形式は長い・シーソー恒等式・B：十分な形式・ベッセルの系・・・A：短い形式（張る）・・A：短い形式（指数）・ | 3 |  | General 4 |
| C：整な形式は長い・B：十分な形式・・・・・・A：短い形式（張る）・・・A：短い形式（指数）・ | 3 |  | General 33、Adelic 18、DiscreteSeries 2 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・A：短い形式（張る）・・・A：短い形式（指数） | 3 |  | Adelic 4 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・・・A：短い形式（張る）・・A：短い形式（指数）・ | 3 |  | Adelic 2 |
| C：整な形式は長い・B：十分な形式・・ベッセルの系・・・・・A：短い形式（張る）・・A：短い形式（指数） | 3 |  | General 27、DiscreteSeries 7 |
| C：整な形式は長い・B：十分な形式・・・・・A：短い形式（張る）・・A：短い形式（指数） | 2 |  | Adelic 4、General 2 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・・・・A：短い形式（張る）・・・・・・・A：短い形式（指数）・・ | 2 |  | Adelic 2 |
| C：整な形式は長い・・B：十分な形式・A：短い形式（張る）・・・A：短い形式（指数） | 2 |  | Adelic 9、Weil 5、General 1 |
| C：整な形式は長い・B：十分な形式・・・・・・A：短い形式（張る）・・・・A：短い形式（指数）・ | 2 |  | Adelic 17、General 16 |
| C：整な形式は長い・・B：十分な形式・・・A：短い形式（張る）・・・A：短い形式（指数） | 2 |  | Adelic 1 |
| C：整な形式は長い・・B：十分な形式・A：短い形式（張る）・・A：短い形式（指数） | 2 |  | Adelic 12、Weil 4、General 3 |
| C：整な形式は長い・B：十分な形式・・・・・・A：短い形式（張る）・・・・A：短い形式（指数）・ | 2 |  | Adelic 11、General 2 |
| C：整な形式は長い・B：十分な形式・・・・・・A：短い形式（張る）・・・・・A：短い形式（指数）・・・ | 2 |  | General 18、Adelic 8 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・・・A：短い形式（張る）・・・・・・A：短い形式（指数） | 2 |  | Adelic 3 |
| C：整な形式は長い・B：十分な形式・・・・・・A：短い形式（張る）・・・・A：短い形式（指数）・ | 2 |  | General 11、Adelic 8 |
| C：整な形式は長い・・B：十分な形式・A：短い形式（張る）・・・・・A：短い形式（指数） | 2 |  | General 18、Shimura 2、Adelic 2 |
| C：整な形式は長い・シーソー恒等式・B：十分な形式・・A：短い形式（張る）・・A：短い形式（指数）・ | 2 |  | Adelic 30、DiscreteSeries 2 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・・A：短い形式（張る）・・A：短い形式（指数） | 2 |  | Adelic 32、Weil 2、General 2 |
| C：整な形式は長い・B：十分な形式・・・・・・・A：短い形式（張る）・・・・・A：短い形式（指数）・・ | 2 |  | Adelic 6、General 2 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・A：短い形式（張る）・・・・A：短い形式（指数） | 2 |  | Adelic 8、Weil 8、General 4 |
| C：整な形式は長い・B：十分な形式・ベッセルの系・・・・A：短い形式（張る）・・・・A：短い形式（指数）・・ | 2 |  | General 26 |
| C：整な形式は長い・B：十分な形式・・・・・A：短い形式（張る）・・・A：短い形式（指数） | 2 |  | General 5、Adelic 3 |
| C：整な形式は長い・シーソー恒等式・B：十分な形式・・・・・A：短い形式（張る）・・A：短い形式（指数） | 2 |  | Adelic 14、General 13 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・・A：短い形式（張る）・・・A：短い形式（指数） | 2 |  | Adelic 14、General 1、GLn 1 |
| C：整な形式は長い・B：十分な形式・・・・・ | 2 |  | General 15、Adelic 12 |
| C：整な形式は長い・B：十分な形式・・・・・・・A：短い形式（張る）・・・・・・・A：短い形式（指数）・・・ | 2 |  | Adelic 21、General 9 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・A：短い形式（張る）・・・・・A：短い形式（指数） | 2 |  | Weil 8、Adelic 5、General 2 |
| C：整な形式は長い・B：十分な形式・ベッセルの系・・・・A：短い形式（張る）・・A：短い形式（指数） | 2 |  | DiscreteSeries 3 |
| B：十分な形式・A：短い形式（張る） | 1 |  |  |
| C：整な形式は長い・・B：十分な形式・A：短い形式（張る）・・・・A：短い形式（指数） | 1 |  | Weil 16、Adelic 15、General 1 |
| C：整な形式は長い・B：十分な形式・・・・・・A：短い形式（張る）・・・・A：短い形式（指数）・・ | 1 |  | Adelic 4、General 1 |
| C：整な形式は長い・B：十分な形式・・・・ | 1 |  | General 2、Adelic 2 |
| C：整な形式は長い・B：十分な形式・・・・・・・A：短い形式（張る）・・・・・・A：短い形式（指数）・・ | 1 |  | General 11、Adelic 1 |
| C：整な形式は長い・B：十分な形式・・・・・・・A：短い形式（張る）・・・・A：短い形式（指数）・ | 1 |  | Adelic 2、General 1 |
| C：整な形式は長い・B：十分な形式・A：短い形式（張る）・A：短い形式（指数） | 1 |  |  |
| C：整な形式は長い・B：十分な形式・ベッセルの系・・・A：短い形式（張る）・・A：短い形式（指数）・ | 1 |  |  |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・・・・A：短い形式（張る）・・・・・・A：短い形式（指数）・ | 1 |  |  |
| C：整な形式は長い・B：十分な形式・A：短い形式（張る）・A：短い形式（指数）・ | 1 |  | Adelic 3、LocalGL 1、General 1 |
| C：整な形式は長い・・B：十分な形式・A：短い形式（張る）・・A：短い形式（指数） | 1 |  |  |
| C：整な形式は長い・・B：十分な形式・ベッセルの系・・・A：短い形式（張る）・・・A：短い形式（指数） | 1 |  |  |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・A：短い形式（張る）・・・A：短い形式（指数） | 1 |  | General 2 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・・・・A：短い形式（張る）・・・・・・A：短い形式（指数） | 1 |  |  |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・ベッセルの系・・・A：短い形式（張る）・・A：短い形式（指数） | 1 |  |  |
| C：整な形式は長い・B：十分な形式・・・・・・・A：短い形式（張る）・・・・・A：短い形式（指数）・・ | 1 |  | Adelic 10、General 1 |
| C：整な形式は長い・B：十分な形式・・・A：短い形式（張る）・・・A：短い形式（指数） | 1 |  | General 10、Adelic 8 |
| C：整な形式は長い・B：十分な形式・・・・A：短い形式（張る）・・・A：短い形式（指数） | 1 |  | Adelic 4、General 1 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・ベッセルの系・・・A：短い形式（張る）・・・・A：短い形式（指数）・ | 1 |  | General 2、Shimura 2 |
| C：整な形式は長い・・B：十分な形式・A：短い形式（張る）・A：短い形式（指数）・ | 1 |  |  |
| C：整な形式は長い・B：十分な形式・・・・ | 1 |  | Adelic 4、General 4 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・A：短い形式（張る）・・・A：短い形式（指数）・ | 1 |  | Adelic 2、General 1、Weil 1 |
| C：整な形式は長い・B：十分な形式・・・・・ | 1 |  | General 3、Adelic 1 |
| C：整な形式は長い・・シーソー恒等式・B：十分な形式・ベッセルの系・・・・A：短い形式（張る）・・・・・・A：短い形式（指数）・・ | 1 |  | CM 4、General 1 |
| C：整な形式は長い・B：十分な形式・・・・A：短い形式（張る）・・・A：短い形式（指数） | 1 |  | Adelic 3、General 2 |

## 4. 枝と共有の部分の間の辺

支配木の性質から、外から枝の中へ入る辺は、枝の頂点へのものしか無い。枝から共有の部分へ出る辺の本数：

| 枝 | 共有の部分への辺 | 他の枝の頂点への辺 |
|---|---:|---:|
| C：整な形式は長い | 23314 | 9 |
|  | 4608 | 4 |
| シーソー恒等式 | 3176 | 0 |
| B：十分な形式 | 3195 | 9 |
|  | 1485 | 2 |
| ベッセルの系 | 1065 | 4 |
|  | 1238 | 0 |
|  | 147 | 0 |
|  | 103 | 0 |
|  | 794 | 2 |
|  | 664 | 3 |
|  | 19 | 0 |
|  | 1215 | 1 |
|  | 538 | 2 |
|  | 402 | 0 |
| A：短い形式（張る） | 1035 | 1 |
|  | 630 | 2 |
|  | 224 | 0 |
|  | 250 | 2 |
|  | 232 | 1 |
|  | 257 | 0 |
|  | 223 | 0 |
|  | 171 | 1 |
|  | 57 | 0 |
|  | 40 | 1 |
|  | 250 | 1 |
|  | 381 | 0 |
|  | 42 | 0 |
| A：短い形式（指数） | 396 | 3 |
|  | 126 | 0 |
|  | 181 | 1 |
|  | 87 | 0 |
|  | 101 | 0 |
|  | 171 | 2 |
|  | 139 | 0 |
|  | 215 | 0 |
|  | 128 | 0 |

## 5. 枝の頂点どうしの関係

`New.star_inequality` が直接使う枝：C：整な形式は長い（`New.Data.integral_forms_long`）、B：十分な形式（`New.Data.enough_forms`）、A：短い形式（張る）（`New.Data.span_short_integralRamified_eq_top`）、A：短い形式（指数）（`New.Data.indexLe_normalizedPoincare`）。
ほかの枝は、二つ以上の枝から使われるので、支配木では `star_inequality` の直下に出る（道具の枝）。

| 枝の頂点 | この頂点を直接使う宣言 | その枝から届く他の枝の頂点（推移的に簡約） |
|---|---|---|
| C：整な形式は長い | `New.star_inequality` | 、、、、 |
|  | `New.Data.divisibilityError`、`New.Data.divisibilityError_eq_zero`、`New.Data.divisibilityError_nonneg`、`New.Data.exists_colengthDvd_gaugeLe_divisibilityError`、`New.Data.sum_divisibilityError_mul_log_le` | 、、 |
| シーソー恒等式 | `New.Data.exists_lowerChain_poincare_eq`、`New.Data.seesawConst` |  |
| B：十分な形式 | `New.star_inequality` | 、、シーソー恒等式、 |
|  | `New.Filling.enorm_amplitudeSum_sq_le`、`New.Filling.linkSecondMoment_le_of_le_meetNorm` | 、 |
| ベッセルの系 | `New.Data.exists_poincareAt_eq_poincareMap_comp`、`New.Data.filling`、`New.Data.filling_fits`、`New.Data.isDiscreteSeriesBessel_filling_besselSystem` | 、、、 |
|  | `New.Filling.sum_termSize_mul_inSameLinkClass_le`、`New.Filling.sum_termSize_mul_not_inSameLinkClass_le` |  |
|  | `New.DiscreteSeries.IsSteep.exists_stationary_point`、`New.DiscreteSeries.IsSteep.exists_volume_le_mul_norm_integral_dsCoeff` |  |
|  | `New.Data.exists_hasNormalForm_resolutionForms`、`New.Parameters.exists_hasNormalForm_jetSeries` |  |
|  | `New.Data.besselForm`、`New.Data.besselPoint`、`New.Data.poincare_eq_poincareMap_comp` | 、 |
|  | `New.Filling.isLatticeOfRank_and_pairDiscriminant_le`、`New.Filling.torsionIndex_mul_discriminant_commonPart_le` | 、 |
|  | `New.DiscreteSeries.IsSteep.exists_isStationary_conjTranspose_mul_mul_eq_one`、`New.DiscreteSeries.IsSteep.exists_stationary_point` |  |
|  | `New.Data.besselForm`、`New.Data.besselPoint`、`New.Data.exists_poincareAt_eq_poincareMap_comp`、`New.Data.hasAmplitudeBlocks_scaledPoincare`、`New.Data.isNearIsometry_e₀_comp_scaledPoincare`、`New.Data.poincare_eq_poincareMap_comp` ほか | ベッセルの系、 |
|  | `New.Filling.secondMoment_compl_besselS_le`、`New.Filling.secondMoment_fixer_isOpenElement_le`、`New.Filling.secondMoment_fixer_univ_le` | 、 |
|  | `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le`、`New.Floors.IsCutBessel.formConst_mul_lintegral_le` | 、 |
| A：短い形式（張る） | `New.star_inequality` | 、シーソー恒等式、、 |
|  | `New.Data.finrank_targetForms_ne_zero`、`New.Data.isSpread_goodPoincare` | 、、、 |
|  | `New.Filling.integral_classCutoff_eq_unipotentCovolume`、`New.Filling.lintegral_classCutoff_mul_prod` |  |
|  | `New.Filling.IsNearPairOverAgreeingBlock.pairDiscriminant_sq_le`、`New.Filling.sum_termSize_mul_inSameLinkClass_le` |  |
|  | `New.Parameters.exists_hasNormalForm_jetSeries`、`New.Parameters.norm_jet_jetSeries_le_one` |  |
|  | `New.Filling.exists_hasLevelLifts_linkDiscSq_le`、`New.Filling.isotropicRowsIndex_mul_torsionIndex_ne_zero` |  |
|  | `New.Data.exists_short_isTightFrame_coprime`、`New.Parameters.exists_coprime_isTightFrame_sq` |  |
|  | `New.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`、`New.Rows.norm_modKernelScale_mul_modKernelStdSpace_le` |  |
|  | `New.Filling.IsFillingData.exists_intermediateGroup_places`、`New.Filling.sum_norm_reducedCharMean_sq_le`、`New.Filling.sum_norm_sum_cosetAmplitude_sq_le` |  |
|  | `New.Parameters.norm_jet_jetSeries_le_pow`、`New.Rows.norm_modKernelScale_mul_modKernelStdSpace_le_one` |  |
|  | `New.Floors.IntegralPlace.IsLargeLatticeData.enorm_floorForm_le`、`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_formMajorant_ne_top`、`New.Floors.IntegralPlace.IsLargeLatticeData.setLIntegral_compl_congruenceSubgroup_le_pow` |  |
|  | `New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark`、`New.Data.exists_colengthDvd_gaugeLe_compositeLift`、`New.Data.weylNormSq_compositeLift_le` |  |
|  | `New.Data.mainSecondMoment_div_identitySecondMoment_mem_Icc`、`New.Filling.card_reducedImage_besselS` |  |
| A：短い形式（指数） | `New.star_inequality` | 、シーソー恒等式、 |
|  | `New.Floors.Gauge.lintegral_indicator_le_of_section`、`New.Floors.Gauge.sq_lintegral_le_mul_lintegral`、`New.Floors.Gauge.sq_lintegral_mul_comp_weylElem_inv_le_of_section` |  |
|  | `New.Filling.isLatticeOfRank_pairLattice`、`New.Filling.pairDiscriminant_sq_le` |  |
|  | `New.Filling.HasCellRank.finrank_link_inf_eq_add_two`、`New.Filling.HasCellRank.finrank_link_inf_le`、`New.Filling.le_finrank_commonLink_add`、`New.Filling.termDisc_eq_zero_iff_of_link_eq` |  |
|  | `New.Filling.enorm_amplitudeSum_le_orbitBound_top`、`New.Filling.lintegral_boxCutoff_le_of_average`、`New.Filling.measurable_classCutoff`、`New.Filling.mem_frameBox_of_classCutoff_ne_zero`、`New.Filling.tsum_classCutoff_eq_one` |  |
|  | `New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_formIntegrandL1Norm_sq_le`、`New.Floors.IsCutBessel.norm_floorForm_heads_le` |  |
|  | `New.LValueData.map_trivialLift`、`New.Parameters.norm_jet_translate_le` |  |
|  | `New.Data.charpoly_heckeOnGood_eq`、`New.Data.finrank_goodForms_inf_eigenPart_eq`、`New.Data.targetDim_eq_finrank_goodForms_spaceW` |  |
|  | `New.Floors.Gauge.formMajorant_sq_le_of_hasDeepVector`、`New.Floors.Gauge.formMajorant_zero_sq_le_of_hasDeepVector` |  |

## 6. 大きい枝の中（支配木で二段下まで）

各行は、その枝の中で支配する宣言が 10 以上のもの。数は支配する New の宣言の数（自身を含む）。主張は docstring の先頭。

### C：整な形式は長い：`New.Data.integral_forms_long`（3883）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div` | 2761 | Determinant.Twist.LongForms | **Single lifts at good twists.** There is a family of `m`-fold twists `ξ_ι = θ ι`, one for each prime `l` and `ι : ℂ ≃ ℚ̄_l`, with small ratios such that for `1 ≤ j ≤ m` the family `Z_j(1) / Z_j(ξ_ι ^ j)` has height at m… |
| 2 | `New.exists_isRegularFamily` | 1693 | Congruences.FitTwistsExist | **Twists with few congruences.** All data `D` have a regular family of `m`-fold twists `θ κ`, one for each pair `κ` of a prime `ℓ` and an isomorphism `ℂ ≃ ℚ̄_ℓ`. The modulus of `θ κ` is prime to `ℓ`. |
| 2 | `New.Data.heightLe_liftDeterminant_ratio` | 829 | OneLift.LiftVolumeHeight | The cost of one lift: for a family of twists `ξ_ι = θ ι` as in `IsRegularFamily`, the ratio `Z_j (1) / Z_j (ξ_ι ^ j)` has height at most `d k (log b · denominatorBudget - directionAmount)`. Here `d = D.targetDim` is the … |
| 2 | `New.Rows.exists_mul_stdClassSum_eq_integral_modKernel` | 19 | Determinant.Exchange.ExplicitMatching | Index types stand for their cardinalities. Let `W` of rank `n` and `V'` of rank `b` both have `l` negative signs, let `I_a` be the positive definite standard space, and let `n = b + a` (by `σ`), `a = b + 2 d` and `2 l + … |
| 2 | `New.LValueData.inner_trivialLift_self_eq_L` | 16 | OneLift.HeckeValues.CharacterLiftNorm | The squared norm of the lift `X.trivialLift`. Here `X` consists of chosen and twist places, row lengths, and a character `μ = X.u1Char` of `U(1)(𝔸)` of weight `-(X.rowLength τ + k)` at each infinite place `τ`, whose tame… |
| 2 | `New.Rows.exists_ne_zero_isModKernelScale` | 12 | UpperBound.Kernels.DefiniteKernelSize | Integrality and size of the theta kernels `modKernelStdSpace` of the standard definite spaces `I_L`, `I_N` over the field `D.E` of the data `D`, built from a function `Ψ` on matrices modulo `𝔪` and a polynomial `Q` homog… |
| 1 | `New.Data.exists_span_isAuxiliaryForm_eq_top` | 452 | Determinant.Twist.LongForms | **Auxiliary forms.** There are an integer `e` and numbers `γ ϑ ≠ 0`, for the `m`-fold twists `ϑ`, such that `γ 1 = 1`, the absolute value of `γ ϑ` is the norm `ϑ.normQ` of the modulus of `ϑ` to the power `e / 2` times th… |
| 2 | `New.Data.exists_span_short_lifts_eq_top` | 451 | Determinant.AuxiliaryForms.SpanningForms | The space of forms on `Y₀` of principal level at the chosen places is spanned by auxiliary forms with integral and small lifts. There are constants `c ϑ`, whose modulus is, up to a constant and a fixed power of the norm … |
| 1 | `New.Exchange.exchange_identity` | 210 | Determinant.Exchange.TheoremForPartners | Let `W`, `V`, `V'` have ranks `｜n｜ = ｜b｜ + ｜a｜` (split by `σ`), `｜a｜ = ｜b｜ + 2e`, `｜b｜`. Let `W` have as many negative signs `q` as `V` and `V'` together, with `2q + 2 ≤ ｜n｜ ≤ 2 μ + 2q`, and let `v` be a real Schwartz ve… |
| 2 | `New.Exchange.exchange_theorem` | 209 | Determinant.Exchange.TheoremForPartners | Let `W`, `V`, `V'` have ranks `｜n｜ = ｜b｜ + ｜a｜` (split by `σ`), `｜a｜ = ｜b｜ + 2e` and `｜b｜`. Let `W` have as many negative signs `q` as `V` and `V'` together, with `2q + 2 ≤ ｜n｜`. Let the weights satisfy `｜n｜ ≤ 2 μ + 2q`,… |
| 1 | `New.Data.heightLe_chainDeterminant_one_div` | 72 | Determinant.Twist.LongForms | **The inverse ratio.** Let the family of `m`-fold twists `ξ_ι = θ ι`, one for each `ι : ℂ ≃ ℚ̄_l`, have small ratios, and suppose that for `1 ≤ j ≤ m` the family `D.liftDeterminant 1 j / D.liftDeterminant ξ_ι j` of quoti… |
| 2 | `New.Data.exists_chainDeterminant_one_div_eq` | 66 | Determinant.Twist.LongForms | The inverted factorisation of the Gram determinant `D.chainDeterminant ϑ` of the lift `D.Θ ϑ`: for an integer `e` independent of the `m`-fold twist `ϑ`, the quotient `D.chainDeterminant 1 / D.chainDeterminant ϑ` is the p… |
| 1 | `New.Data.exists_isTriangle` | 60 | Determinant.Chain.ChainNorms | There are linear maps `d`, the descents, from `(i, n + 1)` to `(i + 1, n)` with the following properties. With the theta lifts `triangleLift` from `(i, n)` to `(i, n + 1)`, the group orders `triangleGLCard` as weights an… |
| 2 | `New.Data.exists_triangleTransposedLift_adjoint_comm` | 25 | Determinant.Chain.ChainNorms | The second commutation relation in adjoint form, in the triangle `z = false` (the twisted one), for `i + n + 1 < D.m`, the number of lifts of the data `D`. The transposed lifts `triangleTransposedLift` go from `(i, j + 1… |
| 1 | `New.Exchange.one_square_identity_of_isEdgeFamily` | 39 | Determinant.Exchange.OneSquare | The case of `New.Exchange.equivariant_and_exists_sum_eq_of_areMatched` in which the characters of `[U(1)]` come from two families `a`, `b` indexed by finite types: `a` on the pairs `(U₁, A)` and `(A', U₂)`, `b` on `(U₂, … |
| 2 | `New.Exchange.equivariant_and_exists_sum_eq_of_areMatched` | 36 | Determinant.Exchange.OneSquare | One square: two ways to lift forms from `U₁` to `U₂`, through `A` or through `A'`, transform by the same character and agree on matched functions up to a constant. Let `E` be a CM field with Weil data, which fix a splitt… |
| 1 | `New.TwistedLattice.covolume_add_index_nonneg` | 18 | Reduction.Lattices.TwistedLattice | **A twist for each prime.** Let `L` be a twisted lattice on `V` with maps `Θ_ξ = L.lift ξ`, all injective. Let `y_1, …, y_n, z_1, …, z_n'` be a basis of `V`, and let `ξ_ι = θ ι` be allowed at the prime of `ι`. Suppose th… |
| 1 | `New.Data.exists_hasSum_inner_triangleFirstLift` | 15 | Determinant.Chain.TriangleLifts | Injectivity and inner product formula for `a = triangleFirstLift z ϑ i`, which copies a form from the corner `(0, 0)` of the triangle `z` to `(i, 0)` and lifts it to `(i, 1)`. Here `i < D.m`, the number of lifts of the d… |
| 1 | `New.Data.fitsParams_descentPair` | 11 | UpperBound.Objects.Rows | The doubled parameter 2ς = `D.paramW` on W_j fits the j-th descent pair (W_j, V_j), that is: * it corresponds to the doubled parameter `paramV` on V_j; * at every infinite place, `numbering c` is the position, counted fr… |
| 2 | `New.Data.paramsCorrespond_descentPair` | 10 | UpperBound.Objects.Rows | Let `ϑ` be a tame character and 1 ≤ j ≤ m. The doubled parameter 2ς = `D.paramW` on W_j (signs `D.signsW j`) and the doubled parameter `paramV` of the j-th descent pair `D.descentPair ϑ j` on V_j (all signs +) correspond… |

頂点の直下のうち、支配する宣言が 10 未満のもの：209 個（計 244 宣言）。

### ：`New.Data.exists_err_gaugeLe_compositeLift`（924）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.Data.exists_colengthDvd_gaugeLe_compositeLift` | 917 | UpperBound.Divisibility.LocalDivisibility | The divisibility at one prime. There are a natural number `l ≤ allowedLoss p * dim`, where `dim` is the dimension of the space of source forms, and a module `S` of source forms whose integral members have index dividing … |
| 2 | `New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow` | 554 | UpperBound.Divisibility.LocalDivisibility | **Colength.** Let `Λ` be a marked set of primes above the exceptional non-split prime `p < x₁`, `Y` the product over `l ∈ Λ` of the Hecke operators at `l` scaled by `p ^ heckeScalingExponent l`, and `M` the module of int… |
| 2 | `New.Data.gaugeLe_compositeLift_at_N` | 76 | UpperBound.Divisibility.ValuationAtLevel | **The prime `N`, valuation.** Let `m` be the number of lifts, `f` the number of infinite places of `E`, `b` the weight and `M` the principal level of the data `D`. Let `ϑ` be a twist, a character of `U(1)` of weight `0` … |
| 2 | `New.Parameters.norm_jet_minorProd_le_of_charges` | 60 | Derivatives.Divisibility.Count | **The count with charges.** Here `P` fixes the prime `d` of `K = ℚ(√-d)`, `P.Φ s` is the set of infinite places of the field of level `s`, the instance `PadicPlace p` is an embedding of `ℂ` into `ℂ_[p]`, and `κ τ h` is t… |
| 2 | `New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark` | 50 | UpperBound.Divisibility.LocalDivisibility | Let `Ψ` be a chain datum for the twist `ϑ`, with `p` prime to the norm of the level of `ϑ`. Let `Λ` be a full mark: a set of primes above the exceptional non-split prime `p < x₁`, disjoint from its conjugate and induced … |
| 2 | `New.Data.exists_colengthDvd_upIntegralForms_pow` | 19 | UpperBound.Divisibility.ColengthAtLevel | **The prime `N`, colength.** Let `𝒜_ι` be the module of source forms with `N`-integral values for the standard lattice, and `𝒜' = D.upIntegralForms` the module of forms `φ` on `X_0` such that `Up ^ (m / 2) φ` is a source… |
| 2 | `New.Data.le_divisibilityBound` | 19 | UpperBound.Divisibility.JetExponent | **Only collisions lose.** Let the prime `p` be below the cut-off `x₁` and non-split in `K = ℚ(√-d)`, let `j < m`, the number of lifts, and let `S` be any set of infinite places of `E`. The bound `divisibilityBound p j S`… |

頂点の直下のうち、支配する宣言が 10 未満のもの：5 個（計 6 宣言）。

### シーソー恒等式：`New.Data.seesaw_identity`（418）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.Data.exists_isAdmissibleCombination_seesawDatum` | 194 | UpperBound.Seesaw.SeesawIdentity | The tensor `φ_ξ = seesawDatum ϑ` of data for the upper chain is a combination of translated vacuum data, with bounds. There is one number `C` as follows for every tame character `ϑ`. Let `ϑ.Q` be its modulus, a finite se… |
| 2 | `New.Data.exists_isAdmissibleCombination_gluedVacuum` | 185 | UpperBound.Seesaw.GoodDatum | The chain of spaces `Y j = D.spaceY j` ends at `j = D.m = 2 D.ϱ + 2`. There is a constant `C` with the following property. Let `ϑ` be a tame character of `U(1)(𝔸)`, with tame part supported on the finite set of places `ϑ… |
| 1 | `New.Data.exists_lowerChainUpTo_poincareAt_eq` | 127 | UpperBound.Seesaw.SeesawIdentity | Fix an archimedean point `g` of `U(Y_0)` and a linear form `t`, and let `m = 2 ϱ + 2`. There is a number `c₀` such that, for every tame character `ϑ` and every ramified source form `φ` on `X_0`, the `m` lifts along `Y_0,… |
| 2 | `New.Data.exists_integral_mul_lowerChainUpTo_eq_cutSum` | 96 | UpperBound.Seesaw.SeesawIdentity | The outer integrals of the seesaw, one at a time. Let `t` be a linear form on the values of forms on `X_0`, `g` an archimedean point of `U(Y_0)`, `k ≤ 2 ϱ + 1`, `Y` a grading of `Y_{k+1}` with a string of `s = 2 ϱ + 1 - … |
| 2 | `New.Data.exists_unfoldStage_eq_algFormCoeff_of_sourceFn` | 17 | UpperBound.Seesaw.UnfoldingStages | A double unfolding step. Let `R` be data for the two lifts `Y_{2i} → Y_{2i+1} → Y_{2i+2}`, the last space with a grading `Y` of definite part `X`. Suppose that `D.doubleLiftEvalY i`, the linear map that turns finite data… |
| 1 | `New.Data.isInvariant_seesawDatum` | 11 | UpperBound.Seesaw.SeesawIdentity | The tensor `φ_ξ = seesawDatum ϑ` of finite data for the chain of lifts `X_0 → ⋯ → X_m`, where `ϑ` is a tame character and `m = 2 ϱ + 2`, is jointly invariant for `ϑ` (`IsInvariant`): it is fixed by every tuple `b` with `… |
| 2 | `New.Data.cutSum_comp_smul` | 10 | UpperBound.Seesaw.Cut | Let `S` be a function on tuples of classes modulo the levels `levelY ϑ i` with values in a complex vector space `M`. The sum `cutSum` of `S` over `Ω_0 × ⋯ × Ω_{k-1}`, `Ω_i = cutPoints ϑ i`, weighted by the inverses of th… |

頂点の直下のうち、支配する宣言が 10 未満のもの：69 個（計 85 宣言）。

### B：十分な形式：`New.Data.enough_forms`（403）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.Data.exists_le_finrank_iSup_range_normalizedPoincare` | 401 | Reduction.ShortAndEnough | There is a set `t` of elements of the finite group `D.chosenGL = ∏ GL_r(𝔽_w)` (product over the chosen places `w` above the two level primes) with `#t · dim src ≤ 5 d_T log (1 + 2 b²)` such that the spaces `s 𝔭 src`, `s … |
| 2 | `New.Data.isSpread_goodPoincare` | 392 | Spanning.SecondMoment.SpanningTheorem | **One translate.** For `s` in the finite group `Ḡ = D.chosenGL`, the map `D.goodPoincare s` is `#Ḡ · e₀ s Π`: the unscaled Poincaré map `Π = D.poincare` from the source forms `D.SourceForm` to the forms on `Y₀`, then the… |

頂点の直下のうち、支配する宣言が 10 未満のもの：1 個（計 1 宣言）。

### ：`New.Filling.enorm_amplitudeSum_mul_le`（339）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.Filling.enorm_amplitudeSum_le_tsum_termSize` | 338 | Spanning.RemainingTerms.Size | **Size.** Let `S` be admissible filling data of shape `𝔰` over a CM field `E` with a primitive root of unity of order 5040. The set `Γ* = S.remainingTerms` consists of the rational `γ` with `𝗀(γ) = S.termDisc γ ≠ 0`, and… |
| 2 | `New.Filling.enorm_amplitudeSum_le_orbitBound` | 335 | Spanning.RemainingTerms.Size | Write `D_l(γ)` for the leading minors of the matrix of products of the frame with its image under `γ`, `𝗀 = ｜D_{ϱ+1}｜² - N² ｜D_ϱ｜²`, and `f` for the number of infinite places. Let `T` be stable under the rational unipote… |

頂点の直下のうち、支配する宣言が 10 未満のもの：0 個（計 0 宣言）。

### ベッセルの系：`New.Data.exists_besselSystem`（222）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.Floors.exists_hasLocalBounds_of_isCutBessel` | 131 | Spanning.Frames.RealBandLimits | Let `F` be the cut of `W` in degree `f ≥ 4000 n`, and let `deg > 0` play the part of a formal degree: the matrix coefficient `quotientPairing W W` has squared `L²` norm at most `(card I) ^ 2 / deg`. Suppose also that `de… |
| 2 | `New.Floors.RealPlaceSizes.gauge` | 21 | Spanning.Frames.RealPlaceGauge | The gauge of scale `L ≥ ρ` for the place datum at `ℂ`: a number has size `j` if its modulus is at most `L ^ j`, and the constant whose powers bound moduli and volumes is the field `loss`, equal to `L²`. |
| 2 | `New.Floors.IsCutBessel.norm_floorForm_zero_le` | 17 | Spanning.Frames.RealBandLimits | The mass at a real place. Let `F` be the cut of `W` in degree `f ≥ 4000 n`, and `deg > 0`. Suppose that the matrix coefficient `quotientPairing W W` has squared `L²` norm at most `(card I) ^ 2 / deg`, that `deg * scaledV… |
| 2 | `New.Floors.RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul` | 17 | Spanning.Frames.RealPlaceGauge | Assume the numerical hypotheses `hF` on the ranks and the box radius. The measure `groupMeasure` of the place datum `complexData` at `ℂ` is a number `haarRatio`, neither `0` nor `∞`, times the Haar measure `volume` of `G… |
| 2 | `New.Floors.IsCutBessel.hasDeepVector_of_notMem` | 16 | Spanning.Frames.RealShells | Far means deep at a real place. Let `F` be a cut Bessel function and `p`, `q` heads of length `j ≤ ϱ` for the gauge of size `L`. A point `y` is active if `⟪F y, F (y x)⟫ ≠ 0` and `w_p⁻¹ y`, `w_q⁻¹ y x` are near at `j`. I… |
| 2 | `New.Floors.IsCutBessel.formConst_mul_lintegral_le` | 11 | Spanning.Frames.RealShells | Let `F` be a cut Bessel function, `p`, `q` heads of length `j ≤ ϱ` for the gauge of size `L`, and `1 ≤ t`. Let `φ` lie below the majorant of the form of floor `j` and, if `1 < t`, have a square at most `((π ρ ^ 24) ^ k ρ… |
| 1 | `New.exists_isCutPair_besselAverage` | 19 | Spanning.Bessel.CutTailBound | The Bessel function and its cut. Fix a unitary matrix that takes the form of G₁ to the diagonal form with signs `ε` (the instance `UnitarySignFrame 𝔰 ε`). Let `l = 2λ` be a parameter for `ε` of gap `500 r ^ 3 + A` with e… |
| 1 | `New.DiscreteSeries.IsSteep.exists_stationary_point` | 18 | Spanning.Bessel.LargeFunction | Split the coordinates of `G₁` into `X` and `2 n` more (by `e`), and those of `H` into `X` and one more (by `τ`). Let the parameter `l` of `U(ε)` be steep with bound `B ≥ 1` (its lowest `K`-type has weight `0` on `X` and … |

頂点の直下のうち、支配する宣言が 10 未満のもの：40 個（計 53 宣言）。

**A＋B について**：Lean では A と B を一つの定理 `exists_family_covolumeSq_le` にまとめている（`New/Main.lean` の冒頭のコメント）。全部の辺の見方では、B の `Data.enough_forms` 自身が支配するのは 2 宣言だけで、B が使う filling とシーソー恒等式は C からも届くので枝の外に出る。存在定理を `choose` する辺と `finrank_rows_ne_zero` の辺を除くと、それらも A＋B の枝に入る（`edge-kinds.md`）。

