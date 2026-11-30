# `New.star_inequality` から Lib に着くまで：New の中の依存の構造

生成：`study/tools/star_structure.py`。機械の集計。枝の役割の名前（A・B・C など）は GUIDE と `New/Main.lean` の冒頭のコメントによる。

## 1. 規模

- `New.star_inequality` から New の中だけをたどって届く New の宣言：10966
- New の葉（New の宣言を一つも使わず、Lib と Mathlib だけを使う）：1264
- Lib を直接使う New の宣言：8809（80%）。Lib との境は下の端ではなく、全体に広がっている
- New の中での高さ（New の葉まで下る最長の段数）：`New.star_inequality` が 67

## 2. 枝

支配木で `New.star_inequality` の直下にある枝（New の宣言 10 以上）。枝の中の宣言は、その頂点の証明のためだけにある。

各列：**頂点**＝枝の中の New の宣言の数（頂点を含む。枝は、この頂点を頂点とする部分グラフ）。**中の辺**＝枝の中の宣言どうしの辺。**New へ**＝枝から枝の外の New の宣言（共有の土台など）への辺の本数／相手の宣言の数。**Lib へ**＝枝から Lib の宣言への辺の本数／相手の宣言の数。**深さ**＝頂点から New の辺だけを下って New の葉に着くまでの最長の段数（道は枝の外も通る）。主定理から使われる宣言の中では、枝の外から枝の中へ入る辺は、頂点へのものしか無い。

| 枝の頂点 | 役割 | 頂点 | 中の辺 | New へ（辺／相手） | Lib へ（辺／相手） | 深さ | 主な概念 | 主な Lib のフォルダ（辺） |
|---|---|---:|---:|---:|---:|---:|---|---|
| `New.Data.integral_forms_long` | C：整な形式は長い | 4387 | 25239 | 25043／601 | 68396／3356 | 66 |  | Adelic 17442、General 15507、PadicHodge 11270、ClassField 10050 |
| `New.Data.indexLe_normalizedPoincare` | A：短い形式（指数） | 987 | 4731 | 5065／425 | 4832／506 | 59 |  | General 1811、Adelic 1769、Weil 537、GLn 457 |
| `New.Data.seesaw_identity` | シーソー恒等式 | 493 | 1994 | 3649／208 | 8181／731 | 52 |  | Adelic 3139、Weil 2896、General 2019、GLn 55 |
| `New.Data.enough_forms` | B：十分な形式 | 448 | 1157 | 3404／471 | 7273／476 | 59 |  | General 4266、Adelic 2124、DiscreteSeries 429、SiegelWeil 389 |
| `New.Filling.enorm_amplitudeSum_mul_le` |  | 368 | 1142 | 1533／238 | 5080／310 | 40 |  | General 3892、DiscreteSeries 1020、Adelic 168 |
| `New.Filling.sum_termSize_mul_le` |  | 197 | 424 | 1320／192 | 2557／195 | 40 |  | General 1968、Adelic 551、DiscreteSeries 36、SiegelWeil 2 |
| `New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective` |  | 195 | 410 | 166／36 | 629／111 | 19 |  | General 433、DiscreteSeries 187、Adelic 9 |
| `New.Data.besselSystem` |  | 168 | 583 | 655／205 | 2813／313 | 38 |  | General 1886、DiscreteSeries 846、Adelic 43、Weil 31 |
| `New.Data.hasAmplitudeBlocks_scaledPoincare` |  | 82 | 177 | 1326／222 | 2638／279 | 50 |  | General 1269、Adelic 898、Weil 275、DiscreteSeries 164 |
| `New.Filling.nonempty_linkSplitting` |  | 74 | 132 | 718／171 | 1070／107 | 32 |  | General 852、Adelic 207、DiscreteSeries 11 |
| `New.Parameters.hasNormalForm_atRoot` |  | 55 | 90 | 179／61 | 500／106 | 24 |  | General 306、CM 188、Adelic 6 |
| `New.Data.instIsAdmissibleEFilling` |  | 53 | 101 | 1247／202 | 489／107 | 47 |  | General 280、Adelic 161、DiscreteSeries 19、GLn 14 |
| `New.DiscreteSeries.IsSteep.stationaryMatrices_spec` |  | 52 | 141 | 76／18 | 34／12 | 8 |  | General 21、DiscreteSeries 13 |
| `New.Filling.sqrt_secondMoment_compl_besselS_le` |  | 48 | 56 | 546／162 | 696／87 | 43 |  | General 611、Adelic 57、DiscreteSeries 28 |
| `New.Floors.Gauge.lintegral_le_of_shells` |  | 47 | 86 | 408／112 | 876／111 | 23 |  | General 725、DiscreteSeries 150、Base 1 |
| `New.Data.isNearIsometry_e₀_comp_scaledPoincare` |  | 43 | 61 | 658／208 | 685／146 | 51 |  | General 424、Adelic 188、LocalGL 23、DiscreteSeries 20 |
| `New.Data.span_short_integralRamified_eq_top` | A：短い形式（張る） | 40 | 56 | 1038／252 | 311／109 | 58 |  | Adelic 158、General 85、GLn 43、Weil 24 |
| `New.Filling.lintegral_classCutoff_eq_unipotentCovolume` |  | 38 | 103 | 244／48 | 686／105 | 30 |  | General 553、DiscreteSeries 50、Adelic 50、Shimura 31 |
| `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` |  | 36 | 72 | 297／60 | 390／114 | 40 |  | Weil 149、General 110、Adelic 82、CM 45 |
| `New.Data.besselAveragePoint_spec` |  | 32 | 45 | 299／131 | 576／129 | 37 |  | General 369、DiscreteSeries 154、Weil 25、Adelic 21 |
| `New.Filling.pairDiscriminant_sq_le` |  | 30 | 58 | 252／78 | 372／44 | 36 |  | General 335、Adelic 36、Base 1 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` |  | 27 | 54 | 270／84 | 598／76 | 24 |  | General 369、Adelic 119、SiegelWeil 81、DiscreteSeries 29 |
| `New.Filling.exists_lifts_linkDiscSq_le` |  | 26 | 43 | 277／67 | 475／86 | 26 |  | General 374、Adelic 91、DiscreteSeries 10 |
| `New.normalizedBesselAverage_spec` |  | 23 | 31 | 114／48 | 314／67 | 13 |  | General 229、DiscreteSeries 74、Weil 6、Adelic 5 |
| `New.Filling.card_reducedImage_besselU` |  | 22 | 41 | 51／20 | 197／43 | 16 |  | General 148、Adelic 48、DiscreteSeries 1 |
| `New.Filling.exists_isFillingData` |  | 22 | 30 | 97／46 | 582／163 | 19 |  | Adelic 258、General 249、SiegelWeil 39、Weil 18 |
| `New.Parameters.pairedOrbitLength_spec` |  | 20 | 24 | 238／66 | 130／43 | 32 |  | General 73、Adelic 29、Weil 26、ClassField 2 |
| `New.Parameters.norm_jet_le_of_isVacuumCombination` |  | 20 | 20 | 178／46 | 370／156 | 40 |  | Weil 166、Adelic 109、General 80、ClassField 14 |
| `New.Parameters.norm_jet_jetSeries_le_one` |  | 18 | 28 | 41／26 | 192／84 | 41 |  | CM 88、General 78、Adelic 11、ClassField 8 |
| `New.Filling.isBoxPartitionOfUnity_reducedIndicator` |  | 17 | 24 | 126／62 | 263／79 | 27 |  | General 209、Adelic 35、DiscreteSeries 19 |
| `New.Data.IsChainDatum.expandedChainDatum_spec` |  | 16 | 23 | 377／121 | 145／49 | 45 |  | General 55、Weil 55、Adelic 34、GLn 1 |
| `New.Floors.Gauge.lintegral_mul_invDepthWeight_le` |  | 15 | 19 | 127／55 | 338／80 | 17 |  | General 245、DiscreteSeries 92、Adelic 1 |
| `New.Parameters.exists_isJetConjugation` |  | 15 | 17 | 180／47 | 206／85 | 34 |  | Weil 106、Adelic 40、General 36、CM 24 |
| `New.Filling.isLatticeOfRank_and_pairDiscriminant_le` |  | 14 | 15 | 201／84 | 265／56 | 33 |  | General 229、Adelic 30、DiscreteSeries 6 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts` |  | 13 | 20 | 49／19 | 187／42 | 9 |  | General 123、Adelic 38、SiegelWeil 22、DiscreteSeries 4 |
| `New.Filling.HasCellRank.finrank_linkedX₀_add_sub` |  | 12 | 12 | 87／36 | 166／23 | 29 |  | General 158、Adelic 7、DiscreteSeries 1 |
| `New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` |  | 11 | 14 | 113／42 | 151／26 | 11 |  | General 139、DiscreteSeries 12 |
| `New.CMLattice.negLogThetaFrobeniusQuotient_spec` |  | 11 | 11 | 9／4 | 164／65 | 5 |  | General 83、CM 81 |
| `New.Floors.Gauge.pivotL1Norm_sq_le_of_deep` |  | 10 | 12 | 128／54 | 197／38 | 16 |  | General 172、DiscreteSeries 25 |
| `New.Data.trace_heckeOnGood_eq` |  | 10 | 13 | 215／65 | 115／50 | 37 |  | Adelic 87、General 15、DiscreteSeries 8、LocalGL 5 |
| `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` |  | 10 | 11 | 174／77 | 265／73 | 20 |  | General 183、DiscreteSeries 81、Adelic 1 |

**`New.Data.integral_forms_long`**（New.Determinant.Twist.LongForms）：**Theorem C: integral forms are long.** Let `y_1, …, y_n` be independent target forms with `n ≥ (1 - 4 / b²) d`. Suppose that `y` has index at most `δ`: there are `δ_l ≥ 0` with `∑ δ_l log l ≤ δ` such that for each `ι` an `ι`-integral matrix, with determinant of valuation at most `δ_l`, takes `y` to forms integral at `ι`. Suppose that `y` has covolume at most `c`: the Gram determinant of every conjugate of the untwisted lift `D.Θ 1 y` is at most `exp c` in absolute value. Then `c + 2 δ ≥ d (D.mainAmount - 3 f a log⁴ b)`.

**`New.Data.indexLe_normalizedPoincare`**（New.Reduction.ShortAndEnough）：**Theorem A (b).** A finite family `y` of target forms `s 𝔭 φ = D.normalizedPoincare s φ`, with `s` in a set `t` of translates and `φ` in the source `src = D.ramifiedSourceForms` integral at every `ι`, has logarithmic index at most `δ = #t · dim src · 2 f a log³ b` in the target lattice.

**`New.Data.seesaw_identity`**（New.UpperBound.Seesaw.SeesawIdentity）：**Seesaw identity**. Let `D` be admissible data, with field `E = D.E`, number of lifts `m = D.m`, and hermitian spaces `X_j` (upper chain) and `Y_j` over `E`. Let `t` be a linear form on the values of forms on `X_0` and `g` an archimedean point of `U(Y_0)`. Then there is a number `c ≠ 0` such that every twist `ϑ` has a chain datum `Ψ` with `lowerChain ϑ (𝒫 φ) = c • compositeLift ϑ Ψ φ` for all ramified source forms `φ` on `X_0`, where `𝒫 = D.poincareAt g t` is the Poincaré map from forms on `X_0` to forms on `Y_0`. The datum `Ψ` is a finitely supported function on `D.Translations`, the tuples of finite adelic matrices, one for each lift of the upper chain; its glued tensor is the sum of `Ψ x` times the vacuum data translated by `x`, and `compositeLift ϑ Ψ` is the upper chain from `X_0` to `X_m` with this tensor as data, restricted to `Y_m`. That `Ψ` is a chain datum (`IsChainDatum`) means that its support is admissible and supported at the level, its values are integral away from the modulus of `ϑ` and bounded if this is empty, and its glued tensor is invariant under the levels of the `X_j`. Rewritten using the restriction of translations to the primes dividing the modulus.

**`New.Data.enough_forms`**（New.Reduction.ShortAndEnough）：**Theorem B**, the bound on the dimension spanned by few translates. The target has dimension `d_T = D.targetDim ≥ 1`, and there is a set `t` of elements of the finite group `D.chosenGL` with `#t · dim src ≤ 5 d_T log (1 + 2 b²)` such that the spaces `s 𝔭 src`, `s ∈ t`, span at least `(1 - 4 / b²) d_T` dimensions. Here `b = D.b = exp D.logB` is the weight at the `b`-places, `src` is the space of ramified source forms and `s 𝔭` is `D.normalizedPoincare s`.

**`New.Filling.enorm_amplitudeSum_mul_le`**（New.Spanning.RemainingTerms.Sum）：Let `E` be a CM field with a primitive root of unity of order 5040, and let `S` be data of the filling theorem over `E` that satisfy the standing hypotheses `S.IsAdmissible`. Let `T`, `T'` be subsets of `Γ* = S.remainingTerms` that are stable, that is, invariant on both sides under the rational points of the Bessel unipotent group. The product of the norms of the sums of the amplitudes of their terms over `(c, s, c')` is at most the sum, over a near representative of `T` and one of `T'`, of the square of the covolume `S.unipotentCovolume` times the product of the two sizes. A rational point `γ` lies over `(c, s, c')` if `h_c⁻¹ γ h_c'` (`h_c = S.classRep c`) is integral with reduction `s`. Its amplitude is the integral over the archimedean points `y` of `β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^*`, where `β_c = S.classCutoff c` and `W` is the cut Bessel function, the Bessel function times a cutoff in the length `besselLength` at each infinite place. A near representative of `T` over `(c, s, c')` is a `γ ∈ T` over `(c, s, c')` that is near (some archimedean point `y` and `γ⁻¹ y` are both reduced and of bounded size, `S.boxedPoints`), is the chosen element of its double coset under the groups `S.classUnipotent₀` and has a cell rank; there are none unless `S.Agrees s`. The size `S.termSize c c' γ` is `τ² (D_j / (n_p G ^ k)) ^ (1 / 2)`, where `j = S.cellRank γ` is the index of the cell of `γ`, `D_j = S.cellRankSecondMoment j`, `G = S.levelGauge j c c' γ` is its gauge, `n_p = S.pairCountScale` and `τ = S.tailScale`.

**`New.Filling.sum_termSize_mul_le`**（New.Spanning.RemainingTerms.Sum）：Let `S` be data of the filling theorem that satisfy the standing hypotheses `S.IsAdmissible`. For all classes `c`, `c'` let `P c c'` be a set of near pairs over `c`, `c'`. Suppose that for each pair, with a common lattice of corank `l` and discriminant `d`, there are `η > 0` and `D` such that `(d η)²` is at most the product of the two gauges, `D` bounds the constants `S.cellRankSecondMoment` of both cell ranks, and `τ ^ (l + 6) D η ^ (-k) ≤ B`, where `τ = S.tailScale`, `k = 𝔰.k` and `B ≥ 0`. Then the products of the sizes `S.termSize` of the two terms add up to at most `τ B`.

**`New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective`**（New.Appendix.DiscreteSeries.PositionGroup）：**The period over a group that maps onto the group of a position.** Let `(v, i₀)` be a stationary position of `U(η)` in `U(ε)` for the parameters `l = 2 λ` and `k = 2 λ'`: the columns `v₁, …, v_{d + 1}` of `v` are independent, their products vanish except that the last has norm `±1`, `i₀` is an isometry into their orthogonal complement and the identity on the common coordinates `X` (placed by `e`, `e'`), the weight `μ = l.lowestKType`, as a diagonal matrix, takes `v_j` to `v_{j + 1}`, and `i₀† μ i₀` is `μ' = k.lowestKType`. Let `l` be steep with `B ≥ 1`: on `X` the signs are `+1` and `μ = 0`, and off `X` the signs alternate and `μ` decreases strictly in `[-3 B, -B]`. Let `μ'` vanish on `X`, where the signs are `+1`, be nonnegative, and be at most `3 B` unless `U(η)` is compact. Let `HasLargeGap h` hold for `l` and `k`: the entries are distinct, of the parity of the dimension minus one, and entries of `λ` (resp. `λ'`) of opposite signs differ by at least `500 (dimension)³ + h`, the dimension being `card n` (resp. `card m`). Let `L` bound the entries of `l` and `k`, `N = card n + card m`, `β ≥ 10 ^ 12`, `β ≥ N + L` and `h ≥ 10 ^ 30 (N² log β)³`. Let `j : S →* U(ε) × U(η)` and write `j s = (g, g')`. Let `s ↦ g` be proper and onto `positionGroup ε v`, let `g - 1` take each `v_j` into the span of the earlier ones, with `σ s` the sum of the coefficients of `v_j` in `(g - 1) v_{j + 1}`, and let `g` act by `g'` on the image of `i₀` modulo `v₁, …, v_d`. For a right invariant measure `ν` on `S` that is finite on compact sets, the volume of the set where `‖g‖, ‖g'‖ ≤ β + 1` is at most `β ^ (20 N²)` times the norm of the integral of `laplaceIntegrand = c_l g * conj (c_k g') * exp (conj (σ s) - σ s)`, with the discrete series coefficients `c_l`, `c_k`.

**`New.Data.besselSystem`**（New.Spanning.Unfolding.FillingData）：The Bessel system at the real place `v`, formed from the normalized average at the stationary point and its cut. Rewritten from `New.Data.exists_besselSystem`.

**`New.Data.hasAmplitudeBlocks_scaledPoincare`**（New.Spanning.SecondMoment.SpanningTheorem）：**Unfolding.** Let `S = D.filling` and let `P = D.scaledPoincare` be the scaled Poincaré map. Let `s` lie in `S.ResidueGL`, the product of the general linear groups over the residue fields at the chosen places above each of the two level primes. For classes `c, c'` and Bessel coordinates `i, j`, with basis vectors `e` of the source, `⟪s P e_(c', j), P e_(c, i)⟫ = ν⁻¹ ∑_γ A_γ(i, j)`. The sum is over the rational `γ` such that `h_c⁻¹ γ h_c'` is integral with reduction `s` (`S.termsOver`, where `h_c = S.classRep c`). The amplitude `A_γ = S.amplitude .full c c' γ` is an integral over the infinite places of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs, where `.full` selects the Bessel function `W` itself and not its cut. The explicit number `ν = S.unipotentCovolume` is the covolume, the same for all `c`, of the group `S.classUnipotent c` of rational unipotent points in the real unipotent group.

**`New.Filling.nonempty_linkSplitting`**（New.Spanning.RemainingTerms.Cut）：**The splitting.** Let `γ` be a term of cell rank `j` over the classes `c`, `c'` with reduction `s`, where `s` is compatible with the unipotent character (`S.Agrees s`). Let `x` be a natural number that is at most the norm `S.meetNorm s` of the product of the places with `S.MeetsAt s`, and that is `1` unless `j = ϱ + 1` and the links of `γ` and `γ'` are equal. Then there is a `LinkSplitting`, which consists of the following. Its `complCols` are a basis of a complement of the intersection of the two links in the link of `γ`, of rank `S.linkCorank γ γ'`, the codimension of the intersection. Its `complLattice` is a lattice in the complement whose basis vectors have integral lifts modulo the intersection. The part `S.commonPart c c' γ γ'` of the lattice `L_γ` of the term that is common to the two links is a full lattice in `commonLink γ γ'`. Finally `(t * d * x) ^ 2 * D ≤ 𝗀* ^ 2`. Here `t` is the torsion index `S.torsionIndex` of the matrix of `γ` in the bases of the lattices of `c` and `c'`, `d` is the discriminant of the common part, `D` is the squared discriminant of the lattice in the complement, and the gauge `𝗀* = S.levelGauge j c c' γ` is a power of the congruence level `M` times `S.minorGauge j c c' γ / (S.N ^ f * S.minorNorm j γ)` times the larger of `S.termDiscNorm γ` and `S.N ^ f * S.minorNorm j γ`, with `f` the number of infinite places.

**`New.Parameters.hasNormalForm_atRoot`**（New.Derivatives.FormalGroup.ThetaProducts）：Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be the product of `τ` with the class of `-p ^ e` in the group `Gal(E/K) = (ℤ/q₁)ˣ` of places. At a given formal parameter scale root `ϖ`, the coefficients `λ_{e j}` are given by `exponentCouplingCoefficient`. The `λ_{e 0}` for odd `e` are units if `p` is inert. Take any resolution of the identity by vectors `u_j` of `Eⁿ`, taken `m_j` times and integral above `p`. Then the product `∏ θ(u_j† z) ^ m_j` times an integral series in the `y(u_j† z)` has the normal form. Rewritten from `New.Parameters.exists_hasNormalForm`.

**`New.Data.instIsAdmissibleEFilling`**（New.Spanning.Unfolding.FillingAdmissible）：The filling data of `D` satisfy the standing hypotheses `New.Filling.IsAdmissible`: the level is the preimage of the principal level, reduction is onto, and the size inequalities hold.

**`New.DiscreteSeries.IsSteep.stationaryMatrices_spec`**（New.Appendix.DiscreteSeries.StationaryPosition）：**The stationary position.** Let `l` be steep for `(X, L, B)` with `B ≥ 1`: on `X` the signs `ε` are `+1` and the weight `μ` of its lowest `K`-type is `0`, and on the other `L` coordinates the signs are `+, -, …` and `μ` decreases strictly in `[-3 B, -B]`. Let the weight `μ'` of the lowest `K`-type of `k` vanish on `X`, where the signs `η` are `+1`, and increase strictly in `[0, B']` on the other `L'` coordinates, where the signs are `+, -, …`. Let `B' ≥ 0` and `L = L' + 2 d + 1`. Then there is a stationary position `(v, i₀)` with `j₀ = d + 1` vectors. Moreover `v_{j₀}` has the norm `(-1) ^ L'`, and the entries of the `v_j`, of `i₀` and of `μ ^ a v₁` for `a ≤ 2 d` have modulus at most `(3 B + B') ^ L`. Rewritten from `IsSteep.exists_isStationary` for the two explicit matrices.

**`New.Filling.sqrt_secondMoment_compl_besselS_le`**（New.Spanning.RemainingTerms.SquareExpansion）：Let `E` contain a primitive `5040`-th root of unity, let the filling `S` be admissible (`IsAdmissible`), and let `Ω` avoid the cosets of the reduction of the Bessel subgroup by the roots of unity `ζ ≠ 1`. For each block over `Ω` and each link, sum the amplitudes for the cut Bessel function of the terms with that link and nonzero `termDisc`; let the squared norms of these sums (`linkSecondMoment`) add up to at most `C unipotentCovolume²`, with `C ≥ 0` and the positive constant `unipotentCovolume` that stands for the covolume of the unipotent lattice at a class. Then the second moment over `Ω` of the terms off the Bessel subgroup, for the full Bessel function, has square root at most `C^(1/2) + b⁻¹⁵ 𝒟_id^(1/2)`, where `b = S.b` and `𝒟_id = identitySecondMoment` is the order of the reduction of the Bessel subgroup times the number `sourceDim` of pairs of a class and a coordinate.

**`New.Floors.Gauge.lintegral_le_of_shells`**（New.Spanning.Frames.Shells）：**The sum over the shells.** Let each `S i` be a shell of height `2 ^ i` for the gauge `Γ` and `p`, `q`. Let the `S i` cover the support of `f`. Let `j ≤ 𝔰.ϱ`, and let `p`, `q` be heads of length `j` (`Γ.IsHead`). Let `W` be a cut Bessel function (`F.IsCut W`), and let `V ≥ 1` with `F.FloorMassLe j V 1`. Suppose `f x ≤ F.formMajorant j p q W x` for all `x`. Suppose also that if `e < 1`, then `f x ^ 2 ≤ (V * e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q W x` for `x ∈ F.positions`. Let `9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ F.volumeExponent`. Then `F.headDensity j p q` times the integral of `f` over `T.G` is at most `V * min 1 e ^ r * Γ.loss ^ (4 * 10 ^ 8 * 𝔰.n ^ 4) * F.shellNormalization W`.

**`New.Data.isNearIsometry_e₀_comp_scaledPoincare`**（New.Spanning.SecondMoment.SpanningTheorem）：**Good forms.** The composite `e₀ P` of the scaled Poincaré map `P = D.scaledPoincare` with the projector `e₀ = D.e₀` onto the good forms on `Y₀` is almost an isometry in mean square (`IsNearIsometry`): `‖e₀ P pr_U‖² ≥ dim U - 5 b⁻⁴ D_X` for every subspace `U` of the source. Here `‖·‖` is the Hilbert–Schmidt norm, `pr_U` the orthogonal projection onto `U`, `b = D.b`, and `D_X` is the dimension of the source.

**`New.Data.span_short_integralRamified_eq_top`**（New.Reduction.ShortAndEnough）：**Theorem A (a).** The source is spanned by the forms `φ` that are integral at every prime `l` and `l`-adic place of `ℂ` and satisfy `‖Θ₁ s 𝔭 φ‖_σ² ≤ exp (main - m rem + f a log⁴ b)` for all `s` in the finite group `D.chosenGL` and all automorphisms `σ` of `ℂ`. Here `s 𝔭 = D.normalizedPoincare s` maps the source to the target, `Θ₁ = D.Θ 1` is the chain of `m = D.m` lifts for the trivial twist, and `‖·‖_σ²` is the squared norm of the conjugate form. In the bound: * `main = D.mainAmount` is `m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`, summed over all infinite places `τ`, where `k = D.k` is the rank of the source, `κ` the weight, `s_∞ = D.jetSize` the size of a derivative of given order and `s_fin = D.primeSum` the prime sum for its divisibility; * `rem = D.totalRemainder` is `∑ (s_fin(a, τ) - s_main)`, summed over the `a`-places `τ`, with the main part `s_main = D.mainPrimeSum`; * `f = D.f` is the number of infinite places, `a = D.a` is the long order `x b`, and `log b = D.logB` is the logarithm of the weight `b`.

**`New.Filling.lintegral_classCutoff_eq_unipotentCovolume`**（New.Spanning.Unfolding.CutoffIntegral）：Let `E` contain a primitive 5040th root of unity and let `S` be admissible. For every class `c` and archimedean point `y`, the integral of the cutoff `u ↦ S.classCutoff c (u y)` over the real unipotent group 𝖴_∞, for the product of the Haar measures `New.Shape.besselHaar`, is the number `S.unipotentCovolume`, which depends neither on `c` nor on `y`. A case of the covolume computation for Heisenberg radicals, with a fixed product Haar measure in place of Tate's self-dual measures.

**`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`**（New.Derivatives.Vacuum.StandardDataProducts）：Let `f` be standard data of level `δ ≠ 0` on a standard space `V`, that is, an integral combination of images of the integral vacuum under the finite Heisenberg operators of points that `δ` makes integral above `p`, and let `N = δ δ̄`. There are vectors `u j` with multiplicities `m j` forming a resolution of the identity (`IsResolution u m`), with each `finiteImage (u j)` integral at the places above `p`. For these, the Taylor series of the theta function of `f` at `δ̄ (areaScale / cmPeriod) z`, read in `ℂ_p` through `ιₚ`, is `(∏ θ(u_j† z) ^ m j) ^ N` times an integral series in the parameters of the curve at the forms `u_j† z`. Rewritten using `heisenbergTranslationPhase`, `finHeisenbergOp_rho_eq_smul`.

**`New.Data.besselAveragePoint_spec`**（New.Spanning.Unfolding.FillingData）：（docstring なし）

**`New.Filling.pairDiscriminant_sq_le`**（New.Spanning.RemainingTerms.Gain）：**Gain.** Let `γ`, `γ'` be rational terms of cell ranks `j`, `j'` over one block: two classes `c`, `c'` and an element `s` of `S.ResidueGL` to which both reduce after translation to the lattices of the classes. Let `s` agree and let `x` be at most `S.meetNorm s`, the product of the norms of the places at which `s` meets (modulo such a place the spans of the frame and of its image under `s` share a nonzero vector). The common lattice `S.pairLattice` is the part of `L_γ ∩ L_γ'` in `commonLink γ γ'`, the subspace of `X₀` common to the two links, for the lattices `L_γ`, `L_γ'` of the terms. Its discriminant is at most `(2 / M) ^ (c⁺ f)` times the geometric mean of the gauges `S.levelGauge`, each the larger of `S.N ^ f * minorNorm` and `termDiscNorm`, divided by the two isotropic row indices, times `M ^ (2 min(ϱ, j) f)`, `j'` for `γ'`. Here `M = S.M` is the level, `c⁺ = S.linkCorank γ γ'` is the codimension in each link of the intersection of the two, and `f` is the number of infinite places. The bound may be divided by `x` if `c⁺ = 0` and `γ` has the top rank `𝔰.ϱ < j`. The inequality is stated squared.

**`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le`**（New.Spanning.Frames.FiniteShells）：The sum over the shells at the finite places. Let `F` be a large lattice datum with level unit `g = F.levelUnit`, let `Γ = h.gauge α` be the gauge of scale `α`, let `p`, `q` be heads of length `j ≤ 𝔰.ϱ` for `Γ`, let `g⁻¹` have size 1 if `j ≠ 0`, and let `r + 10⁸ 𝔰.n⁴ ≤ 𝔰.k`. Let `f` lie below the majorant `F.formMajorant` of `p`, `q` and the Bessel vector of `Z` and, if `e < 1`, have a square at most `(e ^ s)²` times `Γ.weightedSquareProduct` at every position, where `s = F.volumeExponent`. Then `F.headDensity j p q` times the integral of `f` is at most `min 1 e ^ r · Z.massRatio · Γ.loss ^ (10⁹ 𝔰.n⁴)`.

**`New.Filling.exists_lifts_linkDiscSq_le`**（New.Spanning.RemainingTerms.LinkLattice）：Let `γ` be a rational element of cell rank `j` whose adelic form `k = S.translateByClassReps c c' γ` keeps the standard lattice `Λ₀` and has the image `t` under the reduction map `S.reduction` to the finite group `S.ResidueGL`. Let the columns of `v` be a basis of the link of `γ`, and let `A` be the span of the isotropic `e₁, …, e_ϱ`. Let `w` be the product of three lattice indices: `isotropicRowsIndex j k`, the same for `k⁻¹`, and `torsionIndex k`. Then for some invertible finite-adelic `e` the columns of `v e` have integral lifts, and the squared discriminant `linkDiscSq` of their lattice, times `w ^ 2`, is at most the square of `S.minorNorm j γ`, which is `Nm (S.subframeMinor j γ) / N ^ (2 f)` for `-N` the norm of the last frame vector and `f` the number of infinite places. Moreover `w ≠ 0`, that is, the three indices are finite.

**`New.normalizedBesselAverage_spec`**（New.Spanning.Bessel.CutTailBound）：The Bessel function and its cut. Fix a unitary matrix that takes the form of G₁ to the diagonal form with signs `ε` (the instance `UnitarySignFrame 𝔰 ε`). Let `l = 2λ` be a parameter for `ε` of gap `500 r ^ 3 + A` with entries bounded by `L`. Let `c_λ = l.dsCoeffInFrame` be its discrete series coefficient in this frame, and `deg = l.formalDegree`. Let `rep` be a continuous unitary representation of U(κ) on ℂ^I, where κ indexes the summand X₀. Let `W = besselAverage l rep x v` be the average of `c_λ` over the Bessel subgroup at a unit vector `v` and a point `x` with `besselLength x ≤ b ^ (5 n)`. Assume `deg ‖W‖₂ ^ 2` is at least `b ^ (-m)` times `besselBallVolume x`. Suppose `b ≥ 2000`, `r + L + 1 ≤ b ^ 4`, `r ≥ 100`, `f ≠ 0`, `m ≤ 301 r ^ 2` and `3 r ^ 3 f ≤ A`. Then a real multiple `F` of `W` is fixed by convolution with `deg * c_λ`. It also forms a cut pair with its cut `besselCut b F`. Here `IsCutPair` means Bessel functions, the first normalised, close in L², with a decay majorant. Here `r` is the size of the matrices of G₁, `n = ϱ + 1` with ϱ the number of hyperbolic planes, and `‖·‖₂` is the norm of L²(𝖴∖G₁), 𝖴 the Bessel unipotent group. Rewritten from `New.exists_isCutPair_besselAverage`.

**`New.Filling.card_reducedImage_besselU`**（New.Spanning.Unfolding.ReducedGroups）：The order of `Ū = S.reducedImage besselU`, the reduction of the integral points of the Bessel unipotent group, is `S.unipotentOrder = M ^ (f ϱ (2k + 2ϱ + 1))`. Here `M` is the product of the two level primes, `f` the number of infinite places of `E`, `k` the dimension of `X₀` and `ϱ` the number of hyperbolic planes.

**`New.Filling.exists_isFillingData`**（New.Spanning.MainTerm.FillingLevel）：Let `ϱ = 𝔰.ϱ` be the number of hyperbolic planes, `k = 𝔰.k` the dimension of the definite summand `X₀`, and `S.latticeMiddle` the Gram matrix of `X₀ ⊕ E z` in the lattice basis. The product of the completions at a conjugation-stable finite set `T` is a finite place `P` with a place datum `F`, with 3ϱ + 6 further hyperbolic pairs and an orthonormal part of size `k - (6ϱ + 13)`, that satisfies `New.Filling.IsFillingData`.

**`New.Parameters.pairedOrbitLength_spec`**（New.Derivatives.Vacuum.ShortVectors）：Let `E = P.E s = K(ζ)`, where `K = ℚ(√-d)` and `ζ = P.ζ s` is a primitive root of unity of order `q₁ = P.q₁ s`. Put `β = (1 + √-d) / 2` and let `j` be the least integer with `2 ^ j ≥ q₁`. The vectors `e i = dualVector i`, `i < φ(q₁)`, are `conj β ^ j` times the basis of `E/K` dual to the powers of `ζ` under the trace. A tight frame of length `h` is a finite family `v` in the lattice `𝔞₀ = E ∩ α Ô`, with `α` the idele of the Weil data, such that `∑ i, σ(v i) conj (τ(v i)) = h δ(σ, τ)` on the CM type. There is such a frame whose length `h` is `dualResolutionFactor = q₁ (1 + ∑ i, ∑ τ, ｜τ(e i)｜ ^ 2) + β ^ j + conj β ^ j`, is prime to `q₁`, and which contains the vector `ζ e (φ(q₁) - 1)`. Rewritten from `exists_isTightFrame_coprime`.

**`New.Parameters.norm_jet_le_of_isVacuumCombination`**（New.UpperBound.Kernels.JetConjugatesAndBounds）：Size of jets. Let `f = ∑ r x • (translate by x of the integral vacuum)` be a finite combination, on the space of maps between the standard hermitian spaces of ranks `n` and `n'` over `P.E s`, with `∑ ‖τ (r x)‖ ≤ B` for every automorphism `τ` of `ℂ`. Move it by the points `g` and `h` of the finite adelic unitary groups under the Weil representation `pairWeil` of the dual pair, twisted by automorphic characters `a` and `b`, and take the Taylor series of its theta function at scale `c * P.jetScale s`. The jet along `Q` is `Q(∂)` of this series at `0`. If `0 ≤ A`, `‖σ c‖ ^ 2 / P.bigOmega s ≤ T`, and `‖σ Q(z)‖ ≤ A * exp (w + L R)` whenever `∑ ‖σ z_i‖ ^ 2 ≤ T (2 L + 2) R`, then the conjugate by `σ` of the jet has norm at most `P.jetSizeBound s n n' B L w * A`.

**`New.Parameters.norm_jet_jetSeries_le_one`**（New.Derivatives.Vacuum.Divisibility）：**Integrality of the derivatives.** Let `E = P.E s` be the cyclotomic extension at level `s` of `K = P.K = ℚ(√-d)`, and `V` a hermitian space over `E` with all signs `+1` and the identity matrix as adelic point (`IsStd`). Standard data of level `δ ≠ 0` at `p` (`standardData`) are the combinations, with coefficients in the ring `embValRing` of complex numbers that are integral in `ℂ_[p]`, of the translates of the integral vacuum in `𝒮 V` by the adelic points `x` such that `δ * x` is integral above `p`. Let `f` be such data and let `F` be the Taylor series at `0` of the theta function of `f` at `conj δ * d * jetScale * z`. For a polynomial `Q` with coefficients in `embValRing`, in variables indexed by (infinite place of `E`, coordinate), the derivative `Q(∂) F` at `0` (`jet`) has norm at most one in `ℂ_[p]`.

**`New.Filling.isBoxPartitionOfUnity_reducedIndicator`**（New.Spanning.Unfolding.Packing）：The indicator of the reduced points for the chosen set of representatives is a partition of unity in boxes (`IsBoxPartitionOfUnity`) for every class `c`. Rewritten using `isResidueDomain_residueDomain`.

**`New.Data.IsChainDatum.expandedChainDatum_spec`**（New.UpperBound.Divisibility.ChainDatumExpansion）：Every chain datum `Ψ` has a weak chain datum `Ψ'`, obtained by expanding the gluing, such that on every source form `φ` (a form on `X_0` of level `D.levelX 0`) the two composite lifts agree: `compositeLift ϑ Ψ φ`, which lifts `φ` through the double lifts with the glued tensor of `Ψ` as data and restricts the result from `X_m` to its subspace `Y_m`, equals `restrictedChain ϑ Ψ' φ`, the combination `Ψ'` of chains of `m` single lifts, restricted in the same way. Rewritten from `IsChainDatum.exists_isWeakChainDatum_compositeLift_eq`.

**`New.Floors.Gauge.lintegral_mul_invDepthWeight_le`**（New.Spanning.Frames.Depth）：Let the head p of length j ≤ ϱ be adapted, x a position and j ≤ b. Let Φ be measurable, left invariant under `partialUnitriangularGroup b` and zero off the points near at b. Integrate Φ(g) times the inverse weight at `weylElem j p * g` against the convolution of the Heisenberg measures of the floors below j with a measure ρ. The result is at most the product over a < j of the `F.floorModulus a (p a)⁻¹`, times `Γ.floorsConst`, times the integral of Φ against ρ.

**`New.Parameters.exists_isJetConjugation`**（New.UpperBound.Kernels.JetConjugatesAndBounds）：Galois conjugates of jets. Let `V` be a hermitian space over `E P s` that is standard: its signs `ε` at the infinite places are `+1` and its point, an adelic basis that diagonalizes the form, is the identity matrix. Let `σ` be an automorphism of `ℂ` over `K`. Then there are a scale `t`, a finite adele `b` and a `σ`-semilinear map `L` with the laws of `New.Parameters.IsJetConjugation`. First, `｜t｜² = 1/Ω` for `Ω = P.bigOmega s = exp (γ - Re L'/L(1, χ_K)) * 2π / rd_E`, with `γ` Euler's constant, `χ_K` the quadratic character of `K` and `rd_E` the root discriminant of `E`. Next, `L` keeps the span `V.finitePart` of the finite translates of the vacuum; there it takes translation by `x` to translation by `b x`, and the jets of `L f` at scale `t` are the `σ`-conjugates of those of `f` at scale `P.jetScale s`. Finally `σ (selfDualAddChar z) = selfDualAddChar (b b̄ z)`.

**`New.Filling.isLatticeOfRank_and_pairDiscriminant_le`**（New.Spanning.RemainingTerms.Gain）：Let `γ`, `γ'` lie in `S.termsOver c s c'` and have cell ranks `j`, `j'` (`S.HasCellRank`), where `s` agrees (`S.Agrees`, a condition on the unipotent character). Then `L₁₂ = S.pairLattice c c' γ γ'`, the part of `L_γ ∩ L_γ'` in `commonLink γ γ'`, is a full lattice in that subspace, and its discriminant `S.pairDiscriminant` is at most that of `S.commonPart`, the part of `L_γ` there, times the torsion index of `γ'`, the index of `Λ ∩ A + k (Λ ∩ A)` in `Λ ∩ (A + k A)` for `k = S.translateByClassReps c c' γ'`.

**`New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts`**（New.Spanning.Frames.FiniteDepth）：For a large lattice datum and a group Z between the congruence subgroup K(g) and the integral group K, if the finite Bessel vectors `Z.besselVector` at two points x and z are not orthogonal, then for each a and each y the set 𝔡_a = `F.stableProducts a x y` contains a unit c of A lying in the ring `integers`, and has volume at most the modulus of c.

**`New.Filling.HasCellRank.finrank_linkedX₀_add_sub`**（New.Spanning.Unfolding.TermStructure）：If `γ` has the cell rank `j`, then `finrank E (linkedX₀ γ) + (j - ϱ) = 𝔰.k`, the dimension of `X₀`. So `X₀^γ` has corank `1` in `X₀` for `j = ϱ + 1` and corank `0` otherwise.

**`New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts`**（New.Spanning.Frames.Depth）：Let j ≤ `𝔰.ϱ` and let the heads p, q of length j be adapted to the gauge S. If j ≠ 0, let the inverse of the level M = `F.levelUnit` have size 1 for S (`hM`), and let the numbers of size 10 `𝔰.n` for S have size 1 for Γ (`hS`). Let u x and v x y lie in the box `F.boxSet` for some u, v in the Bessel unipotent group `T.besselU`, with (v x y - u x) / M of size 2. Let w_p⁻¹ x and w_q⁻¹ x y be near at j (`F.IsNear`), where w_p = `weylElem j p` and w_q = `weylElem j q`. If each 𝔡_a = `F.stableProducts a x y` with a ≥ j contains a unit whose inverse has size 1, then (y - 1) / M has size 99 `𝔰.n`. Sizes refer to Γ unless S is named.

**`New.CMLattice.negLogThetaFrobeniusQuotient_spec`**（New.Derivatives.FormalGroup.FrobeniusCongruence）：The logarithmic Frobenius quotient at a non-split prime is integral and recovers the difference by multiplication by the prime element.

**`New.Floors.Gauge.pivotL1Norm_sq_le_of_deep`**（New.Spanning.Frames.Gains）：**Gain from a deep vector.** Let `x` be a position and `k` a pairing kernel (`F.IsPairingKernel`), and suppose that for each `σ` in `floorGroup l` with k(σ g, σ g x) ≠ 0 some vector from floor `l` on has depth at least `ε⁻¹` at `σ g`. Then the square of `F.pivotL1Norm`, the integral over floor `l` of the modulus of the correlation from floor `l + 1` on, is at most `ε ^ F.volumeExponent` times `Γ.floorsConst` times the sum of the weighted squared correlations from floor `l` on, divided by the weight `F.depthWeight` of length `l`.

**`New.Data.trace_heckeOnGood_eq`**（New.Determinant.Multiplicities.EqualMultiplicities）：Let the parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`. Then a spherical Hecke operator away from `M` has the same trace on the good forms of `V` and of `V'`.

**`New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads`**（New.Spanning.Frames.Gains）：Let `W` be a cut Bessel function, `p` a head of length j = i + 1 ≤ ϱ, `q` a second sequence of units, `x` a position and `F.groupMeasure` a Haar measure, and let `ξ = (1 / p_i - 1 / q_i) / F.levelUnit` be a unit. Then the square of the L¹ norm `F.formIntegrandL1Norm j p q W x 1` of the form integrand with weight `1` at `x` is at most `(P.kernelBound / P.modulus ξ) ^ card F.FreeIndex` times `Γ.weightedSquareProduct j p q W x`, the product of the second moments of the two correlations with `Γ.floorsConst ^ 3` and the squares of the `F.floorModulus a (p a)⁻¹` over a < j.

## 3. 共有の部分

どの枝にも支配されない New の宣言 2760（小さい枝を含む）。二つ以上の枝から使われる。どの枝の組から届くかで分ける。

| 届く枝の組 | 宣言 | 主な概念 | 主な Lib のフォルダ |
|---|---:|---|---|
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・A：短い形式（張る） | 109 |  | Adelic 203、Weil 179、General 121 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・A：短い形式（張る）・ | 100 |  | Adelic 87、General 74、ClassField 42 |
| C：整な形式は長い・B：十分な形式・ | 95 |  | General 973、Adelic 303、DiscreteSeries 121 |
| A：短い形式（指数）・B：十分な形式・A：短い形式（張る） | 82 |  | Adelic 240、General 231、GLn 20 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・・A：短い形式（張る）・・・ | 77 |  | General 20 |
| C：整な形式は長い・B：十分な形式・・・・・・ | 73 |  | General 395、Adelic 134 |
| C：整な形式は長い・B：十分な形式・・・・・・・・ | 63 |  | General 547、Adelic 39、DiscreteSeries 3 |
| C：整な形式は長い・B：十分な形式・・・・ | 62 |  | General 860、DiscreteSeries 134、Adelic 121 |
| C：整な形式は長い・A：短い形式（指数） | 61 |  | Adelic 217、General 173、Weil 86 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・A：短い形式（張る）・ | 58 |  | General 90、Adelic 36 |
| C：整な形式は長い・B：十分な形式・・・ | 53 |  | General 649、Adelic 52、DiscreteSeries 35 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・・A：短い形式（張る）・ | 51 |  | General 12、Adelic 8、DiscreteSeries 6 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・・A：短い形式（張る）・・ | 49 |  | General 5 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・A：短い形式（張る）・・・・ | 47 |  | General 620、DiscreteSeries 47、Base 1 |
| C：整な形式は長い・A：短い形式（指数）・ | 46 |  | General 183、CM 93、ClassField 3 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・A：短い形式（張る）・・ | 46 |  | General 756、DiscreteSeries 198、Base 2 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・A：短い形式（張る） | 45 |  | General 530、Adelic 313、Weil 100 |
| C：整な形式は長い・B：十分な形式・・・・ | 44 |  | General 383、Adelic 31、DiscreteSeries 17 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・A：短い形式（張る）・・・ | 44 |  | General 677、DiscreteSeries 114、Adelic 3 |
| C：整な形式は長い・B：十分な形式・・ | 44 |  | General 691、Adelic 204、SiegelWeil 146 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・A：短い形式（張る）・ | 43 |  | General 77、DiscreteSeries 5 |
| C：整な形式は長い・A：短い形式（張る） | 42 |  | Adelic 216、General 150、GLn 82 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・A：短い形式（張る）・・・・・ | 41 |  | Weil 234、General 162、CM 86 |
| C：整な形式は長い・B：十分な形式・・・・・・・ | 41 |  | General 325、DiscreteSeries 33、Adelic 24 |
| C：整な形式は長い・B：十分な形式・・・・・・・・ | 41 |  | General 506、Adelic 11 |
| C：整な形式は長い・A：短い形式（指数）・A：短い形式（張る） | 41 |  | Adelic 314、General 102、Weil 49 |
| A：短い形式（指数）・シーソー恒等式・B：十分な形式・A：短い形式（張る）・ | 40 |  | Weil 67、Adelic 65、General 54 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・A：短い形式（張る）・・ | 38 |  | General 52、Adelic 6 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・A：短い形式（張る） | 38 |  | Adelic 91、General 80、Weil 15 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・A：短い形式（張る）・・ | 37 |  | General 515、DiscreteSeries 177、Weil 26 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・A：短い形式（張る）・・・・・ | 36 |  | General 292、DiscreteSeries 4 |
| A：短い形式（指数）・シーソー恒等式・B：十分な形式・A：短い形式（張る） | 36 |  | Adelic 240、General 112、Weil 23 |
| C：整な形式は長い・B：十分な形式・・・・・・・・・ | 35 |  | General 379、Adelic 16、DiscreteSeries 1 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・・・A：短い形式（張る）・・・・・・・・ | 34 |  | General 36、ClassField 21 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・A：短い形式（張る）・・・・・・・ | 33 |  | General 68、Adelic 25、ClassField 14 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・A：短い形式（張る）・ | 30 |  | General 114、GLn 59、DiscreteSeries 37 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・A：短い形式（張る） | 29 |  | General 273、Adelic 116、DiscreteSeries 56 |
| C：整な形式は長い・B：十分な形式・・・・・・・ | 28 |  | General 272、Adelic 28、DiscreteSeries 1 |
| C：整な形式は長い・B：十分な形式・・・・・・・ | 27 |  | General 312、Adelic 5 |
| C：整な形式は長い・B：十分な形式・・ | 24 |  | General 378、Adelic 158、SiegelWeil 54 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・・A：短い形式（張る）・・・・・・・ | 21 |  | General 42、Adelic 1 |
| C：整な形式は長い・A：短い形式（指数）・・・ | 20 |  | General 22、Weil 5、Adelic 2 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・A：短い形式（張る）・・・ | 19 |  | General 153、DiscreteSeries 11 |
| C：整な形式は長い・B：十分な形式・・・・・ | 19 |  | General 220、Adelic 54、DiscreteSeries 15 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・A：短い形式（張る）・ | 18 |  | General 237、DiscreteSeries 23 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・A：短い形式（張る） | 18 |  | General 300、DiscreteSeries 89、GLn 6 |
| C：整な形式は長い・B：十分な形式・・ | 17 |  | General 156、Adelic 20、DiscreteSeries 10 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・A：短い形式（張る）・・・ | 17 |  | General 238、DiscreteSeries 32 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・・・A：短い形式（張る）・・・・・ | 17 |  | General 126、Adelic 16、DiscreteSeries 1 |
| C：整な形式は長い・B：十分な形式・・・・・・ | 17 |  | General 179、DiscreteSeries 26、Adelic 5 |
| C：整な形式は長い・B：十分な形式・・・ | 16 |  | General 177、Adelic 75、DiscreteSeries 23 |
| （どの枝からも届かない：star_inequality が直接使う） | 15 |  | General 7 |
| C：整な形式は長い・B：十分な形式・ | 15 |  | Adelic 103、General 25、Weil 1 |
| C：整な形式は長い・B：十分な形式 | 15 |  | Adelic 22、General 13、DiscreteSeries 10 |
| C：整な形式は長い・B：十分な形式・・・・・・・・・・・ | 15 |  | General 156、Adelic 55、DiscreteSeries 8 |
| C：整な形式は長い・B：十分な形式・・・ | 14 |  | General 188、Adelic 53、SiegelWeil 43 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・・・・A：短い形式（張る）・・・・・・・・ | 14 |  | General 76、DiscreteSeries 20 |
| A：短い形式（指数）・A：短い形式（張る）・ | 13 |  | General 28、Weil 21、Adelic 18 |
| A：短い形式（指数）・A：短い形式（張る） | 13 |  | Adelic 45、General 23、Weil 13 |
| C：整な形式は長い・B：十分な形式・・・・・・・・ | 12 |  | General 88、Adelic 24、DiscreteSeries 2 |
| C：整な形式は長い・B：十分な形式・・・・・ | 12 |  | General 151、Adelic 21、DiscreteSeries 10 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・A：短い形式（張る）・・・・・・ | 11 |  | General 22、Adelic 15、Weil 4 |
| C：整な形式は長い・B：十分な形式・・・・ | 11 |  | General 124、Adelic 27 |
| C：整な形式は長い・A：短い形式（張る）・ | 11 |  | Weil 40、Adelic 28、General 9 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・A：短い形式（張る）・・ | 11 |  | General 24 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・A：短い形式（張る） | 11 |  | Adelic 119、General 47、Weil 26 |
| C：整な形式は長い・B：十分な形式・・・・・・・・・・・ | 10 |  | General 101、Adelic 36、DiscreteSeries 3 |
| C：整な形式は長い・B：十分な形式・・・・・ | 10 |  | General 119、Adelic 29、DiscreteSeries 1 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・・A：短い形式（張る）・・ | 10 |  | General 14、ClassField 2 |
| C：整な形式は長い | 10 |  | Adelic 23、General 6、GLn 3 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・・A：短い形式（張る）・ | 10 |  | DiscreteSeries 9、General 6 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・・・A：短い形式（張る）・・・ | 10 |  | General 92、DiscreteSeries 25、Adelic 1 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・・A：短い形式（張る）・ | 9 |  | General 76、DiscreteSeries 13 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・A：短い形式（張る）・ | 9 |  | General 18、Adelic 7、DiscreteSeries 4 |
| C：整な形式は長い・B：十分な形式・・・・・・・・・ | 9 |  | General 42、Adelic 25 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・A：短い形式（張る）・ | 9 |  | General 115、DiscreteSeries 24 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・A：短い形式（張る）・・・・ | 9 |  | General 66、DiscreteSeries 14 |
| A：短い形式（指数）・B：十分な形式 | 9 |  | Adelic 114、General 59、GLn 14 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・A：短い形式（張る）・ | 9 |  | DiscreteSeries 7 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・A：短い形式（張る）・・・・ | 8 |  | Weil 42、Adelic 21、General 20 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・・・・A：短い形式（張る）・・・・・・・・・ | 8 |  | General 54、DiscreteSeries 10 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・A：短い形式（張る）・ | 8 |  | General 68、DiscreteSeries 27、Weil 6 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・A：短い形式（張る）・ | 8 |  | Adelic 24、LocalGL 4、General 3 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・・・A：短い形式（張る）・・・・・・・ | 7 |  | General 36、Adelic 4 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・・A：短い形式（張る）・・・・・ | 7 |  | General 73、Adelic 14、DiscreteSeries 1 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・・A：短い形式（張る）・・ | 6 |  | General 13 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・A：短い形式（張る）・・・・・・ | 6 |  | Adelic 17 |
| C：整な形式は長い・B：十分な形式・・・・・ | 6 |  | General 37、Adelic 11 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・・A：短い形式（張る）・ | 6 |  | General 1 |
| A：短い形式（張る） | 6 |  | General 3 |
| C：整な形式は長い・B：十分な形式・・・・ | 6 |  | General 85、Adelic 27、SiegelWeil 16 |
| C：整な形式は長い・B：十分な形式・・ | 6 |  | Adelic 55、General 48、GLn 3 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・A：短い形式（張る）・・・・・・・ | 6 |  | General 80、DiscreteSeries 6 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・A：短い形式（張る） | 6 |  | CM 3、General 1 |
| C：整な形式は長い・A：短い形式（指数）・・・ | 6 |  | General 18、Adelic 9、CM 3 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・・A：短い形式（張る） | 6 |  | General 45、DiscreteSeries 12 |
| C：整な形式は長い・A：短い形式（指数）・ | 6 |  | General 29、Weil 16、Adelic 14 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・A：短い形式（張る）・・・・・・ | 5 |  | General 47、DiscreteSeries 1 |
| C：整な形式は長い・B：十分な形式・・・・・・ | 5 |  | General 40、Adelic 12、DiscreteSeries 5 |
| C：整な形式は長い・B：十分な形式・・・ | 5 |  | General 48、Adelic 7 |
| C：整な形式は長い・A：短い形式（張る）・・ | 5 |  | Weil 19、General 13、Adelic 5 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・A：短い形式（張る） | 4 |  | General 14、DiscreteSeries 1 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・A：短い形式（張る）・・ | 4 |  | General 24、Adelic 21、CM 7 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・A：短い形式（張る）・・ | 4 |  | General 52、DiscreteSeries 5 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・・・A：短い形式（張る）・・・・・・ | 4 |  | General 19 |
| C：整な形式は長い・A：短い形式（指数）・・ | 4 |  | General 17、CM 11 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・・・A：短い形式（張る）・・・・・・ | 4 |  | General 14 |
| C：整な形式は長い・A：短い形式（指数）・A：短い形式（張る）・・・・ | 4 |  | General 28 |
| C：整な形式は長い・B：十分な形式・・・・・・・ | 3 |  | General 34、Adelic 6 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・・・A：短い形式（張る）・・ | 3 |  | General 32、DiscreteSeries 15 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・・・A：短い形式（張る）・・・・・・ | 3 |  | General 25、Adelic 7 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・・A：短い形式（張る）・・ | 3 |  | General 4 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・・・A：短い形式（張る）・ | 3 |  | General 27、DiscreteSeries 7 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・A：短い形式（張る）・・ | 3 |  | Adelic 3、General 1 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・A：短い形式（張る）・・ | 3 |  | General 21 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・・A：短い形式（張る）・・・・・ | 3 |  | General 1 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・A：短い形式（張る）・・ | 3 |  | General 29 |
| C：整な形式は長い・B：十分な形式・・・・・・・・・・ | 3 |  | General 44、Adelic 13 |
| C：整な形式は長い・B：十分な形式・・・・・・・・・・・・・・ | 3 |  | General 27 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・A：短い形式（張る）・・・・ | 3 |  | Adelic 1、Weil 1、General 1 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・A：短い形式（張る）・ | 2 |  | Adelic 26、General 4、DiscreteSeries 2 |
| C：整な形式は長い・B：十分な形式・・・・・ | 2 |  | General 25、Adelic 2 |
| C：整な形式は長い・A：短い形式（指数）・A：短い形式（張る）・ | 2 |  | General 9、Adelic 6、Weil 4 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・・・A：短い形式（張る）・・・・・・・・ | 2 |  | General 17、Adelic 13 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・A：短い形式（張る）・ | 2 |  | Adelic 11、General 4、GLn 1 |
| C：整な形式は長い・B：十分な形式・・・・・・・・・ | 2 |  | General 16、Adelic 3 |
| C：整な形式は長い・B：十分な形式・・・・・・・・・ | 2 |  | Adelic 7、General 6 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・・・A：短い形式（張る） | 2 |  | General 18、Adelic 9 |
| C：整な形式は長い・B：十分な形式・・・・・・・・・ | 2 |  | General 26、Adelic 7 |
| C：整な形式は長い・A：短い形式（指数）・・ | 2 |  | Adelic 7、Weil 5、General 3 |
| C：整な形式は長い・B：十分な形式・・・・・・・・・・・・ | 2 |  | General 27、DiscreteSeries 5、Adelic 5 |
| C：整な形式は長い・B：十分な形式・・・・・ | 2 |  | General 3、Adelic 3 |
| C：整な形式は長い・B：十分な形式・・・・・・ | 2 |  | General 8 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・・A：短い形式（張る）・ | 2 |  | General 18、DiscreteSeries 4、Adelic 2 |
| C：整な形式は長い・B：十分な形式・・・・・・・・ | 2 |  | General 31、Adelic 11、DiscreteSeries 2 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・A：短い形式（張る）・ | 2 |  | General 1 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・A：短い形式（張る）・・・・ | 2 |  | General 2、Adelic 1 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・A：短い形式（張る）・・・・・ | 2 |  | General 26 |
| C：整な形式は長い・B：十分な形式・・・・・・・・・・・・ | 2 |  | General 6、Adelic 2 |
| C：整な形式は長い・B：十分な形式・・・・・・・・・・・・ | 2 |  | General 26 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・A：短い形式（張る）・・・ | 2 |  | General 15、DiscreteSeries 3 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・A：短い形式（張る）・・・ | 2 |  | Weil 8、General 6、Adelic 6 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・・A：短い形式（張る）・・・・・・・ | 2 |  | CM 6、General 1 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・・A：短い形式（張る）・・・・ | 1 |  |  |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・ | 1 |  |  |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・A：短い形式（張る）・・ | 1 |  | General 17、Adelic 5、DiscreteSeries 1 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・・・A：短い形式（張る）・・・・・・・ | 1 |  | CM 4、General 1 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・A：短い形式（張る）・ | 1 |  | General 2 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・・A：短い形式（張る）・・・・・ | 1 |  |  |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・A：短い形式（張る）・・ | 1 |  |  |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・・A：短い形式（張る）・・ | 1 |  | General 9、DiscreteSeries 2 |
| C：整な形式は長い・B：十分な形式・・・・・ | 1 |  | General 4 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・・A：短い形式（張る）・・・・ | 1 |  | General 4 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・・A：短い形式（張る）・・ | 1 |  | General 9 |
| C：整な形式は長い・B：十分な形式・・・・ | 1 |  | General 13、Adelic 5 |
| C：整な形式は長い・B：十分な形式・・・・・ | 1 |  | General 5 |
| C：整な形式は長い・A：短い形式（指数）・A：短い形式（張る）・・・ | 1 |  | Adelic 16、Weil 12、General 4 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・A：短い形式（張る）・・ | 1 |  |  |
| C：整な形式は長い・B：十分な形式・・・・・ | 1 |  | General 3、Adelic 2 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・A：短い形式（張る）・ | 1 |  | General 20、DiscreteSeries 5 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・A：短い形式（張る）・・・ | 1 |  | General 2、Adelic 1、Weil 1 |
| C：整な形式は長い・B：十分な形式・・・ | 1 |  | General 12、DiscreteSeries 1 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・・A：短い形式（張る）・・・・・・ | 1 |  |  |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・A：短い形式（張る） | 1 |  |  |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・・A：短い形式（張る）・・・・ | 1 |  | General 3 |
| C：整な形式は長い・B：十分な形式・・・・・・・・・・ | 1 |  | General 3、Adelic 2 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・・・・A：短い形式（張る）・・・・・・・・・・ | 1 |  | General 9、DiscreteSeries 2 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・ | 1 |  |  |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・・A：短い形式（張る）・・ | 1 |  | General 1 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・A：短い形式（張る）・ | 1 |  | Adelic 2、General 2、LocalGL 1 |
| C：整な形式は長い・B：十分な形式・・・・・・・・・・・・・ | 1 |  | General 12 |
| C：整な形式は長い・B：十分な形式・・・・・・A：短い形式（張る）・・ | 1 |  | General 4、ClassField 1 |
| B：十分な形式・A：短い形式（張る） | 1 |  |  |
| C：整な形式は長い・B：十分な形式・・・ | 1 |  | Adelic 4、General 4、SiegelWeil 3 |
| C：整な形式は長い・A：短い形式（指数）・シーソー恒等式・B：十分な形式・・・・・A：短い形式（張る）・・・・・・・・ | 1 |  |  |
| C：整な形式は長い・B：十分な形式・・・・ | 1 |  | General 4 |
| C：整な形式は長い・A：短い形式（指数）・B：十分な形式・・・・・・・・A：短い形式（張る）・・・ | 1 |  | General 3 |

## 4. 枝と共有の部分の間の辺

支配木の性質から、外から枝の中へ入る辺は、枝の頂点へのものしか無い。枝から共有の部分へ出る辺の本数：

| 枝 | 共有の部分への辺 | 他の枝の頂点への辺 |
|---|---:|---:|
| C：整な形式は長い | 25033 | 10 |
| A：短い形式（指数） | 5061 | 4 |
| シーソー恒等式 | 3649 | 0 |
| B：十分な形式 | 3394 | 10 |
|  | 1531 | 2 |
|  | 1320 | 0 |
|  | 166 | 0 |
|  | 650 | 5 |
|  | 1322 | 4 |
|  | 715 | 3 |
|  | 179 | 0 |
|  | 1246 | 1 |
|  | 76 | 0 |
|  | 544 | 2 |
|  | 408 | 0 |
|  | 655 | 3 |
| A：短い形式（張る） | 1037 | 1 |
|  | 244 | 0 |
|  | 296 | 1 |
|  | 298 | 1 |
|  | 250 | 2 |
|  | 267 | 3 |
|  | 277 | 0 |
|  | 114 | 0 |
|  | 51 | 0 |
|  | 97 | 0 |
|  | 238 | 0 |
|  | 177 | 1 |
|  | 40 | 1 |
|  | 126 | 0 |
|  | 377 | 0 |
|  | 127 | 0 |
|  | 180 | 0 |
|  | 200 | 1 |
|  | 49 | 0 |
|  | 87 | 0 |
|  | 113 | 0 |
|  | 9 | 0 |
|  | 128 | 0 |
|  | 215 | 0 |
|  | 172 | 2 |

## 5. 枝の頂点どうしの関係

`New.star_inequality` が直接使う枝：C：整な形式は長い（`New.Data.integral_forms_long`）、A：短い形式（指数）（`New.Data.indexLe_normalizedPoincare`）、B：十分な形式（`New.Data.enough_forms`）、A：短い形式（張る）（`New.Data.span_short_integralRamified_eq_top`）。
ほかの枝は、二つ以上の枝から使われるので、支配木では `star_inequality` の直下に出る（道具の枝）。

| 枝の頂点 | この頂点を直接使う宣言 | その枝から届く他の枝の頂点（推移的に簡約） |
|---|---|---|
| C：整な形式は長い | `New.star_inequality` | 、、、、 |
| A：短い形式（指数） | `New.star_inequality` | 、、、シーソー恒等式、 |
| シーソー恒等式 | `New.Data.exists_lowerChain_poincare_eq`、`New.Data.seesawConst` |  |
| B：十分な形式 | `New.star_inequality` | シーソー恒等式、、 |
|  | `New.Filling.enorm_amplitudeSum_sq_le`、`New.Filling.linkSecondMoment_le_of_le_meetNorm` | 、 |
|  | `New.Filling.sum_termSize_mul_inSameLinkClass_le`、`New.Filling.sum_termSize_mul_not_inSameLinkClass_le` |  |
|  | `New.DiscreteSeries.IsSteep.stationaryBesselPoint_spec`、`New.DiscreteSeries.IsSteep.stationaryPeriodPoint_spec` |  |
|  | `New.Data.besselSystem_spec`、`New.Data.filling`、`New.Data.poincareAt_besselPoint_besselForm`、`_private.New.Spanning.Unfolding.FillingAdmissible.0.New.Data.gradedLatticeBasis_filling_eq` | 、、、、 |
|  | `New.Data.isNearIsometry_e₀_comp_scaledPoincare`、`New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` | 、 |
|  | `New.Filling.isLatticeOfRank_and_pairDiscriminant_le`、`New.Filling.torsionIndex_mul_discriminant_commonPart_le` | 、 |
|  | `New.Data.hasNormalForm_resolutionForms_atRoot`、`New.Parameters.hasNormalForm_jetSeries_atRoot` |  |
|  | `New.Data.hasAmplitudeBlocks_scaledPoincare`、`New.Data.isNearIsometry_e₀_comp_scaledPoincare`、`New.Data.poincareAt_besselPoint_besselForm`、`New.Data.poincare_eq_poincareMap_comp`、`New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` | 、 |
|  | `New.DiscreteSeries.IsSteep.stationaryBesselMatrices_spec`、`New.DiscreteSeries.IsSteep.stationaryMatrices_even` |  |
|  | `New.Filling.secondMoment_compl_besselS_le`、`New.Filling.secondMoment_fixer_isOpenElement_le`、`New.Filling.secondMoment_fixer_univ_le` | 、 |
|  | `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le`、`New.Floors.IsCutBessel.formConst_mul_lintegral_le` | 、 |
|  | `New.Data.finrank_targetForms_ne_zero`、`New.Data.isSpread_goodPoincare` | 、、、 |
| A：短い形式（張る） | `New.star_inequality` | 、、シーソー恒等式、 |
|  | `New.Filling.integral_classCutoff_eq_unipotentCovolume`、`New.Filling.lintegral_classCutoff_mul_prod` |  |
|  | `New.Parameters.hasNormalForm_jetSeries_atRoot`、`New.Parameters.norm_jet_jetSeries_le_one` |  |
|  | `New.Data.besselSystem`、`New.Data.besselSystem_spec` | 、 |
|  | `New.Filling.IsNearPairOverAgreeingBlock.pairDiscriminant_sq_le`、`New.Filling.sum_termSize_mul_inSameLinkClass_le` |  |
|  | `New.Floors.IntegralPlace.IsLargeLatticeData.enorm_floorForm_le`、`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_formMajorant_ne_top`、`New.Floors.IntegralPlace.IsLargeLatticeData.setLIntegral_compl_congruenceSubgroup_le_pow` | 、、 |
|  | `New.Filling.exists_hasLevelLifts_linkDiscSq_le`、`New.Filling.isotropicRowsIndex_mul_torsionIndex_ne_zero` |  |
|  | `New.Data.besselSystem`、`New.Data.besselSystem_spec` |  |
|  | `New.Data.mainSecondMoment_div_identitySecondMoment_mem_Icc`、`New.Filling.card_reducedImage_besselS` |  |
|  | `New.Filling.IsFillingData.vectorFixerOnPlaces_spec`、`New.Filling.sum_norm_reducedCharMean_sq_le`、`New.Filling.sum_norm_sum_cosetAmplitude_sq_le` |  |
|  | `New.Data.levelFrame_spec`、`New.Data.shortPairedOrbit_spec`、`New.Parameters.squareFrameVector_spec` |  |
|  | `New.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`、`New.Rows.norm_modKernelScale_mul_modKernelStdSpace_le` |  |
|  | `New.Parameters.norm_jet_jetSeries_le_pow`、`New.Rows.norm_modKernelScale_mul_modKernelStdSpace_le_one` |  |
|  | `New.Filling.enorm_amplitudeSum_le_orbitBound_top`、`New.Filling.lintegral_boxCutoff_le_of_average`、`New.Filling.measurable_classCutoff`、`New.Filling.mem_frameBox_of_classCutoff_ne_zero`、`New.Filling.tsum_classCutoff_eq_one` |  |
|  | `New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark`、`New.Data.localSourceModule_spec`、`New.Data.weylNormSq_compositeLift_le` |  |
|  | `New.Floors.Gauge.lintegral_indicator_le_of_section`、`New.Floors.Gauge.sq_lintegral_le_mul_lintegral`、`New.Floors.Gauge.sq_lintegral_mul_comp_weylElem_inv_le_of_section` |  |
|  | `New.LValueData.map_trivialLift`、`New.Parameters.norm_jet_translate_le` |  |
|  | `New.Filling.isLatticeOfRank_pairLattice`、`New.Filling.pairDiscriminant_sq_le` |  |
|  | `New.Floors.IntegralPlace.IsLargeLatticeData.hasDeepVector_of_notMem_congruenceSubgroup`、`New.Floors.IntegralPlace.IsLargeLatticeData.smallStableProductIndices_nonempty` |  |
|  | `New.Filling.HasCellRank.finrank_link_inf_eq_add_two`、`New.Filling.HasCellRank.finrank_link_inf_le`、`New.Filling.le_finrank_commonLink_add`、`New.Filling.termDisc_eq_zero_iff_of_link_eq` |  |
|  | `New.Floors.IntegralPlace.IsLargeLatticeData.hasDeepVector_of_notMem_congruenceSubgroup`、`New.Floors.IntegralPlace.IsLargeLatticeData.smallStableProductIndices_nonempty`、`New.Floors.IsCutBessel.realDepthIndices_nonempty` |  |
|  | `New.CMLattice.exponentFrobeniusTail_spec`、`New.CMLattice.exponentLeadingCoeff` |  |
|  | `New.Floors.Gauge.formMajorant_sq_le_of_hasDeepVector`、`New.Floors.Gauge.formMajorant_zero_sq_le_of_hasDeepVector` |  |
|  | `New.Data.charpoly_heckeOnGood_eq`、`New.Data.finrank_goodForms_inf_eigenPart_eq`、`New.Data.targetDim_eq_finrank_goodForms_spaceW` |  |
|  | `New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_formIntegrandL1Norm_sq_le`、`New.Floors.IsCutBessel.norm_floorForm_heads_le` |  |

## 6. 大きい枝の中（支配木で二段下まで）

各行は、その枝の中で支配する宣言が 10 以上のもの。数は支配する New の宣言の数（自身を含む）。主張は docstring の先頭。

### C：整な形式は長い：`New.Data.integral_forms_long`（4387）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div` | 3083 | Determinant.Twist.LongForms | **Single lifts at good twists.** There is a family of `m`-fold twists `ξ_ι = θ ι`, one for each prime `l` and `ι : ℂ ≃ ℚ̄_l`, with small ratios such that for `1 ≤ j ≤ m` the family `Z_j(1) / Z_j(ξ_ι ^ j)` has height at m… |
| 2 | `New.exists_isRegularFamily` | 1883 | Congruences.FitTwistsExist | **Twists with few congruences.** All data `D` have a regular family of `m`-fold twists `θ κ`, one for each pair `κ` of a prime `ℓ` and an isomorphism `ℂ ≃ ℚ̄_ℓ`. The modulus of `θ κ` is prime to `ℓ`. |
| 2 | `New.Data.heightLe_liftDeterminant_ratio` | 935 | OneLift.ComparisonHeights.LiftVolumeHeight | The cost of one lift: for a family of twists `ξ_ι = θ ι` as in `IsRegularFamily`, the ratio `Z_j (1) / Z_j (ξ_ι ^ j)` has height at most `d k (log b · denominatorBudget - directionAmount)`. Here `d = D.targetDim` is the … |
| 2 | `New.Exchange.exists_classSum_eq_thetaIntegral_up_to_scale` | 29 | OneLift.ComparisonOperator.ExplicitMatching | Exchange a multiple of the class sum for `I_a` with the integral over `[U(V')]`. The ranks are `n = m + l = b + a`, `m = p + a`, `b = p + l`, `a = b + 2*gap`, and `2*l + 2 ≤ n`. The spaces `W` and `V'` each have `l` nega… |
| 2 | `New.LValueData.inner_trivialLift_self_eq_L` | 16 | OneLift.HeckeValues.CharacterLiftNorm | The squared norm of the lift `X.trivialLift`. Here `X` consists of chosen and twist places, row lengths, and a character `μ = X.u1Char` of `U(1)(𝔸)` of weight `-(X.rowLength τ + k)` at each infinite place `τ`, whose tame… |
| 2 | `New.Rows.modKernelScale_spec` | 11 | UpperBound.Kernels.DefiniteKernelSize | Integrality and size of the theta kernels `modKernelStdSpace` of the standard definite spaces `I_L`, `I_N` over the field `D.E` of the data `D`, built from a function `Ψ` on matrices modulo `𝔪` and a polynomial `Q` homog… |
| 1 | `New.Data.exists_span_isAuxiliaryForm_eq_top` | 522 | Determinant.Twist.LongForms | **Auxiliary forms.** There are an integer `e` and numbers `γ ϑ ≠ 0`, for the `m`-fold twists `ϑ`, such that `γ 1 = 1`, the absolute value of `γ ϑ` is the norm `ϑ.normQ` of the modulus of `ϑ` to the power `e / 2` times th… |
| 2 | `New.Data.span_short_lifts_eq_top` | 164 | Determinant.AuxiliaryForms.SpanningForms | Short forms with integral lifts span the forms of principal level, for the given period transfer factors. Rewritten from `New.Data.exists_span_short_lifts_eq_top`. |
| 2 | `New.Data.exists_transfersPeriods_first_last` | 132 | Determinant.AuxiliaryForms.DiagonalTurns | There are numbers `c ϑ ≠ 0` whose absolute value is the product over `i, j < m` of `turnRatio i j ϑ`, up to a constant and a power of `Nm Q`, with `Q` the modulus of the twist `ϑ`, such that path data `Ψ'` on the first p… |
| 2 | `New.Data.isBranchingPairing_lastPathBranching` | 17 | Determinant.AuxiliaryForms.LastPath | The matrix `lastPathBranching` is a branching pairing for the weights and parameters at the nodes `(true, m, m)` and `(false, m, m)`. Rewritten from `New.Exchange.exists_isBranchingPairing`. |
| 2 | `New.Data.exists_firstPathPeriodTransfer` | 11 | Determinant.AuxiliaryForms.SpanningForms | The analytic period transfer provides the factors and the proportionality at the restriction point. Rewritten from `New.Data.exists_integral_lowerChainUpTo_eq_lastPathPeriod`. |
| 2 | `New.Data.isPathDatum_firstPathDatum` | 11 | Determinant.AuxiliaryForms.GridFirstColumns | Put `m = D.m`. The function `Ψ⁰ = firstPathDatum ϑ`, the weighted sum of the translates of the indicator `firstPointDatum`, is a path datum on the first path, the edges from `(z, 0, i)` to `(z, 0, i + 1)` with `i < m`. I… |
| 1 | `New.Exchange.exchange_identity` | 264 | Determinant.Exchange.TheoremForPartners | Let `W`, `V`, `V'` have ranks `｜n｜ = ｜b｜ + ｜a｜` (split by `σ`), `｜a｜ = ｜b｜ + 2e`, `｜b｜`. Let `W` have as many negative signs `q` as `V` and `V'` together, with `2q + 2 ≤ ｜n｜ ≤ 2 μ + 2q`, and let `v` be a real Schwartz ve… |
| 2 | `New.Exchange.exchange_theorem` | 259 | Determinant.Exchange.TheoremForPartners | Let `W`, `V`, `V'` have ranks `｜n｜ = ｜b｜ + ｜a｜` (split by `σ`), `｜a｜ = ｜b｜ + 2e` and `｜b｜`. Let `W` have as many negative signs `q` as `V` and `V'` together, with `2q + 2 ≤ ｜n｜`. Let the weights satisfy `｜n｜ ≤ 2 μ + 2q`,… |
| 1 | `New.Data.heightLe_chainDeterminant_one_div` | 99 | Determinant.Twist.LongForms | **The inverse ratio.** Let the family of `m`-fold twists `ξ_ι = θ ι`, one for each `ι : ℂ ≃ ℚ̄_l`, have small ratios, and suppose that for `1 ≤ j ≤ m` the family `D.liftDeterminant 1 j / D.liftDeterminant ξ_ι j` of quoti… |
| 2 | `New.Data.exists_chainDeterminant_one_div_eq` | 93 | Determinant.Twist.LongForms | The inverted factorisation of the Gram determinant `D.chainDeterminant ϑ` of the lift `D.Θ ϑ`: for an integer `e` independent of the `m`-fold twist `ϑ`, the quotient `D.chainDeterminant 1 / D.chainDeterminant ϑ` is the p… |
| 1 | `New.Data.exists_isTriangle` | 70 | Determinant.Chain.ChainNorms | There are linear maps `d`, the descents, from `(i, n + 1)` to `(i + 1, n)` with the following properties. With the theta lifts `triangleLift` from `(i, n)` to `(i, n + 1)`, the group orders `triangleGLCard` as weights an… |
| 2 | `New.Data.exists_triangleTransposedLift_adjoint_comm` | 31 | Determinant.Chain.ChainNorms | The second commutation relation in adjoint form, in the triangle `z = false` (the twisted one), for `i + n + 1 < D.m`, the number of lifts of the data `D`. The transposed lifts `triangleTransposedLift` go from `(i, j + 1… |
| 1 | `New.Exchange.one_square_identity_of_isEdgeFamily` | 46 | Determinant.Exchange.OneSquare | The case of `New.Exchange.equivariant_and_exists_sum_eq_of_areMatched` in which the characters of `[U(1)]` come from two families `a`, `b` indexed by finite types: `a` on the pairs `(U₁, V)` and `(V', U₂)`, `b` on `(U₂, … |
| 2 | `New.Exchange.equivariant_and_exists_sum_eq_of_areMatched` | 43 | Determinant.Exchange.OneSquare | One square: two ways to lift forms from `U₁` to `U₂`, through `V` or through `V'`, transform by the same character and agree on matched functions up to a constant. Let `E` be a CM field with Weil data, which fix a splitt… |
| 1 | `New.TwistedLattice.covolume_add_index_nonneg` | 19 | Reduction.Lattices.TwistedLattice | **A twist for each prime.** Let `L` be a twisted lattice on `V` with maps `Θ_ξ = L.lift ξ`, all injective. Let `y_1, …, y_n, z_1, …, z_n'` be a basis of `V`, and let `ξ_ι = θ ι` be allowed at the prime of `ι`. Suppose th… |
| 1 | `New.Data.triangleFirstLiftRallis_spec` | 15 | Determinant.Chain.TriangleLifts | Injectivity and inner product formula for `a = triangleFirstLift z ϑ i`, which copies a form from the corner `(0, 0)` of the triangle `z` to `(i, 0)` and lifts it to `(i, 1)`. Here `i < D.m`, the number of lifts of the d… |
| 1 | `New.Data.fitsParams_descentPair` | 11 | UpperBound.Objects.Rows | The doubled parameter 2ς = `D.paramW` on W_j fits the j-th descent pair (W_j, V_j), that is: * it corresponds to the doubled parameter `paramV` on V_j; * at every infinite place, `numbering c` is the position, counted fr… |
| 2 | `New.Data.paramsCorrespond_descentPair` | 10 | UpperBound.Objects.Rows | Let `ϑ` be a tame character and 1 ≤ j ≤ m. The doubled parameter 2ς = `D.paramW` on W_j (signs `D.signsW j`) and the doubled parameter `paramV` of the j-th descent pair `D.descentPair ϑ j` on V_j (all signs +) correspond… |

頂点の直下のうち、支配する宣言が 10 未満のもの：218 個（計 257 宣言）。

### A：短い形式（指数）：`New.Data.indexLe_normalizedPoincare`（987）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.Data.indexLe_of_mem_image_normalizedPoincare` | 982 | Reduction.ShortAndEnough | Fix `s` in the finite group `D.chosenGL`. A finite family `y` of target forms `s 𝔭 φ = D.normalizedPoincare s φ`, with each `φ` a ramified source form integral at every `ι`, has logarithmic index at most `δ = dim src · 2… |
| 2 | `New.Data.localRamifiedSourceModule_spec` | 965 | Reduction.ShortAndEnough | Fix a prime `l` and an `l`-adic place of `ℂ`, with valuation ring `𝒪 = embValRing`. Let `gain_l = D.gain l` be the divisibility asked of the chain of lifts at `l`, and `err_l = D.divisibilityError l` the error allowed in… |

頂点の直下のうち、支配する宣言が 10 未満のもの：1 個（計 4 宣言）。

### シーソー恒等式：`New.Data.seesaw_identity`（493）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.Data.seesaw_identity_atCutScale` | 189 | UpperBound.Seesaw.SeesawIdentity | The seesaw identity with a supplied coefficient for the lower chain. Rewritten from `New.Data.seesaw_identity`. |
| 2 | `New.Data.gluedVacuumScale_seesawDatum_spec` | 172 | UpperBound.Seesaw.SeesawIdentity | The tensor `φ_ξ = seesawDatum ϑ` of data for the upper chain is a combination of translated vacuum data, with bounds. There is one number `C` as follows for every tame character `ϑ`. Let `ϑ.Q` be its modulus, a finite se… |
| 2 | `New.Data.isInvariant_seesawDatum` | 12 | UpperBound.Seesaw.SeesawIdentity | The tensor `φ_ξ = seesawDatum ϑ` of finite data for the chain of lifts `X_0 → ⋯ → X_m`, where `ϑ` is a tame character and `m = 2 ϱ + 2`, is jointly invariant for `ϑ` (`IsInvariant`): it is fixed by every tuple `b` with `… |
| 1 | `New.Data.exists_lowerChainUpTo_poincareAt_eq` | 146 | UpperBound.Seesaw.SeesawIdentity | Fix an archimedean point `g` of `U(Y_0)` and a linear form `t`, and let `m = 2 ϱ + 2`. There is a number `c₀` such that, for every tame character `ϑ` and every ramified source form `φ` on `X_0`, the `m` lifts along `Y_0,… |
| 2 | `New.Data.lowerChainCutScale_spec` | 104 | UpperBound.Seesaw.SeesawIdentity | The outer integrals of the seesaw, one at a time. Let `t` be a linear form on the values of forms on `X_0`, `g` an archimedean point of `U(Y_0)`, `k ≤ 2 ϱ + 1`, `Y` a grading of `Y_{k+1}` with a string of `s = 2 ϱ + 1 - … |
| 2 | `_private.New.UpperBound.Seesaw.UnfoldingStages.0.New.Data.unfoldStage_eq_doubleIntegral_of_sourceFn` | 16 | UpperBound.Seesaw.UnfoldingStages | The even unfolding step is the double integral of the given source coefficient. Rewritten from `New.Data.exists_unfoldStage_eq_algFormCoeff_of_sourceFn`. |
| 1 | `New.Data.exists_isStageCut` | 12 | UpperBound.Seesaw.Cut | For every `j ≤ 2 D.ϱ + 1` there is a finite set `T` of classes of `Gf D.E (D.Y j)` modulo `levelY ϑ j` with `IsStageCut ϑ j hj T`. Let `R_j` be the finite Bessel subgroup `(D.gradingY j hj).besselFin`, and let `stdLevel`… |

頂点の直下のうち、支配する宣言が 10 未満のもの：122 個（計 145 宣言）。

### B：十分な形式：`New.Data.enough_forms`（448）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.Data.exists_le_finrank_iSup_range_normalizedPoincare` | 446 | Reduction.ShortAndEnough | There is a set `t` of elements of the finite group `D.chosenGL = ∏ GL_r(𝔽_w)` (product over the chosen places `w` above the two level primes) with `#t · dim src ≤ 5 d_T log (1 + 2 b²)` such that the spaces `s 𝔭 src`, `s … |
| 2 | `New.Data.isSpread_goodPoincare` | 435 | Spanning.SecondMoment.SpanningTheorem | **One translate.** For `s` in the finite group `Ḡ = D.chosenGL`, the map `D.goodPoincare s` is `#Ḡ · e₀ s Π`: the unscaled Poincaré map `Π = D.poincare` from the source forms `D.SourceForm` to the forms on `Y₀`, then the… |

頂点の直下のうち、支配する宣言が 10 未満のもの：1 個（計 1 宣言）。

### ：`New.Filling.enorm_amplitudeSum_mul_le`（368）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.Filling.enorm_amplitudeSum_le_tsum_termSize` | 367 | Spanning.RemainingTerms.Size | **Size.** Let `S` be admissible filling data of shape `𝔰` over a CM field `E` with a primitive root of unity of order 5040. The set `Γ* = S.remainingTerms` consists of the rational `γ` with `𝗀(γ) = S.termDisc γ ≠ 0`, and… |
| 2 | `New.Filling.enorm_amplitudeSum_le_orbitBound` | 365 | Spanning.RemainingTerms.Size | Write `D_l(γ)` for the leading minors of the matrix of products of the frame with its image under `γ`, `𝗀 = ｜D_{ϱ+1}｜² - N² ｜D_ϱ｜²`, and `f` for the number of infinite places. Let `T` be stable under the rational unipote… |

頂点の直下のうち、支配する宣言が 10 未満のもの：0 個（計 0 宣言）。

**A＋B について**：Lean では A と B を一つの定理 `exists_family_covolumeSq_le` にまとめている（`New/Main.lean` の冒頭のコメント）。全部の辺の見方では、B の `Data.enough_forms` 自身が支配するのは 2 宣言だけで、B が使う filling とシーソー恒等式は C からも届くので枝の外に出る。存在定理を `choose` する辺と `finrank_rows_ne_zero` の辺を除くと、それらも A＋B の枝に入る（`edge-kinds.md`）。

