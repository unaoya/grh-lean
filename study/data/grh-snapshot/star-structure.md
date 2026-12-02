# `New.star_inequality` から Lib に着くまで：New の中の依存の構造

生成：`study/tools/star_structure.py`。機械の集計。枝の役割の名前（A・B・C など）は GUIDE と `New/Main.lean` の冒頭のコメントによる。

## 1. 規模

- `New.star_inequality` から New の中だけをたどって届く New の宣言：11544
- New の葉（New の宣言を一つも使わず、Lib と Mathlib だけを使う）：1401
- Lib を直接使う New の宣言：9241（80%）。Lib との境は下の端ではなく、全体に広がっている
- New の中での高さ（New の葉まで下る最長の段数）：`New.star_inequality` が 64

## 2. 枝

支配木で `New.star_inequality` の直下にある枝（New の宣言 10 以上）。枝の中の宣言は、その頂点の証明のためだけにある。

各列：**頂点**＝枝の中の New の宣言の数（頂点を含む。枝は、この頂点を頂点とする部分グラフ）。**中の辺**＝枝の中の宣言どうしの辺。**New へ**＝枝から枝の外の New の宣言（共有の土台など）への辺の本数／相手の宣言の数。**Lib へ**＝枝から Lib の宣言への辺の本数／相手の宣言の数。**深さ**＝頂点から New の辺だけを下って New の葉に着くまでの最長の段数（道は枝の外も通る）。主定理から使われる宣言の中では、枝の外から枝の中へ入る辺は、頂点へのものしか無い。

| 枝の頂点 | 役割 | 頂点 | 中の辺 | New へ（辺／相手） | Lib へ（辺／相手） | 深さ | 主な概念 | 主な Lib のフォルダ（辺） |
|---|---|---:|---:|---:|---:|---:|---|---|
| `New.Data.integral_forms_long_of_targetIndexNorm_le` |  | 4736 | 28574 | 22784／618 | 71923／3372 | 63 |  | Adelic 19879、General 18100、PadicHodge 13288、Weil 8523 |
| `New.Data.exists_targetMinorCoordinates_projectedPoincare` |  | 1099 | 5573 | 5554／406 | 5176／518 | 58 |  | General 2482、Adelic 1808、Weil 597、ClassField 143 |
| `New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le` |  | 613 | 1639 | 4286／577 | 10131／609 | 51 |  | General 6393、Adelic 2056、DiscreteSeries 1225、SiegelWeil 401 |
| `New.Data.seesaw_identity` | シーソー恒等式 | 483 | 1914 | 3462／218 | 7766／734 | 52 |  | Adelic 3167、Weil 2552、General 1959、ClassField 58 |
| `New.BesselSeriesData.enorm_amplitudeSum_mul_le` |  | 373 | 1152 | 1556／239 | 5108／307 | 40 |  | General 3921、DiscreteSeries 1022、Adelic 165 |
| `New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le` |  | 200 | 427 | 1339／192 | 2586／195 | 40 |  | General 1997、Adelic 551、DiscreteSeries 36、SiegelWeil 2 |
| `New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective` |  | 195 | 410 | 166／36 | 629／111 | 19 |  | General 433、DiscreteSeries 187、Adelic 9 |
| `New.Data.hasAmplitudeBlocks_scaledPoincare` |  | 81 | 157 | 1325／224 | 2574／276 | 49 |  | General 1278、Adelic 859、Weil 268、DiscreteSeries 169 |
| `New.BesselSeriesData.nonempty_linkComplementLattice` |  | 75 | 134 | 712／173 | 1080／106 | 32 |  | General 857、Adelic 212、DiscreteSeries 11 |
| `New.Data.besselSystem` |  | 73 | 123 | 515／174 | 1366／203 | 37 |  | General 836、DiscreteSeries 427、Weil 61、Adelic 42 |
| `New.Data.instHasLevelAndSizeBoundsEFilling` |  | 54 | 104 | 1262／202 | 472／107 | 46 |  | General 289、Adelic 148、DiscreteSeries 19、SiegelWeil 8 |
| `New.Parameters.hasNormalForm_atRoot` |  | 53 | 85 | 176／63 | 475／101 | 24 |  | General 291、CM 178、Adelic 6 |
| `New.DiscreteSeries.IsSteep.stationaryMatrices_spec` |  | 52 | 141 | 76／18 | 34／12 | 8 |  | General 21、DiscreteSeries 13 |
| `New.Floors.Gauge.lintegral_le_of_shells` |  | 49 | 89 | 408／112 | 887／111 | 23 |  | General 736、DiscreteSeries 150、Base 1 |
| `New.Data.isNearIsometry_e₀_comp_scaledPoincare` |  | 39 | 70 | 657／198 | 777／122 | 50 |  | General 471、Adelic 246、SiegelWeil 25、DiscreteSeries 23 |
| `New.BesselSeriesData.lintegral_classCutoff_eq_unipotentCovolume` |  | 38 | 100 | 244／48 | 682／103 | 30 |  | General 549、Adelic 83、DiscreteSeries 50 |
| `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` |  | 37 | 78 | 307／61 | 408／114 | 44 |  | Weil 157、General 115、Adelic 87、CM 45 |
| `_private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.BesselSeriesData.sqrt_secondMoment_compl_besselS_le_add_sqrt` |  | 37 | 45 | 410／134 | 517／75 | 43 |  | General 451、Adelic 43、DiscreteSeries 23 |
| `New.BesselSeriesData.exists_isFillingData` |  | 36 | 58 | 109／44 | 978／202 | 19 |  | General 487、Adelic 326、SiegelWeil 91、DiscreteSeries 55 |
| `New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` |  | 35 | 40 | 900／237 | 427／125 | 52 |  | Adelic 233、General 165、Weil 26、GLn 2 |
| `New.BesselSeriesData.pairDiscriminant_sq_le` |  | 30 | 58 | 252／78 | 372／44 | 36 |  | General 335、Adelic 36、Base 1 |
| `New.BesselSeriesData.exists_lifts_linkDiscSq_le` |  | 28 | 52 | 276／66 | 494／86 | 26 |  | General 392、Adelic 92、DiscreteSeries 10 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le` |  | 27 | 54 | 270／84 | 597／76 | 24 |  | General 369、Adelic 118、SiegelWeil 81、DiscreteSeries 29 |
| `New.Parameters.norm_jet_le_of_isVacuumCombination` |  | 21 | 23 | 186／48 | 384／153 | 43 |  | Weil 172、Adelic 113、General 86、ClassField 13 |
| `New.BesselSeriesData.card_reducedImage_besselU` |  | 20 | 35 | 50／20 | 170／36 | 16 |  | General 138、Adelic 31、DiscreteSeries 1 |
| `New.Parameters.pairedOrbitLength_spec` |  | 20 | 24 | 237／65 | 129／42 | 32 |  | General 72、Adelic 29、Weil 26、ClassField 2 |
| `New.Parameters.norm_jet_jetSeries_le_one` |  | 20 | 29 | 54／31 | 198／80 | 45 |  | General 85、CM 84、Adelic 14、ClassField 8 |
| `New.BesselSeriesData.isBoxPartitionOfUnity_reducedIndicator` |  | 17 | 24 | 126／62 | 264／79 | 27 |  | General 210、Adelic 35、DiscreteSeries 19 |
| `New.BesselSeriesData.UnipotentCharAgreesOnConjugateIntersection.hasCellRank_of_add_finrank_eq` |  | 17 | 22 | 161／63 | 258／45 | 29 |  | General 235、Adelic 19、DiscreteSeries 3、Base 1 |
| `New.Data.le_finrank_ramifiedSourceForm` |  | 16 | 26 | 198／45 | 143／46 | 40 |  | Adelic 95、General 40、Weil 8 |
| `New.Floors.Gauge.lintegral_mul_invDepthWeight_le` |  | 16 | 20 | 131／55 | 350／80 | 17 |  | General 257、DiscreteSeries 92、Adelic 1 |
| `New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` |  | 16 | 23 | 350／95 | 135／41 | 46 |  | Weil 55、General 54、Adelic 26 |
| `New.BesselSeriesData.isLatticeOfRank_and_pairDiscriminant_le` |  | 14 | 15 | 196／83 | 262／54 | 33 |  | General 226、Adelic 30、DiscreteSeries 6 |
| `New.Parameters.exists_isJetConjugation` |  | 13 | 13 | 168／44 | 185／77 | 36 |  | Weil 91、Adelic 36、General 34、CM 24 |
| `New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts` |  | 13 | 20 | 49／19 | 187／42 | 9 |  | General 123、Adelic 38、SiegelWeil 22、DiscreteSeries 4 |
| `New.BesselSeriesData.HasCellRank.finrank_preimageX₀UnderLinkIsometry_add_sub` |  | 12 | 12 | 87／36 | 166／23 | 29 |  | General 158、Adelic 7、DiscreteSeries 1 |
| `New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts` |  | 11 | 14 | 113／42 | 151／26 | 11 |  | General 139、DiscreteSeries 12 |
| `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` |  | 11 | 19 | 48／46 | 40／36 | 31 |  | Adelic 23、General 12、Weil 5 |
| `New.Data.trace_heckeOnGood_eq` |  | 11 | 14 | 215／65 | 141／54 | 34 |  | Adelic 105、General 26、DiscreteSeries 10 |
| `New.CMLattice.exponentCongruenceCoeff_spec` |  | 11 | 18 | 33／14 | 100／30 | 11 |  | CM 51、General 49 |
| `New.Data.compositeLiftLogError_le_errorUnit` |  | 11 | 10 | 337／117 | 18／15 | 32 |  | General 11、Adelic 7 |
| `New.CMLattice.negLogThetaFrobeniusQuotient_spec` |  | 11 | 11 | 9／4 | 164／65 | 5 |  | General 83、CM 81 |
| `New.Parameters.instWeilDataE` |  | 10 | 17 | 104／33 | 39／29 | 25 |  | General 27、Adelic 6、ClassField 5、Weil 1 |
| `New.Floors.Gauge.floorCorrelationL1Norm_sq_le_of_deep` |  | 10 | 12 | 128／54 | 197／38 | 16 |  | General 172、DiscreteSeries 25 |
| `New.exists_few_translates_finrank_map_ge` |  | 10 | 14 | 15／11 | 10／4 | 7 |  | General 10 |

**`New.Data.integral_forms_long_of_targetIndexNorm_le`**（New.LowerBound.TheoremC）：Theorem C. For a linearly independent family of length `n`, suppose the coordinates define the target lattice at each allowed twist and its full-family minor norm is bounded by `p ^ e p`. Suppose the conjugate Gram determinants have norm at most `exp c` and `∑ p ∈ U, e p * log p ≤ δ` holds on every finite prime set `U` containing `S`. Then the target dimension times the main amount after the lift and chain errors is at most `c + 2 * δ` plus the codimension times the sum of the auxiliary form norm and inverse scalar log bounds.

**`New.Data.exists_targetMinorCoordinates_projectedPoincare`**（New.UpperBound.ProjectedPoincareLocalBounds）：A choice of coordinates depending only on the rational prime and the twist. In these coordinates Theorem A(b) bounds the target minors by the source colength and the global gain exponent. The representatives serve both an embedding and its complex conjugate.

**`New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le`**（New.MainInequality.Application.SecondMoment）：The second moment with the bound for the dimension of the target: `D.targetDim` times the sum over `s` in `D.chosenGL` of `‖L* s L‖²` is at most `#D.chosenGL secondMomentFactor D.b D.filling.sourceDim²`. Here `L = D.scaledPoincare` is the Poincaré map times `D.poincareScale`, and `L*` is its adjoint. `‖·‖` is the Hilbert–Schmidt norm, `D.b` is the scale `b` of the data, and `D.filling.sourceDim` is the dimension of the source.

**`New.Data.seesaw_identity`**（New.UpperBound.Seesaw.SeesawIdentity）：**Seesaw identity**. Let `D` be admissible data, with field `E = D.E`, number of lifts `m = D.m`, and hermitian spaces `X_j` (upper chain) and `Y_j` over `E`. Let `t` be a linear form on the values of forms on `X_0` and `g` an archimedean point of `U(Y_0)`. Then there is a number `c ≠ 0` such that every tame character `ϑ` has a chain datum `Ψ` with `lowerChain ϑ (𝒫 φ) = c • compositeLift ϑ Ψ φ` for all ramified source forms `φ` on `X_0`, where `𝒫 = D.poincareAt g t` is the Poincaré map from forms on `X_0` to forms on `Y_0`. The datum `Ψ` is a finitely supported function on `D.Translations`, the tuples of finite adelic matrices, one for each lift of the upper chain; its glued tensor is the sum of `Ψ x` times the vacuum data translated by `x`, and `compositeLift ϑ Ψ` is the upper chain from `X_0` to `X_m` with this tensor as data, restricted to `Y_m`. That `Ψ` is a chain datum (`IsChainDatum`) means that its support is admissible and supported at the level, its values are integral away from the modulus of `ϑ` and bounded if this is empty, and its glued tensor is invariant under the levels of the `X_j`.

**`New.BesselSeriesData.enorm_amplitudeSum_mul_le`**（New.PoincareMap.RemainingTerms.Sum）：Let `E` be a CM field with a primitive root of unity of order 5040, and let `S` be data of the filling theorem over `E` that satisfy the standing hypotheses `S.HasLevelAndSizeBounds`. Let `T`, `T'` be subsets of `Γ* = S.remainingTerms` that are stable, that is, invariant on both sides under the rational points of the Bessel unipotent group. The product of the norms of the sums of the amplitudes of their terms over `(c, s, c')` is at most the sum, over a near representative of `T` and one of `T'`, of the square of the covolume `S.unipotentCovolume` times the product of the two sizes. A rational point `γ` lies over `(c, s, c')` if `h_c⁻¹ γ h_c'` (`h_c = S.classRep c`) is integral with reduction `s`. Its amplitude is the integral over the archimedean points `y` of `β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^*`, where `β_c = S.classCutoff c` and `W` is the cut Bessel function, the Bessel function times a cutoff in the length `besselLength` at each infinite place. A near representative of `T` over `(c, s, c')` is a `γ ∈ T` over `(c, s, c')` that is near (some archimedean point `y` and `γ⁻¹ y` are both reduced and of bounded size, `S.boxedPoints`), is the chosen element of its double coset under the groups `S.classUnipotent₀` and has a cell rank; there are none unless `S.Agrees s`. The size `S.orbitBoundAtMaxGauge c c' γ` is `τ² (D_j / (n_p G ^ k)) ^ (1 / 2)`, where `j = S.cellRank γ` is the index of the cell of `γ`, `D_j = S.cellRankSecondMoment j`, `G = S.congruenceScaledGauge j c c' γ` is its gauge, `n_p = S.normalizedBesselOrderTimesClassCount` and `τ = S.tailScale`.

**`New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le`**（New.PoincareMap.RemainingTerms.PairSizeBounds）：Let `S` be data of the filling theorem that satisfy the standing hypotheses `S.HasLevelAndSizeBounds`. For all classes `c`, `c'` let `P c c'` be a set of near pairs over `c`, `c'`. Suppose that for each pair, with a common lattice of corank `l` and discriminant `d`, there are `η > 0` and `D` such that `(d η)²` is at most the product of the two gauges, `D` bounds the constants `S.cellRankSecondMoment` of both cell ranks, and `τ ^ (l + 6) D η ^ (-k) ≤ B`, where `τ = S.tailScale`, `k = 𝔰.k` and `B ≥ 0`. Then the products of the sizes `S.orbitBoundAtMaxGauge` of the two terms add up to at most `τ B`.

**`New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective`**（New.DiscreteSeries.StationaryPeriod）：**The period over a group that maps onto the group of a position.** Let `(v, i₀)` be a stationary position of `U(η)` in `U(ε)` for the parameters `l = 2 λ` and `k = 2 λ'`: the columns `v₁, …, v_{d + 1}` of `v` are independent, their products vanish except that the last has norm `±1`, `i₀` is an isometry into their orthogonal complement and the identity on the common coordinates `X` (placed by `e`, `e'`), the weight `μ = l.lowestKType`, as a diagonal matrix, takes `v_j` to `v_{j + 1}`, and `i₀† μ i₀` is `μ' = k.lowestKType`. Let `l` be steep with `B ≥ 1`: on `X` the signs are `+1` and `μ = 0`, and off `X` the signs alternate and `μ` decreases strictly in `[-3 B, -B]`. Let `μ'` vanish on `X`, where the signs are `+1`, be nonnegative, and be at most `3 B` unless `U(η)` is compact. Let `HasLargeGap h` hold for `l` and `k`: the entries are distinct, of the parity of the dimension minus one, and entries of `λ` (resp. `λ'`) of opposite signs differ by at least `500 (dimension)³ + h`, the dimension being `card n` (resp. `card m`). Let `L` bound the entries of `l` and `k`, `N = card n + card m`, `β ≥ 10 ^ 12`, `β ≥ N + L` and `h ≥ 10 ^ 30 (N² log β)³`. Let `j : S →* U(ε) × U(η)` and write `j s = (g, g')`. Let `s ↦ g` be proper and onto `positionGroup ε v`, let `g - 1` take each `v_j` into the span of the earlier ones, with `σ s` the sum of the coefficients of `v_j` in `(g - 1) v_{j + 1}`, and let `g` act by `g'` on the image of `i₀` modulo `v₁, …, v_d`. For a right invariant measure `ν` on `S` that is finite on compact sets, the volume of the set where `‖g‖, ‖g'‖ ≤ β + 1` is at most `β ^ (20 N²)` times the norm of the integral of `laplaceIntegrand = c_l g * conj (c_k g') * exp (conj (σ s) - σ s)`, with the discrete series coefficients `c_l`, `c_k`.

**`New.Data.hasAmplitudeBlocks_scaledPoincare`**（New.BesselPoincare.AmplitudeBlocks）：**Unfolding.** Let `S = D.filling` and let `P = D.scaledPoincare` be the scaled Poincaré map. Let `s` lie in `S.ResidueGL`, the product of the general linear groups over the residue fields at the chosen places above each of the two level primes. For classes `c, c'` and Bessel coordinates `i, j`, with basis vectors `e` of the source, `⟪s P e_(c', j), P e_(c, i)⟫ = ν⁻¹ ∑_γ A_γ(i, j)`. The sum is over the rational `γ` such that `h_c⁻¹ γ h_c'` is integral with reduction `s` (`S.termsOver`, where `h_c = S.classRep c`). The amplitude `A_γ = S.amplitude .full c c' γ` is an integral over the infinite places of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs, where `.full` selects the Bessel function `W` itself and not its cut. The explicit number `ν = S.unipotentCovolume` is the covolume, the same for all `c`, of the group `S.classUnipotent c` of rational unipotent points in the real unipotent group.

**`New.BesselSeriesData.nonempty_linkComplementLattice`**（New.PoincareMap.RemainingTerms.Links.CommonLinkLattice）：**The splitting.** Let `γ` be a term of cell rank `j` over the classes `c`, `c'` with reduction `s`, where `s` is compatible with the unipotent character (`S.Agrees s`). Let `x` be a natural number that is at most the norm `S.frameIntersectionPlaceNormProd s` of the product of the places with `S.HasNonzeroFrameIntersectionAt s`, and that is `1` unless `j = ϱ + 1` and the links of `γ` and `γ'` are equal. Then there is a `LinkComplementLattice`, which consists of the following. Its `complCols` are a basis of a complement of the intersection of the two links in the link of `γ`, of rank `S.linkCorank γ γ'`, the codimension of the intersection. Its `complementBasisChange` is a lattice in the complement whose basis vectors have integral lifts modulo the intersection. The part `S.leftTermLatticeInCommonLink c c' γ γ'` of the lattice `L_γ` of the term that is common to the two links is a full lattice in `commonLinkX₀Projection γ γ'`. Finally `(t * d * x) ^ 2 * D ≤ 𝗀* ^ 2`. Here `t` is the torsion index `S.framePairSaturationIndex` of the matrix of `γ` in the bases of the lattices of `c` and `c'`, `d` is the discriminant of the common part, `D` is the squared discriminant of the lattice in the complement, and the gauge `𝗀* = S.congruenceScaledGauge j c c' γ` is a power of the congruence level `M` times `S.indexNormalizedBorderedMinorNorm j c c' γ / (S.N ^ f * S.normalizedLeadingMinorNorm j γ)` times the larger of `S.termDiscNorm γ` and `S.N ^ f * S.normalizedLeadingMinorNorm j γ`, with `f` the number of infinite places.

**`New.Data.besselSystem`**（New.BesselPoincare.LocalBesselSystems）：The Bessel system at the real place `v`, formed from the normalized average at the stationary point and its cut.

**`New.Data.instHasLevelAndSizeBoundsEFilling`**（New.BesselPoincare.LevelAndVolume）：The filling data of `D` satisfy the standing hypotheses `New.BesselSeriesData.HasLevelAndSizeBounds`: the level is the preimage of the principal level, reduction is onto, and the size inequalities hold.

**`New.Parameters.hasNormalForm_atRoot`**（New.ThetaFunction.ThetaProducts.NormalForm）：Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be the product of `τ` with the class of `-p ^ e` in the group `Gal(E/K) = (ℤ/q₁)ˣ` of places. At a given formal parameter scale root `ϖ`, the coefficients `λ_{e j}` are given by `exponentCouplingCoefficient`. The `λ_{e 0}` for odd `e` are units if `p` is inert. Take any resolution of the identity by vectors `u_j` of `Eⁿ`, taken `m_j` times and integral above `p`. Then the product `∏ θ(u_j† z) ^ m_j` times an integral series in the `y(u_j† z)` has the normal form.

**`New.DiscreteSeries.IsSteep.stationaryMatrices_spec`**（New.DiscreteSeries.Positions.Stationary）：**The stationary position.** Let `l` be steep for `(X, L, B)` with `B ≥ 1`: on `X` the signs `ε` are `+1` and the weight `μ` of its lowest `K`-type is `0`, and on the other `L` coordinates the signs are `+, -, …` and `μ` decreases strictly in `[-3 B, -B]`. Let the weight `μ'` of the lowest `K`-type of `k` vanish on `X`, where the signs `η` are `+1`, and increase strictly in `[0, B']` on the other `L'` coordinates, where the signs are `+, -, …`. Let `B' ≥ 0` and `L = L' + 2 d + 1`. Then there is a stationary position `(v, i₀)` with `j₀ = d + 1` vectors. Moreover `v_{j₀}` has the norm `(-1) ^ L'`, and the entries of the `v_j`, of `i₀` and of `μ ^ a v₁` for `a ≤ 2 d` have modulus at most `(3 B + B') ^ L`.

**`New.Floors.Gauge.lintegral_le_of_shells`**（New.PoincareMap.LocalDensities.Places.Shells）：**The sum over the shells.** Let each `S i` be a shell of height `2 ^ i` for the gauge `Γ` and `p`, `q`. Let the `S i` cover the support of `f`. Let `j ≤ 𝔰.ϱ`, and let `p`, `q` be heads of length `j` (`Γ.IsHead`). Let `W` be a cut Bessel function (`F.IsCut W`), and let `V ≥ 1` with `F.FloorMassLe j V 1`. Suppose `f x ≤ F.formMajorant j p q W x` for all `x`. Suppose also that if `e < 1`, then `f x ^ 2 ≤ (V * e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q W x` for `x ∈ F.positions`. Let `9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ F.volumeExponent`. Then `F.headDensity j p q` times the integral of `f` over `T.G` is at most `V * min 1 e ^ r * Γ.loss ^ (4 * 10 ^ 8 * 𝔰.n ^ 4) * F.shellNormalization W`.

**`New.Data.isNearIsometry_e₀_comp_scaledPoincare`**（New.BesselPoincare.NearIsometry）：**Good forms.** The composite `e₀ P` of the scaled Poincaré map `P = D.scaledPoincare` with the projector `e₀ = D.e₀` onto the good forms on `Y₀` is almost an isometry in mean square (`IsNearIsometry`): `‖e₀ P pr_U‖² ≥ dim U - (b⁻⁶ + 4 b⁻⁴) D_X` for every subspace `U` of the source. Here `‖·‖` is the Hilbert–Schmidt norm, `pr_U` the orthogonal projection onto `U`, `b = D.b`, and `D_X` is the dimension of the source.

**`New.BesselSeriesData.lintegral_classCutoff_eq_unipotentCovolume`**（New.PoincareMap.Terms.Cutoffs.CutoffIntegral）：Let `E` contain a primitive 5040th root of unity and let `S` be admissible. For every class `c` and archimedean point `y`, the integral of the cutoff `u ↦ S.classCutoff c (u y)` over the real unipotent group 𝖴_∞, for the product of the Haar measures `New.Shape.besselHaar`, is the number `S.unipotentCovolume`, which depends neither on `c` nor on `y`. A case of the covolume computation for Heisenberg radicals, with a fixed product Haar measure in place of Tate's self-dual measures.

**`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`**（New.ThetaFunction.JetNormalForm）：Let `f` be standard data of level `δ ≠ 0` on a standard space `V`, that is, an integral combination of images of the integral vacuum under the finite Heisenberg operators of points that `δ` makes integral above `p`, and let `N = δ δ̄`. There are vectors `u j` with multiplicities `m j` forming a resolution of the identity (`IsResolution u m`), with each `finiteImage (u j)` integral at the places above `p`. For these, the Taylor series of the theta function of `f` at `δ̄ (areaScale / cmPeriod) z`, read in `ℂ_p` through `ιₚ`, is `(∏ θ(u_j† z) ^ m j) ^ N` times an integral series in the parameters of the curve at the forms `u_j† z`.

**`_private.New.PoincareMap.RemainingTerms.SquareExpansion.0.New.BesselSeriesData.sqrt_secondMoment_compl_besselS_le_add_sqrt`**（New.PoincareMap.RemainingTerms.SquareExpansion）：The bounds for the same links, the cutoff error, and the different links contribute three separate square roots to the full second moment off the Bessel subgroup.

**`New.BesselSeriesData.exists_isFillingData`**（New.PoincareMap.MainTerm.FillingLevel.FillingLevelData）：Let `ϱ = 𝔰.ϱ` be the number of hyperbolic planes, `k = 𝔰.k` the dimension of the definite summand `X₀`, and `S.latticeMiddle` the Gram matrix of `X₀ ⊕ E z` in the lattice basis. The product of the completions at a conjugation-stable finite set `T` is a finite place `P` with a place datum `F`, with 3ϱ + 6 further hyperbolic pairs and an orthonormal part of size `k - (6ϱ + 13)`, that satisfies `New.BesselSeriesData.IsFillingData`.

**`New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top`**（New.UpperBound.TheoremASpanning）：Integral ramified forms whose projected lifts have squared norm at most `exp (mainAmount - m * totalRemainder + 2 * (∑ p, gain p * log p) + B + compositeLiftLogError + log projectedPoincareClassFactor)` for every translate and complex conjugate span the ramified source when `exp B` covers the short-basis threshold.

**`New.BesselSeriesData.pairDiscriminant_sq_le`**（New.PoincareMap.RemainingTerms.Links.Gain）：**Gain.** Let `γ`, `γ'` be rational terms of cell ranks `j`, `j'` over one block: two classes `c`, `c'` and an element `s` of `S.ResidueGL` to which both reduce after translation to the lattices of the classes. Let `s` agree and let `x` be at most `S.frameIntersectionPlaceNormProd s`, the product of the norms of the places at which `s` meets (modulo such a place the spans of the frame and of its image under `s` share a nonzero vector). The common lattice `S.pairLattice` is the part of `L_γ ∩ L_γ'` in `commonLinkX₀Projection γ γ'`, the subspace of `X₀` common to the two links, for the lattices `L_γ`, `L_γ'` of the terms. Its discriminant is at most `(2 / M) ^ (c⁺ f)` times the geometric mean of the gauges `S.congruenceScaledGauge`, each the larger of `S.N ^ f * normalizedLeadingMinorNorm` and `termDiscNorm`, divided by the two isotropic row indices, times `M ^ (2 min(ϱ, j) f)`, `j'` for `γ'`. Here `M = S.M` is the level, `c⁺ = S.linkCorank γ γ'` is the codimension in each link of the intersection of the two, and `f` is the number of infinite places. The bound may be divided by `x` if `c⁺ = 0` and `γ` has the top rank `𝔰.ϱ < j`. The inequality is stated squared.

**`New.BesselSeriesData.exists_lifts_linkDiscSq_le`**（New.PoincareMap.RemainingTerms.Links.LinkLatticeDiscriminant）：Let `γ` be a rational element of cell rank `j` whose adelic form `k = S.translateByClassReps c c' γ` keeps the standard lattice `Λ₀` and has the image `t` under the reduction map `S.reduction` to the finite group `S.ResidueGL`. Let the columns of `v` be a basis of the link of `γ`, and let `A` be the span of the isotropic `e₁, …, e_ϱ`. Let `w` be the product of three lattice indices: `leadingIsotropicRowsIndex j k`, the same for `k⁻¹`, and `framePairSaturationIndex k`. Then for some invertible finite-adelic `e` the columns of `v e` have integral lifts, and the squared discriminant `linkDiscSq` of their lattice, times `w ^ 2`, is at most the square of `S.normalizedLeadingMinorNorm j γ`, which is `Nm (S.leadingAndLastMinor j γ) / N ^ (2 f)` for `-N` the norm of the last frame vector and `f` the number of infinite places. Moreover `w ≠ 0`, that is, the three indices are finite.

**`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le`**（New.PoincareMap.LocalDensities.FinitePlaces.FiniteDenominatorShells）：The sum over the shells at the finite places. Let `F` be a large lattice datum with level unit `g = F.levelUnit`, let `Γ = h.gauge α` be the gauge of scale `α`, let `p`, `q` be heads of length `j ≤ 𝔰.ϱ` for `Γ`, let `g⁻¹` have size 1 if `j ≠ 0`, and let `r + 10⁸ 𝔰.n⁴ ≤ 𝔰.k`. Let `f` lie below the majorant `F.formMajorant` of `p`, `q` and the Bessel vector of `Z` and, if `e < 1`, have a square at most `(e ^ s)²` times `Γ.weightedSquareProduct` at every position, where `s = F.volumeExponent`. Then `F.headDensity j p q` times the integral of `f` is at most `min 1 e ^ r · Z.massRatio · Γ.loss ^ (10⁹ 𝔰.n⁴)`.

**`New.Parameters.norm_jet_le_of_isVacuumCombination`**（New.JetEstimates.Size.GaloisJetBounds）：Size of jets. Let `f = ∑ r x • (translate by x of the integral vacuum)` be a finite combination, on the space of maps between the standard hermitian spaces of ranks `n` and `n'` over `P.E s`, with `∑ ‖τ (r x)‖ ≤ B` for every automorphism `τ` of `ℂ`. Move it by the points `g` and `h` of the finite adelic unitary groups under the Weil representation `pairWeil` of the dual pair, twisted by automorphic characters `a` and `b`, and take the Taylor series of its theta function at scale `c * P.jetScale s`. The jet along `Q` is `Q(∂)` of this series at `0`. If `‖σ c‖ ^ 2 / P.bigOmega s ≤ T`, and `‖σ Q(z)‖ ≤ A * exp (w + L R)` whenever `∑ ‖σ z_i‖ ^ 2 ≤ T (2 L + 2) R`, then the conjugate by `σ` of the jet has norm at most `P.jetSizeBound s n n' B L w * A`.

**`New.BesselSeriesData.card_reducedImage_besselU`**（New.PoincareMap.Terms.Contributing.ReducedGroups）：The order of `Ū = S.reducedImage besselU`, the reduction of the integral points of the Bessel unipotent group, is `S.unipotentOrder = M ^ (f ϱ (2k + 2ϱ + 1))`. Here `M` is the product of the two level primes, `f` the number of infinite places of `E`, `k` the dimension of `X₀` and `ϱ` the number of hyperbolic planes.

**`New.Parameters.pairedOrbitLength_spec`**（New.NumberTheory.Field.CyclotomicFrames）：Let `E = P.E s = K(ζ)`, where `K = ℚ(√-d)` and `ζ = P.ζ s` is a primitive root of unity of order `q₁ = P.q₁ s`. Put `β = (1 + √-d) / 2` and let `j` be the least integer with `2 ^ j ≥ q₁`. The vectors `e i = dualVector i`, `i < φ(q₁)`, are `conj β ^ j` times the basis of `E/K` dual to the powers of `ζ` under the trace. A tight frame of length `h` is a finite family `v` in the lattice `𝔞₀ = E ∩ α Ô`, with `α` the idele of the Weil data, such that `∑ i, σ(v i) conj (τ(v i)) = h δ(σ, τ)` on the CM type. There is such a frame whose length `h` is `dualResolutionFactor = q₁ (1 + ∑ i, ∑ τ, ｜τ(e i)｜ ^ 2) + β ^ j + conj β ^ j`, is prime to `q₁`, and which contains the vector `ζ e (φ(q₁) - 1)`.

**`New.Parameters.norm_jet_jetSeries_le_one`**（New.JetEstimates.Divisibility.VacuumJetBounds）：**Integrality of the derivatives.** Let `E = P.E s` be the cyclotomic extension at level `s` of `K = P.K = ℚ(√-d)`, and `V` a hermitian space over `E` with all signs `+1` and the identity matrix as adelic point (`IsStd`). Standard data of level `δ ≠ 0` at `p` (`standardData`) are the combinations, with coefficients in the ring `embValRing` of complex numbers that are integral in `ℂ_[p]`, of the translates of the integral vacuum in `𝒮 V` by the adelic points `x` such that `δ * x` is integral above `p`. Let `f` be such data and let `F` be the Taylor series at `0` of the theta function of `f` at `conj δ * d * jetScale * z`. For a polynomial `Q` with coefficients in `embValRing`, in variables indexed by (infinite place of `E`, coordinate), the derivative `Q(∂) F` at `0` (`jet`) has norm at most one in `ℂ_[p]`.

**`New.BesselSeriesData.isBoxPartitionOfUnity_reducedIndicator`**（New.PoincareMap.Terms.Cutoffs.Packing）：The indicator of the reduced points for the chosen set of representatives is a partition of unity in boxes (`IsBoxPartitionOfUnity`) for every class `c`.

**`New.BesselSeriesData.UnipotentCharAgreesOnConjugateIntersection.hasCellRank_of_add_finrank_eq`**（New.PoincareMap.Terms.Contributing.TermStructure）：Let `γ` agree, let `gr(γ) = S.termDisc γ` vanish, and let `j + rk I_γ = ϱ` for `I_γ = A ∩ γ A` and `A = ⟨e_1, …, e_ϱ⟩`. Then `γ` has the cell rank `j`: a norm-one pair occurs for it from the index `j` on, and the leading minor `δ_j` of the products of the frame with its image is not zero.

**`New.Data.le_finrank_ramifiedSourceForm`**（New.AutomorphicForm.SourceForms.RamificationDimensions）：The ramified source forms have dimension at least `1 - f / (N - 1)` times the dimension of all source forms, where `f` is the number of infinite places of `E`.

**`New.Floors.Gauge.lintegral_mul_invDepthWeight_le`**（New.PoincareMap.LocalDensities.Places.InverseDepthWeights）：Let the head p of length j ≤ ϱ be adapted, x a position and j ≤ b. Let Φ be measurable, left invariant under `partialUnitriangularGroup b` and zero off the points near at b. Integrate Φ(g) times the inverse weight at `weylElem j p * g` against the convolution of the Heisenberg measures of the floors below j with a measure ρ. The result is at most the product over a < j of the `F.floorModulus a (p a)⁻¹`, times `Γ.allFloorsLossBound`, times the integral of Φ against ρ.

**`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq`**（New.ThetaLift.UpperRow.ChainDatumExpansion）：Every chain datum `Ψ` has a weak chain datum `Ψ'`, obtained by expanding the gluing, such that on every source form `φ` (a form on `X_0` of level `D.levelX 0`) the two composite lifts agree: `compositeLift ϑ Ψ φ`, which lifts `φ` through the double lifts with the glued tensor of `Ψ` as data and restricts the result from `X_m` to its subspace `Y_m`, equals `restrictedChain ϑ Ψ' φ`, the combination `Ψ'` of chains of `m` single lifts, restricted in the same way.

**`New.BesselSeriesData.isLatticeOfRank_and_pairDiscriminant_le`**（New.PoincareMap.RemainingTerms.Links.PairLatticeIndex）：Let `γ`, `γ'` lie in `S.termsOver c s c'` and have cell ranks `j`, `j'` (`S.HasCellRank`), where `s` agrees (`S.Agrees`, a condition on the unipotent character). Then `L₁₂ = S.pairLattice c c' γ γ'`, the part of `L_γ ∩ L_γ'` in `commonLinkX₀Projection γ γ'`, is a full lattice in that subspace, and its discriminant `S.pairDiscriminant` is at most that of `S.leftTermLatticeInCommonLink`, the part of `L_γ` there, times the torsion index of `γ'`, the index of `Λ ∩ A + k (Λ ∩ A)` in `Λ ∩ (A + k A)` for `k = S.translateByClassReps c c' γ'`.

**`New.Parameters.exists_isJetConjugation`**（New.ThetaFunction.GaloisConjugation）：Galois conjugates of jets. Let `V` be a hermitian space over `E P s` that is standard: its signs `ε` at the infinite places are `+1` and its point, an adelic basis that diagonalizes the form, is the identity matrix. Let `σ` be an automorphism of `ℂ` over `K`. Then there are a scale `t`, a finite adele `b` and a `σ`-semilinear map `L` with the laws of `New.Parameters.IsJetConjugation`. First, `｜t｜² = 1/Ω` for `Ω = P.bigOmega s = exp (γ - Re L'/L(1, χ_K)) * 2π / rd_E`, with `γ` Euler's constant, `χ_K` the quadratic character of `K` and `rd_E` the root discriminant of `E`. Next, `L` keeps the span `V.finitePart` of the finite translates of the vacuum; there it takes translation by `x` to translation by `b x`, and the jets of `L f` at scale `t` are the `σ`-conjugates of those of `f` at scale `P.jetScale s`. Finally `σ (selfDualAddChar z) = selfDualAddChar (b b̄ z)`.

**`New.Floors.IntegralPlace.IsLargeLatticeData.exists_unit_mem_stableProducts`**（New.PoincareMap.LocalDensities.FinitePlaces.FiniteDepth.FiniteStableProducts）：For a large lattice datum and a group Z between the congruence subgroup K(g) and the integral group K, if the finite Bessel vectors `Z.besselVector` at two points x and z are not orthogonal, then for each a and each y the set 𝔡_a = `F.stableProducts a x y` contains a unit c of A lying in the ring `integers`, and has volume at most the modulus of c.

**`New.BesselSeriesData.HasCellRank.finrank_preimageX₀UnderLinkIsometry_add_sub`**（New.PoincareMap.Terms.Contributing.TermStructure）：If `γ` has the cell rank `j`, then `finrank E (preimageX₀UnderLinkIsometry γ) + (j - ϱ) = 𝔰.k`, the dimension of `X₀`. So `X₀^γ` has corank `1` in `X₀` for `j = ϱ + 1` and corank `0` otherwise.

**`New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts`**（New.PoincareMap.LocalDensities.Places.FrameDepth）：Let j ≤ `𝔰.ϱ` and let the heads p, q of length j be adapted to the gauge S. If j ≠ 0, let the inverse of the level M = `F.levelUnit` have size 1 for S (`hM`), and let the numbers of size 10 `𝔰.n` for S have size 1 for Γ (`hS`). Let u x and v x y lie in the box `F.boxSet` for some u, v in the Bessel unipotent group `T.besselU`, with (v x y - u x) / M of size 2. Let w_p⁻¹ x and w_q⁻¹ x y be near at j (`F.IsNear`), where w_p = `weylElem j p` and w_q = `weylElem j q`. If each 𝔡_a = `F.stableProducts a x y` with a ≥ j contains a unit whose inverse has size 1, then (y - 1) / M has size 99 `𝔰.n`. Sizes refer to Γ unless S is named.

**`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt`**（New.AutomorphicForm.Spaces.GradedLiftSpaces）：There is a hermitian space with the signs of `Y_j` that is standard for `D.m ≤ j` and that, for `j < D.m`, has the Gram matrix `gradedGram` (identity on `X_j`, antidiagonal on the string) and, up to an integral change of basis that is trivial at the chosen places, the lattice basis `gradedLatticeBasis`. The lattice basis of `V` is the finite part `V.xFin` of its point.

**`New.Data.trace_heckeOnGood_eq`**（New.AutomorphicForm.FormSpaces.GoodFormMultiplicities）：Let the parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`. Then a spherical Hecke operator away from `M` has the same trace on the good forms of `V` and of `V'`.

**`New.CMLattice.exponentCongruenceCoeff_spec`**（New.ThetaFunction.CurveTheta.Exponent）：The functional equation, modulo `π_p`, for the exponent `Ξ₁`. Let `p` be a prime that does not split in `ℚ(√-d)`. The numbers `π_p = piPrime d p`, `q_p = primeNorm d p`, `i₀ = leastFlatDegree d p`, `ρ_p = varpiValuation d p` are `√-d`, `p`, `2`, `1 / (2 p - 2)` if `p = d`, and `p`, `p²`, `p + 1`, `1 / (p² - 1)` if `p` is inert. If `‖ϖ‖ = p ^ (-ρ_p)` and `T(ϖ z) = ϖ Y` with `Y ∈ 𝒪[[z]]`, then `(1 - π_p ^ n / q_p) [z ^ n] Ξ₁ ≡ λ [z ^ n] Y ^ i₀` modulo `π_p 𝒪` for all `n`, with `λ = C.exponentCongruenceCoeff hp hϖ`.

**`New.Data.compositeLiftLogError_le_errorUnit`**（New.UpperBound.Size.CompositeLiftSize）：The four errors of the squared-norm exponent together are at most `errorUnit`.

**`New.CMLattice.negLogThetaFrobeniusQuotient_spec`**（New.ThetaFunction.CurveTheta.FrobeniusCongruence）：The logarithmic Frobenius quotient at a non-split prime is integral and recovers the difference by multiplication by the prime element.

**`New.Parameters.instWeilDataE`**（New.NumberTheory.Field.WeilData）：`-1/√(-d)`, the idele `α` and a splitting character `υ` are Weil data for `E`. The character `υ` exists because every root of unity is `δ / δ̄` for a unit `δ` of norm `1` over `K`.

**`New.Floors.Gauge.floorCorrelationL1Norm_sq_le_of_deep`**（New.PoincareMap.LocalDensities.Places.FormMajorants）：**Gain from a deep vector.** Let `x` be a position and `k` a pairing kernel (`F.IsPairingKernel`), and suppose that for each `σ` in `floorGroup l` with k(σ g, σ g x) ≠ 0 some vector from floor `l` on has depth at least `ε⁻¹` at `σ g`. Then the square of `F.floorCorrelationL1Norm`, the integral over floor `l` of the modulus of the correlation from floor `l + 1` on, is at most `ε ^ F.volumeExponent` times `Γ.allFloorsLossBound` times the sum of the weighted squared correlations from floor `l` on, divided by the weight `F.depthWeight` of length `l`.

**`New.exists_few_translates_finrank_map_ge`**（New.LinearAlgebra.TheoremB）：Given a central orthogonal projection onto a nonzero target, a near isometry after projection and a second-moment bound with the same error `ε`, few projected translates span all but a fraction `16 ε` of the target. Restricting the source to `U` loses at most its codimension per translate.

## 3. 共有の部分

どの枝にも支配されない New の宣言 2789（小さい枝を含む）。二つ以上の枝から使われる。どの枝の組から届くかで分ける。

| 届く枝の組 | 宣言 | 主な概念 | 主な Lib のフォルダ |
|---|---:|---|---|
| ・・シーソー恒等式・ | 83 |  | Adelic 124、Weil 109、General 64 |
| ・ | 79 |  | General 1057、Adelic 313、DiscreteSeries 154 |
| ・・・・ | 79 |  | General 903、DiscreteSeries 288、Weil 35 |
| ・ | 75 |  | General 225、Adelic 207、Weil 86 |
| ・・シーソー恒等式・・ | 72 |  | Adelic 90、General 71、ClassField 40 |
| ・・・・・・ | 71 |  | General 388、Adelic 129 |
| ・・・・ | 63 |  | General 857、DiscreteSeries 136、Adelic 112 |
| ・・・ | 59 |  | General 933、DiscreteSeries 218、Base 2 |
| ・・ | 53 |  | Adelic 326、General 126、Weil 49 |
| ・・・・・・・・ | 53 |  | General 467、Adelic 38、DiscreteSeries 3 |
| ・・ | 50 |  | General 598、Adelic 334、Weil 101 |
| ・・・・・ | 49 |  | General 635、DiscreteSeries 47、Base 1 |
| ・・シーソー恒等式・・・・・・ | 46 |  | Weil 262、General 178、CM 95 |
| ・・・・ | 45 |  | General 398、Adelic 31、DiscreteSeries 15 |
| ・・・・ | 45 |  | General 689、DiscreteSeries 116、Adelic 3 |
| ・・ | 45 |  | General 711、Adelic 204、SiegelWeil 146 |
| ・・・・・・・・・ | 44 |  | General 522、Adelic 10 |
| ・・・・・・ | 43 |  | General 77、DiscreteSeries 5 |
| ・・・シーソー恒等式・・・・・・・・ | 43 |  | General 5 |
| ・・・・・・・ | 40 |  | General 349、DiscreteSeries 47、Adelic 29 |
| ・・・ | 37 |  | General 481、Adelic 161、DiscreteSeries 77 |
| ・・・・・・・・・・ | 37 |  | General 382、Adelic 16、DiscreteSeries 1 |
| ・・・ | 37 |  | General 444、DiscreteSeries 35、Adelic 34 |
| ・・・・・・ | 36 |  | General 292、DiscreteSeries 4 |
| ・・・シーソー恒等式・・・・・・・・・・ | 36 |  | General 11 |
| ・シーソー恒等式・・ | 36 |  | General 83、Weil 68、Adelic 51 |
| （どの枝からも届かない：star_inequality が直接使う） | 35 |  | Adelic 41、General 36 |
| ・・・シーソー恒等式・・・・・・・・・・・・・・・・・ | 34 |  | General 36、ClassField 21 |
| （どの枝からも届かない：star_inequality が直接使う） | 32 |  | Adelic 132、General 59、DiscreteSeries 3 |
| ・シーソー恒等式・・ | 30 |  | Adelic 144、General 79、Weil 7 |
| ・・・シーソー恒等式・・・・・ | 29 |  | DiscreteSeries 4 |
| ・・・シーソー恒等式・・・・・・・・・ | 28 |  | General 1 |
| ・・ | 27 |  | General 100、CM 41、ClassField 3 |
| ・・・・・・・ | 24 |  | General 285、Adelic 3 |
| ・・シーソー恒等式・・・ | 23 |  | General 6 |
| ・・・シーソー恒等式・・・・・・ | 23 |  | General 11、Adelic 8、Weil 5 |
| ・・・ | 22 |  | General 174、DiscreteSeries 11 |
| ・シーソー恒等式 | 21 |  | Adelic 111、General 66、Weil 19 |
| ・ | 21 |  | General 168、Adelic 90、Weil 18 |
| ・ | 21 |  | General 15、Adelic 9 |
| ・・・シーソー恒等式・・・・・・・・ | 20 |  | General 32 |
| ・・・・ | 20 |  | General 22、Weil 5、Adelic 2 |
| ・・・シーソー恒等式・・・・・・・ | 19 |  | Adelic 6、General 3 |
| ・・・・・ | 19 |  | General 220、Adelic 54、DiscreteSeries 15 |
| ・・ | 18 |  | General 163、Adelic 20、DiscreteSeries 10 |
| ・・・・・・・・・・・・・ | 18 |  | General 142、Adelic 19、DiscreteSeries 5 |
| ・・・・・・・・ | 17 |  | General 99、Adelic 24、DiscreteSeries 2 |
| ・・・・ | 17 |  | General 238、DiscreteSeries 32 |
| ・・シーソー恒等式 | 17 |  | Adelic 58、General 35、Weil 25 |
| ・・・・・・ | 17 |  | General 179、DiscreteSeries 26、Adelic 5 |
| ・・・・・・ | 16 |  | General 130、DiscreteSeries 26、Adelic 2 |
| ・ | 16 |  | Adelic 19、DiscreteSeries 12、General 6 |
| ・・・シーソー恒等式・・・・・・ | 16 |  | General 49、Adelic 1 |
| ・・ | 15 |  | General 169、Adelic 93、DiscreteSeries 6 |
| ・・・シーソー恒等式・・・・・・・・・・・・ | 15 |  | General 38、Adelic 19、ClassField 11 |
| ・・・シーソー恒等式・・・・・・・・・・・・・・・・ | 15 |  | General 27 |
| ・・・シーソー恒等式・・・・・・・・・ | 14 |  | General 16、Adelic 1 |
| ・ | 14 |  | Adelic 33、General 27、Weil 13 |
| ・・ | 14 |  | Weil 62、Adelic 48、General 16 |
| ・・・ | 14 |  | General 188、Adelic 53、SiegelWeil 43 |
| ・・・・・・・ | 14 |  | General 181、Adelic 21 |
| ・・・シーソー恒等式・・・・・・・ | 14 |  | General 25、Adelic 3 |
| ・・ | 13 |  | General 31、Weil 21、Adelic 10 |
| ・・・シーソー恒等式・・・・・・・ | 13 |  | General 14 |
| ・・・ | 13 |  | General 49、CM 21 |
| ・・・・・・・・ | 13 |  | General 91、Adelic 7、DiscreteSeries 1 |
| ・ | 13 |  | Adelic 70、General 60 |
| ・・ | 12 |  | Adelic 82、General 9 |
| ・・・・・・・・・・・・・・・・・ | 12 |  | General 93、DiscreteSeries 19 |
| ・・・・・・・・・ | 12 |  | General 54、Adelic 37 |
| ・・・・・ | 12 |  | General 151、Adelic 21、DiscreteSeries 10 |
| ・・シーソー恒等式・・・・・・・ | 11 |  | General 22、Adelic 15、Weil 4 |
| ・・・・・・・・・・・・ | 11 |  | General 120、Adelic 26、DiscreteSeries 3 |
| ・・・シーソー恒等式・・・・・ | 11 |  | General 25、Adelic 18、Weil 1 |
| ・・・・・・・・・・・ | 11 |  | General 109、Adelic 43、DiscreteSeries 6 |
| （どの枝からも届かない：star_inequality が直接使う） | 11 |  | General 5、Adelic 2 |
| ・・・・ | 11 |  | General 124、Adelic 27 |
| ・・・・・ | 10 |  | General 119、Adelic 29、DiscreteSeries 1 |
| ・・・シーソー恒等式・・・・・・・・・ | 10 |  | General 16、ClassField 2 |
| ・ | 10 |  | General 34、Analytic 1 |
| ・・ | 10 |  | General 46、Weil 18、Adelic 17 |
| ・・・・・・・ | 10 |  | DiscreteSeries 9、General 6 |
| ・・・・・・・・・・・ | 10 |  | General 101、Adelic 36、DiscreteSeries 3 |
| ・・・・・ | 9 |  | General 66、DiscreteSeries 14 |
| ・・ | 9 |  |  |
| ・・・・・・ | 9 |  | DiscreteSeries 7 |
| ・シーソー恒等式・・・ | 9 |  | Adelic 38、General 18、Weil 2 |
| ・・・・・・・・・ | 9 |  | General 81、DiscreteSeries 21、Adelic 1 |
| ・・シーソー恒等式・・・・・ | 8 |  | Weil 42、Adelic 21、General 20 |
| ・・・・ | 8 |  | General 73、Adelic 4 |
| ・シーソー恒等式 | 8 |  | Adelic 57、Weil 27、General 14 |
| ・・・・・ | 7 |  | General 20、DiscreteSeries 5、Adelic 3 |
| ・シーソー恒等式・ | 7 |  | Adelic 30、General 19、Weil 16 |
| ・ | 7 |  |  |
| ・・・・・・・・・・・・・・ | 7 |  | Adelic 19 |
| ・・・・・・・・・・・・・・・ | 7 |  | General 36、Adelic 4 |
| ・・・・・ | 7 |  | DiscreteSeries 4、General 1 |
| ・・・・ | 7 |  | General 19、Adelic 11、CM 3 |
| ・・・・・・・・・ | 7 |  | General 62 |
| （どの枝からも届かない：star_inequality が直接使う） | 6 |  | Adelic 20、General 7 |
| ・・・・・ | 6 |  | General 37、Adelic 11 |
| ・・・・・・ | 6 |  | General 7 |
| ・・シーソー恒等式・・・ | 6 |  | Adelic 35、General 19、Weil 18 |
| ・・・・ | 6 |  | General 85、Adelic 27、SiegelWeil 16 |
| ・・・シーソー恒等式・・・・・・・・ | 6 |  | General 5 |
| ・・・シーソー恒等式・・・・・・・・ | 6 |  | General 13 |
| ・・・シーソー恒等式・・・・・・・ | 6 |  |  |
| ・・・・・・ | 5 |  |  |
| ・・・・・・・・ | 5 |  | General 25、DiscreteSeries 2 |
| ・・・・・・・ | 5 |  | General 47、DiscreteSeries 1 |
| ・・・ | 5 |  | Weil 19、General 13、Adelic 5 |
| ・・・・・・ | 5 |  | General 57、DiscreteSeries 3 |
| ・・・シーソー恒等式・・・・・・・・・・・・・・・ | 5 |  | General 1 |
| ・ | 5 |  | Adelic 12、General 8 |
| ・・シーソー恒等式・・・・ | 5 |  | General 14、Adelic 12、Weil 7 |
| ・・・・・・・・ | 5 |  | General 57、DiscreteSeries 1 |
| ・・・・・ | 5 |  | Adelic 6、General 6 |
| ・・ | 5 |  | General 5 |
| ・・・ | 5 |  | General 48、Adelic 7 |
| ・・・シーソー恒等式・・・・・・・ | 5 |  |  |
| ・・・・・・ | 5 |  | General 40、Adelic 12、DiscreteSeries 5 |
| ・・・・ | 5 |  | General 44、DiscreteSeries 3 |
| ・・・・・・・・・・・・・・ | 4 |  | General 14 |
| ・シーソー恒等式・・・ | 4 |  | General 24、Adelic 21、CM 7 |
| ・・・・ | 4 |  | General 17、CM 11 |
| ・・・・・・・・・・・・・・ | 4 |  | General 35 |
| ・・・・・・ | 4 |  | General 27 |
| ・・・・・・・・・・・・・・ | 4 |  | General 19 |
| ・・・シーソー恒等式・・・・・・・ | 3 |  |  |
| ・・・ | 3 |  | Adelic 10、Weil 5、General 4 |
| ・・・シーソー恒等式・・・・・・・・・・・・・・ | 3 |  | General 2 |
| ・・・・・・・・・・ | 3 |  | General 44、Adelic 13 |
| ・・・・・・・ | 3 |  | Adelic 25、General 12、ClassField 1 |
| ・・シーソー恒等式・・・・・・・ | 3 |  | General 15 |
| （どの枝からも届かない：star_inequality が直接使う） | 3 |  | General 8 |
| ・・・シーソー恒等式・・・・・・ | 3 |  | General 10 |
| ・・・・・・・・・・・・・・ | 3 |  | General 25、Adelic 7 |
| ・・・・・・・ | 3 |  | General 27、DiscreteSeries 7 |
| ・・シーソー恒等式・・ | 3 |  | Adelic 3、General 1 |
| ・・シーソー恒等式・・・・・ | 3 |  | Adelic 7、General 5 |
| ・・シーソー恒等式・・・・・・ | 3 |  | General 10 |
| ・・・・・・・ | 3 |  | General 40、DiscreteSeries 3 |
| ・・・・・・・ | 3 |  | General 34、Adelic 6 |
| ・・・シーソー恒等式・・・・・・・ | 3 |  | General 2 |
| ・・・シーソー恒等式・・・・・・・・・・・ | 3 |  | General 1 |
| ・・シーソー恒等式・・・・・・・ | 3 |  | Adelic 26、General 10 |
| ・シーソー恒等式・・ | 3 |  | Adelic 22、General 10、Weil 6 |
| ・・・シーソー恒等式・・・・・・・・・ | 3 |  |  |
| ・・シーソー恒等式・・・・・ | 3 |  | General 2、Adelic 1、Weil 1 |
| ・・・ | 2 |  | General 11、Adelic 6、Weil 4 |
| ・・・・・ | 2 |  | General 25、Adelic 2 |
| ・・・・・ | 2 |  | General 19、DiscreteSeries 2 |
| ・・・・・・・・・・・ | 2 |  |  |
| ・・・・・・・・・・・・・・・・ | 2 |  | General 17、Adelic 13 |
| ・・・シーソー恒等式・・・・・・ | 2 |  |  |
| ・シーソー恒等式・・・ | 2 |  |  |
| ・・・・・ | 2 |  | General 37、Adelic 9、DiscreteSeries 2 |
| ・シーソー恒等式・・・・・ | 2 |  | General 18、Adelic 9 |
| ・・・・ | 2 |  | Adelic 13、General 4 |
| ・ | 2 |  |  |
| ・・・・・・・・・ | 2 |  | General 16、Adelic 3 |
| ・・・・ | 2 |  | General 18、Adelic 5 |
| ・・・ | 2 |  | Adelic 4 |
| ・・・・・・・ | 2 |  | General 1 |
| ・・・・・・・・ | 2 |  | General 30、Adelic 9、DiscreteSeries 1 |
| ・・・・・・ | 2 |  | Adelic 12、General 1 |
| ・・・シーソー恒等式・・・・・・ | 2 |  |  |
| ・・・シーソー恒等式・・・・ | 2 |  | Adelic 21、General 4、DiscreteSeries 2 |
| ・シーソー恒等式・・ | 2 |  |  |
| ・・・シーソー恒等式・・・・・・ | 2 |  | General 6、Adelic 1 |
| ・・・シーソー恒等式・・・・・ | 2 |  | General 1 |
| ・・・シーソー恒等式・・・・・・・・・ | 2 |  | General 2、Adelic 1 |
| ・・・シーソー恒等式・・・・・・・・ | 2 |  |  |
| ・・・シーソー恒等式・・・・・・・・・・・・・ | 2 |  | CM 2 |
| ・・・・・・・・・ | 2 |  | General 26、Adelic 7 |
| ・・・・・・ | 2 |  | General 8 |
| ・・・・・・・・・ | 2 |  | General 26 |
| ・・・・・・・・・・ | 2 |  | General 14、DiscreteSeries 6 |
| ・・・・・・・・・・・・・ | 2 |  | General 26 |
| ・シーソー恒等式・・・ | 2 |  | General 3、Adelic 1 |
| ・・シーソー恒等式・・・・ | 2 |  | Weil 8、General 6、Adelic 6 |
| ・・・・ | 2 |  |  |
| ・・・・・・・・・・・・・ | 1 |  | General 12 |
| ・・・シーソー恒等式・・・・・・・・・・ | 1 |  |  |
| ・・・・・・・・・・・・ | 1 |  | General 11、Adelic 2、DiscreteSeries 1 |
| ・・・ | 1 |  |  |
| ・・・シーソー恒等式・・・・・・・・・・・・・・・ | 1 |  | CM 4、General 1 |
| ・シーソー恒等式・ | 1 |  |  |
| ・・・シーソー恒等式・・・・・・・・・・・・・・ | 1 |  | General 2 |
| ・・・シーソー恒等式・・・・・・・・ | 1 |  | Adelic 5 |
| ・・シーソー恒等式・・・ | 1 |  | General 2 |
| ・・・シーソー恒等式・・・・・ | 1 |  |  |
| （どの枝からも届かない：star_inequality が直接使う） | 1 |  |  |
| ・・・シーソー恒等式・・・・・・ | 1 |  |  |
| ・・・シーソー恒等式・・・・ | 1 |  | Adelic 8、General 4、Weil 2 |
| ・・・シーソー恒等式・・・・・・・・・・・・ | 1 |  |  |
| ・・・・・・ | 1 |  |  |
| ・・・・・・ | 1 |  |  |
| ・・・・・・・・・・・ | 1 |  | General 23、DiscreteSeries 5 |
| ・・・シーソー恒等式・・・・・・・・・・・・・・・ | 1 |  |  |
| ・・・・・・ | 1 |  | Adelic 7、General 4 |
| ・・・シーソー恒等式・・・・・・・・・・・ | 1 |  | General 4 |
| ・・・・・ | 1 |  | General 4 |
| ・・シーソー恒等式・・・・・・・・ | 1 |  |  |
| ・・・シーソー恒等式・・・・・・・ | 1 |  |  |
| ・・シーソー恒等式・・・・・ | 1 |  | General 4 |
| ・・・・・・・・・・・・・ | 1 |  | General 4 |
| ・・・・・ | 1 |  | General 3、Adelic 2 |
| ・・・ | 1 |  | General 12、DiscreteSeries 1 |
| ・・・シーソー恒等式・・・・・・ | 1 |  |  |
| ・・・・・ | 1 |  | Adelic 16、Weil 12、General 4 |
| ・・・シーソー恒等式・・・・・・・・・・・・・・・ | 1 |  | General 9、Adelic 1 |
| ・・・・・・・・・・ | 1 |  | General 3、Adelic 2 |
| ・・・・・・ | 1 |  |  |
| ・・・・・・・ | 1 |  | General 1 |
| ・・・シーソー恒等式・・・・・・・・ | 1 |  |  |
| ・・シーソー恒等式・・・・ | 1 |  | General 2、Adelic 1、Weil 1 |
| ・・シーソー恒等式・・・・ | 1 |  | Adelic 4、General 1 |
| ・・ | 1 |  |  |
| ・・・・・・・・・・・・ | 1 |  | General 3、Adelic 1 |
| ・・・・・・・ | 1 |  |  |
| ・・・シーソー恒等式・・・・・ | 1 |  |  |
| ・・・・・・・・・・・・・ | 1 |  | General 3、Adelic 1 |
| ・・・・・・・・・ | 1 |  | Adelic 5、General 3 |
| ・・・シーソー恒等式・・・・・・・・・ | 1 |  |  |
| ・・・・・・・・・ | 1 |  | General 10、Adelic 2、DiscreteSeries 1 |
| ・・・シーソー恒等式・・・・・ | 1 |  | DiscreteSeries 4、General 3、Adelic 3 |
| ・・・シーソー恒等式・・・・・・・・・・・・・ | 1 |  |  |
| ・・・・ | 1 |  | General 2 |
| ・・・シーソー恒等式・・・・・・・ | 1 |  |  |
| ・・・・ | 1 |  |  |
| ・・・・・・・・ | 1 |  | General 12、Adelic 1 |
| ・・・・・・・・・・ | 1 |  | General 3、Adelic 2 |
| ・・・・・・・・・ | 1 |  | General 2 |
| ・・・・・・・・・ | 1 |  | General 4、ClassField 1 |
| ・・・ | 1 |  |  |
| ・・・シーソー恒等式・・・・・・・・・・・・・・ | 1 |  |  |
| ・・・シーソー恒等式・・・・・・・・・・・・・・ | 1 |  | CM 4、General 1 |
| ・・・・ | 1 |  | General 4 |
| ・・シーソー恒等式・・・・ | 1 |  |  |
| ・・・・・・・・・・ | 1 |  | General 3 |
| ・・・・・・・ | 1 |  |  |
| ・・・ | 1 |  | Adelic 4、General 4、SiegelWeil 3 |
| ・・・シーソー恒等式・・・・ | 1 |  | Adelic 11、General 5、Weil 1 |
| ・・・シーソー恒等式・・・・・・・・・・・・・・・・ | 1 |  |  |
| ・・・シーソー恒等式・・・・・・・・・・・・・・ | 1 |  | General 2 |

## 4. 枝と共有の部分の間の辺

支配木の性質から、外から枝の中へ入る辺は、枝の頂点へのものしか無い。枝から共有の部分へ出る辺の本数：

| 枝 | 共有の部分への辺 | 他の枝の頂点への辺 |
|---|---:|---:|
|  | 22458 | 326 |
|  | 5489 | 65 |
|  | 4273 | 13 |
| シーソー恒等式 | 3397 | 65 |
|  | 1553 | 3 |
|  | 1339 | 0 |
|  | 166 | 0 |
|  | 1320 | 5 |
|  | 709 | 3 |
|  | 514 | 1 |
|  | 1259 | 3 |
|  | 175 | 1 |
|  | 76 | 0 |
|  | 408 | 0 |
|  | 653 | 4 |
|  | 244 | 0 |
|  | 282 | 25 |
|  | 407 | 3 |
|  | 109 | 0 |
|  | 896 | 4 |
|  | 250 | 2 |
|  | 276 | 0 |
|  | 267 | 3 |
|  | 172 | 14 |
|  | 50 | 0 |
|  | 229 | 8 |
|  | 50 | 4 |
|  | 126 | 0 |
|  | 161 | 0 |
|  | 198 | 0 |
|  | 131 | 0 |
|  | 342 | 8 |
|  | 195 | 1 |
|  | 161 | 7 |
|  | 49 | 0 |
|  | 87 | 0 |
|  | 113 | 0 |
|  | 48 | 0 |
|  | 215 | 0 |
|  | 32 | 1 |
|  | 337 | 0 |
|  | 9 | 0 |
|  | 104 | 0 |
|  | 128 | 0 |
|  | 15 | 0 |

## 5. 枝の頂点どうしの関係

`New.star_inequality` が直接使う枝：（`New.Data.integral_forms_long_of_targetIndexNorm_le`）、（`New.Data.exists_targetMinorCoordinates_projectedPoincare`）、（`New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le`）、シーソー恒等式（`New.Data.seesaw_identity`）、（`New.Data.isNearIsometry_e₀_comp_scaledPoincare`）、（`New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top`）、（`New.Data.le_finrank_ramifiedSourceForm`）、（`New.Data.compositeLiftLogError_le_errorUnit`）、（`New.exists_few_translates_finrank_map_ge`）。
ほかの枝は、二つ以上の枝から使われるので、支配木では `star_inequality` の直下に出る（道具の枝）。

| 枝の頂点 | この頂点を直接使う宣言 | その枝から届く他の枝の頂点（推移的に簡約） |
|---|---|---|
|  | `New.star_inequality` | 、、、、、、 |
|  | `New.star_inequality` | 、、、 |
|  | `New.star_inequality` | 、、、、 |
| シーソー恒等式 | `New.star_inequality` |  |
|  | `New.BesselSeriesData.enorm_amplitudeSum_sq_le`、`New.BesselSeriesData.linkSecondMoment_le_of_le_frameIntersectionPlaceNormProd` | 、、 |
|  | `New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_inSameLinkClass_le`、`New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_not_inSameLinkClass_le` |  |
|  | `New.DiscreteSeries.IsSteep.stationaryBesselPoint_spec`、`New.DiscreteSeries.IsSteep.stationaryPeriodPoint_spec` |  |
|  | `New.Data.isNearIsometry_e₀_comp_scaledPoincare`、`New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` | 、 |
|  | `New.BesselSeriesData.framePairSaturationIndex_mul_discriminant_leftTermLatticeInCommonLink_le`、`New.BesselSeriesData.isLatticeOfRank_and_pairDiscriminant_le` | 、 |
|  | `New.Data.besselSystem_hasLocalBounds`、`New.Data.besselSystem_spec`、`New.Data.filling`、`New.Data.poincareAt_besselPoint_besselForm`、`_private.New.BesselPoincare.LevelAndVolume.0.New.Data.gradedLatticeBasis_filling_eq` | 、 |
|  | `New.Data.hasAmplitudeBlocks_scaledPoincare`、`New.Data.isNearIsometry_e₀_comp_scaledPoincare`、`New.Data.poincareAt_besselPoint_besselForm`、`New.Data.poincare_eq_poincareMap_comp`、`New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` | 、、 |
|  | `New.IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot`、`New.Parameters.hasNormalForm_jetSeries_atRoot` |  |
|  | `New.DiscreteSeries.IsSteep.stationaryBesselMatrices_spec`、`New.DiscreteSeries.IsSteep.stationaryMatrices_even` |  |
|  | `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le`、`New.Floors.IsCutBessel.formConst_mul_lintegral_le` | 、 |
|  | `New.star_inequality` | 、、、 |
|  | `New.BesselSeriesData.integral_classCutoff_eq_unipotentCovolume`、`New.BesselSeriesData.lintegral_classCutoff_mul_prod` |  |
|  | `New.Parameters.hasNormalForm_jetSeries_atRoot`、`New.Parameters.norm_jet_jetSeries_le_one` |  |
|  | `New.BesselSeriesData.secondMoment_compl_besselS_le`、`New.BesselSeriesData.sqrt_secondMoment_compl_besselS_le` | 、 |
|  | `New.BesselSeriesData.IsFillingData.vectorFixerOnPlaces_spec`、`New.BesselSeriesData.sum_norm_reducedCharMean_sq_le`、`New.BesselSeriesData.sum_norm_sum_cosetAmplitude_sq_le` |  |
|  | `New.star_inequality` | 、、 |
|  | `New.BesselSeriesData.IsNearPairOverAgreeingBlock.pairDiscriminant_sq_le`、`New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_inSameLinkClass_le` |  |
|  | `New.BesselSeriesData.exists_hasLevelLifts_linkDiscSq_le`、`New.BesselSeriesData.leadingIsotropicRowsIndex_mul_framePairSaturationIndex_ne_zero` |  |
|  | `New.Floors.IntegralPlace.IsLargeLatticeData.enorm_floorForm_le`、`New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_formMajorant_ne_top`、`New.Floors.IntegralPlace.IsLargeLatticeData.setLIntegral_compl_congruenceSubgroup_le_pow` | 、、 |
|  | `New.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`、`New.Rows.norm_map_modKernelScaleAt_mul_modKernelStdSpace_le` |  |
|  | `New.BesselSeriesData.card_reducedImage_besselS`、`New.Data.mainSecondMoment_div_identitySecondMoment_mem_Icc` |  |
|  | `New.Data.levelFrame_spec`、`New.Data.shortPairedOrbit_spec`、`New.Parameters.squareFrameVector_spec` |  |
|  | `New.Parameters.norm_jet_jetSeries_le_pow`、`New.Rows.norm_modKernelScaleAt_mul_modKernelStdSpace_le_one` |  |
|  | `New.BesselSeriesData.enorm_amplitudeSum_le_orbitBound_top`、`New.BesselSeriesData.lintegral_boxCutoff_le_of_average`、`New.BesselSeriesData.measurable_classCutoff`、`New.BesselSeriesData.mem_frameBox_of_classCutoff_ne_zero`、`New.BesselSeriesData.tsum_classCutoff_eq_one` |  |
|  | `New.BesselSeriesData.UnipotentCharAgreesOnConjugateIntersection.hasCellRank_sub_finrank`、`New.BesselSeriesData.UnipotentCharAgreesOnConjugateIntersection.hasNormOneCommonFrameTail_zero` |  |
|  | `New.star_inequality` |  |
|  | `New.Floors.Gauge.lintegral_indicator_le_of_section`、`New.Floors.Gauge.sq_lintegral_le_mul_lintegral`、`New.Floors.Gauge.sq_lintegral_mul_comp_weylElem_inv_le_of_section` |  |
|  | `New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark`、`New.Data.localSourceModule_spec`、`New.Data.weylNormSq_compositeLift_le` |  |
|  | `New.BesselSeriesData.isLatticeOfRank_pairLattice`、`New.BesselSeriesData.pairDiscriminant_sq_le` |  |
|  | `New.LValueData.map_pairLift`、`New.Parameters.norm_jet_translate_le` |  |
|  | `New.Floors.IntegralPlace.IsLargeLatticeData.hasInverseVolumeLowerBound_of_notMem_congruenceSubgroup`、`New.Floors.IntegralPlace.IsLargeLatticeData.smallStableProductIndices_nonempty` |  |
|  | `New.BesselSeriesData.HasCellRank.finrank_link_inf_eq_add_two`、`New.BesselSeriesData.HasCellRank.finrank_link_inf_le`、`New.BesselSeriesData.le_finrank_commonLinkX₀Projection_add`、`New.BesselSeriesData.termDisc_eq_zero_iff_of_link_eq` |  |
|  | `New.Floors.IntegralPlace.IsLargeLatticeData.hasInverseVolumeLowerBound_of_notMem_congruenceSubgroup`、`New.Floors.IntegralPlace.IsLargeLatticeData.smallStableProductIndices_nonempty`、`New.Floors.IsCutBessel.dualNormLowerBoundIndices_nonempty` |  |
|  | `New.Data.isStd_spaceY_of_le`、`New.Data.isUnit_gradedLatticeBasis`、`New.Data.spaceY`、`New.Data.spaceY_gram_eq`、`_private.New.AutomorphicForm.Spaces.GradedLiftSpaces.0.New.Data.spaceYFiniteChange_mem_and_reduce_eq_one` |  |
|  | `New.Data.charpoly_heckeOnGood_eq`、`New.Data.finrank_goodForm_inf_eigenPart_eq`、`New.Data.targetDim_eq_finrank_goodForm_spaceW` |  |
|  | `New.CMLattice.norm_coeff_exponentSeries_sub_le_of_inert`、`New.CMLattice.norm_coeff_exponentSeries_sub_le_of_ramified` |  |
|  | `New.star_inequality` |  |
|  | `New.CMLattice.exponentFrobeniusTail_spec`、`New.CMLattice.exponentLeadingCoeff` |  |
|  | `New.Data.ChainTensor`、`New.Data.ChainTensor.IsInvariant`、`New.Data.ClearsProjection`、`New.Data.CriticalPair.algPartMultiplier_spec`、`New.Data.CriticalPair.denomBound_smul_normalizedPairLift_mem_integralForm`、`New.Data.CriticalPair.detPeriodMeasure` ほか |  |
|  | `New.Floors.Gauge.formMajorant_sq_le_of_hasInverseVolumeLowerBound`、`New.Floors.Gauge.formMajorant_zero_sq_le_of_hasInverseVolumeLowerBound` |  |
|  | `New.star_inequality` |  |

## 6. 大きい枝の中（支配木で二段下まで）

各行は、その枝の中で支配する宣言が 10 以上のもの。数は支配する New の宣言の数（自身を含む）。主張は docstring の先頭。

### ：`New.Data.integral_forms_long_of_targetIndexNorm_le`（4736）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.exists_isRegularFamily` | 1977 | LowerBound.RegularFamily | At every prime and embedding, the members of the family satisfy the specified local allowances for inverse ratios, projections to all lifts and main-pair pairings. |
| 2 | `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 1976 | LowerBound.RegularFamily.TwistAtOnePrime | At the specified prime and embedding there is an `m`-fold twist with prime-to-`p` modulus, the inverse-ratio bound, and the separate bounds for the projection and the main-pair pairing. |
| 1 | `New.Exchange.exchange_identity` | 325 | Exchange.ExchangeIdentity | Let `W`, `V`, `V'` have ranks `｜n｜ = ｜b｜ + ｜a｜` (split by `σ`), `｜a｜ = ｜b｜ + 2e`, `｜b｜`. Let `W` have as many negative signs `q` as `V` and `V'` together, with `2q + 2 ≤ ｜n｜ ≤ 2 μ + 2q`, and let `v` be a real Schwartz ve… |
| 2 | `New.Exchange.exchange_of_matches` | 99 | Exchange.PlaneDescent.StandardExchange | Let `W₀ = H ⊕ W` with `H` a hyperbolic plane, and let `W` have even rank `rk V' + rk V` (`σ`, `h_even`) and as many negative signs as `V'` and `V` together (`h_signs`). Let `z` for `(W₀, W₀)` and `y` for `(V', W)` be rea… |
| 2 | `New.Exchange.standardExchangeAt_of_periodIdentity` | 63 | Exchange.TopOfTower.ParabolicThetaPeriods | Let `D` split `X` as `W₁` plus a hyperbolic space, where `W₁` has even rank, and let `D₁` split `W₁` as `W` plus a hyperbolic plane. Let both splittings be adapted. Let `v`, `v'` be Schwartz vectors in the real (Fock) da… |
| 2 | `New.Exchange.exists_normalizedEqualRankPeriod_eq_const` | 53 | Exchange.EqualRankPeriod.NormalizedPeriod | The value of the equal rank ratio. Let `rk W = 2 k + 2 q`, where `q` is the number of negative signs of `W`, and `k ≤ μ` at every infinite place. There are a Schwartz vector (all Fock moments finite) `v` for `(H ⊕ W, H ⊕… |
| 2 | `New.Exchange.exists_equivariantLift_for_ramifiedThetaDifference` | 24 | Exchange.MatchedFunctions.EquivariantDifference | Let `𝔠` be a split tame character, with character `ν` of the norm-one ideles and finite set `S` of ramified places, and let `υ` be the splitting Hecke character of the Weil data. Let `rk W = rk V' + rk V` be even, `v`, `… |
| 1 | `New.Data.isComparisonOperator_comparisonOp` | 305 | LowerBound.ComparisonOperators.OperatorHeight | The operators `U_ϑ = comparisonOp j L ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`, one for each twist `ϑ`, satisfy `IsComparisonOperator`. Here `glue_ϑ = glue j ϑ L` builds a form on `V_j` from a tuple of forms o… |
| 2 | `New.Rows.periodLift_injective` | 92 | LowerBound.ComparisonOperators.GluingMaps | The map `periodLift j` from good forms on `W_j` to tuples of forms on `V°` is injective. |
| 2 | `New.Rows.isIntegralAndSmall_firstFactor` | 27 | LowerBound.ComparisonOperators.FirstFactorPairings | The values of the first factor `φ″_{ϑ,i}` are integral away from the level of `ϑ`, and, if `Q` is empty, their conjugates have squared norm at most `exp (f m b log² b)` (`IsIntegralAndSmall`). |
| 2 | `New.Rows.twistFactor_mul_inner_adjoint_glue` | 23 | LowerBound.ComparisonOperators.GluingMaps | Let `y` be a good form on `W_j` and `ζ` a tuple of forms on `V°`. Take the inner product of `ζ` with the adjoint of the gluing map `glue j ϑ L` at the theta lift of `y`, and multiply it by `c ϑ`, the scalar that carries … |
| 2 | `New.Data.isOrthogonalToFalseLifts_comparisonOp` | 17 | LowerBound.ComparisonOperators.OperatorHeight | Let `D` be the data of the chain of lifts, `1 ≤ j ≤ D.m` and `ϑ` a twist. Let `z` be a lift: a form on `V_j` in the range of the theta lift `D.goodLift ϑ j` of the good forms on `W_j`; `D.descentPair ϑ j` is the datum of… |
| 2 | `New.Data.hasWeightNormSqLeIf_stackedDetProd` | 16 | LowerBound.ComparisonGeometry.LineCoordinates | At the `j`-th lift, take the product of the determinants of the constant rows `constantRows j i Y` stacked over variables with rows `FirstFactorIndex j`, as a polynomial in the first `D.posRank j` columns. Specialise the… |
| 2 | `New.Data.normSqAt_comparisonOp_le` | 16 | LowerBound.ComparisonOperators.OperatorHeight | Let `φ` be a form on `V_j`, the target of the `j`-th lift at the trivial twist `1`, and `φ.normSqAt σ` the weighted sum over classes of the squared norms of its values after applying an automorphism `σ` of `ℂ`. The opera… |
| 2 | `New.Data.thirdExchangeLeftSide_eq_kernelClassSum` | 12 | LowerBound.CarrierForms.ClassSumExchanges | If `u * w` is the matrix `Λ` of `i`, the left side of the third exchange is the theta series `kernelClassSum` on `U(W_j)`: the class sum, at the level cut out by the rows `w`, of kernels with the vectors `leftSideSeries … |
| 1 | `New.Data.mainPairTestCoefficient_spec` | 305 | LowerBound.HeckeValues.TestFormPairings | If `y` is a nonzero point of the integral vacuum, the test coefficient is nonzero, has the stated bound at infinity, and bounds a test-form pairing at each prime and twist of coprime modulus. The coefficient is the produ… |
| 2 | `New.Data.sharpnessVacuumScale_spec` | 259 | JetEstimates.Sharpness.AdmissibleData | Sharpness. Let `D` be admissible data for the parameters `P`, with `K = ℚ(√-d)` for the prime `d = P.d` and `E = D.E = P.E D.towerExp` the extension of `K` by the roots of unity of order `q₁ = D.q₁`. For degrees `l` with… |
| 2 | `New.Data.monomialKernelTestForm_spec` | 27 | LowerBound.HeckeValues.TestFormPairings | Seesaw factorisation. Let `p` be a prime with a chosen embedding `ℂ → ℂ_p`. Let `mainPair` be a main pair for `j` with point `z = mainPair.z`, and let `X` be the lift data of `mainPair` at the twist `ϑ`, with `p` prime t… |
| 1 | `New.Data.span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` | 183 | LowerBound.AuxiliaryFormSpanning | The normalized first-path scalar is nonzero, is one at the trivial twist, and has the prescribed modulus. Its auxiliary forms span the target space. The former `exists_span_isAuxiliaryForm_eq_top` bundled the scalar and … |
| 2 | `New.Data.span_short_lifts_eq_top` | 180 | LowerBound.AuxiliaryForms.SpanningForms | Short forms with integral lifts span the forms of principal level, for the given period transfer factors. |
| 1 | `New.Data.exists_transfersPeriods_first_last` | 143 | LowerBound.AuxiliaryForms.DiagonalTurns | There are numbers `c ϑ ≠ 0` whose absolute value is the product over `i, j < m` of `turnRatio i j ϑ`, up to a constant and a power of `Nm Q`, with `Q` the modulus of the twist `ϑ`, such that path data `Ψ'` on the first p… |
| 2 | `New.Data.exists_transfersPeriods_of_turn` | 115 | LowerBound.AuxiliaryForms.DiagonalTurns | One turn. For `i, j < m` there are numbers `c ϑ ≠ 0`, of absolute value `turnRatio i j` up to a constant and a power of `Nm Q`, with `Q` the modulus of `ϑ`, such that for every turn at `(i, j)` path data `Ψ'` on the old … |
| 2 | `New.Data.firstLastPathDatum_spec` | 23 | LowerBound.AuxiliaryForms.DiagonalTurns | The recursion transfers the periods with the product of the supplied single-turn factors. |
| 1 | `New.Rows.stdClassSum_gramForm_kernelVector_eq_zero` | 142 | LowerBound.FalseLifts.PeriodVanishing | The case of `stdClassSum_gramForm_eq_zero` in which `ϑ h` is `kernelVector O b 𝔪 Ψ κ g h`, the vector of the values at `(g, h)` of the conjugate theta kernels of the pair `O.W, I_l`, one for each basis polynomial of weig… |
| 2 | `New.Rows.stdClassSum_gramForm_eq_zero` | 138 | LowerBound.FalseLifts.KernelPeriodVanishing | Let the archimedean parameter `l₀` on `W` correspond to the parameter `O.paramV` on `I_n` (`O.FitsParams`), and let the residue characters `O.tamePart` be nontrivial at the twist places. Let the algebraic form `Ξ` on `U(… |
| 1 | `New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant` | 93 | LowerBound.ChainDeterminants.RallisProductDeterminant | There are a constant `C > 0` and an integer `e` such that for every `m`-fold twist `ϑ` `det (Θ* Θ) = (C (Nm Q) ^ (e / 2) ∏_{1 ≤ i < j ≤ m} quotientRatio i j ϑ) ^ d ∏_{1 ≤ j ≤ m} λ_j`. Here `Θ = D.Θ ϑ` is the chain of lif… |
| 2 | `New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct` | 34 | LowerBound.ChainDeterminants.RallisProductDeterminant | **Norm of the chain.** For an `m`-fold twist `ϑ` let `Θ = D.Θ ϑ` be the chain of lifts from forms on `Y₀` to forms on `Y_m`, restricted to the target forms. There are a constant `C > 0`, an integer `e` and numbers `c ϑ` … |
| 2 | `New.Data.normDet_goodLift_sq_eq` | 19 | LowerBound.ChainDeterminants.RallisProductDeterminant | For `j : D.LiftIndex`, so `1 ≤ j ≤ m`, there is a constant `A ≠ 0` with the following property. For every tame character `ϑ`, let `u = D.goodLift ϑ j` be the lift `singleLift` restricted to the good forms on `W_j = D.spa… |
| 2 | `New.Data.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm` | 18 | LowerBound.ChainDeterminants.RallisHeckeOperator | Let the doubled parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`: at each infinite place its entries are distinct and have the parity of `card D.RowIndex - 1`, and entries with different signs are a… |
| 1 | `New.Data.exists_isTriangle` | 73 | LowerBound.ChainDeterminants.ChainGramForms | There are linear maps `d`, the descents, from `(i, n + 1)` to `(i + 1, n)` with the following properties. With the theta lifts `triangleLift` from `(i, n)` to `(i, n + 1)`, the group orders `triangleGLCard` as weights an… |
| 2 | `New.Data.exists_triangleTransposedLift_adjoint_comm` | 32 | LowerBound.ChainDeterminants.ChainGramForms | The second commutation relation in adjoint form, in the triangle `z = false` (the twisted one), for `i + n + 1 < D.m`, the number of lifts of the data `D`. The transposed lifts `triangleTransposedLift` go from `(i, j + 1… |
| 1 | `New.Exchange.one_square_identity_of_isEdgeFamily` | 48 | Exchange.Squares | The case of `New.Exchange.equivariant_and_exists_sum_eq_of_areMatched` in which the characters of `[U(1)]` come from two families `a`, `b` indexed by finite types: `a` on the pairs `(U₁, V)` and `(V', U₂)`, `b` on `(U₂, … |
| 2 | `New.Exchange.equivariant_and_exists_sum_eq_of_areMatched` | 43 | Exchange.Squares | One square: two ways to lift forms from `U₁` to `U₂`, through `V` or through `V'`, transform by the same character and agree on matched functions up to a constant. Let `E` be a CM field with Weil data, which fix a splitt… |
| 1 | `New.Exchange.exists_classSum_eq_thetaIntegral_up_to_scale` | 33 | Exchange.DefiniteClassSums | Exchange a multiple of the class sum for `I_a` with the integral over `[U(V')]`. The ranks are `n = m + l = b + a`, `m = p + a`, `b = p + l`, `a = b + 2*gap`, and `2*l + 2 ≤ n`. The spaces `W` and `V'` each have `l` nega… |
| 2 | `New.Exchange.exists_twistedClassSum_comparison` | 27 | Exchange.DefiniteSpace.DeterminantKernels | Explicit exchange of theta kernels with the positive definite standard partner `I_a`. Let `W` have rank `n` and let `V'` have rank `b`, with `l` negative signs in each. The rank relations are `n = m + l = a + b = 2*l + 2… |
| 1 | `New.Rows.exists_gluingLattices` | 24 | LowerBound.ComparisonOperators.GluingData | Every residue matrix can be assigned an admissible lattice. Build the family by inserting each matrix in the finite residue space. |
| 2 | `New.Rows.DividedSplitting.exists_isGlued` | 23 | LowerBound.ComparisonGeometry.GluedLattices | Let `V.ε : N ⊕ m ≃ n` split the indices, let `ϖ` generate the product of the chosen places of `O`, and write `ι_e` for the inclusion matrix of `e`. For every `a × N` matrix `s` modulo `ϖ²` there is a divided lattice `L` … |
| 1 | `New.Data.norm_map_normalizedMainPairReciprocal_one_le` | 23 | LowerBound.HeckeValues.MainPairReciprocal | The archimedean bound for the reciprocal at the trivial twist. |
| 2 | `New.Data.norm_map_untwistedNormMultiplier_le` | 22 | LowerBound.HeckeValues.UntwistedPairNorm | The bound at infinity for the multiplier of the untwisted main lift. Taking the quotient cancels the common rank-dependent factor in the squared norms. |
| 1 | `New.Data.norm_map_normalizedLiftVolumeReciprocal_one_le` | 22 | LowerBound.SingleLiftVolumeReciprocal | The archimedean bound for the normalized lift reciprocal, with the trivial twist throughout. |
| 2 | `New.Data.IsComparisonOperator.norm_map_det_liftCompression_le` | 18 | LowerBound.ComparisonOperators.OperatorHeight | Let `U` be a comparison operator on the forms on `V_j`, the target of the `j`-th lift, and `pr U_1 = liftCompression U 1` its compression to the range of the untwisted lift. The image of `det (pr U_1)` under every ring a… |
| 1 | `_private.New.LowerBound.TheoremC.0.New.Data.chainReciprocalExponent_add_sum_le` | 20 | LowerBound.TheoremC | Sum the finite-place costs and combine the prime sum with the archimedean jet sizes. |
| 1 | `New.Data.isBranchingPairing_lastPathBranching` | 16 | LowerBound.AuxiliaryForms.LastPathData | The matrix `lastPathBranching` is a branching pairing for the weights and parameters at the nodes `(true, m, m)` and `(false, m, m)`. |
| 1 | `New.LValueData.inner_pairLift_self_eq_L` | 16 | ThetaLift.PairLifts.CharacterLiftNorm | The squared norm of the lift `X.pairLift`. Here `X` consists of chosen and twist places, row lengths, and a character `μ = X.u1Char` of `U(1)(𝔸)` of weight `-(X.rowLength τ + k)` at each infinite place `τ`, whose tame pa… |
| 1 | `New.TwistedLattice.norm_padic_mul_det_gram_one_le_of_volume_mul_eq` | 14 | ProductFormula.ProductFormula | Bound the Gram determinant at the trivial twist multiplied by `F 1`, using the value of `F` at a single allowed twist. The equality of the normalized volumes `F ξ * L.volume ξ = F 1 * L.volume 1` allows the Gram determin… |
| 2 | `New.TwistedLattice.nnnorm_padic_scaled_det_gram_le_minorNorm_mul` | 12 | ProductFormula.ProductFormula | Complete the family with rows that become integral after multiplication by a single scalar. At the two conjugate embeddings, only the maximal minor norms of the original family remain. |
| 1 | `New.Data.triangleFirstLiftRallis_spec` | 13 | LowerBound.ChainDeterminants.FirstTriangleLift | Injectivity and inner product formula for `a = triangleFirstLift z ϑ i`, which copies a form from the corner `(0, 0)` of the triangle `z` to `(i, 0)` and lifts it to `(i, 1)`. Here `i < D.m`, the number of lifts of the d… |
| 1 | `New.Rows.modKernelScale_spec` | 12 | ThetaLift.Kernels.DefiniteKernelSize | The normalization is nonzero, clears denominators and satisfies the bound with the actual residue and jet factors. |
| 1 | `New.Data.exists_firstPathPeriodTransfer` | 11 | LowerBound.AuxiliaryForms.LowerChainPairings | The analytic period transfer provides the factors and the proportionality at the restriction point. |
| 2 | `New.Data.gridPeriodsProportionalTo_lastPathPeriod` | 10 | LowerBound.AuxiliaryForms.LastPathPeriods | The last-path period factors through the finite pairing sum with the explicit real coefficient. Formerly `isProportional_lastPathPeriod`. |
| 1 | `New.Data.fitsParams_descentPair` | 11 | ThetaLift.SingleLifts.DescentPairOfData | The doubled parameter 2ς = `D.paramW` on W_j fits the j-th descent pair (W_j, V_j), that is: * it corresponds to the doubled parameter `paramV` on V_j; * at every infinite place, `numbering c` is the position, counted fr… |
| 2 | `New.Data.paramsCorrespond_descentPair` | 10 | ThetaLift.SingleLifts.DescentPairOfData | Let `ϑ` be a tame character and 1 ≤ j ≤ m. The doubled parameter 2ς = `D.paramW` on W_j (signs `D.signsW j`) and the doubled parameter `paramV` of the j-th descent pair `D.descentPair ϑ j` on V_j (all signs +) correspond… |
| 1 | `New.Data.isPathDatum_firstPathDatum` | 11 | LowerBound.AuxiliaryForms.GridFirstColumns | Put `m = D.m`. The function `Ψ⁰ = firstPathDatum ϑ`, the weighted sum of the translates of the indicator `firstPointDatum`, is a path datum on the first path, the edges from `(z, 0, i)` to `(z, 0, i + 1)` with `i < m`. I… |

頂点の直下のうち、支配する宣言が 10 未満のもの：773 個（計 915 宣言）。

### ：`New.Data.exists_targetMinorCoordinates_projectedPoincare`（1099）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow` | 604 | UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation | **Colength.** Let `Λ` be a marked set of primes above the exceptional non-split prime `p < x₁`, `Y` the product over `l ∈ Λ` of the Hecke operators at `l` scaled by `p ^ heckeScalingExponent l`, and `M` the module of int… |
| 2 | `New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator` | 600 | UpperBound.Divisibility.ExceptionalPrimes.MarkOperator | Let `Λ` be a marked set of finite places above `p`, let `l ∈ Λ`, and let `j₀` be a natural number. The scaled Hecke operator at `l` acts on `D.SourceForm`, the forms of weight `D.columnCount` and level `D.levelX 0`; it i… |
| 1 | `New.Data.localSourceModule_spec` | 317 | UpperBound.Divisibility.LocalDivisibility | Let `l = localSourceColengthExponent p` and `S = localSourceModule p`. The exponent satisfies `l ≤ allowedLoss p * dim(SourceForm)` and `ColengthDvd IntegralSourceForm S (p ^ l)`. For each twist of level prime to `p` and… |
| 2 | `New.Data.gaugeLe_compositeLift_at_N` | 95 | UpperBound.Divisibility.LevelPrime.ValuationAtLevel | **The prime `N`, valuation.** Let `m` be the number of lifts, `f` the number of infinite places of `E`, `b` the weight and `M` the principal level of the data `D`. Let `ϑ` be a twist, a character of `U(1)` of weight `0` … |
| 2 | `New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark` | 72 | UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation | Let `Ψ` be a chain datum for the twist `ϑ`, with `p` prime to the norm of the level of `ϑ`. Let `Λ` be a full mark: a set of primes above the exceptional non-split prime `p < x₁`, disjoint from its conjugate and induced … |
| 2 | `New.Parameters.norm_schurJet_jetSeries_le_of_charges_factorialLoss` | 68 | JetEstimates.Divisibility.VacuumJetBounds | **Divisibility of Schur entries at a non-split prime `p`.** Let `f` be standard data of level one on the space `Hom(stdSpace n, stdSpace n')` of `n' × n` matrices, and `c` a `p`-integral number. Let `F` be the Taylor ser… |
| 2 | `New.Data.le_divisibilityBound` | 28 | UpperBound.Divisibility.GainComparison | **Only collisions lose.** Let the prime `p` be below the cut-off `x₁` and non-split in `K = ℚ(√-d)`, let `j < m`, the number of lifts, and let `S` be any set of infinite places of `E`. The bound `divisibilityBound p j S`… |
| 1 | `New.Data.exists_sourceColengthNorms` | 17 | UpperBound.ProjectedPoincareLocalBounds | Choose source coordinates and colength bounds simultaneously at all embeddings. The bound at a rational prime is the supremum over the embeddings at that prime. |
| 1 | `New.Data.targetIndexNorm_projectedPoincare_le` | 10 | UpperBound.ProjectedPoincareMinors | The full-family minor bound for projected Poincaré forms at one twist. The loss is charged once for each translate, including when its block of the family is empty. |

頂点の直下のうち、支配する宣言が 10 未満のもの：121 個（計 150 宣言）。

### ：`New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le`（613）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` | 610 | MainInequality.Application.SecondMoment | **Second moment.** For the scaled Poincaré map `P = D.scaledPoincare`, the sum over `s` in `Ḡ = D.chosenGL` of the squared Hilbert–Schmidt norm `hilbertSchmidtNorm` of `P* s P` is at most `secondMomentFactor b` times `D.… |
| 2 | `New.BesselSeriesData.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le` | 429 | PoincareMap.SecondMoment | **Second moment.** Let `S` be admissible filling data (`BesselSeriesData`, `HasLevelAndSizeBounds`) for a unitary group `G` over the CM field `E`, which carries Weil data (a primitive `5040`-th root of unity and a splitt… |
| 2 | `New.Data.filling_hasBesselLocalBounds` | 144 | BesselPoincare.LocalBesselSystems | The Bessel functions of the filling data satisfy the local bounds at every infinite place. |
| 2 | `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads` | 10 | PoincareMap.LocalDensities.Places.FrameCorrelations | Let `W` be a cut Bessel function, `p` a head of length j = i + 1 ≤ ϱ, `q` a second sequence of units, `x` a position and `F.groupMeasure` a Haar measure, and let `ξ = (1 / p_i - 1 / q_i) / F.levelUnit` be a unit. Then th… |

頂点の直下のうち、支配する宣言が 10 未満のもの：1 個（計 2 宣言）。

### シーソー恒等式：`New.Data.seesaw_identity`（483）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.Data.gluedVacuumScale_seesawDatum_spec` | 172 | UpperBound.Seesaw.AdmissibleChainData | The tensor `φ_ξ = seesawDatum ϑ cuts` of data for the upper chain is a combination of translated vacuum data, with bounds. There is one number `C` as follows for every tame character `ϑ`. Let `ϑ.Q` be its modulus, a fini… |
| 2 | `New.Data.gluedVacuumScale_spec` | 163 | UpperBound.Seesaw.AdmissibleChainData | The chain of spaces `Y j = D.spaceY j` ends at `j = D.m = 2 D.ϱ + 2`. Let `C = D.gluedVacuumScale`, the product of the pairwise evaluation scales divided by the two edge vacuum scales at each pair. Let `ϑ` be a tame char… |
| 1 | `New.Data.lowerChainCutScale_spec` | 103 | UpperBound.Seesaw.SeesawIdentity | The outer integrals of the seesaw, one at a time. Let `t` be a linear form on the values of forms on `X_0`, `g` an archimedean point of `U(Y_0)`, `k ≤ 2 ϱ + 1`, `Y` a grading of `Y_{k+1}` with a string of `s = 2 ϱ + 1 - … |
| 2 | `New.Data.hasLatticeBounds_of_unfoldStage_ne_zero` | 70 | UpperBound.Seesaw.UnfoldingStages | **Support**. Let `j = k + 1 ≤ 2 ϱ + 1`, so that `D.gradingY j` presents the hermitian space `Y_j` as a definite part `X_j` of grade zero plus a string of `2 ϱ + 1 - j` graded basis vectors. Let `𝒲_j` be the function `unf… |
| 2 | `New.Data.integral_mul_liftY_poincareAt` | 10 | UpperBound.Seesaw.SeesawIdentity | Let `ϑ` be a tame character, `t` a linear form on the values of forms on `X_0`, `g` an archimedean point of `U(Y_0)` and `𝒫 φ = D.poincareAt g t φ` the Poincaré series of `φ` on `Y_0`. Let `Y` be a grading of `Y_1` with … |
| 1 | `New.Data.exists_unfoldStage_eq_algFormCoeff` | 24 | UpperBound.Seesaw.UnfoldingStageEvaluation | Let `R` be data for the two lifts `Y_{2i} → Y_{2i+1} → Y_{2i+2}`, the last space with a grading `Y` of definite part `X`. Suppose that `D.doubleLiftEvalY i`, the linear map that turns finite data for the spaces `Y_k` int… |
| 2 | `New.Data.exists_unfoldStage_eq_algFormCoeff_of_sourceFn` | 22 | UpperBound.Seesaw.UnfoldingStageEvaluation | A double unfolding step. Let `R` be data for the two lifts `Y_{2i} → Y_{2i+1} → Y_{2i+2}`, the last space with a grading `Y` of definite part `X`. Suppose that `D.doubleLiftEvalY i`, the linear map that turns finite data… |
| 1 | `New.Data.isInvariant_seesawDatum` | 12 | UpperBound.Seesaw.AdmissibleChainData | The tensor `φ_ξ = seesawDatum ϑ cuts` for the chain `X_0 → ⋯ → X_m`, with `m = 2 ϱ + 2`, is jointly invariant for `ϑ` (`IsInvariant`): it is fixed by every tuple `b` with `b j` in the level `D.levelX j` of `X_j` and `b m… |
| 2 | `New.Data.cutSum_comp_smul` | 11 | UpperBound.Seesaw.WeightedLevelClasses | Let `S` be a function on tuples of classes modulo the levels `levelY ϑ i` with values in a complex vector space `M`. The sum `cutSum` of `S` over `Ω_0 × ⋯ × Ω_{k-1}`, `Ω_i = cutPoints ϑ cuts i`, weighted by the inverses … |
| 1 | `New.Data.exists_positiveStageCuts` | 11 | UpperBound.Seesaw.WeightedLevelClasses | There is a family of finite cuts satisfying `IsIntegralBoundedOrbitCover` at every positive stage. |

頂点の直下のうち、支配する宣言が 10 未満のもの：134 個（計 160 宣言）。

### ：`New.BesselSeriesData.enorm_amplitudeSum_mul_le`（373）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.BesselSeriesData.enorm_amplitudeSum_le_tsum_orbitBoundAtMaxGauge` | 372 | PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize | **Size.** Let `S` be admissible filling data of shape `𝔰` over a CM field `E` with a primitive root of unity of order 5040. The set `Γ* = S.remainingTerms` consists of the rational `γ` with `𝗀(γ) = S.termDisc γ ≠ 0`, and… |
| 2 | `New.BesselSeriesData.enorm_amplitudeSum_le_orbitBound` | 366 | PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize | Write `D_l(γ)` for the leading minors of the matrix of products of the frame with its image under `γ`, `𝗀 = ｜D_{ϱ+1}｜² - N² ｜D_ϱ｜²`, and `f` for the number of infinite places. Let `T` be stable under the rational unipote… |

頂点の直下のうち、支配する宣言が 10 未満のもの：0 個（計 0 宣言）。

### ：`New.BesselSeriesData.sum_orbitBoundAtMaxGauge_mul_le`（200）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.BesselSeriesData.sum_pairDiscriminant_inv_le` | 188 | PoincareMap.RemainingTerms.Count.Count | **Count.** Let `E` be a CM field with a primitive 5040th root of unity and `f` infinite places, and let `S` be admissible filling data of shape `𝔰` over `E`, with size parameter `b = S.b` and prime `N = S.N`. Let `n = 𝔰.… |
| 2 | `New.BesselSeriesData.sum_pairDiscriminant_inv_le_tsum` | 111 | PoincareMap.RemainingTerms.Count.Count | Let `E` be a CM field with a primitive 5040th root of unity and `f` infinite places, `S` admissible filling data of shape `𝔰` over `E` with size parameter `b = S.b`, and `c` a class, with adelic lattice `Λ`. Let `n = 𝔰.n… |
| 2 | `New.BesselSeriesData.sum_discriminant_inv_le` | 69 | PoincareMap.RemainingTerms.Count.LatticesOfCorank | **Lattices of given corank.** Let `S` be filling data, with prime `N = π π̄` and size parameter `b`, that satisfy the standing hypotheses `HasLevelAndSizeBounds`; those used are the form of the level, `N ≤ b ^ (60 (ϱ + 1… |

頂点の直下のうち、支配する宣言が 10 未満のもの：8 個（計 11 宣言）。

**A＋B について**：Lean では A と B を一つの定理 `exists_family_covolumeSq_le` にまとめている（`New/Main.lean` の冒頭のコメント）。全部の辺の見方では、B の `Data.enough_forms` 自身が支配するのは 2 宣言だけで、B が使う filling とシーソー恒等式は C からも届くので枝の外に出る。存在定理を `choose` する辺と `finrank_rows_ne_zero` の辺を除くと、それらも A＋B の枝に入る（`edge-kinds.md`）。

