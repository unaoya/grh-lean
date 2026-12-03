# `New.star_inequality` から Lib に着くまで：New の中の依存の構造

生成：`study/tools/star_structure.py`。機械の集計。枝の役割の名前（A・B・C など）は GUIDE と `New/Main.lean` の冒頭のコメントによる。

## 1. 規模

- `New.star_inequality` から New の中だけをたどって届く New の宣言：5633
- New の葉（New の宣言を一つも使わず、Lib と Mathlib だけを使う）：561
- Lib を直接使う New の宣言：4143（74%）。Lib との境は下の端ではなく、全体に広がっている
- New の中での高さ（New の葉まで下る最長の段数）：`New.star_inequality` が 64

## 2. 枝

支配木で `New.star_inequality` の直下にある枝（New の宣言 10 以上）。枝の中の宣言は、その頂点の証明のためだけにある。

各列：**頂点**＝枝の中の New の宣言の数（頂点を含む。枝は、この頂点を頂点とする部分グラフ）。**中の辺**＝枝の中の宣言どうしの辺。**New へ**＝枝から枝の外の New の宣言（共有の土台など）への辺の本数／相手の宣言の数。**Lib へ**＝枝から Lib の宣言への辺の本数／相手の宣言の数。**深さ**＝頂点から New の辺だけを下って New の葉に着くまでの最長の段数（道は枝の外も通る）。主定理から使われる宣言の中では、枝の外から枝の中へ入る辺は、頂点へのものしか無い。

| 枝の頂点 | 役割 | 頂点 | 中の辺 | New へ（辺／相手） | Lib へ（辺／相手） | 深さ | 主な概念 | 主な Lib のフォルダ（辺） |
|---|---|---:|---:|---:|---:|---:|---|---|
| `New.Data.integral_forms_long_of_targetIndexNorm_le` |  | 2487 | 17917 | 22898／586 | 29796／1839 | 63 |  | Adelic 14092、General 8363、Weil 4518、ClassField 1338 |
| `New.Data.seesaw_identity` | シーソー恒等式 | 486 | 1920 | 3460／218 | 7900／727 | 52 |  | Adelic 3175、Weil 2676、General 1963、ClassField 58 |
| `New.Data.exists_targetMinorCoordinates_projectedPoincare` |  | 448 | 1488 | 4926／425 | 4264／467 | 58 |  | General 1760、Adelic 1590、Weil 652、ClassField 139 |
| `New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective` |  | 202 | 425 | 170／38 | 656／111 | 19 |  | General 451、DiscreteSeries 196、Adelic 9 |
| `New.Parameters.hasNormalForm_atRoot` |  | 58 | 95 | 189／64 | 487／100 | 25 |  | General 301、CM 180、Adelic 6 |
| `New.DiscreteSeries.IsSteep.stationaryMatrices_spec` |  | 53 | 143 | 77／18 | 33／11 | 8 |  | General 20、DiscreteSeries 13 |
| `New.Data.instHasLevelAndSizeBoundsEFilling` |  | 50 | 101 | 973／140 | 349／89 | 45 |  | General 221、Adelic 118、Weil 5、DiscreteSeries 5 |
| `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` |  | 37 | 78 | 306／61 | 429／115 | 44 |  | Weil 178、General 115、Adelic 87、CM 45 |
| `New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` |  | 37 | 42 | 895／235 | 430／126 | 52 |  | Adelic 233、General 165、Weil 29、GLn 2 |
| `New.Data.sum_allowedLoss_mul_log_le` |  | 26 | 33 | 494／124 | 35／19 | 32 |  | General 24、CM 8、Weil 3 |
| `New.Parameters.norm_jet_le_of_isVacuumCombination` |  | 21 | 23 | 186／48 | 394／153 | 43 |  | Weil 182、Adelic 113、General 86、ClassField 13 |
| `New.Parameters.pairedOrbitLength_spec` |  | 20 | 24 | 237／65 | 132／43 | 32 |  | General 72、Weil 29、Adelic 29、ClassField 2 |
| `New.Parameters.norm_jet_jetSeries_le_one` |  | 20 | 29 | 54／31 | 199／81 | 45 |  | General 85、CM 84、Adelic 14、Weil 8 |
| `New.Data.le_finrank_ramifiedSourceForm` |  | 16 | 27 | 198／46 | 143／46 | 41 |  | Adelic 95、General 40、Weil 8 |
| `New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` |  | 16 | 23 | 350／95 | 143／42 | 46 |  | Weil 63、General 54、Adelic 26 |
| `New.Parameters.exists_isJetConjugation` |  | 13 | 13 | 168／44 | 193／78 | 36 |  | Weil 99、Adelic 36、General 34、CM 24 |
| `New.Data.trace_heckeOnGood_eq` |  | 12 | 15 | 211／62 | 132／49 | 34 |  | Adelic 105、General 17、DiscreteSeries 10 |
| `New.CMLattice.negLogThetaFrobeniusQuotient_spec` |  | 12 | 12 | 12／5 | 170／64 | 5 |  | General 86、CM 84 |
| `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` |  | 11 | 19 | 48／46 | 40／36 | 30 |  | Adelic 23、General 12、Weil 5 |
| `New.CMLattice.exponentCongruenceCoeff_spec` |  | 11 | 18 | 33／14 | 100／30 | 11 |  | CM 51、General 49 |
| `New.exists_few_translates_finrank_map_ge` |  | 11 | 15 | 16／12 | 4／4 | 7 |  | General 4 |
| `New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le` |  | 11 | 10 | 327／105 | 194／103 | 50 |  | General 83、Adelic 73、DiscreteSeries 35、Weil 3 |
| `New.Data.compositeLiftLogError_le_errorUnit` |  | 11 | 10 | 337／117 | 18／15 | 32 |  | General 11、Adelic 7 |
| `New.Parameters.instWeilDataE` |  | 10 | 17 | 104／33 | 40／30 | 25 |  | General 27、Adelic 6、ClassField 5、Weil 2 |

**`New.Data.integral_forms_long_of_targetIndexNorm_le`**（New.LowerBound.TheoremC）：Theorem C. For a linearly independent family of length `n`, suppose the coordinates define the target lattice at each allowed twist and its full-family minor norm is bounded by `p ^ e p`. Suppose the conjugate Gram determinants have norm at most `exp c` and `∑ p ∈ U, e p * log p ≤ δ` holds on every finite prime set `U` containing `S`. Then the target dimension times the main amount after the lift and chain errors is at most `c + 2 * δ` plus the codimension times the sum of the auxiliary form norm and inverse scalar log bounds.

**`New.Data.seesaw_identity`**（New.UpperBound.Seesaw.SeesawIdentity）：**Seesaw identity**. Let `D` be admissible data, with field `E = D.E`, number of lifts `m = D.m`, and hermitian spaces `X_j` (upper chain) and `Y_j` over `E`. Let `t` be a linear form on the values of forms on `X_0` and `g` an archimedean point of `U(Y_0)`. Then there is a number `c ≠ 0` such that every tame character `ϑ` has a chain datum `Ψ` with `lowerChain ϑ (𝒫 φ) = c • compositeLift ϑ Ψ φ` for all ramified source forms `φ` on `X_0`, where `𝒫 = D.poincareAt g t` is the Poincaré map from forms on `X_0` to forms on `Y_0`. The datum `Ψ` is a finitely supported function on `D.Translations`, the tuples of finite adelic matrices, one for each lift of the upper chain; its glued tensor is the sum of `Ψ x` times the vacuum data translated by `x`, and `compositeLift ϑ Ψ` is the upper chain from `X_0` to `X_m` with this tensor as data, restricted to `Y_m`. That `Ψ` is a chain datum (`IsChainDatum`) means that its support is admissible and supported at the level, its values are integral away from the modulus of `ϑ` and bounded if this is empty, and its glued tensor is invariant under the levels of the `X_j`.

**`New.Data.exists_targetMinorCoordinates_projectedPoincare`**（New.UpperBound.ProjectedPoincareLocalBounds）：If `p` is prime to the twist modulus norm `ϑ.normQ`, Theorem A(b) bounds the target minor norm by `p ^ (#t * primeSourceColength κ p - n * gainExponent p)`. The coordinates evaluate the lifted form at class representatives integral above `p`. At each twist the same representatives work for all embeddings over `p`, including conjugate embeddings.

**`New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective`**（New.DiscreteSeries.StationaryPeriod）：**The period over a group that maps onto the group of a position.** Let `(v, i₀)` be a stationary position of `U(η)` in `U(ε)` for the parameters `l = 2 λ` and `k = 2 λ'`: the columns `v₁, …, v_{d + 1}` of `v` are independent, their products vanish except that the last has norm `±1`, `i₀` is an isometry into their orthogonal complement and the identity on the common coordinates `X` (placed by `e`, `e'`), the weight `μ = l.lowestKType`, as a diagonal matrix, takes `v_j` to `v_{j + 1}`, and `i₀† μ i₀` is `μ' = k.lowestKType`. Let `l` be steep with `B ≥ 1`: on `X` the signs are `+1` and `μ = 0`, and off `X` the signs alternate and `μ` decreases strictly in `[-3 B, -B]`. Let `μ'` vanish on `X`, where the signs are `+1`, be nonnegative, and be at most `3 B` unless `U(η)` is compact. Let `HasLargeGap h` hold for `l` and `k`: the entries are distinct, of the parity of the dimension minus one, and entries of `λ` (resp. `λ'`) of opposite signs differ by at least `500 (dimension)³ + h`, the dimension being `card n` (resp. `card m`). Let `L` bound the entries of `l` and `k`, `N = card n + card m`, `β ≥ 10 ^ 12`, `β ≥ N + L` and `h ≥ 10 ^ 30 (N² log β)³`. Let `j : S →* U(ε) × U(η)` and write `j s = (g, g')`. Let `s ↦ g` be proper and onto `positionGroup ε v`, let `g - 1` take each `v_j` into the span of the earlier ones, with `σ s` the sum of the coefficients of `v_j` in `(g - 1) v_{j + 1}`, and let `g` act by `g'` on the image of `i₀` modulo `v₁, …, v_d`. For a right invariant measure `ν` on `S` that is finite on compact sets, the volume of the set where `‖g‖, ‖g'‖ ≤ β + 1` is at most `β ^ (20 N²)` times the norm of the integral of `laplaceIntegrand = c_l g * conj (c_k g') * exp (conj (σ s) - σ s)`, with the discrete series coefficients `c_l`, `c_k`.

**`New.Parameters.hasNormalForm_atRoot`**（New.ThetaFunction.ThetaProducts.NormalForm）：Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be the product of `τ` with the class of `-p ^ e` in the group `Gal(E/K) = (ℤ/q₁)ˣ` of places. At a given formal parameter scale root `ϖ`, the coefficients `λ_{e j}` are given by `exponentCouplingCoefficient`. The `λ_{e 0}` for odd `e` are units if `p` is inert. Take any resolution of the identity by vectors `u_j` of `Eⁿ`, taken `m_j` times and integral above `p`. Then the product `∏ θ(u_j† z) ^ m_j` times an integral series in the `y(u_j† z)` has the normal form.

**`New.DiscreteSeries.IsSteep.stationaryMatrices_spec`**（New.DiscreteSeries.Positions.Stationary）：The matrices `v = stationaryVectors l k e e' d` and `i₀ = stationaryIsometry l k e e'` form a stationary position. The last column of `v` has squared norm `(-1) ^ L'` for the form of signs `ε`, and the entries of the columns of `v`, of `i₀` and of `μ ^ a v₁` for `a ≤ 2 d` have modulus at most `(3 B + B') ^ L`. Here `l` is steep for `(X, L, B)` with `B ≥ 1`. On `X` the signs `ε` are `+1` and the weight `μ` of its lowest `K`-type is `0`. On the other `L` coordinates the signs alternate from `+1` and `μ` decreases strictly in `[-3 B, -B]`. The lowest `K`-type of `k` has weight `0` on `X`, where the signs `η` are `+1`. On the other `L'` coordinates the signs alternate from `+1` and the weights increase strictly in `[0, B']`. The ranks satisfy `L = L' + 2 d + 1`.

**`New.Data.instHasLevelAndSizeBoundsEFilling`**（New.BesselPoincare.LevelAndVolume）：The filling data of `D` satisfy the standing hypotheses `PoincareMap.BesselSeriesData.HasLevelAndSizeBounds`: the level is the preimage of the principal level, reduction is onto, and the size inequalities hold.

**`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`**（New.ThetaFunction.JetNormalForm）：Let `f` be standard data of level `δ ≠ 0` on a standard space `V`, that is, an integral combination of images of the integral vacuum under the finite Heisenberg operators of points that `δ` makes integral above `p`, and let `N = δ δ̄`. There are vectors `u j` with multiplicities `m j` forming a resolution of the identity (`IsResolution u m`), with each `finiteImage (u j)` integral at the places above `p`. For these, the Taylor series of the theta function of `f` at `δ̄ (areaScale / cmPeriod) z`, read in `ℂ_p` through `ιₚ`, is `(∏ θ(u_j† z) ^ m j) ^ N` times an integral series in the parameters of the curve at the forms `u_j† z`.

**`New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top`**（New.UpperBound.TheoremASpanning）：Integral ramified forms whose projected lifts have squared norm at most `exp (mainAmount - m * totalRemainder + 2 * (∑ p, gain p * log p) + B + compositeLiftLogError + log projectedPoincareClassFactor)` for every translate and complex conjugate span the ramified source when `exp B` covers the short-basis threshold.

**`New.Data.sum_allowedLoss_mul_log_le`**（New.UpperBound.Divisibility.PrimeLossTotals）：The level term and the three small-prime sums together fit in the error budget.

**`New.Parameters.norm_jet_le_of_isVacuumCombination`**（New.JetEstimates.Size.GaloisJetBounds）：Size of jets. Let `f = ∑ r x • (translate by x of the integral vacuum)` be a finite combination, on the space of maps between the standard hermitian spaces of ranks `n` and `n'` over `P.E s`, with `∑ ‖τ (r x)‖ ≤ B` for every automorphism `τ` of `ℂ`. Move it by the points `g` and `h` of the finite adelic unitary groups under the Weil representation `pairWeil` of the dual pair, twisted by automorphic characters `a` and `b`, and take the Taylor series of its theta function at scale `c * P.jetScale s`. The jet along `Q` is `Q(∂)` of this series at `0`. If `‖σ c‖ ^ 2 / P.bigOmega s ≤ T`, and `‖σ Q(z)‖ ≤ A * exp (w + L R)` whenever `∑ ‖σ z_i‖ ^ 2 ≤ T (2 L + 2) R`, then the conjugate by `σ` of the jet has norm at most `P.jetSizeBound s n n' B L w * A`.

**`New.Parameters.pairedOrbitLength_spec`**（New.NumberTheory.Field.CyclotomicFrames）：Let `E = P.E s = K(ζ)`, where `K = ℚ(√-d)` and `ζ = P.ζ s` is a primitive root of unity of order `q₁ = P.q₁ s`. Put `β = (1 + √-d) / 2` and let `j` be the least integer with `2 ^ j ≥ q₁`. The vectors `e i = dualVector i`, `i < φ(q₁)`, are `conj β ^ j` times the basis of `E/K` dual to the powers of `ζ` under the trace. A tight frame of length `h` is a finite family `v` in the lattice `𝔞₀ = E ∩ α Ô`, with `α` the idele of the Weil data, such that `∑ i, σ(v i) conj (τ(v i)) = h δ(σ, τ)` on the CM type. There is such a frame whose length `h` is `dualResolutionFactor = q₁ (1 + ∑ i, ∑ τ, ｜τ(e i)｜ ^ 2) + β ^ j + conj β ^ j`, is prime to `q₁`, and which contains the vector `ζ e (φ(q₁) - 1)`.

**`New.Parameters.norm_jet_jetSeries_le_one`**（New.JetEstimates.Divisibility.VacuumJetBounds）：**Integrality of the derivatives.** Let `E = P.E s` be the cyclotomic extension at level `s` of `K = P.K = ℚ(√-d)`, and `V` a hermitian space over `E` with all signs `+1` and the identity matrix as adelic point (`IsStd`). Standard data of level `δ ≠ 0` at `p` (`standardData`) are the combinations, with coefficients in the ring `embValRing` of complex numbers that are integral in `ℂ_[p]`, of the translates of the integral vacuum in `𝒮 V` by the adelic points `x` such that `δ * x` is integral above `p`. Let `f` be such data and let `F` be the Taylor series at `0` of the theta function of `f` at `conj δ * d * jetScale * z`. For a polynomial `Q` with coefficients in `embValRing`, in variables indexed by (infinite place of `E`, coordinate), the derivative `Q(∂) F` at `0` (`jet`) has norm at most one in `ℂ_[p]`.

**`New.Data.le_finrank_ramifiedSourceForm`**（New.AutomorphicForm.SourceForms.RamificationDimensions）：The ramified source forms have dimension at least `1 - f / (N - 1)` times the dimension of all source forms, where `f` is the number of infinite places of `E`.

**`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq`**（New.ThetaLift.UpperRow.ChainDatumExpansion）：Every chain datum `Ψ` has a weak chain datum `Ψ'`, obtained by expanding the gluing, such that on every source form `φ` (a form on `X_0` of level `D.levelX 0`) the two composite lifts agree: `compositeLift ϑ Ψ φ`, which lifts `φ` through the double lifts with the glued tensor of `Ψ` as data and restricts the result from `X_m` to its subspace `Y_m`, equals `restrictedChain ϑ Ψ' φ`, the combination `Ψ'` of chains of `m` single lifts, restricted in the same way.

**`New.Parameters.exists_isJetConjugation`**（New.ThetaFunction.GaloisConjugation）：Galois conjugates of jets. Let `V` be a hermitian space over `E P s` that is standard: its signs `ε` at the infinite places are `+1` and its point, an adelic basis that diagonalizes the form, is the identity matrix. Let `σ` be an automorphism of `ℂ` over `K`. Then there are a scale `t`, a finite adele `b` and a `σ`-semilinear map `L` with the laws of `New.Parameters.IsJetConjugation`. First, `｜t｜² = 1/Ω` for `Ω = P.bigOmega s = exp (γ - Re L'/L(1, χ_K)) * 2π / rd_E`, with `γ` Euler's constant, `χ_K` the quadratic character of `K` and `rd_E` the root discriminant of `E`. Next, `L` keeps the span `V.finitePart` of the finite translates of the vacuum; there it takes translation by `x` to translation by `b x`, and the jets of `L f` at scale `t` are the `σ`-conjugates of those of `f` at scale `P.jetScale s`. Finally `σ (selfDualAddChar z) = selfDualAddChar (b b̄ z)`.

**`New.Data.trace_heckeOnGood_eq`**（New.AutomorphicForm.FormSpaces.GoodFormMultiplicities）：Let the parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`. Then a spherical Hecke operator away from `M` has the same trace on the good forms of `V` and of `V'`.

**`New.CMLattice.negLogThetaFrobeniusQuotient_spec`**（New.ThetaFunction.CurveTheta.FrobeniusCongruence）：At a non-split prime the quotient `G` is integral and `q_p g(z) - g(π_p z) = π_p G`.

**`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt`**（New.AutomorphicForm.Spaces.GradedLiftSpaces）：There is a hermitian space with the signs of `Y_j` that is standard for `D.m ≤ j` and that, for `j < D.m`, has the Gram matrix `gradedGram` (identity on `X_j`, antidiagonal on the string) and, up to an integral change of basis that is trivial at the chosen places, the lattice basis `gradedLatticeBasis`. The lattice basis of `V` is the finite part `V.xFin` of its point.

**`New.CMLattice.exponentCongruenceCoeff_spec`**（New.ThetaFunction.CurveTheta.Exponent）：The functional equation, modulo `π_p`, for the exponent `Ξ₁`. Let `p` be a prime that does not split in `ℚ(√-d)`. The numbers `π_p = piPrime d p`, `q_p = primeNorm d p`, `i₀ = leastCongruentDegree d p`, `ρ_p = varpiValuation d p` are `√-d`, `p`, `2`, `1 / (2 p - 2)` if `p = d`, and `p`, `p²`, `p + 1`, `1 / (p² - 1)` if `p` is inert. If `‖ϖ‖ = p ^ (-ρ_p)` and `T(ϖ z) = ϖ Y` with `Y ∈ 𝒪[[z]]`, then `(1 - π_p ^ n / q_p) [z ^ n] Ξ₁ ≡ λ [z ^ n] Y ^ i₀` modulo `π_p 𝒪` for all `n`, with `λ = C.exponentCongruenceCoeff hp hϖ`.

**`New.exists_few_translates_finrank_map_ge`**（New.LinearAlgebra.TheoremB）：Given a central orthogonal projection onto a nonzero target, a near isometry after projection and a second-moment bound with the same error `ε`, few projected translates span all but a fraction `16 ε` of the target. Restricting the source to `U` loses at most its codimension per translate.

**`New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le`**（New.MainInequality.Application.SecondMoment）：The second moment with the bound for the dimension of the target: `D.targetDim` times the sum over `s` in `D.chosenGL` of `‖L* s L‖²` is at most `#D.chosenGL secondMomentFactor D.b D.filling.sourceDim²`. Here `L = D.scaledPoincare` is the Poincaré map times `D.poincareScale`, and `L*` is its adjoint. `‖·‖` is the Hilbert–Schmidt norm, `D.b` is the scale `b` of the data, and `D.filling.sourceDim` is the dimension of the source.

**`New.Data.compositeLiftLogError_le_errorUnit`**（New.UpperBound.Size.CompositeLiftSize）：The four errors of the squared-norm exponent together are at most `errorUnit`.

**`New.Parameters.instWeilDataE`**（New.NumberTheory.Field.WeilData）：`-1/√(-d)`, the idele `α` and a splitting character `υ` are Weil data for `E`. The character `υ` exists because every root of unity is `δ / δ̄` for a unit `δ` of norm `1` over `K`.

## 3. 共有の部分

どの枝にも支配されない New の宣言 1553（小さい枝を含む）。二つ以上の枝から使われる。どの枝の組から届くかで分ける。

| 届く枝の組 | 宣言 | 主な概念 | 主な Lib のフォルダ |
|---|---:|---|---|
| ・ | 86 |  | General 135、CM 12、ClassField 4 |
| ・シーソー恒等式・・ | 83 |  | Adelic 124、Weil 117、General 65 |
| ・シーソー恒等式・・・ | 75 |  | Adelic 90、General 73、ClassField 40 |
| ・シーソー恒等式・・・・・・・・ | 61 |  | General 7 |
| ・シーソー恒等式・・・・・・・・・・・・・・・・・ | 49 |  | General 63、ClassField 21 |
| ・シーソー恒等式・・・・・・・ | 47 |  | Weil 290、General 177、CM 95 |
| ・ | 47 |  | Adelic 228、General 208、Weil 95 |
| ・・ | 46 |  | Adelic 316、General 117、Weil 51 |
| ・ | 45 |  | General 75、DiscreteSeries 3 |
| ・シーソー恒等式・・・・・・・・・・ | 38 |  | General 12 |
| ・シーソー恒等式・・・・・ | 37 |  | General 36、Adelic 26、Weil 7 |
| シーソー恒等式・・・ | 37 |  | General 83、Weil 78、Adelic 51 |
| ・シーソー恒等式・・・・ | 36 |  | Adelic 11、General 5、DiscreteSeries 4 |
| （どの枝からも届かない：star_inequality が直接使う） | 36 |  | General 68、Adelic 64 |
| シーソー恒等式・・・ | 30 |  | Adelic 144、General 79、Weil 7 |
| ・・ | 28 |  | General 108、CM 44、ClassField 3 |
| ・シーソー恒等式・・・・・・・・・ | 28 |  | General 1 |
| ・シーソー恒等式・・・・ | 27 |  | General 6 |
| （どの枝からも届かない：star_inequality が直接使う） | 25 |  | Adelic 132、General 56、DiscreteSeries 3 |
| ・ | 25 |  | General 166、DiscreteSeries 49、Adelic 46 |
| シーソー恒等式・ | 21 |  | Adelic 111、General 66、Weil 20 |
| ・ | 21 |  | General 168、Adelic 90、Weil 19 |
| ・ | 21 |  | General 15、Adelic 9 |
| ・・・・ | 20 |  | General 22、Weil 5、Adelic 2 |
| （どの枝からも届かない：star_inequality が直接使う） | 17 |  |  |
| ・シーソー恒等式・ | 17 |  | Adelic 58、General 35、Weil 27 |
| ・ | 16 |  | Adelic 19、DiscreteSeries 12、General 6 |
| （どの枝からも届かない：star_inequality が直接使う） | 15 |  | General 120、Adelic 113、Weil 15 |
| ・シーソー恒等式・・・・・・・・・・・・ | 15 |  | General 38、Adelic 19、ClassField 11 |
| ・・ | 14 |  | Weil 72、Adelic 48、General 16 |
| ・・ | 13 |  | General 31、Weil 25、Adelic 10 |
| ・・・ | 13 |  | General 49、CM 21 |
| ・シーソー恒等式・・・・・・・ | 13 |  | General 14 |
| ・ | 13 |  | Adelic 70、General 64、ClassField 1 |
| ・ | 12 |  | Adelic 33、General 24、Weil 15 |
| ・・ | 12 |  | Adelic 82、General 9 |
| ・・ | 12 |  | DiscreteSeries 4、General 1 |
| ・シーソー恒等式・・・・・・・・ | 11 |  | General 22、Adelic 15、Weil 4 |
| ・シーソー恒等式・・・・・・・・・ | 11 |  | General 15、Adelic 1 |
| ・シーソー恒等式・・・・・・ | 11 |  | General 38、Adelic 1 |
| ・シーソー恒等式・・・・・・・・ | 11 |  | General 19 |
| ・シーソー恒等式・・・・・・・・・・ | 10 |  | General 16、ClassField 2 |
| ・シーソー恒等式・・・・・・・・・ | 10 |  | General 5 |
| ・・ | 10 |  | General 46、Weil 20、Adelic 17 |
| ・シーソー恒等式・・・・・・・ | 10 |  | General 21 |
| （どの枝からも届かない：star_inequality が直接使う） | 10 |  | General 4、Adelic 2 |
| ・シーソー恒等式・・・・・・・ | 10 |  | General 24、Adelic 3 |
| ・シーソー恒等式・・・・・・・・・ | 9 |  | General 13 |
| ・・ | 9 |  | DiscreteSeries 7、General 6 |
| ・ | 9 |  | DiscreteSeries 7 |
| シーソー恒等式・・ | 9 |  | Adelic 38、General 18、Weil 2 |
| ・シーソー恒等式・・・・・・ | 8 |  | Weil 48、Adelic 21、General 20 |
| ・シーソー恒等式 | 8 |  | Adelic 57、Weil 29、General 14 |
| シーソー恒等式・・ | 7 |  | Adelic 30、General 19、Weil 17 |
| ・・・・・・ | 7 |  | Adelic 19 |
| ・・・・ | 7 |  | General 7 |
| ・シーソー恒等式・・・・・・ | 7 |  |  |
| シーソー恒等式・・・・・・・ | 7 |  | Adelic 36、General 12 |
| ・・・・ | 7 |  | General 19、Adelic 11、CM 3 |
| （どの枝からも届かない：star_inequality が直接使う） | 6 |  | Adelic 20、General 7 |
| シーソー恒等式・・・ | 6 |  | Adelic 35、General 19、Weil 18 |
| ・シーソー恒等式・・・・・・・・・・・・・・・・ | 6 |  | General 1 |
| ・ | 6 |  | Adelic 12、General 8 |
| ・・・・ | 6 |  | Adelic 31、General 6 |
| ・・・・ | 5 |  | General 19、CM 16 |
| ・・・ | 5 |  | Weil 21、General 13、Adelic 5 |
| ・シーソー恒等式・・・・・・・ | 5 |  | General 11 |
| シーソー恒等式・・・・ | 5 |  | General 14、Adelic 12、Weil 8 |
| ・シーソー恒等式・・・・・ | 5 |  |  |
| ・・ | 5 |  | General 5 |
| ・・ | 5 |  |  |
| ・シーソー恒等式・・・・・・ | 5 |  |  |
| ・・・ | 4 |  | Adelic 15、Weil 7、General 6 |
| ・シーソー恒等式・・・ | 4 |  | General 24、Adelic 21、CM 7 |
| ・シーソー恒等式・・・・・・・・ | 4 |  | General 1 |
| ・・・・・・ | 4 |  | General 27 |
| ・シーソー恒等式・・・・・・・ | 3 |  |  |
| ・シーソー恒等式・・・・・・・・・・・・・・ | 3 |  | General 2 |
| ・・・・・ | 3 |  | Adelic 25、General 12、ClassField 1 |
| ・シーソー恒等式・・・・・・ | 3 |  | General 15 |
| ・シーソー恒等式・・・・・・ | 3 |  | General 10 |
| ・シーソー恒等式・・・ | 3 |  | Adelic 3、General 1 |
| シーソー恒等式・・・・・ | 3 |  | Adelic 7、General 5 |
| ・シーソー恒等式・・・・・・・ | 3 |  |  |
| シーソー恒等式・・・・・・ | 3 |  | General 10 |
| ・シーソー恒等式・・・・・・・ | 3 |  | General 2 |
| ・シーソー恒等式・・・・・・・・・・・ | 3 |  | General 1 |
| シーソー恒等式・ | 3 |  | Adelic 22、General 10、Weil 6 |
| ・シーソー恒等式・・・・・・ | 3 |  | General 2、Weil 2、Adelic 1 |
| ・・・・ | 2 |  |  |
| ・・・ | 2 |  | General 11、Adelic 6、Weil 4 |
| シーソー恒等式・・・・ | 2 |  |  |
| ・シーソー恒等式・・・・・ | 2 |  | DiscreteSeries 4、General 3、Adelic 3 |
| シーソー恒等式 | 2 |  | General 18、Adelic 9 |
| ・・・ | 2 |  | Adelic 4 |
| ・・ | 2 |  | General 3 |
| ・シーソー恒等式・・・・ | 2 |  | Adelic 21、General 4、DiscreteSeries 2 |
| シーソー恒等式・・・ | 2 |  |  |
| ・シーソー恒等式・・・・・・ | 2 |  | General 6、Adelic 1 |
| ・シーソー恒等式・・・・・ | 2 |  | General 1 |
| ・シーソー恒等式・・・・・・・・・・ | 2 |  | General 2、Adelic 1 |
| ・シーソー恒等式・・・・・・・・ | 2 |  |  |
| ・シーソー恒等式・・・・・・・・・・・・・ | 2 |  | CM 2 |
| ・・・ | 2 |  |  |
| ・・・ | 2 |  | General 4、DiscreteSeries 2 |
| シーソー恒等式・・・・ | 2 |  | General 3、Adelic 1 |
| ・ | 2 |  |  |
| ・シーソー恒等式・・・・・ | 2 |  | Weil 10、General 6、Adelic 6 |
| ・シーソー恒等式・・・・・・・・・・ | 1 |  |  |
| ・・・ | 1 |  |  |
| ・シーソー恒等式・・・・・・・・・・・・・・・ | 1 |  | CM 4、General 1 |
| ・シーソー恒等式・ | 1 |  |  |
| ・シーソー恒等式・・・・・・・・・・・・・・・ | 1 |  | General 2 |
| ・シーソー恒等式・・・・・・・・ | 1 |  | Adelic 5 |
| ・シーソー恒等式・・・・・ | 1 |  |  |
| ・シーソー恒等式・・・・ | 1 |  | Adelic 8、General 4、Weil 2 |
| ・シーソー恒等式・・・・・・・・・・・・・ | 1 |  |  |
| ・・・ | 1 |  |  |
| ・・・ | 1 |  |  |
| ・シーソー恒等式・・・・・・・・・・・・・・・・ | 1 |  |  |
| ・・・・ | 1 |  | Adelic 7、General 4 |
| ・シーソー恒等式・・・・・・・ | 1 |  |  |
| ・シーソー恒等式・・・・・・・・・・・ | 1 |  | General 4 |
| ・・・・ | 1 |  |  |
| ・シーソー恒等式・・・・・・ | 1 |  |  |
| シーソー恒等式・・・・・ | 1 |  | General 4 |
| ・・・・・ | 1 |  | Adelic 16、Weil 13、General 4 |
| ・シーソー恒等式・・・・・・・・・・・・・・・・ | 1 |  | General 9、Adelic 1 |
| ・・・ | 1 |  |  |
| ・・・・・ | 1 |  | General 1 |
| ・・・ | 1 |  |  |
| ・シーソー恒等式・・・・・・・・ | 1 |  |  |
| ・シーソー恒等式・・・・・ | 1 |  | General 2、Weil 2、Adelic 1 |
| シーソー恒等式・・・・ | 1 |  | Adelic 4、General 1 |
| ・・ | 1 |  |  |
| ・シーソー恒等式・・・・・ | 1 |  |  |
| ・シーソー恒等式・・・・・・・・ | 1 |  |  |
| ・・・ | 1 |  |  |
| ・シーソー恒等式・・・・・・・・・・・・・ | 1 |  |  |
| ・・・・ | 1 |  | General 2 |
| ・・・・・ | 1 |  | General 1 |
| ・・・ | 1 |  |  |
| ・シーソー恒等式・・・・・・・・・・・・・・・ | 1 |  |  |
| ・シーソー恒等式・・・・・・・・・・・・・・ | 1 |  | CM 4、General 1 |
| ・シーソー恒等式・・・・・・・ | 1 |  | Adelic 6、General 1 |
| ・シーソー恒等式・・・・・・ | 1 |  |  |
| ・・・・ | 1 |  | DiscreteSeries 2 |
| ・・・・・ | 1 |  |  |
| ・シーソー恒等式・・・・・・・・・・・・・・ | 1 |  | General 2 |

## 4. 枝と共有の部分の間の辺

支配木の性質から、外から枝の中へ入る辺は、枝の頂点へのものしか無い。枝から共有の部分へ出る辺の本数：

| 枝 | 共有の部分への辺 | 他の枝の頂点への辺 |
|---|---:|---:|
|  | 22567 | 331 |
| シーソー恒等式 | 3395 | 65 |
|  | 4861 | 65 |
|  | 170 | 0 |
|  | 188 | 1 |
|  | 77 | 0 |
|  | 971 | 2 |
|  | 281 | 25 |
|  | 891 | 4 |
|  | 494 | 0 |
|  | 172 | 14 |
|  | 229 | 8 |
|  | 50 | 4 |
|  | 198 | 0 |
|  | 342 | 8 |
|  | 161 | 7 |
|  | 211 | 0 |
|  | 12 | 0 |
|  | 48 | 0 |
|  | 32 | 1 |
|  | 16 | 0 |
|  | 325 | 2 |
|  | 337 | 0 |
|  | 104 | 0 |

## 5. 枝の頂点どうしの関係

`New.star_inequality` が直接使う枝：（`New.Data.integral_forms_long_of_targetIndexNorm_le`）、シーソー恒等式（`New.Data.seesaw_identity`）、（`New.Data.exists_targetMinorCoordinates_projectedPoincare`）、（`New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top`）、（`New.Data.sum_allowedLoss_mul_log_le`）、（`New.Data.le_finrank_ramifiedSourceForm`）、（`New.exists_few_translates_finrank_map_ge`）、（`New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le`）、（`New.Data.compositeLiftLogError_le_errorUnit`）。
ほかの枝は、二つ以上の枝から使われるので、支配木では `star_inequality` の直下に出る（道具の枝）。

| 枝の頂点 | この頂点を直接使う宣言 | その枝から届く他の枝の頂点（推移的に簡約） |
|---|---|---|
|  | `New.star_inequality` | 、、、、、、 |
| シーソー恒等式 | `New.star_inequality` |  |
|  | `New.star_inequality` | 、、、 |
|  | `New.DiscreteSeries.IsSteep.stationaryPeriodPoint_spec` |  |
|  | `New.IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot`、`New.Parameters.hasNormalForm_jetSeries_atRoot` |  |
|  | `New.DiscreteSeries.IsSteep.stationaryMatrices_even` |  |
|  | `New.Data.hasAmplitudeBlocks_scaledPoincare`、`New.Data.isNearIsometry_e₀_comp_scaledPoincare`、`New.Data.poincareAt_besselPoint_besselForm`、`New.Data.poincare_eq_poincareMap_comp`、`New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` |  |
|  | `New.Parameters.hasNormalForm_jetSeries_atRoot`、`New.Parameters.norm_jet_jetSeries_le_one` |  |
|  | `New.star_inequality` | 、、 |
|  | `New.Data.sum_gain_mul_log_sub_sum_gainExponent_mul_log_le`、`New.star_inequality` |  |
|  | `New.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`、`New.Rows.norm_map_modKernelScaleAt_mul_modKernelStdSpace_le` |  |
|  | `New.Data.levelFrame_spec`、`New.Data.shortPairedOrbit_spec`、`New.Parameters.squareFrameVector_spec` |  |
|  | `New.Parameters.norm_jet_jetSeries_le_pow`、`New.Rows.norm_modKernelScaleAt_mul_modKernelStdSpace_le_one` |  |
|  | `New.star_inequality` |  |
|  | `New.Data.IsChainDatum.gaugeLe_compositeLift_of_isFullMark`、`New.Data.localSourceModule_gauge`、`New.Data.weylNormSq_compositeLift_le` |  |
|  | `New.LValueData.map_pairLift`、`New.Parameters.norm_jet_translate_le` |  |
|  | `New.Data.charpoly_heckeOnGood_eq`、`New.Data.finrank_goodForm_inf_eigenPart_eq`、`New.Data.targetDim_eq_finrank_goodForm_spaceW` |  |
|  | `New.CMLattice.exponentFrobeniusTail_spec`、`New.CMLattice.exponentLeadingCoeff` |  |
|  | `New.Data.isStd_spaceY_of_le`、`New.Data.isUnit_gradedLatticeBasis`、`New.Data.spaceY`、`New.Data.spaceY_gram_eq`、`_private.New.AutomorphicForm.Spaces.GradedLiftSpaces.0.New.Data.spaceYFiniteChange_mem_and_reduce_eq_one` |  |
|  | `New.CMLattice.norm_coeff_exponentSeries_sub_le_of_inert`、`New.CMLattice.norm_coeff_exponentSeries_sub_le_of_ramified` |  |
|  | `New.star_inequality` |  |
|  | `New.star_inequality` | 、 |
|  | `New.star_inequality` |  |
|  | `New.Data.ChainTensor`、`New.Data.ChainTensor.IsInvariant`、`New.Data.ClearsProjection`、`New.Data.CriticalPair.denomBound_smul_normalizedPairLift_mem_integralForm`、`New.Data.CriticalPair.detPeriodMeasure`、`New.Data.CriticalPair.detPeriodScale_spec` ほか |  |

## 6. 大きい枝の中（支配木で二段下まで）

各行は、その枝の中で支配する宣言が 10 以上のもの。数は支配する New の宣言の数（自身を含む）。主張は docstring の先頭。

### ：`New.Data.integral_forms_long_of_targetIndexNorm_le`（2487）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.Data.isComparisonOperator_comparisonOp` | 308 | LowerBound.ComparisonOperators.OperatorHeight | The operators `U_ϑ = comparisonOp j L ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`, one for each twist `ϑ`, satisfy `IsComparisonOperator`. Here `glue_ϑ = glue j ϑ L` builds a form on `V_j` from a tuple of forms o… |
| 2 | `New.Rows.periodLift_injective` | 96 | LowerBound.ComparisonOperators.GluingMaps | The map `periodLift j` from good forms on `W_j` to tuples of forms on `V°` is injective. |
| 2 | `New.Rows.isIntegralAndSmall_firstFactor` | 27 | LowerBound.ComparisonOperators.FirstFactorPairings | The values of the first factor `φ″_{ϑ,i}` are integral away from the level of `ϑ`, and, if `Q` is empty, their conjugates have squared norm at most `exp (f m b log² b)` (`IsIntegralAndSmall`). |
| 2 | `New.Rows.twistFactor_mul_inner_adjoint_glue` | 24 | LowerBound.ComparisonOperators.GluingMaps | Let `y` be a good form on `W_j` and `ζ` a tuple of forms on `V°`. Take the inner product of `ζ` with the adjoint of the gluing map `glue j ϑ L` at the theta lift of `y`, and multiply it by `c ϑ`, the scalar that carries … |
| 2 | `New.Data.isOrthogonalToFalseLifts_comparisonOp` | 19 | LowerBound.ComparisonOperators.OperatorHeight | Let `D` be the data of the chain of lifts, `1 ≤ j ≤ D.m` and `ϑ` a twist. Let `z` be a lift: a form on `V_j` in the range of the theta lift `D.goodLift ϑ j` of the good forms on `W_j`; `D.descentPair ϑ j` is the datum of… |
| 2 | `New.Data.hasWeightNormSqLeIf_stackedDetProd` | 17 | LowerBound.ComparisonGeometry.LineCoordinates | At the `j`-th lift, take the product of the determinants of the constant rows `constantRows j i Y` stacked over variables with rows `FirstFactorIndex j`, as a polynomial in the first `D.posRank j` columns. Specialise the… |
| 2 | `New.Data.normSqAt_comparisonOp_le` | 16 | LowerBound.ComparisonOperators.OperatorHeight | Let `φ` be a form on `V_j`, the target of the `j`-th lift at the trivial twist `1`, and `φ.normSqAt σ` the weighted sum over classes of the squared norms of its values after applying an automorphism `σ` of `ℂ`. The opera… |
| 1 | `New.Data.mainPairTestCoefficient_spec` | 306 | LowerBound.HeckeValues.TestFormPairings | If `y` is a nonzero point of the integral vacuum, the test coefficient is nonzero, has the stated bound at infinity, and bounds a test-form pairing at each prime and twist of coprime modulus. The coefficient is the produ… |
| 2 | `New.Data.sharpnessVacuumScale_spec` | 258 | JetEstimates.Sharpness.AdmissibleData | Sharpness. Let `D` be admissible data for the parameters `P`, with `K = ℚ(√-d)` for the prime `d = P.d` and `E = D.E = P.E D.towerExp` the extension of `K` by the roots of unity of order `q₁ = D.q₁`. For degrees `l` with… |
| 2 | `New.Data.monomialKernelTestForm_spec` | 29 | LowerBound.HeckeValues.TestFormPairings | Seesaw factorisation. Let `p` be a prime with a chosen embedding `ℂ → ℂ_p`. Let `mainPair` be a main pair for `j` with point `z = mainPair.z`, and let `X` be the lift data of `mainPair` at the twist `ϑ`, with `p` prime t… |
| 1 | `New.exists_isRegularFamily` | 187 | LowerBound.RegularFamily | At every prime and embedding, the members of the family satisfy the specified local allowances for inverse ratios, projections to all lifts and main-pair pairings. |
| 2 | `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` | 186 | LowerBound.RegularFamily.TwistAtOnePrime | At the specified prime and embedding there is an `m`-fold twist with prime-to-`p` modulus, the inverse-ratio bound, and the separate bounds for the projection and the main-pair pairing. |
| 1 | `New.Data.span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` | 186 | LowerBound.AuxiliaryFormSpanning | The normalized first-path scalar is nonzero, is one at the trivial twist, and has the prescribed modulus. Its auxiliary forms span the target space. The former `exists_span_isAuxiliaryForm_eq_top` bundled the scalar and … |
| 2 | `New.Data.span_short_lifts_eq_top` | 183 | LowerBound.AuxiliaryForms.SpanningForms | Short forms with integral lifts span the forms of principal level, for the given period transfer factors. |
| 1 | `New.Rows.stdClassSum_gramForm_kernelVector_eq_zero` | 142 | LowerBound.FalseLifts.PeriodVanishing | The case of `stdClassSum_gramForm_eq_zero` in which `ϑ h` is `kernelVector O b 𝔪 Ψ κ g h`, the vector of the values at `(g, h)` of the conjugate theta kernels of the pair `O.W, I_l`, one for each basis polynomial of weig… |
| 2 | `New.Rows.stdClassSum_gramForm_eq_zero` | 138 | LowerBound.FalseLifts.KernelPeriodVanishing | Let the archimedean parameter `l₀` on `W` correspond to the parameter `O.paramV` on `I_n` (`O.FitsParams`), and let the residue characters `O.tamePart` be nontrivial at the twist places. Let the algebraic form `Ξ` on `U(… |
| 1 | `New.Data.exists_transfersPeriods_first_last` | 127 | LowerBound.AuxiliaryForms.DiagonalTurns | There are numbers `c ϑ ≠ 0` whose absolute value is the product over `i, j < m` of `turnRatio i j ϑ`, up to a constant and a power of `Nm Q`, with `Q` the modulus of the twist `ϑ`, such that path data `Ψ'` on the first p… |
| 2 | `New.Data.exists_transfersPeriods_of_turn` | 99 | LowerBound.AuxiliaryForms.DiagonalTurns | One turn. For `i, j < m` there are numbers `c ϑ ≠ 0`, of absolute value `turnRatio i j` up to a constant and a power of `Nm Q`, with `Q` the modulus of `ϑ`, such that for every turn at `(i, j)` path data `Ψ'` on the old … |
| 2 | `New.Data.firstLastPathDatum_spec` | 23 | LowerBound.AuxiliaryForms.DiagonalTurns | The recursion transfers the periods with the product of the supplied single-turn factors. |
| 1 | `New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant` | 96 | LowerBound.ChainDeterminants.RallisProductDeterminant | There are a constant `C > 0` and an integer `e` such that for every `m`-fold twist `ϑ` `det (Θ* Θ) = (C (Nm Q) ^ (e / 2) ∏_{1 ≤ i < j ≤ m} quotientRatio i j ϑ) ^ d ∏_{1 ≤ j ≤ m} λ_j`. Here `Θ = D.Θ ϑ` is the chain of lif… |
| 2 | `New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct` | 37 | LowerBound.ChainDeterminants.RallisProductDeterminant | **Norm of the chain.** For an `m`-fold twist `ϑ` let `Θ = D.Θ ϑ` be the chain of lifts from forms on `Y₀` to forms on `Y_m`, restricted to the target forms. There are a constant `C > 0`, an integer `e` and numbers `c ϑ` … |
| 2 | `New.Data.normDet_goodLift_sq_eq` | 19 | LowerBound.ChainDeterminants.RallisProductDeterminant | For `j : D.LiftIndex`, so `1 ≤ j ≤ m`, there is a constant `A ≠ 0` with the following property. For every tame character `ϑ`, let `u = D.goodLift ϑ j` be the lift `singleLift` restricted to the good forms on `W_j = D.spa… |
| 2 | `New.Data.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm` | 18 | LowerBound.ChainDeterminants.RallisHeckeOperator | Let the doubled parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`: at each infinite place its entries are distinct and have the parity of `card D.RowIndex - 1`, and entries with different signs are a… |
| 1 | `New.Data.exists_isTriangle` | 60 | LowerBound.ChainDeterminants.ChainGramForms | There are linear maps `d`, the descents, from `(i, n + 1)` to `(i + 1, n)` with the following properties. With the theta lifts `triangleLift` from `(i, n)` to `(i, n + 1)`, the group orders `triangleGLCard` as weights an… |
| 2 | `New.Data.exists_triangleTransposedLift_adjoint_comm` | 27 | LowerBound.ChainDeterminants.ChainGramForms | The second commutation relation in adjoint form, in the triangle `z = false` (the twisted one), for `i + n + 1 < D.m`, the number of lifts of the data `D`. The transposed lifts `triangleTransposedLift` go from `(i, j + 1… |
| 1 | `New.Rows.exists_gluingLattices` | 28 | LowerBound.ComparisonOperators.GluingData | Every residue matrix can be assigned an admissible lattice. Build the family by inserting each matrix in the finite residue space. |
| 2 | `New.Rows.DividedSplitting.exists_isGlued` | 27 | LowerBound.ComparisonGeometry.GluedLattices | Let `V.ε : N ⊕ m ≃ n` split the indices, let `ϖ` generate the product of the chosen places of `O`, and write `ι_e` for the inclusion matrix of `e`. For every `a × N` matrix `s` modulo `ϖ²` there is a divided lattice `L` … |
| 1 | `New.Data.norm_map_normalizedLiftVolumeReciprocal_one_le` | 23 | LowerBound.SingleLiftVolumeReciprocal | The archimedean bound for the normalized lift reciprocal, with the trivial twist throughout. |
| 2 | `New.Data.IsComparisonOperator.norm_map_det_liftCompression_le` | 19 | LowerBound.ComparisonOperators.OperatorHeight | Let `U` be a comparison operator on the forms on `V_j`, the target of the `j`-th lift, and `pr U_1 = liftCompression U 1` its compression to the range of the untwisted lift. The image of `det (pr U_1)` under every ring a… |
| 1 | `New.Data.norm_map_normalizedMainPairReciprocal_one_le` | 23 | LowerBound.HeckeValues.MainPairReciprocal | The archimedean bound for the reciprocal at the trivial twist. |
| 2 | `New.Data.norm_map_untwistedNormMultiplier_le` | 22 | LowerBound.HeckeValues.UntwistedPairNorm | The bound at infinity for the multiplier of the untwisted main lift. Taking the quotient cancels the common rank-dependent factor in the squared norms. |
| 1 | `New.Data.isBranchingPairing_lastPathBranching` | 20 | LowerBound.AuxiliaryForms.LastPathData | The matrix `lastPathBranching` is a branching pairing for the weights and parameters at the nodes `(true, m, m)` and `(false, m, m)`. |
| 2 | `New.Data.gridParam_interlace` | 12 | YoungDiagram.Grids.GridInterlacing | At the infinite place `τ` and with offset `0`, the entries of the parameters of the node `(m, m)` of grid `Ỹ` (doubled, these are `-gridParam true`) and of grid `Y` (flag `false`) alternate in decreasing order, the first… |
| 1 | `_private.New.LowerBound.TheoremC.0.New.Data.chainReciprocalExponent_add_sum_le` | 20 | LowerBound.TheoremC | Sum the finite-place costs and combine the prime sum with the archimedean jet sizes. |
| 1 | `New.LValueData.inner_pairLift_self_eq_L` | 16 | ThetaLift.PairLifts.CharacterLiftNorm | The squared norm of the lift `X.pairLift`. Here `X` consists of chosen and twist places, row lengths, and a character `μ = X.u1Char` of `U(1)(𝔸)` of weight `-(X.rowLength τ + k)` at each infinite place `τ`, whose tame pa… |
| 1 | `New.Data.fitsParams_descentPair` | 15 | ThetaLift.SingleLifts.DescentPairOfData | The doubled parameter 2ς = `D.paramW` on W_j fits the j-th descent pair (W_j, V_j), that is: * it corresponds to the doubled parameter `paramV` on V_j; * at every infinite place, `numbering c` is the position, counted fr… |
| 2 | `New.Data.paramsCorrespond_descentPair` | 14 | ThetaLift.SingleLifts.DescentPairOfData | Let `ϑ` be a tame character and 1 ≤ j ≤ m. The doubled parameter 2ς = `D.paramW` on W_j (signs `D.signsW j`) and the doubled parameter `paramV` of the j-th descent pair `D.descentPair ϑ j` on V_j (all signs +) correspond… |
| 1 | `New.Data.triangleFirstLiftRallis_spec` | 13 | LowerBound.ChainDeterminants.FirstTriangleLift | Injectivity and inner product formula for `a = triangleFirstLift z ϑ i`, which copies a form from the corner `(0, 0)` of the triangle `z` to `(i, 0)` and lifts it to `(i, 1)`. Here `i < D.m`, the number of lifts of the d… |
| 1 | `New.Rows.modKernelScale_spec` | 12 | ThetaLift.Kernels.DefiniteKernelSize | The normalization is nonzero, clears denominators and satisfies the bound with the actual residue and jet factors. |
| 1 | `New.Data.exists_firstPathPeriodTransfer` | 11 | LowerBound.AuxiliaryForms.LowerChainPairings | The analytic period transfer provides the factors and the proportionality at the restriction point. |
| 2 | `New.Data.gridPeriodsProportionalTo_lastPathPeriod` | 10 | LowerBound.AuxiliaryForms.LastPathPeriods | The last-path period factors through the finite pairing sum with the explicit real coefficient. Formerly `isProportional_lastPathPeriod`. |
| 1 | `New.Data.isPathDatum_firstPathDatum` | 11 | LowerBound.AuxiliaryForms.GridFirstColumns | Put `m = D.m`. The function `Ψ⁰ = firstPathDatum ϑ`, the weighted sum of the translates of the indicator `firstPointDatum`, is a path datum on the first path, the edges from `(z, 0, i)` to `(z, 0, i + 1)` with `i < m`. I… |

頂点の直下のうち、支配する宣言が 10 未満のもの：744 個（計 882 宣言）。

### シーソー恒等式：`New.Data.seesaw_identity`（486）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.Data.gluedVacuumScale_seesawDatum_spec` | 172 | UpperBound.Seesaw.AdmissibleChainData | The tensor `φ_ξ = seesawDatum ϑ cuts` of data for the upper chain is a combination of translated vacuum data, with bounds. There is one number `C` as follows for every tame character `ϑ`. Let `ϑ.Q` be its modulus, a fini… |
| 2 | `New.Data.gluedVacuumScale_spec` | 163 | UpperBound.Seesaw.AdmissibleChainData | The chain of spaces `Y j = D.spaceY j` ends at `j = D.m = 2 D.ϱ + 2`. Let `C = D.gluedVacuumScale`, the product of the pairwise evaluation scales divided by the two edge vacuum scales at each pair. Let `ϑ` be a tame char… |
| 1 | `New.Data.lowerChainCutScale_spec` | 103 | UpperBound.Seesaw.SeesawIdentity | The outer integrals of the seesaw, one at a time. Let `t` be a linear form on the values of forms on `X_0`, `g` an archimedean point of `U(Y_0)`, `k ≤ 2 ϱ + 1`, `Y` a grading of `Y_{k+1}` with a string of `s = 2 ϱ + 1 - … |
| 2 | `New.Data.hasLatticeBounds_of_unfoldStage_ne_zero` | 70 | UpperBound.Seesaw.UnfoldingStages | If the unfolded value `𝒲_j(a, x) ≠ 0` and the lattice `Λ'` of `r' x` is graded, then `q̄ ^ j Λ⁻ ⊆ Λ'⁻` and `q ^ j Λ'⁻ ⊆ Λ⁻`. The point `r'` belongs to the finite Bessel subgroup. Here `Λ` is the lattice of `1` in `Y_j`, … |
| 2 | `New.Data.integral_mul_liftY_poincareAt` | 10 | UpperBound.Seesaw.SeesawIdentity | Let `ϑ` be a tame character, `t` a linear form on the values of forms on `X_0`, `g` an archimedean point of `U(Y_0)` and `𝒫 φ = D.poincareAt g t φ` the Poincaré series of `φ` on `Y_0`. Let `Y` be a grading of `Y_1` with … |
| 1 | `New.Data.exists_unfoldStage_eq_algFormCoeff` | 24 | UpperBound.Seesaw.UnfoldingStageEvaluation | Let `R` be data for the two lifts `Y_{2i} → Y_{2i+1} → Y_{2i+2}`, the last space with a grading `Y` of definite part `X`. Suppose that `D.doubleLiftEvalY i`, the linear map that turns finite data for the spaces `Y_k` int… |
| 2 | `New.Data.exists_unfoldStage_eq_algFormCoeff_of_sourceFn` | 22 | UpperBound.Seesaw.UnfoldingStageEvaluation | A double unfolding step. Let `R` be data for the two lifts `Y_{2i} → Y_{2i+1} → Y_{2i+2}`, the last space with a grading `Y` of definite part `X`. Suppose that `D.doubleLiftEvalY i`, the linear map that turns finite data… |
| 1 | `New.Data.exists_positiveStageCuts` | 12 | UpperBound.Seesaw.WeightedLevelClasses | There is a family of finite cuts satisfying `IsIntegralBoundedOrbitCover` at every positive stage. |
| 1 | `New.Data.isInvariant_seesawDatum` | 12 | UpperBound.Seesaw.AdmissibleChainData | The tensor `φ_ξ = seesawDatum ϑ cuts` for the chain `X_0 → ⋯ → X_m`, with `m = 2 ϱ + 2`, is jointly invariant for `ϑ` (`IsInvariant`): it is fixed by every tuple `b` with `b j` in the level `D.levelX j` of `X_j` and `b m… |
| 2 | `New.Data.cutSum_comp_smul` | 11 | UpperBound.Seesaw.WeightedLevelClasses | Let `S` be a function on tuples of classes modulo the levels `levelY ϑ i` with values in a complex vector space `M`. The sum `cutSum` of `S` over `Ω_0 × ⋯ × Ω_{k-1}`, `Ω_i = cutPoints ϑ cuts i`, weighted by the inverses … |

頂点の直下のうち、支配する宣言が 10 未満のもの：134 個（計 162 宣言）。

### ：`New.Data.exists_targetMinorCoordinates_projectedPoincare`（448）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.Data.targetIndexNorm_projectedPoincare_le` | 281 | UpperBound.ProjectedPoincareMinors | For projected Poincaré forms at an allowed twist, bound the full-family minor norm by `p` raised to the source colength bound times `t.card`, minus the integer gain times `n`. Each translate in `t` contributes the source… |
| 2 | `New.Data.zpow_smul_projectedPoincare_lift_mem_lattice` | 279 | UpperBound.ProjectedPoincareMinors | The normalized projected lift of a vector in the local source module is integral at each allowed twist. The scaling is the same for all twists at the prime of `ι`. |
| 1 | `New.Data.exists_sourceColengthNorms` | 94 | UpperBound.ProjectedPoincareLocalBounds | The local source coordinates can be chosen at all embeddings with bounds `κ ι` on their colength norms. At each rational prime `p`, the supremum `primeSourceColengthNorm κ p` is finite, and its logarithmic colength is at… |
| 2 | `New.Data.exists_localSourceModule_colengthNorm` | 92 | UpperBound.ProjectedPoincareLocalBounds | At an embedding over `p`, source coordinates exist with colength norm at most `p ^ (allowedLoss p * finrank ℂ SourceForm)` on the integral ramified source. Their coordinate lattice maps into the local source module. This… |

頂点の直下のうち、支配する宣言が 10 未満のもの：62 個（計 72 宣言）。

### ：`New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective`（202）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `New.DiscreteSeries.IsStationary.integrable_periodIntegrand_and_measure_le` | 197 | DiscreteSeries.StationaryPeriod | **Lower bound for the period over the group of a position.** Let the integer vectors `l = 2 λ` and `k = 2 λ'` be doubled Harish-Chandra parameters for `U(ε)` and `U(η)`. The weight of `l` is `l.lowestKType = λ + ρ - 2 ρ_… |
| 2 | `New.DiscreteSeries.IsLaplaceDatum.laplace_method` | 172 | DiscreteSeries.LaplaceMethod | **Laplace's method.** Let `j : S →* U(ε) × U(η)` and `φ` satisfy `IsLaplaceDatum` with `B ≥ 1`: the weight of the lowest `K`-type of `l` is `0` at the indices `e (inl x)`, `x : X`, and decreases in `[-3 B, -B]` elsewhere… |
| 2 | `New.DiscreteSeries.IsStationary.isLaplaceDatum` | 16 | DiscreteSeries.StationaryPeriod | Let `(v, i₀)` be a stationary position for the parameters `l` and `k`, where `e` and `e'` place the common coordinates `X` in `n` and `m`, and let `l` be steep: on `X` its sign is `+1` and its weight is `0`, and on the o… |

頂点の直下のうち、支配する宣言が 10 未満のもの：3 個（計 4 宣言）。

**A＋B について**：Lean では A と B を一つの定理 `exists_family_covolumeSq_le` にまとめている（`New/Main.lean` の冒頭のコメント）。全部の辺の見方では、B の `Data.enough_forms` 自身が支配するのは 2 宣言だけで、B が使う filling とシーソー恒等式は C からも届くので枝の外に出る。存在定理を `choose` する辺と `finrank_rows_ne_zero` の辺を除くと、それらも A＋B の枝に入る（`edge-kinds.md`）。

