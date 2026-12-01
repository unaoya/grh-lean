## grh-snapshot：ヤング図形の位置

図形そのもの：`columnCount`（New.Foundation.Objects.Weights:52）。The number of columns of height `h` at the place `τ` of the weight on the definite space `X_j` of rank `n_j = k + j (t + 1)`, for `h < n_j` (see `weightX_eq`); here `k = D.k` and `t = D.t`.

一般論：Lib のフォルダ `Lib.GLn.SchurModule`（宣言 328、モジュール 11）。

### 1. 図形を直接使う宣言：255（主張・型に出る 212、中身だけ 43）

| フォルダ | 主張・型に出る | 中身だけ |
|---|---:|---:|
| `UpperBound.Divisibility` | 80 | 15 |
| `UpperBound.Seesaw` | 37 | 1 |
| `UpperBound.Size` | 27 | 4 |
| `UpperBound.Objects` | 21 | 3 |
| `Spanning.Unfolding` | 13 | 11 |
| `Foundation.Objects` | 15 | 3 |
| `Reduction.NormalizedPoincare` | 6 | 1 |
| `Spanning.SecondMoment` | 3 | 3 |
| `Reduction.RamifiedSources` | 4 | 0 |
| `Reduction.TheoremA` | 4 | 0 |
| `Reduction.EnoughForms` | 2 | 1 |
| `Reduction.MainInequality` | 0 | 1 |

図形を中身に使う定義（62）：

| 定義 | 場所 | docstring の最初の文 |
|---|---:|---:|
| `columnsY` | Foundation.Objects.Weights:83 | The number of columns of height `h` at `τ` of the weight on `Y_m`, for `h < n_m - 1` (see `weightY_eq`): the kept columns of height `h`, and the columns of height `h + 1` of the weight on `X_m` that are not kept. |
| `bestGoodTranslateSubset` | Reduction.EnoughForms:36 | Among the affordable subsets in the supplied order, take one with largest span. |
| `normalizedPoincare` | Reduction.NormalizedPoincare:40 | The map `φ ↦ c_B y`, with `y = #Ḡ · e₀ s c_ss⁻¹ 𝒫 φ`. |
| `projectedPoincare` | Reduction.NormalizedPoincare:34 | The map `φ ↦ y = #Ḡ · e₀ s z`, with `z = c_ss⁻¹ 𝒫 φ`, from the source to the target. |
| `scaledInclusion` | Reduction.NormalizedPoincare:29 | The inclusion of the ramified source forms, times the number `c_ss⁻¹` of the seesaw identity. |
| `seesawConst` | Reduction.NormalizedPoincare:25 | A non-zero constant `c_ss` for which the seesaw identity `New.Data.seesaw_identity` holds with the linear form `D.besselForm` and the archimedean point `D.besselPoint`. |
| `integralRamified` | Reduction.RamifiedSources:172 | The ramified source forms that are integral at every `ι`, where `ι` runs over the pairs of a prime `l` and an `l`-adic place of `ℂ` (`PrimePadicIso`). |
| `localRamifiedSourceModule` | Reduction.RamifiedSources:51 | Integral ramified forms in the local source module. |
| `goodPoincare` | Spanning.SecondMoment.NearIsometry:28 | The map `#Ḡ · e₀ s P` from all source forms to the target forms. |
| `scaledPoincare` | Spanning.SecondMoment.NearIsometry:62 | The Poincaré map times `D.poincareScale`, in the coordinates `D.sourceFormCoords` of the source forms, whose standard inner product serves as the inner product of the source. |
| `sourceFormCoords` | Spanning.Unfolding.FillingAdmissible:110 | The isomorphism that applies the central translation by `D.latticeScale 0` to a source form on X₀ and takes its values at the class representatives, in the coordinates of the Bessel systems. |
| `besselAveragePoint` | Spanning.Unfolding.FillingData:398 | The real point at which the normalized Bessel average is formed. |
| `besselSystem` | Spanning.Unfolding.FillingData:442 | The Bessel system at the real place `v`, formed from the normalized average at the stationary point and its cut. |
| `besselValueParameter` | Spanning.Unfolding.FillingData:375 | The lowest K-type parameter on the target of the Bessel representation at `v`. |
| `besselForm` | Spanning.Unfolding.SeriesPeriod:786 | The functional of the normalized Bessel period. |
| `besselPeriodVector` | Spanning.Unfolding.SeriesPeriod:758 | The vector of the local average forming the Bessel function at `v`. |
| `besselPoint` | Spanning.Unfolding.SeriesPeriod:783 | The tuple of local Bessel points expressed in the real coordinates of the graded space. |
| `poincare` | Spanning.Unfolding.SeriesPeriod:830 | The Poincaré map at the chosen point `besselPoint` and linear form `besselForm`: it sends a source form to the form on `Y₀` that represents its Bessel period, which for this choice is the Poincaré series of the Bessel function. |
| `sumDegreeOf` | UpperBound.Divisibility.ColengthAtLevel:44 | The degree in the variable `a`, summed over all pairs of a class and a basis vector of the values of source forms. |
| `Columns.columnIntegralSchur` | UpperBound.Divisibility.HeckeEdges:772 | The integral Schur matrix on the chosen places is the untwisted Weyl representation of their integral matrices. |
| `Columns.columnWeylEquiv` | UpperBound.Divisibility.HeckeEdges:718 | Split the Weyl indices into monomials at the places numbered by `t` and Weyl indices at the remaining places. |
| `Columns.schurMonomialEquiv` | UpperBound.Divisibility.HeckeEdges:700 | The one-row weight at `τ` identifies its Weyl indices with degree-`b` monomials in the numbering `q`. |
| `Columns.sourceFormOfValues` | UpperBound.Divisibility.HeckeEdges:829 | The source form with given values in `embValRing`, the `p`-integral complex numbers, at the representatives `ρ x` of the classes. |
| `divisibilityBound` | UpperBound.Divisibility.JetExponent:55 | The divisibility bound at `p` of stage `j`, for a set `ev` of places. |
| `lowBoxes` | UpperBound.Divisibility.JetExponent:50 | The number of boxes in the columns counted by `New.Data.lowColumns` j τ: the sum of h·`columnCount τ h` over h < n_{j+1}, h ≠ 1. |
| `lowColumns` | UpperBound.Divisibility.JetExponent:45 | The number of columns at τ of height below n_{j+1} and different from 1: the sum of `columnCount τ h` over h < n_{j+1}, h ≠ 1. |
| `localSourceExponent` | UpperBound.Divisibility.LocalDivisibility:402 | Exponent in the local source module bound. |
| `localSourceModule` | UpperBound.Divisibility.LocalDivisibility:409 | The local source module, using the full mark at exceptional primes and the Up operator at the level. |
| `IntegralSourceForm` | UpperBound.Divisibility.MarkedPrimeBounds:79 | The module of integral source forms: the elements of `D.SourceForm` of gauge at most `1`. |
| `IsMarked.scaledHeckeOperator` | UpperBound.Divisibility.MarkedPrimeBounds:525 | The operator `p ^ A_𝔩 • T_{𝔩,𝔯}` on `D.SourceForm`, as an endomorphism over `embValRing`; here `T_{𝔩,𝔯}` is the Hecke operator at the marked prime `𝔩` of index `𝔯 = D.ceilLogLifts p`, which preserves `D.SourceForm`. |
| `UpIntegralForm` | UpperBound.Divisibility.SetupAtLevel:335 | The module `𝒜'` of the forms `φ` on `X_0` such that `Up ^ (ϱ + 1) φ` is a source form with values integral for `L_0`, over the ring `embValRing` of complex numbers that `ιₚ` sends to `N`-adic integers. |
| `formRepAtN` | UpperBound.Divisibility.SetupAtLevel:94 | Forms on `X_j` as a representation of `GL` at `Σ_N`, in a basis of `L_j`. |
| `liftAtN` | UpperBound.Divisibility.ValuationAtLevel:314 | The lift from `X_j` to `X_{j+1}` by `v` with the function `Ψ` at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, as a linear map in `Ψ`. |
| `schrodingerOpAtN` | UpperBound.Divisibility.ValuationAtLevel:303 | Put a function `Ψ` of matrices at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, on a finite datum. |
| `liftTargetRep` | UpperBound.Divisibility.ValuationAtNonSplitPrimes:890 | The action `b ↦ ω (1, b)` of the finite unitary group of `X_{j+1}` on the data of the lift from `X_j` to `X_{j+1}`. |
| `ChainTensor.IsInvariant` | UpperBound.Objects.ColumnLiftData:713 | A tensor is jointly invariant if the levels of `X_0, …, X_{m-1}` fix it under the Weil actions for `ϑ`, with the identity on `X_m`. |
| `branching` | UpperBound.Objects.ColumnLiftData:549 | The integral branching map from the Weyl module of `μ(X_m)` to that of `μ(Y_m)`. |
| `chainCombination` | UpperBound.Objects.ColumnLiftData:671 | The linear map ∑_x Ψ(x)·C_x from algebraic forms of stage 0 to stage j, where C_x is the chain (`New.chain`) of j theta lifts with data Φ x. |
| `chainOfTensor` | UpperBound.Objects.ColumnLiftData:768 | The chain of double lifts of a form on `X_0`, as a linear function of the tensor of data. |
| `compositeLift` | UpperBound.Objects.ColumnLiftData:773 | The composite lift: the chain of double lifts with the glued tensor of `Ψ` as data, followed by the restriction of forms from `X_m` to `Y_m`. |
| `liftKernel` | UpperBound.Objects.ColumnLiftData:640 | The theta kernel of lift j + 1, for a character ϑ of U(1)(𝔸) of weight 0 with given tame part (`New.Data.TameChar`). |
| `restrictToY` | UpperBound.Objects.ColumnLiftData:584 | The restriction of algebraic forms from X_m to Y_m: restrict to points diag(h,1), apply the branching matrix, and multiply by ∏_τ τ(π̄)^{−n_τ}, τ read as its embedding in the CM type. |
| `restrictToYOfEq` | UpperBound.Objects.ColumnLiftData:756 | The restriction map `restrictToY` on forms on `X_l`, for a number `l` equal to `m`. |
| `restrictedChain` | UpperBound.Objects.ColumnLiftData:677 | The combination `Ψ` of the chains of `m` lifts whose data are translates of the integral vacuum, followed by the restriction to `Y_m`. |
| `FormX` | UpperBound.Objects.SourceForms:25 | Smooth algebraic forms on `X_j` of weight (`D.columnCount`, `D.lastEntry j`). |
| `LevelFormX` | UpperBound.Objects.SourceForms:29 | Algebraic forms on `X_j` of weight (`D.columnCount`, `D.lastEntry j`) fixed by `D.levelX j`. |
| `SourceForm` | UpperBound.Objects.SourceForms:33 | The source forms on `X₀`, fixed by the initial level `D.levelX 0`. |
| `besselPeriod` | UpperBound.Seesaw.PoincareMap:49 | The Bessel period `∫_{[R₀]} 𝒲_φ (r) conj (y (r g)) dr`, linear in the source form `φ` and conjugate linear in the form `y` on `Y₀`. |
| `poincareAt` | UpperBound.Seesaw.PoincareMap:81 | The Poincaré map `𝒫 : 𝒜(X₀) → 𝒜(Y₀)` for an archimedean point `g` of `G₀` and a linear form `t`: the form `𝒫 φ` represents the Bessel period of `φ`. |
| `lowerChainPoincareScale` | UpperBound.Seesaw.SeesawIdentity:597 | Integrate the supplied top coefficients against the supplied cutoffs. |
| `restrictToFormY` | UpperBound.Seesaw.SeesawIdentity:68 | The restriction from the forms `D.FormX M` on `X_m` to the forms `D.FormY M` of the lower chain on `Y_m`: it is `D.restrictToY`, read in automorphic forms. |
| `topRestrictionCoefficient` | UpperBound.Seesaw.SeesawIdentity:86 | The coefficient of the top restriction period, including the normalization of the Weyl inner product and the branching power of the CM generator. |
| `unfoldedPeriod` | UpperBound.Seesaw.SeesawIdentity:291 | The integral `Ξ_{k+1}` of the product `𝒲_{k+1} z` over `R_{k+1}(F) \ G_{k+1}(𝔸)`, where `𝒲_{k+1} = unfoldStage ϑ t φ ξ y k hk Y` is the function on `G_{k+1}` left by the first `k + 1` steps of unfolding for the source form `φ`, the linear f |
| `unfoldStage` | UpperBound.Seesaw.UnfoldingStages:730 | The function `𝒲_{k+1}` on `U(Y_{k+1})` that the first `k + 1` unfolding steps leave. |
| `unfoldStageOn` | UpperBound.Seesaw.UnfoldingStages:721 | The function on `R_k` that enters step `k + 1` of the unfolding: `𝒲_φ` for `k = 0`, and `γ ↦ 𝒲_k (γ g_k)` with `g_k = (ξ k, y k)` for `k > 0`. |
| `rowSizeSum` | UpperBound.Size.ArchimedeanBounds:158 | The sum of `s_∞ = D.jetSize` over the lengths of the first `n_j = D.n j` rows, at all infinite places `τ`, of the Young diagrams of the weight of the lift from `X_j` to `X_{j+1}`. |
| `RamifiedSourceForm` | UpperBound.Size.RamifiedSourceForms:369 | The ramified source forms, cut out in the level `D.levelX 0` by the projection `∏ w, (1 - q_w)` that kills the cyclic mean at each prime `w ∣ π`. |
| `centralRep` | UpperBound.Size.RamifiedSourceForms:286 | The representation of the norm-one finite adeles U(1)(𝔸_f) on source forms, by right translation by scalar matrices. |
| `ramifiedSourceProjection` | UpperBound.Size.RamifiedSourceForms:323 | The projection `∏ w, (1 - q_w)` on source forms, with `q_w` the average of the first `N - 1` powers of the central action of `D.scalingGenerator w`. |
| `ramifyingOp` | UpperBound.Size.RamifiedSourceForms:382 | The product over `w ∈ s` of the operators `1 - z_w` on source forms, where `z_w = D.scalingGenerator w` acts through `D.centralRep`. |
| `scalingPrimitive` | UpperBound.Size.ShortColumnBounds:165 | Cyclic primitive of a form at the chosen scaling generator. |
| `rowMainLength` | UpperBound.Size.SizeEstimatesBounds:50 | The main length of row `i` of a lift diagram at the place `τ`: the number `D.columnCount τ 1` of columns of height `1` for the first row (`i = 0`), the weight `κ(τ) = D.weight τ` for the next `k - 1` rows, and `0` for the others. |

### 2. 図形に依存する宣言（推移的）：383（New 383、New 全体 11427 の 3%）

| フォルダ（New） | 図形に依存 | フォルダの宣言 | 割合 |
|---|---:|---:|---:|
| `UpperBound.Divisibility` | 112 | 327 | 34% |
| `Spanning.Unfolding` | 50 | 964 | 5% |
| `UpperBound.Seesaw` | 39 | 487 | 8% |
| `UpperBound.Objects` | 38 | 258 | 15% |
| `UpperBound.Size` | 34 | 134 | 25% |
| `Spanning.SecondMoment` | 20 | 121 | 17% |
| `Foundation.Objects` | 18 | 443 | 4% |
| `Determinant.Chain` | 13 | 340 | 4% |
| `Determinant.Twist` | 13 | 42 | 31% |
| `Determinant.AuxiliaryForms` | 9 | 371 | 2% |
| `Reduction.NormalizedPoincare` | 7 | 7 | 100% |
| `OneLift.ComparisonHeights` | 6 | 39 | 15% |
| `Main` | 5 | 5 | 100% |
| `Reduction.OneSidedBound` | 4 | 9 | 44% |
| `Reduction.RamifiedSources` | 4 | 15 | 27% |
| `Reduction.TheoremA` | 4 | 4 | 100% |
| `Reduction.EnoughForms` | 3 | 4 | 75% |
| `OneLift.ComparisonOperator` | 2 | 404 | 0% |
| `Reduction.MainInequality` | 1 | 1 | 100% |
| `Reduction.NearIsometry` | 1 | 1 | 100% |

### 3. 証明の主な部品は図形と一般論に依存するか

| 部品 | 宣言 | 図形に依存 | 一般論に依存 | 一般論の宣言の数（閉包の中） |
|---|---:|---:|---:|---:|
| ⓪ 正規形（多変数） | `hasNormalForm_atRoot` | — | — | 0 |
| ① 大きさ | `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` | — | ○ | 144 |
| ② 大きさ＝L 値 | `CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize` | — | ○ | 228 |
| ③ 標準データの jet | `norm_jet_minorProd_jetSeries_le` | — | ○ | 7 |
| ③ の勘定 | `norm_jet_minorProd_le_of_hasNormalForm` | — | ○ | 7 |
| ③′ 持ち上げ一本 | `mem_raises_predictedDivisibility` | — | ○ | 97 |
| ④ 鋭さ | `sharpnessVacuumScale_spec` | — | — | 0 |
| 定理「衝突だけが失う」 | `le_divisibilityBound` | ○ | — | 0 |
| 合成持ち上げの整除性 | `localSourceModule_spec` | ○ | ○ | 249 |
| 合成持ち上げの大きさ | `weylNormSq_compositeLift_le` | ○ | ○ | 234 |
| A(a) | `span_short_integralRamified_eq_top` | ○ | ○ | 267 |
| A(b) | `indexLe_normalizedPoincare` | ○ | ○ | 272 |
| B | `exists_le_finrank_iSup_map_goodPoincare` | ○ | ○ | 190 |
| 下界 C | `integral_forms_long` | ○ | ○ | 309 |
| 主不等式 | `star_inequality` | ○ | ○ | 318 |

### 4. 一般論 `Lib.GLn.SchurModule` を直接使う New の宣言：838

| フォルダ | 数 |
|---|---:|
| `UpperBound.ElementaryDivisors` | 137 |
| `OneLift.ComparisonOperator` | 105 |
| `UpperBound.Divisibility` | 75 |
| `Determinant.AuxiliaryForms` | 61 |
| `OneLift.HeckeValues` | 59 |
| `Congruences.FirstOrder` | 51 |
| `Spanning.Unfolding` | 41 |
| `UpperBound.Seesaw` | 40 |
| `UpperBound.Size` | 38 |
| `Foundation.Objects` | 34 |
| `Determinant.Norms` | 30 |
| `Congruences.GaloisRepresentations` | 29 |
| `UpperBound.Objects` | 26 |
| `OneLift.FalseLifts` | 18 |
| `OneLift.ComparisonHeights` | 15 |
| `UpperBound.Kernels` | 15 |
| `Derivatives.Divisibility` | 14 |
| `Reduction.NormalizedPoincare` | 7 |
| `OneLift.PointForms` | 7 |
| `Spanning.SecondMoment` | 7 |

よく使われる一般論のモジュール（New からの直接の使用の延べ数）：`Basic`（1746）、`SchurOrthogonality`（191）、`SchurMatrix`（125）、`GramMatrix`（120）、`WeylKernel`（48）、`WeightRepresentation`（47）、`SchurNorm`（19）、`TensorModel`（17）、`Polarisation`（4）

