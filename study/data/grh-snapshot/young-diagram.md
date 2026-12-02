## grh-snapshot：ヤング図形の位置

図形そのもの：`columnCount`（New.YoungDiagram.Weights:52）。The number of columns of height `h` at the place `τ` of the weight on the definite space `X_j` of rank `n_j = k + j (t + 1)`, for `h < n_j` (see `weightX_eq`); here `k = D.k` and `t = D.t`.

一般論：Lib のフォルダ `Lib.GLn.SchurModule`（宣言 328、モジュール 11）。

### 1. 図形を直接使う宣言：285（主張・型に出る 243、中身だけ 42）

| フォルダ | 主張・型に出る | 中身だけ |
|---|---:|---:|
| `PoincareMap.PoincareSeries` | 19 | 11 |
| `UpperBound.Seesaw` | 23 | 1 |
| `AutomorphicForm.RamifiedSourceForms` | 23 | 0 |
| `ThetaLift.ColumnLiftData` | 18 | 3 |
| `ThetaLift.Chain` | 19 | 2 |
| `UpperBound.Divisibility` | 17 | 2 |
| `YoungDiagram.Weights` | 15 | 3 |
| `JetEstimates.Divisibility` | 10 | 5 |
| `UpperBound.TheoremAIndex` | 14 | 0 |
| `UpperBound.Size` | 12 | 1 |
| `AutomorphicForm.HeckeEdgeCoordinates` | 12 | 0 |
| `AutomorphicForm.Levels` | 8 | 3 |
| `YoungDiagram.TruncatedDiagramCounts` | 9 | 0 |
| `YoungDiagram.RowSize` | 3 | 4 |
| `UpperBound.ProjectedPoincare` | 4 | 1 |
| `AutomorphicForm.RamifiedShortSpanning` | 5 | 0 |
| `UpperBound.NormalizedPoincare` | 5 | 0 |
| `ThetaLift.RamifiedLiftVanishing` | 4 | 0 |
| `AutomorphicForm.SourceForms` | 3 | 0 |
| `ThetaLift.ChainDatumExpansion` | 2 | 1 |
| `Spanning.EnoughForms` | 2 | 1 |
| `Spanning.SecondMoment` | 2 | 1 |
| `PoincareMap.NearIsometry` | 1 | 2 |
| `ThetaLift.FinalRestriction` | 3 | 0 |
| `AutomorphicForm.MarkedHeckeOperators` | 2 | 0 |
| `UpperBound.ProjectedPoincareNorm` | 2 | 0 |
| `JetEstimates.Kernels` | 2 | 0 |
| `UpperBound.TheoremASpanning` | 2 | 0 |
| `YoungDiagram.MarkedDiagramCounts` | 1 | 0 |
| `YoungDiagram.SourceDiagramBoxes` | 1 | 0 |
| `MainInequality` | 0 | 1 |

図形を中身に使う定義（63）：

| 定義 | 場所 | docstring の最初の文 |
|---|---:|---:|
| `Columns.columnIntegralSchur` | AutomorphicForm.HeckeEdgeCoordinates:240 | The integral Schur matrix on the chosen places is the untwisted Weyl representation of their integral matrices. |
| `Columns.columnWeylEquiv` | AutomorphicForm.HeckeEdgeCoordinates:186 | Split the Weyl indices into monomials at the places numbered by `t` and Weyl indices at the remaining places. |
| `Columns.schurMonomialEquiv` | AutomorphicForm.HeckeEdgeCoordinates:168 | The one-row weight at `τ` identifies its Weyl indices with degree-`b` monomials in the numbering `q`. |
| `Columns.sourceFormOfValues` | AutomorphicForm.HeckeEdgeCoordinates:297 | The source form with given values in `embValRing`, the `p`-integral complex numbers, at the representatives `ρ x` of the classes. |
| `sumDegreeOf` | AutomorphicForm.Levels.LevelPrimeColength:23 | The degree in the variable `a`, summed over all pairs of a class and a basis vector of the values of source forms. |
| `UpIntegralForm` | AutomorphicForm.Levels.LevelPrimeSourceForms:254 | The module `𝒜'` of the forms `φ` on `X_0` such that `Up ^ (ϱ + 1) φ` is a source form with values integral for `L_0`, over the ring `embValRing` of complex numbers that `ιₚ` sends to `N`-adic integers. |
| `formRepAtN` | AutomorphicForm.Levels.LevelPrimeSourceForms:27 | Forms on `X_j` as a representation of `GL` at `Σ_N`, in a basis of `L_j`. |
| `IsMarked.scaledHeckeOperator` | AutomorphicForm.MarkedHeckeOperators:48 | The operator `p ^ A_𝔩 • T_{𝔩,𝔯}` on `D.SourceForm`, as an endomorphism over `embValRing`; here `T_{𝔩,𝔯}` is the Hecke operator at the marked prime `𝔩` of index `𝔯 = D.ceilLogLifts p`, which preserves `D.SourceForm`. |
| `IsMarked.scaledHeckeOperatorProduct` | AutomorphicForm.MarkedHeckeOperators:63 | The ordered product of the scaled Hecke operators at the marked primes. |
| `IntegralSourceForm` | AutomorphicForm.RamifiedSourceForms.Integrality:24 | The module of integral source forms: the elements of `D.SourceForm` of gauge at most `1`. |
| `integralRamified` | AutomorphicForm.RamifiedSourceForms.Integrality:32 | The ramified source forms that are integral at every `ι`, where `ι` runs over the pairs of a prime `p` and a `p`-adic place of `ℂ` (`PrimePadicIso`). |
| `RamifiedSourceForm` | AutomorphicForm.RamifiedSourceForms.RamificationProjection:358 | The ramified source forms, cut out in the level `D.levelX 0` by the projection `∏ w, (1 - q_w)` that kills the cyclic mean at each prime `w ∣ π`. |
| `centralRep` | AutomorphicForm.RamifiedSourceForms.RamificationProjection:275 | The representation of the norm-one finite adeles U(1)(𝔸_f) on source forms, by right translation by scalar matrices. |
| `ramifiedSourceProjection` | AutomorphicForm.RamifiedSourceForms.RamificationProjection:312 | The projection `∏ w, (1 - q_w)` on source forms, with `q_w` the average of the first `N - 1` powers of the central action of `D.scalingGenerator w`. |
| `ramifyingOp` | AutomorphicForm.RamifiedSourceForms.RamificationProjection:371 | The product over `w ∈ s` of the operators `1 - z_w` on source forms, where `z_w = D.scalingGenerator w` acts through `D.centralRep`. |
| `scalingPrimitive` | AutomorphicForm.RamifiedSourceForms.ScalingPrimitives:59 | Cyclic primitive of a form at the chosen scaling generator. |
| `FormX` | AutomorphicForm.SourceForms:25 | Smooth algebraic forms on `X_j` of weight (`D.columnCount`, `D.lastEntry j`). |
| `LevelFormX` | AutomorphicForm.SourceForms:29 | Algebraic forms on `X_j` of weight (`D.columnCount`, `D.lastEntry j`) fixed by `D.levelX j`. |
| `SourceForm` | AutomorphicForm.SourceForms:33 | The source forms on `X₀`, fixed by the initial level `D.levelX 0`. |
| `divisibilityBound` | JetEstimates.Divisibility.JetExponent:47 | The divisibility bound at `p` of stage `j`, for a set `ev` of places. |
| `partnerTerm` | JetEstimates.Divisibility.JetExponent:59 | The term of the place `τ` and the exponent `e` in the predicted divisibility of stage `j`, after removing the long rows at the places of `ev` and without the factor `v(π_p)`. |
| `liftLoss` | JetEstimates.Divisibility.NeighborLiftValuation:26 | The loss of the lift from `X_j` to `X_{j+1}` evaluated at a neighbor: `𝔯 = D.ceilLogLifts p` for each low column (height below `n_{j+1}` and different from one) at a place of `placesInducing Λ`, less the divisibility bound for the set `plac |
| `goodPoincare` | PoincareMap.NearIsometry.SecondMomentNearIsometry:28 | The map `#Ḡ · e₀ s P` from all source forms to the target forms. |
| `scaledPoincare` | PoincareMap.NearIsometry.SecondMomentNearIsometry:71 | The Poincaré map times `D.poincareScale`, in the coordinates `D.sourceFormCoords` of the source forms, whose standard inner product serves as the inner product of the source. |
| `besselPeriod` | PoincareMap.PoincareSeries.BesselPeriod:102 | The Bessel period `∫_{[R₀]} 𝒲_φ (r) conj (y (r g)) dr`, linear in the source form `φ` and conjugate linear in the form `y` on `Y₀`. |
| `poincareAt` | PoincareMap.PoincareSeries.BesselPeriod:134 | The Poincaré map `𝒫 : 𝒜(X₀) → 𝒜(Y₀)` for an archimedean point `g` of `G₀` and a linear form `t`: the form `𝒫 φ` represents the Bessel period of `φ`. |
| `sourceFormCoords` | PoincareMap.PoincareSeries.FillingAdmissible:171 | The isomorphism that applies the central translation by `D.latticeScale 0` to a source form on X₀ and takes its values at the class representatives, in the coordinates of the Bessel systems. |
| `besselAveragePoint` | PoincareMap.PoincareSeries.FillingData:446 | The real point at which the normalized Bessel average is formed. |
| `besselSystem` | PoincareMap.PoincareSeries.FillingData:490 | The Bessel system at the real place `v`, formed from the normalized average at the stationary point and its cut. |
| `besselValueParameter` | PoincareMap.PoincareSeries.FillingData:423 | The lowest K-type parameter on the target of the Bessel representation at `v`. |
| `besselForm` | PoincareMap.PoincareSeries.SeriesPeriod:786 | The functional of the normalized Bessel period. |
| `besselPeriodVector` | PoincareMap.PoincareSeries.SeriesPeriod:758 | The vector of the local average forming the Bessel function at `v`. |
| `besselPoint` | PoincareMap.PoincareSeries.SeriesPeriod:783 | The tuple of local Bessel points expressed in the real coordinates of the graded space. |
| `poincare` | PoincareMap.PoincareSeries.SeriesPeriod:830 | The Poincaré map at the chosen point `besselPoint` and linear form `besselForm`: it sends a source form to the form on `Y₀` that represents its Bessel period, which for this choice is the Poincaré series of the Bessel function. |
| `bestGoodTranslateSubset` | Spanning.EnoughForms:44 | Among the affordable subsets in the supplied order, take one with largest span. |
| `liftAtN` | ThetaLift.Chain.LiftsAtLevelPrime:67 | The lift from `X_j` to `X_{j+1}` by `v` with the function `Ψ` at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, as a linear map in `Ψ`. |
| `schrodingerOpAtN` | ThetaLift.Chain.LiftsAtLevelPrime:55 | Put a function `Ψ` of matrices at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, on a finite datum. |
| `ChainTensor.IsInvariant` | ThetaLift.ColumnLiftData:593 | A tensor is jointly invariant if the levels of `X_0, …, X_{m-1}` fix it under the Weil actions for `ϑ`, with the identity on `X_m`. |
| `branching` | ThetaLift.ColumnLiftData:408 | The integral branching map from the Weyl module of `μ(X_m)` to that of `μ(Y_m)`. |
| `chainCombination` | ThetaLift.ColumnLiftData:530 | The linear map ∑_x Ψ(x)·C_x from algebraic forms of stage 0 to stage j, where C_x is the chain (`New.chain`) of j theta lifts with data Φ x. |
| `chainOfTensor` | ThetaLift.ColumnLiftData:648 | The chain of double lifts of a form on `X_0`, as a linear function of the tensor of data. |
| `compositeLift` | ThetaLift.ColumnLiftData:653 | The composite lift: the chain of double lifts with the glued tensor of `Ψ` as data, followed by the restriction of forms from `X_m` to `Y_m`. |
| `liftKernel` | ThetaLift.ColumnLiftData:499 | The theta kernel of lift j + 1, for a character ϑ of U(1)(𝔸) of weight 0 with given tame part (`New.Data.TameChar`). |
| `restrictToY` | ThetaLift.ColumnLiftData:443 | The restriction of algebraic forms from X_m to Y_m: restrict to points diag(h,1), apply the branching matrix, and multiply by ∏_τ τ(π̄)^{−n_τ}, τ read as its embedding in the CM type. |
| `restrictToYOfEq` | ThetaLift.ColumnLiftData:636 | The restriction map `restrictToY` on forms on `X_l`, for a number `l` equal to `m`. |
| `restrictedChain` | ThetaLift.ColumnLiftData:557 | The combination `Ψ` of the chains of `m` lifts whose data are translates of the integral vacuum, followed by the restriction to `Y_m`. |
| `restrictToFormY` | ThetaLift.FinalRestriction:25 | The restriction from the forms `D.FormX M` on `X_m` to the forms `D.FormY M` of the lower chain on `Y_m`: it is `D.restrictToY`, read in automorphic forms. |
| `topRestrictionCoefficient` | ThetaLift.FinalRestriction:32 | The coefficient of the top restriction period, including the normalization of the Weyl inner product and the branching power of the CM generator. |
| `liftTargetRep` | UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes:68 | The action `b ↦ ω (1, b)` of the finite unitary group of `X_{j+1}` on the data of the lift from `X_j` to `X_{j+1}`. |
| `localSourceExponent` | UpperBound.Divisibility.LocalDivisibility:87 | Exponent in the local source module bound. |
| `localSourceModule` | UpperBound.Divisibility.LocalDivisibility:94 | The local source module, using the full mark at exceptional primes and the Up operator at the level. |
| `normalizedPoincare` | UpperBound.NormalizedPoincare:97 | The map `φ ↦ c_B y`, with `y = #Ḡ · e₀ s c_ss⁻¹ 𝒫 φ`. |
| `projectedPoincare` | UpperBound.ProjectedPoincare:33 | The map `φ ↦ y = #Ḡ · e₀ s z`, with `z = c_ss⁻¹ 𝒫 φ`, from the source to the target. |
| `scaledInclusion` | UpperBound.ProjectedPoincare:28 | The inclusion of the ramified source forms, times the number `c_ss⁻¹` of the seesaw identity. |
| `seesawConst` | UpperBound.ProjectedPoincare:24 | A non-zero constant `c_ss` for which the seesaw identity `New.Data.seesaw_identity` holds with the linear form `D.besselForm` and the archimedean point `D.besselPoint`. |
| `unfoldedPeriod` | UpperBound.Seesaw.SeesawIdentity:74 | The integral `Ξ_{k+1}` of the product `𝒲_{k+1} z` over `R_{k+1}(F) \ G_{k+1}(𝔸)`, where `𝒲_{k+1} = unfoldStage ϑ t φ ξ y k hk Y` is the function on `G_{k+1}` left by the first `k + 1` steps of unfolding for the source form `φ`, the linear f |
| `unfoldStage` | UpperBound.Seesaw.UnfoldingStages:116 | The function `𝒲_{k+1}` on `U(Y_{k+1})` that the first `k + 1` unfolding steps leave. |
| `unfoldStageOn` | UpperBound.Seesaw.UnfoldingStages:107 | The function on `R_k` that enters step `k + 1` of the unfolding: `𝒲_φ` for `k = 0`, and `γ ↦ 𝒲_k (γ g_k)` with `g_k = (ξ k, y k)` for `k > 0`. |
| `jetMapConjugateExponent` | UpperBound.Size.ChainSize:28 | The norm exponent for one translate, from the vacuum bound, the number of jet variables, and the Schur growth exponent of the rows. |
| `integralRamifiedAt` | UpperBound.TheoremAIndex:98 | The ramified source forms integral at the single place `ι`. |
| `rowMainLength` | YoungDiagram.RowSize:42 | The main length of row `i` of a lift diagram at the place `τ`: the number `D.columnCount τ 1` of columns of height `1` for the first row (`i = 0`), the weight `κ(τ) = D.weight τ` for the next `k - 1` rows, and `0` for the others. |
| `rowSizeSum` | YoungDiagram.RowSize:98 | The sum of `s_∞ = D.jetSize` over the lengths of the first `n_j = D.n j` rows, at all infinite places `τ`, of the Young diagrams of the weight of the lift from `X_j` to `X_{j+1}`. |
| `columnsY` | YoungDiagram.Weights:83 | The number of columns of height `h` at `τ` of the weight on `Y_m`, for `h < n_m - 1` (see `weightY_eq`): the kept columns of height `h`, and the columns of height `h + 1` of the weight on `X_m` that are not kept. |

### 2. 図形に依存する宣言（推移的）：411（New 411、New 全体 11433 の 4%）

| フォルダ（New） | 図形に依存 | フォルダの宣言 | 割合 |
|---|---:|---:|---:|
| `PoincareMap.PoincareSeries` | 56 | 226 | 25% |
| `ThetaLift.ColumnLiftData` | 27 | 53 | 51% |
| `UpperBound.Seesaw` | 25 | 88 | 28% |
| `ThetaLift.Chain` | 24 | 44 | 55% |
| `AutomorphicForm.RamifiedSourceForms` | 23 | 47 | 49% |
| `UpperBound.Divisibility` | 22 | 26 | 85% |
| `PoincareMap.NearIsometry` | 18 | 18 | 100% |
| `YoungDiagram.Weights` | 18 | 61 | 30% |
| `JetEstimates.Divisibility` | 15 | 91 | 16% |
| `UpperBound.TheoremAIndex` | 14 | 14 | 100% |
| `UpperBound.Size` | 13 | 14 | 93% |
| `AutomorphicForm.HeckeEdgeCoordinates` | 12 | 16 | 75% |
| `AutomorphicForm.Levels` | 12 | 76 | 16% |
| `LowerBound.Chain` | 11 | 334 | 3% |
| `LowerBound.Twist` | 11 | 13 | 85% |
| `YoungDiagram.TruncatedDiagramCounts` | 9 | 16 | 56% |
| `LowerBound.AuxiliaryForms` | 9 | 353 | 3% |
| `ThetaLift.GoodProjectionLifts` | 7 | 9 | 78% |
| `YoungDiagram.RowSize` | 7 | 11 | 64% |
| `ThetaLift.RowChain` | 7 | 38 | 18% |
| `LowerBound.ComparisonHeights` | 6 | 40 | 15% |
| `UpperBound.NormalizedPoincare` | 5 | 11 | 45% |
| `ThetaLift.ChainDatumExpansion` | 5 | 25 | 20% |
| `Spanning.SecondMoment` | 5 | 23 | 22% |
| `AutomorphicForm.RamifiedShortSpanning` | 5 | 10 | 50% |

### 3. 証明の主な部品は図形と一般論に依存するか

| 部品 | 宣言 | 図形に依存 | 一般論に依存 | 一般論の宣言の数（閉包の中） |
|---|---:|---:|---:|---:|
| ⓪ 正規形（多変数） | `hasNormalForm_atRoot` | — | — | 0 |
| ① 大きさ | `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` | — | ○ | 144 |
| ② 大きさ＝L 値 | `CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize` | — | ○ | 228 |
| ③ 標準データの jet | `norm_schurJet_jetSeries_le_of_charges` | — | ○ | 77 |
| ③ の勘定 | `norm_jet_minorProd_le_of_charges` | — | ○ | 7 |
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

### 4. 一般論 `Lib.GLn.SchurModule` を直接使う New の宣言：853

| フォルダ | 数 |
|---|---:|
| `LowerBound.ComparisonOperator` | 96 |
| `LowerBound.AuxiliaryForms` | 56 |
| `GoodTwists.FirstOrder` | 51 |
| `PoincareMap.PoincareSeries` | 47 |
| `ThetaLift.HeckeValues` | 45 |
| `ThetaLift.Norms` | 30 |
| `GoodTwists.GaloisRepresentations` | 29 |
| `AutomorphicForm.RamifiedSourceForms` | 26 |
| `ElementaryDivisors.Edges` | 24 |
| `ThetaLift.Chain` | 24 |
| `ElementaryDivisors.LeviSchurAlgebra` | 23 |
| `UpperBound.Seesaw` | 22 |
| `ThetaLift.AuxiliaryPair` | 21 |
| `UpperBound.Divisibility` | 16 |
| `ThetaLift.ColumnLiftData` | 16 |
| `LowerBound.ComparisonHeights` | 15 |
| `ThetaLift.Descent` | 14 |
| `UpperBound.TheoremAIndex` | 14 |
| `ElementaryDivisors.AveragingMap` | 13 |
| `ElementaryDivisors.ElementaryDivisorTheorem` | 13 |

よく使われる一般論のモジュール（New からの直接の使用の延べ数）：`Basic`（1779）、`SchurOrthogonality`（187）、`GramMatrix`（144）、`SchurMatrix`（125）、`WeightRepresentation`（48）、`WeylKernel`（48）、`SchurNorm`（20）、`TensorModel`（17）、`Polarisation`（4）

