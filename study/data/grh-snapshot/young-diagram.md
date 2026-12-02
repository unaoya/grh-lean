## grh-snapshot：ヤング図形の位置

図形そのもの：`columnCount`（New.YoungDiagram.Weights.WeightColumns:25）。The number of columns of height `h` at the place `τ` of the weight on the definite space `X_j` of rank `n_j = k + j (t + 1)`, for `h < n_j` (see `weightX_eq`); here `k = D.k` and `t = D.t`.

一般論：Lib のフォルダ `Lib.GLn.SchurModule`（宣言 328、モジュール 11）。

### 1. 図形を直接使う宣言：276（主張・型に出る 235、中身だけ 41）

| フォルダ | 主張・型に出る | 中身だけ |
|---|---:|---:|
| `AutomorphicForm.SourceForms` | 53 | 3 |
| `ThetaLift.UpperRow` | 49 | 6 |
| `UpperBound.Divisibility` | 32 | 6 |
| `UpperBound.Seesaw` | 23 | 1 |
| `YoungDiagram.Weights` | 16 | 3 |
| `BesselPoincare.LocalBesselSystems` | 7 | 4 |
| `UpperBound.Size` | 8 | 2 |
| `YoungDiagram.TruncatedDiagramCounts` | 9 | 0 |
| `BesselPoincare.Map` | 4 | 3 |
| `BesselPoincare.LevelAndVolume` | 2 | 5 |
| `YoungDiagram.RowSize` | 3 | 4 |
| `AutomorphicForm.PoincareMap` | 6 | 0 |
| `UpperBound.ProjectedPoincare` | 5 | 0 |
| `UpperBound.ProjectedPoincareIndex` | 4 | 0 |
| `UpperBound.ProjectedPoincareMinors` | 3 | 0 |
| `AutomorphicForm.Levels` | 2 | 0 |
| `UpperBound.ProjectedPoincareLocalBounds` | 2 | 0 |
| `BesselPoincare.AmplitudeBlocks` | 0 | 2 |
| `MainInequality.Application` | 1 | 1 |
| `UpperBound.ProjectedPoincareNorm` | 2 | 0 |
| `AutomorphicForm.Spaces` | 1 | 0 |
| `YoungDiagram.MarkedDiagramCounts` | 1 | 0 |
| `AutomorphicForm.FormSpaces` | 1 | 0 |
| `UpperBound.TheoremASpanning` | 1 | 0 |
| `MainInequality.MainInequality` | 0 | 1 |

図形を中身に使う定義（61）：

| 定義 | 場所 | docstring の最初の文 |
|---|---:|---:|
| `LevelFormX` | AutomorphicForm.Levels.SourceForms:26 | Algebraic forms on `X_j` of weight (`D.columnCount`, `D.lastEntry j`) fixed by `D.levelX j`. |
| `SourceForm` | AutomorphicForm.Levels.SourceForms:30 | The source forms on `X₀`, fixed by the initial level `D.levelX 0`. |
| `besselPeriod` | AutomorphicForm.PoincareMap:59 | The Bessel period `∫_{[R₀]} 𝒲_φ (r) conj (y (r g)) dr`, linear in the source form `φ` and conjugate linear in the form `y` on `Y₀`. |
| `poincareAt` | AutomorphicForm.PoincareMap:91 | The Poincaré map `𝒫 : 𝒜(X₀) → 𝒜(Y₀)` for an archimedean point `g` of `G₀` and a linear form `t`: the form `𝒫 φ` represents the Bessel period of `φ`. |
| `Columns.columnIntegralSchur` | AutomorphicForm.SourceForms.HeckeEdgeCoordinates:240 | The integral Schur matrix on the chosen places is the untwisted Weyl representation of their integral matrices. |
| `Columns.columnWeylEquiv` | AutomorphicForm.SourceForms.HeckeEdgeCoordinates:186 | Split the Weyl indices into monomials at the places numbered by `t` and Weyl indices at the remaining places. |
| `Columns.schurMonomialEquiv` | AutomorphicForm.SourceForms.HeckeEdgeCoordinates:168 | The one-row weight at `τ` identifies its Weyl indices with degree-`b` monomials in the numbering `q`. |
| `Columns.sourceFormOfValues` | AutomorphicForm.SourceForms.HeckeEdgeCoordinates:297 | The source form with given values in `embValRing`, the `p`-integral complex numbers, at the representatives `ρ x` of the classes. |
| `IntegralSourceForm` | AutomorphicForm.SourceForms.Integrality:24 | The module of integral source forms: the elements of `D.SourceForm` of gauge at most `1`. |
| `integralRamified` | AutomorphicForm.SourceForms.Integrality:32 | The ramified source forms that are integral at every `ι`, where `ι` runs over the pairs of a prime `p` and a `p`-adic place of `ℂ` (`PrimePadicIso`). |
| `sumDegreeOf` | AutomorphicForm.SourceForms.LevelPrimeColength:23 | The degree in the variable `a`, summed over all pairs of a class and a basis vector of the values of source forms. |
| `UpIntegralForm` | AutomorphicForm.SourceForms.LevelPrimeSourceForms:254 | The module `𝒜'` of the forms `φ` on `X_0` such that `Up ^ (ϱ + 1) φ` is a source form with values integral for `L_0`, over the ring `embValRing` of complex numbers that `ιₚ` sends to `N`-adic integers. |
| `formRepAtN` | AutomorphicForm.SourceForms.LevelPrimeSourceForms:27 | Forms on `X_j` as a representation of `GL` at `Σ_N`, in a basis of `L_j`. |
| `IsMarked.scaledHeckeOperator` | AutomorphicForm.SourceForms.MarkedHeckeOperators:48 | The operator `p ^ A_𝔩 • T_{𝔩,𝔯}` on `D.SourceForm`, as an endomorphism over `embValRing`; here `T_{𝔩,𝔯}` is the Hecke operator at the marked prime `𝔩` of index `𝔯 = D.ceilLogLifts p`, which preserves `D.SourceForm`. |
| `IsMarked.scaledHeckeOperatorProduct` | AutomorphicForm.SourceForms.MarkedHeckeOperators:63 | The ordered product of the scaled Hecke operators at the marked primes. |
| `RamifiedSourceForm` | AutomorphicForm.SourceForms.RamificationProjection:228 | The ramified source forms, cut out in the level `D.levelX 0` by the projection `∏ w, (1 - q_w)` that kills the cyclic mean at each prime `w ∣ π`. |
| `centralRep` | AutomorphicForm.SourceForms.RamificationProjection:145 | The representation of the norm-one finite adeles U(1)(𝔸_f) on source forms, by right translation by scalar matrices. |
| `ramifiedSourceProjection` | AutomorphicForm.SourceForms.RamificationProjection:182 | The projection `∏ w, (1 - q_w)` on source forms, with `q_w` the average of the first `N - 1` powers of the central action of `D.scalingGenerator w`. |
| `ramifyingOp` | AutomorphicForm.SourceForms.RamificationProjection:241 | The product over `w ∈ s` of the operators `1 - z_w` on source forms, where `z_w = D.scalingGenerator w` acts through `D.centralRep`. |
| `scalingPrimitive` | AutomorphicForm.SourceForms.ScalingPrimitives:59 | Cyclic primitive of a form at the chosen scaling generator. |
| `FormX` | AutomorphicForm.Spaces.Forms:31 | Smooth algebraic forms on `X_j` of weight (`D.columnCount`, `D.lastEntry j`). |
| `scaledPoincare` | BesselPoincare.AmplitudeBlocks:59 | The Poincaré map times `D.poincareScale`, in the coordinates `D.sourceFormCoords` of the source forms, whose standard inner product serves as the inner product of the source. |
| `sourceFormCoords` | BesselPoincare.LevelAndVolume:131 | The isomorphism that applies the central translation by `D.latticeScale 0` to a source form on X₀ and takes its values at the class representatives, in the coordinates of the Bessel systems. |
| `besselAveragePoint` | BesselPoincare.LocalBesselSystems:287 | The real point at which the normalized Bessel average is formed. |
| `besselSystem` | BesselPoincare.LocalBesselSystems:331 | The Bessel system at the real place `v`, formed from the normalized average at the stationary point and its cut. |
| `besselValueParameter` | BesselPoincare.LocalBesselSystems:264 | The lowest K-type parameter on the target of the Bessel representation at `v`. |
| `besselForm` | BesselPoincare.Map:54 | The functional of the normalized Bessel period. |
| `besselPeriodVector` | BesselPoincare.Map:26 | The vector of the local average forming the Bessel function at `v`. |
| `besselPoint` | BesselPoincare.Map:51 | The tuple of local Bessel points expressed in the real coordinates of the graded space. |
| `poincare` | BesselPoincare.Map:98 | The Poincaré map at the chosen point `besselPoint` and linear form `besselForm`: it sends a source form to the form on `Y₀` that represents its Bessel period, which for this choice is the Poincaré series of the Bessel function. |
| `ChainTensor.IsInvariant` | ThetaLift.UpperRow.ColumnLiftData:293 | A tensor is jointly invariant if the levels of `X_0, …, X_{m-1}` fix it under the Weil actions for `ϑ`, with the identity on `X_m`. |
| `branching` | ThetaLift.UpperRow.ColumnLiftData:109 | The integral branching map from the Weyl module of `μ(X_m)` to that of `μ(Y_m)`. |
| `chainCombination` | ThetaLift.UpperRow.ColumnLiftData:229 | The linear map ∑_x Ψ(x)·C_x from algebraic forms of stage 0 to stage j, where C_x is the chain (`New.chain`) of j theta lifts with data Φ x. |
| `chainOfTensor` | ThetaLift.UpperRow.ColumnLiftData:348 | The chain of double lifts of a form on `X_0`, as a linear function of the tensor of data. |
| `compositeLift` | ThetaLift.UpperRow.ColumnLiftData:353 | The composite lift: the chain of double lifts with the glued tensor of `Ψ` as data, followed by the restriction of forms from `X_m` to `Y_m`. |
| `liftKernel` | ThetaLift.UpperRow.ColumnLiftData:202 | The theta kernel of lift j + 1, for a character ϑ of U(1)(𝔸) of weight 0 with given tame part (`New.Data.TameChar`). |
| `restrictToY` | ThetaLift.UpperRow.ColumnLiftData:146 | The restriction of algebraic forms from X_m to Y_m: restrict to points diag(h,1), apply the branching matrix, and multiply by ∏_τ τ(π̄)^{−n_τ}, τ read as its embedding in the CM type. |
| `restrictToYOfEq` | ThetaLift.UpperRow.ColumnLiftData:336 | The restriction map `restrictToY` on forms on `X_l`, for a number `l` equal to `m`. |
| `restrictedChain` | ThetaLift.UpperRow.ColumnLiftData:256 | The combination `Ψ` of the chains of `m` lifts whose data are translates of the integral vacuum, followed by the restriction to `Y_m`. |
| `restrictToFormY` | ThetaLift.UpperRow.FinalRestriction:26 | The restriction from the forms `D.FormX M` on `X_m` to the forms `D.FormY M` of the lower chain on `Y_m`: it is `D.restrictToY`, read in automorphic forms. |
| `topRestrictionCoefficient` | ThetaLift.UpperRow.FinalRestriction:33 | The coefficient of the top restriction period, including the normalization of the Weyl inner product and the branching power of the CM generator. |
| `liftAtN` | ThetaLift.UpperRow.LiftsAtLevelPrime:67 | The lift from `X_j` to `X_{j+1}` by `v` with the function `Ψ` at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, as a linear map in `Ψ`. |
| `schrodingerOpAtN` | ThetaLift.UpperRow.LiftsAtLevelPrime:55 | Put a function `Ψ` of matrices at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, on a finite datum. |
| `liftTargetRep` | UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes:68 | The action `b ↦ ω (1, b)` of the finite unitary group of `X_{j+1}` on the data of the lift from `X_j` to `X_{j+1}`. |
| `divisibilityBound` | UpperBound.Divisibility.GainComparison:47 | The divisibility bound at `p` of stage `j`, for a set `ev` of places. |
| `localSourceColengthExponent` | UpperBound.Divisibility.LocalDivisibility:86 | The exponent of `p` in the colength bound for `localSourceModule`. |
| `localSourceModule` | UpperBound.Divisibility.LocalDivisibility:96 | The local source module, using the full mark at exceptional primes and the Up operator at the level. |
| `neighborLiftGaugeExponent` | UpperBound.Divisibility.NeighborLiftValuation:372 | The loss of the lift from `X_j` to `X_{j+1}` evaluated at a neighbor: `𝔯 = D.ceilLogLifts p` for each low column (height below `n_{j+1}` and different from one) at a place of `placesInducing Λ`, less the divisibility bound for the set `plac |
| `SourceValueIndex` | UpperBound.Divisibility.SourceMinorCoordinates:59 | The coordinates of a source form are indexed by a level class and a Weyl basis vector. |
| `sourceValueCoordAt` | UpperBound.Divisibility.SourceMinorCoordinates:62 | Evaluate a source form at a specified representative of each class, in the Weyl basis. |
| `projectedPoincareAt` | UpperBound.ProjectedPoincare:32 | Apply the Poincaré map at the real point `g₀` with the coefficient `t₀` to a ramified source form divided by `scale`. |
| `scaledInclusion` | UpperBound.ProjectedPoincare:25 | The inclusion of the ramified source forms, multiplied by the inverse of `scale`. |
| `integralRamifiedAt` | UpperBound.ProjectedPoincareIndex:65 | The ramified source forms integral at the single place `ι`. |
| `IsSeesawScale` | UpperBound.Seesaw.SeesawIdentity:288 | A unit `scale` normalizes the seesaw identity for the source coefficient `t` and point `g` when it gives the identity with a chain datum for every tame character. |
| `unfoldedPeriod` | UpperBound.Seesaw.SeesawIdentity:72 | The integral `Ξ_{k+1}` of the product `𝒲_{k+1} z` over `R_{k+1}(F) \ G_{k+1}(𝔸)`, where `𝒲_{k+1} = unfoldStage ϑ t φ ξ y k hk Y` is the function on `G_{k+1}` left by the first `k + 1` steps of unfolding for the source form `φ`, the linear f |
| `unfoldStage` | UpperBound.Seesaw.UnfoldingStageEvaluation:112 | The function `𝒲_{k+1}` on `U(Y_{k+1})` that the first `k + 1` unfolding steps leave. |
| `unfoldStageOn` | UpperBound.Seesaw.UnfoldingStageEvaluation:103 | The function on `R_k` that enters step `k + 1` of the unfolding: `𝒲_φ` for `k = 0`, and `γ ↦ 𝒲_k (γ g_k)` with `g_k = (ξ k, y k)` for `k > 0`. |
| `jetMapConjugateExponent` | UpperBound.Size.ChainSize:30 | The norm exponent for one translate, from the vacuum bound, the number of jet variables, and the Schur growth exponent of the rows. |
| `longRowMainLength` | YoungDiagram.RowSize:42 | The main length of the long row. |
| `rowSizeSum` | YoungDiagram.RowSize:91 | The sum of `s_∞ = D.jetSize` over the lengths of the first `n_j = D.n j` rows, at all infinite places `τ`, of the Young diagrams of the weight of the lift from `X_j` to `X_{j+1}`. |
| `columnsY` | YoungDiagram.Weights.WeightColumns:51 | The number of columns of height `h` at `τ` of the weight on `Y_m`, for `h < n_m - 1` (see `weightY_eq`): the kept columns of height `h`, and the columns of height `h + 1` of the weight on `X_m` that are not kept. |

### 2. 図形に依存する宣言（推移的）：403（New 403、New 全体 11976 の 3%）

| フォルダ（New） | 図形に依存 | フォルダの宣言 | 割合 |
|---|---:|---:|---:|
| `ThetaLift.UpperRow` | 65 | 147 | 44% |
| `AutomorphicForm.SourceForms` | 57 | 96 | 59% |
| `UpperBound.Divisibility` | 44 | 92 | 48% |
| `UpperBound.Seesaw` | 25 | 105 | 24% |
| `BesselPoincare.LevelAndVolume` | 22 | 26 | 85% |
| `YoungDiagram.Weights` | 19 | 56 | 34% |
| `ThetaLift.LowerRow` | 18 | 68 | 26% |
| `BesselPoincare.LocalBesselSystems` | 14 | 28 | 50% |
| `UpperBound.Size` | 14 | 21 | 67% |
| `LowerBound.ChainDeterminants` | 13 | 149 | 9% |
| `BesselPoincare.FrameMass` | 10 | 21 | 48% |
| `BesselPoincare.AmplitudeBlocks` | 9 | 9 | 100% |
| `YoungDiagram.TruncatedDiagramCounts` | 9 | 10 | 90% |
| `LowerBound.AuxiliaryForms` | 9 | 360 | 2% |
| `YoungDiagram.RowSize` | 9 | 13 | 69% |
| `BesselPoincare.Map` | 8 | 8 | 100% |
| `AutomorphicForm.PoincareMap` | 6 | 6 | 100% |
| `MainInequality.Application` | 5 | 7 | 71% |
| `UpperBound.ProjectedPoincare` | 5 | 5 | 100% |
| `Main` | 5 | 5 | 100% |
| `BesselPoincare.GoodTypes` | 4 | 4 | 100% |
| `OneSidedBound` | 4 | 9 | 44% |
| `UpperBound.ProjectedPoincareIndex` | 4 | 4 | 100% |
| `UpperBound.ProjectedPoincareMinors` | 4 | 7 | 57% |
| `LowerBound.AuxiliaryFormSpanning` | 4 | 7 | 57% |

### 3. 証明の主な部品は図形と一般論に依存するか

| 部品 | 宣言 | 図形に依存 | 一般論に依存 | 一般論の宣言の数（閉包の中） |
|---|---:|---:|---:|---:|
| ⓪ 正規形（多変数） | `hasNormalForm_atRoot` | — | — | 0 |
| ① 大きさ | `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` | — | ○ | 144 |
| ② 大きさ＝L 値 | `CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq` | — | ○ | 228 |
| ③ 標準データの jet | `norm_schurJet_jetSeries_le_of_charges` | — | ○ | 77 |
| ③ の勘定 | `norm_jet_minorProd_le_of_charges` | — | ○ | 7 |
| ③′ 持ち上げ一本 | `mem_raises_predictedDivisibility` | — | ○ | 97 |
| ④ 鋭さ | `sharpnessVacuumScale_spec` | — | — | 0 |
| 定理「衝突だけが失う」 | `le_divisibilityBound` | ○ | — | 0 |
| 合成持ち上げの整除性 | `localSourceModule_spec` | ○ | ○ | 249 |
| 合成持ち上げの大きさ | `weylNormSq_compositeLift_le` | ○ | ○ | 234 |
| A(a) | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | ○ | ○ | 262 |
| A(b) | `targetIndexNorm_projectedPoincare_le` | ○ | ○ | 268 |
| B | `exists_few_translates_finrank_map_ge` | — | — | 0 |
| 下界 C | `integral_forms_long_of_targetIndexNorm_le` | ○ | ○ | 303 |
| 主不等式 | `star_inequality` | ○ | ○ | 318 |

### 4. 一般論 `Lib.GLn.SchurModule` を直接使う New の宣言：887

| フォルダ | 数 |
|---|---:|
| `ThetaLift.DescentPair` | 62 |
| `AutomorphicForm.SourceForms` | 57 |
| `LowerBound.AuxiliaryForms` | 56 |
| `ThetaLift.PairLifts` | 55 |
| `LowerBound.ComparisonOperators` | 46 |
| `ThetaLift.UpperRow` | 44 |
| `GoodTwists.AuxiliaryHecke` | 36 |
| `LinearAlgebra.LeviSchur` | 34 |
| `LowerBound.ComparisonGeometry` | 34 |
| `GoodTwists.LiftRepresentations` | 31 |
| `UpperBound.Divisibility` | 28 |
| `LowerBound.FalseLifts` | 24 |
| `UpperBound.Seesaw` | 22 |
| `ElementaryDivisors.Pairing` | 22 |
| `LowerBound.CarrierForms` | 22 |
| `ElementaryDivisors.Averaging` | 21 |
| `PoincareMap.Series` | 20 |
| `AutomorphicForm.General` | 19 |
| `GoodTwists.Denominators` | 19 |
| `ThetaLift.LowerRow` | 16 |

よく使われる一般論のモジュール（New からの直接の使用の延べ数）：`Basic`（1861）、`SchurOrthogonality`（197）、`GramMatrix`（141）、`SchurMatrix`（130）、`WeightRepresentation`（53）、`WeylKernel`（47）、`SchurNorm`（19）、`TensorModel`（17）、`Polarisation`（4）

