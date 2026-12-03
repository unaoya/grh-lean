## grh-snapshot：ヤング図形の位置

図形そのもの：`columnCount`（New.YoungDiagram.Weights.WeightColumns:28）。The number of columns of height `h` at the place `τ` of the weight on the definite space `X_j` of rank `n_j = k + j (t + 1)`, for `h < n_j` (see `weightX_eq`); here `k = D.k` and `t = D.t`.

一般論：Lib のフォルダ `AutomorphicTheory.AutomorphicForm.GLn.SchurModule`（宣言 18、モジュール 2）。

### 1. 図形を直接使う宣言：278（主張・型に出る 232、中身だけ 46）

| フォルダ | 主張・型に出る | 中身だけ |
|---|---:|---:|
| `ThetaLift.UpperRow` | 50 | 6 |
| `AutomorphicForm.SourceForms` | 47 | 3 |
| `UpperBound.Divisibility` | 32 | 10 |
| `UpperBound.Seesaw` | 23 | 1 |
| `YoungDiagram.Weights` | 18 | 3 |
| `YoungDiagram.Sizes` | 12 | 5 |
| `BesselPoincare.LocalBesselSystems` | 6 | 4 |
| `BesselPoincare.Map` | 4 | 3 |
| `BesselPoincare.LevelAndVolume` | 2 | 5 |
| `UpperBound.Size` | 5 | 2 |
| `UpperBound.StandardSpanningComponents` | 7 | 0 |
| `AutomorphicForm.PoincareMap` | 6 | 0 |
| `UpperBound.ProjectedPoincare` | 5 | 0 |
| `UpperBound.ProjectedPoincareLocalBounds` | 3 | 0 |
| `UpperBound.ProjectedPoincareIndex` | 3 | 0 |
| `UpperBound.ProjectedPoincareMinors` | 3 | 0 |
| `AutomorphicForm.Levels` | 2 | 0 |
| `BesselPoincare.AmplitudeBlocks` | 0 | 2 |
| `MainInequality.Application` | 1 | 1 |
| `AutomorphicForm.Spaces` | 1 | 0 |
| `UpperBound.ProjectedPoincareNorm` | 1 | 0 |
| `UpperBound.TheoremASpanning` | 1 | 0 |
| `MainInequality.MainInequality` | 0 | 1 |

図形を中身に使う定義（62）：

| 定義 | 場所 | docstring の最初の文 |
|---|---:|---:|
| `LevelFormX` | AutomorphicForm.Levels.SourceForms:28 | Algebraic forms on `X_j` of weight (`D.columnCount`, `D.lastEntry j`) fixed by `D.levelX j`. |
| `SourceForm` | AutomorphicForm.Levels.SourceForms:32 | The source forms on `X₀`, fixed by the initial level `D.levelX 0`. |
| `besselPeriod` | AutomorphicForm.PoincareMap:61 | The Bessel period `∫_{[R₀]} 𝒲_φ (r) conj (y (r g)) dr`, linear in the source form `φ` and conjugate linear in the form `y` on `Y₀`. |
| `poincareAt` | AutomorphicForm.PoincareMap:93 | The Poincaré map `𝒫 : 𝒜(X₀) → 𝒜(Y₀)` for an archimedean point `g` of `G₀` and a linear form `t`: the form `𝒫 φ` represents the Bessel period of `φ`. |
| `Columns.columnIntegralSchur` | AutomorphicForm.SourceForms.HeckeEdgeCoordinates:248 | The integral Schur matrix on the chosen places is the untwisted Weyl representation of their integral matrices. |
| `Columns.columnWeylEquiv` | AutomorphicForm.SourceForms.HeckeEdgeCoordinates:194 | Split the Weyl indices into monomials at the places numbered by `t` and Weyl indices at the remaining places. |
| `Columns.schurMonomialEquiv` | AutomorphicForm.SourceForms.HeckeEdgeCoordinates:176 | The one-row weight at `τ` identifies its Weyl indices with degree-`b` monomials in the numbering `q`. |
| `Columns.sourceFormOfValues` | AutomorphicForm.SourceForms.HeckeEdgeCoordinates:305 | The source form with given values in `embValRing`, the `p`-integral complex numbers, at the representatives `ρ x` of the classes. |
| `IntegralSourceForm` | AutomorphicForm.SourceForms.Integrality:28 | The module of integral source forms: the elements of `D.SourceForm` of gauge at most `1`. |
| `integralRamified` | AutomorphicForm.SourceForms.Integrality:36 | The ramified source forms that are integral at every `ι`, where `ι` runs over the pairs of a prime `p` and a `p`-adic place of `ℂ` (`PrimePadicIso`). |
| `sumDegreeOf` | AutomorphicForm.SourceForms.LevelPrimeColength:25 | The degree in the variable `a`, summed over all pairs of a class and a basis vector of the values of source forms. |
| `UpIntegralForm` | AutomorphicForm.SourceForms.LevelPrimeSourceForms:258 | The module `𝒜'` of the forms `φ` on `X_0` such that `Up ^ (ϱ + 1) φ` is a source form with values integral for `L_0`, over the ring `embValRing` of complex numbers that `ιₚ` sends to `N`-adic integers. |
| `formRepAtN` | AutomorphicForm.SourceForms.LevelPrimeSourceForms:29 | Forms on `X_j` as a representation of `GL` at `Σ_N`, in a basis of `L_j`. |
| `IsMarked.scaledHeckeOperator` | AutomorphicForm.SourceForms.MarkedHeckeOperators:50 | The operator `p ^ A_𝔩 • T_{𝔩,𝔯}` on `D.SourceForm`, as an endomorphism over `embValRing`; here `T_{𝔩,𝔯}` is the Hecke operator at the marked prime `𝔩` of index `𝔯 = D.ceilLogLifts p`, which preserves `D.SourceForm`. |
| `IsMarked.scaledHeckeOperatorProduct` | AutomorphicForm.SourceForms.MarkedHeckeOperators:65 | The ordered product of the scaled Hecke operators at the marked primes. |
| `RamifiedSourceForm` | AutomorphicForm.SourceForms.RamificationProjection:235 | The ramified source forms, cut out in the level `D.levelX 0` by the projection `∏ w, (1 - q_w)` that kills the cyclic mean at each prime `w ∣ π`. |
| `centralRep` | AutomorphicForm.SourceForms.RamificationProjection:149 | The representation of the norm-one finite adeles U(1)(𝔸_f) on source forms, by right translation by scalar matrices. |
| `ramifiedSourceProjection` | AutomorphicForm.SourceForms.RamificationProjection:189 | The projection `∏ w, (1 - q_w)` on source forms, with `q_w` the average of the first `N - 1` powers of the central action of `D.scalingGenerator w`. |
| `ramifyingOp` | AutomorphicForm.SourceForms.RamificationProjection:248 | The product over `w ∈ s` of the operators `1 - z_w` on source forms, where `z_w = D.scalingGenerator w` acts through `D.centralRep`. |
| `scalingPrimitive` | AutomorphicForm.SourceForms.ScalingPrimitives:61 | Cyclic primitive of a form at the chosen scaling generator. |
| `FormX` | AutomorphicForm.Spaces.Forms:35 | Smooth algebraic forms on `X_j` of weight (`D.columnCount`, `D.lastEntry j`). |
| `scaledPoincare` | BesselPoincare.AmplitudeBlocks:63 | The Poincaré map times `D.poincareScale`, in the coordinates `D.sourceFormCoords` of the source forms, whose standard inner product serves as the inner product of the source. |
| `sourceFormCoords` | BesselPoincare.LevelAndVolume:136 | The isomorphism that applies the central translation by `D.latticeScale 0` to a source form on X₀ and takes its values at the class representatives, in the coordinates of the Bessel systems. |
| `besselAveragePoint` | BesselPoincare.LocalBesselSystems:282 | The real point at which the normalized Bessel average is formed. |
| `besselSystem` | BesselPoincare.LocalBesselSystems:324 | The Bessel system at the real place `v`, formed from the normalized average at the stationary point and its cut. |
| `besselValueParameter` | BesselPoincare.LocalBesselSystems:259 | The lowest K-type parameter on the target of the Bessel representation at `v`. |
| `besselAverageVector` | BesselPoincare.Map:29 | The vector of the local average forming the Bessel function at `v`. |
| `besselForm` | BesselPoincare.Map:60 | The Bessel-average functional built from `D.localBesselAverageNormalization` and `D.besselAverageVector`, scaled by `vol J / classIntegralFactor`. |
| `besselPoint` | BesselPoincare.Map:56 | The tuple `D.besselAveragePoint` of local Bessel points, pulled back along `D.filling_fits.realHomeomorph` to the real points of the graded space. |
| `poincare` | BesselPoincare.Map:108 | The Poincaré map at the chosen point `besselPoint` and linear form `besselForm`: it sends a source form to the form on `Y₀` that represents its Bessel period, which for this choice is the Poincaré series of the Bessel function. |
| `ChainTensor.IsInvariant` | ThetaLift.UpperRow.ColumnLiftData:297 | A tensor is jointly invariant if the levels of `X_0, …, X_{m-1}` fix it under the Weil actions for `ϑ`, with the identity on `X_m`. |
| `branching` | ThetaLift.UpperRow.ColumnLiftData:113 | The integral branching map from the Weyl module of `μ(X_m)` to that of `μ(Y_m)`. |
| `chainCombination` | ThetaLift.UpperRow.ColumnLiftData:233 | The linear map ∑_x Ψ(x)·C_x from algebraic forms of stage 0 to stage j, where C_x is the chain (`ThetaLift.chain`) of j theta lifts with data Φ x. |
| `chainOfTensor` | ThetaLift.UpperRow.ColumnLiftData:353 | The composite of the `ϱ + 1` double lifts of a form on `X_0`, as a linear map on the tensor of their data. |
| `compositeLift` | ThetaLift.UpperRow.ColumnLiftData:360 | The composite lift: the chain of double lifts with the glued tensor of `Ψ` as data, followed by the restriction of forms from `X_m` to `Y_m`. |
| `liftKernel` | ThetaLift.UpperRow.ColumnLiftData:206 | The theta kernel of lift j + 1, for a character ϑ of U(1)(𝔸) of weight 0 with given tame part (`New.Data.TameChar`). |
| `restrictToY` | ThetaLift.UpperRow.ColumnLiftData:150 | The restriction of algebraic forms from X_m to Y_m: restrict to points diag(h,1), apply the branching matrix, and multiply by ∏_τ τ(π̄)^{−n_τ}, τ read as its embedding in the CM type. |
| `restrictToYOfEq` | ThetaLift.UpperRow.ColumnLiftData:341 | The restriction map `restrictToY` on forms on `X_l`, for a number `l` equal to `m`. |
| `restrictedChain` | ThetaLift.UpperRow.ColumnLiftData:260 | The combination `Ψ` of the chains of `m` lifts whose data are translates of the integral vacuum, followed by the restriction to `Y_m`. |
| `restrictToFormY` | ThetaLift.UpperRow.FinalRestriction:92 | The restriction from the forms `D.FormX M` on `X_m` to the forms `D.FormY M` of the lower chain on `Y_m`: it is `D.restrictToY`, read in automorphic forms. |
| `topRestrictionCoefficient` | ThetaLift.UpperRow.FinalRestriction:99 | The coefficient of the top restriction period, including the normalization of the Weyl inner product and the branching power of the CM generator. |
| `liftAtN` | ThetaLift.UpperRow.LiftsAtLevelPrime:70 | The lift from `X_j` to `X_{j+1}` by `v` with the function `Ψ` at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, as a linear map in `Ψ`. |
| `schrodingerOpAtN` | ThetaLift.UpperRow.LiftsAtLevelPrime:58 | Put a function `Ψ` of matrices at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, on a finite datum. |
| `markedNeighborLoss` | UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation:27 | The transfer and low-column exponents of the marked chain, less the restored amount from the erased a-places. |
| `liftTargetRep` | UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes:72 | The action `b ↦ ω (1, b)` of the finite unitary group of `X_{j+1}` on the data of the lift from `X_j` to `X_{j+1}`. |
| `divisibilityBound` | UpperBound.Divisibility.GainComparison:50 | The divisibility bound at `p` of stage `j`, for a set `ev` of places. |
| `liftDiagramLoss` | UpperBound.Divisibility.GainComparison:62 | The diagram comparison loss of lift `j` at `p`, when height-one columns at `S` are erased. |
| `localSourceModule` | UpperBound.Divisibility.LocalDivisibility:87 | At an exceptional prime below `x₁`, the local source module is `Y ^ m M + p ^ j_p M`. |
| `neighborLiftGaugeExponent` | UpperBound.Divisibility.NeighborLiftValuation:356 | The loss of the lift from `X_j` to `X_{j+1}` evaluated at a neighbor: `𝔯 = D.ceilLogLifts p` for each low column (height below `n_{j+1}` and different from one) at a place of `placesInducing Λ`, less the divisibility bound for the set `plac |
| `SourceValueIndex` | UpperBound.Divisibility.SourceMinorCoordinates:64 | The coordinates of a source form are indexed by a level class and a Weyl basis vector. |
| `sourceValueCoordAt` | UpperBound.Divisibility.SourceMinorCoordinates:67 | Evaluate a source form at a specified representative of each class, in the Weyl basis. |
| `projectedPoincareAt` | UpperBound.ProjectedPoincare:34 | Apply the Poincaré map at the real point `g₀` with the coefficient `t₀` to a ramified source form divided by `scale`. |
| `scaledInclusion` | UpperBound.ProjectedPoincare:27 | The inclusion of the ramified source forms, multiplied by the inverse of `scale`. |
| `integralRamifiedAt` | UpperBound.ProjectedPoincareIndex:66 | The ramified source forms integral at the single place `ι`. |
| `IsSeesawScale` | UpperBound.Seesaw.SeesawIdentity:291 | A unit `scale` normalizes the seesaw identity for the source coefficient `t` and point `g` when it gives the identity with a chain datum for every tame character. |
| `unfoldedPeriod` | UpperBound.Seesaw.SeesawIdentity:74 | The integral `Ξ_{k+1}` of the product `𝒲_{k+1} z` over `R_{k+1}(F) \ G_{k+1}(𝔸)`, where `𝒲_{k+1} = unfoldStage ϑ t φ ξ y k hk Y` is the function on `G_{k+1}` left by the first `k + 1` steps of unfolding for the source form `φ`, the linear f |
| `unfoldStage` | UpperBound.Seesaw.UnfoldingStageEvaluation:114 | The function `𝒲_{k+1}` on `U(Y_{k+1})` that the first `k + 1` unfolding steps leave. |
| `unfoldStageOn` | UpperBound.Seesaw.UnfoldingStageEvaluation:105 | The function on `R_k` that enters step `k + 1` of the unfolding: `𝒲_φ` for `k = 0`, and `γ ↦ 𝒲_k (γ g_k)` with `g_k = (ξ k, y k)` for `k > 0`. |
| `jetMapConjugateExponent` | UpperBound.Size.ChainSize:32 | The norm exponent for one translate, from the vacuum bound, the number of jet variables, and the Schur growth exponent of the rows. |
| `longRowMainLength` | YoungDiagram.Sizes.RowSize:44 | The main length of the long row. |
| `rowSizeSum` | YoungDiagram.Sizes.RowSize:103 | The sum of `s_∞ = D.jetSize` over the lengths of the first `n_j = D.n j` rows, at all infinite places `τ`, of the Young diagrams of the weight of the lift from `X_j` to `X_{j+1}`. |
| `columnsY` | YoungDiagram.Weights.WeightColumns:59 | The number of columns of height `h` at `τ` of the weight on `Y_m`, for `h < n_m - 1` (see `weightY_eq`): the kept columns of height `h`, and the columns of height `h + 1` of the weight on `X_m` that are not kept. |

### 2. 図形に依存する宣言（推移的）：436（New 436、New 全体 3735 の 12%）

| フォルダ（New） | 図形に依存 | フォルダの宣言 | 割合 |
|---|---:|---:|---:|
| `UpperBound.Divisibility` | 75 | 126 | 60% |
| `ThetaLift.UpperRow` | 65 | 152 | 43% |
| `AutomorphicForm.SourceForms` | 51 | 90 | 57% |
| `UpperBound.Seesaw` | 25 | 105 | 24% |
| `BesselPoincare.LevelAndVolume` | 22 | 27 | 81% |
| `YoungDiagram.Weights` | 21 | 67 | 31% |
| `YoungDiagram.Sizes` | 20 | 33 | 61% |
| `ThetaLift.LowerRow` | 18 | 72 | 25% |
| `LowerBound.ChainDeterminants` | 15 | 145 | 10% |
| `BesselPoincare.LocalBesselSystems` | 13 | 28 | 46% |
| `UpperBound.Size` | 11 | 18 | 61% |
| `BesselPoincare.FrameMass` | 10 | 22 | 45% |
| `BesselPoincare.AmplitudeBlocks` | 9 | 9 | 100% |
| `LowerBound.AuxiliaryForms` | 9 | 363 | 2% |
| `BesselPoincare.Map` | 8 | 8 | 100% |
| `UpperBound.StandardSpanningComponents` | 7 | 8 | 88% |
| `AutomorphicForm.PoincareMap` | 6 | 6 | 100% |
| `MainInequality.Application` | 5 | 7 | 71% |
| `UpperBound.ProjectedPoincare` | 5 | 5 | 100% |
| `Main` | 5 | 5 | 100% |
| `BesselPoincare.GoodTypes` | 4 | 4 | 100% |
| `OneSidedBound` | 4 | 9 | 44% |
| `UpperBound.ProjectedPoincareMinors` | 4 | 7 | 57% |
| `UpperBound.ProjectedPoincareLocalBounds` | 4 | 4 | 100% |
| `LowerBound.AuxiliaryFormSpanning` | 4 | 7 | 57% |

### 3. 証明の主な部品は図形と一般論に依存するか

| 部品 | 宣言 | 図形に依存 | 一般論に依存 | 一般論の宣言の数（閉包の中） |
|---|---:|---:|---:|---:|
| ⓪ 正規形（多変数） | `CyclotomicTower.Parameters.hasNormalForm_atRoot` | — | — | 0 |
| ① 大きさ | `CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` | — | ○ | 7 |
| ② 大きさ＝L 値 | `CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq` | — | ○ | 9 |
| ③ 標準データの jet | `CyclotomicTower.Parameters.norm_schurJet_jetSeries_le_of_charges` | — | — | 0 |
| ③ の勘定 | `CyclotomicTower.Parameters.norm_jet_minorProd_le_of_charges` | — | — | 0 |
| ③′ 持ち上げ一本 | `CyclotomicTower.Parameters.mem_raises_predictedDivisibility_factorialLoss` | — | ○ | 6 |
| ④ 鋭さ | `sharpnessVacuumScale_spec` | — | — | 0 |
| 定理「衝突だけが失う」 | `Data.le_divisibilityBound` | （見つからない） |  |
| 合成持ち上げの整除性 | `localSourceModule_gauge` | ○ | ○ | 6 |
| 合成持ち上げの大きさ | `weylNormSq_compositeLift_le` | ○ | ○ | 10 |
| A(a) | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | ○ | ○ | 15 |
| A(b) | `targetIndexNorm_projectedPoincare_le` | ○ | ○ | 9 |
| B | `MatrixAlgebra.exists_few_translates_finrank_map_ge` | — | — | 0 |
| 下界 C | `integral_forms_long_of_targetIndexNorm_le` | ○ | ○ | 16 |
| 主不等式 | `star_inequality` | ○ | ○ | 16 |

### 4. 一般論 `AutomorphicTheory.AutomorphicForm.GLn.SchurModule` を直接使う New の宣言：34

| フォルダ | 数 |
|---|---:|
| `LowerBound.ComparisonOperators` | 8 |
| `AutomorphicForm.SourceForms` | 6 |
| `LowerBound.AuxiliaryForms` | 5 |
| `ThetaLift.PairLifts` | 3 |
| `UpperBound.Divisibility` | 3 |
| `LowerBound.FalseLifts` | 2 |
| `LowerBound.CarrierForms` | 2 |
| `AutomorphicForm.FormSpaces` | 2 |
| `ThetaLift.LowerRow` | 1 |
| `LowerBound.HeckeValues` | 1 |
| `ThetaLift.UpperRow` | 1 |

よく使われる一般論のモジュール（New からの直接の使用の延べ数）：`WeightRepresentation`（32）、`SchurNorm`（8）

