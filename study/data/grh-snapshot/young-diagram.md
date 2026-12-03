## grh-snapshot：ヤング図形の位置

図形そのもの：`columnCount`（New.YoungDiagram.Weights.WeightColumns:28）。The number of columns of height `h` at the place `τ` of the weight on the definite space `X_j` of rank `n_j = k + j (t + 1)`, for `h < n_j` (see `weightX_eq`); here `k = D.k` and `t = D.t`.

一般論：Lib のフォルダ `AutomorphicTheory.AutomorphicForm.GLn.SchurModule`（宣言 18、モジュール 2）。

### 1. 図形を直接使う宣言：213（主張・型に出る 175、中身だけ 38）

| フォルダ | 主張・型に出る | 中身だけ |
|---|---:|---:|
| `ThetaLift.UpperRow` | 44 | 7 |
| `AutomorphicForm.SourceForms` | 43 | 3 |
| `UpperBound.Divisibility` | 19 | 6 |
| `YoungDiagram.Weights` | 18 | 3 |
| `YoungDiagram.Sizes` | 12 | 5 |
| `UpperBound.Seesaw` | 12 | 0 |
| `BesselPoincare.LocalBesselSystems` | 4 | 3 |
| `BesselPoincare.Map` | 4 | 3 |
| `UpperBound.ProjectedPoincare` | 5 | 0 |
| `BesselPoincare.LevelAndVolume` | 2 | 3 |
| `MainInequality.Application` | 3 | 1 |
| `UpperBound.Size` | 0 | 2 |
| `AutomorphicForm.PoincareMap` | 2 | 0 |
| `AutomorphicForm.Spaces` | 1 | 0 |
| `AutomorphicForm.Levels` | 1 | 0 |
| `UpperBound.ProjectedPoincareLocalBounds` | 1 | 0 |
| `UpperBound.GainExponentBounds` | 0 | 1 |
| `BesselPoincare.AmplitudeBlocks` | 1 | 0 |
| `UpperBound.ProjectedPoincareIndex` | 1 | 0 |
| `BesselPoincare.NearIsometry` | 1 | 0 |
| `UpperBound.TheoremASpanning` | 1 | 0 |
| `MainInequality.MainInequality` | 0 | 1 |

図形を中身に使う定義（52）：

| 定義 | 場所 | docstring の最初の文 |
|---|---:|---:|
| `SourceForm` | AutomorphicForm.Levels.SourceForms:28 | The source forms on `X₀`, fixed by the initial level `D.levelX 0`. |
| `poincareAt` | AutomorphicForm.PoincareMap:54 | The Poincaré map `𝒫 : 𝒜(X₀) → 𝒜(Y₀)` for an archimedean point `g` of `G₀` and a linear form `t`: the form `𝒫 φ` represents the Bessel period of `φ`. |
| `Columns.columnIntegralSchur` | AutomorphicForm.SourceForms.HeckeEdgeCoordinates:248 | The integral Schur matrix on the chosen places is the untwisted Weyl representation of their integral matrices. |
| `Columns.columnWeylEquiv` | AutomorphicForm.SourceForms.HeckeEdgeCoordinates:194 | Split the Weyl indices into monomials at the places numbered by `t` and Weyl indices at the remaining places. |
| `Columns.schurMonomialEquiv` | AutomorphicForm.SourceForms.HeckeEdgeCoordinates:176 | The one-row weight at `τ` identifies its Weyl indices with degree-`b` monomials in the numbering `q`. |
| `Columns.sourceFormOfValues` | AutomorphicForm.SourceForms.HeckeEdgeCoordinates:305 | The source form with given values in `embValRing`, the `p`-integral complex numbers, at the representatives `ρ x` of the classes. |
| `IntegralSourceForm` | AutomorphicForm.SourceForms.Integrality:28 | The module of integral source forms: the elements of `D.SourceForm` of gauge at most `1`. |
| `integralRamified` | AutomorphicForm.SourceForms.Integrality:36 | The ramified source forms that are integral at every `ι`, where `ι` runs over the pairs of a prime `p` and a `p`-adic place of `ℂ` (`PrimePadicIso`). |
| `sumDegreeOf` | AutomorphicForm.SourceForms.LevelPrimeColength:25 | The degree in the variable `a`, summed over all pairs of a class and a basis vector of the values of source forms. |
| `UpIntegralForm` | AutomorphicForm.SourceForms.LevelPrimeSourceForms:262 | The module `𝒜'` of the forms `φ` on `X_0` such that `Up ^ (ϱ + 1) φ` is a source form with values integral for `L_0`, over the ring `embValRing` of complex numbers that `ιₚ` sends to `N`-adic integers. |
| `formRepAtN` | AutomorphicForm.SourceForms.LevelPrimeSourceForms:29 | Forms on `X_j` as a representation of `GL` at `Σ_N`, in a basis of `L_j`. |
| `IsMarked.scaledHeckeOperator` | AutomorphicForm.SourceForms.MarkedHeckeOperators:50 | The operator `p ^ A_𝔩 • T_{𝔩,𝔯}` on `D.SourceForm`, as an endomorphism over `embValRing`; here `T_{𝔩,𝔯}` is the Hecke operator at the marked prime `𝔩` of index `𝔯 = D.ceilLogLifts p`, which preserves `D.SourceForm`. |
| `IsMarked.scaledHeckeOperatorProduct` | AutomorphicForm.SourceForms.MarkedHeckeOperators:65 | The ordered product of the scaled Hecke operators at the marked primes. |
| `RamifiedSourceForm` | AutomorphicForm.SourceForms.RamificationProjection:217 | The ramified source forms, cut out in the level `D.levelX 0` by the projection `∏ w, (1 - q_w)` that kills the cyclic mean at each prime `w ∣ π`. |
| `centralRep` | AutomorphicForm.SourceForms.RamificationProjection:153 | The representation of the norm-one finite adeles U(1)(𝔸_f) on source forms, by right translation by scalar matrices. |
| `ramifiedSourceProjection` | AutomorphicForm.SourceForms.RamificationProjection:193 | The projection `∏ w, (1 - q_w)` on source forms, with `q_w` the average of the first `N - 1` powers of the central action of `D.scalingGenerator w`. |
| `ramifyingOp` | AutomorphicForm.SourceForms.RamificationProjection:230 | The product over `w ∈ s` of the operators `1 - z_w` on source forms, where `z_w = D.scalingGenerator w` acts through `D.centralRep`. |
| `scalingPrimitive` | AutomorphicForm.SourceForms.ScalingPrimitives:25 | Cyclic primitive of a form at the chosen scaling generator. |
| `FormX` | AutomorphicForm.Spaces.Forms:29 | Smooth algebraic forms on `X_j` of weight (`D.columnCount`, `D.lastEntry j`). |
| `sourceFormCoords` | BesselPoincare.LevelAndVolume:137 | The isomorphism that applies the central translation by `D.latticeScale 0` to a source form on X₀ and takes its values at the class representatives, in the coordinates of the Bessel systems. |
| `besselAveragePoint` | BesselPoincare.LocalBesselSystems:147 | The real point at which the normalized Bessel average is formed. |
| `besselSystem` | BesselPoincare.LocalBesselSystems:198 | The Bessel system at the real place `v`, formed from the normalized average at the stationary point and its cut. |
| `besselAverageVector` | BesselPoincare.Map:29 | The vector of the local average forming the Bessel function at `v`. |
| `besselForm` | BesselPoincare.Map:65 | The Bessel-average functional built from `D.localBesselAverageNormalization` and `D.besselAverageVector`, scaled by `vol J / classIntegralFactor`. |
| `besselPoint` | BesselPoincare.Map:61 | The tuple `D.besselAveragePoint` of local Bessel points, pulled back along `D.filling_fits.realHomeomorph` to the real points of the graded space. |
| `poincare` | BesselPoincare.Map:113 | The Poincaré map at the chosen point `besselPoint` and linear form `besselForm`: it sends a source form to the form on `Y₀` that represents its Bessel period, which for this choice is the Poincaré series of the Bessel function. |
| `ChainTensor.IsInvariant` | ThetaLift.UpperRow.ColumnLiftData:267 | A tensor is jointly invariant if the levels of `X_0, …, X_{m-1}` fix it under the Weil actions for `ϑ`, with the identity on `X_m`. |
| `branching` | ThetaLift.UpperRow.ColumnLiftData:114 | The integral branching map from the Weyl module of `μ(X_m)` to that of `μ(Y_m)`. |
| `chainCombination` | ThetaLift.UpperRow.ColumnLiftData:233 | The linear map ∑_x Ψ(x)·C_x from algebraic forms of stage 0 to stage j, where C_x is the chain (`ThetaLift.chain`) of j theta lifts with data Φ x. |
| `chainOfTensor` | ThetaLift.UpperRow.ColumnLiftData:324 | The composite of the `ϱ + 1` double lifts of a form on `X_0`, as a linear map on the tensor of their data. |
| `compositeLift` | ThetaLift.UpperRow.ColumnLiftData:331 | The composite lift: the chain of double lifts with the glued tensor of `Ψ` as data, followed by the restriction of forms from `X_m` to `Y_m`. |
| `liftKernel` | ThetaLift.UpperRow.ColumnLiftData:206 | The theta kernel of lift j + 1, for a character ϑ of U(1)(𝔸) of weight 0 with given tame part (`New.Data.TameChar`). |
| `restrictToY` | ThetaLift.UpperRow.ColumnLiftData:151 | The restriction of algebraic forms from X_m to Y_m: restrict to points diag(h,1), apply the branching matrix, and multiply by ∏_τ τ(π̄)^{−n_τ}, τ read as its embedding in the CM type. |
| `restrictToYOfEq` | ThetaLift.UpperRow.ColumnLiftData:312 | The restriction map `restrictToY` on forms on `X_l`, for a number `l` equal to `m`. |
| `restrictedChain` | ThetaLift.UpperRow.ColumnLiftData:239 | The combination `Ψ` of the chains of `m` lifts whose data are translates of the integral vacuum, followed by the restriction to `Y_m`. |
| `restrictToFormY` | ThetaLift.UpperRow.FinalRestriction:30 | The restriction from the forms `D.FormX M` on `X_m` to the forms `D.FormY M` of the lower chain on `Y_m`: it is `D.restrictToY`, read in automorphic forms. |
| `topRestrictionCoefficient` | ThetaLift.UpperRow.FinalRestriction:37 | The coefficient of the top restriction period, including the normalization of the Weyl inner product and the branching power of the CM generator. |
| `liftAtN` | ThetaLift.UpperRow.LiftsAtLevelPrime:72 | The lift from `X_j` to `X_{j+1}` by `v` with the function `Ψ` at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, as a linear map in `Ψ`. |
| `schrodingerOpAtN` | ThetaLift.UpperRow.LiftsAtLevelPrime:60 | Put a function `Ψ` of matrices at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, on a finite datum. |
| `localSourceModule` | UpperBound.Divisibility.LocalDivisibility:86 | At an exceptional prime below `x₁`, the local source module is `Y ^ m M + p ^ j_p M`. |
| `allowedLoss` | UpperBound.Divisibility.PrimeLossTotals:95 | The allowed loss is the indicated local cost at each kind of prime. |
| `exceptionalPrimeLoss` | UpperBound.Divisibility.PrimeLossTotals:90 | The diagram loss and the uniform allowance for the neighbor and colength losses. |
| `fullMarkLoss` | UpperBound.Divisibility.PrimeLossTotals:82 | The neighbor and colength losses for the full mark at a chosen embedding over `p`. |
| `projectedPoincareAt` | UpperBound.ProjectedPoincare:34 | Apply the Poincaré map at the real point `g₀` with the coefficient `t₀` to a ramified source form divided by `scale`. |
| `scaledInclusion` | UpperBound.ProjectedPoincare:27 | The inclusion of the ramified source forms, multiplied by the inverse of `scale`. |
| `IsSeesawScale` | UpperBound.Seesaw.SeesawIdentity:274 | A unit `scale` normalizes the seesaw identity for the source coefficient `t` and point `g` when it gives the identity with a chain datum for every tame character. |
| `unfoldStage` | UpperBound.Seesaw.UnfoldingStageEvaluation:87 | The function `𝒲_{k+1}` on `U(Y_{k+1})` that the first `k + 1` unfolding steps leave. |
| `unfoldStageOn` | UpperBound.Seesaw.UnfoldingStageEvaluation:80 | The function on `R_k` that enters step `k + 1` of the unfolding: `𝒲_φ` for `k = 0`, and `γ ↦ 𝒲_k (γ g_k)` with `g_k = (ξ k, y k)` for `k > 0`. |
| `jetMapConjugateExponent` | UpperBound.Size.ChainSize:32 | The norm exponent for one translate, from the vacuum bound, the number of jet variables, and the Schur growth exponent of the rows. |
| `longRowMainLength` | YoungDiagram.Sizes.RowSize:44 | The main length of the long row. |
| `rowSizeSum` | YoungDiagram.Sizes.RowSize:103 | The sum of `s_∞ = D.jetSize` over the lengths of the first `n_j = D.n j` rows, at all infinite places `τ`, of the Young diagrams of the weight of the lift from `X_j` to `X_{j+1}`. |
| `columnsY` | YoungDiagram.Weights.WeightColumns:59 | The number of columns of height `h` at `τ` of the weight on `Y_m`, for `h < n_m - 1` (see `weightY_eq`): the kept columns of height `h`, and the columns of height `h + 1` of the weight on `X_m` that are not kept. |

### 2. 図形に依存する宣言（推移的）：287（New 287、New 全体 2850 の 10%）

| フォルダ（New） | 図形に依存 | フォルダの宣言 | 割合 |
|---|---:|---:|---:|
| `ThetaLift.UpperRow` | 59 | 131 | 45% |
| `AutomorphicForm.SourceForms` | 47 | 81 | 58% |
| `UpperBound.Divisibility` | 28 | 76 | 37% |
| `YoungDiagram.Weights` | 21 | 67 | 31% |
| `YoungDiagram.Sizes` | 20 | 33 | 61% |
| `ThetaLift.LowerRow` | 15 | 50 | 30% |
| `UpperBound.Seesaw` | 14 | 44 | 32% |
| `BesselPoincare.LevelAndVolume` | 12 | 15 | 80% |
| `BesselPoincare.LocalBesselSystems` | 10 | 15 | 67% |
| `BesselPoincare.Map` | 8 | 8 | 100% |
| `MainInequality.Application` | 6 | 10 | 60% |
| `Main` | 5 | 5 | 100% |
| `LowerBound.ChainDeterminants` | 5 | 93 | 5% |
| `UpperBound.ProjectedPoincare` | 5 | 5 | 100% |
| `LowerBound.AuxiliaryFormSpanning` | 4 | 7 | 57% |
| `OneSidedBound` | 4 | 9 | 44% |
| `LowerBound.AuxiliaryForms` | 4 | 179 | 2% |
| `UpperBound.Size` | 3 | 3 | 100% |
| `UpperBound.GainExponentBounds` | 2 | 2 | 100% |
| `AutomorphicForm.Spaces` | 2 | 31 | 6% |
| `LowerBound.TheoremC` | 2 | 5 | 40% |
| `AutomorphicForm.PoincareMap` | 2 | 2 | 100% |
| `MainInequality.MainInequality` | 1 | 1 | 100% |
| `UpperBound.ProjectedPoincareIndex` | 1 | 1 | 100% |
| `BesselPoincare.AmplitudeBlocks` | 1 | 1 | 100% |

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
| 合成持ち上げの大きさ | `ThetaLift.ChainConjugateNormBound.weylNormSq_le_exp` | — | — | 0 |
| A(a) | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | ○ | ○ | 15 |
| A(b) | `ProductFormula.coordinateMinorNorm_le_of_colengthNorm` | — | — | 0 |
| B | `MatrixAlgebra.exists_few_translates_finrank_map_ge` | — | — | 0 |
| 下界 C | `mul_totalRemainder_le_of_short_target_family` | ○ | ○ | 16 |
| 主不等式 | `star_inequality` | ○ | ○ | 16 |

### 4. 一般論 `AutomorphicTheory.AutomorphicForm.GLn.SchurModule` を直接使う New の宣言：28

| フォルダ | 数 |
|---|---:|
| `LowerBound.ComparisonOperators` | 6 |
| `AutomorphicForm.SourceForms` | 6 |
| `LowerBound.AuxiliaryForms` | 5 |
| `ThetaLift.PairLifts` | 3 |
| `LowerBound.CarrierForms` | 2 |
| `AutomorphicForm.FormSpaces` | 2 |
| `ThetaLift.LowerRow` | 1 |
| `LowerBound.HeckeValues` | 1 |
| `UpperBound.Divisibility` | 1 |
| `ThetaLift.UpperRow` | 1 |

よく使われる一般論のモジュール（New からの直接の使用の延べ数）：`WeightRepresentation`（28）、`SchurNorm`（6）

