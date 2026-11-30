## grh-snapshot：ヤング図形の位置

図形そのもの：`columnCount`（New.Foundation.Objects.Weights:52）。The number of columns of height `h` at the place `τ` of the weight on the definite space `X_j` of rank `n_j = k + j (t + 1)`, for `h < n_j` (see `weightX_eq`); here `k = D.k` and `t = D.t`.

一般論：Lib のフォルダ `Lib.GLn.SchurModule`（宣言 344、モジュール 10）。

### 1. 図形を直接使う宣言：239（主張・型に出る 200、中身だけ 39）

| フォルダ | 主張・型に出る | 中身だけ |
|---|---:|---:|
| `UpperBound.Divisibility` | 74 | 15 |
| `UpperBound.Objects` | 30 | 3 |
| `UpperBound.Size` | 25 | 4 |
| `UpperBound.Seesaw` | 27 | 1 |
| `Foundation.Objects` | 15 | 3 |
| `Reduction.ShortAndEnough` | 16 | 1 |
| `Spanning.Unfolding` | 6 | 7 |
| `Spanning.SecondMoment` | 3 | 3 |
| `Spanning.Bessel` | 4 | 1 |
| `Reduction.MainInequality` | 0 | 1 |

図形を中身に使う定義（55）：

| 定義 | 場所 | docstring の最初の文 |
|---|---:|---:|
| `columnsY` | Foundation.Objects.Weights:83 | The number of columns of height `h` at `τ` of the weight on `Y_m`, for `h < n_m - 1` (see `weightY_eq`): the kept columns of height `h`, and the columns of height `h + 1` of the weight on `X_m` that are not kept. |
| `integralRamified` | Reduction.ShortAndEnough:210 | The ramified source forms that are integral at every `ι`, where `ι` runs over the pairs of a prime `l` and an `l`-adic place of `ℂ` (`PrimePadicIso`). |
| `localRamifiedSourceModule` | Reduction.ShortAndEnough:68 | Integral ramified forms in the local source module. |
| `normalizedPoincare` | Reduction.ShortAndEnough:205 | The map `φ ↦ c_B y`, with `y = #Ḡ · e₀ s c_ss⁻¹ 𝒫 φ`. |
| `projectedPoincare` | Reduction.ShortAndEnough:199 | The map `φ ↦ y = #Ḡ · e₀ s z`, with `z = c_ss⁻¹ 𝒫 φ`, from the source to the target. |
| `scaledInclusion` | Reduction.ShortAndEnough:194 | The inclusion of the ramified source forms, times the number `c_ss⁻¹` of the seesaw identity. |
| `seesawConst` | Reduction.ShortAndEnough:190 | A non-zero constant `c_ss` for which the seesaw identity `New.Data.seesaw_identity` holds with the linear form `D.besselForm` and the archimedean point `D.besselPoint`. |
| `filling` | Spanning.Bessel.FillingData:518 | The filling data `New.Filling` attached to the admissible data D. |
| `goodPoincare` | Spanning.SecondMoment.SpanningTheorem:127 | The map `#Ḡ · e₀ s P` from all source forms to the target forms. |
| `scaledPoincare` | Spanning.SecondMoment.SpanningTheorem:161 | The Poincaré map times `D.poincareScale`, in the coordinates `D.sourceFormCoords` of the source forms, whose standard inner product serves as the inner product of the source. |
| `sourceFormCoords` | Spanning.Unfolding.FillingAdmissible:110 | The isomorphism that applies the central translation by `D.latticeScale 0` to a source form on X₀ and takes its values at the class representatives, in the coordinates of the Bessel systems. |
| `besselForm` | Spanning.Unfolding.SeriesPeriod:767 | A chosen linear form for which, at the point `D.besselPoint`, the Bessel period is represented by the Poincaré series. |
| `besselPoint` | Spanning.Unfolding.SeriesPeriod:762 | A chosen real point `g` at which, for a suitable linear form `t`, the form `D.poincareAt g t φ` that represents the Bessel period of every source form `φ` is the Poincaré series of the Bessel function. |
| `poincare` | Spanning.Unfolding.SeriesPeriod:772 | The Poincaré map at the chosen point `besselPoint` and linear form `besselForm`: it sends a source form to the form on `Y₀` that represents its Bessel period, which for this choice is the Poincaré series of the Bessel function. |
| `sumDegreeOf` | UpperBound.Divisibility.ColengthAtLevel:44 | The degree in the variable `a`, summed over all pairs of a class and a basis vector of the values of source forms. |
| `Columns.columnIntegralSchur` | UpperBound.Divisibility.HeckeEdges:681 | The integral Schur matrix on the chosen places is the untwisted Weyl representation of their integral matrices. |
| `Columns.columnWeylEquiv` | UpperBound.Divisibility.HeckeEdges:626 | Split the Weyl indices into monomials at the places numbered by `t` and Weyl indices at the remaining places. |
| `Columns.schurMonomialEquiv` | UpperBound.Divisibility.HeckeEdges:607 | The one-row weight at `τ` identifies its Weyl indices with degree-`b` monomials in the numbering `q`. |
| `Columns.sourceFormOfValues` | UpperBound.Divisibility.HeckeEdges:739 | The source form with given values in `embValRing`, the `p`-integral complex numbers, at the representatives `ρ x` of the classes. |
| `divisibilityBound` | UpperBound.Divisibility.JetExponent:55 | The divisibility bound at `p` of stage `j`, for a set `ev` of places. |
| `lowBoxes` | UpperBound.Divisibility.JetExponent:50 | The number of boxes in the columns counted by `New.Data.lowColumns` j τ: the sum of h·`columnCount τ h` over h < n_{j+1}, h ≠ 1. |
| `lowColumns` | UpperBound.Divisibility.JetExponent:45 | The number of columns at τ of height below n_{j+1} and different from 1: the sum of `columnCount τ h` over h < n_{j+1}, h ≠ 1. |
| `localSourceExponent` | UpperBound.Divisibility.LocalDivisibility:402 | Exponent in the local source module bound. |
| `localSourceModule` | UpperBound.Divisibility.LocalDivisibility:409 | The local source module, using the full mark at exceptional primes and the Up operator at the level. |
| `IsMarked.scaledHeckeOperator` | UpperBound.Divisibility.MarkedPrimes:531 | The operator `p ^ A_𝔩 • T_{𝔩,𝔯}` on `D.SourceForm`, as an endomorphism over `embValRing`; here `T_{𝔩,𝔯}` is the Hecke operator at the marked prime `𝔩` of index `𝔯 = D.ceilLogLifts p`, which preserves `D.SourceForm`. |
| `integralSourceForms` | UpperBound.Divisibility.MarkedPrimes:78 | The module of integral source forms: the elements of `D.SourceForm` of gauge at most `1`. |
| `formRepAtN` | UpperBound.Divisibility.SetupAtLevel:89 | Forms on `X_j` as a representation of `GL` at `Σ_N`, in a basis of `L_j`. |
| `upIntegralForms` | UpperBound.Divisibility.SetupAtLevel:329 | The module `𝒜'` of the forms `φ` on `X_0` such that `Up ^ (ϱ + 1) φ` is a source form with values integral for `L_0`, over the ring `embValRing` of complex numbers that `ιₚ` sends to `N`-adic integers. |
| `liftAtN` | UpperBound.Divisibility.ValuationAtLevel:314 | The lift from `X_j` to `X_{j+1}` by `v` with the function `Ψ` at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, as a linear map in `Ψ`. |
| `schrodingerOpAtN` | UpperBound.Divisibility.ValuationAtLevel:303 | Put a function `Ψ` of matrices at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, on a finite datum. |
| `liftTargetRep` | UpperBound.Divisibility.ValuationAtNonSplitPrimes:878 | The action `b ↦ ω (1, b)` of the finite unitary group of `X_{j+1}` on the data of the lift from `X_j` to `X_{j+1}`. |
| `ChainTensor.IsInvariant` | UpperBound.Objects.Columns:965 | A tensor is jointly invariant if the levels of `X_0, …, X_{m-1}` fix it under the Weil actions for `ϑ`, with the identity on `X_m`. |
| `FormX` | UpperBound.Objects.Columns:798 | The space of smooth algebraic forms on X_j of weight (`D.columnCount`, `D.lastEntry j`): column numbers and determinant exponents. |
| `SourceForm` | UpperBound.Objects.Columns:794 | The space of source forms: algebraic forms on X_0 of weight (`D.columnCount`, `D.lastEntry 0`) (column numbers, determinant exponents) fixed by the level `New.Data.levelX` of stage 0. |
| `branching` | UpperBound.Objects.Columns:779 | A fixed branching map `br` from the Weyl module of `μ(X_m)` to that of `μ(Y_m)`. |
| `chainCombination` | UpperBound.Objects.Columns:909 | The linear map ∑_x Ψ(x)·C_x from algebraic forms of stage 0 to stage j, where C_x is the chain (`New.chain`) of j theta lifts with data Φ x. |
| `chainOfTensor` | UpperBound.Objects.Columns:1020 | The chain of double lifts of a form on `X_0`, as a linear function of the tensor of data. |
| `compositeLift` | UpperBound.Objects.Columns:1025 | The composite lift: the chain of double lifts with the glued tensor of `Ψ` as data, followed by the restriction of forms from `X_m` to `Y_m`. |
| `liftKernel` | UpperBound.Objects.Columns:878 | The theta kernel of lift j + 1, for a character ϑ of U(1)(𝔸) of weight 0 with given tame part (`New.Data.TameChar`). |
| `restrictToY` | UpperBound.Objects.Columns:813 | The restriction of algebraic forms from X_m to Y_m: restrict to points diag(h,1), apply the branching matrix, and multiply by ∏_τ τ(π̄)^{−n_τ}, τ read as its embedding in the CM type. |
| `restrictToYOfEq` | UpperBound.Objects.Columns:1008 | The restriction map `restrictToY` on forms on `X_l`, for a number `l` equal to `m`. |
| `restrictedChain` | UpperBound.Objects.Columns:915 | The combination `Ψ` of the chains of `m` lifts whose data are translates of the integral vacuum, followed by the restriction to `Y_m`. |
| `besselPeriod` | UpperBound.Objects.PoincareMap:156 | The Bessel period `∫_{[R₀]} 𝒲_φ (r) conj (y (r g)) dr`, linear in the source form `φ` and conjugate linear in the form `y` on `Y₀`. |
| `poincareAt` | UpperBound.Objects.PoincareMap:188 | The Poincaré map `𝒫 : 𝒜(X₀) → 𝒜(Y₀)` for an archimedean point `g` of `G₀` and a linear form `t`: the form `𝒫 φ` represents the Bessel period of `φ`. |
| `restrictToFormY` | UpperBound.Seesaw.SeesawIdentity:68 | The restriction from the forms `D.FormX M` on `X_m` to the forms `D.FormY M` of the lower chain on `Y_m`: it is `D.restrictToY`, read in automorphic forms. |
| `topRestrictionCoefficient` | UpperBound.Seesaw.SeesawIdentity:86 | The coefficient of the top restriction period, including the normalization of the Weyl inner product and the branching power of the CM generator. |
| `unfoldedPeriod` | UpperBound.Seesaw.SeesawIdentity:293 | The integral `Ξ_{k+1}` of the product `𝒲_{k+1} z` over `R_{k+1}(F) \ G_{k+1}(𝔸)`, where `𝒲_{k+1} = unfoldStage ϑ t φ ξ y k hk Y` is the function on `G_{k+1}` left by the first `k + 1` steps of unfolding for the source form `φ`, the linear f |
| `unfoldStage` | UpperBound.Seesaw.UnfoldingStages:653 | The function `𝒲_{k+1}` on `U(Y_{k+1})` that the first `k + 1` unfolding steps leave. |
| `unfoldStageOn` | UpperBound.Seesaw.UnfoldingStages:644 | The function on `R_k` that enters step `k + 1` of the unfolding: `𝒲_φ` for `k = 0`, and `γ ↦ 𝒲_k (γ g_k)` with `g_k = (ξ k, y k)` for `k > 0`. |
| `rowSizeSum` | UpperBound.Size.ArchimedeanSize:208 | The sum of `s_∞ = D.jetSize` over the lengths of the first `n_j = D.n j` rows, at all infinite places `τ`, of the Young diagrams of the weight of the lift from `X_j` to `X_{j+1}`. |
| `rowMainLength` | UpperBound.Size.Estimates:177 | The main length of row `i` of a lift diagram at the place `τ`: the number `D.columnCount τ 1` of columns of height `1` for the first row (`i = 0`), the weight `κ(τ) = D.weight τ` for the next `k - 1` rows, and `0` for the others. |
| `centralRep` | UpperBound.Size.ShortColumns:743 | The representation of the norm-one finite adeles U(1)(𝔸_f) on source forms, by right translation by scalar matrices. |
| `ramifiedSourceForms` | UpperBound.Size.ShortColumns:777 | The ramified source forms: those for which, at each `w ∣ π`, the translates by the powers `z_w ^ i`, `0 ≤ i < N - 1`, of the chosen scaling `z_w = D.scalingGenerator w` have sum `0`. |
| `ramifyingOp` | UpperBound.Size.ShortColumns:785 | The product over `w ∈ s` of the operators `1 - z_w` on source forms, where `z_w = D.scalingGenerator w` acts through `D.centralRep`. |
| `scalingPrimitive` | UpperBound.Size.ShortColumns:801 | Cyclic primitive of a form at the chosen scaling generator. |

### 2. 図形に依存する宣言（推移的）：362（New 362、New 全体 10964 の 3%）

| フォルダ（New） | 図形に依存 | フォルダの宣言 | 割合 |
|---|---:|---:|---:|
| `UpperBound.Divisibility` | 106 | 314 | 34% |
| `UpperBound.Objects` | 45 | 207 | 22% |
| `Spanning.Unfolding` | 35 | 930 | 4% |
| `UpperBound.Size` | 33 | 109 | 30% |
| `UpperBound.Seesaw` | 29 | 518 | 6% |
| `Spanning.SecondMoment` | 20 | 63 | 32% |
| `Reduction.ShortAndEnough` | 18 | 30 | 60% |
| `Foundation.Objects` | 18 | 433 | 4% |
| `Determinant.Chain` | 13 | 226 | 6% |
| `Determinant.Twist` | 13 | 51 | 25% |
| `Determinant.AuxiliaryForms` | 8 | 488 | 2% |
| `OneLift.LiftVolumeHeight` | 6 | 39 | 15% |
| `Spanning.Bessel` | 6 | 425 | 1% |
| `Main` | 5 | 5 | 100% |
| `Reduction.OneSidedBound` | 4 | 9 | 44% |
| `OneLift.ComparisonOperator` | 2 | 413 | 0% |
| `Reduction.MainInequality` | 1 | 1 | 100% |

### 3. 証明の主な部品は図形と一般論に依存するか

| 部品 | 宣言 | 図形に依存 | 一般論に依存 | 一般論の宣言の数（閉包の中） |
|---|---:|---:|---:|---:|
| ⓪ 正規形（多変数） | `exists_hasNormalForm` | — | ○ | 4 |
| ① 大きさ | `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` | — | ○ | 152 |
| ② 大きさ＝L 値 | `CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize` | — | ○ | 238 |
| ③ 標準データの jet | `norm_jet_minorProd_jetSeries_le` | — | ○ | 12 |
| ③ の勘定 | `norm_jet_minorProd_le_of_hasNormalForm` | — | ○ | 12 |
| ③′ 持ち上げ一本 | `mem_raises_predictedDivisibility` | — | ○ | 105 |
| ④ 鋭さ | `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff` | — | ○ | 4 |
| 定理「衝突だけが失う」 | `le_divisibilityBound` | ○ | — | 0 |
| 合成持ち上げの整除性 | `localSourceModule_spec` | ○ | ○ | 258 |
| 合成持ち上げの大きさ | `weylNormSq_compositeLift_le` | ○ | ○ | 240 |
| A(a) | `span_short_integralRamified_eq_top` | ○ | ○ | 281 |
| A(b) | `indexLe_normalizedPoincare` | ○ | ○ | 282 |
| B | `enough_forms` | ○ | ○ | 269 |
| 下界 C | `integral_forms_long` | ○ | ○ | 317 |
| 主不等式 | `star_inequality` | ○ | ○ | 326 |

### 4. 一般論 `Lib.GLn.SchurModule` を直接使う New の宣言：835

| フォルダ | 数 |
|---|---:|
| `UpperBound.ElementaryDivisors` | 135 |
| `OneLift.ComparisonOperator` | 96 |
| `UpperBound.Divisibility` | 70 |
| `Determinant.AuxiliaryForms` | 61 |
| `OneLift.HeckeValues` | 58 |
| `Congruences.FirstOrder` | 51 |
| `UpperBound.Objects` | 38 |
| `UpperBound.Size` | 37 |
| `Foundation.Objects` | 37 |
| `Congruences.GaloisRepresentations` | 31 |
| `Determinant.Norms` | 30 |
| `UpperBound.Seesaw` | 28 |
| `Spanning.Unfolding` | 23 |
| `OneLift.FalseLifts` | 21 |
| `Reduction.ShortAndEnough` | 17 |
| `UpperBound.Kernels` | 16 |
| `Derivatives.Divisibility` | 15 |
| `OneLift.LiftVolumeHeight` | 15 |
| `OneLift.TestedForms` | 14 |
| `Spanning.Bessel` | 11 |

よく使われる一般論のモジュール（New からの直接の使用の延べ数）：`Basic`（1799）、`SchurOrthogonality`（204）、`SchurMatrix`（123）、`GramMatrix`（113）、`WeylKernel`（48）、`SchurNorm`（19）、`TensorModel`（17）、`Polarisation`（4）

