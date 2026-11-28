## grh：ヤング図形の位置

図形そのもの：`columnCount`（New.UpperBound.Objects.Weights:48）。The number of columns of height `h` at the place `τ` of the weight on the definite space `X_j` of rank `n_j = k + j (t + 1)`, for `h < n_j` (see `weightX_eq`); here `k = D.k` and `t = D.t`.

一般論：Lib のフォルダ `Lib.GLn.SchurModule`（宣言 335、モジュール 10）。

### 1. 図形を直接使う宣言：243（主張・型に出る 200、中身だけ 43）

| フォルダ | 主張・型に出る | 中身だけ |
|---|---:|---:|
| `UpperBound.Divisibility` | 71 | 14 |
| `UpperBound.Objects` | 49 | 6 |
| `UpperBound.Size` | 24 | 4 |
| `UpperBound.Seesaw` | 27 | 1 |
| `Reduction.ShortAndEnough` | 16 | 5 |
| `Spanning.Unfolding` | 6 | 8 |
| `Spanning.SecondMoment` | 3 | 3 |
| `Spanning.Bessel` | 4 | 1 |
| `Reduction.MainInequality` | 0 | 1 |

図形を中身に使う定義（48）：

| 定義 | 場所 | docstring の最初の文 |
|---|---:|---:|
| `divisibilityError` | Reduction.ShortAndEnough:39 | A choice of the numbers `err_l` in the theorem on the divisibility of the composite lift, `New.Data.exists_err_gaugeLe_compositeLift`. |
| `integralRamified` | Reduction.ShortAndEnough:206 | The ramified source forms that are integral at every `ι`, where `ι` runs over the pairs of a prime `l` and an `l`-adic place of `ℂ` (`PrimePadicIso`). |
| `normalizedPoincare` | Reduction.ShortAndEnough:183 | The map `φ ↦ c_B y`, with `y = #Ḡ · e₀ s c_ss⁻¹ 𝒫 φ`. |
| `projectedPoincare` | Reduction.ShortAndEnough:177 | The map `φ ↦ y = #Ḡ · e₀ s z`, with `z = c_ss⁻¹ 𝒫 φ`, from the source to the target. |
| `scaledInclusion` | Reduction.ShortAndEnough:172 | The inclusion of the ramified source forms, times the number `c_ss⁻¹` of the seesaw identity. |
| `seesawConst` | Reduction.ShortAndEnough:168 | A non-zero constant `c_ss` for which the seesaw identity `New.Data.seesaw_identity` holds with the linear form `D.besselForm` and the archimedean point `D.besselPoint`. |
| `filling` | Spanning.Bessel.FillingData:457 | The filling data `New.Filling` attached to the admissible data D. |
| `goodPoincare` | Spanning.SecondMoment.SpanningTheorem:117 | The map `#Ḡ · e₀ s P` from all source forms to the target forms. |
| `scaledPoincare` | Spanning.SecondMoment.SpanningTheorem:151 | The Poincaré map times `D.poincareScale`, in the coordinates `D.sourceFormCoords` of the source forms, whose standard inner product serves as the inner product of the source. |
| `sourceFormCoords` | Spanning.Unfolding.FillingAdmissible:123 | The isomorphism that applies the central translation by `D.latticeScale 0` to a source form on X₀ and takes its values at the class representatives, in the coordinates of the Bessel systems. |
| `besselForm` | Spanning.Unfolding.SeriesPeriod:735 | A chosen linear form for which, at the point `D.besselPoint`, the Bessel period is represented by the Poincaré series. |
| `besselPoint` | Spanning.Unfolding.SeriesPeriod:730 | A chosen real point `g` at which, for a suitable linear form `t`, the form `D.poincareAt g t φ` that represents the Bessel period of every source form `φ` is the Poincaré series of the Bessel function. |
| `poincare` | Spanning.Unfolding.SeriesPeriod:740 | The Poincaré map at the chosen point `besselPoint` and linear form `besselForm`: it sends a source form to the form on `Y₀` that represents its Bessel period, which for this choice is the Poincaré series of the Bessel function. |
| `sumDegreeOf` | UpperBound.Divisibility.ColengthAtLevel:75 | The degree in the variable `a`, summed over all pairs of a class and a basis vector of the values of source forms. |
| `Columns.sourceFormOfValues` | UpperBound.Divisibility.HeckeEdges:705 | The source form with given values in `embValRing`, the `p`-integral complex numbers, at the representatives `ρ x` of the classes. |
| `divisibilityBound` | UpperBound.Divisibility.JetExponent:51 | The divisibility bound at `p` of stage `j`, for a set `ev` of places. |
| `lowBoxes` | UpperBound.Divisibility.JetExponent:46 | The number of boxes in the columns counted by `New.Data.lowColumns` j τ: the sum of h·`columnCount τ h` over h < n_{j+1}, h ≠ 1. |
| `lowColumns` | UpperBound.Divisibility.JetExponent:41 | The number of columns at τ of height below n_{j+1} and different from 1: the sum of `columnCount τ h` over h < n_{j+1}, h ≠ 1. |
| `IsMarked.scaledHeckeOperator` | UpperBound.Divisibility.MarkedPrimes:469 | The operator `p ^ A_𝔩 • T_{𝔩,𝔯}` on `D.SourceForm`, as an endomorphism over `embValRing`; here `T_{𝔩,𝔯}` is the Hecke operator at the marked prime `𝔩` of index `𝔯 = D.ceilLogLifts p`, which preserves `D.SourceForm`. |
| `integralSourceForms` | UpperBound.Divisibility.MarkedPrimes:73 | The module of integral source forms: the elements of `D.SourceForm` of gauge at most `1`. |
| `formRepAtN` | UpperBound.Divisibility.SetupAtLevel:85 | Forms on `X_j` as a representation of `GL` at `Σ_N`, in a basis of `L_j`. |
| `upIntegralForms` | UpperBound.Divisibility.SetupAtLevel:321 | The module `𝒜'` of the forms `φ` on `X_0` such that `Up ^ (ϱ + 1) φ` is a source form with values integral for `L_0`, over the ring `embValRing` of complex numbers that `ιₚ` sends to `N`-adic integers. |
| `liftAtN` | UpperBound.Divisibility.ValuationAtLevel:271 | The lift from `X_j` to `X_{j+1}` by `v` with the function `Ψ` at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, as a linear map in `Ψ`. |
| `schrodingerOpAtN` | UpperBound.Divisibility.ValuationAtLevel:260 | Put a function `Ψ` of matrices at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, on a finite datum. |
| `liftTargetRep` | UpperBound.Divisibility.ValuationAtNonSplitPrimes:801 | The action `b ↦ ω (1, b)` of the finite unitary group of `X_{j+1}` on the data of the lift from `X_j` to `X_{j+1}`. |
| `ChainTensor.IsInvariant` | UpperBound.Objects.Columns:930 | A tensor is jointly invariant if the levels of `X_0, …, X_{m-1}` fix it under the Weil actions for `ϑ`, with the identity on `X_m`. |
| `FormX` | UpperBound.Objects.Columns:762 | The space of smooth algebraic forms on X_j of weight (`D.columnCount`, `D.lastEntry j`): column numbers and determinant exponents. |
| `SourceForm` | UpperBound.Objects.Columns:758 | The space of source forms: algebraic forms on X_0 of weight (`D.columnCount`, `D.lastEntry 0`) (column numbers, determinant exponents) fixed by the level `New.Data.levelX` of stage 0. |
| `branching` | UpperBound.Objects.Columns:743 | A fixed branching map `br` from the Weyl module of `μ(X_m)` to that of `μ(Y_m)`. |
| `chainCombination` | UpperBound.Objects.Columns:874 | The linear map ∑_x Ψ(x)·C_x from algebraic forms of stage 0 to stage j, where C_x is the chain (`New.chain`) of j theta lifts with data Φ x. |
| `chainOfTensor` | UpperBound.Objects.Columns:985 | The chain of double lifts of a form on `X_0`, as a linear function of the tensor of data. |
| `compositeLift` | UpperBound.Objects.Columns:990 | The composite lift: the chain of double lifts with the glued tensor of `Ψ` as data, followed by the restriction of forms from `X_m` to `Y_m`. |
| `liftKernel` | UpperBound.Objects.Columns:842 | The theta kernel of lift j + 1, for a character ϑ of U(1)(𝔸) of weight 0 with given tame part (`New.Data.TameChar`). |
| `restrictToY` | UpperBound.Objects.Columns:777 | The restriction of algebraic forms from X_m to Y_m: restrict to points diag(h,1), apply the branching matrix, and multiply by ∏_τ τ(π̄)^{−n_τ}, τ read as its embedding in the CM type. |
| `restrictToYOfEq` | UpperBound.Objects.Columns:973 | The restriction map `restrictToY` on forms on `X_l`, for a number `l` equal to `m`. |
| `restrictedChain` | UpperBound.Objects.Columns:880 | The combination `Ψ` of the chains of `m` lifts whose data are translates of the integral vacuum, followed by the restriction to `Y_m`. |
| `besselPeriod` | UpperBound.Objects.PoincareMap:152 | The Bessel period `∫_{[R₀]} 𝒲_φ (r) conj (y (r g)) dr`, linear in the source form `φ` and conjugate linear in the form `y` on `Y₀`. |
| `poincareAt` | UpperBound.Objects.PoincareMap:184 | The Poincaré map `𝒫 : 𝒜(X₀) → 𝒜(Y₀)` for an archimedean point `g` of `G₀` and a linear form `t`: the form `𝒫 φ` represents the Bessel period of `φ`. |
| `columnsY` | UpperBound.Objects.Weights:79 | The number of columns of height `h` at `τ` of the weight on `Y_m`, for `h < n_m - 1` (see `weightY_eq`): the kept columns of height `h`, and the columns of height `h + 1` of the weight on `X_m` that are not kept. |
| `restrictToFormY` | UpperBound.Seesaw.SeesawIdentity:64 | The restriction from the forms `D.FormX M` on `X_m` to the forms `D.FormY M` of the lower chain on `Y_m`: it is `D.restrictToY`, read in automorphic forms. |
| `unfoldedPeriod` | UpperBound.Seesaw.SeesawIdentity:267 | The integral `Ξ_{k+1}` of the product `𝒲_{k+1} z` over `R_{k+1}(F) \ G_{k+1}(𝔸)`, where `𝒲_{k+1} = unfoldStage ϑ t φ ξ y k hk Y` is the function on `G_{k+1}` left by the first `k + 1` steps of unfolding for the source form `φ`, the linear f |
| `unfoldStage` | UpperBound.Seesaw.UnfoldingStages:617 | The function `𝒲_{k+1}` on `U(Y_{k+1})` that the first `k + 1` unfolding steps leave. |
| `unfoldStageOn` | UpperBound.Seesaw.UnfoldingStages:608 | The function on `R_k` that enters step `k + 1` of the unfolding: `𝒲_φ` for `k = 0`, and `γ ↦ 𝒲_k (γ g_k)` with `g_k = (ξ k, y k)` for `k > 0`. |
| `rowSizeSum` | UpperBound.Size.ArchimedeanSize:204 | The sum of `s_∞ = D.jetSize` over the lengths of the first `n_j = D.n j` rows, at all infinite places `τ`, of the Young diagrams of the weight of the lift from `X_j` to `X_{j+1}`. |
| `rowMainLength` | UpperBound.Size.Estimates:173 | The main length of row `i` of a lift diagram at the place `τ`: the number `D.columnCount τ 1` of columns of height `1` for the first row (`i = 0`), the weight `κ(τ) = D.weight τ` for the next `k - 1` rows, and `0` for the others. |
| `centralRep` | UpperBound.Size.ShortColumns:705 | The representation of the norm-one finite adeles U(1)(𝔸_f) on source forms, by right translation by scalar matrices. |
| `ramifiedSourceForms` | UpperBound.Size.ShortColumns:739 | The ramified source forms: those for which, at each `w ∣ π`, the translates by the powers `z_w ^ i`, `0 ≤ i < N - 1`, of the chosen scaling `z_w = D.scalingGenerator w` have sum `0`. |
| `ramifyingOp` | UpperBound.Size.ShortColumns:747 | The product over `w ∈ s` of the operators `1 - z_w` on source forms, where `z_w = D.scalingGenerator w` acts through `D.centralRep`. |

### 2. 図形に依存する宣言（推移的）：365（New 365、New 全体 10305 の 4%）

| フォルダ（New） | 図形に依存 | フォルダの宣言 | 割合 |
|---|---:|---:|---:|
| `UpperBound.Divisibility` | 99 | 282 | 35% |
| `UpperBound.Objects` | 67 | 627 | 11% |
| `Spanning.Unfolding` | 37 | 919 | 4% |
| `UpperBound.Size` | 32 | 105 | 30% |
| `UpperBound.Seesaw` | 29 | 457 | 6% |
| `Reduction.ShortAndEnough` | 27 | 30 | 90% |
| `Spanning.SecondMoment` | 20 | 63 | 32% |
| `Determinant.Chain` | 10 | 199 | 5% |
| `Determinant.Twist` | 8 | 43 | 19% |
| `Determinant.AuxiliaryForms` | 8 | 447 | 2% |
| `Spanning.Bessel` | 6 | 395 | 2% |
| `OneLift.LiftVolumeHeight` | 6 | 34 | 18% |
| `Main` | 5 | 5 | 100% |
| `Reduction.IntegralTargetForms` | 5 | 7 | 71% |
| `Reduction.OneSidedBound` | 4 | 9 | 44% |
| `OneLift.ComparisonOperator` | 1 | 388 | 0% |
| `Reduction.MainInequality` | 1 | 1 | 100% |

### 3. 証明の主な部品は図形と一般論に依存するか

| 部品 | 宣言 | 図形に依存 | 一般論に依存 | 一般論の宣言の数（閉包の中） |
|---|---:|---:|---:|---:|
| ⓪ 正規形（多変数） | `exists_hasNormalForm` | — | ○ | 6 |
| ① 大きさ | `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` | — | ○ | 159 |
| ② 大きさ＝L 値 | `CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize` | — | ○ | 243 |
| ③ 標準データの jet | `norm_jet_minorProd_jetSeries_le` | — | ○ | 16 |
| ③ の勘定 | `norm_jet_minorProd_le_of_hasNormalForm` | — | ○ | 16 |
| ③′ 持ち上げ一本 | `mem_raises_predictedDivisibility` | — | ○ | 111 |
| ④ 鋭さ | `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff` | — | ○ | 6 |
| 定理「衝突だけが失う」 | `le_divisibilityBound` | ○ | ○ | 6 |
| 合成持ち上げの整除性 | `exists_err_gaugeLe_compositeLift` | ○ | ○ | 257 |
| 合成持ち上げの大きさ | `weylNormSq_compositeLift_le` | ○ | ○ | 244 |
| A(a) | `span_short_integralRamified_eq_top` | ○ | ○ | 288 |
| A(b) | `indexLe_normalizedPoincare` | ○ | ○ | 280 |
| B | `enough_forms` | ○ | ○ | 279 |
| 下界 C | `integral_forms_long` | ○ | ○ | 316 |
| 主不等式 | `star_inequality` | ○ | ○ | 320 |

### 4. 一般論 `Lib.GLn.SchurModule` を直接使う New の宣言：854

| フォルダ | 数 |
|---|---:|
| `UpperBound.ElementaryDivisors` | 141 |
| `OneLift.ComparisonOperator` | 101 |
| `UpperBound.Objects` | 79 |
| `UpperBound.Divisibility` | 69 |
| `Determinant.AuxiliaryForms` | 63 |
| `OneLift.HeckeValues` | 57 |
| `Congruences.FirstOrder` | 49 |
| `UpperBound.Size` | 39 |
| `Congruences.GaloisRepresentations` | 30 |
| `Determinant.Norms` | 29 |
| `UpperBound.Seesaw` | 28 |
| `Spanning.Unfolding` | 23 |
| `UpperBound.Kernels` | 23 |
| `OneLift.FalseLifts` | 21 |
| `Reduction.ShortAndEnough` | 21 |
| `Derivatives.Divisibility` | 16 |
| `OneLift.TestedForms` | 13 |
| `OneLift.LiftVolumeHeight` | 12 |
| `Derivatives.Vacuum` | 9 |
| `Spanning.SecondMoment` | 8 |

よく使われる一般論のモジュール（New からの直接の使用の延べ数）：`Basic`（2100）、`SchurOrthogonality`（209）、`SchurMatrix`（123）、`GramMatrix`（113）、`WeylKernel`（54）、`SchurNorm`（18）、`TensorModel`（14）、`Polarisation`（3）

