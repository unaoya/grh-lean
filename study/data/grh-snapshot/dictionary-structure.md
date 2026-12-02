## grh-snapshot：辞書 `Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` の部品

辞書（New.ThetaFunction.Vacuum.StandardDataProducts:573、64 行）の閉包：New の宣言 266、Lib の宣言 2759。

| 部品 | モジュール | 種類 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | 役割 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `exists_isVacuumExpansion` | ThetaFunction.Vacuum.StandardDataProducts | thm | 231 | 2200 | 2675 | 67 | 322 | `Lib.Weil.MixedModel`（170）、`Lib.Weil.Construction`（31）、`Lib.Adelic.HermitianIsometries`（28）、`Lib.Adelic.Unitary`（20） | 真空の展開（フーリエ反転で整な真空を一つのベクトル F の平行移動で書く） |
| `IsVacuumExpansion.coprime` | ThetaFunction.Vacuum.StandardDataProducts | thm | 161 | 1489 | 2353 | 1 | 0 |  |  |
| `IsVacuumExpansion.intVacuum_eq_sum` | ThetaFunction.Vacuum.StandardDataProducts | thm | 161 | 1489 | 2353 | 1 | 0 |  |  |
| `IsVacuumExpansion.isTightFrame` | ThetaFunction.Vacuum.StandardDataProducts | thm | 161 | 1489 | 2353 | 1 | 0 |  |  |
| `IsVacuumExpansion.jetSeries_eq_prod` | ThetaFunction.Vacuum.StandardDataProducts | thm | 161 | 1489 | 2353 | 1 | 0 |  |  |
| `IsVacuumExpansion.mem_finitePart` | ThetaFunction.Vacuum.StandardDataProducts | thm | 161 | 1489 | 2353 | 1 | 0 |  |  |
| `IsVacuumExpansion.nsmul_mem_stdLattice` | ThetaFunction.Vacuum.StandardDataProducts | thm | 161 | 1489 | 2353 | 1 | 0 |  |  |
| `standardData` | ThetaFunction.Vacuum.IntegralVacuum | def | 159 | 1465 | 2353 | 1 | 0 |  | Standard data at `p`: the span over the ring `embValRing` (the complex numbers that the `p`-adic place sends to integers) of the translates of the integral vacuum by the points that `δ` makes integral above `p`. |
| `intVacuum` | ThetaFunction.Vacuum.IntegralVacuum | def | 157 | 1451 | 2352 | 0 | 0 |  | The integral vacuum: the vacuum of a space of rank `n` times `vacuumScale ^ n`. |
| `mem_thetaMultiples_of_jetSeries_eq_prod` | ThetaFunction.Vacuum.StandardDataProducts | thm | 97 | 705 | 2131 | 4 | 71 | `Lib.CM.Integrality`（65）、`Lib.General.Algebra`（4）、`Lib.CM.Sigma`（2） | 平行移動したものが θ の積の倍数に入る（一つの曲線の整数性を当てる） |
| `thetaMultiples` | ThetaFunction.Vacuum.StandardDataProducts | def | 88 | 603 | 1884 | 0 | 0 |  | θ の積の倍数の加群（帰納法で使う） |
| `exists_rho_finiteImage_family_eq_and_mem_integralAfter` | ThetaFunction.Vacuum.StandardDataProducts | thm | 96 | 695 | 1348 | 8 | 6 | `Lib.Adelic.FiniteAdeles`（6） | A finite family of rational translates preserves the Weil vectors translated by the given finite adeles and preserves integrality after multiplication by `δ` at the places above `p`. |
| `mul_neg_sum_mul_conj_mem_cmCurve_lattice` | ThetaFunction.Vacuum.StandardDataProducts | thm | 97 | 683 | 1312 | 1 | 0 |  | 平行移動の点が曲線の格子の点になる |
| `finHeisenbergOp_rho_eq_smul` | ThetaFunction.Vacuum.StandardDataProducts | thm | 89 | 602 | 1316 | 0 | 0 |  | Let `V` be a hermitian space over `E = P.E s` with signs `ε`, and `F` a vector of its Weil model `𝒮 V`. |
| `heisenbergTranslationPhase` | ThetaFunction.Vacuum.StandardDataProducts | def | 88 | 591 | 1167 | 0 | 0 |  | The integral phase of the finite Heisenberg operator on a translate. |
| `finiteImage_resolutionVectors_mem` | ThetaFunction.Vacuum.StandardDataProducts | thm | 92 | 627 | 1162 | 1 | 0 |  | 恒等の分解のベクトルが整 |
| `rationalTranslationDenominator_spec` | ThetaFunction.Vacuum.StandardDataProducts | thm | 92 | 645 | 1160 | 4 | 0 |  | With a rational translate supplied, its denominator is the prime-to-`p` denominator of the finite image after scaling by `δ`. |
| `cmCurve` | Setting.CMConstants.CMCurve | def | 7 | 31 | 217 | 0 | 0 |  | The curve `𝓔 = ℂ / Ω₀ 𝓞_K`: a chosen CM lattice that is a complex multiple of `𝓞_K`. |
| `cmPeriod` | Setting.CMConstants.CMCurve | def | 7 | 31 | 217 | 0 | 0 |  | The period of `K`: a nonzero complex number `Ω₀`, fixed once, such that the lattice of `cmCurve` is `Ω₀ 𝓞_K`. |
| `CMLattice.thetaProd` | ThetaFunction.FormalGroup.Resolution | def | 1 | 9 | 178 | 0 | 0 |  | The product `∏ θ(μ_j z) ^ m j` of copies of the theta function `C.θ` along linear forms `μ_j`, as a power series with coefficients in `ℂ_p`. |
| `IsTightFrame.isResolution` | ThetaFunction.Vacuum.StandardDataProducts | thm | 5 | 39 | 97 | 1 | 0 |  | タイトなフレームから恒等の分解 |
| `finiteAdeleCoprimeDenominator` | ThetaFunction.FormalGroup.Resolution | def | 1 | 5 | 39 | 0 | 0 |  | Remove the entire `p`-part of a common denominator of a finite family of finite adeles. |
| `mem_integralAfter_of_nsmul_mem` | ThetaFunction.Vacuum.StandardDataProducts | thm | 13 | 60 | 18 | 0 | 0 |  | 整数性の条件の扱い |
| `integralAfter` | ThetaFunction.Vacuum.IntegralVacuum | def | 11 | 42 | 8 | 0 | 0 |  | The additive subgroup of vectors `x` of finite adeles that are integral after multiplication by `δ`: all coordinates of `δ x` are integral at the places of `E` in `S`. |
| `areaScale` | ThetaFunction.Vacuum.TightFrames | def | 7 | 29 | 3 | 0 | 0 |  | The number `√(2π / √d)`, as a unit of `ℂ`. |
| `E` | Setting.FieldTower | def | 7 | 30 | 1 | 0 | 0 |  | The field E = K(ζ) obtained from K by adjoining a primitive root of unity ζ of order q₁ = 3^c 2^s q₀. |
| `daggerForms` | ThetaFunction.FormalGroup.Resolution | def | 2 | 8 | 6 | 0 | 0 |  | The coefficients of the linear forms `u_j† z` of a family of vectors, read in `ℂ_p` by `ιₚ`. |
| `IsResolution` | ThetaFunction.FormalGroup.Resolution | def | 2 | 12 | 5 | 0 | 0 |  | The vectors `u j` of `Eⁿ`, taken `m j` times, are a resolution of the identity: `z = ∑ m j (u j† z) u j` for all complex vectors `z` indexed by the pairs `(w, c)`, written in coordinates. |
| `K` | Setting.FieldTower | def | 3 | 20 | 1 | 0 | 0 |  | The imaginary quadratic field K = ℚ(i√d), as a subfield of ℂ. |
| `d` | Setting.FieldTower | def | 2 | 18 | 0 | 0 | 0 |  |  |
| `ne_zero_of_prime_coprime` | ThetaFunction.Vacuum.StandardDataProducts | thm | 1 | 3 | 0 | 0 | 0 |  |  |
| `resolutionVectors` | ThetaFunction.Vacuum.StandardDataProducts | def | 1 | 4 | 0 | 0 | 0 |  | The vectors `w i / ν`, placed in each copy of `E` in `Eⁿ`: the vector of index `(i, c)` has `w i / ν` in the coordinate `c` and `0` elsewhere. |

「この部品だけ」は、辞書が直接使うほかの部品の閉包に入らない宣言。部品どうしは土台（データの設定、ヴェイユ表現の基本）を共有する。

