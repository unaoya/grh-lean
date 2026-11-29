## grh-snapshot：辞書 `Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` の部品

辞書（New.Derivatives.Vacuum.StandardDataProducts:493、71 行）の閉包：New の宣言 220、Lib の宣言 2705。

| 部品 | モジュール | 種類 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | 役割 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `exists_isVacuumExpansion` | Derivatives.Vacuum.StandardDataProducts | thm | 197 | 1996 | 2635 | 46 | 265 | `Lib.Weil.MixedModel`（152）、`Lib.Weil.Construction`（40）、`Lib.Adelic.Unitary`（26）、`Lib.Adelic.Landherr`（12） | 真空の展開（フーリエ反転で整な真空を一つのベクトル F の平行移動で書く） |
| `IsVacuumExpansion.coprime` | Derivatives.Vacuum.StandardDataProducts | thm | 148 | 1374 | 2370 | 1 | 0 |  |  |
| `IsVacuumExpansion.intVacuum_eq_sum` | Derivatives.Vacuum.StandardDataProducts | thm | 148 | 1374 | 2370 | 1 | 0 |  |  |
| `IsVacuumExpansion.isTightFrame` | Derivatives.Vacuum.StandardDataProducts | thm | 148 | 1374 | 2370 | 1 | 0 |  |  |
| `IsVacuumExpansion.jetSeries_eq_prod` | Derivatives.Vacuum.StandardDataProducts | thm | 148 | 1374 | 2370 | 1 | 0 |  |  |
| `IsVacuumExpansion.mem_finitePart` | Derivatives.Vacuum.StandardDataProducts | thm | 148 | 1374 | 2370 | 1 | 0 |  |  |
| `IsVacuumExpansion.nsmul_mem_stdLattice` | Derivatives.Vacuum.StandardDataProducts | thm | 148 | 1374 | 2370 | 1 | 0 |  |  |
| `standardData` | Derivatives.Vacuum.IntegralVacuum | def | 146 | 1350 | 2370 | 1 | 0 |  | Standard data at `p`: the span over the ring `embValRing` (the complex numbers that the `p`-adic place sends to integers) of the translates of the integral vacuum by the points that `δ` makes integral above `p`. |
| `intVacuum` | Derivatives.Vacuum.IntegralVacuum | def | 144 | 1336 | 2369 | 0 | 0 |  | The integral vacuum: the vacuum of a space of rank `n` times `vacuumScale ^ n`. |
| `mem_thetaMultiples_of_jetSeries_eq_prod` | Derivatives.Vacuum.StandardDataProducts | thm | 89 | 668 | 2130 | 3 | 63 | `Lib.CM.Integrality`（44）、`Lib.CM.FormalGroup`（14）、`Lib.General.Algebra`（3）、`Lib.CM.Sigma`（2） | 平行移動したものが θ の積の倍数に入る（一つの曲線の整数性を当てる） |
| `thetaMultiples` | Derivatives.Vacuum.StandardDataProducts | def | 81 | 571 | 1895 | 0 | 0 |  | θ の積の倍数の加群（帰納法で使う） |
| `exists_rho_finiteImage_eq_and_coprime_mul_mem` | Derivatives.Vacuum.StandardDataProducts | thm | 83 | 600 | 1685 | 2 | 0 |  | アデールの平行移動を有理点の平行移動に直す |
| `finHeisenbergOp_rho_eq_smul` | Derivatives.Vacuum.StandardDataProducts | thm | 82 | 572 | 1666 | 0 | 0 |  | Let `V` be a hermitian space over `E = P.E s` with signs `ε`, and `F` a vector of its Weil model `𝒮 V`. |
| `mul_neg_sum_mul_conj_mem_cmCurve_lattice` | Derivatives.Vacuum.StandardDataProducts | thm | 89 | 646 | 1245 | 1 | 0 |  | 平行移動の点が曲線の格子の点になる |
| `heisenbergTranslationPhase` | Derivatives.Vacuum.StandardDataProducts | def | 81 | 560 | 1093 | 0 | 0 |  | The integral phase of the finite Heisenberg operator on a translate. |
| `finiteImage_resolutionVectors_mem` | Derivatives.Vacuum.StandardDataProducts | thm | 85 | 595 | 1088 | 1 | 0 |  | 恒等の分解のベクトルが整 |
| `cmCurve` | Derivatives.Vacuum.TightFrames | def | 7 | 31 | 216 | 0 | 0 |  | The curve `𝓔 = ℂ / Ω₀ 𝓞_K`: a chosen CM lattice that is a complex multiple of `𝓞_K`. |
| `cmPeriod` | Derivatives.Vacuum.TightFrames | def | 7 | 31 | 216 | 0 | 0 |  | The period of `K`: a nonzero complex number `Ω₀`, fixed once, such that the lattice of `cmCurve` is `Ω₀ 𝓞_K`. |
| `CMLattice.thetaProd` | Derivatives.FormalGroup.Resolution | def | 1 | 9 | 177 | 0 | 0 |  | The product `∏ θ(μ_j z) ^ m j` of copies of the theta function `C.θ` along linear forms `μ_j`, as a power series with coefficients in `ℂ_p`. |
| `IsTightFrame.isResolution` | Derivatives.Vacuum.StandardDataProducts | thm | 5 | 39 | 95 | 1 | 0 |  | タイトなフレームから恒等の分解 |
| `mem_integralAfter_of_nsmul_mem` | Derivatives.Vacuum.StandardDataProducts | thm | 13 | 60 | 18 | 0 | 0 |  | 整数性の条件の扱い |
| `integralAfter` | Derivatives.Vacuum.IntegralVacuum | def | 11 | 42 | 8 | 0 | 0 |  | The additive subgroup of vectors `x` of finite adeles that are integral after multiplication by `δ`: all coordinates of `δ x` are integral at the places of `E` in `S`. |
| `areaScale` | Derivatives.Vacuum.TightFrames | def | 7 | 29 | 3 | 0 | 0 |  | The number `√(2π / √d)`, as a unit of `ℂ`. |
| `E` | Reduction.Data.FieldsAndPlaces | def | 7 | 30 | 1 | 0 | 0 |  | The field E = K(ζ) obtained from K by adjoining a primitive root of unity ζ of order q₁ = 3^c 2^s q₀. |
| `daggerForms` | Derivatives.FormalGroup.Resolution | def | 2 | 8 | 6 | 0 | 0 |  | The coefficients of the linear forms `u_j† z` of a family of vectors, read in `ℂ_p` by `ιₚ`. |
| `IsResolution` | Derivatives.FormalGroup.Resolution | def | 2 | 12 | 5 | 0 | 0 |  | The vectors `u j` of `Eⁿ`, taken `m j` times, are a resolution of the identity: `z = ∑ m j (u j† z) u j` for all complex vectors `z` indexed by the pairs `(w, c)`, written in coordinates. |
| `K` | Reduction.Data.FieldsAndPlaces | def | 3 | 20 | 1 | 0 | 0 |  | The imaginary quadratic field K = ℚ(i√d), as a subfield of ℂ. |
| `d` | Reduction.Data.FieldsAndPlaces | def | 2 | 18 | 0 | 0 | 0 |  |  |
| `ne_zero_of_prime_coprime` | Derivatives.Vacuum.StandardDataProducts | thm | 1 | 3 | 0 | 0 | 0 |  |  |
| `resolutionVectors` | Derivatives.Vacuum.StandardDataProducts | def | 1 | 4 | 0 | 0 | 0 |  | The vectors `w i / ν`, placed in each copy of `E` in `Eⁿ`: the vector of index `(i, c)` has `w i / ν` in the coordinate `c` and `0` elsewhere. |

「この部品だけ」は、辞書が直接使うほかの部品の閉包に入らない宣言。部品どうしは土台（データの設定、ヴェイユ表現の基本）を共有する。

