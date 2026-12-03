## grh-snapshot：① アルキメデス的な jet の大きさの部品

根 `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（JetEstimates.Size.GaloisJetBounds:329、39 行）。Size of Schur jets.

閉包：New の宣言 260（行数 2931）、Lib の宣言 3228。

### 根が直接使う部品

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `norm_jet_le_of_isVacuumCombination` | JetEstimates.Size.GaloisJetBounds:187 | 63 | 256 | 2817 | 3066 | 232 | 3006 | `Lib.Weil.Construction`（309）、`Lib.ClassField.Places`（239）、`Lib.Adelic.FiniteAdeles`（195）、`Lib.CM.Integrality`（174） | Size of jets. |
| `hasConjugateGrowth_schurCoeffPoly` | JetEstimates.Size.GaloisJetBounds:290 | 38 | 27 | 170 | 218 | 3 | 158 | `Lib.General.LinearAlgebra`（143）、`Lib.GLn.SchurModule`（7）、`Lib.Weil.CompactLift`（3）、`Lib.General.MatrixMinors`（3） | Growth of the matrix coefficients `z ↦ y ⬝ᵥ schur κ z *ᵥ ξ` of the Schur matrix of a lift weight `κ`. |

主張の材料（直接使う定義・構造体）：`E`、`IsVacuumCombination`、`Parameters`、`bigOmega`、`jetScale`、`jetSizeBound`、`schurGrowthExponent`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.sqrt_weylNormSq_le_of_dual`（General.LinearAlgebra.SchurModule.GramMatrix、閉包 132）、`New.dotProduct_schurJet_mulVec`（Weil.CompactLift.ThetaKernelDefs、閉包 24）、`New.CMType.toIsCMField`（General.NumberTheory.NumberFieldEmbeddings、閉包 4）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 部品 `norm_jet_le_of_isVacuumCombination` の部品

（JetEstimates.Size.GaloisJetBounds:187、63 行。閉包：New 256、Lib 3066）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `norm_jet_translate_le` | JetEstimates.Size.GaloisJetBounds:113 | 53 | 249 | 2708 | 3051 | 226 | 2787 | `Lib.Weil.Construction`（308）、`Lib.ClassField.Places`（223）、`Lib.CM.Integrality`（174）、`Lib.CM.Sigma`（152） | Cauchy's estimate for the jets of one finite translate `ϱ(x) ω(g) (intVacuum V)` of the integral vacuum `intVacuum V` of a standard space `V` (all signs `+1`, the point the identity matrix), at scale `c * P.jetScale s`. |
| `norm_map_pairChar` | JetEstimates.Size.GaloisJetBounds:176 | 10 | 24 | 97 | 266 | 1 | 2 | `Lib.Weil.DualPair`（2） | Let `a` and `b` be automorphic characters of the norm-one adeles that have a weight: on points `u` with integral finite part, `a u = ∏ u_v ^ ea v * ∏ ψ w (u mod w)`, over the infinite places `v` and the finite places `w`, and the same for ` |
| `normPreservingAut_spec` | ThetaFunction.General.QuadraticAutomorphisms:36 | 8 | 10 | 49 | 15 | 3 | 0 |  | Every automorphism of `ℂ` has the same absolute values as some automorphism over the imaginary quadratic field `K`. |

主張の材料（直接使う定義・構造体）：`E`、`HasConjugateGrowth`、`IsVacuumCombination`、`K`、`Parameters`、`bigOmega`、`intVacuum`、`jetScale`、`jetSizeBound`、`normPreservingAut`、`vacuumConjugateExponent`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.pairWeil_apply`（Weil.DualPair.WeilAction、閉包 792）、`New.Space.omega_finHeisenbergOp`（Weil.Construction.VacuumProjections、閉包 782）、`New.G.onHom_fin`（Weil.DualPair.WeilAction、閉包 107）、`New.stdLattice.isOfFinOrder_semichar`（Weil.Construction.FiniteMultiplier、閉包 107）、`New.instIsStdProdHomStdSpace`（Weil.ThetaExpansions.ThetaJets、閉包 102）、`New.CMType.toIsCMField`（General.NumberTheory.NumberFieldEmbeddings、閉包 4）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 部品 `norm_jet_translate_le` の部品

（JetEstimates.Size.GaloisJetBounds:113、53 行。閉包：New 249、Lib 3051）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `IsJetConjugation.norm_map_intVacuum_le` | ThetaFunction.GaloisConjugation:123 | 34 | 218 | 2160 | 3026 | 41 | 511 | `Lib.Adelic.HermitianIsometries`（141）、`Lib.Weil.Construction`（95）、`Lib.Weil.MixedModel`（64）、`Lib.Weil.DualPair`（33） | Let `V` be a standard space of rank `n` (all signs `+1`, the point the identity matrix), and let the `σ`-semilinear map `L` conjugate jets by `σ` at the scale `t`, scaling finite translations by `b`. |
| `exists_isJetConjugation` | ThetaFunction.GaloisConjugation:12 | 71 | 199 | 2021 | 2533 | 23 | 18 | `Lib.CM.ChowlaSelberg`（10）、`Lib.Adelic.FiniteAdeles`（6）、`Lib.CM.ConjugateCurve`（2） | Galois conjugates of jets. |
| `map_jet_eq_integral` | JetEstimates.Size.GaloisJetBounds:77 | 35 | 95 | 654 | 2271 | 1 | 3 | `Lib.General.Algebra`（1）、`Lib.Weil.Fock`（1）、`Lib.General.LinearAlgebra`（1） | Conjugates of jets as Gaussian integrals, on a space `V` whose signs `homSigns 1 1` are all `+1`. |
| `IsJetConjugation.isJetConjugate` | ThetaFunction.Galois.JetConjugationData:46 | 1 | 97 | 642 | 2245 | 0 | 0 |  |  |
| `IsJetConjugation.norm_scale_sq` | ThetaFunction.Galois.JetConjugationData:40 | 1 | 97 | 642 | 2245 | 1 | 0 |  |  |
| `jet_jetSeries_mul` | JetEstimates.Size.GaloisJetBounds:64 | 12 | 87 | 595 | 1738 | 1 | 0 |  | A factor `c` in the scale of the Taylor series can be moved into the differential operator: the jet along `Q` at scale `c * a` is the jet along `Q (c z)` at scale `a`. |
| `norm_integral_normalizedVolume_le` | JetEstimates.Size.GaloisJetBounds:47 | 10 | 2 | 18 | 5 | 2 | 2 | `Lib.General.Measure`（2） | If the norm of a function on `ι → ℂ` is bounded by `C * exp (-｜y｜² / a)` for `a > 0`, the norm of its integral against `normalizedVolume ι` is at most `C * a ^ card ι`. |
| `norm_realVac` | JetEstimates.Size.GaloisJetBounds:58 | 5 | 1 | 5 | 2 | 1 | 0 |  | The vacuum `realVac y` has modulus `exp (-｜y｜² / 2)`. |

主張の材料（直接使う定義・構造体）：`E`、`HasConjugateGrowth`、`IsJetConjugation`、`K`、`Parameters`、`bigOmega`、`intVacuum`、`jetScale`、`placePerm`、`vacuumConjugateExponent`、`vacuumScale`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.Space.omega_mem_finitePart`（Weil.Construction.VacuumProjections、閉包 921）、`New.Space.vacElem_mem_finitePart`（Weil.Construction.VacuumProjections、閉包 307）、`New.Space.rho_finVec_mem_finitePart`（Weil.Construction.VacuumProjections、閉包 291）、`New.CMType.toIsCMField`（General.NumberTheory.NumberFieldEmbeddings、閉包 4）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 部品 `exists_isJetConjugation` の部品

（ThetaFunction.GaloisConjugation:12、71 行。閉包：New 199、Lib 2533）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `exists_isJetConjugate_translates` | ThetaFunction.Galois.ConjugateTranslates:199 | 38 | 193 | 1851 | 2532 | 76 | 178 | `Lib.Weil.ThetaExpansions`（99）、`Lib.CM.ConjugateCurve`（18）、`Lib.Adelic.AdelicMatrixSpaces`（17）、`Lib.CM.ChowlaSelberg`（10） | For each automorphism `σ` of `ℂ` over `K` there is a finite adele `B σ` of `E` such that every standard space `V` has a vector `F` of the finite part with `θ F = 1`, whose translates `ϱ(finVec x) F` span the finite part, and, for each `σ`,  |
| `jetScale_ne_zero` | ThetaFunction.JetScale.Periods:286 | 10 | 115 | 804 | 1711 | 1 | 0 |  | The scale `jetScale = periodFactor * areaScale / cmPeriod`, at which the Taylor series of theta functions are taken, is nonzero. |
| `Space.map_selfDualAddChar_of_isJetConjugate` | ThetaFunction.Galois.JetConjugationData:48 | 51 | 4 | 137 | 1032 | 1 | 0 |  | The Galois law of the additive character `selfDualAddChar` of the finite adeles, from the standard space `V = stdSpace E Unit` of rank one. |
| `Space.eq_zero_of_jetSeries_eq_zero` | ThetaFunction.SpaceTheta.JetLines:98 | 15 | 3 | 86 | 1019 | 0 | 0 |  | For `V : Space E n 1` (all signs `1`), `f` in `V.finitePart` and `a ≠ 0`: if `V.jetSeries a f`, the Taylor series at `0` of `z ↦ V.entireTheta f (a • z)`, vanishes, then `f = 0`. |
| `bigOmega_pos` | Setting.Parameters.FieldTower:220 | 4 | 16 | 49 | 16 | 1 | 0 |  | The number `bigOmega P s`, which is `exp (chowlaSelbergConst d) * 2π / rootDiscr E`, is positive. |

主張の材料（直接使う定義・構造体）：`E`、`IsJetConjugation`、`K`、`Parameters`、`bigOmega`、`jetScale`、`placePerm`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.Space.zero_apply`（Weil.Construction.AdelicRepresentation、閉包 926）、`New.Space.rho_finVec_mem_finitePart`（Weil.Construction.VacuumProjections、閉包 291）、`New.Space.rho_finVec_rho_finVec`（Weil.Construction.VacuumProjections、閉包 280）、`New.instIsStdStdSpace`（Adelic.Unitary.StandardSpaces、閉包 89）、`New.Space.IsStd.signs_eq_one`（Adelic.Unitary.StandardSpaces、閉包 88）、`New.CMType.toIsCMField`（General.NumberTheory.NumberFieldEmbeddings、閉包 4）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 部品 `IsJetConjugation.norm_map_intVacuum_le` の部品

（ThetaFunction.GaloisConjugation:123、34 行。閉包：New 218、Lib 3026）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `IsJetConjugation.norm_map_intVacuum_le_packing` | ThetaFunction.GaloisConjugation:86 | 36 | 213 | 2083 | 3019 | 178 | 2955 | `Lib.Weil.Construction`（308）、`Lib.ClassField.Places`（224）、`Lib.Adelic.FiniteAdeles`（189）、`Lib.CM.Integrality`（174） | The conjugate of a translated integral vacuum, with the rank and packing contributions in the exponent. |
| `omegaVacuumPackingExponent_le` | ThetaFunction.Galois.JetConjugationData:281 | 22 | 37 | 217 | 64 | 2 | 0 |  | The packing estimate is bounded by the exponent using the order of the root of unity. |

主張の材料（直接使う定義・構造体）：`E`、`IsJetConjugation`、`K`、`Parameters`、`constantBound`、`d`、`intVacuum`、`omegaVacuumPackingExponent`、`q₀`、`q₁`、`vacuumBoundConst`、`vacuumConjugateExponent`

直接使う Lib の定理（閉包の大きい順）：`New.ValuativeArc.toIsDomain`（General.Geometry.HolomorphicJets、閉包 6）、`New.CMType.toIsCMField`（General.NumberTheory.NumberFieldEmbeddings、閉包 4）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 部品 `hasConjugateGrowth_schurCoeffPoly` の部品

（JetEstimates.Size.GaloisJetBounds:290、38 行。閉包：New 27、Lib 218）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `sqrt_prod_pow_le_exp` | JetEstimates.Size.GaloisJetBounds:251 | 26 | 1 | 26 | 1 | 1 | 1 | `Lib.General.Analysis`（1） | On a finite set, if the nonnegative numbers `ρ i` have sum at most `exp u * (2 L + 2) * R`, with `L > 0`, then `√(∏ ρ i ^ l i) ≤ exp (w + L R)` for natural exponents `l i` and `2 w = ∑ (l i / L + log (l i)! + l i * u)`. |

主張の材料（直接使う定義・構造体）：`E`、`HasConjugateGrowth`、`Parameters`、`schurGrowthExponent`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.weylNormSq_schur_le`（GLn.SchurModule.SchurNorm、閉包 163）、`New.eval_schurCoeffPoly`（Weil.CompactLift.ThetaKernelDefs、閉包 97）、`New.schur_map`（General.LinearAlgebra.SchurModule.SchurMatrix、閉包 88）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 閉包の Lib（フォルダごと）

| フォルダ | 宣言 |
|---|---:|
| `Lib.Weil.Construction` | 309 |
| `Lib.ClassField.Places` | 251 |
| `Lib.General.LinearAlgebra` | 243 |
| `Lib.Adelic.FiniteAdeles` | 195 |
| `Lib.CM.Integrality` | 174 |
| `Lib.CM.Sigma` | 152 |
| `Lib.Adelic.HermitianIsometries` | 149 |
| `Lib.General.NumberTheory` | 121 |
| `Lib.Weil.HeisenbergRepresentation` | 120 |
| `Lib.Adelic.Unitary` | 116 |
| `Lib.General.Groups` | 112 |
| `Lib.Weil.ThetaExpansions` | 111 |
| `Lib.ClassField.GaloisCohomology` | 104 |
| `Lib.ClassField.Global` | 95 |
| `Lib.Shimura.ComplexTheta` | 86 |

