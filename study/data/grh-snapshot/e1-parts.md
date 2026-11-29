## grh-snapshot：① アルキメデス的な jet の大きさの部品

根 `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（UpperBound.Kernels.JetConjugatesAndBounds:865、39 行）。Size of Schur jets.

閉包：New の宣言 237（行数 2648）、Lib の宣言 3041。

### 根が直接使う部品

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `norm_jet_le_of_isVacuumCombination` | UpperBound.Kernels.JetConjugatesAndBounds:730 | 57 | 233 | 2535 | 2879 | 209 | 2819 | `Lib.Weil.Construction`（513）、`Lib.Adelic.Adeles`（273）、`Lib.ClassField.Places`（209）、`Lib.Weil.MixedModel`（202） | Size of jets. |
| `hasConjugateGrowth_schurCoeffPoly` | UpperBound.Kernels.JetConjugatesAndBounds:829 | 35 | 27 | 169 | 218 | 3 | 158 | `Lib.GLn.SchurModule`（147）、`Lib.Adelic.Hecke`（3）、`Lib.General.LinearAlgebra`（3）、`Lib.Weil.CompactLift`（3） | Growth of the matrix coefficients `z ↦ y ⬝ᵥ schur κ z *ᵥ ξ` of the Schur matrix of a lift weight `κ`. |

主張の材料（直接使う定義・構造体）：`E`、`IsVacuumCombination`、`Parameters`、`bigOmega`、`jetScale`、`jetSizeBound`、`schurGrowthExponent`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.sqrt_weylNormSq_le_of_dual`（General.LinearAlgebra.MatrixNormBounds、閉包 132）、`New.dotProduct_schurJet_mulVec`（Weil.CompactLift.ThetaKernelDefs、閉包 24）、`New.CMType.toIsCMField`（Adelic.Adeles.Basic、閉包 4）、`New.CMType.toNumberField`（Adelic.Adeles.Basic、閉包 3）

### 部品 `norm_jet_le_of_isVacuumCombination` の部品

（UpperBound.Kernels.JetConjugatesAndBounds:730、57 行。閉包：New 233、Lib 2879）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `norm_jet_translate_le` | UpperBound.Kernels.JetConjugatesAndBounds:617 | 53 | 225 | 2424 | 2863 | 197 | 2396 | `Lib.Weil.Construction`（508）、`Lib.Weil.MixedModel`（202）、`Lib.ClassField.Places`（196）、`Lib.Adelic.Adeles`（165） | Cauchy's estimate for the jets of one finite translate `ϱ(x) ω(g) (intVacuum V)` of the integral vacuum `intVacuum V` of a standard space `V` (all signs `+1`, the point the identity matrix), at scale `c * P.jetScale s`. |
| `norm_map_pairChar` | UpperBound.Kernels.JetConjugatesAndBounds:719 | 10 | 24 | 97 | 250 | 1 | 2 | `Lib.Weil.DualPair`（2） | Let `a` and `b` be automorphic characters of the norm-one adeles that have a weight: on points `u` with integral finite part, `a u = ∏ u_v ^ ea v * ∏ ψ w (u mod w)`, over the infinite places `v` and the finite places `w`, and the same for ` |
| `jetSizeBound_eq` | UpperBound.Kernels.JetConjugatesAndBounds:710 | 8 | 20 | 81 | 236 | 2 | 0 |  | The factor `P.jetSizeBound s n n' B L w` in closed form: it is `B * (exp (P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2 + w) * (2 * L + 2) ^ card (P.Φ s × n' × n))`. |
| `normPreservingAut_spec` | Derivatives.Vacuum.IntegralVacuum:409 | 8 | 10 | 49 | 15 | 3 | 0 |  | Every automorphism of `ℂ` has the same absolute values as some automorphism over the imaginary quadratic field `K`. |

主張の材料（直接使う定義・構造体）：`E`、`HasConjugateGrowth`、`IsVacuumCombination`、`K`、`Parameters`、`bigOmega`、`constantBound`、`intVacuum`、`jetScale`、`jetSizeBound`、`normPreservingAut`、`q₁`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.pairWeil_apply`（Weil.DualPair.WeilAction、閉包 763）、`New.Space.omega_finHeisenbergOp`（Weil.Construction.VacuumProjections、閉包 752）、`New.Space.exists_isOfFinOrder_finHeisenbergOp_eq_smul_rho`（Weil.Construction.VacuumProjections、閉包 279）、`New.G.onHom_fin`（Weil.DualPair.WeilAction、閉包 105）、`New.instIsStdProdHomStdSpace`（Weil.Construction.ThetaJets、閉包 100）、`New.CMType.toIsCMField`（Adelic.Adeles.Basic、閉包 4）、`New.CMType.toNumberField`（Adelic.Adeles.Basic、閉包 3）

### 部品 `norm_jet_translate_le` の部品

（UpperBound.Kernels.JetConjugatesAndBounds:617、53 行。閉包：New 225、Lib 2863）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `IsJetConjugation.norm_map_intVacuum_le` | UpperBound.Kernels.JetConjugatesAndBounds:446 | 52 | 204 | 1984 | 2856 | 36 | 448 | `Lib.Weil.MixedModel`（193）、`Lib.Weil.Construction`（78）、`Lib.Adelic.Unitary`（31）、`Lib.Weil.DualPair`（28） | Let `V` be a standard space of rank `n` (all signs `+1`, the point the identity matrix), and let the `σ`-semilinear map `L` conjugate jets by `σ` at the scale `t`, scaling finite translations by `b`. |
| `exists_isJetConjugation` | UpperBound.Kernels.JetConjugatesAndBounds:142 | 69 | 180 | 1808 | 2408 | 13 | 0 |  | Galois conjugates of jets. |
| `map_jet_eq_integral` | UpperBound.Kernels.JetConjugatesAndBounds:587 | 29 | 94 | 644 | 2161 | 1 | 3 | `Lib.GLn.SchurModule`（1）、`Lib.General.Algebra`（1）、`Lib.Weil.Fock`（1） | Conjugates of jets as Gaussian integrals, on a space `V` whose signs `homSigns 1 1` are all `+1`. |
| `IsJetConjugation.isJetConjugate` | UpperBound.Kernels.JetConjugatesAndBounds:92 | 1 | 96 | 638 | 2135 | 0 | 0 |  |  |
| `IsJetConjugation.norm_scale_sq` | UpperBound.Kernels.JetConjugatesAndBounds:86 | 1 | 96 | 638 | 2135 | 1 | 0 |  |  |
| `jet_jetSeries_mul` | UpperBound.Kernels.JetConjugatesAndBounds:574 | 12 | 86 | 593 | 1639 | 1 | 0 |  | A factor `c` in the scale of the Taylor series can be moved into the differential operator: the jet along `Q` at scale `c * a` is the jet along `Q (c z)` at scale `a`. |
| `norm_integral_normalizedVolume_le` | UpperBound.Kernels.JetConjugatesAndBounds:556 | 11 | 2 | 19 | 5 | 2 | 2 | `Lib.General.Measure`（2） | A function on `ι → ℂ` bounded by `C * exp (-｜y｜² / a)` has integral of norm at most `C * a ^ card ι` against `normalizedVolume ι`, for `a > 0`. |
| `norm_realVac` | UpperBound.Kernels.JetConjugatesAndBounds:568 | 5 | 1 | 5 | 2 | 1 | 0 |  | The vacuum `realVac y` has modulus `exp (-｜y｜² / 2)`. |

主張の材料（直接使う定義・構造体）：`E`、`HasConjugateGrowth`、`IsJetConjugation`、`K`、`Parameters`、`bigOmega`、`constantBound`、`intVacuum`、`jetScale`、`placePerm`、`q₁`、`vacuumScale`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.Space.omega_mem_finitePart`（Weil.Construction.VacuumProjections、閉包 885）、`New.Space.vacElem_mem_finitePart`（Weil.Construction.VacuumProjections、閉包 302）、`New.Space.rho_finVec_mem_finitePart`（Weil.Construction.VacuumProjections、閉包 286）、`New.CMType.toIsCMField`（Adelic.Adeles.Basic、閉包 4）、`New.CMType.toNumberField`（Adelic.Adeles.Basic、閉包 3）

### 部品 `exists_isJetConjugation` の部品

（UpperBound.Kernels.JetConjugatesAndBounds:142、69 行。閉包：New 180、Lib 2408）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `exists_isJetConjugate_translates` | Derivatives.Vacuum.IntegralVacuum:610 | 64 | 174 | 1644 | 2407 | 60 | 170 | `Lib.Weil.Construction`（104）、`Lib.Shimura.Uniformisation`（22）、`Lib.CM.ConjugateCurve`（16）、`Lib.Shimura.ComplexTheta`（9） | For each automorphism `σ` of `ℂ` over `K` there is a finite adele `B σ` of `E` such that every standard space `V` has a vector `F` of the finite part with `θ F = 1`, whose translates `ϱ(finVec x) F` span the finite part, and, for each `σ`,  |
| `jetScale_ne_zero` | Derivatives.Vacuum.IntegralVacuum:477 | 10 | 112 | 793 | 1595 | 1 | 0 |  | The scale `jetScale = periodFactor * areaScale / cmPeriod`, at which the Taylor series of theta functions are taken, is nonzero. |
| `Space.map_selfDualAddChar_of_isJetConjugate` | UpperBound.Kernels.JetConjugatesAndBounds:94 | 47 | 4 | 133 | 995 | 1 | 0 |  | The Galois law of the additive character `selfDualAddChar` of the finite adeles, from the standard space `V = stdSpace E Unit` of rank one. |
| `Space.eq_zero_of_jetSeries_eq_zero` | Derivatives.Vacuum.TightFrames:519 | 15 | 3 | 86 | 984 | 0 | 0 |  | For `V : Space E n 1` (all signs `1`), `f` in `V.finitePart` and `a ≠ 0`: if `V.jetSeries a f`, the Taylor series at `0` of `z ↦ V.entireTheta f (a • z)`, vanishes, then `f = 0`. |
| `bigOmega_pos` | Derivatives.Vacuum.IntegralVacuum:472 | 4 | 16 | 49 | 16 | 1 | 0 |  | The number `bigOmega P s`, which is `exp (chowlaSelbergConst d) * 2π / rootDiscr E`, is positive. |

主張の材料（直接使う定義・構造体）：`E`、`IsJetConjugation`、`K`、`Parameters`、`bigOmega`、`jetScale`、`placePerm`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.Space.zero_apply`（Weil.Construction.AdelicRepresentation、閉包 891）、`New.Space.rho_finVec_mem_finitePart`（Weil.Construction.VacuumProjections、閉包 286）、`New.Space.rho_finVec_rho_finVec`（Weil.Construction.VacuumProjections、閉包 278）、`New.instIsStdStdSpace`（Weil.Construction.ThetaJets、閉包 87）、`New.Space.IsStd.signs_eq_one`（Weil.Construction.ThetaJets、閉包 86）、`New.CMType.toIsCMField`（Adelic.Adeles.Basic、閉包 4）、`New.CMType.toNumberField`（Adelic.Adeles.Basic、閉包 3）

### 部品 `IsJetConjugation.norm_map_intVacuum_le` の部品

（UpperBound.Kernels.JetConjugatesAndBounds:446、52 行。閉包：New 204、Lib 2856）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `norm_gal_intVacuum_le` | Derivatives.Vacuum.IntegralVacuum:385 | 7 | 156 | 1406 | 2538 | 58 | 425 | `Lib.Weil.MixedModel`（159）、`Lib.Weil.Construction`（126）、`Lib.Adelic.Unitary`（28）、`Lib.CM.ConjugateCurve`（16） | The conjugates over `K` of the values of the integral vacuum of rank `n` have modulus at most `exp (C q₁² n)`, with the constant `C = vacuumBoundConst` of the case of rank one. |
| `IsJetConjugation.exists_map_schrodingerOp` | UpperBound.Kernels.JetConjugatesAndBounds:255 | 23 | 122 | 944 | 2352 | 23 | 96 | `Lib.Weil.MixedModel`（33）、`Lib.Weil.Construction`（23）、`Lib.Weil.Fock`（20）、`Lib.Weil.DualPair`（12） | Let `V` be a standard hermitian space over `E P s`, a cyclotomic extension of `K P = ℚ(√-d)`. |
| `IsJetConjugation.map_apply_finVec` | UpperBound.Kernels.JetConjugatesAndBounds:235 | 19 | 98 | 658 | 2191 | 1 | 1 | `Lib.Weil.Construction`（1） | Let `V` be a hermitian space over `E P s`, a cyclotomic extension of `K P = ℚ(√-d)`, and let `𝒮 V` be the Banach space of functions on adelic vectors on which the Heisenberg group acts. |
| `IsJetConjugation.scalesTranslations` | UpperBound.Kernels.JetConjugatesAndBounds:89 | 1 | 96 | 638 | 2135 | 0 | 0 |  |  |
| `norm_omega_vac_le` | UpperBound.Kernels.JetConjugatesAndBounds:389 | 54 | 104 | 835 | 1649 | 11 | 15 | `Lib.General.Measure`（5）、`Lib.Weil.Construction`（3）、`Lib.Adelic.Reduction`（3）、`Lib.General.Analysis`（2） | In a definite space, given by a hermitian matrix and a point, the values of the vacuum moved by the Weil operator `ω g` are bounded by `exp ((2 d + 6) (q₁ n + 1)²)`, uniformly in `g` and in the argument. |
| `norm_dataInner_self_le` | Derivatives.Vacuum.IntegralVacuum:428 | 20 | 86 | 601 | 1622 | 1 | 2 | `Lib.Adelic.QuotientMeasure`（1）、`Lib.Weil.Construction`（1） | Let a vector `f` of a standard space be read as the function `f y = θ(ϱ(y) f)` of an adelic vector `y`, with `θ` the theta functional. |
| `norm_multiplierRatio` | UpperBound.Kernels.JetConjugatesAndBounds:212 | 8 | 86 | 589 | 1279 | 1 | 41 | `Lib.ClassField.HeckeCharacter`（23）、`Lib.Weil.DualPair`（8）、`Lib.GaloisRep.Hilbert90`（4）、`Lib.Weil.Construction`（3） | For an automorphism `σ` of `ℂ` over `K` and a finite unitary matrix `g`, the number `multiplierRatio σ g = σ (Δ g) / Δ g` has modulus `1`. |

主張の材料（直接使う定義・構造体）：`E`、`IsJetConjugation`、`K`、`Parameters`、`constantBound`、`d`、`intVacuum`、`q₀`、`q₁`、`towerDeg`、`vacuumBoundConst`、`vacuumScale`

直接使う Lib の定理（閉包の大きい順）：`New.Space.ScalesTranslations.map_omega`（Weil.DualPair.GaloisLaw、閉包 917）、`New.Space.smul_apply`（Weil.Construction.AdelicRepresentation、閉包 891）、`New.Space.rho_apply`（Weil.Construction.AdelicRepresentation、閉包 891）、`New.Space.omega_mem_finitePart`（Weil.Construction.VacuumProjections、閉包 885）、`New.Space.dataInner_omega`（Weil.Construction.AdelicRepresentation、閉包 747）、`New.Space.ScalesTranslations.isUnit`（Weil.DualPair.GaloisLaw、閉包 366）、`New.Space.vacElem_mem_finitePart`（Weil.Construction.VacuumProjections、閉包 302）、`New.Space.dataInner_vacElem_vacElem`（Weil.Construction.AdelicRepresentation、閉包 285）

### 部品 `hasConjugateGrowth_schurCoeffPoly` の部品

（UpperBound.Kernels.JetConjugatesAndBounds:829、35 行。閉包：New 27、Lib 218）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `sqrt_prod_pow_le_exp` | UpperBound.Kernels.JetConjugatesAndBounds:788 | 28 | 1 | 28 | 1 | 1 | 1 | `Lib.General.Analysis`（1） | Let `L > 0`, `u` and `R` be real numbers, and let `(τ, i)` run over `Φ × I` for a finite type `Φ` and a finite set `I` of natural numbers. |

主張の材料（直接使う定義・構造体）：`E`、`HasConjugateGrowth`、`Parameters`、`schurGrowthExponent`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.weylNormSq_schur_le`（GLn.SchurModule.SchurNorm、閉包 163）、`New.eval_schurCoeffPoly`（Weil.CompactLift.ThetaKernelDefs、閉包 97）、`New.schur_map`（GLn.SchurModule.SchurMatrix、閉包 88）、`New.CMType.toNumberField`（Adelic.Adeles.Basic、閉包 3）

### 閉包の Lib（フォルダごと）

| フォルダ | 宣言 |
|---|---:|
| `Lib.Weil.Construction` | 514 |
| `Lib.Adelic.Adeles` | 275 |
| `Lib.ClassField.Places` | 233 |
| `Lib.Weil.MixedModel` | 202 |
| `Lib.GLn.SchurModule` | 152 |
| `Lib.CM.Sigma` | 151 |
| `Lib.Adelic.Unitary` | 117 |
| `Lib.ClassField.GaloisCohomology` | 113 |
| `Lib.General.LinearAlgebra` | 109 |
| `Lib.CM.Integrality` | 105 |
| `Lib.Shimura.ComplexTheta` | 90 |
| `Lib.General.NumberTheory` | 88 |
| `Lib.ClassField.Global` | 88 |
| `Lib.General.Groups` | 82 |
| `Lib.ClassField.HeckeL` | 76 |

