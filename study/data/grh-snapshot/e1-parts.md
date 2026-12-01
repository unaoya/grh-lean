## grh-snapshot：① アルキメデス的な jet の大きさの部品

根 `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（UpperBound.Kernels.JetConjugatesAndBounds:894、39 行）。Size of Schur jets.

閉包：New の宣言 245（行数 2753）、Lib の宣言 3222。

### 根が直接使う部品

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `norm_jet_le_of_isVacuumCombination` | UpperBound.Kernels.JetConjugatesAndBounds:759 | 57 | 241 | 2640 | 3060 | 217 | 3000 | `Lib.Weil.Construction`（320）、`Lib.ClassField.Places`（239）、`Lib.Adelic.FiniteAdeles`（191）、`Lib.Weil.MixedModel`（177） | Size of jets. |
| `hasConjugateGrowth_schurCoeffPoly` | UpperBound.Kernels.JetConjugatesAndBounds:858 | 35 | 27 | 169 | 218 | 3 | 158 | `Lib.GLn.SchurModule`（142）、`Lib.Adelic.Hecke`（8）、`Lib.Weil.CompactLift`（3）、`Lib.General.MatrixMinors`（3） | Growth of the matrix coefficients `z ↦ y ⬝ᵥ schur κ z *ᵥ ξ` of the Schur matrix of a lift weight `κ`. |

主張の材料（直接使う定義・構造体）：`E`、`IsVacuumCombination`、`Parameters`、`bigOmega`、`jetScale`、`jetSizeBound`、`schurGrowthExponent`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.sqrt_weylNormSq_le_of_dual`（GLn.SchurModule.GramMatrix、閉包 132）、`New.dotProduct_schurJet_mulVec`（Weil.CompactLift.ThetaKernelDefs、閉包 24）、`New.CMType.toIsCMField`（General.NumberTheory.NumberFieldEmbeddings、閉包 4）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 部品 `norm_jet_le_of_isVacuumCombination` の部品

（UpperBound.Kernels.JetConjugatesAndBounds:759、57 行。閉包：New 241、Lib 3060）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `norm_jet_translate_le` | UpperBound.Kernels.JetConjugatesAndBounds:646 | 53 | 233 | 2529 | 3044 | 205 | 2560 | `Lib.Weil.Construction`（318）、`Lib.ClassField.Places`（223）、`Lib.Weil.MixedModel`（177）、`Lib.CM.Integrality`（165） | Cauchy's estimate for the jets of one finite translate `ϱ(x) ω(g) (intVacuum V)` of the integral vacuum `intVacuum V` of a standard space `V` (all signs `+1`, the point the identity matrix), at scale `c * P.jetScale s`. |
| `norm_map_pairChar` | UpperBound.Kernels.JetConjugatesAndBounds:748 | 10 | 24 | 97 | 266 | 1 | 2 | `Lib.Weil.DualPair`（2） | Let `a` and `b` be automorphic characters of the norm-one adeles that have a weight: on points `u` with integral finite part, `a u = ∏ u_v ^ ea v * ∏ ψ w (u mod w)`, over the infinite places `v` and the finite places `w`, and the same for ` |
| `jetSizeBound_eq` | UpperBound.Kernels.JetConjugatesAndBounds:739 | 8 | 20 | 81 | 232 | 2 | 0 |  | The factor `P.jetSizeBound s n n' B L w` in closed form: it is `B * (exp (P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2 + w) * (2 * L + 2) ^ card (P.Φ s × n' × n))`. |
| `normPreservingAut_spec` | Derivatives.Vacuum.IntegralVacuum:509 | 8 | 10 | 49 | 15 | 3 | 0 |  | Every automorphism of `ℂ` has the same absolute values as some automorphism over the imaginary quadratic field `K`. |

主張の材料（直接使う定義・構造体）：`E`、`HasConjugateGrowth`、`IsVacuumCombination`、`K`、`Parameters`、`bigOmega`、`constantBound`、`intVacuum`、`jetScale`、`jetSizeBound`、`normPreservingAut`、`q₁`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.pairWeil_apply`（Weil.DualPair.WeilAction、閉包 788）、`New.Space.omega_finHeisenbergOp`（Weil.Construction.VacuumProjections、閉包 777）、`New.Space.exists_isOfFinOrder_finHeisenbergOp_eq_smul_rho`（Weil.Construction.VacuumProjections、閉包 282）、`New.G.onHom_fin`（Weil.DualPair.WeilAction、閉包 107）、`New.instIsStdProdHomStdSpace`（Weil.ThetaExpansions.ThetaJets、閉包 102）、`New.CMType.toIsCMField`（General.NumberTheory.NumberFieldEmbeddings、閉包 4）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 部品 `norm_jet_translate_le` の部品

（UpperBound.Kernels.JetConjugatesAndBounds:646、53 行。閉包：New 233、Lib 3044）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `IsJetConjugation.norm_map_intVacuum_le` | UpperBound.Kernels.JetConjugatesAndBounds:471 | 56 | 182 | 1794 | 3014 | 35 | 501 | `Lib.Weil.MixedModel`（176）、`Lib.Weil.Construction`（92）、`Lib.Weil.DualPair`（33）、`Lib.Adelic.HermitianIsometries`（28） | Let `V` be a standard space of rank `n` (all signs `+1`, the point the identity matrix), and let the `σ`-semilinear map `L` conjugate jets by `σ` at the scale `t`, scaling finite translations by `b`. |
| `exists_isJetConjugation` | UpperBound.Kernels.JetConjugatesAndBounds:168 | 65 | 189 | 1926 | 2536 | 43 | 23 | `Lib.CM.ChowlaSelberg`（10）、`Lib.Adelic.FiniteAdeles`（6）、`Lib.Weil.Construction`（3）、`Lib.CM.ConjugateCurve`（2） | Galois conjugates of jets. |
| `map_jet_eq_integral` | UpperBound.Kernels.JetConjugatesAndBounds:616 | 29 | 94 | 644 | 2267 | 1 | 3 | `Lib.General.Algebra`（1）、`Lib.Weil.Fock`（1）、`Lib.GLn.SchurModule`（1） | Conjugates of jets as Gaussian integrals, on a space `V` whose signs `homSigns 1 1` are all `+1`. |
| `IsJetConjugation.isJetConjugate` | UpperBound.Kernels.JetConjugatesAndBounds:92 | 1 | 96 | 638 | 2241 | 0 | 0 |  |  |
| `IsJetConjugation.norm_scale_sq` | UpperBound.Kernels.JetConjugatesAndBounds:86 | 1 | 96 | 638 | 2241 | 1 | 0 |  |  |
| `jet_jetSeries_mul` | UpperBound.Kernels.JetConjugatesAndBounds:603 | 12 | 86 | 593 | 1733 | 1 | 0 |  | A factor `c` in the scale of the Taylor series can be moved into the differential operator: the jet along `Q` at scale `c * a` is the jet along `Q (c z)` at scale `a`. |
| `norm_integral_normalizedVolume_le` | UpperBound.Kernels.JetConjugatesAndBounds:585 | 11 | 2 | 19 | 5 | 2 | 2 | `Lib.General.Measure`（2） | A function on `ι → ℂ` bounded by `C * exp (-｜y｜² / a)` has integral of norm at most `C * a ^ card ι` against `normalizedVolume ι`, for `a > 0`. |
| `norm_realVac` | UpperBound.Kernels.JetConjugatesAndBounds:597 | 5 | 1 | 5 | 2 | 1 | 0 |  | The vacuum `realVac y` has modulus `exp (-｜y｜² / 2)`. |

主張の材料（直接使う定義・構造体）：`E`、`HasConjugateGrowth`、`IsJetConjugation`、`K`、`Parameters`、`bigOmega`、`constantBound`、`intVacuum`、`jetScale`、`placePerm`、`q₁`、`vacuumScale`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.Space.omega_mem_finitePart`（Weil.Construction.VacuumProjections、閉包 914）、`New.Space.vacElem_mem_finitePart`（Weil.Construction.VacuumProjections、閉包 305）、`New.Space.rho_finVec_mem_finitePart`（Weil.Construction.VacuumProjections、閉包 289）、`New.CMType.toIsCMField`（General.NumberTheory.NumberFieldEmbeddings、閉包 4）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 部品 `exists_isJetConjugation` の部品

（UpperBound.Kernels.JetConjugatesAndBounds:168、65 行。閉包：New 189、Lib 2536）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `exists_isJetConjugate_translates` | Derivatives.Vacuum.IntegralVacuum:714 | 60 | 180 | 1743 | 2535 | 68 | 185 | `Lib.Weil.ThetaExpansions`（99）、`Lib.CM.ConjugateCurve`（18）、`Lib.Shimura.Uniformisation`（16）、`Lib.CM.ChowlaSelberg`（10） | For each automorphism `σ` of `ℂ` over `K` there is a finite adele `B σ` of `E` such that every standard space `V` has a vector `F` of the finite part with `θ F = 1`, whose translates `ϱ(finVec x) F` span the finite part, and, for each `σ`,  |
| `jetScale_ne_zero` | Derivatives.Vacuum.IntegralVacuum:572 | 10 | 110 | 789 | 1711 | 1 | 0 |  | The scale `jetScale = periodFactor * areaScale / cmPeriod`, at which the Taylor series of theta functions are taken, is nonzero. |
| `Space.map_selfDualAddChar_of_isJetConjugate` | UpperBound.Kernels.JetConjugatesAndBounds:94 | 51 | 4 | 137 | 1027 | 1 | 0 |  | The Galois law of the additive character `selfDualAddChar` of the finite adeles, from the standard space `V = stdSpace E Unit` of rank one. |
| `Space.eq_zero_of_jetSeries_eq_zero` | Derivatives.Vacuum.TightFrames:526 | 15 | 3 | 86 | 1014 | 0 | 0 |  | For `V : Space E n 1` (all signs `1`), `f` in `V.finitePart` and `a ≠ 0`: if `V.jetSeries a f`, the Taylor series at `0` of `z ↦ V.entireTheta f (a • z)`, vanishes, then `f = 0`. |
| `bigOmega_pos` | Reduction.Data.FieldsAndPlaces:253 | 4 | 16 | 49 | 16 | 1 | 0 |  | The number `bigOmega P s`, which is `exp (chowlaSelbergConst d) * 2π / rootDiscr E`, is positive. |

主張の材料（直接使う定義・構造体）：`E`、`IsJetConjugation`、`K`、`Parameters`、`bigOmega`、`conjugatedJet`、`jetConjugationToFinitePart`、`jetScale`、`placePerm`、`renamedFiniteJet`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.Space.zero_apply`（Weil.Construction.AdelicRepresentation、閉包 921）、`New.Space.rho_finVec_mem_finitePart`（Weil.Construction.VacuumProjections、閉包 289）、`New.Space.rho_finVec_rho_finVec`（Weil.Construction.VacuumProjections、閉包 281）、`New.instIsStdStdSpace`（Adelic.Unitary.StandardSpaces、閉包 89）、`New.Space.IsStd.signs_eq_one`（Adelic.Unitary.StandardSpaces、閉包 88）、`New.CMType.toIsCMField`（General.NumberTheory.NumberFieldEmbeddings、閉包 4）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 部品 `IsJetConjugation.norm_map_intVacuum_le` の部品

（UpperBound.Kernels.JetConjugatesAndBounds:471、56 行。閉包：New 182、Lib 3014）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `norm_gal_intVacuum_le` | Derivatives.Vacuum.IntegralVacuum:485 | 7 | 157 | 1446 | 2672 | 61 | 513 | `Lib.Weil.MixedModel`（171）、`Lib.Weil.ThetaExpansions`（105）、`Lib.Weil.Construction`（51）、`Lib.Adelic.HermitianIsometries`（28） | The conjugates over `K` of the values of the integral vacuum of rank `n` have modulus at most `exp (C q₁² n)`, with the constant `C = vacuumBoundConst` of the case of rank one. |
| `IsJetConjugation.map_apply_finVec` | UpperBound.Kernels.JetConjugatesAndBounds:257 | 19 | 98 | 658 | 2297 | 2 | 4 | `Lib.Weil.DualPair`（2）、`Lib.Weil.Fock`（1）、`Lib.Weil.ThetaExpansions`（1） | Let `V` be a hermitian space over `E P s`, a cyclotomic extension of `K P = ℚ(√-d)`, and let `𝒮 V` be the Banach space of functions on adelic vectors on which the Heisenberg group acts. |
| `IsJetConjugation.scalesTranslations` | UpperBound.Kernels.JetConjugatesAndBounds:89 | 1 | 96 | 638 | 2241 | 0 | 0 |  |  |
| `norm_omega_vac_le` | UpperBound.Kernels.JetConjugatesAndBounds:414 | 54 | 104 | 835 | 1743 | 11 | 15 | `Lib.General.Measure`（5）、`Lib.Weil.Construction`（3）、`Lib.Adelic.Reduction`（3）、`Lib.General.Analysis`（2） | In a definite space, given by a hermitian matrix and a point, the values of the vacuum moved by the Weil operator `ω g` are bounded by `exp ((2 d + 6) (q₁ n + 1)²)`, uniformly in `g` and in the argument. |
| `norm_dataInner_self_le` | Derivatives.Vacuum.IntegralVacuum:528 | 20 | 86 | 601 | 1716 | 1 | 2 | `Lib.Weil.Construction`（1）、`Lib.Adelic.QuotientMeasure`（1） | Let a vector `f` of a standard space be read as the function `f y = θ(ϱ(y) f)` of an adelic vector `y`, with `θ` the theta functional. |
| `norm_multiplierRatio` | UpperBound.Kernels.JetConjugatesAndBounds:234 | 8 | 86 | 589 | 1378 | 1 | 56 | `Lib.ClassField.HeckeCharacter`（31）、`Lib.ClassField.Local`（6）、`Lib.GaloisRep.Hilbert90`（5）、`Lib.Weil.DualPair`（5） | For an automorphism `σ` of `ℂ` over `K` and a finite unitary matrix `g`, the number `multiplierRatio σ g = σ (Δ g) / Δ g` has modulus `1`. |

主張の材料（直接使う定義・構造体）：`E`、`IsJetConjugation`、`K`、`Parameters`、`constantBound`、`d`、`intVacuum`、`q₀`、`q₁`、`towerDeg`、`vacuumBoundConst`、`vacuumScale`

直接使う Lib の定理（閉包の大きい順）：`New.Space.ScalesTranslations.map_schrodingerOp_of_factors`（Weil.DualPair.GaloisLaw、閉包 972）、`New.Space.ScalesTranslations.map_omega`（Weil.DualPair.GaloisLaw、閉包 954）、`New.Space.smul_apply`（Weil.Construction.AdelicRepresentation、閉包 921）、`New.Space.rho_apply`（Weil.Construction.AdelicRepresentation、閉包 921）、`New.Space.omega_mem_finitePart`（Weil.Construction.VacuumProjections、閉包 914）、`New.Space.dataInner_omega`（Weil.Construction.AdelicRepresentation、閉包 772）、`New.Space.ScalesTranslations.isUnit`（Weil.DualPair.GaloisLaw、閉包 402）、`New.Space.ScalesTranslations.exists_eq_unitary_mul_unit`（Weil.DualPair.GaloisLaw、閉包 401）

### 部品 `hasConjugateGrowth_schurCoeffPoly` の部品

（UpperBound.Kernels.JetConjugatesAndBounds:858、35 行。閉包：New 27、Lib 218）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `sqrt_prod_pow_le_exp` | UpperBound.Kernels.JetConjugatesAndBounds:817 | 28 | 1 | 28 | 1 | 1 | 1 | `Lib.General.Analysis`（1） | Let `L > 0`, `u` and `R` be real numbers, and let `(τ, i)` run over `Φ × I` for a finite type `Φ` and a finite set `I` of natural numbers. |

主張の材料（直接使う定義・構造体）：`E`、`HasConjugateGrowth`、`Parameters`、`schurGrowthExponent`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`New.weylNormSq_schur_le`（GLn.SchurModule.SchurNorm、閉包 163）、`New.eval_schurCoeffPoly`（Weil.CompactLift.ThetaKernelDefs、閉包 97）、`New.schur_map`（GLn.SchurModule.SchurMatrix、閉包 88）、`New.CMType.toNumberField`（General.NumberTheory.NumberFieldEmbeddings、閉包 3）

### 閉包の Lib（フォルダごと）

| フォルダ | 宣言 |
|---|---:|
| `Lib.Weil.Construction` | 320 |
| `Lib.ClassField.Places` | 251 |
| `Lib.Adelic.FiniteAdeles` | 191 |
| `Lib.Weil.MixedModel` | 177 |
| `Lib.CM.Integrality` | 174 |
| `Lib.CM.Sigma` | 152 |
| `Lib.GLn.SchurModule` | 144 |
| `Lib.Weil.HeisenbergRepresentation` | 123 |
| `Lib.General.NumberTheory` | 121 |
| `Lib.ClassField.GaloisCohomology` | 120 |
| `Lib.Weil.ThetaExpansions` | 111 |
| `Lib.Adelic.Unitary` | 103 |
| `Lib.General.LinearAlgebra` | 100 |
| `Lib.ClassField.Global` | 95 |
| `Lib.Shimura.ComplexTheta` | 86 |

