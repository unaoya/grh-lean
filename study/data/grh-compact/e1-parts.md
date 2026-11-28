## grh-compact：① アルキメデス的な jet の大きさの部品

根 `norm_jet_le_of_isAdmissibleComb`（Rows.MemberKernels:42、47 行）。Crude bounds for σ-conjugates of jets of ω(g,h)f, g, h finite, f a combination of translated vacua of size B: at most B_L·A·e^w along Q if ｜σQ(z)｜ ≤ A·e^{w+LR} on balls of squared radius (2L+2)R·e^u, u = log(｜σc｜²/Ω); likewise an operator b

閉包：New の宣言 107（行数 646）、Lib の宣言 2147。

### 根が直接使う部品

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `exists_semilinear_isJetConjugate` | Curve.ConjugatesOfJets:157 | 69 | 101 | 580 | 1996 | 42 | 1197 | `Lib.Weil.Construction`（299）、`Lib.Weil.MixedModel`（139）、`Lib.CM.Sigma`（118）、`Lib.Shimura.Uniformisation`（79） | Conjugates of jets. |
| `norm_map_psi₀` | Curve.FrameSections:79 | 3 | 59 | 203 | 799 | 0 | 0 |  |  |
| `exists_algEquiv_norm_eq` | Rows.MemberKernels:37 | 4 | 6 | 18 | 15 | 1 | 0 |  |  |
| `IsAdmissibleCoeffs.size_le` | Seesaw.LatticeAndTorsionDefs:38 | 1 | 3 | 11 | 0 | 3 | 0 |  |  |

主張の材料（直接使う定義・構造体）：`E`、`IsAdmissibleCoeffs`、`IsAdmissibleComb`、`K`、`N₀`、`N₁`、`Parameters`、`bigOmega`、`c`、`intVacuum`、`jetScale`、`placePerm`、`towerDeg`、`vacuumScale`、`Φ`

直接使う Lib の定理（閉包の大きい順）：`Space.jet_jetSeries_eq_theta`（Weil.Construction.DataProduct、閉包 735）、`Space.theta_integrated`（Weil.Fock.RealData、閉包 715）、`Space.omega_mem_finitePart`（Weil.Construction.FinitePart、閉包 701）、`Space.ω_ϱ`（Weil.Construction.PairDefs、閉包 584）、`Space.vacElem_mem_finitePart`（Weil.Construction.FinitePart、閉包 320）、`Space.rho_finVec_mem_finitePart`（Weil.Construction.FinitePart、閉包 266）、`AutChar.HasWeight.norm_map_eq_one`（ClassField.HeckeCharacter.CharacterConjugates、閉包 144）、`weylNormSq_schur_le`（Adelic.CuspForms.DeltaForms、閉包 130）

### 部品 `exists_semilinear_isJetConjugate` の部品

（Curve.ConjugatesOfJets:157、69 行。閉包：New 101、Lib 1996）

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `norm_intVacuum_le` | Curve.IntegralVacuum:74 | 7 | 92 | 481 | 1865 | 2 | 215 | `Lib.Weil.MixedModel`（103）、`Lib.Weil.Construction`（27）、`Lib.Adelic.Witt`（19）、`Lib.Adelic.Unitary`（15） | For a standard space V of rank ｜n｜, a finite adelic vector x and σ ∈ Aut(ℂ/K): ｜σ(κ₀^{｜n｜}·vac(x))｜ (x read in V_𝔸 by `finVec`) ≤ exp(C·N₁²)^{｜n｜}, with C the constant chosen from `Parameters.exists_isJetConjugate_generator`. |
| `exists_intVacuum_ne_zero` | Curve.IntegralVacuum:97 | 2 | 93 | 478 | 1652 | 1 | 0 |  |  |
| `kappa₀_ne_zero` | Curve.IntegralVacuum:62 | 2 | 90 | 468 | 1649 | 0 | 0 |  | The scaling factor κ₀ of the vacuum, attached to the parameters P and s, is nonzero. |
| `exists_isJetConjugate_generator` | Curve.ConjugateGenerator:22 | 64 | 88 | 462 | 1649 | 0 | 0 |  | Some C and, for each s, adeles b_σ serve all standard V of rank n: some c ≠ 0 makes the values of c·vac integral, with K-conjugates ≤ e^{CN₁²n}; translates of some F ∈ 𝒲_f, θF = 1, span 𝒲_f; and σT_per ϱ(x)F = T_t ϱ(b_σx)F′ (places permuted |
| `norm_dataInner_le` | Curve.IntegralVacuum:90 | 6 | 59 | 206 | 1240 | 0 | 0 |  |  |
| `jetScale_ne_zero` | Curve.ConjugateGenerator:17 | 4 | 71 | 263 | 1075 | 1 | 0 |  | The scale per of the derivatives is non-zero, for all parameters and every s. |
| `Space.eq_zero_of_jetSeries_eq_zero` | Curve.FrameSections:42 | 5 | 2 | 24 | 793 | 1 | 0 |  |  |
| `N₁_mul_α_mem` | Data.WeilDataOfE:219 | 2 | 34 | 97 | 61 | 1 | 0 |  |  |
| `card_infinitePlace_E` | Data.Different:166 | 5 | 31 | 90 | 61 | 0 | 0 |  | The number of infinite places of E is 3^c 2^s φ(N₀), where 3^c 2^s = `towerDeg` s and φ is Euler's totient function. |
| `phi_algebraMap` | Data.Different:148 | 1 | 24 | 55 | 50 | 0 | 0 |  |  |
| `bigOmega_pos` | Curve.ConjugateGenerator:13 | 3 | 13 | 31 | 10 | 1 | 0 |  | The real number Ω = `Parameters.bigOmega` attached to the parameters P and the exponent s is positive. |
| `coe_sqrtNegDInE` | Data.Different:276 | 2 | 11 | 26 | 7 | 0 | 0 |  |  |

主張の材料（直接使う定義・構造体）：`E`、`K`、`N₀`、`N₁`、`Parameters`、`bigOmega`、`c`、`d`、`intVacuum`、`jetScale`、`placePerm`、`sqrtNegDInE`、`towerDeg`、`vacuumScale`、`α`

直接使う Lib の定理（閉包の大きい順）：`Space.semilinear_intertwines_weil`（CM.Reciprocity.SemilinearWeilLaw、閉包 744）、`Space.constantCoeff_jetSeries`（Weil.Construction.ConjugateJetDefs、閉包 733）、`Space.θ_ϱ`（Weil.Construction.PairDefs、閉包 709）、`Space.smul_apply`（Weil.Construction.PairDefs、閉包 707）、`Space.zero_apply`（Weil.Construction.PairDefs、閉包 707）、`Space.ϱ_apply`（Weil.Construction.PairDefs、閉包 707）、`Space.hasSum_dataInner`（Weil.Construction.PairDefs、閉包 704）、`Space.omega_mem_finitePart`（Weil.Construction.FinitePart、閉包 701）

### 閉包の Lib（フォルダごと）

| フォルダ | 宣言 |
|---|---:|
| `Lib.Weil.Construction` | 308 |
| `Lib.Adelic.Adeles` | 249 |
| `Lib.ClassField.Places` | 199 |
| `Lib.Weil.MixedModel` | 139 |
| `Lib.CM.Sigma` | 118 |
| `Lib.General.Groups` | 106 |
| `Lib.General.LinearAlgebra` | 97 |
| `Lib.GLn.SchurModule` | 84 |
| `Lib.Shimura.Uniformisation` | 79 |
| `Lib.ClassField.GaloisCohomology` | 76 |
| `Lib.General.NumberTheory` | 70 |
| `Lib.Adelic.Unitary` | 69 |
| `Lib.General.Algebra` | 65 |
| `Lib.ClassField.HeckeL` | 55 |
| `Lib.Weil.Fock` | 44 |

