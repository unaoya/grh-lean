## grh-compact：④ 鋭さの部品

根 `depth_indicator_jet`（Rows.GluedFormTheta:27、117 行）。Let w(σ) ≤ m_σ ≤ w(σ) + x^42.

閉包：New の宣言 240（行数 1430）、Lib の宣言 2000。

### 根が直接使う部品

| 部品 | 場所 | 行数 | 閉包の New | その行数 | 閉包の Lib | この部品だけの New | この部品だけの Lib | この部品だけの Lib のフォルダ | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `norm_intVacuum_le` | Curve.IntegralVacuum:74 | 7 | 92 | 481 | 1865 | 2 | 215 | `Lib.Weil.MixedModel`（103）、`Lib.Weil.Construction`（27）、`Lib.Adelic.Witt`（19）、`Lib.Adelic.Unitary`（15） | For a standard space V of rank ｜n｜, a finite adelic vector x and σ ∈ Aut(ℂ/K): ｜σ(κ₀^{｜n｜}·vac(x))｜ (x read in V_𝔸 by `finVec`) ≤ exp(C·N₁²)^{｜n｜}, with C the constant chosen from `Parameters.exists_isJetConjugate_generator`. |
| `exists_isFrobPacking` | Curve.DepthPairs:31 | 62 | 184 | 739 | 1653 | 35 | 2 | `Lib.General.NumberTheory`（2） | Let w(σ) ≤ n_σ ≤ w(σ) + x^42, p prime, (p/d) ≠ 1, L = F(p) + ∑v_p(`Data.depthLossInt`). |
| `nominalWeight_add_le` | Data.Weights:23 | 5 | 143 | 590 | 1649 | 0 | 0 |  | At every infinite place σ of E, the nominal weight w(σ) = `Data.nominalWeight` σ satisfies w(σ) + x⁴² ≤ 2b. |
| `hasLogBound_f` | Data.Magnitudes:154 | 3 | 125 | 554 | 1649 | 2 | 0 |  | `x¹¹ ≤ f ≤ e^c x¹¹ (log b)^{1/5}`. |
| `le_of_hasLogBound` | Data.Magnitudes:119 | 3 | 100 | 518 | 1649 | 0 | 0 |  | If ｜F｜ ≤ exp l, exp l' ≤ G and l < l', then F ≤ G. |
| `piG_ne_zero` | Seesaw.IndexTypes:50 | 1 | 99 | 510 | 1649 | 2 | 0 |  |  |
| `scale` | Data.AdmissibleData:29 | 1 | 97 | 508 | 1649 | 0 | 0 |  |  |
| `g_modEq_one` | Data.AdmissibleData:39 | 1 | 96 | 507 | 1649 | 1 | 0 |  |  |
| `norm_piG` | Data.AdmissibleData:43 | 1 | 96 | 507 | 1649 | 0 | 0 |  |  |
| `exists_intVacuum_ne_zero` | Curve.IntegralVacuum:97 | 2 | 93 | 478 | 1652 | 2 | 2 | `Lib.Adelic.QuotientMeasure`（1）、`Lib.Weil.Construction`（1） |  |
| `g_prime` | Data.AdmissibleData:38 | 1 | 95 | 506 | 1649 | 0 | 0 |  |  |
| `hasLogBound_add` | Data.Magnitudes:65 | 2 | 95 | 510 | 1649 | 0 | 0 |  |  |
| `hasLogBound_mul` | Data.Magnitudes:63 | 1 | 95 | 509 | 1649 | 0 | 0 |  |  |
| `hasLogBound_natCast` | Data.Magnitudes:53 | 2 | 95 | 510 | 1649 | 0 | 0 |  |  |
| `c_ge` | Data.Magnitudes:21 | 2 | 90 | 470 | 1649 | 0 | 0 |  |  |
| `kappa₀_ne_zero` | Curve.IntegralVacuum:62 | 2 | 90 | 468 | 1649 | 0 | 0 |  | The scaling factor κ₀ of the vacuum, attached to the parameters P and s, is nonzero. |
| `exists_isJetConjugate_generator` | Curve.ConjugateGenerator:22 | 64 | 88 | 462 | 1649 | 0 | 0 |  | Some C and, for each s, adeles b_σ serve all standard V of rank n: some c ≠ 0 makes the values of c·vac integral, with K-conjugates ≤ e^{CN₁²n}; translates of some F ∈ 𝒲_f, θF = 1, span 𝒲_f; and σT_per ϱ(x)F = T_t ϱ(b_σx)F′ (places permuted |
| `exists_finitePart_of_isTightFrame` | Curve.FrameSections:83 | 44 | 65 | 298 | 1544 | 0 | 0 |  | For V standard, (w, m) a tight frame of length M, δδ̄ = N ≠ 0, a ∈ Λ, area(C) = ｜a｜²M√d/(2N): a product of degree-m_i monomials at (a/δ̄)w_i†z_k comes from some F ∈ 𝒲_f, compatibly with rational translations (theta values, Taylor series), i |
| `exists_hasLargeSplit_of_pairs` | Curve.DepthPairs:96 | 51 | 82 | 595 | 1083 | 11 | 8 | `Lib.General.Algebra`（6）、`Lib.CM.LocalHeight`（1）、`Lib.General.LinearAlgebra`（1） | Let (p/d) ≠ 1, Θ in `Parameters.thetaProducts` (δ = r = 1, one copy), Θ(0) = 1, Θ carried by one copy and Θ⁻¹ by five (`IsCarriedBy`), (i, y) admissible for n (`IsFrobPacking`). |
| `exists_isTightFrame` | Curve.TightFrameExists:87 | 62 | 71 | 331 | 1083 | 2 | 0 |  | Tight frames: for m ≥ (dN₁)⁶(R + 1) and ι: ℂ → ℂ_p there is a finite tight frame (v_i) of length m with multiplicities c_i ≥ R (`IsTightFrame`) in which, for some i, ι(s₁·conj τ(v_i)) is a p-adic unit at every place τ; s₁ = `Parameters.peri |
| `norm_iota_periodFactor_eq_one` | Curve.TightFrameExists:52 | 4 | 66 | 235 | 1080 | 0 | 0 |  |  |
| `norm_periodFactor_mul_conj_le_one` | Curve.TightFrameExists:45 | 4 | 66 | 235 | 1079 | 1 | 1 | `Lib.ClassField.Places`（1） |  |
| `norm_map_psi₀` | Curve.FrameSections:79 | 3 | 59 | 203 | 799 | 0 | 0 |  |  |
| `CMLattice.katz_divisibility_limit` | Curve.KatzDivisibility:11 | 32 | 5 | 199 | 354 | 1 | 4 | `Lib.CM.LocalHeight`（3）、`Lib.General.Algebra`（1） | A limit to Katz's divisibility of jets (superadditivity). |
| `omega₀_mem_cmCurve_lattice` | Curve.FrameSections:75 | 3 | 8 | 23 | 164 | 0 | 0 |  | The period Ω₀ lies in the lattice of the CM datum 𝓔 (`Parameters.cmCurve`). |
| `latticeModule_cmCurve` | Curve.FrameSections:72 | 2 | 7 | 20 | 164 | 0 | 0 |  |  |
| `exists_algEquiv_norm_eq` | Rows.MemberKernels:37 | 4 | 6 | 18 | 15 | 1 | 0 |  |  |
| `chiK_eq_one_of_dvd` | Data.Different:54 | 5 | 10 | 29 | 4 | 0 | 0 |  | Every prime p dividing N₁ = 3^c 2^s N₀ has χ_K(p) = (p/d) = 1, so it splits in K = ℚ(√−d). |
| `chiK_eq_one_of_modEq_one` | Data.WeilDataOfE:137 | 1 | 8 | 19 | 3 | 1 | 0 |  |  |

主張の材料（直接使う定義・構造体）：`Data`、`E`、`E`、`IsFrobPacking`、`K`、`N₀`、`N₁`、`Parameters`、`areaScale`、`b`、`bigOmega`、`b₂`、`c`、`cmCurve`、`d`、`depthLossInt`、`f`、`forcedPart`、`g`、`gProd`、`intVacuum`、`jetScale`、`k`、`localAsk`、`logB`、`logX`、`logX₁`、`m`、`nominalWeight`、`periodFactor`、`piG`、`piGBar`、`placeOfInt`、`placePerm`、`s`、`thetaProducts`、`towerDeg`、`vacuumScale`、`x`、`Φ`、`Φ`、`Ω₀`

直接使う Lib の定理（閉包の大きい順）：`Space.ϱ_apply`（Weil.Construction.PairDefs、閉包 707）、`Space.smul_apply`（Weil.Construction.PairDefs、閉包 707）、`exists_heis_vacElem_eq_sum_modDatum`（Weil.Lift.Staircase、閉包 425）、`modDatum_vacVector`（Weil.Lift.Staircase、閉包 359）、`CMLattice.exists_log_theta`（CM.KroneckerLimit.LogTheta、閉包 295）、`Space.rho_finVec`（Weil.Construction.Projections、閉包 257）、`CMLattice.monomialSection_eq`（CM.Sigma.PadicSeriesDefs、閉包 174）、`CMLattice.isSeriesGenerator_translatedWpDeriv`（CM.LocalHeight.IntegralParameter、閉包 165）

### 閉包の Lib（フォルダごと）

| フォルダ | 宣言 |
|---|---:|
| `Lib.Weil.Construction` | 290 |
| `Lib.Adelic.Adeles` | 246 |
| `Lib.ClassField.Places` | 207 |
| `Lib.Weil.MixedModel` | 157 |
| `Lib.CM.Sigma` | 118 |
| `Lib.General.Groups` | 106 |
| `Lib.General.LinearAlgebra` | 89 |
| `Lib.Shimura.Uniformisation` | 79 |
| `Lib.ClassField.GaloisCohomology` | 76 |
| `Lib.General.NumberTheory` | 76 |
| `Lib.Adelic.Unitary` | 68 |
| `Lib.ClassField.HeckeL` | 55 |
| `Lib.CM.LocalHeight` | 53 |
| `Lib.General.Analysis` | 42 |
| `Lib.General.Algebra` | 41 |

