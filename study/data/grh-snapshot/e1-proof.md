## grh-snapshot：① の証明（New の部分）

根 `New.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（New.UpperBound.Kernels.JetConjugatesAndBounds:865）。閉包：New の宣言 235（定理 172、行数の合計 2655）、Lib の宣言 3157、New のモジュール：`Derivatives.Vacuum.IntegralVacuum`、`Derivatives.Vacuum.ShortVectors`、`Derivatives.Vacuum.TightFrames`、`Foundation.Fields.PrimeDecomposition`、`Foundation.Fields.WeilData`、`Reduction.Data.AdmissibleData`、`Reduction.Data.FieldsAndPlaces`、`UpperBound.Kernels.JetConjugatesAndBounds`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["IntegralVacuum：The integral vacuum in rank one"]
    d11["exists_isThetaProduct"]
    d13["exists_smul_vac_eq_sum"]
    d24["norm_gal_torsion_value_le"]
    d38["vacuumBoundConst_spec"]
  end
  subgraph s1["IntegralVacuum：Integrality, bounds and nonvanishing of the values of θ°"]
    d22["norm_dataInner_self_le"]
  end
  subgraph s2["IntegralVacuum：Conjugates of the jets of the translates of one vector"]
    d5["IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq"]
    d8["exists_isJetConjugate_translates"]
    d12["exists_rational_translate_eq"]
    d14["finitePart_le_span_translates"]
    d21["map_zetaLinearSeries"]
    d23["norm_gal_periodFactor_div_mul_areaScale_sq"]
  end
  subgraph s3["ShortVectors：準備"]
    d42["QuadField.rationalPart_spec"]
    d49["realIntegerCoord_spec"]
  end
  subgraph s4["TightFrames：The lattice `𝔞₀` and the powers of `ζ`"]
    d17["isIntegral_relativeTrace"]
    d18["isTightFrame_pow"]
    d34["sum_mul_conj_mem_quadInt"]
  end
  subgraph s5["TightFrames：Jet series as Taylor series along lines"]
    d43["Space.eq_zero_of_jetSeries_eq_zero"]
    d44["Space.iteratedDeriv_integral_exp_mul_realVac"]
    d45["Space.jetSeries_eq_prod_of_entireTheta_smul"]
    d47["Space.taylor_line_eq_subst_jetSeries"]
    d48["mvPowerSeries_eq_of_forall_line"]
  end
  subgraph s6["TightFrames：Vectors built from sections along a tight frame"]
    d3["IsResolutionProduct.jetSeries_translate"]
    d4["IsResolutionProduct.norm_iota_apply_le_one"]
    d10["exists_isResolutionProduct_of_isTightFrame"]
    d30["normalizedShift_prod_comp_of_mem_lattice"]
    d35["sum_pullForm_resolutionLinearForm_apply"]
  end
  subgraph s7["PrimeDecomposition：The different of E and an imaginary generator"]
    d7["differentIdeal_eq_span_and_adjoin_eq_top"]
    d19["map_differentIdeal_adjoin_eq_span"]
    d32["span_derivative_cyclotomic_dvd_differentIdeal"]
    d41["zetaFactorPhase_spec"]
  end
  subgraph s8["WeilData：The idele α and the Weil data of E"]
    d29["norm_zeta_sub_one_eq_one"]
    d36["v_alpha_mul_star_mul_relDifferentGen"]
    d37["v_neg_inv_sqrtNegDInE_mul_alpha_mul_star"]
    d39["valuation_map_relDifferentGen"]
    d40["zetaCorrectionUnit_spec"]
  end
  subgraph s9["WeilData：The number s₀ and the absolute values of its conjugates"]
    d16["ideleAbs_alpha_eq_prod"]
    d25["norm_gal_vacuumRoot"]
  end
  subgraph s10["JetConjugatesAndBounds：Galois conjugation of jets as a semilinear map"]
    d0["IsJetConjugation.exists_map_schrodingerOp"]
    d1["IsJetConjugation.map_apply_finVec"]
    d2["IsJetConjugation.norm_map_intVacuum_le"]
    d6["archSquaredLength_spec"]
    d9["exists_isJetConjugation"]
    d28["norm_omega_vac_le"]
    d31["one_le_norm_archCoords_sub"]
    d46["Space.map_selfDualAddChar_of_isJetConjugate"]
  end
  subgraph s11["JetConjugatesAndBounds：Archimedean bounds for jets"]
    d15["hasConjugateGrowth_schurCoeffPoly"]
    d20["map_jet_eq_integral"]
    d26["norm_jet_le_of_isVacuumCombination"]
    d27["norm_jet_translate_le"]
    d33[["sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"]]
    d50["sqrt_prod_pow_le_exp"]
  end
  d0 --> d25
  d0 --> d43
  d1 --> d37
  d1 --> d40
  d2 --> d0
  d2 --> d1
  d2 --> d22
  d2 --> d28
  d2 --> d38
  d3 --> d37
  d3 --> d40
  d3 --> d45
  d4 --> d34
  d5 --> d21
  d6 --> d17
  d6 --> d37
  d6 --> d40
  d6 --> d49
  d7 --> d32
  d8 --> d5
  d8 --> d11
  d8 --> d12
  d8 --> d13
  d8 --> d14
  d8 --> d23
  d9 --> d8
  d9 --> d46
  d10 --> d4
  d10 --> d30
  d10 --> d35
  d11 --> d3
  d11 --> d10
  d11 --> d18
  d12 --> d37
  d12 --> d40
  d14 --> d37
  d14 --> d40
  d15 --> d50
  d16 --> d36
  d17 --> d7
  d18 --> d37
  d18 --> d40
  d20 --> d37
  d20 --> d40
  d21 --> d37
  d21 --> d40
  d22 --> d37
  d22 --> d40
  d23 --> d25
  d25 --> d16
  d25 --> d37
  d25 --> d40
  d25 --> d41
  d26 --> d27
  d27 --> d2
  d27 --> d9
  d27 --> d20
  d28 --> d31
  d31 --> d6
  d32 --> d19
  d33 --> d15
  d33 --> d26
  d34 --> d17
  d34 --> d37
  d34 --> d40
  d35 --> d37
  d35 --> d40
  d36 --> d39
  d37 --> d36
  d38 --> d11
  d38 --> d13
  d38 --> d24
  d39 --> d7
  d40 --> d29
  d43 --> d47
  d45 --> d47
  d45 --> d48
  d46 --> d43
  d47 --> d44
  d49 --> d42
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。15 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 184 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `norm_gal_torsion_value_le` | Derivatives.Vacuum.IntegralVacuum:60 | thm | 21 | The theta function `θ` of the CM lattice `cmCurve` (the lattice `Ω₀ 𝓞_K`, `Ω₀ = cmPeriod`) is the translate of its sigma function by a point of order two, normalised to `θ 0 = 1`. |
| `exists_smul_vac_eq_sum` | Derivatives.Vacuum.IntegralVacuum:82 | thm | 29 | Let `E` be a CM field with Weil data (the element `ȷ`, the idele `α` and the splitting character that define the Weil representation), let `V` be standard and let `δ` be integral (in the finite adelic integers `Ô E`) with `δ δ̄ = N ≠ 0`. |
| `exists_isThetaProduct` | Derivatives.Vacuum.IntegralVacuum:173 | thm | 24 | Let `V` be standard and let `C` be a CM lattice of area `｜Ω｜² √d / 2` that contains a multiple `Ω e`. |
| `vacuumBoundConst_spec` | Derivatives.Vacuum.IntegralVacuum:244 | thm | 53 | The fixed vacuum bound admits a nonzero scale in each rank-one space. |
| `norm_dataInner_self_le` | Derivatives.Vacuum.IntegralVacuum:435 | thm | 20 | Let a vector `f` of a standard space be read as the function `f y = θ(ϱ(y) f)` of an adelic vector `y`, with `θ` the theta functional. |
| `norm_gal_periodFactor_div_mul_areaScale_sq` | Derivatives.Vacuum.IntegralVacuum:490 | thm | 21 | Let `cmCurve` be the CM lattice `cmPeriod 𝓞_K` and `galConjugate σ` its conjugate by `σ`, with `E = P.E s`, `K = K P` and `d = P.d`. |
| `finitePart_le_span_translates` | Derivatives.Vacuum.IntegralVacuum:516 | thm | 15 | Let `V` be a space and `F` a vector of `𝒮 V`. |
| `map_zetaLinearSeries` | Derivatives.Vacuum.IntegralVacuum:532 | thm | 24 | The series `zetaLinearSeries Ω c k j` is the linear form `Ω / q₁ / areaScale * c * ∑ w, conj (Φ w ζᵏ) * z (w, j)` in the variables `z`, the sum being over the infinite places `w` of `E = P.E s`. |
| `exists_rational_translate_eq` | Derivatives.Vacuum.IntegralVacuum:557 | thm | 23 | Let `F` be a vector of the finite part, `β` a finite adele of `K` and, for each `x ∈ K`, `U x` a neighbourhood of `β x`. |
| `IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq` | Derivatives.Vacuum.IntegralVacuum:581 | thm | 28 | Let `F` be a theta product for `cmCurve` with period `cmPeriod` and level `e`, and `F'` one for the conjugate curve by `σ` with period `Ω` and level `e'`. |
| `exists_isJetConjugate_translates` | Derivatives.Vacuum.IntegralVacuum:612 | thm | 63 | For each automorphism `σ` of `ℂ` over `K` there is a finite adele `B σ` of `E` such that every standard space `V` has a vector `F` of the finite part with `θ F = 1`, whose translates `ϱ(finVec x) F` span the finite part, and, for each `σ`,  |
| `QuadField.rationalPart_spec` | Derivatives.Vacuum.ShortVectors:143 | thm | 18 | Let `d` be a prime with `d ≡ 7 mod 8`. |
| `realIntegerCoord_spec` | Derivatives.Vacuum.ShortVectors:165 | thm | 16 | Let `d` be a prime with `d ≡ 7 mod 8`. |
| `isIntegral_relativeTrace` | Derivatives.Vacuum.TightFrames:205 | thm | 18 | If `z P'(ζ)` is integral, where `P'(ζ) = relDifferentGen` generates the different of `E / K`, then the trace of `z` from `E` to `K` is an integer of `K`. |
| `sum_mul_conj_mem_quadInt` | Derivatives.Vacuum.TightFrames:228 | thm | 27 | Let `x`, `y` in the CM field `E = P.E s` lie in `𝔞₀ = E ∩ α Ô`: the finite adeles `finiteImage id x = α⁻¹ x` and `finiteImage id y = α⁻¹ y`, with `α = P.α s`, lie in the ring `Ô E` of integral adeles. |
| `isTightFrame_pow` | Derivatives.Vacuum.TightFrames:395 | thm | 17 | Orthogonality of characters: for parameters `P : Parameters`, `s : ℕ` and a primitive `q₁`-th root of unity `z` of `E = P.E s`, with `q₁ = P.q₁ s`, the powers `z ^ i`, `0 ≤ i < q₁`, are a tight frame of length `q₁` with all multiplicities ` |
| `Space.iteratedDeriv_integral_exp_mul_realVac` | Derivatives.Vacuum.TightFrames:444 | thm | 34 | Differentiation under the integral: for `f` in the Schwartz space `𝒮 V` of the hermitian space `V : Space E n 1` over the CM field `E` and a continuous conjugate-linear form `L`, the `k`-th derivative at `0` of `t ↦ ∫ exp (t * L w) * g w` i |
| `Space.taylor_line_eq_subst_jetSeries` | Derivatives.Vacuum.TightFrames:481 | thm | 37 | Let `V` be a hermitian space with all signs `1` and let `f` lie in `V.finitePart`, the span of the translates of the vacuum under the finite Heisenberg operators. |
| `Space.eq_zero_of_jetSeries_eq_zero` | Derivatives.Vacuum.TightFrames:519 | thm | 15 | For `V : Space E n 1` (all signs `1`), `f` in `V.finitePart` and `a ≠ 0`: if `V.jetSeries a f`, the Taylor series at `0` of `z ↦ V.entireTheta f (a • z)`, vanishes, then `f = 0`. |
| `mvPowerSeries_eq_of_forall_line` | Derivatives.Vacuum.TightFrames:546 | thm | 20 | Two power series over `ℂ` in finitely many variables are equal if their restrictions `rename (fun _ ↦ ()) (rescale v S)` to the line spanned by `v` agree for every vector `v`. |
| `Space.jetSeries_eq_prod_of_entireTheta_smul` | Derivatives.Vacuum.TightFrames:570 | thm | 36 | Let `V` have all signs `1`, so that `xᴴJx` is the identity at the infinite places. |
| `IsResolutionProduct.jetSeries_translate` | Derivatives.Vacuum.TightFrames:707 | thm | 25 | Let `V` be a standard space, `C` a lattice in `ℂ` with complex multiplication by the integers of `K`, and `F` the resolution product of the entire functions `f i`: for every rational vector `γ`, the function `entireTheta F'` of the translat |
| `IsResolutionProduct.norm_iota_apply_le_one` | Derivatives.Vacuum.TightFrames:733 | thm | 40 | Let `δ δ̄ = N ≠ 0` for an integer `δ` of `K`, and let `b δ̄` lie in the lattice `C.Λ`. |
| `sum_pullForm_resolutionLinearForm_apply` | Derivatives.Vacuum.TightFrames:777 | thm | 28 | Let `w` be a tight frame of length `M` with multiplicities `m`: each `α⁻¹ * w j` is integral, where `α = P.α s` is the finite idele of the Weil data, and `∑ j, m j * Φ σ (w j) * conj (Φ τ (w j)) = M δ_{σ τ}`, where `Φ` is the CM type. |
| `normalizedShift_prod_comp_of_mem_lattice` | Derivatives.Vacuum.TightFrames:807 | thm | 24 | Let each `f i` be a section of degree `m i.1` of `C`: twisted translation `C.twistedTranslate (m i.1) l` by a period `l` multiplies it by `C.multiplier l ^ m i.1`. |
| `exists_isResolutionProduct_of_isTightFrame` | Derivatives.Vacuum.TightFrames:834 | thm | 89 | Let `V` be a standard space (signs `1`, point the identity). |
| `map_differentIdeal_adjoin_eq_span` | Foundation.Fields.PrimeDecomposition:171 | thm | 25 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. |
| `span_derivative_cyclotomic_dvd_differentIdeal` | Foundation.Fields.PrimeDecomposition:197 | thm | 17 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity, and `y` the value at `z` of the derivative of the cyclotomic polynomial of level `q₁`. |
| `differentIdeal_eq_span_and_adjoin_eq_top` | Foundation.Fields.PrimeDecomposition:215 | thm | 15 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. |
| `zetaFactorPhase_spec` | Foundation.Fields.PrimeDecomposition:314 | thm | 38 | Each explicitly phased factor is real and its phase has norm one. |
| `valuation_map_relDifferentGen` | Foundation.Fields.WeilData:214 | thm | 18 | For every injective ring endomorphism `f` of `𝓞 (P.E s)` and every finite place `w` of `E = P.E s`, the elements `f (P.relDifferentGen s)` and `P.relDifferentGen s` have the same `w`-adic valuation. |
| `v_alpha_mul_star_mul_relDifferentGen` | Foundation.Fields.WeilData:304 | thm | 22 | Let `α = P.α s` be the finite idele of `E` whose component is `1 / P'(ζ)` at the places dividing `betaKInE = (1 + √-d) / 2` and `1` elsewhere. |
| `norm_zeta_sub_one_eq_one` | Foundation.Fields.WeilData:354 | thm | 15 | For the chosen primitive `q₁`-th root of unity `ζ` of `E = K(ζ)`, the element `ζ - 1` has norm `1` over `K`. |
| `zetaCorrectionUnit_spec` | Foundation.Fields.WeilData:389 | thm | 29 | For parameters `P` and a level `s`, every root of unity of the CM field `E = P.E s = K(ζ)`, with `K = ℚ(√-d)`, is `δ / δ̄` for a unit `δ` of norm `1` over `K`. |
| `v_neg_inv_sqrtNegDInE_mul_alpha_mul_star` | Foundation.Fields.WeilData:419 | thm | 22 | Let `α = P.α s` be the finite idele of `E` whose component is `1 / P'(ζ)` at the places dividing `betaKInE = (1 + √-d) / 2` and `1` elsewhere. |
| `ideleAbs_alpha_eq_prod` | Foundation.Fields.WeilData:503 | thm | 17 | The idele norm of the finite idele `α = P.α s`, extended by `1` at infinity, is the product of the absolute values of the generator `relDifferentGen` of the different of `E/K` at all infinite places `v` of `E` (the type `P.Φ s`). |
| `norm_gal_vacuumRoot` | Foundation.Fields.WeilData:521 | thm | 39 | Let `E = K(ζ)` with `K = ℚ(√-d)`, and let `f` be the number of infinite places of `E`. |
| `Space.map_selfDualAddChar_of_isJetConjugate` | UpperBound.Kernels.JetConjugatesAndBounds:94 | thm | 47 | The Galois law of the additive character `selfDualAddChar` of the finite adeles, from the standard space `V = stdSpace E Unit` of rank one. |
| `exists_isJetConjugation` | UpperBound.Kernels.JetConjugatesAndBounds:142 | thm | 69 | Galois conjugates of jets. |
| `IsJetConjugation.map_apply_finVec` | UpperBound.Kernels.JetConjugatesAndBounds:235 | thm | 19 | Let `V` be a hermitian space over `E P s`, a cyclotomic extension of `K P = ℚ(√-d)`, and let `𝒮 V` be the Banach space of functions on adelic vectors on which the Heisenberg group acts. |
| `IsJetConjugation.exists_map_schrodingerOp` | UpperBound.Kernels.JetConjugatesAndBounds:255 | thm | 23 | Let `V` be a standard hermitian space over `E P s`, a cyclotomic extension of `K P = ℚ(√-d)`. |
| `archSquaredLength_spec` | UpperBound.Kernels.JetConjugatesAndBounds:307 | thm | 40 | Let `W` be a definite hermitian space over `E` (all signs `+1`), given by a matrix `J` over `E` and a point `x ∈ GL_n(𝔸)` with `xᴴ J x = 1`. |
| `one_le_norm_archCoords_sub` | UpperBound.Kernels.JetConjugatesAndBounds:348 | thm | 20 | Let `W` be a definite hermitian space (all signs `+1`) over `E = P.E s`, a cyclotomic extension of `ℚ(√-d)`, given by a matrix `J` over `E` and a point `x ∈ GL_n(𝔸)` with `xᴴ J x = 1`. |
| `norm_omega_vac_le` | UpperBound.Kernels.JetConjugatesAndBounds:389 | thm | 54 | In a definite space, given by a hermitian matrix and a point, the values of the vacuum moved by the Weil operator `ω g` are bounded by `exp ((2 d + 6) (q₁ n + 1)²)`, uniformly in `g` and in the argument. |
| `IsJetConjugation.norm_map_intVacuum_le` | UpperBound.Kernels.JetConjugatesAndBounds:446 | thm | 52 | Let `V` be a standard space of rank `n` (all signs `+1`, the point the identity matrix), and let the `σ`-semilinear map `L` conjugate jets by `σ` at the scale `t`, scaling finite translations by `b`. |
| `map_jet_eq_integral` | UpperBound.Kernels.JetConjugatesAndBounds:587 | thm | 29 | Conjugates of jets as Gaussian integrals, on a space `V` whose signs `homSigns 1 1` are all `+1`. |
| `norm_jet_translate_le` | UpperBound.Kernels.JetConjugatesAndBounds:617 | thm | 53 | Cauchy's estimate for the jets of one finite translate `ϱ(x) ω(g) (intVacuum V)` of the integral vacuum `intVacuum V` of a standard space `V` (all signs `+1`, the point the identity matrix), at scale `c * P.jetScale s`. |
| `norm_jet_le_of_isVacuumCombination` | UpperBound.Kernels.JetConjugatesAndBounds:730 | thm | 57 | Size of jets. |
| `sqrt_prod_pow_le_exp` | UpperBound.Kernels.JetConjugatesAndBounds:788 | thm | 28 | Let `L > 0`, `u` and `R` be real numbers, and let `(τ, i)` run over `Φ × I` for a finite type `Φ` and a finite set `I` of natural numbers. |
| `hasConjugateGrowth_schurCoeffPoly` | UpperBound.Kernels.JetConjugatesAndBounds:829 | thm | 35 | Growth of the matrix coefficients `z ↦ y ⬝ᵥ schur κ z *ᵥ ξ` of the Schur matrix of a lift weight `κ`. |
| `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` | UpperBound.Kernels.JetConjugatesAndBounds:865 | thm | 39 | Size of Schur jets. |

Lib の入り口：New の宣言が直接使う Lib の宣言 397。フォルダごと：`Lib.Weil.Construction`（105）、`Lib.Adelic.Adeles`（50）、`Lib.General.NumberTheory`（48）、`Lib.CM.Sigma`（21）、`Lib.Adelic.Unitary`（20）、`Lib.Weil.DualPair`（18）、`Lib.General.Analysis`（12）、`Lib.GLn.SchurModule`（11）、`Lib.Shimura.ComplexTheta`（11）、`Lib.ClassField.Places`（11）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `Space.IsStd.signs_eq_one` | Lib.Adelic.Unitary.StandardSpaces:19 | 6 |
| `map_star_complex` | Lib.General.NumberTheory.NumberFieldEmbeddings:104 | 6 |
| `Space.rho_finVec_mem_finitePart` | Lib.Weil.Construction.VacuumProjections:800 | 5 |
| `QuadField.sqrtNegD_coe` | Lib.General.NumberTheory.ImaginaryQuadraticField:108 | 5 |
| `PlaceEmbedding.mk_Φ` | Lib.General.NumberTheory.NumberFieldEmbeddings:67 | 4 |
| `rootDiscr_pos` | Lib.General.NumberTheory.EmbeddingsAndDifferent:87 | 4 |
| `Space.projReal_eq_self_of_mem_finitePart` | Lib.Weil.Construction.VacuumProjections:804 | 3 |
| `Space.rho_finVec_rho_finVec` | Lib.Weil.Construction.VacuumProjections:95 | 3 |
| `Space.smul_apply` | Lib.Weil.Construction.AdelicRepresentation:1027 | 3 |
| `Space.vacElem_mem_finitePart` | Lib.Weil.Construction.VacuumProjections:784 | 3 |
| `mem_Ô` | Lib.Adelic.Adeles.Basic:162 | 3 |
| `algebraMap_mem_Ô` | Lib.Adelic.Adeles.Basic:661 | 3 |
| `toAdele_apply_snd` | Lib.Adelic.Adeles.Basic:87 | 3 |
| `toAdele_apply_fst` | Lib.Adelic.Adeles.Basic:87 | 3 |
| `Space.isLocallyConstant_rho_finVec` | Lib.Weil.Construction.VacuumProjections:819 | 3 |

