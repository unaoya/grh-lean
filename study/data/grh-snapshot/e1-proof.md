## grh-snapshot：① の証明（New の部分）

根 `New.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（New.UpperBound.Kernels.JetConjugateBounds:874）。閉包：New の宣言 245（定理 174、行数の合計 2727）、Lib の宣言 3221、New のモジュール：`Derivatives.FormalGroup.CMCurve`、`Derivatives.Vacuum.AdelicRepresentatives`、`Derivatives.Vacuum.CMConstants`、`Derivatives.Vacuum.IntegralVacuumCore`、`Derivatives.Vacuum.ShortVectors`、`Derivatives.Vacuum.TightFrames`、`Foundation.Fields.PrimeDecomposition`、`Foundation.Fields.WeilData`、`Reduction.Data.AdmissibleDataCore`、`Reduction.Data.FieldsAndPlaces`、`UpperBound.Kernels.JetConjugateBounds`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["AdelicRepresentatives：準備"]
    d47["finAdeleRepresentativeModulo_spec"]
    d48["finAdeleVectorRepresentative_spec"]
  end
  subgraph s1["IntegralVacuumCore：The integral vacuum in rank one"]
    d10["exists_isThetaProduct_of_fourierRepresentatives"]
    d12["exists_smul_vac_eq_sum_of_fourierRepresentatives"]
    d23["norm_gal_torsion_value_le"]
    d37["vacuumBounds_of_fourierExpansion"]
    d52["_private.New.Derivatives.Vacuum.IntegralVacuumCore.0.New.Parameters.exists_isThetaProduct_cmCurve_and_vacuumExpansion"]
  end
  subgraph s2["IntegralVacuumCore：Integrality, bounds and nonvanishing of the values of θ°"]
    d21["norm_dataInner_self_le"]
  end
  subgraph s3["IntegralVacuumCore：Conjugates of the jets of the translates of one vector"]
    d4["IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq"]
    d7["exists_isJetConjugate_translates"]
    d11["exists_rational_translate_eq"]
    d13["finitePart_le_span_translates"]
    d20["map_zetaLinearSeries"]
    d22["norm_gal_periodFactor_div_mul_areaScale_sq"]
  end
  subgraph s4["ShortVectors：準備"]
    d41["QuadField.rationalPart_spec"]
    d50["realIntegerCoord_spec"]
  end
  subgraph s5["TightFrames：The lattice `𝔞₀` and the powers of `ζ`"]
    d16["isIntegral_relativeTrace"]
    d17["isTightFrame_pow"]
    d33["sum_mul_conj_mem_quadInt"]
  end
  subgraph s6["TightFrames：Jet series as Taylor series along lines"]
    d42["Space.eq_zero_of_jetSeries_eq_zero"]
    d43["Space.iteratedDeriv_integral_exp_mul_realVac"]
    d44["Space.jetSeries_eq_prod_of_entireTheta_smul"]
    d46["Space.taylor_line_eq_subst_jetSeries"]
    d49["mvPowerSeries_eq_of_forall_line"]
  end
  subgraph s7["TightFrames：Vectors built from sections along a tight frame"]
    d2["IsResolutionProduct.jetSeries_translate"]
    d3["IsResolutionProduct.norm_iota_apply_le_one"]
    d9["exists_isResolutionProduct_of_fourierRepresentatives"]
    d29["normalizedShift_prod_comp_of_mem_lattice"]
    d34["sum_pullForm_resolutionLinearForm_apply"]
  end
  subgraph s8["PrimeDecomposition：The different of E and an imaginary generator"]
    d6["differentIdeal_eq_span_and_adjoin_eq_top"]
    d18["map_differentIdeal_adjoin_eq_span"]
    d31["span_derivative_cyclotomic_dvd_differentIdeal"]
    d40["zetaFactorPhase_spec"]
  end
  subgraph s9["WeilData：The idele α and the Weil data of E"]
    d28["norm_zeta_sub_one_eq_one"]
    d35["v_alpha_mul_star_mul_relDifferentGen"]
    d36["v_neg_inv_sqrtNegDInE_mul_alpha_mul_star"]
    d38["valuation_map_relDifferentGen"]
    d39["zetaCorrectionUnit_spec"]
  end
  subgraph s10["WeilData：The number s₀ and the absolute values of its conjugates"]
    d15["ideleAbs_alpha_eq_prod"]
    d24["norm_gal_vacuumRoot"]
  end
  subgraph s11["JetConjugateBounds：Galois conjugation of jets as a semilinear map"]
    d0["IsJetConjugation.map_apply_finVec"]
    d1["IsJetConjugation.norm_map_intVacuum_le"]
    d5["archSquaredLength_spec"]
    d8["exists_isJetConjugation"]
    d27["norm_omega_vac_le"]
    d30["one_le_norm_archCoords_sub"]
    d45["Space.map_selfDualAddChar_of_isJetConjugate"]
  end
  subgraph s12["JetConjugateBounds：Archimedean bounds for jets"]
    d14["hasConjugateGrowth_schurCoeffPoly"]
    d19["map_jet_eq_integral"]
    d25["norm_jet_le_of_isVacuumCombination"]
    d26["norm_jet_translate_le"]
    d32[["sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"]]
    d51["sqrt_prod_pow_le_exp"]
  end
  d0 --> d36
  d0 --> d39
  d1 --> d0
  d1 --> d21
  d1 --> d27
  d1 --> d37
  d1 --> d52
  d2 --> d36
  d2 --> d39
  d2 --> d44
  d3 --> d33
  d4 --> d20
  d5 --> d16
  d5 --> d36
  d5 --> d39
  d5 --> d50
  d6 --> d31
  d7 --> d4
  d7 --> d11
  d7 --> d13
  d7 --> d22
  d7 --> d52
  d8 --> d7
  d8 --> d45
  d9 --> d3
  d9 --> d29
  d9 --> d34
  d10 --> d2
  d10 --> d9
  d10 --> d17
  d11 --> d36
  d11 --> d39
  d11 --> d48
  d13 --> d36
  d13 --> d39
  d14 --> d51
  d15 --> d35
  d16 --> d6
  d17 --> d36
  d17 --> d39
  d19 --> d36
  d19 --> d39
  d20 --> d36
  d20 --> d39
  d21 --> d36
  d21 --> d39
  d22 --> d24
  d24 --> d15
  d24 --> d36
  d24 --> d39
  d24 --> d40
  d25 --> d26
  d26 --> d1
  d26 --> d8
  d26 --> d19
  d27 --> d30
  d30 --> d5
  d31 --> d18
  d32 --> d14
  d32 --> d25
  d33 --> d16
  d33 --> d36
  d33 --> d39
  d34 --> d36
  d34 --> d39
  d35 --> d38
  d36 --> d35
  d37 --> d23
  d37 --> d36
  d37 --> d39
  d38 --> d6
  d39 --> d28
  d42 --> d46
  d44 --> d46
  d44 --> d49
  d45 --> d42
  d46 --> d43
  d48 --> d47
  d50 --> d41
  d52 --> d10
  d52 --> d12
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。15 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 192 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `finAdeleRepresentativeModulo_spec` | Derivatives.Vacuum.AdelicRepresentatives:36 | thm | 18 | The error is integral and multiplying by the modulus recovers the difference. |
| `finAdeleVectorRepresentative_spec` | Derivatives.Vacuum.AdelicRepresentatives:63 | thm | 17 | The coordinatewise congruence representative lies in the given neighborhood. |
| `norm_gal_torsion_value_le` | Derivatives.Vacuum.IntegralVacuumCore:61 | thm | 18 | The theta function `θ` of the CM lattice `cmCurve` (the lattice `Ω₀ 𝓞_K`, `Ω₀ = cmPeriod`) is the translate of its sigma function by a point of order two, normalised to `θ 0 = 1`. |
| `exists_smul_vac_eq_sum_of_fourierRepresentatives` | Derivatives.Vacuum.IntegralVacuumCore:86 | thm | 34 | Expand the vacuum with representatives already used for the theta product. |
| `exists_isThetaProduct_of_fourierRepresentatives` | Derivatives.Vacuum.IntegralVacuumCore:202 | thm | 29 | Use the given period representatives when constructing the theta product. |
| `_private.New.Derivatives.Vacuum.IntegralVacuumCore.0.New.Parameters.exists_isThetaProduct_cmCurve_and_vacuumExpansion` | Derivatives.Vacuum.IntegralVacuumCore:268 | thm | 23 | The rank-one normalization and the conjugation argument can use the same period representatives for the CM theta product and its vacuum expansion. |
| `vacuumBounds_of_fourierExpansion` | Derivatives.Vacuum.IntegralVacuumCore:307 | thm | 56 | A supplied Fourier expansion proves integrality and the conjugate bound for its scale. |
| `norm_dataInner_self_le` | Derivatives.Vacuum.IntegralVacuumCore:511 | thm | 20 | Let a vector `f` of a standard space be read as the function `f y = θ(ϱ(y) f)` of an adelic vector `y`, with `θ` the theta functional. |
| `norm_gal_periodFactor_div_mul_areaScale_sq` | Derivatives.Vacuum.IntegralVacuumCore:566 | thm | 21 | Let `cmCurve` be the CM lattice `cmPeriod 𝓞_K` and `galConjugate σ` its conjugate by `σ`, with `E = P.E s`, `K = K P` and `d = P.d`. |
| `finitePart_le_span_translates` | Derivatives.Vacuum.IntegralVacuumCore:592 | thm | 15 | Let `V` be a space and `F` a vector of `𝒮 V`. |
| `map_zetaLinearSeries` | Derivatives.Vacuum.IntegralVacuumCore:608 | thm | 24 | The series `zetaLinearSeries Ω c k j` is the linear form `Ω / q₁ / areaScale * c * ∑ w, conj (Φ w ζᵏ) * z (w, j)` in the variables `z`, the sum being over the infinite places `w` of `E = P.E s`. |
| `exists_rational_translate_eq` | Derivatives.Vacuum.IntegralVacuumCore:633 | thm | 27 | Let `F` be a vector of the finite part, `β` a finite adele of `K` and, for each `x ∈ K`, `U x` a neighbourhood of `β x`. |
| `IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq` | Derivatives.Vacuum.IntegralVacuumCore:661 | thm | 28 | Let `F` be a theta product for `cmCurve` with period `cmPeriod` and level `e`, and `F'` one for the conjugate curve by `σ` with period `Ω` and level `e'`. |
| `exists_isJetConjugate_translates` | Derivatives.Vacuum.IntegralVacuumCore:696 | thm | 60 | For each automorphism `σ` of `ℂ` over `K` there is a finite adele `B σ` of `E` such that every standard space `V` has a vector `F` of the finite part with `θ F = 1`, whose translates `ϱ(finVec x) F` span the finite part, and, for each `σ`,  |
| `QuadField.rationalPart_spec` | Derivatives.Vacuum.ShortVectors:143 | thm | 18 | Let `d` be a prime with `d ≡ 7 mod 8`. |
| `realIntegerCoord_spec` | Derivatives.Vacuum.ShortVectors:165 | thm | 16 | Let `d` be a prime with `d ≡ 7 mod 8`. |
| `isIntegral_relativeTrace` | Derivatives.Vacuum.TightFrames:208 | thm | 18 | If `z P'(ζ)` is integral, where `P'(ζ) = relDifferentGen` generates the different of `E / K`, then the trace of `z` from `E` to `K` is an integer of `K`. |
| `sum_mul_conj_mem_quadInt` | Derivatives.Vacuum.TightFrames:231 | thm | 27 | Let `x`, `y` in the CM field `E = P.E s` lie in `𝔞₀ = E ∩ α Ô`: the finite adeles `finiteImage id x = α⁻¹ x` and `finiteImage id y = α⁻¹ y`, with `α = P.α s`, lie in the ring `Ô E` of integral adeles. |
| `isTightFrame_pow` | Derivatives.Vacuum.TightFrames:400 | thm | 17 | Orthogonality of characters: for parameters `P : Parameters`, `s : ℕ` and a primitive `q₁`-th root of unity `z` of `E = P.E s`, with `q₁ = P.q₁ s`, the powers `z ^ i`, `0 ≤ i < q₁`, are a tight frame of length `q₁` with all multiplicities ` |
| `Space.iteratedDeriv_integral_exp_mul_realVac` | Derivatives.Vacuum.TightFrames:449 | thm | 34 | Differentiation under the integral: for `f` in the Schwartz space `𝒮 V` of the hermitian space `V : Space E n 1` over the CM field `E` and a continuous conjugate-linear form `L`, the `k`-th derivative at `0` of `t ↦ ∫ exp (t * L w) * g w` i |
| `Space.taylor_line_eq_subst_jetSeries` | Derivatives.Vacuum.TightFrames:486 | thm | 37 | Let `V` be a hermitian space with all signs `1` and let `f` lie in `V.finitePart`, the span of the translates of the vacuum under the finite Heisenberg operators. |
| `Space.eq_zero_of_jetSeries_eq_zero` | Derivatives.Vacuum.TightFrames:524 | thm | 15 | For `V : Space E n 1` (all signs `1`), `f` in `V.finitePart` and `a ≠ 0`: if `V.jetSeries a f`, the Taylor series at `0` of `z ↦ V.entireTheta f (a • z)`, vanishes, then `f = 0`. |
| `mvPowerSeries_eq_of_forall_line` | Derivatives.Vacuum.TightFrames:551 | thm | 20 | Two power series over `ℂ` in finitely many variables are equal if their restrictions `rename (fun _ ↦ ()) (rescale v S)` to the line spanned by `v` agree for every vector `v`. |
| `Space.jetSeries_eq_prod_of_entireTheta_smul` | Derivatives.Vacuum.TightFrames:575 | thm | 36 | Let `V` have all signs `1`, so that `xᴴJx` is the identity at the infinite places. |
| `IsResolutionProduct.jetSeries_translate` | Derivatives.Vacuum.TightFrames:712 | thm | 25 | Let `V` be a standard space, `C` a lattice in `ℂ` with complex multiplication by the integers of `K`, and `F` the resolution product of the entire functions `f i`: for every rational vector `γ`, the function `entireTheta F'` of the translat |
| `IsResolutionProduct.norm_iota_apply_le_one` | Derivatives.Vacuum.TightFrames:738 | thm | 42 | Let `δ δ̄ = N ≠ 0` for an integer `δ` of `K`, and let `b δ̄` lie in the lattice `C.Λ`. |
| `sum_pullForm_resolutionLinearForm_apply` | Derivatives.Vacuum.TightFrames:784 | thm | 28 | Let `w` be a tight frame of length `M` with multiplicities `m`: each `α⁻¹ * w j` is integral, where `α = P.α s` is the finite idele of the Weil data, and `∑ j, m j * Φ σ (w j) * conj (Φ τ (w j)) = M δ_{σ τ}`, where `Φ` is the CM type. |
| `normalizedShift_prod_comp_of_mem_lattice` | Derivatives.Vacuum.TightFrames:814 | thm | 24 | Let each `f i` be a section of degree `m i.1` of `C`: twisted translation `C.twistedTranslate (m i.1) l` by a period `l` multiplies it by `C.multiplier l ^ m i.1`. |
| `exists_isResolutionProduct_of_fourierRepresentatives` | Derivatives.Vacuum.TightFrames:841 | thm | 79 | Reconstruct the product using the two representative systems at the same period. |
| `map_differentIdeal_adjoin_eq_span` | Foundation.Fields.PrimeDecomposition:171 | thm | 25 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. |
| `span_derivative_cyclotomic_dvd_differentIdeal` | Foundation.Fields.PrimeDecomposition:197 | thm | 17 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity, and `y` the value at `z` of the derivative of the cyclotomic polynomial of level `q₁`. |
| `differentIdeal_eq_span_and_adjoin_eq_top` | Foundation.Fields.PrimeDecomposition:215 | thm | 15 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. |
| `zetaFactorPhase_spec` | Foundation.Fields.PrimeDecomposition:314 | thm | 37 | Each explicitly phased factor is real and its phase has norm one. |
| `valuation_map_relDifferentGen` | Foundation.Fields.WeilData:218 | thm | 18 | For every injective ring endomorphism `f` of `𝓞 (P.E s)` and every finite place `w` of `E = P.E s`, the elements `f (P.relDifferentGen s)` and `P.relDifferentGen s` have the same `w`-adic valuation. |
| `v_alpha_mul_star_mul_relDifferentGen` | Foundation.Fields.WeilData:308 | thm | 22 | Let `α = P.α s` be the finite idele of `E` whose component is `1 / P'(ζ)` at the places dividing `betaKInE = (1 + √-d) / 2` and `1` elsewhere. |
| `norm_zeta_sub_one_eq_one` | Foundation.Fields.WeilData:358 | thm | 15 | For the chosen primitive `q₁`-th root of unity `ζ` of `E = K(ζ)`, the element `ζ - 1` has norm `1` over `K`. |
| `zetaCorrectionUnit_spec` | Foundation.Fields.WeilData:390 | thm | 29 | For parameters `P` and a level `s`, every root of unity of the CM field `E = P.E s = K(ζ)`, with `K = ℚ(√-d)`, is `δ / δ̄` for a unit `δ` of norm `1` over `K`. |
| `v_neg_inv_sqrtNegDInE_mul_alpha_mul_star` | Foundation.Fields.WeilData:420 | thm | 22 | Let `α = P.α s` be the finite idele of `E` whose component is `1 / P'(ζ)` at the places dividing `betaKInE = (1 + √-d) / 2` and `1` elsewhere. |
| `ideleAbs_alpha_eq_prod` | Foundation.Fields.WeilData:504 | thm | 17 | The idele norm of the finite idele `α = P.α s`, extended by `1` at infinity, is the product of the absolute values of the generator `relDifferentGen` of the different of `E/K` at all infinite places `v` of `E` (the type `P.Φ s`). |
| `norm_gal_vacuumRoot` | Foundation.Fields.WeilData:522 | thm | 37 | Let `E = K(ζ)` with `K = ℚ(√-d)`, and let `f` be the number of infinite places of `E`. |
| `Space.map_selfDualAddChar_of_isJetConjugate` | UpperBound.Kernels.JetConjugateBounds:95 | thm | 51 | The Galois law of the additive character `selfDualAddChar` of the finite adeles, from the standard space `V = stdSpace E Unit` of rank one. |
| `exists_isJetConjugation` | UpperBound.Kernels.JetConjugateBounds:168 | thm | 65 | Galois conjugates of jets. |
| `IsJetConjugation.map_apply_finVec` | UpperBound.Kernels.JetConjugateBounds:257 | thm | 19 | Let `V` be a hermitian space over `E P s`, a cyclotomic extension of `K P = ℚ(√-d)`, and let `𝒮 V` be the Banach space of functions on adelic vectors on which the Heisenberg group acts. |
| `archSquaredLength_spec` | UpperBound.Kernels.JetConjugateBounds:332 | thm | 40 | Let `W` be a definite hermitian space over `E` (all signs `+1`), given by a matrix `J` over `E` and a point `x ∈ GL_n(𝔸)` with `xᴴ J x = 1`. |
| `one_le_norm_archCoords_sub` | UpperBound.Kernels.JetConjugateBounds:373 | thm | 20 | Let `W` be a definite hermitian space (all signs `+1`) over `E = P.E s`, a cyclotomic extension of `ℚ(√-d)`, given by a matrix `J` over `E` and a point `x ∈ GL_n(𝔸)` with `xᴴ J x = 1`. |
| `norm_omega_vac_le` | UpperBound.Kernels.JetConjugateBounds:414 | thm | 54 | In a definite space, given by a hermitian matrix and a point, the values of the vacuum moved by the Weil operator `ω g` are bounded by `exp ((2 d + 6) (q₁ n + 1)²)`, uniformly in `g` and in the argument. |
| `IsJetConjugation.norm_map_intVacuum_le` | UpperBound.Kernels.JetConjugateBounds:471 | thm | 56 | Let `V` be a standard space of rank `n` (all signs `+1`, the point the identity matrix), and let the `σ`-semilinear map `L` conjugate jets by `σ` at the scale `t`, scaling finite translations by `b`. |
| `map_jet_eq_integral` | UpperBound.Kernels.JetConjugateBounds:596 | thm | 29 | Conjugates of jets as Gaussian integrals, on a space `V` whose signs `homSigns 1 1` are all `+1`. |
| `norm_jet_translate_le` | UpperBound.Kernels.JetConjugateBounds:626 | thm | 53 | Cauchy's estimate for the jets of one finite translate `ϱ(x) ω(g) (intVacuum V)` of the integral vacuum `intVacuum V` of a standard space `V` (all signs `+1`, the point the identity matrix), at scale `c * P.jetScale s`. |
| `norm_jet_le_of_isVacuumCombination` | UpperBound.Kernels.JetConjugateBounds:739 | thm | 57 | Size of jets. |
| `sqrt_prod_pow_le_exp` | UpperBound.Kernels.JetConjugateBounds:797 | thm | 28 | Let `L > 0`, `u` and `R` be real numbers, and let `(τ, i)` run over `Φ × I` for a finite type `Φ` and a finite set `I` of natural numbers. |
| `hasConjugateGrowth_schurCoeffPoly` | UpperBound.Kernels.JetConjugateBounds:838 | thm | 35 | Growth of the matrix coefficients `z ↦ y ⬝ᵥ schur κ z *ᵥ ξ` of the Schur matrix of a lift weight `κ`. |
| `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` | UpperBound.Kernels.JetConjugateBounds:874 | thm | 39 | Size of Schur jets. |

Lib の入り口：New の宣言が直接使う Lib の宣言 407。フォルダごと：`Lib.Weil.Construction`（73）、`Lib.General.NumberTheory`（52）、`Lib.Adelic.FiniteAdeles`（42）、`Lib.Weil.ThetaExpansions`（32）、`Lib.CM.Sigma`（21）、`Lib.Weil.DualPair`（20）、`Lib.Adelic.Unitary`（17）、`Lib.Weil.HeisenbergRepresentation`（13）、`Lib.Shimura.ComplexTheta`（11）、`Lib.General.Algebra`（10）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `map_star_complex` | Lib.General.NumberTheory.NumberFieldEmbeddings:104 | 6 |
| `Space.IsStd.signs_eq_one` | Lib.Adelic.Unitary.StandardSpaces:23 | 5 |
| `Space.rho_finVec_mem_finitePart` | Lib.Weil.Construction.VacuumProjections:797 | 5 |
| `QuadField.sqrtNegD_coe` | Lib.General.NumberTheory.ImaginaryQuadraticField:108 | 5 |
| `PlaceEmbedding.mk_Φ` | Lib.General.NumberTheory.NumberFieldEmbeddings:67 | 4 |
| `rootDiscr_pos` | Lib.General.NumberTheory.EmbeddingsAndDifferent:87 | 4 |
| `Space.projReal_eq_self_of_mem_finitePart` | Lib.Weil.Construction.VacuumProjections:801 | 3 |
| `Space.rho_finVec_rho_finVec` | Lib.Weil.Construction.VacuumProjections:95 | 3 |
| `Space.smul_apply` | Lib.Weil.Construction.AdelicRepresentation:1040 | 3 |
| `mem_Ô` | Lib.Adelic.FiniteAdeles.Basic:142 | 3 |
| `algebraMap_mem_Ô` | Lib.Adelic.FiniteAdeles.Basic:546 | 3 |
| `toAdele_apply_snd` | Lib.Adelic.FiniteAdeles.Basic:85 | 3 |
| `toAdele_apply_fst` | Lib.Adelic.FiniteAdeles.Basic:85 | 3 |
| `Space.isLocallyConstant_rho_finVec` | Lib.Weil.Construction.VacuumProjections:816 | 3 |
| `Heisenberg.norm_eq_one` | Lib.Weil.HeisenbergRepresentation.HeisenbergModel:95 | 3 |

