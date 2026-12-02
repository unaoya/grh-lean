## grh-snapshot：① の証明（New の部分）

根 `New.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（New.JetEstimates.Kernels.GaloisJetBounds:316）。閉包：New の宣言 246（定理 178、行数の合計 2768）、Lib の宣言 3221、New のモジュール：`JetEstimates.Kernels.GaloisJetBounds`、`NumberTheory.Fields.PrimeDecomposition`、`NumberTheory.Fields.WeilData`、`Setting.AdmissibleData`、`Setting.CMConstants.CMCurve`、`Setting.CMConstants.VacuumCMConstants`、`Setting.FieldsAndPlaces`、`ThetaFunction.Vacuum.AdelicRepresentatives`、`ThetaFunction.Vacuum.GaloisConjugation`、`ThetaFunction.Vacuum.IntegralVacuum`、`ThetaFunction.Vacuum.ShortVectors`、`ThetaFunction.Vacuum.TightFrames`、`ThetaFunction.Vacuum.VacuumCombinations`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["GaloisJetBounds：準備"]
    d18["hasConjugateGrowth_schurCoeffPoly"]
    d24["map_jet_eq_integral"]
    d30["norm_jet_le_of_isVacuumCombination"]
    d31["norm_jet_translate_le"]
    d37[["sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"]]
    d57["sqrt_prod_pow_le_exp"]
  end
  subgraph s1["PrimeDecomposition：The different of E and an imaginary generator"]
    d8["differentIdeal_eq_span_and_adjoin_eq_top"]
    d23["map_differentIdeal_adjoin_eq_span"]
    d36["span_derivative_cyclotomic_dvd_differentIdeal"]
    d46["zetaFactorPhase_spec"]
  end
  subgraph s2["WeilData：The idele α and the Weil data of E"]
    d33["norm_zeta_sub_one_eq_one"]
    d40["v_alpha_mul_star_mul_relDifferentGen"]
    d41["v_neg_inv_sqrtNegDInE_mul_alpha_mul_star"]
    d43["valuation_map_relDifferentGen"]
    d44["zetaCorrectionUnit_spec"]
  end
  subgraph s3["WeilData：The number s₀ and the absolute values of its conjugates"]
    d19["ideleAbs_alpha_eq_prod"]
    d29["norm_gal_vacuumRoot"]
  end
  subgraph s4["FieldsAndPlaces：The parameters q₀, d, the field E and its group Φ of infinite places"]
    d7["chiK_eq_one_of_dvd"]
    d9["dvd_d_add_one_div_four_of_dvd_q₁"]
    d20["irreducible_cyclotomic"]
  end
  subgraph s5["FieldsAndPlaces：Roots of unity of E and norms to K"]
    d45["zetaExponent_spec"]
  end
  subgraph s6["AdelicRepresentatives：準備"]
    d53["finAdeleRepresentativeModulo_spec"]
    d54["finAdeleVectorRepresentative_spec"]
  end
  subgraph s7["GaloisConjugation：準備"]
    d0["IsJetConjugation.exists_map_schrodingerOp"]
    d1["IsJetConjugation.map_apply_finVec"]
    d2["IsJetConjugation.norm_map_intVacuum_le"]
    d6["archSquaredLength_spec"]
    d11["exists_isJetConjugation"]
    d32["norm_omega_vac_le"]
    d35["one_le_norm_archCoords_sub"]
    d51["Space.map_selfDualAddChar_of_isJetConjugate"]
  end
  subgraph s8["IntegralVacuum：The integral vacuum in rank one"]
    d13["exists_isThetaProduct_of_fourierRepresentatives"]
    d15["exists_smul_vac_eq_sum"]
    d16["exists_smul_vac_eq_sum_of_fourierRepresentatives"]
    d28["norm_gal_torsion_value_le"]
    d42["vacuumBounds_of_fourierExpansion"]
  end
  subgraph s9["IntegralVacuum：Integrality, bounds and nonvanishing of the values of θ°"]
    d26["norm_dataInner_self_le"]
  end
  subgraph s10["IntegralVacuum：Conjugates of the jets of the translates of one vector"]
    d5["IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq"]
    d10["exists_isJetConjugate_translates"]
    d14["exists_rational_translate_eq"]
    d17["finitePart_le_span_translates"]
    d25["map_zetaLinearSeries"]
    d27["norm_gal_periodFactor_div_mul_areaScale_sq"]
  end
  subgraph s11["ShortVectors：準備"]
    d47["QuadField.rationalPart_spec"]
    d56["realIntegerCoord_spec"]
  end
  subgraph s12["TightFrames：The lattice `𝔞₀` and the powers of `ζ`"]
    d21["isIntegral_relativeTrace"]
    d22["isTightFrame_pow"]
    d38["sum_mul_conj_mem_quadInt"]
  end
  subgraph s13["TightFrames：Jet series as Taylor series along lines"]
    d48["Space.eq_zero_of_jetSeries_eq_zero"]
    d49["Space.iteratedDeriv_integral_exp_mul_realVac"]
    d50["Space.jetSeries_eq_prod_of_entireTheta_smul"]
    d52["Space.taylor_line_eq_subst_jetSeries"]
    d55["mvPowerSeries_eq_of_forall_line"]
  end
  subgraph s14["TightFrames：Vectors built from sections along a tight frame"]
    d3["IsResolutionProduct.jetSeries_translate"]
    d4["IsResolutionProduct.norm_iota_apply_le_one"]
    d12["exists_isResolutionProduct_of_fourierRepresentatives"]
    d34["normalizedShift_prod_comp_of_mem_lattice"]
    d39["sum_pullForm_resolutionLinearForm_apply"]
  end
  d0 --> d29
  d0 --> d48
  d1 --> d41
  d1 --> d44
  d2 --> d0
  d2 --> d1
  d2 --> d13
  d2 --> d15
  d2 --> d26
  d2 --> d32
  d2 --> d42
  d3 --> d41
  d3 --> d44
  d3 --> d50
  d4 --> d38
  d5 --> d25
  d6 --> d21
  d6 --> d41
  d6 --> d44
  d6 --> d56
  d7 --> d9
  d8 --> d36
  d10 --> d5
  d10 --> d13
  d10 --> d14
  d10 --> d15
  d10 --> d17
  d10 --> d27
  d11 --> d10
  d11 --> d51
  d12 --> d4
  d12 --> d34
  d12 --> d39
  d13 --> d3
  d13 --> d12
  d13 --> d22
  d14 --> d41
  d14 --> d44
  d14 --> d54
  d15 --> d16
  d17 --> d41
  d17 --> d44
  d18 --> d57
  d19 --> d40
  d20 --> d7
  d21 --> d8
  d22 --> d41
  d22 --> d44
  d24 --> d41
  d24 --> d44
  d25 --> d41
  d25 --> d44
  d26 --> d41
  d26 --> d44
  d27 --> d29
  d29 --> d19
  d29 --> d41
  d29 --> d44
  d29 --> d46
  d30 --> d31
  d31 --> d2
  d31 --> d11
  d31 --> d24
  d32 --> d35
  d33 --> d20
  d35 --> d6
  d36 --> d7
  d36 --> d23
  d37 --> d18
  d37 --> d30
  d38 --> d21
  d38 --> d41
  d38 --> d44
  d39 --> d41
  d39 --> d44
  d40 --> d43
  d41 --> d40
  d42 --> d28
  d42 --> d41
  d42 --> d44
  d43 --> d8
  d44 --> d33
  d44 --> d45
  d45 --> d20
  d48 --> d52
  d50 --> d52
  d50 --> d55
  d51 --> d48
  d52 --> d49
  d54 --> d53
  d56 --> d47
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。15 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 188 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `map_jet_eq_integral` | JetEstimates.Kernels.GaloisJetBounds:72 | thm | 29 | Conjugates of jets as Gaussian integrals, on a space `V` whose signs `homSigns 1 1` are all `+1`. |
| `norm_jet_translate_le` | JetEstimates.Kernels.GaloisJetBounds:102 | thm | 53 | Cauchy's estimate for the jets of one finite translate `ϱ(x) ω(g) (intVacuum V)` of the integral vacuum `intVacuum V` of a standard space `V` (all signs `+1`, the point the identity matrix), at scale `c * P.jetScale s`. |
| `norm_jet_le_of_isVacuumCombination` | JetEstimates.Kernels.GaloisJetBounds:176 | thm | 62 | Size of jets. |
| `sqrt_prod_pow_le_exp` | JetEstimates.Kernels.GaloisJetBounds:239 | thm | 28 | Let `L > 0`, `u` and `R` be real numbers, and let `(τ, i)` run over `Φ × I` for a finite type `Φ` and a finite set `I` of natural numbers. |
| `hasConjugateGrowth_schurCoeffPoly` | JetEstimates.Kernels.GaloisJetBounds:280 | thm | 35 | Growth of the matrix coefficients `z ↦ y ⬝ᵥ schur κ z *ᵥ ξ` of the Schur matrix of a lift weight `κ`. |
| `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` | JetEstimates.Kernels.GaloisJetBounds:316 | thm | 39 | Size of Schur jets. |
| `map_differentIdeal_adjoin_eq_span` | NumberTheory.Fields.PrimeDecomposition:171 | thm | 25 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. |
| `span_derivative_cyclotomic_dvd_differentIdeal` | NumberTheory.Fields.PrimeDecomposition:197 | thm | 17 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity, and `y` the value at `z` of the derivative of the cyclotomic polynomial of level `q₁`. |
| `differentIdeal_eq_span_and_adjoin_eq_top` | NumberTheory.Fields.PrimeDecomposition:215 | thm | 15 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. |
| `zetaFactorPhase_spec` | NumberTheory.Fields.PrimeDecomposition:314 | thm | 37 | Each explicitly phased factor is real and its phase has norm one. |
| `valuation_map_relDifferentGen` | NumberTheory.Fields.WeilData:218 | thm | 18 | For every injective ring endomorphism `f` of `𝓞 (P.E s)` and every finite place `w` of `E = P.E s`, the elements `f (P.relDifferentGen s)` and `P.relDifferentGen s` have the same `w`-adic valuation. |
| `v_alpha_mul_star_mul_relDifferentGen` | NumberTheory.Fields.WeilData:308 | thm | 22 | Let `α = P.α s` be the finite idele of `E` whose component is `1 / P'(ζ)` at the places dividing `betaKInE = (1 + √-d) / 2` and `1` elsewhere. |
| `norm_zeta_sub_one_eq_one` | NumberTheory.Fields.WeilData:358 | thm | 15 | For the chosen primitive `q₁`-th root of unity `ζ` of `E = K(ζ)`, the element `ζ - 1` has norm `1` over `K`. |
| `zetaCorrectionUnit_spec` | NumberTheory.Fields.WeilData:390 | thm | 29 | For parameters `P` and a level `s`, every root of unity of the CM field `E = P.E s = K(ζ)`, with `K = ℚ(√-d)`, is `δ / δ̄` for a unit `δ` of norm `1` over `K`. |
| `v_neg_inv_sqrtNegDInE_mul_alpha_mul_star` | NumberTheory.Fields.WeilData:420 | thm | 22 | Let `α = P.α s` be the finite idele of `E` whose component is `1 / P'(ζ)` at the places dividing `betaKInE = (1 + √-d) / 2` and `1` elsewhere. |
| `ideleAbs_alpha_eq_prod` | NumberTheory.Fields.WeilData:504 | thm | 17 | The idele norm of the finite idele `α = P.α s`, extended by `1` at infinity, is the product of the absolute values of the generator `relDifferentGen` of the different of `E/K` at all infinite places `v` of `E` (the type `P.Φ s`). |
| `norm_gal_vacuumRoot` | NumberTheory.Fields.WeilData:522 | thm | 37 | Let `E = K(ζ)` with `K = ℚ(√-d)`, and let `f` be the number of infinite places of `E`. |
| `dvd_d_add_one_div_four_of_dvd_q₁` | Setting.FieldsAndPlaces:119 | thm | 18 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d ≡ q₀/2 - 1 mod q₀`. |
| `chiK_eq_one_of_dvd` | Setting.FieldsAndPlaces:144 | thm | 19 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d ≡ q₀/2 - 1 mod q₀`. |
| `irreducible_cyclotomic` | Setting.FieldsAndPlaces:211 | thm | 25 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d`, and let `s` be a natural number. |
| `zetaExponent_spec` | Setting.FieldsAndPlaces:493 | thm | 32 | For parameters `P : Parameters` and a level `s` (both implicit), every root of unity `y` (element of finite order) of the field `P.E s` is a power `ζ P s ^ k` with `k < P.q₁ s`. |
| `finAdeleRepresentativeModulo_spec` | ThetaFunction.Vacuum.AdelicRepresentatives:36 | thm | 18 | The error is integral and multiplying by the modulus recovers the difference. |
| `finAdeleVectorRepresentative_spec` | ThetaFunction.Vacuum.AdelicRepresentatives:63 | thm | 17 | The coordinatewise congruence representative lies in the given neighborhood. |
| `Space.map_selfDualAddChar_of_isJetConjugate` | ThetaFunction.Vacuum.GaloisConjugation:48 | thm | 51 | The Galois law of the additive character `selfDualAddChar` of the finite adeles, from the standard space `V = stdSpace E Unit` of rank one. |
| `exists_isJetConjugation` | ThetaFunction.Vacuum.GaloisConjugation:100 | thm | 71 | Galois conjugates of jets. |
| `IsJetConjugation.map_apply_finVec` | ThetaFunction.Vacuum.GaloisConjugation:195 | thm | 19 | Let `V` be a hermitian space over `E P s`, a cyclotomic extension of `K P = ℚ(√-d)`, and let `𝒮 V` be the Banach space of functions on adelic vectors on which the Heisenberg group acts. |
| `IsJetConjugation.exists_map_schrodingerOp` | ThetaFunction.Vacuum.GaloisConjugation:215 | thm | 26 | Let `V` be a standard hermitian space over `E P s`, a cyclotomic extension of `K P = ℚ(√-d)`. |
| `archSquaredLength_spec` | ThetaFunction.Vacuum.GaloisConjugation:265 | thm | 40 | Let `W` be a definite hermitian space over `E` (all signs `+1`), given by a matrix `J` over `E` and a point `x ∈ GL_n(𝔸)` with `xᴴ J x = 1`. |
| `one_le_norm_archCoords_sub` | ThetaFunction.Vacuum.GaloisConjugation:306 | thm | 20 | Let `W` be a definite hermitian space (all signs `+1`) over `E = P.E s`, a cyclotomic extension of `ℚ(√-d)`, given by a matrix `J` over `E` and a point `x ∈ GL_n(𝔸)` with `xᴴ J x = 1`. |
| `norm_omega_vac_le` | ThetaFunction.Vacuum.GaloisConjugation:347 | thm | 54 | In a definite space, given by a hermitian matrix and a point, the values of the vacuum moved by the Weil operator `ω g` are bounded by `exp ((2 d + 6) (q₁ n + 1)²)`, uniformly in `g` and in the argument. |
| `IsJetConjugation.norm_map_intVacuum_le` | ThetaFunction.Vacuum.GaloisConjugation:408 | thm | 51 | Let `V` be a standard space of rank `n` (all signs `+1`, the point the identity matrix), and let the `σ`-semilinear map `L` conjugate jets by `σ` at the scale `t`, scaling finite translations by `b`. |
| `norm_gal_torsion_value_le` | ThetaFunction.Vacuum.IntegralVacuum:61 | thm | 18 | The theta function `θ` of the CM lattice `cmCurve` (the lattice `Ω₀ 𝓞_K`, `Ω₀ = cmPeriod`) is the translate of its sigma function by a point of order two, normalised to `θ 0 = 1`. |
| `exists_smul_vac_eq_sum_of_fourierRepresentatives` | ThetaFunction.Vacuum.IntegralVacuum:86 | thm | 34 | Expand the vacuum with representatives already used for the theta product. |
| `exists_smul_vac_eq_sum` | ThetaFunction.Vacuum.IntegralVacuum:121 | thm | 19 | Let `E` be a CM field with Weil data (the element `ȷ`, the idele `α` and the splitting character that define the Weil representation), let `V` be standard and let `δ` be integral (in the finite adelic integers `Ô E`) with `δ δ̄ = N ≠ 0`. |
| `exists_isThetaProduct_of_fourierRepresentatives` | ThetaFunction.Vacuum.IntegralVacuum:202 | thm | 29 | Use the given period representatives when constructing the theta product. |
| `vacuumBounds_of_fourierExpansion` | ThetaFunction.Vacuum.IntegralVacuum:293 | thm | 56 | A supplied Fourier expansion proves integrality and the conjugate bound for its scale. |
| `norm_dataInner_self_le` | ThetaFunction.Vacuum.IntegralVacuum:497 | thm | 20 | Let a vector `f` of a standard space be read as the function `f y = θ(ϱ(y) f)` of an adelic vector `y`, with `θ` the theta functional. |
| `norm_gal_periodFactor_div_mul_areaScale_sq` | ThetaFunction.Vacuum.IntegralVacuum:552 | thm | 21 | Let `cmCurve` be the CM lattice `cmPeriod 𝓞_K` and `galConjugate σ` its conjugate by `σ`, with `E = P.E s`, `K = K P` and `d = P.d`. |
| `finitePart_le_span_translates` | ThetaFunction.Vacuum.IntegralVacuum:578 | thm | 15 | Let `V` be a space and `F` a vector of `𝒮 V`. |
| `map_zetaLinearSeries` | ThetaFunction.Vacuum.IntegralVacuum:594 | thm | 24 | The series `zetaLinearSeries Ω c k j` is the linear form `Ω / q₁ / areaScale * c * ∑ w, conj (Φ w ζᵏ) * z (w, j)` in the variables `z`, the sum being over the infinite places `w` of `E = P.E s`. |
| `exists_rational_translate_eq` | ThetaFunction.Vacuum.IntegralVacuum:619 | thm | 27 | Let `F` be a vector of the finite part, `β` a finite adele of `K` and, for each `x ∈ K`, `U x` a neighbourhood of `β x`. |
| `IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq` | ThetaFunction.Vacuum.IntegralVacuum:647 | thm | 28 | Let `F` be a theta product for `cmCurve` with period `cmPeriod` and level `e`, and `F'` one for the conjugate curve by `σ` with period `Ω` and level `e'`. |
| `exists_isJetConjugate_translates` | ThetaFunction.Vacuum.IntegralVacuum:682 | thm | 60 | For each automorphism `σ` of `ℂ` over `K` there is a finite adele `B σ` of `E` such that every standard space `V` has a vector `F` of the finite part with `θ F = 1`, whose translates `ϱ(finVec x) F` span the finite part, and, for each `σ`,  |
| `QuadField.rationalPart_spec` | ThetaFunction.Vacuum.ShortVectors:143 | thm | 18 | Let `d` be a prime with `d ≡ 7 mod 8`. |
| `realIntegerCoord_spec` | ThetaFunction.Vacuum.ShortVectors:165 | thm | 16 | Let `d` be a prime with `d ≡ 7 mod 8`. |
| `isIntegral_relativeTrace` | ThetaFunction.Vacuum.TightFrames:208 | thm | 18 | If `z P'(ζ)` is integral, where `P'(ζ) = relDifferentGen` generates the different of `E / K`, then the trace of `z` from `E` to `K` is an integer of `K`. |
| `sum_mul_conj_mem_quadInt` | ThetaFunction.Vacuum.TightFrames:231 | thm | 27 | Let `x`, `y` in the CM field `E = P.E s` lie in `𝔞₀ = E ∩ α Ô`: the finite adeles `finiteImage id x = α⁻¹ x` and `finiteImage id y = α⁻¹ y`, with `α = P.α s`, lie in the ring `Ô E` of integral adeles. |
| `isTightFrame_pow` | ThetaFunction.Vacuum.TightFrames:400 | thm | 17 | Orthogonality of characters: for parameters `P : Parameters`, `s : ℕ` and a primitive `q₁`-th root of unity `z` of `E = P.E s`, with `q₁ = P.q₁ s`, the powers `z ^ i`, `0 ≤ i < q₁`, are a tight frame of length `q₁` with all multiplicities ` |
| `Space.iteratedDeriv_integral_exp_mul_realVac` | ThetaFunction.Vacuum.TightFrames:449 | thm | 34 | Differentiation under the integral: for `f` in the Schwartz space `𝒮 V` of the hermitian space `V : Space E n 1` over the CM field `E` and a continuous conjugate-linear form `L`, the `k`-th derivative at `0` of `t ↦ ∫ exp (t * L w) * g w` i |
| `Space.taylor_line_eq_subst_jetSeries` | ThetaFunction.Vacuum.TightFrames:486 | thm | 37 | Let `V` be a hermitian space with all signs `1` and let `f` lie in `V.finitePart`, the span of the translates of the vacuum under the finite Heisenberg operators. |
| `Space.eq_zero_of_jetSeries_eq_zero` | ThetaFunction.Vacuum.TightFrames:524 | thm | 15 | For `V : Space E n 1` (all signs `1`), `f` in `V.finitePart` and `a ≠ 0`: if `V.jetSeries a f`, the Taylor series at `0` of `z ↦ V.entireTheta f (a • z)`, vanishes, then `f = 0`. |
| `mvPowerSeries_eq_of_forall_line` | ThetaFunction.Vacuum.TightFrames:551 | thm | 20 | Two power series over `ℂ` in finitely many variables are equal if their restrictions `rename (fun _ ↦ ()) (rescale v S)` to the line spanned by `v` agree for every vector `v`. |
| `Space.jetSeries_eq_prod_of_entireTheta_smul` | ThetaFunction.Vacuum.TightFrames:575 | thm | 36 | Let `V` have all signs `1`, so that `xᴴJx` is the identity at the infinite places. |
| `IsResolutionProduct.jetSeries_translate` | ThetaFunction.Vacuum.TightFrames:706 | thm | 25 | Let `V` be a standard space, `C` a lattice in `ℂ` with complex multiplication by the integers of `K`, and `F` the resolution product of the entire functions `f i`: for every rational vector `γ`, the function `entireTheta F'` of the translat |
| `IsResolutionProduct.norm_iota_apply_le_one` | ThetaFunction.Vacuum.TightFrames:732 | thm | 42 | Let `δ δ̄ = N ≠ 0` for an integer `δ` of `K`, and let `b δ̄` lie in the lattice `C.Λ`. |
| `sum_pullForm_resolutionLinearForm_apply` | ThetaFunction.Vacuum.TightFrames:778 | thm | 28 | Let `w` be a tight frame of length `M` with multiplicities `m`: each `α⁻¹ * w j` is integral, where `α = P.α s` is the finite idele of the Weil data, and `∑ j, m j * Φ σ (w j) * conj (Φ τ (w j)) = M δ_{σ τ}`, where `Φ` is the CM type. |
| `normalizedShift_prod_comp_of_mem_lattice` | ThetaFunction.Vacuum.TightFrames:808 | thm | 24 | Let each `f i` be a section of degree `m i.1` of `C`: twisted translation `C.twistedTranslate (m i.1) l` by a period `l` multiplies it by `C.multiplier l ^ m i.1`. |
| `exists_isResolutionProduct_of_fourierRepresentatives` | ThetaFunction.Vacuum.TightFrames:835 | thm | 79 | Reconstruct the product using the two representative systems at the same period. |

Lib の入り口：New の宣言が直接使う Lib の宣言 407。フォルダごと：`Lib.Weil.Construction`（73）、`Lib.General.NumberTheory`（52）、`Lib.Adelic.FiniteAdeles`（42）、`Lib.Weil.ThetaExpansions`（32）、`Lib.CM.Sigma`（21）、`Lib.Weil.DualPair`（20）、`Lib.Adelic.Unitary`（17）、`Lib.Weil.HeisenbergRepresentation`（13）、`Lib.Shimura.ComplexTheta`（11）、`Lib.General.Algebra`（10）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `Space.IsStd.signs_eq_one` | Lib.Adelic.Unitary.StandardSpaces:23 | 6 |
| `map_star_complex` | Lib.General.NumberTheory.NumberFieldEmbeddings:104 | 6 |
| `Space.rho_finVec_mem_finitePart` | Lib.Weil.Construction.VacuumProjections:797 | 5 |
| `QuadField.sqrtNegD_coe` | Lib.General.NumberTheory.ImaginaryQuadraticField:108 | 5 |
| `PlaceEmbedding.mk_Φ` | Lib.General.NumberTheory.NumberFieldEmbeddings:67 | 4 |
| `rootDiscr_pos` | Lib.General.NumberTheory.EmbeddingsAndDifferent:87 | 4 |
| `Space.projReal_eq_self_of_mem_finitePart` | Lib.Weil.Construction.VacuumProjections:801 | 3 |
| `Space.rho_finVec_rho_finVec` | Lib.Weil.Construction.VacuumProjections:95 | 3 |
| `Space.smul_apply` | Lib.Weil.Construction.AdelicRepresentation:1040 | 3 |
| `Space.vacElem_mem_finitePart` | Lib.Weil.Construction.VacuumProjections:781 | 3 |
| `mem_Ô` | Lib.Adelic.FiniteAdeles.Basic:142 | 3 |
| `algebraMap_mem_Ô` | Lib.Adelic.FiniteAdeles.Basic:546 | 3 |
| `toAdele_apply_snd` | Lib.Adelic.FiniteAdeles.Basic:85 | 3 |
| `toAdele_apply_fst` | Lib.Adelic.FiniteAdeles.Basic:85 | 3 |
| `Space.isLocallyConstant_rho_finVec` | Lib.Weil.Construction.VacuumProjections:816 | 3 |

