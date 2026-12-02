## grh-snapshot：① の証明（New の部分）

根 `New.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（New.JetEstimates.Size.GaloisJetBounds:332）。閉包：New の宣言 258（定理 187、行数の合計 2900）、Lib の宣言 3219、New のモジュール：`JetEstimates.Size.GaloisJetBounds`、`NumberTheory.Field.CyclotomicDifferent`、`NumberTheory.Field.CyclotomicFrames`、`NumberTheory.Field.FiniteImageTrace`、`NumberTheory.Field.InfinitePlacePermutation`、`NumberTheory.Field.WeilData`、`NumberTheory.General.AdelicRepresentatives`、`Setting.Data`、`Setting.Parameters.FieldTower`、`Setting.Parameters.FieldsAndPlaces`、`ThetaFunction.CMConstants.CMCurve`、`ThetaFunction.CMConstants.VacuumCMConstants`、`ThetaFunction.Galois.ConjugateTranslates`、`ThetaFunction.Galois.JetConjugationData`、`ThetaFunction.GaloisConjugation`、`ThetaFunction.General.LineRestriction`、`ThetaFunction.JetScale.Periods`、`ThetaFunction.JetScale.VacuumRoot`、`ThetaFunction.SpaceTheta.JetLines`、`ThetaFunction.SpaceTheta.ResolutionProducts`、`ThetaFunction.SpaceTheta.VacuumCombinations`、`ThetaFunction.SpaceTheta.VacuumData`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["GaloisJetBounds：準備"]
    d19["hasConjugateGrowth_schurCoeffPoly"]
    d25["map_jet_eq_integral"]
    d31["norm_jet_le_of_isVacuumCombination"]
    d32["norm_jet_translate_le"]
    d40[["sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"]]
    d61["sqrt_prod_pow_le_exp"]
  end
  subgraph s1["CyclotomicDifferent：The different of E and an imaginary generator"]
    d11["differentIdeal_eq_span_and_adjoin_eq_top"]
    d24["map_differentIdeal_adjoin_eq_span"]
    d39["span_derivative_cyclotomic_dvd_differentIdeal"]
    d50["zetaFactorPhase_spec"]
  end
  subgraph s2["CyclotomicFrames：準備"]
    d23["isTightFrame_pow"]
    d51["QuadField.rationalPart_spec"]
    d60["realIntegerCoord_spec"]
  end
  subgraph s3["FiniteImageTrace：準備"]
    d22["isIntegral_relativeTrace"]
    d41["sum_mul_conj_mem_quadInt"]
  end
  subgraph s4["WeilData：The idele α and the Weil data of E"]
    d34["norm_zeta_sub_one_eq_one"]
    d43["v_alpha_mul_star_mul_relDifferentGen"]
    d44["v_neg_inv_sqrtNegDInE_mul_alpha_mul_star"]
    d46["valuation_map_relDifferentGen"]
    d48["zetaCorrectionUnit_spec"]
  end
  subgraph s5["WeilData：The idele norm and the additive character"]
    d20["ideleAbs_alpha_eq_prod"]
  end
  subgraph s6["AdelicRepresentatives：準備"]
    d57["finAdeleRepresentativeModulo_spec"]
    d58["finAdeleVectorRepresentativeModulo_mem"]
  end
  subgraph s7["FieldTower：準備"]
    d10["chiK_eq_one_of_dvd"]
    d12["dvd_d_add_one_div_four_of_dvd_q₁"]
    d21["irreducible_cyclotomic"]
  end
  subgraph s8["FieldsAndPlaces：Roots of unity of E and norms to K"]
    d49["zetaExponent_spec"]
  end
  subgraph s9["ConjugateTranslates：準備"]
    d6["IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq"]
    d7["IsThetaProduct.isJetConjugate_translates_of_taylorVia"]
    d13["exists_isJetConjugate_translates"]
    d16["exists_rational_translate_eq_and_rel"]
    d18["finitePart_le_span_translates"]
    d26["map_zetaLinearSeries"]
    d30["norm_gal_vacuumRoot_div_period_mul_areaScale_sq"]
  end
  subgraph s10["JetConjugationData：準備"]
    d0["IsJetConjugation.exists_map_schrodingerOp"]
    d1["IsJetConjugation.map_apply_finVec"]
    d9["archSquaredLength_spec"]
    d33["norm_omega_vac_le_packing"]
    d36["omegaVacuumPackingExponent_le"]
    d37["one_le_norm_archCoords_sub"]
    d55["Space.map_selfDualAddChar_of_isJetConjugate"]
  end
  subgraph s11["GaloisConjugation：準備"]
    d2["IsJetConjugation.norm_map_intVacuum_le"]
    d3["IsJetConjugation.norm_map_intVacuum_le_packing"]
    d14["exists_isJetConjugation"]
  end
  subgraph s12["LineRestriction：準備"]
    d59["mvPowerSeries_eq_of_forall_line"]
  end
  subgraph s13["VacuumRoot：準備"]
    d29["norm_gal_vacuumRoot"]
  end
  subgraph s14["JetLines：準備"]
    d52["Space.eq_zero_of_jetSeries_eq_zero"]
    d53["Space.iteratedDeriv_integral_exp_mul_realVac"]
    d54["Space.jetSeries_eq_prod_of_entireTheta_smul"]
    d56["Space.taylor_line_eq_subst_jetSeries"]
  end
  subgraph s15["ResolutionProducts：Vectors built from sections along a tight frame"]
    d4["IsResolutionProduct.jetSeries_translate"]
    d5["IsResolutionProduct.norm_iota_apply_le_one"]
    d35["normalizedShift_prod_comp_of_mem_lattice"]
    d38["resolutionProductReconstruction_spec"]
    d42["sum_pullForm_resolutionLinearForm_apply"]
  end
  subgraph s16["VacuumData：The integral vacuum in rank one"]
    d8["IsThetaProduct.of_isResolutionProduct"]
    d15["exists_isThetaProduct_of_fourierRepresentatives"]
    d17["exists_smul_vac_eq_sum"]
    d28["norm_gal_torsion_value_le"]
    d45["vacuumBounds_of_fourierExpansion"]
    d47["weilFourierCoefficient_vacuumExpansion"]
  end
  subgraph s17["VacuumData：Integrality, bounds and nonvanishing of the values of θ°"]
    d27["norm_dataInner_self_le"]
  end
  d0 --> d29
  d0 --> d52
  d1 --> d44
  d1 --> d48
  d2 --> d3
  d2 --> d36
  d3 --> d0
  d3 --> d1
  d3 --> d15
  d3 --> d17
  d3 --> d27
  d3 --> d33
  d3 --> d45
  d4 --> d44
  d4 --> d48
  d4 --> d54
  d5 --> d41
  d6 --> d26
  d7 --> d6
  d7 --> d16
  d8 --> d4
  d9 --> d22
  d9 --> d44
  d9 --> d48
  d9 --> d60
  d10 --> d12
  d11 --> d39
  d13 --> d7
  d13 --> d15
  d13 --> d17
  d13 --> d18
  d13 --> d30
  d14 --> d13
  d14 --> d55
  d15 --> d8
  d15 --> d23
  d15 --> d38
  d16 --> d44
  d16 --> d48
  d16 --> d58
  d17 --> d47
  d18 --> d44
  d18 --> d48
  d19 --> d61
  d20 --> d43
  d21 --> d10
  d22 --> d11
  d23 --> d44
  d23 --> d48
  d25 --> d44
  d25 --> d48
  d26 --> d44
  d26 --> d48
  d27 --> d44
  d27 --> d48
  d29 --> d20
  d29 --> d44
  d29 --> d48
  d29 --> d50
  d30 --> d29
  d31 --> d32
  d32 --> d2
  d32 --> d14
  d32 --> d25
  d33 --> d37
  d34 --> d21
  d36 --> d21
  d37 --> d9
  d38 --> d5
  d38 --> d35
  d38 --> d42
  d39 --> d10
  d39 --> d24
  d40 --> d19
  d40 --> d31
  d41 --> d22
  d41 --> d44
  d41 --> d48
  d42 --> d44
  d42 --> d48
  d43 --> d46
  d44 --> d43
  d45 --> d28
  d45 --> d44
  d45 --> d48
  d46 --> d11
  d48 --> d34
  d48 --> d49
  d49 --> d21
  d52 --> d56
  d54 --> d56
  d54 --> d59
  d55 --> d52
  d56 --> d53
  d58 --> d57
  d60 --> d51
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。15 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 196 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `map_jet_eq_integral` | JetEstimates.Size.GaloisJetBounds:78 | thm | 37 | Conjugates of jets as Gaussian integrals, on a space `V` whose signs `homSigns 1 1` are all `+1`. |
| `norm_jet_translate_le` | JetEstimates.Size.GaloisJetBounds:116 | thm | 53 | Cauchy's estimate for the jets of one finite translate `ϱ(x) ω(g) (intVacuum V)` of the integral vacuum `intVacuum V` of a standard space `V` (all signs `+1`, the point the identity matrix), at scale `c * P.jetScale s`. |
| `norm_jet_le_of_isVacuumCombination` | JetEstimates.Size.GaloisJetBounds:190 | thm | 63 | Size of jets. |
| `sqrt_prod_pow_le_exp` | JetEstimates.Size.GaloisJetBounds:254 | thm | 26 | On a finite set, if the nonnegative numbers `ρ i` have sum at most `exp u * (2 L + 2) * R`, with `L > 0`, then `√(∏ ρ i ^ l i) ≤ exp (w + L R)` for natural exponents `l i` and `2 w = ∑ (l i / L + log (l i)! + l i * u)`. |
| `hasConjugateGrowth_schurCoeffPoly` | JetEstimates.Size.GaloisJetBounds:293 | thm | 38 | Growth of the matrix coefficients `z ↦ y ⬝ᵥ schur κ z *ᵥ ξ` of the Schur matrix of a lift weight `κ`. |
| `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` | JetEstimates.Size.GaloisJetBounds:332 | thm | 39 | Size of Schur jets. |
| `map_differentIdeal_adjoin_eq_span` | NumberTheory.Field.CyclotomicDifferent:122 | thm | 25 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. |
| `span_derivative_cyclotomic_dvd_differentIdeal` | NumberTheory.Field.CyclotomicDifferent:148 | thm | 17 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity, and `y` the value at `z` of the derivative of the cyclotomic polynomial of level `q₁`. |
| `differentIdeal_eq_span_and_adjoin_eq_top` | NumberTheory.Field.CyclotomicDifferent:166 | thm | 15 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. |
| `zetaFactorPhase_spec` | NumberTheory.Field.CyclotomicDifferent:293 | thm | 29 | Each explicitly phased factor is real and its phase has norm one. |
| `isTightFrame_pow` | NumberTheory.Field.CyclotomicFrames:75 | thm | 17 | Orthogonality of characters: for parameters `P : Parameters`, `s : ℕ` and a primitive `q₁`-th root of unity `z` of `E = P.E s`, with `q₁ = P.q₁ s`, the powers `z ^ i`, `0 ≤ i < q₁`, are a tight frame of length `q₁` with all multiplicities ` |
| `QuadField.rationalPart_spec` | NumberTheory.Field.CyclotomicFrames:205 | thm | 18 | Let `d` be a prime with `d ≡ 7 mod 8`. |
| `realIntegerCoord_spec` | NumberTheory.Field.CyclotomicFrames:227 | thm | 16 | Let `d` be a prime with `d ≡ 7 mod 8`. |
| `isIntegral_relativeTrace` | NumberTheory.Field.FiniteImageTrace:36 | thm | 18 | If `z P'(ζ)` is integral, where `P'(ζ) = relDifferentGen` generates the different of `E / K`, then the trace of `z` from `E` to `K` is an integer of `K`. |
| `sum_mul_conj_mem_quadInt` | NumberTheory.Field.FiniteImageTrace:59 | thm | 27 | Let `x`, `y` in the CM field `E = P.E s` lie in `𝔞₀ = E ∩ α Ô`: the finite adeles `finiteImage id x = α⁻¹ x` and `finiteImage id y = α⁻¹ y`, with `α = P.α s`, lie in the ring `Ô E` of integral adeles. |
| `valuation_map_relDifferentGen` | NumberTheory.Field.WeilData:79 | thm | 18 | For every injective ring endomorphism `f` of `𝓞 (P.E s)` and every finite place `w` of `E = P.E s`, the elements `f (P.relDifferentGen s)` and `P.relDifferentGen s` have the same `w`-adic valuation. |
| `v_alpha_mul_star_mul_relDifferentGen` | NumberTheory.Field.WeilData:169 | thm | 22 | Let `α = P.α s` be the finite idele of `E` whose component is `1 / P'(ζ)` at the places dividing `betaKInE = (1 + √-d) / 2` and `1` elsewhere. |
| `norm_zeta_sub_one_eq_one` | NumberTheory.Field.WeilData:219 | thm | 15 | For the chosen primitive `q₁`-th root of unity `ζ` of `E = K(ζ)`, the element `ζ - 1` has norm `1` over `K`. |
| `zetaCorrectionUnit_spec` | NumberTheory.Field.WeilData:257 | thm | 28 | For parameters `P` and a level `s`, every root of unity of the CM field `E = P.E s = K(ζ)`, with `K = ℚ(√-d)`, is `δ / δ̄` for a unit `δ` of norm `1` over `K`. |
| `v_neg_inv_sqrtNegDInE_mul_alpha_mul_star` | NumberTheory.Field.WeilData:286 | thm | 22 | Let `α = P.α s` be the finite idele of `E` whose component is `1 / P'(ζ)` at the places dividing `betaKInE = (1 + √-d) / 2` and `1` elsewhere. |
| `ideleAbs_alpha_eq_prod` | NumberTheory.Field.WeilData:353 | thm | 17 | The idele norm of the finite idele `α = P.α s`, extended by `1` at infinity, is the product of the absolute values of the generator `relDifferentGen` of the different of `E/K` at all infinite places `v` of `E` (the type `P.Φ s`). |
| `finAdeleRepresentativeModulo_spec` | NumberTheory.General.AdelicRepresentatives:36 | thm | 18 | The error is integral and multiplying by the modulus recovers the difference. |
| `finAdeleVectorRepresentativeModulo_mem` | NumberTheory.General.AdelicRepresentatives:55 | thm | 16 | If the translated integral multiples modulo `N` lie in `U`, then the coordinatewise representative modulo `N`, embedded into the finite adeles, lies in `U`. |
| `dvd_d_add_one_div_four_of_dvd_q₁` | Setting.Parameters.FieldTower:84 | thm | 18 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d ≡ q₀/2 - 1 mod q₀`. |
| `chiK_eq_one_of_dvd` | Setting.Parameters.FieldTower:109 | thm | 19 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d ≡ q₀/2 - 1 mod q₀`. |
| `irreducible_cyclotomic` | Setting.Parameters.FieldTower:178 | thm | 25 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d`, and let `s` be a natural number. |
| `zetaExponent_spec` | Setting.Parameters.FieldsAndPlaces:292 | thm | 32 | For parameters `P : Parameters` and a level `s` (both implicit), every root of unity `y` (element of finite order) of the field `P.E s` is a power `ζ P s ^ k` with `k < P.q₁ s`. |
| `norm_gal_vacuumRoot_div_period_mul_areaScale_sq` | ThetaFunction.Galois.ConjugateTranslates:17 | thm | 20 | When the conjugate lattice has period area `｜Ω｜² √d / 2`, a number `u` satisfying the Chowla–Selberg area equation at `σ` makes the squared norm of `σ (vacuumRoot / u) / Ω * areaScale` equal to `(bigOmega P s)⁻¹`. |
| `finitePart_le_span_translates` | ThetaFunction.Galois.ConjugateTranslates:54 | thm | 15 | Let `V` be a space and `F` a vector of `𝒮 V`. |
| `map_zetaLinearSeries` | ThetaFunction.Galois.ConjugateTranslates:70 | thm | 24 | The series `zetaLinearSeries Ω c k j` is the linear form `Ω / q₁ / areaScale * c * ∑ w, conj (Φ w ζᵏ) * z (w, j)` in the variables `z`, the sum being over the infinite places `w` of `E = P.E s`. |
| `exists_rational_translate_eq_and_rel` | ThetaFunction.Galois.ConjugateTranslates:95 | thm | 32 | If `R x x'` holds for rational `x'` close enough to `β x`, a single rational multiplier `a` preserves the translate by `β γ` and satisfies `R x (a * x)` for each frame coordinate `x = zetaCoord s k (γ i)`. |
| `IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq` | ThetaFunction.Galois.ConjugateTranslates:128 | thm | 28 | Let `F` be a theta product for `cmCurve` with period `cmPeriod` and level `e`, and `F'` one for the conjugate curve by `σ` with period `Ω` and level `e'`. |
| `IsThetaProduct.isJetConjugate_translates_of_taylorVia` | ThetaFunction.Galois.ConjugateTranslates:163 | thm | 33 | For fixed CM transport data at `σ`, the conjugate of the jets of the translate of `F` by `x` is the jet series of the translate of the conjugate theta product by `β • x`, with `β` included into the finite adeles of `P.E s`. |
| `exists_isJetConjugate_translates` | ThetaFunction.Galois.ConjugateTranslates:197 | thm | 38 | For each automorphism `σ` of `ℂ` over `K` there is a finite adele `B σ` of `E` such that every standard space `V` has a vector `F` of the finite part with `θ F = 1`, whose translates `ϱ(finVec x) F` span the finite part, and, for each `σ`,  |
| `Space.map_selfDualAddChar_of_isJetConjugate` | ThetaFunction.Galois.JetConjugationData:48 | thm | 51 | The Galois law of the additive character `selfDualAddChar` of the finite adeles, from the standard space `V = stdSpace E Unit` of rank one. |
| `IsJetConjugation.map_apply_finVec` | ThetaFunction.Galois.JetConjugationData:123 | thm | 19 | Let `V` be a hermitian space over `E P s`, a cyclotomic extension of `K P = ℚ(√-d)`, and let `𝒮 V` be the Banach space of functions on adelic vectors on which the Heisenberg group acts. |
| `IsJetConjugation.exists_map_schrodingerOp` | ThetaFunction.Galois.JetConjugationData:143 | thm | 26 | Let `V` be a standard hermitian space over `E P s`, a cyclotomic extension of `K P = ℚ(√-d)`. |
| `archSquaredLength_spec` | ThetaFunction.Galois.JetConjugationData:193 | thm | 40 | Let `W` be a definite hermitian space over `E` (all signs `+1`), given by a matrix `J` over `E` and a point `x ∈ GL_n(𝔸)` with `xᴴ J x = 1`. |
| `one_le_norm_archCoords_sub` | ThetaFunction.Galois.JetConjugationData:234 | thm | 20 | Let `W` be a definite hermitian space (all signs `+1`) over `E = P.E s`, a cyclotomic extension of `ℚ(√-d)`, given by a matrix `J` over `E` and a point `x ∈ GL_n(𝔸)` with `xᴴ J x = 1`. |
| `omegaVacuumPackingExponent_le` | ThetaFunction.Galois.JetConjugationData:281 | thm | 22 | The packing estimate is bounded by the exponent using the order of the root of unity. |
| `norm_omega_vac_le_packing` | ThetaFunction.Galois.JetConjugationData:304 | thm | 55 | Bound a translate of the vacuum using the packing estimate in its real dimension. |
| `exists_isJetConjugation` | ThetaFunction.GaloisConjugation:12 | thm | 71 | Galois conjugates of jets. |
| `IsJetConjugation.norm_map_intVacuum_le_packing` | ThetaFunction.GaloisConjugation:86 | thm | 36 | The conjugate of a translated integral vacuum, with the rank and packing contributions in the exponent. |
| `IsJetConjugation.norm_map_intVacuum_le` | ThetaFunction.GaloisConjugation:123 | thm | 34 | Let `V` be a standard space of rank `n` (all signs `+1`, the point the identity matrix), and let the `σ`-semilinear map `L` conjugate jets by `σ` at the scale `t`, scaling finite translations by `b`. |
| `mvPowerSeries_eq_of_forall_line` | ThetaFunction.General.LineRestriction:13 | thm | 20 | Two power series over `ℂ` in finitely many variables are equal if their restrictions `rename (fun _ ↦ ()) (rescale v S)` to the line spanned by `v` agree for every vector `v`. |
| `norm_gal_vacuumRoot` | ThetaFunction.JetScale.VacuumRoot:25 | thm | 37 | Let `E = K(ζ)` with `K = ℚ(√-d)`, and let `f` be the number of infinite places of `E`. |
| `Space.iteratedDeriv_integral_exp_mul_realVac` | ThetaFunction.SpaceTheta.JetLines:23 | thm | 34 | Differentiation under the integral: for `f` in the Schwartz space `𝒮 V` of the hermitian space `V : Space E n 1` over the CM field `E` and a continuous conjugate-linear form `L`, the `k`-th derivative at `0` of `t ↦ ∫ exp (t * L w) * g w` i |
| `Space.taylor_line_eq_subst_jetSeries` | ThetaFunction.SpaceTheta.JetLines:60 | thm | 37 | Let `V` be a hermitian space with all signs `1` and let `f` lie in `V.finitePart`, the span of the translates of the vacuum under the finite Heisenberg operators. |
| `Space.eq_zero_of_jetSeries_eq_zero` | ThetaFunction.SpaceTheta.JetLines:98 | thm | 15 | For `V : Space E n 1` (all signs `1`), `f` in `V.finitePart` and `a ≠ 0`: if `V.jetSeries a f`, the Taylor series at `0` of `z ↦ V.entireTheta f (a • z)`, vanishes, then `f = 0`. |
| `Space.jetSeries_eq_prod_of_entireTheta_smul` | ThetaFunction.SpaceTheta.JetLines:129 | thm | 36 | Let `V` have all signs `1`, so that `xᴴJx` is the identity at the infinite places. |
| `IsResolutionProduct.jetSeries_translate` | ThetaFunction.SpaceTheta.ResolutionProducts:105 | thm | 25 | Let `V` be a standard space, `C` a lattice in `ℂ` with complex multiplication by the integers of `K`, and `F` the resolution product of the entire functions `f i`: for every rational vector `γ`, the function `entireTheta F'` of the translat |
| `IsResolutionProduct.norm_iota_apply_le_one` | ThetaFunction.SpaceTheta.ResolutionProducts:131 | thm | 42 | Let `δ δ̄ = N ≠ 0` for an integer `δ` of `K`, and let `b δ̄` lie in the lattice `C.Λ`. |
| `sum_pullForm_resolutionLinearForm_apply` | ThetaFunction.SpaceTheta.ResolutionProducts:177 | thm | 28 | Let `w` be a tight frame of length `M` with multiplicities `m`: each `α⁻¹ * w j` is integral, where `α = P.α s` is the finite idele of the Weil data, and `∑ j, m j * Φ σ (w j) * conj (Φ τ (w j)) = M δ_{σ τ}`, where `Φ` is the CM type. |
| `normalizedShift_prod_comp_of_mem_lattice` | ThetaFunction.SpaceTheta.ResolutionProducts:207 | thm | 24 | Let each `f i` be a section of degree `m i.1` of `C`: twisted translation `C.twistedTranslate (m i.1) l` by a period `l` multiplies it by `C.multiplier l ^ m i.1`. |
| `resolutionProductReconstruction_spec` | ThetaFunction.SpaceTheta.ResolutionProducts:245 | thm | 81 | The Fourier reconstruction is the resolution product, has integral values and satisfies the theta translation law for the lattice scaled by the conjugate of `δ`. |
| `norm_gal_torsion_value_le` | ThetaFunction.SpaceTheta.VacuumData:62 | thm | 18 | The theta function `θ` of the CM lattice `cmCurve` (the lattice `Ω₀ 𝓞_K`, `Ω₀ = cmPeriod`) is the translate of its sigma function by a point of order two, normalised to `θ 0 = 1`. |
| `weilFourierCoefficient_vacuumExpansion` | ThetaFunction.SpaceTheta.VacuumData:81 | thm | 27 | With a theta value of one, some Fourier coefficient is nonzero. |
| `exists_smul_vac_eq_sum` | ThetaFunction.SpaceTheta.VacuumData:109 | thm | 20 | Let `E` be a CM field with Weil data (the element `ȷ`, the idele `α` and the splitting character that define the Weil representation), let `V` be standard and let `δ` be integral (in the finite adelic integers `Ô E`) with `δ δ̄ = N ≠ 0`. |
| `IsThetaProduct.of_isResolutionProduct` | ThetaFunction.SpaceTheta.VacuumData:191 | thm | 23 | The resolution product along the repeated powers of `ζ`, with integral values and the specified period lattice, is a theta product at level `e`. |
| `exists_isThetaProduct_of_fourierRepresentatives` | ThetaFunction.SpaceTheta.VacuumData:215 | thm | 23 | Use the given period representatives when constructing the theta product. |
| `vacuumBounds_of_fourierExpansion` | ThetaFunction.SpaceTheta.VacuumData:300 | thm | 56 | A supplied Fourier expansion proves integrality and the conjugate bound for its scale. |
| `norm_dataInner_self_le` | ThetaFunction.SpaceTheta.VacuumData:524 | thm | 20 | Let a vector `f` of a standard space be read as the function `f y = θ(ϱ(y) f)` of an adelic vector `y`, with `θ` the theta functional. |

Lib の入り口：New の宣言が直接使う Lib の宣言 408。フォルダごと：`Lib.Weil.Construction`（72）、`Lib.General.NumberTheory`（52）、`Lib.Adelic.FiniteAdeles`（42）、`Lib.Weil.ThetaExpansions`（32）、`Lib.CM.Sigma`（21）、`Lib.Weil.DualPair`（20）、`Lib.Adelic.Unitary`（17）、`Lib.General.Algebra`（12）、`Lib.Weil.HeisenbergRepresentation`（12）、`Lib.General.LinearAlgebra`（11）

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
| `Space.smul_apply` | Lib.Weil.Construction.AdelicRepresentation:1033 | 3 |
| `Space.vacElem_mem_finitePart` | Lib.Weil.Construction.VacuumProjections:781 | 3 |
| `mem_Ô` | Lib.Adelic.FiniteAdeles.Basic:142 | 3 |
| `algebraMap_mem_Ô` | Lib.Adelic.FiniteAdeles.Basic:546 | 3 |
| `toAdele_apply_snd` | Lib.Adelic.FiniteAdeles.Basic:85 | 3 |
| `toAdele_apply_fst` | Lib.Adelic.FiniteAdeles.Basic:85 | 3 |
| `Space.isLocallyConstant_rho_finVec` | Lib.Weil.Construction.VacuumProjections:816 | 3 |

