## grh-snapshot：標準データのテータ級数は正規形を持つ

根 `New.Parameters.hasNormalForm_jetSeries_atRoot`（New.ThetaFunction.JetNormalForm:116）。閉包：New の宣言 330（定理 220、行数の合計 3381）、Lib の宣言 3053、New のモジュール：`NumberTheory.Fields.CyclotomicDifferent`、`NumberTheory.Fields.PrimeDecomposition`、`NumberTheory.Fields.PrimePartners`、`NumberTheory.Fields.WeilData`、`Setting.CMConstants.CMCurve`、`Setting.CMConstants.VacuumCMConstants`、`Setting.FieldTower`、`Setting.FieldsAndPlaces`、`ThetaFunction.Bridge.StandardDataProducts`、`ThetaFunction.CurveTheta.Exponent`、`ThetaFunction.CurveTheta.FrobeniusCongruence`、`ThetaFunction.General.AdelicRepresentatives`、`ThetaFunction.General.CouplingNormalForm`、`ThetaFunction.JetNormalForm`、`ThetaFunction.JetScale.Periods`、`ThetaFunction.SpaceTheta.JetLines`、`ThetaFunction.SpaceTheta.ResolutionProducts`、`ThetaFunction.SpaceTheta.VacuumData`、`ThetaFunction.SpaceTheta.VacuumLattice`、`ThetaFunction.ThetaProducts.NormalForm`、`ThetaFunction.ThetaProducts.Resolution`、`ThetaFunction.TightFrames.Basic`、`ThetaFunction.TightFrames.ShortVectors`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。箱として扱い中に入らない宣言：`New.Parameters.hasNormalForm_atRoot`。）

```mermaid
flowchart TD
  subgraph s0["CyclotomicDifferent：The different of E and an imaginary generator"]
    d19["map_differentIdeal_adjoin_eq_span"]
  end
  subgraph s1["WeilData：The idele α and the Weil data of E"]
    d34["zetaCorrectionUnit_spec"]
  end
  subgraph s2["FieldTower：準備"]
    d16["irreducible_cyclotomic"]
  end
  subgraph s3["FieldsAndPlaces：Roots of unity of E and norms to K"]
    d35["zetaExponent_spec"]
  end
  subgraph s4["StandardDataProducts：準備"]
    d3["twistedTranslateThetaProdQuotient_spec"]
    d9["exists_isVacuumExpansion"]
    d11["exists_rho_finiteImage_family_eq_and_mem_integralAfter"]
    d15["intVacuum_eq_sum_of_fourierRepresentatives"]
    d20["mem_thetaMultiples_of_jetSeries_eq_prod"]
  end
  subgraph s5["FrobeniusCongruence：The Frobenius congruence for `θ`"]
    d0["norm_piPrime_mul_coeff_negLogTheta_le_one"]
    d1["rescaledThetaPolynomial_spec"]
    d2["thetaFrobeniusRemainder_spec"]
  end
  subgraph s6["CouplingNormalForm：準備"]
    d4["HasNormalForm.substFactor_spec"]
  end
  subgraph s7["JetNormalForm：準備"]
    d10["exists_jetSeries_map_eq_thetaProd_pow_mul"]
    d14[["hasNormalForm_jetSeries_atRoot"]]
  end
  subgraph s8["Periods：準備"]
    d21["norm_iota_vacuumRoot"]
    d22["norm_iota_vacuumRoot_eq_one"]
    d26["span_vacuumRoot_eq"]
    d28["sum_mul_conj_mem_quadInt"]
    d32["vacuumRootRepresentative_spec"]
  end
  subgraph s9["JetLines：準備"]
    d36["Space.iteratedDeriv_integral_exp_mul_realVac"]
    d37["Space.jetSeries_eq_prod_of_entireTheta_smul"]
    d38["Space.taylor_line_eq_subst_jetSeries"]
  end
  subgraph s10["ResolutionProducts：Vectors built from sections along a tight frame"]
    d6["IsResolutionProduct.jetSeries_translate"]
    d7["IsResolutionProduct.norm_iota_apply_le_one"]
    d25["resolutionProductReconstruction_spec"]
    d29["sum_pullForm_resolutionLinearForm_apply"]
  end
  subgraph s11["VacuumData：The integral vacuum in rank one"]
    d8["exists_isThetaProduct_of_fourierRepresentatives"]
    d31["vacuumBounds_of_fourierExpansion"]
    d33["weilFourierCoefficient_vacuumExpansion"]
  end
  subgraph s12["NormalForm：The normal form of products of theta functions"]
    d13(["箱：hasNormalForm_atRoot"])
  end
  subgraph s13["Resolution：Resolutions of the identity, integrality above a prime, and products of theta series"]
    d39["div_pow_padicValNat_coprime_and_mul_mem_Ô"]
  end
  subgraph s14["ShortVectors：準備"]
    d5["IsTightFrame.pairedFrameLength_spec"]
    d12["finiteImage_dualVector_mem"]
    d17["isCoprime_of_pow_add_conj_pow_eq"]
    d18["isTightFrame_orbit"]
    d23["pairedOrbitLength_spec"]
    d24["pairedOrbitVector_spec"]
    d27["sum_dualVector_mul_conj"]
    d30["trace_coeff_cyclotomicQuotient_div_mul_pow"]
  end
  d2 --> d0
  d2 --> d1
  d6 --> d19
  d6 --> d34
  d6 --> d37
  d7 --> d28
  d8 --> d6
  d8 --> d25
  d9 --> d15
  d9 --> d23
  d10 --> d9
  d10 --> d11
  d10 --> d20
  d10 --> d39
  d11 --> d19
  d11 --> d34
  d12 --> d19
  d12 --> d34
  d13 --> d2
  d13 --> d16
  d14 --> d4
  d14 --> d10
  d14 --> d13
  d14 --> d22
  d15 --> d8
  d15 --> d31
  d15 --> d33
  d18 --> d19
  d18 --> d34
  d20 --> d3
  d20 --> d19
  d20 --> d34
  d21 --> d19
  d21 --> d34
  d22 --> d26
  d23 --> d17
  d23 --> d24
  d23 --> d28
  d24 --> d5
  d24 --> d12
  d24 --> d18
  d24 --> d27
  d25 --> d7
  d25 --> d29
  d26 --> d21
  d26 --> d32
  d27 --> d30
  d28 --> d19
  d28 --> d34
  d29 --> d19
  d29 --> d34
  d30 --> d16
  d31 --> d19
  d31 --> d34
  d34 --> d35
  d35 --> d16
  d37 --> d38
  d38 --> d36
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根、丸は箱。25 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 290 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `map_differentIdeal_adjoin_eq_span` | NumberTheory.Fields.CyclotomicDifferent:122 | thm | 25 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. |
| `zetaCorrectionUnit_spec` | NumberTheory.Fields.WeilData:259 | thm | 28 | For parameters `P` and a level `s`, every root of unity of the CM field `E = P.E s = K(ζ)`, with `K = ℚ(√-d)`, is `δ / δ̄` for a unit `δ` of norm `1` over `K`. |
| `irreducible_cyclotomic` | Setting.FieldTower:176 | thm | 25 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d`, and let `s` be a natural number. |
| `zetaExponent_spec` | Setting.FieldsAndPlaces:292 | thm | 32 | For parameters `P : Parameters` and a level `s` (both implicit), every root of unity `y` (element of finite order) of the field `P.E s` is a power `ζ P s ^ k` with `k < P.q₁ s`. |
| `twistedTranslateThetaProdQuotient_spec` | ThetaFunction.Bridge.StandardDataProducts:121 | thm | 29 | Let `d` be a prime congruent to `7` modulo `8`, `C` a lattice with complex multiplication by the integers of `ℚ(√-d)`, and `δ ≠ 0` such an integer, of norm `N`. |
| `exists_rho_finiteImage_family_eq_and_mem_integralAfter` | ThetaFunction.Bridge.StandardDataProducts:200 | thm | 33 | A finite family of rational translates preserves the Weil vectors translated by the given finite adeles and preserves integrality after multiplication by `δ` at the places above `p`. |
| `intVacuum_eq_sum_of_fourierRepresentatives` | ThetaFunction.Bridge.StandardDataProducts:399 | thm | 46 | The integral vacuum is the sum of translates of `F` by `period - pt` with coefficient `vacuumExpansionCoefficient` for each pair of representatives. |
| `exists_isVacuumExpansion` | ThetaFunction.Bridge.StandardDataProducts:449 | thm | 55 | The integral vacuum `intVacuum V` of a standard space `V` has an expansion along a tight frame, `IsVacuumExpansion p V b w F y a`. |
| `mem_thetaMultiples_of_jetSeries_eq_prod` | ThetaFunction.Bridge.StandardDataProducts:543 | thm | 29 | Let `δ ≠ 0` have norm `N`. |
| `rescaledThetaPolynomial_spec` | ThetaFunction.CurveTheta.FrobeniusCongruence:151 | thm | 25 | At a non-split prime, the polynomial has degree less than half the prime norm and gives the rescaled theta series after multiplication by the original series to that power. |
| `norm_piPrime_mul_coeff_negLogTheta_le_one` | ThetaFunction.CurveTheta.FrobeniusCongruence:177 | thm | 28 | Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split in `ℚ(√-d)`. |
| `thetaFrobeniusRemainder_spec` | ThetaFunction.CurveTheta.FrobeniusCongruence:235 | thm | 32 | At a non-split prime the correction term is integral and gives the Frobenius congruence. |
| `HasNormalForm.substFactor_spec` | ThetaFunction.General.CouplingNormalForm:197 | thm | 25 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `exists_jetSeries_map_eq_thetaProd_pow_mul` | ThetaFunction.JetNormalForm:22 | thm | 64 | Let `f` be standard data of level `δ ≠ 0` on a standard space `V`, that is, an integral combination of images of the integral vacuum under the finite Heisenberg operators of points that `δ` makes integral above `p`, and let `N = δ δ̄`. |
| `hasNormalForm_jetSeries_atRoot` | ThetaFunction.JetNormalForm:116 | thm | 40 | **Normal form at a non-split prime.** Let `V` be a standard hermitian space over the cyclotomic extension `E = P.E s` of `ℚ(√-d)` (`IsStd`: all signs are `+1` and the adelic point is the identity matrix), and let `p` be non-split: the chara |
| `vacuumRootRepresentative_spec` | ThetaFunction.JetScale.Periods:72 | thm | 41 | After multiplication by `α`, the representative is integral and is a unit above `p`. |
| `sum_mul_conj_mem_quadInt` | ThetaFunction.JetScale.Periods:152 | thm | 27 | Let `x`, `y` in the CM field `E = P.E s` lie in `𝔞₀ = E ∩ α Ô`: the finite adeles `finiteImage id x = α⁻¹ x` and `finiteImage id y = α⁻¹ y`, with `α = P.α s`, lie in the ring `Ô E` of integral adeles. |
| `norm_iota_vacuumRoot` | ThetaFunction.JetScale.Periods:194 | thm | 30 | At a `p`-adic place `ιₚ` of `ℂ`, the absolute value of `vacuumRoot` is inverse to that of the finite idele `α = P.α s` of the Weil data at the place of `weightEmbedding ιₚ τ : y ↦ ιₚ (τ ȳ)`, for every `τ` in the CM type. |
| `span_vacuumRoot_eq` | ThetaFunction.JetScale.Periods:225 | thm | 31 | At a `p`-adic place `ιₚ` of `ℂ` with valuation ring `embValRing`, the number `vacuumRoot` generates the module spanned by `τ(𝔞̄₀)⁻¹`, the set of the `τ ȳ` with `y` in `𝔞₀⁻¹`. |
| `norm_iota_vacuumRoot_eq_one` | ThetaFunction.JetScale.Periods:286 | thm | 30 | If the prime `p` does not divide `q₁ = P.q₁ s`, the order of the roots of unity that generate `E = P.E s` over `K`, then `vacuumRoot` is a unit at the `p`-adic place `ιₚ` of `ℂ`. |
| `Space.iteratedDeriv_integral_exp_mul_realVac` | ThetaFunction.SpaceTheta.JetLines:21 | thm | 34 | Differentiation under the integral: for `f` in the Schwartz space `𝒮 V` of the hermitian space `V : Space E n 1` over the CM field `E` and a continuous conjugate-linear form `L`, the `k`-th derivative at `0` of `t ↦ ∫ exp (t * L w) * g w` i |
| `Space.taylor_line_eq_subst_jetSeries` | ThetaFunction.SpaceTheta.JetLines:58 | thm | 37 | Let `V` be a hermitian space with all signs `1` and let `f` lie in `V.finitePart`, the span of the translates of the vacuum under the finite Heisenberg operators. |
| `Space.jetSeries_eq_prod_of_entireTheta_smul` | ThetaFunction.SpaceTheta.JetLines:147 | thm | 36 | Let `V` have all signs `1`, so that `xᴴJx` is the identity at the infinite places. |
| `IsResolutionProduct.jetSeries_translate` | ThetaFunction.SpaceTheta.ResolutionProducts:103 | thm | 25 | Let `V` be a standard space, `C` a lattice in `ℂ` with complex multiplication by the integers of `K`, and `F` the resolution product of the entire functions `f i`: for every rational vector `γ`, the function `entireTheta F'` of the translat |
| `IsResolutionProduct.norm_iota_apply_le_one` | ThetaFunction.SpaceTheta.ResolutionProducts:129 | thm | 42 | Let `δ δ̄ = N ≠ 0` for an integer `δ` of `K`, and let `b δ̄` lie in the lattice `C.Λ`. |
| `sum_pullForm_resolutionLinearForm_apply` | ThetaFunction.SpaceTheta.ResolutionProducts:175 | thm | 28 | Let `w` be a tight frame of length `M` with multiplicities `m`: each `α⁻¹ * w j` is integral, where `α = P.α s` is the finite idele of the Weil data, and `∑ j, m j * Φ σ (w j) * conj (Φ τ (w j)) = M δ_{σ τ}`, where `Φ` is the CM type. |
| `resolutionProductReconstruction_spec` | ThetaFunction.SpaceTheta.ResolutionProducts:243 | thm | 81 | The Fourier reconstruction is the resolution product, has integral values and satisfies the theta translation law for the lattice scaled by the conjugate of `δ`. |
| `weilFourierCoefficient_vacuumExpansion` | ThetaFunction.SpaceTheta.VacuumData:80 | thm | 27 | With a theta value of one, some Fourier coefficient is nonzero. |
| `exists_isThetaProduct_of_fourierRepresentatives` | ThetaFunction.SpaceTheta.VacuumData:190 | thm | 35 | Use the given period representatives when constructing the theta product. |
| `vacuumBounds_of_fourierExpansion` | ThetaFunction.SpaceTheta.VacuumData:287 | thm | 56 | A supplied Fourier expansion proves integrality and the conjugate bound for its scale. |
| `hasNormalForm_atRoot` | ThetaFunction.ThetaProducts.NormalForm:396 | thm | 44 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be  |
| `div_pow_padicValNat_coprime_and_mul_mem_Ô` | ThetaFunction.ThetaProducts.Resolution:76 | thm | 25 | Removing the entire `p`-part of a nonzero common denominator `M` preserves its ability to clear a family of finite adeles integral at the places above `p`. |
| `IsTightFrame.pairedFrameLength_spec` | ThetaFunction.TightFrames.ShortVectors:96 | thm | 40 | Let `w` be a tight frame of length `M` with multiplicities `1`, meaning each member is taken once. |
| `isTightFrame_orbit` | ThetaFunction.TightFrames.ShortVectors:258 | thm | 26 | Let `y` lie in the lattice `𝔞₀ = E ∩ α Ô`, that is `finiteImage id y ∈ Ô E`, and let the natural number `ν` be the sum of the `｜τ(y)｜ ^ 2` over the CM type. |
| `trace_coeff_cyclotomicQuotient_div_mul_pow` | ThetaFunction.TightFrames.ShortVectors:315 | thm | 27 | Euler's formula. |
| `sum_dualVector_mul_conj` | ThetaFunction.TightFrames.ShortVectors:343 | thm | 28 | The vectors `e i = dualVector i` are `conj β ^ j` times the basis of `E/K` dual to the powers of `ζ` under the trace. |
| `finiteImage_dualVector_mem` | ThetaFunction.TightFrames.ShortVectors:394 | thm | 29 | Let `β = betaKInE = (1 + √-d) / 2`, let `P'(ζ) = relDifferentGen` be the value at `ζ` of the derivative of the cyclotomic polynomial of order `q₁`, and let `j = ceilLogQ₁` be the least integer with `2 ^ j ≥ q₁`. |
| `isCoprime_of_pow_add_conj_pow_eq` | ThetaFunction.TightFrames.ShortVectors:424 | thm | 29 | Let `P` be the parameters, with prime `d = P.d`, and `s` a natural number. |
| `pairedOrbitVector_spec` | ThetaFunction.TightFrames.ShortVectors:528 | thm | 31 | Put `f = φ(q₁)` and `β = quadGen d = (1 + √-d) / 2`, and let `j = ceilLogQ₁` be the least integer with `2 ^ j ≥ q₁`. |
| `pairedOrbitLength_spec` | ThetaFunction.TightFrames.ShortVectors:565 | thm | 27 | Let `E = P.E s = K(ζ)`, where `K = ℚ(√-d)` and `ζ = P.ζ s` is a primitive root of unity of order `q₁ = P.q₁ s`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 376。フォルダごと：`Lib.General.NumberTheory`（55）、`Lib.Weil.Construction`（48）、`Lib.Adelic.FiniteAdeles`（41）、`Lib.CM.Integrality`（34）、`Lib.Weil.ThetaExpansions`（32）、`Lib.General.Algebra`（28）、`Lib.CM.Sigma`（28）、`Lib.CM.FormalGroup`（22）、`Lib.ClassField.Places`（16）、`Lib.Shimura.ComplexTheta`（11）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `map_star_complex` | Lib.General.NumberTheory.NumberFieldEmbeddings:104 | 8 |
| `Nat.Coprime.norm_natCast_eq_one` | Lib.General.Algebra.AdicCompletion:162 | 7 |
| `mem_Ô` | Lib.Adelic.FiniteAdeles.Basic:142 | 7 |
| `IsTightFrame.finiteImage_mem` | Lib.Weil.Construction.TightFrames:35 | 6 |
| `IsTightFrame.sum_mul_conj` | Lib.Weil.Construction.TightFrames:37 | 6 |
| `mul_mem_of_quadInt` | Lib.CM.Sigma.Basic:694 | 5 |
| `constantCoeff_negLogTheta` | Lib.CM.Integrality.LogTheta:164 | 4 |
| `Space.IsStd.signs_eq_one` | Lib.Adelic.Unitary.StandardSpaces:23 | 3 |
| `minimumCommonDenominator_spec` | Lib.Adelic.FiniteAdeles.Basic:619 | 3 |
| `norm_adeleExtension_le_one` | Lib.ClassField.Places.ValuationSubrings:547 | 3 |
| `Space.smul_apply` | Lib.Weil.Construction.AdelicRepresentation:1040 | 3 |
| `exists_isRepresentativeSystem_star_smul` | Lib.Weil.ThetaExpansions.FourierInversion:246 | 3 |
| `exists_isRepresentativeSystem_inv_smul` | Lib.Weil.ThetaExpansions.FourierInversion:237 | 3 |
| `norm_piPrime_lt_one` | Lib.CM.FormalGroup.PrimeNotation:313 | 3 |
| `QuadField.star_sqrtNegD` | Lib.General.NumberTheory.ImaginaryQuadraticField:188 | 3 |

