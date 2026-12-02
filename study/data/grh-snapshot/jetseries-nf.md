## grh-snapshot：標準データのテータ級数は正規形を持つ

根 `New.Parameters.hasNormalForm_jetSeries_atRoot`（New.ThetaFunction.JetNormalForm:116）。閉包：New の宣言 331（定理 221、行数の合計 3392）、Lib の宣言 3045、New のモジュール：`NumberTheory.Fields.AdelicRepresentatives`、`NumberTheory.Fields.CyclotomicDifferent`、`NumberTheory.Fields.CyclotomicFrames`、`NumberTheory.Fields.FiniteImageTrace`、`NumberTheory.Fields.PrimeDecomposition`、`NumberTheory.Fields.PrimePartners`、`NumberTheory.Fields.QuadraticPrimeValuations`、`NumberTheory.Fields.WeilData`、`Setting.CMConstants.CMCurve`、`Setting.CMConstants.VacuumCMConstants`、`Setting.FieldTower`、`Setting.FieldsAndPlaces`、`ThetaFunction.Bridge.StandardDataProducts`、`ThetaFunction.CurveTheta.Exponent`、`ThetaFunction.CurveTheta.FrobeniusCongruence`、`ThetaFunction.General.CouplingNormalForm`、`ThetaFunction.JetNormalForm`、`ThetaFunction.JetScale.Periods`、`ThetaFunction.JetScale.VacuumRoot`、`ThetaFunction.SpaceTheta.JetLines`、`ThetaFunction.SpaceTheta.ResolutionProducts`、`ThetaFunction.SpaceTheta.VacuumData`、`ThetaFunction.SpaceTheta.VacuumLattice`、`ThetaFunction.ThetaProducts.NormalForm`、`ThetaFunction.ThetaProducts.Resolution`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。箱として扱い中に入らない宣言：`New.Parameters.hasNormalForm_atRoot`。）

```mermaid
flowchart TD
  subgraph s0["CyclotomicDifferent：The different of E and an imaginary generator"]
    d18["map_differentIdeal_adjoin_eq_span"]
  end
  subgraph s1["CyclotomicFrames：準備"]
    d5["IsTightFrame.pairedFrameLength_spec"]
    d11["finiteImage_dualVector_mem"]
    d16["isCoprime_of_pow_add_conj_pow_eq"]
    d17["isTightFrame_orbit"]
    d22["pairedOrbitLength_spec"]
    d23["pairedOrbitVector_spec"]
    d26["sum_dualVector_mul_conj"]
    d29["trace_coeff_cyclotomicQuotient_div_mul_pow"]
  end
  subgraph s2["FiniteImageTrace：準備"]
    d27["sum_mul_conj_mem_quadInt"]
  end
  subgraph s3["WeilData：The idele α and the Weil data of E"]
    d33["zetaCorrectionUnit_spec"]
  end
  subgraph s4["FieldTower：準備"]
    d15["irreducible_cyclotomic"]
  end
  subgraph s5["FieldsAndPlaces：Roots of unity of E and norms to K"]
    d34["zetaExponent_spec"]
  end
  subgraph s6["StandardDataProducts：準備"]
    d3["twistedTranslateThetaProdQuotient_spec"]
    d8["exists_isVacuumExpansion"]
    d10["exists_rho_finiteImage_family_eq_and_mem_integralAfter"]
    d14["intVacuum_eq_sum_of_fourierRepresentatives"]
    d19["mem_thetaMultiples_of_jetSeries_eq_prod"]
  end
  subgraph s7["FrobeniusCongruence：The Frobenius congruence for `θ`"]
    d0["norm_piPrime_mul_coeff_negLogTheta_le_one"]
    d1["rescaledThetaPolynomial_spec"]
    d2["thetaFrobeniusRemainder_spec"]
  end
  subgraph s8["CouplingNormalForm：準備"]
    d4["HasNormalForm.substFactor_spec"]
  end
  subgraph s9["JetNormalForm：準備"]
    d9["exists_jetSeries_map_eq_thetaProd_pow_mul"]
    d13[["hasNormalForm_jetSeries_atRoot"]]
  end
  subgraph s10["Periods：準備"]
    d20["norm_iota_vacuumRoot"]
    d21["norm_iota_vacuumRoot_eq_one"]
    d25["span_vacuumRoot_eq"]
    d31["vacuumRootRepresentative_spec"]
  end
  subgraph s11["JetLines：準備"]
    d35["Space.iteratedDeriv_integral_exp_mul_realVac"]
    d36["Space.jetSeries_eq_prod_of_entireTheta_smul"]
    d37["Space.taylor_line_eq_subst_jetSeries"]
  end
  subgraph s12["ResolutionProducts：Vectors built from sections along a tight frame"]
    d6["IsResolutionProduct.jetSeries_translate"]
    d7["IsResolutionProduct.norm_iota_apply_le_one"]
    d24["resolutionProductReconstruction_spec"]
    d28["sum_pullForm_resolutionLinearForm_apply"]
  end
  subgraph s13["VacuumData：The integral vacuum in rank one"]
    d30["vacuumBounds_of_fourierExpansion"]
    d32["weilFourierCoefficient_vacuumExpansion"]
  end
  subgraph s14["NormalForm：The normal form of products of theta functions"]
    d12(["箱：hasNormalForm_atRoot"])
  end
  subgraph s15["Resolution：Resolutions of the identity, integrality above a prime, and products of theta series"]
    d38["div_pow_padicValNat_coprime_and_mul_mem_Ô"]
  end
  d2 --> d0
  d2 --> d1
  d6 --> d18
  d6 --> d33
  d6 --> d36
  d7 --> d27
  d8 --> d14
  d8 --> d22
  d9 --> d8
  d9 --> d10
  d9 --> d19
  d9 --> d38
  d10 --> d18
  d10 --> d33
  d11 --> d18
  d11 --> d33
  d12 --> d2
  d12 --> d15
  d13 --> d4
  d13 --> d9
  d13 --> d12
  d13 --> d21
  d14 --> d6
  d14 --> d24
  d14 --> d30
  d14 --> d32
  d17 --> d18
  d17 --> d33
  d19 --> d3
  d19 --> d18
  d19 --> d33
  d20 --> d18
  d20 --> d33
  d21 --> d25
  d22 --> d16
  d22 --> d23
  d22 --> d27
  d23 --> d5
  d23 --> d11
  d23 --> d17
  d23 --> d26
  d24 --> d7
  d24 --> d28
  d25 --> d20
  d25 --> d31
  d26 --> d29
  d27 --> d18
  d27 --> d33
  d28 --> d18
  d28 --> d33
  d29 --> d15
  d30 --> d18
  d30 --> d33
  d33 --> d34
  d34 --> d15
  d36 --> d37
  d37 --> d35
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根、丸は箱。25 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 292 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `map_differentIdeal_adjoin_eq_span` | NumberTheory.Fields.CyclotomicDifferent:122 | thm | 25 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. |
| `IsTightFrame.pairedFrameLength_spec` | NumberTheory.Fields.CyclotomicFrames:158 | thm | 40 | Let `w` be a tight frame of length `M` with multiplicities `1`, meaning each member is taken once. |
| `isTightFrame_orbit` | NumberTheory.Fields.CyclotomicFrames:320 | thm | 26 | Let `y` lie in the lattice `𝔞₀ = E ∩ α Ô`, that is `finiteImage id y ∈ Ô E`, and let the natural number `ν` be the sum of the `｜τ(y)｜ ^ 2` over the CM type. |
| `trace_coeff_cyclotomicQuotient_div_mul_pow` | NumberTheory.Fields.CyclotomicFrames:377 | thm | 27 | Euler's formula. |
| `sum_dualVector_mul_conj` | NumberTheory.Fields.CyclotomicFrames:405 | thm | 28 | The vectors `e i = dualVector i` are `conj β ^ j` times the basis of `E/K` dual to the powers of `ζ` under the trace. |
| `finiteImage_dualVector_mem` | NumberTheory.Fields.CyclotomicFrames:456 | thm | 29 | Let `β = betaKInE = (1 + √-d) / 2`, let `P'(ζ) = relDifferentGen` be the value at `ζ` of the derivative of the cyclotomic polynomial of order `q₁`, and let `j = ceilLogQ₁` be the least integer with `2 ^ j ≥ q₁`. |
| `isCoprime_of_pow_add_conj_pow_eq` | NumberTheory.Fields.CyclotomicFrames:486 | thm | 29 | Let `P` be the parameters, with prime `d = P.d`, and `s` a natural number. |
| `pairedOrbitVector_spec` | NumberTheory.Fields.CyclotomicFrames:590 | thm | 31 | Put `f = φ(q₁)` and `β = quadGen d = (1 + √-d) / 2`, and let `j = ceilLogQ₁` be the least integer with `2 ^ j ≥ q₁`. |
| `pairedOrbitLength_spec` | NumberTheory.Fields.CyclotomicFrames:627 | thm | 27 | Let `E = P.E s = K(ζ)`, where `K = ℚ(√-d)` and `ζ = P.ζ s` is a primitive root of unity of order `q₁ = P.q₁ s`. |
| `sum_mul_conj_mem_quadInt` | NumberTheory.Fields.FiniteImageTrace:59 | thm | 27 | Let `x`, `y` in the CM field `E = P.E s` lie in `𝔞₀ = E ∩ α Ô`: the finite adeles `finiteImage id x = α⁻¹ x` and `finiteImage id y = α⁻¹ y`, with `α = P.α s`, lie in the ring `Ô E` of integral adeles. |
| `zetaCorrectionUnit_spec` | NumberTheory.Fields.WeilData:257 | thm | 28 | For parameters `P` and a level `s`, every root of unity of the CM field `E = P.E s = K(ζ)`, with `K = ℚ(√-d)`, is `δ / δ̄` for a unit `δ` of norm `1` over `K`. |
| `irreducible_cyclotomic` | Setting.FieldTower:178 | thm | 25 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d`, and let `s` be a natural number. |
| `zetaExponent_spec` | Setting.FieldsAndPlaces:292 | thm | 32 | For parameters `P : Parameters` and a level `s` (both implicit), every root of unity `y` (element of finite order) of the field `P.E s` is a power `ζ P s ^ k` with `k < P.q₁ s`. |
| `twistedTranslateThetaProdQuotient_spec` | ThetaFunction.Bridge.StandardDataProducts:110 | thm | 29 | Let `d` be a prime congruent to `7` modulo `8`, `C` a lattice with complex multiplication by the integers of `ℚ(√-d)`, and `δ ≠ 0` such an integer, of norm `N`. |
| `exists_rho_finiteImage_family_eq_and_mem_integralAfter` | ThetaFunction.Bridge.StandardDataProducts:189 | thm | 33 | A finite family of rational translates preserves the Weil vectors translated by the given finite adeles and preserves integrality after multiplication by `δ` at the places above `p`. |
| `intVacuum_eq_sum_of_fourierRepresentatives` | ThetaFunction.Bridge.StandardDataProducts:388 | thm | 46 | The integral vacuum is the sum of translates of `F` by `period - pt` with coefficient `vacuumExpansionCoefficient` for each pair of representatives. |
| `exists_isVacuumExpansion` | ThetaFunction.Bridge.StandardDataProducts:438 | thm | 55 | The integral vacuum `intVacuum V` of a standard space `V` has an expansion along a tight frame, `IsVacuumExpansion p V b w F y a`. |
| `mem_thetaMultiples_of_jetSeries_eq_prod` | ThetaFunction.Bridge.StandardDataProducts:532 | thm | 29 | Let `δ ≠ 0` have norm `N`. |
| `rescaledThetaPolynomial_spec` | ThetaFunction.CurveTheta.FrobeniusCongruence:66 | thm | 25 | At a non-split prime, the polynomial has degree less than half the prime norm and gives the rescaled theta series after multiplication by the original series to that power. |
| `norm_piPrime_mul_coeff_negLogTheta_le_one` | ThetaFunction.CurveTheta.FrobeniusCongruence:92 | thm | 28 | Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split in `ℚ(√-d)`. |
| `thetaFrobeniusRemainder_spec` | ThetaFunction.CurveTheta.FrobeniusCongruence:150 | thm | 32 | At a non-split prime the correction term is integral and gives the Frobenius congruence. |
| `HasNormalForm.substFactor_spec` | ThetaFunction.General.CouplingNormalForm:197 | thm | 25 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `exists_jetSeries_map_eq_thetaProd_pow_mul` | ThetaFunction.JetNormalForm:22 | thm | 64 | Let `f` be standard data of level `δ ≠ 0` on a standard space `V`, that is, an integral combination of images of the integral vacuum under the finite Heisenberg operators of points that `δ` makes integral above `p`, and let `N = δ δ̄`. |
| `hasNormalForm_jetSeries_atRoot` | ThetaFunction.JetNormalForm:116 | thm | 40 | **Normal form at a non-split prime.** Let `V` be a standard hermitian space over the cyclotomic extension `E = P.E s` of `ℚ(√-d)` (`IsStd`: all signs are `+1` and the adelic point is the identity matrix), and let `p` be non-split: the chara |
| `vacuumRootRepresentative_spec` | ThetaFunction.JetScale.Periods:74 | thm | 41 | After multiplication by `α`, the representative is integral and is a unit above `p`. |
| `norm_iota_vacuumRoot` | ThetaFunction.JetScale.Periods:132 | thm | 30 | At a `p`-adic place `ιₚ` of `ℂ`, the absolute value of `vacuumRoot` is inverse to that of the finite idele `α = P.α s` of the Weil data at the place of `weightEmbedding ιₚ τ : y ↦ ιₚ (τ ȳ)`, for every `τ` in the CM type. |
| `span_vacuumRoot_eq` | ThetaFunction.JetScale.Periods:163 | thm | 31 | At a `p`-adic place `ιₚ` of `ℂ` with valuation ring `embValRing`, the number `vacuumRoot` generates the module spanned by `τ(𝔞̄₀)⁻¹`, the set of the `τ ȳ` with `y` in `𝔞₀⁻¹`. |
| `norm_iota_vacuumRoot_eq_one` | ThetaFunction.JetScale.Periods:224 | thm | 30 | If the prime `p` does not divide `q₁ = P.q₁ s`, the order of the roots of unity that generate `E = P.E s` over `K`, then `vacuumRoot` is a unit at the `p`-adic place `ιₚ` of `ℂ`. |
| `Space.iteratedDeriv_integral_exp_mul_realVac` | ThetaFunction.SpaceTheta.JetLines:23 | thm | 34 | Differentiation under the integral: for `f` in the Schwartz space `𝒮 V` of the hermitian space `V : Space E n 1` over the CM field `E` and a continuous conjugate-linear form `L`, the `k`-th derivative at `0` of `t ↦ ∫ exp (t * L w) * g w` i |
| `Space.taylor_line_eq_subst_jetSeries` | ThetaFunction.SpaceTheta.JetLines:60 | thm | 37 | Let `V` be a hermitian space with all signs `1` and let `f` lie in `V.finitePart`, the span of the translates of the vacuum under the finite Heisenberg operators. |
| `Space.jetSeries_eq_prod_of_entireTheta_smul` | ThetaFunction.SpaceTheta.JetLines:149 | thm | 36 | Let `V` have all signs `1`, so that `xᴴJx` is the identity at the infinite places. |
| `IsResolutionProduct.jetSeries_translate` | ThetaFunction.SpaceTheta.ResolutionProducts:104 | thm | 25 | Let `V` be a standard space, `C` a lattice in `ℂ` with complex multiplication by the integers of `K`, and `F` the resolution product of the entire functions `f i`: for every rational vector `γ`, the function `entireTheta F'` of the translat |
| `IsResolutionProduct.norm_iota_apply_le_one` | ThetaFunction.SpaceTheta.ResolutionProducts:130 | thm | 42 | Let `δ δ̄ = N ≠ 0` for an integer `δ` of `K`, and let `b δ̄` lie in the lattice `C.Λ`. |
| `sum_pullForm_resolutionLinearForm_apply` | ThetaFunction.SpaceTheta.ResolutionProducts:176 | thm | 28 | Let `w` be a tight frame of length `M` with multiplicities `m`: each `α⁻¹ * w j` is integral, where `α = P.α s` is the finite idele of the Weil data, and `∑ j, m j * Φ σ (w j) * conj (Φ τ (w j)) = M δ_{σ τ}`, where `Φ` is the CM type. |
| `resolutionProductReconstruction_spec` | ThetaFunction.SpaceTheta.ResolutionProducts:244 | thm | 81 | The Fourier reconstruction is the resolution product, has integral values and satisfies the theta translation law for the lattice scaled by the conjugate of `δ`. |
| `weilFourierCoefficient_vacuumExpansion` | ThetaFunction.SpaceTheta.VacuumData:81 | thm | 27 | With a theta value of one, some Fourier coefficient is nonzero. |
| `vacuumBounds_of_fourierExpansion` | ThetaFunction.SpaceTheta.VacuumData:300 | thm | 56 | A supplied Fourier expansion proves integrality and the conjugate bound for its scale. |
| `hasNormalForm_atRoot` | ThetaFunction.ThetaProducts.NormalForm:396 | thm | 44 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be  |
| `div_pow_padicValNat_coprime_and_mul_mem_Ô` | ThetaFunction.ThetaProducts.Resolution:87 | thm | 25 | Removing the entire `p`-part of a nonzero common denominator `M` preserves its ability to clear a family of finite adeles integral at the places above `p`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 373。フォルダごと：`Lib.General.NumberTheory`（55）、`Lib.Weil.Construction`（48）、`Lib.Adelic.FiniteAdeles`（41）、`Lib.CM.Integrality`（34）、`Lib.Weil.ThetaExpansions`（32）、`Lib.General.Algebra`（28）、`Lib.CM.Sigma`（28）、`Lib.CM.FormalGroup`（22）、`Lib.ClassField.Places`（16）、`Lib.Shimura.ComplexTheta`（11）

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

