## grh-snapshot：標準データのテータ級数は正規形を持つ

根 `New.Parameters.hasNormalForm_jetSeries_atRoot`（New.ThetaFunction.JetNormalForm:129）。閉包：New の宣言 337（定理 227、行数の合計 3492）、Lib の宣言 3050、New のモジュール：`NumberTheory.Field.CyclotomicDifferent`、`NumberTheory.Field.CyclotomicFrames`、`NumberTheory.Field.FiniteImageTrace`、`NumberTheory.Field.PrimeDecomposition`、`NumberTheory.Field.PrimePartners`、`NumberTheory.Field.QuadraticPrimeValuations`、`NumberTheory.Field.WeilData`、`NumberTheory.General.AdelicRepresentatives`、`Setting.Parameters.FieldTower`、`Setting.Parameters.FieldsAndPlaces`、`ThetaFunction.Bridge.StandardDataProducts`、`ThetaFunction.CMConstants.CMCurve`、`ThetaFunction.CMConstants.VacuumCMConstants`、`ThetaFunction.CurveTheta.Exponent`、`ThetaFunction.CurveTheta.FrobeniusCongruence`、`ThetaFunction.General.CouplingNormalForm`、`ThetaFunction.General.DaggerForms`、`ThetaFunction.General.LineRestriction`、`ThetaFunction.General.LinearSubstitution`、`ThetaFunction.JetNormalForm`、`ThetaFunction.JetScale.Periods`、`ThetaFunction.JetScale.VacuumRoot`、`ThetaFunction.SpaceTheta.CyclotomicThetaProduct`、`ThetaFunction.SpaceTheta.JetLines`、`ThetaFunction.SpaceTheta.ResolutionProducts`、`ThetaFunction.SpaceTheta.VacuumData`、`ThetaFunction.SpaceTheta.VacuumLattice`、`ThetaFunction.ThetaProducts.NormalForm`、`ThetaFunction.ThetaProducts.Resolution`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。箱として扱い中に入らない宣言：`New.Parameters.hasNormalForm_atRoot`。）

```mermaid
flowchart TD
  subgraph s0["CyclotomicDifferent：The different of E and an imaginary generator"]
    d17["map_differentIdeal_adjoin_eq_span"]
  end
  subgraph s1["CyclotomicFrames：準備"]
    d3["IsTightFrame.pairedFrameLength_spec"]
    d8["finiteImage_dualVector_mem"]
    d13["isCoprime_of_pow_add_conj_pow_eq"]
    d15["isTightFrame_orbit"]
    d21["pairedOrbitLength_spec"]
    d22["pairedOrbitVector_spec"]
    d25["sum_dualVector_mul_conj"]
    d28["trace_coeff_cyclotomicQuotient_div_mul_pow"]
  end
  subgraph s2["FiniteImageTrace：準備"]
    d26["sum_mul_conj_mem_quadInt"]
  end
  subgraph s3["WeilData：The idele α and the Weil data of E"]
    d31["zetaCorrectionUnit_spec"]
  end
  subgraph s4["FieldTower：準備"]
    d12["irreducible_cyclotomic"]
  end
  subgraph s5["FieldsAndPlaces：Roots of unity of E and norms to K"]
    d32["zetaExponent_spec"]
  end
  subgraph s6["StandardDataProducts：準備"]
    d2["twistedTranslateThetaProdQuotient_spec"]
    d7["exists_rho_finiteImage_family_eq_and_mem_integralAfter"]
    d11["intVacuum_eq_sum_of_fourierRepresentatives"]
    d16["isVacuumExpansion_of_fourierRepresentatives"]
    d18["mem_formsWithIntegralJetQuotient_of_jetSeries_eq_prod"]
  end
  subgraph s7["FrobeniusCongruence：The Frobenius congruence for `θ`"]
    d0["rescaledThetaPolynomial_spec"]
    d1["thetaRescaleQuotientSubOneDivPrime_spec"]
  end
  subgraph s8["JetNormalForm：準備"]
    d6["exists_jetSeries_map_eq_thetaProd_pow_mul"]
    d10[["hasNormalForm_jetSeries_atRoot"]]
  end
  subgraph s9["Periods：準備"]
    d19["norm_iota_vacuumRoot"]
    d20["norm_iota_vacuumRoot_eq_one"]
    d24["span_vacuumRoot_eq"]
    d37["finAdeleRepresentativeModulo_inv_spec"]
  end
  subgraph s10["CyclotomicThetaProduct：準備"]
    d14["isThetaProduct_of_fourierRepresentatives"]
    d30["weilFourierCoefficient_vacuumExpansion"]
  end
  subgraph s11["JetLines：準備"]
    d33["Space.iteratedDeriv_integral_exp_mul_realVac"]
    d34["Space.jetSeries_eq_prod_of_entireTheta_smul"]
    d35["Space.taylor_line_eq_subst_jetSeries"]
  end
  subgraph s12["ResolutionProducts：Vectors built from sections along a tight frame"]
    d4["IsResolutionProduct.jetSeries_translate"]
    d5["IsResolutionProduct.norm_iota_apply_le_one"]
    d23["resolutionProductReconstruction_spec"]
    d27["sum_pullForm_resolutionLinearForm_apply"]
  end
  subgraph s13["VacuumData：The integral vacuum in rank one"]
    d29["vacuumBounds_of_fourierExpansion"]
  end
  subgraph s14["NormalForm：The normal form of products of theta functions"]
    d9(["箱：hasNormalForm_atRoot"])
  end
  subgraph s15["Resolution：Resolutions of the identity, integrality above a prime, and products of theta series"]
    d36["div_pow_padicValNat_coprime_and_mul_mem_Ô"]
  end
  d1 --> d0
  d4 --> d17
  d4 --> d31
  d4 --> d34
  d5 --> d26
  d6 --> d7
  d6 --> d16
  d6 --> d18
  d6 --> d21
  d6 --> d36
  d7 --> d17
  d7 --> d31
  d8 --> d17
  d8 --> d31
  d9 --> d1
  d9 --> d12
  d10 --> d6
  d10 --> d9
  d10 --> d20
  d11 --> d14
  d11 --> d29
  d11 --> d30
  d14 --> d4
  d14 --> d23
  d15 --> d17
  d15 --> d31
  d16 --> d11
  d18 --> d2
  d18 --> d17
  d18 --> d31
  d19 --> d17
  d19 --> d31
  d20 --> d24
  d21 --> d13
  d21 --> d22
  d21 --> d26
  d22 --> d3
  d22 --> d8
  d22 --> d15
  d22 --> d25
  d23 --> d5
  d23 --> d27
  d24 --> d19
  d24 --> d37
  d25 --> d28
  d26 --> d17
  d26 --> d31
  d27 --> d17
  d27 --> d31
  d28 --> d12
  d29 --> d17
  d29 --> d31
  d31 --> d32
  d32 --> d12
  d34 --> d35
  d35 --> d33
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根、丸は箱。25 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 299 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `map_differentIdeal_adjoin_eq_span` | NumberTheory.Field.CyclotomicDifferent:123 | thm | 25 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. |
| `IsTightFrame.pairedFrameLength_spec` | NumberTheory.Field.CyclotomicFrames:158 | thm | 40 | Let `w` be a tight frame of length `M` with multiplicities `1`, meaning each member is taken once. |
| `isTightFrame_orbit` | NumberTheory.Field.CyclotomicFrames:317 | thm | 26 | Let `y` lie in the lattice `𝔞₀ = E ∩ α Ô`, that is `finiteImage id y ∈ Ô E`, and let the natural number `ν` be the sum of the `｜τ(y)｜ ^ 2` over the CM type. |
| `trace_coeff_cyclotomicQuotient_div_mul_pow` | NumberTheory.Field.CyclotomicFrames:374 | thm | 27 | Euler's formula. |
| `sum_dualVector_mul_conj` | NumberTheory.Field.CyclotomicFrames:402 | thm | 28 | The vectors `e i = dualVector i` are `conj β ^ j` times the basis of `E/K` dual to the powers of `ζ` under the trace. |
| `finiteImage_dualVector_mem` | NumberTheory.Field.CyclotomicFrames:453 | thm | 29 | Let `β = betaKInE = (1 + √-d) / 2`, let `P'(ζ) = relDifferentGen` be the value at `ζ` of the derivative of the cyclotomic polynomial of order `q₁`, and let `j = ceilLogQ₁` be the least integer with `2 ^ j ≥ q₁`. |
| `isCoprime_of_pow_add_conj_pow_eq` | NumberTheory.Field.CyclotomicFrames:483 | thm | 29 | Let `P` be the parameters, with prime `d = P.d`, and `s` a natural number. |
| `pairedOrbitVector_spec` | NumberTheory.Field.CyclotomicFrames:587 | thm | 31 | Put `f = φ(q₁)` and `β = quadGen d = (1 + √-d) / 2`, and let `j = ceilLogQ₁` be the least integer with `2 ^ j ≥ q₁`. |
| `pairedOrbitLength_spec` | NumberTheory.Field.CyclotomicFrames:626 | thm | 27 | Let `E = P.E s = K(ζ)`, where `K = ℚ(√-d)` and `ζ = P.ζ s` is a primitive root of unity of order `q₁ = P.q₁ s`. |
| `sum_mul_conj_mem_quadInt` | NumberTheory.Field.FiniteImageTrace:60 | thm | 27 | Let `x`, `y` in the CM field `E = P.E s` lie in `𝔞₀ = E ∩ α Ô`: the finite adeles `finiteImage id x = α⁻¹ x` and `finiteImage id y = α⁻¹ y`, with `α = P.α s`, lie in the ring `Ô E` of integral adeles. |
| `zetaCorrectionUnit_spec` | NumberTheory.Field.WeilData:257 | thm | 28 | For parameters `P` and a level `s`, every root of unity of the CM field `E = P.E s = K(ζ)`, with `K = ℚ(√-d)`, is `δ / δ̄` for a unit `δ` of norm `1` over `K`. |
| `irreducible_cyclotomic` | Setting.Parameters.FieldTower:178 | thm | 25 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d`, and let `s` be a natural number. |
| `zetaExponent_spec` | Setting.Parameters.FieldsAndPlaces:294 | thm | 32 | For parameters `P : Parameters` and a level `s` (both implicit), every root of unity `y` (element of finite order) of the field `P.E s` is a power `ζ P s ^ k` with `k < P.q₁ s`. |
| `twistedTranslateThetaProdQuotient_spec` | ThetaFunction.Bridge.StandardDataProducts:115 | thm | 29 | Let `d` be a prime congruent to `7` modulo `8`, `C` a lattice with complex multiplication by the integers of `ℚ(√-d)`, and `δ ≠ 0` such an integer, of norm `N`. |
| `exists_rho_finiteImage_family_eq_and_mem_integralAfter` | ThetaFunction.Bridge.StandardDataProducts:195 | thm | 33 | A finite family of rational translates preserves the Weil vectors translated by the given finite adeles and preserves integrality after multiplication by `δ` at the places above `p`. |
| `intVacuum_eq_sum_of_fourierRepresentatives` | ThetaFunction.Bridge.StandardDataProducts:403 | thm | 46 | The integral vacuum is the sum of translates of `F` by `period - pt` with coefficient `vacuumExpansionCoefficient` for each pair of representatives. |
| `isVacuumExpansion_of_fourierRepresentatives` | ThetaFunction.Bridge.StandardDataProducts:453 | thm | 49 | For a tight frame of length `b²` prime to `p`, reconstruct the vacuum expansion using the given Fourier representatives and a point `q` at which the theta function of the vacuum is nonzero. |
| `mem_formsWithIntegralJetQuotient_of_jetSeries_eq_prod` | ThetaFunction.Bridge.StandardDataProducts:544 | thm | 30 | Let `δ ≠ 0` have norm `N`. |
| `rescaledThetaPolynomial_spec` | ThetaFunction.CurveTheta.FrobeniusCongruence:66 | thm | 30 | At a non-split prime, `2 deg R < q_p` and `θ(π_p z) = θ(z)^q_p R(x(z))`. |
| `thetaRescaleQuotientSubOneDivPrime_spec` | ThetaFunction.CurveTheta.FrobeniusCongruence:168 | thm | 33 | At a non-split prime the correction term `H` is integral and `θ(π_p z) = θ(z)^q_p (1 + π_p H)`. |
| `exists_jetSeries_map_eq_thetaProd_pow_mul` | ThetaFunction.JetNormalForm:23 | thm | 76 | Let `f` be standard data of level `δ ≠ 0` on a standard space `V`, that is, an integral combination of images of the integral vacuum under the finite Heisenberg operators of points that `δ` makes integral above `p`, and let `N = δ δ̄`. |
| `hasNormalForm_jetSeries_atRoot` | ThetaFunction.JetNormalForm:129 | thm | 40 | **Normal form at a non-split prime.** Let `V` be a standard hermitian space over the cyclotomic extension `E = P.E s` of `ℚ(√-d)` (`IsStd`: all signs are `+1` and the adelic point is the identity matrix), and let `p` be non-split: the chara |
| `finAdeleRepresentativeModulo_inv_spec` | ThetaFunction.JetScale.Periods:70 | thm | 32 | If `N a` is integral, the rational representative `y` of `a⁻¹` modulo `p N` satisfies `a y ∈ Ô E` and `｜φ(a y)｜ = 1` for any `p`-adic embedding `φ`, extended to finite adeles. |
| `norm_iota_vacuumRoot` | ThetaFunction.JetScale.Periods:133 | thm | 30 | At a `p`-adic place `ιₚ` of `ℂ`, the absolute value of `vacuumRoot` is inverse to that of the finite idele `α = P.α s` of the Weil data at the place of `weightEmbedding ιₚ τ : y ↦ ιₚ (τ ȳ)`, for every `τ` in the CM type. |
| `span_vacuumRoot_eq` | ThetaFunction.JetScale.Periods:164 | thm | 31 | At a `p`-adic place `ιₚ` of `ℂ` with valuation ring `embValRing`, the number `vacuumRoot` generates the module spanned by `τ(𝔞̄₀)⁻¹`, the set of the `τ ȳ` with `y` in `𝔞₀⁻¹`. |
| `norm_iota_vacuumRoot_eq_one` | ThetaFunction.JetScale.Periods:240 | thm | 30 | If the prime `p` does not divide `q₁ = P.q₁ s`, the order of the roots of unity that generate `E = P.E s` over `K`, then `vacuumRoot` is a unit at the `p`-adic place `ιₚ` of `ℂ`. |
| `weilFourierCoefficient_vacuumExpansion` | ThetaFunction.SpaceTheta.CyclotomicThetaProduct:29 | thm | 27 | With a theta value of one, some Fourier coefficient is nonzero. |
| `isThetaProduct_of_fourierRepresentatives` | ThetaFunction.SpaceTheta.CyclotomicThetaProduct:163 | thm | 35 | The repeated powers of `ζ` reconstruct the theta product from the given Fourier representatives and any point where the vacuum theta function is nonzero. |
| `Space.iteratedDeriv_integral_exp_mul_realVac` | ThetaFunction.SpaceTheta.JetLines:23 | thm | 34 | Differentiation under the integral: for `f` in the Schwartz space `𝒮 V` of the hermitian space `V : Space E n 1` over the CM field `E` and a continuous conjugate-linear form `L`, the `k`-th derivative at `0` of `t ↦ ∫ exp (t * L w) * g w` i |
| `Space.taylor_line_eq_subst_jetSeries` | ThetaFunction.SpaceTheta.JetLines:60 | thm | 37 | Let `V` be a hermitian space with all signs `1` and let `f` lie in `V.finitePart`, the span of the translates of the vacuum under the finite Heisenberg operators. |
| `Space.jetSeries_eq_prod_of_entireTheta_smul` | ThetaFunction.SpaceTheta.JetLines:129 | thm | 35 | Let `V` have all signs `1`, so that `xᴴJx` is the identity at the infinite places. |
| `IsResolutionProduct.jetSeries_translate` | ThetaFunction.SpaceTheta.ResolutionProducts:105 | thm | 25 | Let `V` be a standard space, `C` a lattice in `ℂ` with complex multiplication by the integers of `K`, and `F` the resolution product of the entire functions `f i`: for every rational vector `γ`, the function `entireTheta F'` of the translat |
| `IsResolutionProduct.norm_iota_apply_le_one` | ThetaFunction.SpaceTheta.ResolutionProducts:131 | thm | 42 | Let `δ δ̄ = N ≠ 0` for an integer `δ` of `K`, and let `b δ̄` lie in the lattice `C.Λ`. |
| `sum_pullForm_resolutionLinearForm_apply` | ThetaFunction.SpaceTheta.ResolutionProducts:177 | thm | 28 | Let `w` be a tight frame of length `M` with multiplicities `m`: each `α⁻¹ * w j` is integral, where `α = P.α s` is the finite idele of the Weil data, and `∑ j, m j * Φ σ (w j) * conj (Φ τ (w j)) = M δ_{σ τ}`, where `Φ` is the CM type. |
| `resolutionProductReconstruction_spec` | ThetaFunction.SpaceTheta.ResolutionProducts:245 | thm | 83 | From the two representative systems, the Fourier reconstruction `F` is the resolution product of the monomial sections `C.monomialSection (x i)` at scale `a / conj (δ : ℂ)`. |
| `vacuumBounds_of_fourierExpansion` | ThetaFunction.SpaceTheta.VacuumData:91 | thm | 56 | A supplied Fourier expansion proves integrality and the conjugate bound for its scale. |
| `hasNormalForm_atRoot` | ThetaFunction.ThetaProducts.NormalForm:374 | thm | 44 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be  |
| `div_pow_padicValNat_coprime_and_mul_mem_Ô` | ThetaFunction.ThetaProducts.Resolution:84 | thm | 25 | Removing the entire `p`-part of a nonzero common denominator `M` preserves its ability to clear a family of finite adeles integral at the places above `p`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 375。フォルダごと：`Lib.General.NumberTheory`（55）、`Lib.Weil.Construction`（42）、`Lib.Adelic.FiniteAdeles`（41）、`Lib.CM.Integrality`（34）、`Lib.Weil.ThetaExpansions`（32）、`Lib.General.Algebra`（28）、`Lib.CM.Sigma`（28）、`Lib.CM.FormalGroup`（22）、`Lib.ClassField.Places`（16）、`Lib.Shimura.ComplexTheta`（11）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `map_star_complex` | Lib.General.NumberTheory.NumberFieldEmbeddings:104 | 8 |
| `Nat.Coprime.norm_natCast_eq_one` | Lib.General.Algebra.AdicCompletion:173 | 7 |
| `mem_Ô` | Lib.Adelic.FiniteAdeles.Basic:142 | 7 |
| `IsTightFrame.finiteImage_mem` | Lib.Weil.Construction.TightFrames:35 | 6 |
| `IsTightFrame.sum_mul_conj` | Lib.Weil.Construction.TightFrames:37 | 6 |
| `mul_mem_of_quadInt` | Lib.CM.Sigma.Basic:694 | 5 |
| `constantCoeff_negLogTheta` | Lib.CM.Integrality.LogTheta:164 | 4 |
| `Space.IsStd.signs_eq_one` | Lib.Adelic.Unitary.StandardSpaces:23 | 3 |
| `minimumCommonDenominator_spec` | Lib.Adelic.FiniteAdeles.Basic:619 | 3 |
| `Space.smul_apply` | Lib.Weil.Construction.AdelicRepresentation:1083 | 3 |
| `exists_isRepresentativeSystem_star_smul` | Lib.Weil.ThetaExpansions.FourierInversion:246 | 3 |
| `exists_isRepresentativeSystem_inv_smul` | Lib.Weil.ThetaExpansions.FourierInversion:237 | 3 |
| `norm_piPrime_lt_one` | Lib.CM.FormalGroup.PrimeNotation:313 | 3 |
| `QuadField.star_sqrtNegD` | Lib.General.NumberTheory.ImaginaryQuadraticField:188 | 3 |
| `idem_of_mem` | Lib.Adelic.FiniteAdeles.Basic:957 | 3 |

