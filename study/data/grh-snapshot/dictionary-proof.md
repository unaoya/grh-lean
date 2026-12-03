## grh-snapshot：辞書（標準データのテータ級数 = θ の積 × 整な級数）

根 `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`（New.ThetaFunction.JetNormalForm:23）。閉包：New の宣言 269（定理 182、行数の合計 2700）、Lib の宣言 2756、New のモジュール：`NumberTheory.Field.CyclotomicDifferent`、`NumberTheory.Field.CyclotomicFrames`、`NumberTheory.Field.FiniteImageTrace`、`NumberTheory.Field.PrimeDecomposition`、`NumberTheory.Field.WeilData`、`NumberTheory.General.AdelicRepresentatives`、`Setting.Parameters.FieldTower`、`Setting.Parameters.FieldsAndPlaces`、`ThetaFunction.Bridge.StandardDataProducts`、`ThetaFunction.CMConstants.CMCurve`、`ThetaFunction.CMConstants.VacuumCMConstants`、`ThetaFunction.General.DaggerForms`、`ThetaFunction.General.LineRestriction`、`ThetaFunction.JetNormalForm`、`ThetaFunction.JetScale.Periods`、`ThetaFunction.SpaceTheta.CyclotomicThetaProduct`、`ThetaFunction.SpaceTheta.JetLines`、`ThetaFunction.SpaceTheta.ResolutionProducts`、`ThetaFunction.SpaceTheta.VacuumData`、`ThetaFunction.SpaceTheta.VacuumLattice`、`ThetaFunction.ThetaProducts.Resolution`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["CyclotomicDifferent：The different of E and an imaginary generator"]
    d13["map_differentIdeal_adjoin_eq_span"]
  end
  subgraph s1["CyclotomicFrames：準備"]
    d1["IsTightFrame.pairedFrameLength_spec"]
    d6["finiteImage_dualVector_mem"]
    d9["isCoprime_of_pow_add_conj_pow_eq"]
    d11["isTightFrame_orbit"]
    d15["pairedOrbitLength_spec"]
    d16["pairedOrbitVector_spec"]
    d18["sum_dualVector_mul_conj"]
    d21["trace_coeff_cyclotomicQuotient_div_mul_pow"]
  end
  subgraph s2["FiniteImageTrace：準備"]
    d19["sum_mul_conj_mem_quadInt"]
  end
  subgraph s3["WeilData：The idele α and the Weil data of E"]
    d24["zetaCorrectionUnit_spec"]
  end
  subgraph s4["FieldTower：準備"]
    d8["irreducible_cyclotomic"]
  end
  subgraph s5["FieldsAndPlaces：Roots of unity of E and norms to K"]
    d25["zetaExponent_spec"]
  end
  subgraph s6["StandardDataProducts：準備"]
    d0["twistedTranslateThetaProdQuotient_spec"]
    d5["exists_rho_finiteImage_family_eq_and_mem_integralAfter"]
    d7["intVacuum_eq_sum_of_fourierRepresentatives"]
    d12["isVacuumExpansion_of_fourierRepresentatives"]
    d14["mem_formsWithIntegralJetQuotient_of_jetSeries_eq_prod"]
  end
  subgraph s7["JetNormalForm：準備"]
    d4[["exists_jetSeries_map_eq_thetaProd_pow_mul"]]
  end
  subgraph s8["CyclotomicThetaProduct：準備"]
    d10["isThetaProduct_of_fourierRepresentatives"]
    d23["weilFourierCoefficient_vacuumExpansion"]
  end
  subgraph s9["JetLines：準備"]
    d26["Space.iteratedDeriv_integral_exp_mul_realVac"]
    d27["Space.jetSeries_eq_prod_of_entireTheta_smul"]
    d28["Space.taylor_line_eq_subst_jetSeries"]
  end
  subgraph s10["ResolutionProducts：Vectors built from sections along a tight frame"]
    d2["IsResolutionProduct.jetSeries_translate"]
    d3["IsResolutionProduct.norm_iota_apply_le_one"]
    d17["resolutionProductReconstruction_spec"]
    d20["sum_pullForm_resolutionLinearForm_apply"]
  end
  subgraph s11["VacuumData：The integral vacuum in rank one"]
    d22["vacuumBounds_of_fourierExpansion"]
  end
  subgraph s12["Resolution：Resolutions of the identity, integrality above a prime, and products of theta series"]
    d29["div_pow_padicValNat_coprime_and_mul_mem_Ô"]
  end
  d2 --> d13
  d2 --> d24
  d2 --> d27
  d3 --> d19
  d4 --> d5
  d4 --> d12
  d4 --> d14
  d4 --> d15
  d4 --> d29
  d5 --> d13
  d5 --> d24
  d6 --> d13
  d6 --> d24
  d7 --> d10
  d7 --> d22
  d7 --> d23
  d10 --> d2
  d10 --> d17
  d11 --> d13
  d11 --> d24
  d12 --> d7
  d14 --> d0
  d14 --> d13
  d14 --> d24
  d15 --> d9
  d15 --> d16
  d15 --> d19
  d16 --> d1
  d16 --> d6
  d16 --> d11
  d16 --> d18
  d17 --> d3
  d17 --> d20
  d18 --> d21
  d19 --> d13
  d19 --> d24
  d20 --> d13
  d20 --> d24
  d21 --> d8
  d22 --> d13
  d22 --> d24
  d24 --> d25
  d25 --> d8
  d27 --> d28
  d28 --> d26
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。25 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 239 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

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
| `exists_jetSeries_map_eq_thetaProd_pow_mul` | ThetaFunction.JetNormalForm:23 | thm | 76 | Let `f` be standard data of level `δ ≠ 0` on a standard space `V`, that is, an integral combination of images of the integral vacuum under the finite Heisenberg operators of points that `δ` makes integral above `p`, and let `N = δ δ̄`. |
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
| `div_pow_padicValNat_coprime_and_mul_mem_Ô` | ThetaFunction.ThetaProducts.Resolution:84 | thm | 25 | Removing the entire `p`-part of a nonzero common denominator `M` preserves its ability to clear a family of finite adeles integral at the places above `p`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 294。フォルダごと：`Lib.General.NumberTheory`（50）、`Lib.Weil.Construction`（40）、`Lib.Adelic.FiniteAdeles`（39）、`Lib.Weil.ThetaExpansions`（31）、`Lib.CM.Sigma`（22）、`Lib.General.Algebra`（14）、`Lib.CM.Integrality`（13）、`Lib.Shimura.ComplexTheta`（11）、`Lib.Adelic.Unitary`（10）、`Lib.ClassField.Places`（9）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `IsTightFrame.sum_mul_conj` | Lib.Weil.Construction.TightFrames:37 | 6 |
| `IsTightFrame.finiteImage_mem` | Lib.Weil.Construction.TightFrames:35 | 6 |
| `map_star_complex` | Lib.General.NumberTheory.NumberFieldEmbeddings:104 | 5 |
| `mem_Ô` | Lib.Adelic.FiniteAdeles.Basic:142 | 5 |
| `mul_mem_of_quadInt` | Lib.CM.Sigma.Basic:694 | 4 |
| `algebraMap_mem_Ô` | Lib.Adelic.FiniteAdeles.Basic:546 | 3 |
| `Space.IsStd.signs_eq_one` | Lib.Adelic.Unitary.StandardSpaces:23 | 3 |
| `Space.smul_apply` | Lib.Weil.Construction.AdelicRepresentation:1083 | 3 |
| `QuadField.sqrtNegD_coe` | Lib.General.NumberTheory.ImaginaryQuadraticField:108 | 3 |
| `exists_isRepresentativeSystem_star_smul` | Lib.Weil.ThetaExpansions.FourierInversion:246 | 3 |
| `exists_isRepresentativeSystem_inv_smul` | Lib.Weil.ThetaExpansions.FourierInversion:237 | 3 |
| `QuadField.star_sqrtNegD` | Lib.General.NumberTheory.ImaginaryQuadraticField:188 | 3 |
| `QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal` | Lib.CM.Integrality.GoodReduction:165 | 3 |
| `IsTightFrame.repeat_vectors` | Lib.Weil.Construction.TightFrames:40 | 2 |
| `QuadField.mem_scaledIdeal` | Lib.CM.Integrality.GoodReduction:93 | 2 |

