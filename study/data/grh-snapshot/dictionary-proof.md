## grh-snapshot：辞書（標準データのテータ級数 = θ の積 × 整な級数）

根 `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`（New.ThetaFunction.Vacuum.StandardDataProducts:573）。閉包：New の宣言 266（定理 179、行数の合計 2624）、Lib の宣言 2759、New のモジュール：`NumberTheory.Fields.CyclotomicDifferent`、`NumberTheory.Fields.PrimeDecomposition`、`NumberTheory.Fields.WeilData`、`Setting.CMConstants.CMCurve`、`Setting.CMConstants.VacuumCMConstants`、`Setting.FieldTower`、`Setting.FieldsAndPlaces`、`ThetaFunction.FormalGroup.Resolution`、`ThetaFunction.Vacuum.AdelicRepresentatives`、`ThetaFunction.Vacuum.IntegralVacuum`、`ThetaFunction.Vacuum.IntegralVacuumLattice`、`ThetaFunction.Vacuum.ShortVectors`、`ThetaFunction.Vacuum.StandardDataProducts`、`ThetaFunction.Vacuum.TightFrames`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["CyclotomicDifferent：The different of E and an imaginary generator"]
    d13["map_differentIdeal_adjoin_eq_span"]
  end
  subgraph s1["WeilData：The idele α and the Weil data of E"]
    d24["zetaCorrectionUnit_spec"]
  end
  subgraph s2["FieldTower：準備"]
    d10["irreducible_cyclotomic"]
  end
  subgraph s3["FieldsAndPlaces：Roots of unity of E and norms to K"]
    d25["zetaExponent_spec"]
  end
  subgraph s4["Resolution：Resolutions of the identity, integrality above a prime, and products of theta series"]
    d29["div_pow_padicValNat_coprime_and_mul_mem_Ô"]
  end
  subgraph s5["IntegralVacuum：The integral vacuum in rank one"]
    d4["exists_isThetaProduct_of_fourierRepresentatives"]
    d22["vacuumBounds_of_fourierExpansion"]
    d23["weilFourierCoefficient_vacuumExpansion"]
  end
  subgraph s6["ShortVectors：準備"]
    d1["IsTightFrame.pairedFrameLength_spec"]
    d8["finiteImage_dualVector_mem"]
    d11["isCoprime_of_pow_add_conj_pow_eq"]
    d12["isTightFrame_orbit"]
    d15["pairedOrbitLength_spec"]
    d16["pairedOrbitVector_spec"]
    d18["sum_dualVector_mul_conj"]
    d21["trace_coeff_cyclotomicQuotient_div_mul_pow"]
  end
  subgraph s7["StandardDataProducts：準備"]
    d0["twistedTranslateThetaProdQuotient_spec"]
    d5["exists_isVacuumExpansion"]
    d6[["exists_jetSeries_map_eq_thetaProd_pow_mul"]]
    d7["exists_rho_finiteImage_family_eq_and_mem_integralAfter"]
    d9["intVacuum_eq_sum_of_fourierRepresentatives"]
    d14["mem_thetaMultiples_of_jetSeries_eq_prod"]
  end
  subgraph s8["TightFrames：The lattice `𝔞₀` and the powers of `ζ`"]
    d19["sum_mul_conj_mem_quadInt"]
  end
  subgraph s9["TightFrames：Jet series as Taylor series along lines"]
    d26["Space.iteratedDeriv_integral_exp_mul_realVac"]
    d27["Space.jetSeries_eq_prod_of_entireTheta_smul"]
    d28["Space.taylor_line_eq_subst_jetSeries"]
  end
  subgraph s10["TightFrames：Vectors built from sections along a tight frame"]
    d2["IsResolutionProduct.jetSeries_translate"]
    d3["IsResolutionProduct.norm_iota_apply_le_one"]
    d17["resolutionProductReconstruction_spec"]
    d20["sum_pullForm_resolutionLinearForm_apply"]
  end
  d2 --> d13
  d2 --> d24
  d2 --> d27
  d3 --> d19
  d4 --> d2
  d4 --> d17
  d5 --> d9
  d5 --> d15
  d6 --> d5
  d6 --> d7
  d6 --> d14
  d6 --> d29
  d7 --> d13
  d7 --> d24
  d8 --> d13
  d8 --> d24
  d9 --> d4
  d9 --> d22
  d9 --> d23
  d12 --> d13
  d12 --> d24
  d14 --> d0
  d14 --> d13
  d14 --> d24
  d15 --> d11
  d15 --> d16
  d15 --> d19
  d16 --> d1
  d16 --> d8
  d16 --> d12
  d16 --> d18
  d17 --> d3
  d17 --> d20
  d18 --> d21
  d19 --> d13
  d19 --> d24
  d20 --> d13
  d20 --> d24
  d21 --> d10
  d22 --> d13
  d22 --> d24
  d24 --> d25
  d25 --> d10
  d27 --> d28
  d28 --> d26
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。25 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 236 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `map_differentIdeal_adjoin_eq_span` | NumberTheory.Fields.CyclotomicDifferent:122 | thm | 25 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. |
| `zetaCorrectionUnit_spec` | NumberTheory.Fields.WeilData:259 | thm | 28 | For parameters `P` and a level `s`, every root of unity of the CM field `E = P.E s = K(ζ)`, with `K = ℚ(√-d)`, is `δ / δ̄` for a unit `δ` of norm `1` over `K`. |
| `irreducible_cyclotomic` | Setting.FieldTower:176 | thm | 25 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d`, and let `s` be a natural number. |
| `zetaExponent_spec` | Setting.FieldsAndPlaces:292 | thm | 32 | For parameters `P : Parameters` and a level `s` (both implicit), every root of unity `y` (element of finite order) of the field `P.E s` is a power `ζ P s ^ k` with `k < P.q₁ s`. |
| `div_pow_padicValNat_coprime_and_mul_mem_Ô` | ThetaFunction.FormalGroup.Resolution:76 | thm | 25 | Removing the entire `p`-part of a nonzero common denominator `M` preserves its ability to clear a family of finite adeles integral at the places above `p`. |
| `weilFourierCoefficient_vacuumExpansion` | ThetaFunction.Vacuum.IntegralVacuum:80 | thm | 27 | With a theta value of one, some Fourier coefficient is nonzero. |
| `exists_isThetaProduct_of_fourierRepresentatives` | ThetaFunction.Vacuum.IntegralVacuum:190 | thm | 35 | Use the given period representatives when constructing the theta product. |
| `vacuumBounds_of_fourierExpansion` | ThetaFunction.Vacuum.IntegralVacuum:287 | thm | 56 | A supplied Fourier expansion proves integrality and the conjugate bound for its scale. |
| `IsTightFrame.pairedFrameLength_spec` | ThetaFunction.Vacuum.ShortVectors:96 | thm | 40 | Let `w` be a tight frame of length `M` with multiplicities `1`, meaning each member is taken once. |
| `isTightFrame_orbit` | ThetaFunction.Vacuum.ShortVectors:258 | thm | 26 | Let `y` lie in the lattice `𝔞₀ = E ∩ α Ô`, that is `finiteImage id y ∈ Ô E`, and let the natural number `ν` be the sum of the `｜τ(y)｜ ^ 2` over the CM type. |
| `trace_coeff_cyclotomicQuotient_div_mul_pow` | ThetaFunction.Vacuum.ShortVectors:315 | thm | 27 | Euler's formula. |
| `sum_dualVector_mul_conj` | ThetaFunction.Vacuum.ShortVectors:343 | thm | 28 | The vectors `e i = dualVector i` are `conj β ^ j` times the basis of `E/K` dual to the powers of `ζ` under the trace. |
| `finiteImage_dualVector_mem` | ThetaFunction.Vacuum.ShortVectors:394 | thm | 29 | Let `β = betaKInE = (1 + √-d) / 2`, let `P'(ζ) = relDifferentGen` be the value at `ζ` of the derivative of the cyclotomic polynomial of order `q₁`, and let `j = ceilLogQ₁` be the least integer with `2 ^ j ≥ q₁`. |
| `isCoprime_of_pow_add_conj_pow_eq` | ThetaFunction.Vacuum.ShortVectors:424 | thm | 29 | Let `P` be the parameters, with prime `d = P.d`, and `s` a natural number. |
| `pairedOrbitVector_spec` | ThetaFunction.Vacuum.ShortVectors:528 | thm | 31 | Put `f = φ(q₁)` and `β = quadGen d = (1 + √-d) / 2`, and let `j = ceilLogQ₁` be the least integer with `2 ^ j ≥ q₁`. |
| `pairedOrbitLength_spec` | ThetaFunction.Vacuum.ShortVectors:565 | thm | 27 | Let `E = P.E s = K(ζ)`, where `K = ℚ(√-d)` and `ζ = P.ζ s` is a primitive root of unity of order `q₁ = P.q₁ s`. |
| `twistedTranslateThetaProdQuotient_spec` | ThetaFunction.Vacuum.StandardDataProducts:121 | thm | 29 | Let `d` be a prime congruent to `7` modulo `8`, `C` a lattice with complex multiplication by the integers of `ℚ(√-d)`, and `δ ≠ 0` such an integer, of norm `N`. |
| `exists_rho_finiteImage_family_eq_and_mem_integralAfter` | ThetaFunction.Vacuum.StandardDataProducts:200 | thm | 33 | A finite family of rational translates preserves the Weil vectors translated by the given finite adeles and preserves integrality after multiplication by `δ` at the places above `p`. |
| `intVacuum_eq_sum_of_fourierRepresentatives` | ThetaFunction.Vacuum.StandardDataProducts:399 | thm | 46 | The integral vacuum is the sum of translates of `F` by `period - pt` with coefficient `vacuumExpansionCoefficient` for each pair of representatives. |
| `exists_isVacuumExpansion` | ThetaFunction.Vacuum.StandardDataProducts:449 | thm | 55 | The integral vacuum `intVacuum V` of a standard space `V` has an expansion along a tight frame, `IsVacuumExpansion p V b w F y a`. |
| `mem_thetaMultiples_of_jetSeries_eq_prod` | ThetaFunction.Vacuum.StandardDataProducts:543 | thm | 29 | Let `δ ≠ 0` have norm `N`. |
| `exists_jetSeries_map_eq_thetaProd_pow_mul` | ThetaFunction.Vacuum.StandardDataProducts:573 | thm | 64 | Let `f` be standard data of level `δ ≠ 0` on a standard space `V`, that is, an integral combination of images of the integral vacuum under the finite Heisenberg operators of points that `δ` makes integral above `p`, and let `N = δ δ̄`. |
| `sum_mul_conj_mem_quadInt` | ThetaFunction.Vacuum.TightFrames:231 | thm | 27 | Let `x`, `y` in the CM field `E = P.E s` lie in `𝔞₀ = E ∩ α Ô`: the finite adeles `finiteImage id x = α⁻¹ x` and `finiteImage id y = α⁻¹ y`, with `α = P.α s`, lie in the ring `Ô E` of integral adeles. |
| `Space.iteratedDeriv_integral_exp_mul_realVac` | ThetaFunction.Vacuum.TightFrames:467 | thm | 34 | Differentiation under the integral: for `f` in the Schwartz space `𝒮 V` of the hermitian space `V : Space E n 1` over the CM field `E` and a continuous conjugate-linear form `L`, the `k`-th derivative at `0` of `t ↦ ∫ exp (t * L w) * g w` i |
| `Space.taylor_line_eq_subst_jetSeries` | ThetaFunction.Vacuum.TightFrames:504 | thm | 37 | Let `V` be a hermitian space with all signs `1` and let `f` lie in `V.finitePart`, the span of the translates of the vacuum under the finite Heisenberg operators. |
| `Space.jetSeries_eq_prod_of_entireTheta_smul` | ThetaFunction.Vacuum.TightFrames:593 | thm | 36 | Let `V` have all signs `1`, so that `xᴴJx` is the identity at the infinite places. |
| `IsResolutionProduct.jetSeries_translate` | ThetaFunction.Vacuum.TightFrames:724 | thm | 25 | Let `V` be a standard space, `C` a lattice in `ℂ` with complex multiplication by the integers of `K`, and `F` the resolution product of the entire functions `f i`: for every rational vector `γ`, the function `entireTheta F'` of the translat |
| `IsResolutionProduct.norm_iota_apply_le_one` | ThetaFunction.Vacuum.TightFrames:750 | thm | 42 | Let `δ δ̄ = N ≠ 0` for an integer `δ` of `K`, and let `b δ̄` lie in the lattice `C.Λ`. |
| `sum_pullForm_resolutionLinearForm_apply` | ThetaFunction.Vacuum.TightFrames:796 | thm | 28 | Let `w` be a tight frame of length `M` with multiplicities `m`: each `α⁻¹ * w j` is integral, where `α = P.α s` is the finite idele of the Weil data, and `∑ j, m j * Φ σ (w j) * conj (Φ τ (w j)) = M δ_{σ τ}`, where `Φ` is the CM type. |
| `resolutionProductReconstruction_spec` | ThetaFunction.Vacuum.TightFrames:864 | thm | 81 | The Fourier reconstruction is the resolution product, has integral values and satisfies the theta translation law for the lattice scaled by the conjugate of `δ`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 295。フォルダごと：`Lib.General.NumberTheory`（50）、`Lib.Weil.Construction`（46）、`Lib.Adelic.FiniteAdeles`（39）、`Lib.Weil.ThetaExpansions`（31）、`Lib.CM.Sigma`（22）、`Lib.General.Algebra`（14）、`Lib.CM.Integrality`（13）、`Lib.Shimura.ComplexTheta`（11）、`Lib.Adelic.Unitary`（10）、`Lib.ClassField.Places`（9）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `IsTightFrame.sum_mul_conj` | Lib.Weil.Construction.TightFrames:37 | 6 |
| `IsTightFrame.finiteImage_mem` | Lib.Weil.Construction.TightFrames:35 | 6 |
| `map_star_complex` | Lib.General.NumberTheory.NumberFieldEmbeddings:104 | 5 |
| `mem_Ô` | Lib.Adelic.FiniteAdeles.Basic:142 | 5 |
| `mul_mem_of_quadInt` | Lib.CM.Sigma.Basic:694 | 4 |
| `algebraMap_mem_Ô` | Lib.Adelic.FiniteAdeles.Basic:546 | 3 |
| `Space.IsStd.signs_eq_one` | Lib.Adelic.Unitary.StandardSpaces:23 | 3 |
| `Space.smul_apply` | Lib.Weil.Construction.AdelicRepresentation:1040 | 3 |
| `QuadField.sqrtNegD_coe` | Lib.General.NumberTheory.ImaginaryQuadraticField:108 | 3 |
| `exists_isRepresentativeSystem_star_smul` | Lib.Weil.ThetaExpansions.FourierInversion:246 | 3 |
| `exists_isRepresentativeSystem_inv_smul` | Lib.Weil.ThetaExpansions.FourierInversion:237 | 3 |
| `QuadField.star_sqrtNegD` | Lib.General.NumberTheory.ImaginaryQuadraticField:188 | 3 |
| `QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal` | Lib.CM.Integrality.GoodReduction:165 | 3 |
| `QuadField.mem_scaledIdeal` | Lib.CM.Integrality.GoodReduction:93 | 2 |
| `IsTightFrame.repeat_vectors` | Lib.Weil.Construction.TightFrames:40 | 2 |

