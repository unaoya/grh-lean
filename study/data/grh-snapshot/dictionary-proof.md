## grh-snapshot：辞書（標準データのテータ級数 = θ の積 × 整な級数）

根 `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`（New.Derivatives.Vacuum.StandardDataProducts:548）。閉包：New の宣言 257（定理 172、行数の合計 2550）、Lib の宣言 2759、New のモジュール：`Derivatives.FormalGroup.CMCurve`、`Derivatives.FormalGroup.Resolution`、`Derivatives.Vacuum.AdelicRepresentatives`、`Derivatives.Vacuum.CMConstants`、`Derivatives.Vacuum.IntegralVacuumCore`、`Derivatives.Vacuum.IntegralVacuumLattice`、`Derivatives.Vacuum.ShortVectors`、`Derivatives.Vacuum.StandardDataProducts`、`Derivatives.Vacuum.TightFrames`、`Foundation.Fields.PrimeDecomposition`、`Foundation.Fields.WeilData`、`Reduction.Data.FieldsAndPlaces`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["Resolution：Resolutions of the identity, integrality above a prime, and products of theta series"]
    d27["finiteAdeleCoprimeDenominator_spec"]
  end
  subgraph s1["IntegralVacuumCore：The integral vacuum in rank one"]
    d6["exists_isThetaProduct_of_fourierRepresentatives"]
    d10["exists_smul_vac_eq_sum_of_fourierRepresentatives"]
    d22["vacuumBounds_of_fourierExpansion"]
  end
  subgraph s2["ShortVectors：準備"]
    d1["IsTightFrame.pairedFrameLength_spec"]
    d11["finiteImage_dualVector_mem"]
    d12["isCoprime_of_pow_add_conj_pow_eq"]
    d13["isTightFrame_orbit"]
    d16["pairedOrbitLength_spec"]
    d17["pairedOrbitVector_spec"]
    d18["sum_dualVector_mul_conj"]
    d21["trace_coeff_cyclotomicQuotient_div_mul_pow"]
  end
  subgraph s3["StandardDataProducts：準備"]
    d0["twistedTranslateThetaProdQuotient_spec"]
    d4["exists_intVacuum_eq_sum_of_fourierRepresentatives"]
    d7["exists_isVacuumExpansion"]
    d8[["exists_jetSeries_map_eq_thetaProd_pow_mul"]]
    d9["exists_rho_finiteImage_eq_and_mem_integralAfter"]
    d15["mem_thetaMultiples_of_jetSeries_eq_prod"]
  end
  subgraph s4["TightFrames：The lattice `𝔞₀` and the powers of `ζ`"]
    d19["sum_mul_conj_mem_quadInt"]
  end
  subgraph s5["TightFrames：Jet series as Taylor series along lines"]
    d24["Space.iteratedDeriv_integral_exp_mul_realVac"]
    d25["Space.jetSeries_eq_prod_of_entireTheta_smul"]
    d26["Space.taylor_line_eq_subst_jetSeries"]
  end
  subgraph s6["TightFrames：Vectors built from sections along a tight frame"]
    d2["IsResolutionProduct.jetSeries_translate"]
    d3["IsResolutionProduct.norm_iota_apply_le_one"]
    d5["exists_isResolutionProduct_of_fourierRepresentatives"]
    d20["sum_pullForm_resolutionLinearForm_apply"]
  end
  subgraph s7["PrimeDecomposition：The different of E and an imaginary generator"]
    d14["map_differentIdeal_adjoin_eq_span"]
  end
  subgraph s8["WeilData：The idele α and the Weil data of E"]
    d23["zetaCorrectionUnit_spec"]
  end
  d2 --> d14
  d2 --> d23
  d2 --> d25
  d3 --> d19
  d4 --> d6
  d4 --> d10
  d4 --> d22
  d5 --> d3
  d5 --> d20
  d6 --> d2
  d6 --> d5
  d7 --> d4
  d7 --> d16
  d8 --> d7
  d8 --> d9
  d8 --> d15
  d8 --> d27
  d9 --> d14
  d9 --> d23
  d11 --> d14
  d11 --> d23
  d13 --> d14
  d13 --> d23
  d15 --> d0
  d15 --> d14
  d15 --> d23
  d16 --> d12
  d16 --> d17
  d16 --> d19
  d17 --> d1
  d17 --> d11
  d17 --> d13
  d17 --> d18
  d18 --> d21
  d19 --> d14
  d19 --> d23
  d20 --> d14
  d20 --> d23
  d22 --> d14
  d22 --> d23
  d25 --> d26
  d26 --> d24
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。25 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 229 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `finiteAdeleCoprimeDenominator_spec` | Derivatives.FormalGroup.Resolution:82 | thm | 26 | The prime-to-`p` denominator clears a family that is integral above `p`. |
| `exists_smul_vac_eq_sum_of_fourierRepresentatives` | Derivatives.Vacuum.IntegralVacuumCore:86 | thm | 34 | Expand the vacuum with representatives already used for the theta product. |
| `exists_isThetaProduct_of_fourierRepresentatives` | Derivatives.Vacuum.IntegralVacuumCore:202 | thm | 29 | Use the given period representatives when constructing the theta product. |
| `vacuumBounds_of_fourierExpansion` | Derivatives.Vacuum.IntegralVacuumCore:307 | thm | 56 | A supplied Fourier expansion proves integrality and the conjugate bound for its scale. |
| `IsTightFrame.pairedFrameLength_spec` | Derivatives.Vacuum.ShortVectors:96 | thm | 40 | Let `w` be a tight frame of length `M` with multiplicities `1`, meaning each member is taken once. |
| `isTightFrame_orbit` | Derivatives.Vacuum.ShortVectors:258 | thm | 26 | Let `y` lie in the lattice `𝔞₀ = E ∩ α Ô`, that is `finiteImage id y ∈ Ô E`, and let the natural number `ν` be the sum of the `｜τ(y)｜ ^ 2` over the CM type. |
| `trace_coeff_cyclotomicQuotient_div_mul_pow` | Derivatives.Vacuum.ShortVectors:315 | thm | 27 | Euler's formula. |
| `sum_dualVector_mul_conj` | Derivatives.Vacuum.ShortVectors:343 | thm | 28 | The vectors `e i = dualVector i` are `conj β ^ j` times the basis of `E/K` dual to the powers of `ζ` under the trace. |
| `finiteImage_dualVector_mem` | Derivatives.Vacuum.ShortVectors:394 | thm | 29 | Let `β = betaKInE = (1 + √-d) / 2`, let `P'(ζ) = relDifferentGen` be the value at `ζ` of the derivative of the cyclotomic polynomial of order `q₁`, and let `j = ceilLogQ₁` be the least integer with `2 ^ j ≥ q₁`. |
| `isCoprime_of_pow_add_conj_pow_eq` | Derivatives.Vacuum.ShortVectors:424 | thm | 29 | Let `P` be the parameters, with prime `d = P.d`, and `s` a natural number. |
| `pairedOrbitVector_spec` | Derivatives.Vacuum.ShortVectors:528 | thm | 31 | Put `f = φ(q₁)` and `β = quadGen d = (1 + √-d) / 2`, and let `j = ceilLogQ₁` be the least integer with `2 ^ j ≥ q₁`. |
| `pairedOrbitLength_spec` | Derivatives.Vacuum.ShortVectors:565 | thm | 27 | Let `E = P.E s = K(ζ)`, where `K = ℚ(√-d)` and `ζ = P.ζ s` is a primitive root of unity of order `q₁ = P.q₁ s`. |
| `twistedTranslateThetaProdQuotient_spec` | Derivatives.Vacuum.StandardDataProducts:114 | thm | 29 | Let `d` be a prime congruent to `7` modulo `8`, `C` a lattice with complex multiplication by the integers of `ℚ(√-d)`, and `δ ≠ 0` such an integer, of norm `N`. |
| `exists_rho_finiteImage_eq_and_mem_integralAfter` | Derivatives.Vacuum.StandardDataProducts:193 | thm | 26 | Rational approximation preserves the translate of `F` and integrality after multiplication by `δ` above `p`. |
| `exists_intVacuum_eq_sum_of_fourierRepresentatives` | Derivatives.Vacuum.StandardDataProducts:369 | thm | 51 | The vacuum expansion uses the same representative systems as the theta product. |
| `exists_isVacuumExpansion` | Derivatives.Vacuum.StandardDataProducts:424 | thm | 55 | The integral vacuum `intVacuum V` of a standard space `V` has an expansion along a tight frame, `IsVacuumExpansion p V b w F y a`. |
| `mem_thetaMultiples_of_jetSeries_eq_prod` | Derivatives.Vacuum.StandardDataProducts:518 | thm | 29 | Let `δ ≠ 0` have norm `N`. |
| `exists_jetSeries_map_eq_thetaProd_pow_mul` | Derivatives.Vacuum.StandardDataProducts:548 | thm | 71 | Let `f` be standard data of level `δ ≠ 0` on a standard space `V`, that is, an integral combination of images of the integral vacuum under the finite Heisenberg operators of points that `δ` makes integral above `p`, and let `N = δ δ̄`. |
| `sum_mul_conj_mem_quadInt` | Derivatives.Vacuum.TightFrames:231 | thm | 27 | Let `x`, `y` in the CM field `E = P.E s` lie in `𝔞₀ = E ∩ α Ô`: the finite adeles `finiteImage id x = α⁻¹ x` and `finiteImage id y = α⁻¹ y`, with `α = P.α s`, lie in the ring `Ô E` of integral adeles. |
| `Space.iteratedDeriv_integral_exp_mul_realVac` | Derivatives.Vacuum.TightFrames:449 | thm | 34 | Differentiation under the integral: for `f` in the Schwartz space `𝒮 V` of the hermitian space `V : Space E n 1` over the CM field `E` and a continuous conjugate-linear form `L`, the `k`-th derivative at `0` of `t ↦ ∫ exp (t * L w) * g w` i |
| `Space.taylor_line_eq_subst_jetSeries` | Derivatives.Vacuum.TightFrames:486 | thm | 37 | Let `V` be a hermitian space with all signs `1` and let `f` lie in `V.finitePart`, the span of the translates of the vacuum under the finite Heisenberg operators. |
| `Space.jetSeries_eq_prod_of_entireTheta_smul` | Derivatives.Vacuum.TightFrames:575 | thm | 36 | Let `V` have all signs `1`, so that `xᴴJx` is the identity at the infinite places. |
| `IsResolutionProduct.jetSeries_translate` | Derivatives.Vacuum.TightFrames:712 | thm | 25 | Let `V` be a standard space, `C` a lattice in `ℂ` with complex multiplication by the integers of `K`, and `F` the resolution product of the entire functions `f i`: for every rational vector `γ`, the function `entireTheta F'` of the translat |
| `IsResolutionProduct.norm_iota_apply_le_one` | Derivatives.Vacuum.TightFrames:738 | thm | 42 | Let `δ δ̄ = N ≠ 0` for an integer `δ` of `K`, and let `b δ̄` lie in the lattice `C.Λ`. |
| `sum_pullForm_resolutionLinearForm_apply` | Derivatives.Vacuum.TightFrames:784 | thm | 28 | Let `w` be a tight frame of length `M` with multiplicities `m`: each `α⁻¹ * w j` is integral, where `α = P.α s` is the finite idele of the Weil data, and `∑ j, m j * Φ σ (w j) * conj (Φ τ (w j)) = M δ_{σ τ}`, where `Φ` is the CM type. |
| `exists_isResolutionProduct_of_fourierRepresentatives` | Derivatives.Vacuum.TightFrames:841 | thm | 79 | Reconstruct the product using the two representative systems at the same period. |
| `map_differentIdeal_adjoin_eq_span` | Foundation.Fields.PrimeDecomposition:171 | thm | 25 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. |
| `zetaCorrectionUnit_spec` | Foundation.Fields.WeilData:390 | thm | 29 | For parameters `P` and a level `s`, every root of unity of the CM field `E = P.E s = K(ζ)`, with `K = ℚ(√-d)`, is `δ / δ̄` for a unit `δ` of norm `1` over `K`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 294。フォルダごと：`Lib.General.NumberTheory`（50）、`Lib.Weil.Construction`（46）、`Lib.Adelic.FiniteAdeles`（39）、`Lib.Weil.ThetaExpansions`（31）、`Lib.CM.Sigma`（22）、`Lib.General.Algebra`（13）、`Lib.CM.Integrality`（13）、`Lib.Shimura.ComplexTheta`（11）、`Lib.Adelic.Unitary`（10）、`Lib.ClassField.Places`（9）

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
| `QuadField.star_sqrtNegD` | Lib.General.NumberTheory.ImaginaryQuadraticField:188 | 3 |
| `QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal` | Lib.CM.Integrality.GoodReduction:165 | 3 |
| `QuadField.mem_scaledIdeal` | Lib.CM.Integrality.GoodReduction:93 | 2 |
| `IsTightFrame.repeat_vectors` | Lib.Weil.Construction.TightFrames:40 | 2 |
| `isCompact_Ô` | Lib.Adelic.FiniteAdeles.Basic:519 | 2 |
| `minimumCommonDenominator_spec` | Lib.Adelic.FiniteAdeles.Basic:619 | 2 |

