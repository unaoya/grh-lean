## grh：標準データのテータ級数は正規形を持つ

根 `New.Parameters.exists_hasNormalForm_jetSeries`（New.Derivatives.Vacuum.Divisibility:156）。閉包：New の宣言 251（定理 187、行数の合計 2701）、Lib の宣言 2654、New のモジュール：`Derivatives.Divisibility.NormalForm`、`Derivatives.Field.PrimeDecomposition`、`Derivatives.Field.WeilData`、`Derivatives.FormalGroup.Resolution`、`Derivatives.FormalGroup.ThetaProducts`、`Derivatives.Vacuum.Divisibility`、`Derivatives.Vacuum.IntegralVacuum`、`Derivatives.Vacuum.JetIntegrality`、`Derivatives.Vacuum.ShortVectors`、`Derivatives.Vacuum.StandardDataProducts`、`Derivatives.Vacuum.TightFrames`、`Reduction.Data.FieldsAndPlaces`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。箱として扱い中に入らない宣言：`New.Parameters.exists_hasNormalForm`。）

```mermaid
flowchart TD
  subgraph s0["ThetaProducts：The normal form of products of theta functions"]
    d4(["箱：exists_hasNormalForm"])
  end
  subgraph s1["Divisibility：The normal form and the divisibility of standard data"]
    d5[["exists_hasNormalForm_jetSeries"]]
  end
  subgraph s2["IntegralVacuum：The integral vacuum in rank one"]
    d12["exists_mul_vacElem_integral_bounded"]
    d14["exists_smul_vac_eq_sum"]
  end
  subgraph s3["ShortVectors：準備"]
    d1["IsTightFrame.replace_pairs"]
    d8["exists_isTightFrame_coprime"]
    d9["exists_isTightFrame_factor_eq_add"]
    d15["finiteImage_dualVector_mem"]
    d16["isCoprime_of_pow_add_conj_pow_eq"]
    d17["isTightFrame_orbit"]
    d22["sum_dualVector_mul_conj"]
    d25["trace_coeff_cyclotomicQuotient_div_mul_pow"]
  end
  subgraph s4["StandardDataProducts：準備"]
    d0["exists_prod_twistedTranslate_eq_thetaProd_mul"]
    d6["exists_intVacuum_eq_sum_of_isThetaFunction"]
    d10["exists_isVacuumExpansion"]
    d11["exists_jetSeries_map_eq_thetaProd_pow_mul"]
    d18["mem_thetaMultiples_of_jetSeries_eq_prod"]
  end
  subgraph s5["TightFrames：The lattice `𝔞₀` and the powers of `ζ`"]
    d13["exists_norm_adeleExtension_alpha_mul_eq_one"]
    d19["norm_iota_periodFactor_eq_one"]
    d20["norm_iota_vacuumRoot"]
    d21["span_vacuumRoot_eq"]
    d23["sum_mul_conj_mem_quadInt"]
  end
  subgraph s6["TightFrames：Jet series as Taylor series along lines"]
    d26["Space.iteratedDeriv_integral_exp_mul_realVac"]
    d27["Space.jetSeries_eq_prod_of_entireTheta_smul"]
    d28["Space.taylor_line_eq_subst_jetSeries"]
  end
  subgraph s7["TightFrames：Vectors built from sections along a tight frame"]
    d2["IsResolutionProduct.jetSeries_translate"]
    d3["IsResolutionProduct.norm_iota_apply_le_one"]
    d7["exists_isResolutionProduct_of_isTightFrame"]
    d24["sum_pullForm_resolutionLinearForm_apply"]
  end
  d2 --> d27
  d3 --> d23
  d5 --> d4
  d5 --> d11
  d5 --> d19
  d6 --> d12
  d7 --> d3
  d7 --> d24
  d8 --> d9
  d8 --> d16
  d8 --> d23
  d9 --> d1
  d9 --> d15
  d9 --> d17
  d9 --> d22
  d10 --> d6
  d10 --> d8
  d11 --> d10
  d11 --> d18
  d12 --> d2
  d12 --> d7
  d12 --> d14
  d18 --> d0
  d19 --> d21
  d21 --> d13
  d21 --> d20
  d22 --> d25
  d27 --> d28
  d28 --> d26
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根、丸は箱。25 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 222 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `exists_hasNormalForm` | Derivatives.FormalGroup.ThetaProducts:435 | thm | 39 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be  |
| `exists_hasNormalForm_jetSeries` | Derivatives.Vacuum.Divisibility:156 | thm | 38 | **Normal form at a non-split prime.** Let `V` be a standard hermitian space over the cyclotomic extension `E = P.E s` of `ℚ(√-d)` (`IsStd`: all signs are `+1` and the adelic point is the identity matrix), and let `p` be non-split: the chara |
| `exists_smul_vac_eq_sum` | Derivatives.Vacuum.IntegralVacuum:76 | thm | 25 | Let `E` be a CM field with Weil data (the element `ȷ`, the idele `α` and the splitting character that define the Weil representation), let `V` be standard and let `δ` be integral (in the finite adelic integers `Ô E`) with `δ δ̄ = N ≠ 0`. |
| `exists_mul_vacElem_integral_bounded` | Derivatives.Vacuum.IntegralVacuum:225 | thm | 52 | The integral vacuum in rank one: a nonzero multiple of the vacuum has values at the finite points `finVec x` that are integral (`ιₚ` is the map to the `p`-adic complex numbers) and whose conjugates over `K` have modulus at most `exp (C q₁²) |
| `IsTightFrame.replace_pairs` | Derivatives.Vacuum.ShortVectors:88 | thm | 39 | Let `w` be a tight frame of length `M` with multiplicities `1`, meaning each member is taken once. |
| `isTightFrame_orbit` | Derivatives.Vacuum.ShortVectors:233 | thm | 26 | Let `y` lie in the lattice `𝔞₀ = E ∩ α Ô`, that is `finiteImage id y ∈ Ô E`, and let the natural number `ν` be the sum of the `｜τ(y)｜ ^ 2` over the CM type. |
| `trace_coeff_cyclotomicQuotient_div_mul_pow` | Derivatives.Vacuum.ShortVectors:290 | thm | 27 | Euler's formula. |
| `sum_dualVector_mul_conj` | Derivatives.Vacuum.ShortVectors:318 | thm | 28 | The vectors `e i = dualVector i` are `conj β ^ j` times the basis of `E/K` dual to the powers of `ζ` under the trace. |
| `finiteImage_dualVector_mem` | Derivatives.Vacuum.ShortVectors:369 | thm | 29 | Let `β = betaKInE = (1 + √-d) / 2`, let `P'(ζ) = relDifferentGen` be the value at `ζ` of the derivative of the cyclotomic polynomial of order `q₁`, and let `j = ceilLogQ₁` be the least integer with `2 ^ j ≥ q₁`. |
| `isCoprime_of_pow_add_conj_pow_eq` | Derivatives.Vacuum.ShortVectors:399 | thm | 29 | Let `P` be the parameters, with prime `d = P.d`, and `s` a natural number. |
| `exists_isTightFrame_factor_eq_add` | Derivatives.Vacuum.ShortVectors:460 | thm | 39 | Put `f = φ(q₁)` and `β = quadGen d = (1 + √-d) / 2`, and let `j = ceilLogQ₁` be the least integer with `2 ^ j ≥ q₁`. |
| `exists_isTightFrame_coprime` | Derivatives.Vacuum.ShortVectors:500 | thm | 27 | Let `E = P.E s = K(ζ)`, where `K = ℚ(√-d)` and `ζ = P.ζ s` is a primitive root of unity of order `q₁ = P.q₁ s`. |
| `exists_prod_twistedTranslate_eq_thetaProd_mul` | Derivatives.Vacuum.StandardDataProducts:103 | thm | 28 | Let `d` be a prime congruent to `7` modulo `8`, `C` a lattice with complex multiplication by the integers of `ℚ(√-d)`, and `δ ≠ 0` such an integer, of norm `N`. |
| `exists_intVacuum_eq_sum_of_isThetaFunction` | Derivatives.Vacuum.StandardDataProducts:316 | thm | 42 | Let `V` be a standard space, `b` a number prime to `p`, and `F` a vector of its Weil model on which the theta functional `V.θ` takes the value `1`. |
| `exists_isVacuumExpansion` | Derivatives.Vacuum.StandardDataProducts:362 | thm | 45 | The integral vacuum `intVacuum V` of a standard space `V` has an expansion along a tight frame, `IsVacuumExpansion p V b w F y a`. |
| `mem_thetaMultiples_of_jetSeries_eq_prod` | Derivatives.Vacuum.StandardDataProducts:446 | thm | 31 | Let `δ ≠ 0` have norm `N`. |
| `exists_jetSeries_map_eq_thetaProd_pow_mul` | Derivatives.Vacuum.StandardDataProducts:478 | thm | 71 | Let `f` be standard data of level `δ ≠ 0` on a standard space `V`, that is, an integral combination of images of the integral vacuum under the finite Heisenberg operators of points that `δ` makes integral above `p`, and let `N = δ δ̄`. |
| `exists_norm_adeleExtension_alpha_mul_eq_one` | Derivatives.Vacuum.TightFrames:155 | thm | 30 | Let `φ : E →+* ℂ_[p]` be an embedding of the CM field `E = P.E s`, and let `adeleExtension φ` be its extension to the finite adeles. |
| `sum_mul_conj_mem_quadInt` | Derivatives.Vacuum.TightFrames:219 | thm | 26 | Let `x`, `y` in the CM field `E = P.E s` lie in `𝔞₀ = E ∩ α Ô`: the finite adeles `finiteImage id x = α⁻¹ x` and `finiteImage id y = α⁻¹ y`, with `α = P.α s`, lie in the ring `Ô E` of integral adeles. |
| `norm_iota_vacuumRoot` | Derivatives.Vacuum.TightFrames:260 | thm | 30 | At a `p`-adic place `ιₚ` of `ℂ`, the absolute value of `vacuumRoot` is inverse to that of the finite idele `α = P.α s` of the Weil data at the place of `weightEmbedding ιₚ τ : y ↦ ιₚ (τ ȳ)`, for every `τ` in the CM type. |
| `span_vacuumRoot_eq` | Derivatives.Vacuum.TightFrames:291 | thm | 29 | At a `p`-adic place `ιₚ` of `ℂ` with valuation ring `embValRing`, the number `vacuumRoot` generates the module spanned by `τ(𝔞̄₀)⁻¹`, the set of the `τ ȳ` with `y` in `𝔞₀⁻¹`. |
| `norm_iota_periodFactor_eq_one` | Derivatives.Vacuum.TightFrames:339 | thm | 30 | If the prime `p` does not divide `q₁ = P.q₁ s`, the order of the roots of unity that generate `E = P.E s` over `K`, then `periodFactor` is a unit at the `p`-adic place `ιₚ` of `ℂ`. |
| `Space.iteratedDeriv_integral_exp_mul_realVac` | Derivatives.Vacuum.TightFrames:434 | thm | 34 | Differentiation under the integral: for `f` in the Schwartz space `𝒮 V` of the hermitian space `V : Space E n 1` over the CM field `E` and a continuous conjugate-linear form `L`, the `k`-th derivative at `0` of `t ↦ ∫ exp (t * L w) * g w` i |
| `Space.taylor_line_eq_subst_jetSeries` | Derivatives.Vacuum.TightFrames:471 | thm | 37 | Let `V` be a hermitian space with all signs `1` and let `f` lie in `V.finitePart`, the span of the translates of the vacuum under the finite Heisenberg operators. |
| `Space.jetSeries_eq_prod_of_entireTheta_smul` | Derivatives.Vacuum.TightFrames:568 | thm | 36 | Let `V` have all signs `1`, so that `xᴴJx` is the identity at the infinite places. |
| `IsResolutionProduct.jetSeries_translate` | Derivatives.Vacuum.TightFrames:719 | thm | 25 | Let `V` be a standard space, `C` a lattice in `ℂ` with complex multiplication by the integers of `K`, and `F` the resolution product of the entire functions `f i`: for every rational vector `γ`, the function `entireTheta F'` of the translat |
| `IsResolutionProduct.norm_iota_apply_le_one` | Derivatives.Vacuum.TightFrames:745 | thm | 40 | Let `δ δ̄ = N ≠ 0` for an integer `δ` of `K`, and let `b δ̄` lie in the lattice `C.Λ`. |
| `sum_pullForm_resolutionLinearForm_apply` | Derivatives.Vacuum.TightFrames:789 | thm | 28 | Let `w` be a tight frame of length `M` with multiplicities `m`: each `α⁻¹ * w j` is integral, where `α = P.α s` is the finite idele of the Weil data, and `∑ j, m j * Φ σ (w j) * conj (Φ τ (w j)) = M δ_{σ τ}`, where `Φ` is the CM type. |
| `exists_isResolutionProduct_of_isTightFrame` | Derivatives.Vacuum.TightFrames:846 | thm | 84 | Let `V` be a standard space (signs `1`, point the identity). |

Lib の入り口：New の宣言が直接使う Lib の宣言 299。フォルダごと：`Lib.Weil.Construction`（70）、`Lib.Adelic.Adeles`（53）、`Lib.General.NumberTheory`（34）、`Lib.CM.Sigma`（26）、`Lib.ClassField.Places`（19）、`Lib.Shimura.ComplexTheta`（18）、`Lib.General.Algebra`（14）、`Lib.Weil.Fock`（8）、`Lib.Adelic.Unitary`（7）、`Lib.CM.Integrality`（6）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `map_star_complex` | Lib.Adelic.Adeles.Basic:381 | 8 |
| `mem_Ô` | Lib.Adelic.Adeles.Basic:181 | 7 |
| `IsTightFrame.sum_mul_conj` | Lib.General.LinearAlgebra.PolarDecomposition:101 | 6 |
| `IsTightFrame.finiteImage_mem` | Lib.General.LinearAlgebra.PolarDecomposition:99 | 6 |
| `mul_mem_of_quadInt` | Lib.CM.Sigma.Basic:703 | 4 |
| `finAdele_mul_apply` | Lib.Adelic.Adeles.Basic:697 | 3 |
| `QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal` | Lib.CM.GoodReduction:160 | 3 |
| `QuadField.sqrtNegD_coe` | Lib.General.NumberTheory.ImaginaryQuadraticField:102 | 3 |
| `QuadField.star_sqrtNegD` | Lib.General.NumberTheory.ImaginaryQuadraticField:181 | 3 |
| `Space.smul_apply` | Lib.Weil.Construction.AdelicRepresentation:1018 | 3 |
| `adeleExtension_algebraMap` | Lib.ClassField.Places.ValuationSubrings:535 | 3 |
| `idem_of_mem` | Lib.Adelic.Adeles.Basic:923 | 3 |
| `idem_of_notMem` | Lib.Adelic.Adeles.Basic:926 | 3 |
| `Space.IsStd.signs_eq_one` | Lib.Weil.Construction.ThetaJets:71 | 3 |
| `norm_adeleExtension_le_one` | Lib.ClassField.Places.ValuationSubrings:550 | 3 |

