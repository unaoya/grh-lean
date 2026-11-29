## grh-snapshot：① の証明（New の部分）

根 `New.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（New.UpperBound.Kernels.JetConjugatesAndBounds:865）。閉包：New の宣言 237（定理 174、行数の合計 2648）、Lib の宣言 2974、New のモジュール：`Derivatives.Field.PrimeDecomposition`、`Derivatives.Field.WeilData`、`Derivatives.Vacuum.IntegralVacuum`、`Derivatives.Vacuum.ShortVectors`、`Derivatives.Vacuum.TightFrames`、`Reduction.Data.AdmissibleData`、`Reduction.Data.FieldsAndPlaces`、`UpperBound.Kernels.JetConjugatesAndBounds`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["IntegralVacuum：The integral vacuum in rank one"]
    d10["exists_isThetaProduct"]
    d11["exists_norm_gal_torsion_value_le"]
    d13["exists_smul_vac_eq_sum"]
    d30["vacuumBoundConst_spec"]
  end
  subgraph s1["IntegralVacuum：Integrality, bounds and nonvanishing of the values of θ°"]
    d20["norm_dataInner_self_le"]
  end
  subgraph s2["IntegralVacuum：Conjugates of the jets of the translates of one vector"]
    d5["IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq"]
    d7["exists_isJetConjugate_translates"]
    d12["exists_rational_translate_eq"]
    d14["finitePart_le_span_translates"]
    d19["map_zetaLinearSeries"]
    d21["norm_gal_periodFactor_div_mul_areaScale_sq"]
  end
  subgraph s3["ShortVectors：準備"]
    d31["QuadField.rationalPart_spec"]
    d38["realIntegerCoord_spec"]
  end
  subgraph s4["TightFrames：The lattice `𝔞₀` and the powers of `ζ`"]
    d16["isIntegral_relativeTrace"]
    d17["isTightFrame_pow"]
    d28["sum_mul_conj_mem_quadInt"]
  end
  subgraph s5["TightFrames：Jet series as Taylor series along lines"]
    d32["Space.eq_zero_of_jetSeries_eq_zero"]
    d33["Space.iteratedDeriv_integral_exp_mul_realVac"]
    d34["Space.jetSeries_eq_prod_of_entireTheta_smul"]
    d36["Space.taylor_line_eq_subst_jetSeries"]
    d37["mvPowerSeries_eq_of_forall_line"]
  end
  subgraph s6["TightFrames：Vectors built from sections along a tight frame"]
    d3["IsResolutionProduct.jetSeries_translate"]
    d4["IsResolutionProduct.norm_iota_apply_le_one"]
    d9["exists_isResolutionProduct_of_isTightFrame"]
    d25["normalizedShift_prod_comp_of_mem_lattice"]
    d29["sum_pullForm_resolutionLinearForm_apply"]
  end
  subgraph s7["JetConjugatesAndBounds：Galois conjugation of jets as a semilinear map"]
    d0["IsJetConjugation.exists_map_schrodingerOp"]
    d1["IsJetConjugation.map_apply_finVec"]
    d2["IsJetConjugation.norm_map_intVacuum_le"]
    d6["archSquaredLength_spec"]
    d8["exists_isJetConjugation"]
    d24["norm_omega_vac_le"]
    d26["one_le_norm_archCoords_sub"]
    d35["Space.map_selfDualAddChar_of_isJetConjugate"]
  end
  subgraph s8["JetConjugatesAndBounds：Archimedean bounds for jets"]
    d15["hasConjugateGrowth_schurCoeffPoly"]
    d18["map_jet_eq_integral"]
    d22["norm_jet_le_of_isVacuumCombination"]
    d23["norm_jet_translate_le"]
    d27[["sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"]]
    d39["sqrt_prod_pow_le_exp"]
  end
  d0 --> d32
  d2 --> d0
  d2 --> d1
  d2 --> d20
  d2 --> d24
  d2 --> d30
  d3 --> d34
  d4 --> d28
  d5 --> d19
  d6 --> d16
  d6 --> d38
  d7 --> d5
  d7 --> d10
  d7 --> d12
  d7 --> d13
  d7 --> d14
  d7 --> d21
  d8 --> d7
  d8 --> d35
  d9 --> d4
  d9 --> d25
  d9 --> d29
  d10 --> d3
  d10 --> d9
  d10 --> d17
  d15 --> d39
  d22 --> d23
  d23 --> d2
  d23 --> d8
  d23 --> d18
  d24 --> d26
  d26 --> d6
  d27 --> d15
  d27 --> d22
  d28 --> d16
  d30 --> d10
  d30 --> d11
  d30 --> d13
  d32 --> d36
  d34 --> d36
  d34 --> d37
  d35 --> d32
  d36 --> d33
  d38 --> d31
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。15 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 197 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `exists_norm_gal_torsion_value_le` | Derivatives.Vacuum.IntegralVacuum:60 | thm | 19 | The theta function `θ` of the CM lattice `cmCurve` (the lattice `Ω₀ 𝓞_K`, `Ω₀ = cmPeriod`) is the translate of its sigma function by a point of order two, normalised to `θ 0 = 1`. |
| `exists_smul_vac_eq_sum` | Derivatives.Vacuum.IntegralVacuum:80 | thm | 25 | Let `E` be a CM field with Weil data (the element `ȷ`, the idele `α` and the splitting character that define the Weil representation), let `V` be standard and let `δ` be integral (in the finite adelic integers `Ô E`) with `δ δ̄ = N ≠ 0`. |
| `exists_isThetaProduct` | Derivatives.Vacuum.IntegralVacuum:167 | thm | 24 | Let `V` be standard and let `C` be a CM lattice of area `｜Ω｜² √d / 2` that contains a multiple `Ω e`. |
| `vacuumBoundConst_spec` | Derivatives.Vacuum.IntegralVacuum:238 | thm | 52 | The fixed vacuum bound admits a nonzero scale in each rank-one space. |
| `norm_dataInner_self_le` | Derivatives.Vacuum.IntegralVacuum:428 | thm | 20 | Let a vector `f` of a standard space be read as the function `f y = θ(ϱ(y) f)` of an adelic vector `y`, with `θ` the theta functional. |
| `norm_gal_periodFactor_div_mul_areaScale_sq` | Derivatives.Vacuum.IntegralVacuum:488 | thm | 21 | Let `cmCurve` be the CM lattice `cmPeriod 𝓞_K` and `galConjugate σ` its conjugate by `σ`, with `E = P.E s`, `K = K P` and `d = P.d`. |
| `finitePart_le_span_translates` | Derivatives.Vacuum.IntegralVacuum:514 | thm | 15 | Let `V` be a space and `F` a vector of `𝒮 V`. |
| `map_zetaLinearSeries` | Derivatives.Vacuum.IntegralVacuum:530 | thm | 24 | The series `zetaLinearSeries Ω c k j` is the linear form `Ω / q₁ / areaScale * c * ∑ w, conj (Φ w ζᵏ) * z (w, j)` in the variables `z`, the sum being over the infinite places `w` of `E = P.E s`. |
| `exists_rational_translate_eq` | Derivatives.Vacuum.IntegralVacuum:555 | thm | 23 | Let `F` be a vector of the finite part, `β` a finite adele of `K` and, for each `x ∈ K`, `U x` a neighbourhood of `β x`. |
| `IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq` | Derivatives.Vacuum.IntegralVacuum:579 | thm | 28 | Let `F` be a theta product for `cmCurve` with period `cmPeriod` and level `e`, and `F'` one for the conjugate curve by `σ` with period `Ω` and level `e'`. |
| `exists_isJetConjugate_translates` | Derivatives.Vacuum.IntegralVacuum:610 | thm | 64 | For each automorphism `σ` of `ℂ` over `K` there is a finite adele `B σ` of `E` such that every standard space `V` has a vector `F` of the finite part with `θ F = 1`, whose translates `ϱ(finVec x) F` span the finite part, and, for each `σ`,  |
| `QuadField.rationalPart_spec` | Derivatives.Vacuum.ShortVectors:143 | thm | 18 | Let `d` be a prime with `d ≡ 7 mod 8`. |
| `realIntegerCoord_spec` | Derivatives.Vacuum.ShortVectors:165 | thm | 16 | Let `d` be a prime with `d ≡ 7 mod 8`. |
| `isIntegral_relativeTrace` | Derivatives.Vacuum.TightFrames:205 | thm | 18 | If `z P'(ζ)` is integral, where `P'(ζ) = relDifferentGen` generates the different of `E / K`, then the trace of `z` from `E` to `K` is an integer of `K`. |
| `sum_mul_conj_mem_quadInt` | Derivatives.Vacuum.TightFrames:228 | thm | 27 | Let `x`, `y` in the CM field `E = P.E s` lie in `𝔞₀ = E ∩ α Ô`: the finite adeles `finiteImage id x = α⁻¹ x` and `finiteImage id y = α⁻¹ y`, with `α = P.α s`, lie in the ring `Ô E` of integral adeles. |
| `isTightFrame_pow` | Derivatives.Vacuum.TightFrames:395 | thm | 17 | Orthogonality of characters: for parameters `P : Parameters`, `s : ℕ` and a primitive `q₁`-th root of unity `z` of `E = P.E s`, with `q₁ = P.q₁ s`, the powers `z ^ i`, `0 ≤ i < q₁`, are a tight frame of length `q₁` with all multiplicities ` |
| `Space.iteratedDeriv_integral_exp_mul_realVac` | Derivatives.Vacuum.TightFrames:444 | thm | 34 | Differentiation under the integral: for `f` in the Schwartz space `𝒮 V` of the hermitian space `V : Space E n 1` over the CM field `E` and a continuous conjugate-linear form `L`, the `k`-th derivative at `0` of `t ↦ ∫ exp (t * L w) * g w` i |
| `Space.taylor_line_eq_subst_jetSeries` | Derivatives.Vacuum.TightFrames:481 | thm | 37 | Let `V` be a hermitian space with all signs `1` and let `f` lie in `V.finitePart`, the span of the translates of the vacuum under the finite Heisenberg operators. |
| `Space.eq_zero_of_jetSeries_eq_zero` | Derivatives.Vacuum.TightFrames:519 | thm | 15 | For `V : Space E n 1` (all signs `1`), `f` in `V.finitePart` and `a ≠ 0`: if `V.jetSeries a f`, the Taylor series at `0` of `z ↦ V.entireTheta f (a • z)`, vanishes, then `f = 0`. |
| `mvPowerSeries_eq_of_forall_line` | Derivatives.Vacuum.TightFrames:546 | thm | 20 | Two power series over `ℂ` in finitely many variables are equal if their restrictions `rename (fun _ ↦ ()) (rescale v S)` to the line spanned by `v` agree for every vector `v`. |
| `Space.jetSeries_eq_prod_of_entireTheta_smul` | Derivatives.Vacuum.TightFrames:578 | thm | 36 | Let `V` have all signs `1`, so that `xᴴJx` is the identity at the infinite places. |
| `IsResolutionProduct.jetSeries_translate` | Derivatives.Vacuum.TightFrames:729 | thm | 25 | Let `V` be a standard space, `C` a lattice in `ℂ` with complex multiplication by the integers of `K`, and `F` the resolution product of the entire functions `f i`: for every rational vector `γ`, the function `entireTheta F'` of the translat |
| `IsResolutionProduct.norm_iota_apply_le_one` | Derivatives.Vacuum.TightFrames:755 | thm | 40 | Let `δ δ̄ = N ≠ 0` for an integer `δ` of `K`, and let `b δ̄` lie in the lattice `C.Λ`. |
| `sum_pullForm_resolutionLinearForm_apply` | Derivatives.Vacuum.TightFrames:799 | thm | 28 | Let `w` be a tight frame of length `M` with multiplicities `m`: each `α⁻¹ * w j` is integral, where `α = P.α s` is the finite idele of the Weil data, and `∑ j, m j * Φ σ (w j) * conj (Φ τ (w j)) = M δ_{σ τ}`, where `Φ` is the CM type. |
| `normalizedShift_prod_comp_of_mem_lattice` | Derivatives.Vacuum.TightFrames:829 | thm | 24 | Let each `f i` be a section of degree `m i.1` of `C`: twisted translation `C.twistedTranslate (m i.1) l` by a period `l` multiplies it by `C.multiplier l ^ m i.1`. |
| `exists_isResolutionProduct_of_isTightFrame` | Derivatives.Vacuum.TightFrames:856 | thm | 84 | Let `V` be a standard space (signs `1`, point the identity). |
| `Space.map_selfDualAddChar_of_isJetConjugate` | UpperBound.Kernels.JetConjugatesAndBounds:94 | thm | 47 | The Galois law of the additive character `selfDualAddChar` of the finite adeles, from the standard space `V = stdSpace E Unit` of rank one. |
| `exists_isJetConjugation` | UpperBound.Kernels.JetConjugatesAndBounds:142 | thm | 69 | Galois conjugates of jets. |
| `IsJetConjugation.map_apply_finVec` | UpperBound.Kernels.JetConjugatesAndBounds:235 | thm | 19 | Let `V` be a hermitian space over `E P s`, a cyclotomic extension of `K P = ℚ(√-d)`, and let `𝒮 V` be the Banach space of functions on adelic vectors on which the Heisenberg group acts. |
| `IsJetConjugation.exists_map_schrodingerOp` | UpperBound.Kernels.JetConjugatesAndBounds:255 | thm | 23 | Let `V` be a standard hermitian space over `E P s`, a cyclotomic extension of `K P = ℚ(√-d)`. |
| `archSquaredLength_spec` | UpperBound.Kernels.JetConjugatesAndBounds:307 | thm | 40 | Let `W` be a definite hermitian space over `E` (all signs `+1`), given by a matrix `J` over `E` and a point `x ∈ GL_n(𝔸)` with `xᴴ J x = 1`. |
| `one_le_norm_archCoords_sub` | UpperBound.Kernels.JetConjugatesAndBounds:348 | thm | 20 | Let `W` be a definite hermitian space (all signs `+1`) over `E = P.E s`, a cyclotomic extension of `ℚ(√-d)`, given by a matrix `J` over `E` and a point `x ∈ GL_n(𝔸)` with `xᴴ J x = 1`. |
| `norm_omega_vac_le` | UpperBound.Kernels.JetConjugatesAndBounds:389 | thm | 54 | In a definite space, given by a hermitian matrix and a point, the values of the vacuum moved by the Weil operator `ω g` are bounded by `exp ((2 d + 6) (q₁ n + 1)²)`, uniformly in `g` and in the argument. |
| `IsJetConjugation.norm_map_intVacuum_le` | UpperBound.Kernels.JetConjugatesAndBounds:446 | thm | 52 | Let `V` be a standard space of rank `n` (all signs `+1`, the point the identity matrix), and let the `σ`-semilinear map `L` conjugate jets by `σ` at the scale `t`, scaling finite translations by `b`. |
| `map_jet_eq_integral` | UpperBound.Kernels.JetConjugatesAndBounds:587 | thm | 29 | Conjugates of jets as Gaussian integrals, on a space `V` whose signs `homSigns 1 1` are all `+1`. |
| `norm_jet_translate_le` | UpperBound.Kernels.JetConjugatesAndBounds:617 | thm | 53 | Cauchy's estimate for the jets of one finite translate `ϱ(x) ω(g) (intVacuum V)` of the integral vacuum `intVacuum V` of a standard space `V` (all signs `+1`, the point the identity matrix), at scale `c * P.jetScale s`. |
| `norm_jet_le_of_isVacuumCombination` | UpperBound.Kernels.JetConjugatesAndBounds:730 | thm | 57 | Size of jets. |
| `sqrt_prod_pow_le_exp` | UpperBound.Kernels.JetConjugatesAndBounds:788 | thm | 28 | Let `L > 0`, `u` and `R` be real numbers, and let `(τ, i)` run over `Φ × I` for a finite type `Φ` and a finite set `I` of natural numbers. |
| `hasConjugateGrowth_schurCoeffPoly` | UpperBound.Kernels.JetConjugatesAndBounds:829 | thm | 35 | Growth of the matrix coefficients `z ↦ y ⬝ᵥ schur κ z *ᵥ ξ` of the Schur matrix of a lift weight `κ`. |
| `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` | UpperBound.Kernels.JetConjugatesAndBounds:865 | thm | 39 | Size of Schur jets. |

Lib の入り口：New の宣言が直接使う Lib の宣言 380。フォルダごと：`Lib.Weil.Construction`（101）、`Lib.Adelic.Adeles`（55）、`Lib.General.NumberTheory`（42）、`Lib.CM.Sigma`（21）、`Lib.Weil.DualPair`（20）、`Lib.Adelic.Unitary`（16）、`Lib.General.Analysis`（12）、`Lib.Shimura.ComplexTheta`（12）、`Lib.ClassField.Places`（11）、`Lib.GLn.SchurModule`（11）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `map_star_complex` | Lib.Adelic.Adeles.Basic:358 | 6 |
| `Space.IsStd.signs_eq_one` | Lib.Weil.Construction.ThetaJets:75 | 6 |
| `Space.rho_finVec_mem_finitePart` | Lib.Weil.Construction.VacuumProjections:851 | 5 |
| `QuadField.sqrtNegD_coe` | Lib.General.NumberTheory.ImaginaryQuadraticField:107 | 5 |
| `rootDiscr_pos` | Lib.General.NumberTheory.EmbeddingsAndDifferent:87 | 4 |
| `PlaceEmbedding.mk_Φ` | Lib.General.NumberTheory.NumberFieldEmbeddings:63 | 4 |
| `QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal` | Lib.CM.GoodReduction:165 | 3 |
| `Space.isLocallyConstant_rho_finVec` | Lib.Weil.Construction.VacuumProjections:870 | 3 |
| `Space.rho_finVec_rho_finVec` | Lib.Weil.Construction.VacuumProjections:98 | 3 |
| `Space.projReal_eq_self_of_mem_finitePart` | Lib.Weil.Construction.VacuumProjections:855 | 3 |
| `QuadField.star_sqrtNegD` | Lib.General.NumberTheory.ImaginaryQuadraticField:187 | 3 |
| `v_conjLoc` | Lib.Adelic.Adeles.Basic:465 | 3 |
| `Space.smul_apply` | Lib.Weil.Construction.AdelicRepresentation:1029 | 3 |
| `Space.vacElem_mem_finitePart` | Lib.Weil.Construction.VacuumProjections:812 | 3 |
| `toAdele_apply_snd` | Lib.Adelic.Adeles.Basic:92 | 3 |

