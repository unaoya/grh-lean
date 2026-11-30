## grh-snapshot：② の証明（New の部分）

根 `New.Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize`（New.OneLift.HeckeValues.AlgebraicPartSize:363）。閉包：New の宣言 470（定理 297、行数の合計 5101）、Lib の宣言 5478、New のモジュール：`Derivatives.FormalGroup.CMCurve`、`Derivatives.Vacuum.AdelicRepresentatives`、`Derivatives.Vacuum.IntegralVacuum`、`Derivatives.Vacuum.TightFrames`、`Determinant.Norms.AdjointThetaLift`、`Determinant.Norms.LiftPairings`、`Determinant.Norms.VectorKernel`、`Foundation.Fields.ChosenPlaces`、`Foundation.Fields.LevelAndTwists`、`Foundation.Fields.PrimeDecomposition`、`Foundation.Fields.WeilData`、`Foundation.Objects.AuxiliaryPair`、`Foundation.Objects.LabelsAndIndexTypes`、`Foundation.Objects.LiftChains`、`OneLift.HeckeValues.AlgebraicPartSize`、`OneLift.HeckeValues.CharacterLift`、`OneLift.HeckeValues.CharacterLiftNorm`、`Reduction.Data.AdmissibleData`、`Reduction.Data.FieldsAndPlaces`、`Reduction.Data.Magnitudes`、`UpperBound.Kernels.JetConjugatesAndBounds`、`UpperBound.Objects.Rows`、`UpperBound.Size.Estimates`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["IntegralVacuum：The integral vacuum in rank one"]
    d33["exists_isThetaProduct_of_fourierRepresentatives"]
    d35["exists_smul_vac_eq_sum_of_fourierRepresentatives"]
    d42["vacuumBounds_of_fourierExpansion"]
  end
  subgraph s1["IntegralVacuum：Conjugates of the jets of the translates of one vector"]
    d29["IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq"]
    d30["exists_isJetConjugate_translates"]
    d34["exists_rational_translate_eq"]
  end
  subgraph s2["TightFrames：The lattice `𝔞₀` and the powers of `ζ`"]
    d40["sum_mul_conj_mem_quadInt"]
  end
  subgraph s3["TightFrames：Jet series as Taylor series along lines"]
    d45["Space.iteratedDeriv_integral_exp_mul_realVac"]
    d46["Space.jetSeries_eq_prod_of_entireTheta_smul"]
    d48["Space.taylor_line_eq_subst_jetSeries"]
  end
  subgraph s4["TightFrames：Vectors built from sections along a tight frame"]
    d27["IsResolutionProduct.jetSeries_translate"]
    d28["IsResolutionProduct.norm_iota_apply_le_one"]
    d32["exists_isResolutionProduct_of_fourierRepresentatives"]
    d41["sum_pullForm_resolutionLinearForm_apply"]
  end
  subgraph s5["AdjointThetaLift：Formulas for lift and descent, and the block datum"]
    d5["DescentPair.blockFn_normSq"]
    d7["DescentPair.exists_reductionGL_eq_submatrix_of_blockFn_ne_zero"]
    d8["DescentPair.isSharpFn_blockFn"]
  end
  subgraph s6["LiftPairings：準備"]
    d26["LevelPlaces.LevelForm.inner_eq_petersson"]
  end
  subgraph s7["VectorKernel：準備"]
    d12["DescentPair.vectorKernel_equivariant"]
  end
  subgraph s8["PrimeDecomposition：The different of E and an imaginary generator"]
    d37["map_differentIdeal_adjoin_eq_span"]
    d44["zetaFactorPhase_spec"]
  end
  subgraph s9["PrimeDecomposition：Decomposition of rational primes in E"]
    d36["forall_map_galOfPlaceInt_eq_pow_iff"]
    d38["map_galOfPlaceInt_eq_pow_iff_eq_frobElem_pow"]
  end
  subgraph s10["WeilData：The idele α and the Weil data of E"]
    d43["zetaCorrectionUnit_spec"]
  end
  subgraph s11["WeilData：The number s₀ and the absolute values of its conjugates"]
    d39["norm_gal_vacuumRoot"]
  end
  subgraph s12["AuxiliaryPair：The block datum as a sum of translates, and the action of the level on it"]
    d10["DescentPair.omega_blockDatum_eq_smul"]
    d11["DescentPair.residueBlockDatum_inv_mul_mul"]
  end
  subgraph s13["AuxiliaryPair：The real datum and the normalized descent"]
    d3["DescentPair.FitsParams.isJointHighest_productOfMinors"]
    d4["DescentPair.FitsParams.lowestKType_eq_staircaseWeight"]
    d6["DescentPair.conjKernel_equivariant"]
    d9["DescentPair.normalizedDescent_eq_smul_star_lift_swap"]
  end
  subgraph s14["AlgebraicPartSize：Galois conjugates of the squared norm of the lift"]
    d0[["Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize"]]
    d1["Data.CriticalPair.exists_norm_map_inner_trivialLift_eq_mul"]
    d2["Data.trivialLiftLogConstant_spec"]
  end
  subgraph s15["CharacterLift：The lift and the descent"]
    d17["LValueData.fockPoly_eq_schurCoeffPoly"]
    d23["LValueData.theta_pairThetaKernel_omega_fockDatum"]
    d25["LValueData.trivialLift_eq_stdClassSum_translate"]
  end
  subgraph s16["CharacterLift：Galois conjugates of the lift"]
    d21["LValueData.map_pairWeilFinite_blockDatum"]
    d22["LValueData.map_trivialLift"]
  end
  subgraph s17["CharacterLiftNorm：The lift of the constant function and the squared norm"]
    d13["LValueData.blockMass_eq_blockMeanSquare_div"]
    d14["LValueData.blockMeanSquare_mul_relIndex_mul_prod_eq_pow"]
    d15["LValueData.eulerProd_indicator_placeSign"]
    d16["LValueData.fockPairing_fockPoly_highestVector"]
    d18["LValueData.inner_thetaLift_constForm_self"]
    d19["LValueData.inner_trivialLift_self_eq_L"]
    d20["LValueData.integral_fockInner_realPairWeil"]
    d24["LValueData.trivialLift_eq_smul_thetaLift"]
  end
  subgraph s18["JetConjugatesAndBounds：Galois conjugation of jets as a semilinear map"]
    d31["exists_isJetConjugation"]
    d47["Space.map_selfDualAddChar_of_isJetConjugate"]
  end
  d0 --> d1
  d0 --> d2
  d0 --> d42
  d1 --> d22
  d1 --> d38
  d2 --> d19
  d2 --> d37
  d2 --> d43
  d4 --> d3
  d6 --> d10
  d8 --> d5
  d8 --> d7
  d8 --> d10
  d9 --> d6
  d10 --> d11
  d12 --> d6
  d18 --> d4
  d18 --> d8
  d18 --> d13
  d18 --> d20
  d18 --> d26
  d19 --> d14
  d19 --> d15
  d19 --> d18
  d19 --> d24
  d20 --> d16
  d20 --> d17
  d21 --> d37
  d21 --> d43
  d22 --> d21
  d22 --> d25
  d22 --> d31
  d23 --> d10
  d23 --> d17
  d24 --> d4
  d24 --> d9
  d24 --> d12
  d24 --> d23
  d24 --> d25
  d25 --> d10
  d27 --> d37
  d27 --> d43
  d27 --> d46
  d28 --> d40
  d29 --> d37
  d29 --> d43
  d30 --> d29
  d30 --> d33
  d30 --> d34
  d30 --> d35
  d30 --> d39
  d31 --> d30
  d31 --> d47
  d32 --> d28
  d32 --> d41
  d33 --> d27
  d33 --> d32
  d34 --> d37
  d34 --> d43
  d36 --> d37
  d38 --> d36
  d39 --> d37
  d39 --> d43
  d39 --> d44
  d40 --> d37
  d40 --> d43
  d41 --> d37
  d41 --> d43
  d42 --> d37
  d42 --> d43
  d46 --> d48
  d47 --> d48
  d48 --> d45
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。25 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 421 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `exists_smul_vac_eq_sum_of_fourierRepresentatives` | Derivatives.Vacuum.IntegralVacuum:88 | thm | 35 | Expand the vacuum with representatives already used for the theta product. |
| `exists_isThetaProduct_of_fourierRepresentatives` | Derivatives.Vacuum.IntegralVacuum:205 | thm | 30 | Use the given period representatives when constructing the theta product. |
| `vacuumBounds_of_fourierExpansion` | Derivatives.Vacuum.IntegralVacuum:321 | thm | 57 | A supplied Fourier expansion proves integrality and the conjugate bound for its scale. |
| `exists_rational_translate_eq` | Derivatives.Vacuum.IntegralVacuum:650 | thm | 27 | Let `F` be a vector of the finite part, `β` a finite adele of `K` and, for each `x ∈ K`, `U x` a neighbourhood of `β x`. |
| `IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq` | Derivatives.Vacuum.IntegralVacuum:678 | thm | 28 | Let `F` be a theta product for `cmCurve` with period `cmPeriod` and level `e`, and `F'` one for the conjugate curve by `σ` with period `Ω` and level `e'`. |
| `exists_isJetConjugate_translates` | Derivatives.Vacuum.IntegralVacuum:714 | thm | 60 | For each automorphism `σ` of `ℂ` over `K` there is a finite adele `B σ` of `E` such that every standard space `V` has a vector `F` of the finite part with `θ F = 1`, whose translates `ϱ(finVec x) F` span the finite part, and, for each `σ`,  |
| `sum_mul_conj_mem_quadInt` | Derivatives.Vacuum.TightFrames:233 | thm | 27 | Let `x`, `y` in the CM field `E = P.E s` lie in `𝔞₀ = E ∩ α Ô`: the finite adeles `finiteImage id x = α⁻¹ x` and `finiteImage id y = α⁻¹ y`, with `α = P.α s`, lie in the ring `Ô E` of integral adeles. |
| `Space.iteratedDeriv_integral_exp_mul_realVac` | Derivatives.Vacuum.TightFrames:451 | thm | 34 | Differentiation under the integral: for `f` in the Schwartz space `𝒮 V` of the hermitian space `V : Space E n 1` over the CM field `E` and a continuous conjugate-linear form `L`, the `k`-th derivative at `0` of `t ↦ ∫ exp (t * L w) * g w` i |
| `Space.taylor_line_eq_subst_jetSeries` | Derivatives.Vacuum.TightFrames:488 | thm | 37 | Let `V` be a hermitian space with all signs `1` and let `f` lie in `V.finitePart`, the span of the translates of the vacuum under the finite Heisenberg operators. |
| `Space.jetSeries_eq_prod_of_entireTheta_smul` | Derivatives.Vacuum.TightFrames:577 | thm | 36 | Let `V` have all signs `1`, so that `xᴴJx` is the identity at the infinite places. |
| `IsResolutionProduct.jetSeries_translate` | Derivatives.Vacuum.TightFrames:714 | thm | 25 | Let `V` be a standard space, `C` a lattice in `ℂ` with complex multiplication by the integers of `K`, and `F` the resolution product of the entire functions `f i`: for every rational vector `γ`, the function `entireTheta F'` of the translat |
| `IsResolutionProduct.norm_iota_apply_le_one` | Derivatives.Vacuum.TightFrames:740 | thm | 42 | Let `δ δ̄ = N ≠ 0` for an integer `δ` of `K`, and let `b δ̄` lie in the lattice `C.Λ`. |
| `sum_pullForm_resolutionLinearForm_apply` | Derivatives.Vacuum.TightFrames:786 | thm | 28 | Let `w` be a tight frame of length `M` with multiplicities `m`: each `α⁻¹ * w j` is integral, where `α = P.α s` is the finite idele of the Weil data, and `∑ j, m j * Φ σ (w j) * conj (Φ τ (w j)) = M δ_{σ τ}`, where `Φ` is the CM type. |
| `exists_isResolutionProduct_of_fourierRepresentatives` | Derivatives.Vacuum.TightFrames:843 | thm | 80 | Reconstruct the product using the two representative systems at the same period. |
| `DescentPair.blockFn_normSq` | Determinant.Norms.AdjointThetaLift:481 | thm | 48 | The squared norm of the block datum `O.blockFn`: the sum of `｜O.blockFn x｜²` over the `n × r` matrices `x` modulo the product `π_M Q = O.levelModulus 1` of the chosen places `M` and the places `Q` of the twist, two finite families of places |
| `DescentPair.exists_reductionGL_eq_submatrix_of_blockFn_ne_zero` | Determinant.Norms.AdjointThetaLift:530 | thm | 35 | Let `x` be an `n × r` matrix modulo the product `π_M Q = O.levelModulus 1` of the chosen places `M` and the places `Q` of the twist, and suppose that the block datum `O.blockFn` does not vanish at `x`: at each chosen place `x` is the inclus |
| `DescentPair.isSharpFn_blockFn` | Determinant.Norms.AdjointThetaLift:566 | thm | 26 | Let `π_M Q = O.levelModulus 1` be the product of the chosen places and the places of the twist. |
| `LevelPlaces.LevelForm.inner_eq_petersson` | Determinant.Norms.LiftPairings:23 | thm | 27 | On a standard space `V` with signs `s`, let `l` be twice the Harish-Chandra parameter of the weight `(κ, e)`. |
| `DescentPair.vectorKernel_equivariant` | Determinant.Norms.VectorKernel:96 | thm | 36 | Let `O` be a descent pair over a CM field `E` with Weil data, let `g` be an adelic point of the unitary group of `W`, whose signs are `O.signs`, and `x` a finite point of `U(V)`. |
| `map_differentIdeal_adjoin_eq_span` | Foundation.Fields.PrimeDecomposition:172 | thm | 25 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. |
| `zetaFactorPhase_spec` | Foundation.Fields.PrimeDecomposition:315 | thm | 38 | Each explicitly phased factor is real and its phase has norm one. |
| `forall_map_galOfPlaceInt_eq_pow_iff` | Foundation.Fields.PrimeDecomposition:516 | thm | 39 | Let `E = P.E s`, `p ∤ q₁ = P.q₁ s` be prime, and `φ : 𝓞 E → R` a ring map to characteristic `p`. |
| `map_galOfPlaceInt_eq_pow_iff_eq_frobElem_pow` | Foundation.Fields.PrimeDecomposition:585 | thm | 30 | Let `p ∤ q₁ d` be prime, `φ : 𝓞 E → R` a ring map to a domain of characteristic `p`, and `c` the identity or complex conjugation, with sign `e`. |
| `zetaCorrectionUnit_spec` | Foundation.Fields.WeilData:393 | thm | 29 | For parameters `P` and a level `s`, every root of unity of the CM field `E = P.E s = K(ζ)`, with `K = ℚ(√-d)`, is `δ / δ̄` for a unit `δ` of norm `1` over `K`. |
| `norm_gal_vacuumRoot` | Foundation.Fields.WeilData:525 | thm | 39 | Let `E = K(ζ)` with `K = ℚ(√-d)`, and let `f` be the number of infinite places of `E`. |
| `DescentPair.residueBlockDatum_inv_mul_mul` | Foundation.Objects.AuxiliaryPair:574 | thm | 41 | Here M and Q are the families of places indexed by `O.ChosenIndex` and `O.TwistIndex`, and ψ_w is `O.tamePart w`. |
| `DescentPair.omega_blockDatum_eq_smul` | Foundation.Objects.AuxiliaryPair:616 | thm | 49 | Here M and Q are the places `O.chosenPlace` and those indexed by `O.TwistIndex`, and ψ_w is `O.tamePart w`. |
| `DescentPair.FitsParams.isJointHighest_productOfMinors` | Foundation.Objects.AuxiliaryPair:863 | thm | 44 | If l fits O, consider the standard Fock dual pair on the variables n × r with signs 1 on the rows and `O.signs` on the columns and weights r₋ (the number of minus signs) and −(⌊n/2⌋ + `O.weight w`). |
| `DescentPair.FitsParams.lowestKType_eq_staircaseWeight` | Foundation.Objects.AuxiliaryPair:908 | thm | 33 | If l fits O, the lowest K-type of −l_w on W is `New.staircaseWeight`, the column weight of the staircase, that is, of the product over both signs and all p < n of the leading p × p minors to the powers k⁺(p) = `O.colsPlus w p` (sign 1) and  |
| `DescentPair.conjKernel_equivariant` | Foundation.Objects.AuxiliaryPair:1014 | thm | 25 | For rational γ in U(I_n) and k in the level, the kernel `New.DescentPair.conjKernel` with vector c(k)ρ(γ)v at (g, γxk) equals that with vector v at (g, x). |
| `DescentPair.normalizedDescent_eq_smul_star_lift_swap` | Foundation.Objects.AuxiliaryPair:1040 | thm | 45 | The normalized descent θΞ = `O.normalizedDescent Ξ`, for a form `Ξ : O.FormV` on V, equals d · [`stdLevel` : `O.levelGroup`] times the descent of Ξ♮ from V to W by the datum `O.fockDatum v⁺` = v_{P_{v⁺}} ⊗ `O.blockDatum`. |
| `Data.CriticalPair.exists_norm_map_inner_trivialLift_eq_mul` | OneLift.HeckeValues.AlgebraicPartSize:224 | thm | 68 | Let `σ` be an automorphism of `ℂ` over the imaginary quadratic field `K = ℚ(i√d)` of the parameters `P`. |
| `Data.trivialLiftLogConstant_spec` | OneLift.HeckeValues.AlgebraicPartSize:315 | thm | 47 | Uniform bound and identity of `exists_log_norm_inner_trivialLift_eq` for this constant. |
| `Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize` | OneLift.HeckeValues.AlgebraicPartSize:363 | thm | 57 | Size of the conjugates of `‖φ‖²`, where `φ = trivialLift H .one` is the normalised theta lift to the definite `U(n)` of the character `ν` of a pair `p = (ν, z)`, without twist. |
| `LValueData.trivialLift_eq_stdClassSum_translate` | OneLift.HeckeValues.CharacterLift:251 | thm | 25 | Let `X` be data for a lift from `U(1)`, and let `z` be a finite adelic point of `U(1)`. |
| `LValueData.fockPoly_eq_schurCoeffPoly` | OneLift.HeckeValues.CharacterLift:304 | thm | 29 | The Fock polynomial of a coordinate vector `η` for the weight `κ` of `X.descentPair` is the matrix coefficient `z ↦ (ηᵀ G) S_κ(z) 1` (`New.schurCoeffPoly`) of the Schur matrix `S_κ`, where `G = weylGramOver` is the Gram matrix of the weight |
| `LValueData.theta_pairThetaKernel_omega_fockDatum` | OneLift.HeckeValues.CharacterLift:336 | thm | 26 | Let `X` be data for a lift from `U(1)`. |
| `LValueData.map_pairWeilFinite_blockDatum` | OneLift.HeckeValues.CharacterLift:553 | thm | 112 | Let `L` be a `σ`-semilinear map on the Schwartz space of `stdLineHom`, the space `Hom(W, V)` of columns for the standard spaces `W`, `V` of ranks `1` and `card n = 2 * m`. |
| `LValueData.map_trivialLift` | OneLift.HeckeValues.CharacterLift:666 | thm | 110 | Conjugates of the lift. |
| `LValueData.trivialLift_eq_smul_thetaLift` | OneLift.HeckeValues.CharacterLiftNorm:163 | thm | 28 | The lift `X.trivialLift` is the theta lift `Θ_W 1` of the constant function `1` on `U(1)`, times the index of the principal level at the chosen places. |
| `LValueData.fockPairing_fockPoly_highestVector` | OneLift.HeckeValues.CharacterLiftNorm:254 | thm | 29 | Let `X` be lift data and `κ = X.descentPair.columnCount` the weight with one row of length `X.rowLength τ` at each infinite place `τ`. |
| `LValueData.blockMass_eq_blockMeanSquare_div` | OneLift.HeckeValues.CharacterLiftNorm:324 | thm | 26 | For lift data `X` the block datum `Ψ = X.descentPair.blockFn` is a function of the columns `x` of length `card n` modulo the places of `X`: it is zero unless `x` reduces at each `X.chosenPlace` to one fixed basis vector, and then it is the  |
| `LValueData.blockMeanSquare_mul_relIndex_mul_prod_eq_pow` | OneLift.HeckeValues.CharacterLiftNorm:365 | thm | 37 | A place of the lift data `X` of norm `q` enters the norm of the lift, besides the index of `X.chosenLevel` at a chosen place, through three factors: * its factor in `blockMeanSquare`, the mean square of the block datum: `q ^ (-N)` at a plac |
| `LValueData.integral_fockInner_realPairWeil` | OneLift.HeckeValues.CharacterLiftNorm:403 | thm | 33 | For lift data `X` let `v` be the Fock vector (`polyVector`) of the polynomial `fockPoly η` of the highest weight vector `η` of the weight `X.descentPair.columnCount`, which has one row of length `X.rowLength τ` at each infinite place `τ`; t |
| `LValueData.inner_thetaLift_constForm_self` | OneLift.HeckeValues.CharacterLiftNorm:439 | thm | 59 | The inner product formula for the constant function `1` on `U(1)`. |
| `LValueData.eulerProd_indicator_placeSign` | OneLift.HeckeValues.CharacterLiftNorm:507 | thm | 29 | For lift data `X` let the rank be `card n = 2 * k` with `1 < k`. |
| `LValueData.inner_trivialLift_self_eq_L` | OneLift.HeckeValues.CharacterLiftNorm:537 | thm | 42 | The squared norm of the lift `X.trivialLift`. |
| `Space.map_selfDualAddChar_of_isJetConjugate` | UpperBound.Kernels.JetConjugatesAndBounds:94 | thm | 51 | The Galois law of the additive character `selfDualAddChar` of the finite adeles, from the standard space `V = stdSpace E Unit` of rank one. |
| `exists_isJetConjugation` | UpperBound.Kernels.JetConjugatesAndBounds:168 | thm | 65 | Galois conjugates of jets. |

Lib の入り口：New の宣言が直接使う Lib の宣言 714。フォルダごと：`Lib.Weil.Construction`（93）、`Lib.Adelic.AutomorphicForms`（68）、`Lib.General.NumberTheory`（58）、`Lib.Weil.DualPair`（57）、`Lib.GLn.SchurModule`（55）、`Lib.Adelic.Unitary`（51）、`Lib.Adelic.FiniteAdeles`（48）、`Lib.Adelic.Hecke`（25）、`Lib.CM.Sigma`（21）、`Lib.ClassField.HeckeCharacter`（20）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `map_star_complex` | Lib.General.NumberTheory.NumberFieldEmbeddings:104 | 9 |
| `IsConjApart.injective` | Lib.Adelic.Unitary.CongruenceLevels:265 | 6 |
| `FinPlace.q_bounds` | Lib.General.NumberTheory.FinitePlaces:43 | 6 |
| `card_ResField` | Lib.Adelic.FiniteAdeles.Basic:481 | 5 |
| `Space.IsStd.signs_eq_one` | Lib.Adelic.Unitary.StandardSpaces:23 | 4 |
| `IsConjApart.star_ne` | Lib.Adelic.Unitary.CongruenceLevels:267 | 4 |
| `PlaceEmbedding.mk_Φ` | Lib.General.NumberTheory.NumberFieldEmbeddings:67 | 4 |
| `rootDiscr_pos` | Lib.General.NumberTheory.EmbeddingsAndDifferent:87 | 4 |
| `Space.rho_finVec_mem_finitePart` | Lib.Weil.Construction.VacuumProjections:800 | 3 |
| `Modulus.mem_places_of_ideal_eq_prod` | Lib.Weil.DualPair.LevelModulus:122 | 3 |
| `LevelPlaces.ideal_levelModulus_one` | Lib.Weil.DualPair.LevelModulus:91 | 3 |
| `Modulus.matrix_eq_iff_map_modulusResidue_eq` | Lib.Weil.DualPair.LevelModulus:127 | 3 |
| `QuadField.sqrtNegD_coe` | Lib.General.NumberTheory.ImaginaryQuadraticField:108 | 3 |
| `Rows.reductionGL_map_modulusResidue` | Lib.Weil.DualPair.LevelModulus:163 | 3 |
| `Space.isLocallyConstant_rho_finVec` | Lib.Weil.Construction.VacuumProjections:819 | 3 |

