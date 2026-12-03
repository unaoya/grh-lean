## grh-snapshot：② の証明（New の部分）

根 `New.Data.CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq`（New.ThetaLift.PairLifts.PairLiftConjugateNorm:325）。閉包：New の宣言 489（定理 312、行数の合計 5255）、Lib の宣言 5488、New のモジュール：`AutomorphicForm.Levels.TwistLevels`、`NumberTheory.Field.CyclotomicDifferent`、`NumberTheory.Field.CyclotomicFrames`、`NumberTheory.Field.FiniteImageTrace`、`NumberTheory.Field.InfinitePlacePermutation`、`NumberTheory.Field.PrimeDecomposition`、`NumberTheory.Field.SplitPrimePlaces`、`NumberTheory.Field.WeilData`、`NumberTheory.General.AdelicRepresentatives`、`NumberTheory.Levels.LevelM.ArchimedeanGeneratorNorm`、`NumberTheory.Levels.LevelM.ChosenPlaceFamily`、`NumberTheory.Levels.LevelM.ChosenPlaces`、`NumberTheory.Levels.LevelM.ChosenResidueGroupOrders`、`NumberTheory.Twists.CriticalPairs`、`NumberTheory.Twists.TameCharacters`、`NumberTheory.Twists.TwistConductorPlaces`、`Setting.Data`、`Setting.Parameters.FieldTower`、`Setting.Parameters.FieldsAndPlaces`、`Setting.Sizes.Magnitudes`、`ThetaFunction.CMConstants.CMCurve`、`ThetaFunction.CMConstants.VacuumCMConstants`、`ThetaFunction.Galois.ConjugateTranslates`、`ThetaFunction.Galois.JetConjugationData`、`ThetaFunction.GaloisConjugation`、`ThetaFunction.General.LineRestriction`、`ThetaFunction.JetScale.Periods`、`ThetaFunction.JetScale.VacuumRoot`、`ThetaFunction.SpaceTheta.CyclotomicThetaProduct`、`ThetaFunction.SpaceTheta.JetLines`、`ThetaFunction.SpaceTheta.ResolutionProducts`、`ThetaFunction.SpaceTheta.VacuumData`、`ThetaLift.DescentPair.Basic`、`ThetaLift.DescentPair.BlockMass`、`ThetaLift.DescentPair.FiniteDatum`、`ThetaLift.DescentPair.Harmonics`、`ThetaLift.DescentPair.LevelResidues`、`ThetaLift.DescentPair.NormalizedDescent`、`ThetaLift.DescentPair.ThetaLift`、`ThetaLift.DescentPair.VectorKernel`、`ThetaLift.PairLifts.CharacterLiftNorm`、`ThetaLift.PairLifts.CharacterPairLift`、`ThetaLift.PairLifts.CriticalCharacterPairLift`、`ThetaLift.PairLifts.PairLiftConjugateNorm`、`ThetaLift.PairLifts.PairLiftGaloisEquivariance`、`ThetaLift.PairLifts.PairLiftLocalFactors`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["CyclotomicDifferent：The different of E and an imaginary generator"]
    d37["map_differentIdeal_adjoin_eq_span"]
    d47["zetaFactorPhase_spec"]
  end
  subgraph s1["FiniteImageTrace：準備"]
    d41["sum_mul_conj_mem_quadInt"]
  end
  subgraph s2["PrimeDecomposition：Decomposition of rational primes in E"]
    d34["forall_map_galOfPlaceInt_eq_pow_iff"]
    d38["map_galOfPlaceInt_eq_pow_iff_eq_frobElem_pow"]
  end
  subgraph s3["WeilData：The idele α and the Weil data of E"]
    d45["zetaCorrectionUnit_spec"]
  end
  subgraph s4["FieldTower：準備"]
    d35["irreducible_cyclotomic"]
  end
  subgraph s5["FieldsAndPlaces：Roots of unity of E and norms to K"]
    d46["zetaExponent_spec"]
  end
  subgraph s6["ConjugateTranslates：準備"]
    d29["IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq"]
    d30["IsThetaProduct.isJetConjugate_translates_of_taylorVia"]
    d31["exists_isJetConjugate_translates"]
    d33["exists_rational_translate_eq_and_rel"]
  end
  subgraph s7["JetConjugationData：準備"]
    d26["IsJetConjugation.exists_map_schrodingerOp"]
    d50["Space.map_selfDualAddChar_of_isJetConjugate"]
  end
  subgraph s8["GaloisConjugation：準備"]
    d32["exists_isJetConjugation"]
  end
  subgraph s9["VacuumRoot：準備"]
    d39["norm_gal_vacuumRoot"]
  end
  subgraph s10["CyclotomicThetaProduct：準備"]
    d36["isThetaProduct_of_fourierRepresentatives"]
    d44["weilFourierCoefficient_vacuumExpansion"]
  end
  subgraph s11["JetLines：準備"]
    d48["Space.iteratedDeriv_integral_exp_mul_realVac"]
    d49["Space.jetSeries_eq_prod_of_entireTheta_smul"]
    d51["Space.taylor_line_eq_subst_jetSeries"]
  end
  subgraph s12["ResolutionProducts：Vectors built from sections along a tight frame"]
    d27["IsResolutionProduct.jetSeries_translate"]
    d28["IsResolutionProduct.norm_iota_apply_le_one"]
    d40["resolutionProductReconstruction_spec"]
    d42["sum_pullForm_resolutionLinearForm_apply"]
  end
  subgraph s13["VacuumData：The integral vacuum in rank one"]
    d43["vacuumBounds_of_fourierExpansion"]
  end
  subgraph s14["BlockMass：準備"]
    d4["DescentPair.blockFn_normSq"]
    d6["DescentPair.exists_reductionGL_eq_submatrix_of_blockFn_ne_zero"]
    d7["DescentPair.isSharpFn_blockFn"]
  end
  subgraph s15["FiniteDatum：準備"]
    d9["DescentPair.omega_blockDatum_eq_smul"]
    d10["DescentPair.residueBlockDatum_inv_mul_mul"]
  end
  subgraph s16["Harmonics：準備"]
    d2["DescentPair.FitsParams.isJointHighest_productOfMinors"]
    d3["DescentPair.FitsParams.lowestKType_eq_staircaseWeight"]
  end
  subgraph s17["NormalizedDescent：準備"]
    d5["DescentPair.conjKernel_equivariant"]
    d8["DescentPair.normalizedDescent_eq_smul_star_lift_swap"]
  end
  subgraph s18["VectorKernel：準備"]
    d11["DescentPair.vectorKernel_equivariant"]
  end
  subgraph s19["CharacterLiftNorm：The lift of the constant function and the squared norm"]
    d15["LValueData.eulerProd_indicator_placeSign"]
    d18["LValueData.inner_pairLift_self_eq_L"]
    d19["LValueData.inner_thetaLift_constForm_self"]
    d23["LValueData.pairLift_eq_smul_thetaLiftOfOne"]
  end
  subgraph s20["CharacterPairLift：The lift and the descent"]
    d17["LValueData.fockPoly_eq_schurCoeffPoly"]
    d24["LValueData.pairLift_eq_stdClassSum_translate"]
    d25["LValueData.theta_pairThetaKernel_omega_fockDatum"]
  end
  subgraph s21["CriticalCharacterPairLift：準備"]
    d22["LValueData.map_pairWeilFinite_blockDatum"]
  end
  subgraph s22["PairLiftConjugateNorm：準備"]
    d0["Data.CriticalPair.exists_map_inner_jetScaledPairLift_eq_mul"]
    d1[["Data.CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq"]]
    d14["LValueData.conj_starConjugateEmbedding"]
    d52["pairLiftLogConstant_spec"]
    d53["_private.New.ThetaLift.PairLifts.PairLiftConjugateNorm.0.New.Data.CriticalPair.exists_common_log_norm_term"]
  end
  subgraph s23["PairLiftGaloisEquivariance：Galois conjugates of the lift"]
    d21["LValueData.map_pairLift"]
  end
  subgraph s24["PairLiftLocalFactors：準備"]
    d12["LValueData.blockMass_eq_blockMeanSquare_div"]
    d13["LValueData.blockMeanSquare_mul_relIndex_mul_prod_eq_pow"]
    d16["LValueData.fockPairing_fockPoly_highestVector"]
    d20["LValueData.integral_fockInner_realPairWeil"]
  end
  d0 --> d14
  d0 --> d21
  d0 --> d38
  d1 --> d53
  d3 --> d2
  d5 --> d9
  d7 --> d4
  d7 --> d6
  d7 --> d9
  d8 --> d5
  d9 --> d10
  d11 --> d5
  d18 --> d13
  d18 --> d15
  d18 --> d19
  d18 --> d23
  d19 --> d3
  d19 --> d7
  d19 --> d12
  d19 --> d20
  d20 --> d16
  d20 --> d17
  d21 --> d22
  d21 --> d24
  d21 --> d26
  d21 --> d32
  d22 --> d37
  d22 --> d45
  d23 --> d3
  d23 --> d8
  d23 --> d11
  d23 --> d24
  d23 --> d25
  d24 --> d9
  d25 --> d9
  d25 --> d17
  d26 --> d39
  d26 --> d51
  d27 --> d37
  d27 --> d45
  d27 --> d49
  d28 --> d41
  d29 --> d37
  d29 --> d45
  d30 --> d29
  d30 --> d33
  d31 --> d30
  d31 --> d36
  d31 --> d39
  d31 --> d44
  d32 --> d31
  d32 --> d50
  d33 --> d37
  d33 --> d45
  d34 --> d35
  d34 --> d37
  d36 --> d27
  d36 --> d40
  d38 --> d34
  d39 --> d37
  d39 --> d45
  d39 --> d47
  d40 --> d28
  d40 --> d42
  d41 --> d37
  d41 --> d45
  d42 --> d37
  d42 --> d45
  d43 --> d37
  d43 --> d45
  d45 --> d46
  d46 --> d35
  d49 --> d51
  d50 --> d51
  d51 --> d48
  d52 --> d18
  d53 --> d0
  d53 --> d43
  d53 --> d52
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。25 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 435 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `map_differentIdeal_adjoin_eq_span` | NumberTheory.Field.CyclotomicDifferent:122 | thm | 25 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. |
| `zetaFactorPhase_spec` | NumberTheory.Field.CyclotomicDifferent:293 | thm | 29 | Each explicitly phased factor is real and its phase has norm one. |
| `sum_mul_conj_mem_quadInt` | NumberTheory.Field.FiniteImageTrace:59 | thm | 27 | Let `x`, `y` in the CM field `E = P.E s` lie in `𝔞₀ = E ∩ α Ô`: the finite adeles `finiteImage id x = α⁻¹ x` and `finiteImage id y = α⁻¹ y`, with `α = P.α s`, lie in the ring `Ô E` of integral adeles. |
| `forall_map_galOfPlaceInt_eq_pow_iff` | NumberTheory.Field.PrimeDecomposition:105 | thm | 39 | Let `E = P.E s`, `p ∤ q₁ = P.q₁ s` be prime, and `φ : 𝓞 E → R` a ring map to characteristic `p`. |
| `map_galOfPlaceInt_eq_pow_iff_eq_frobElem_pow` | NumberTheory.Field.PrimeDecomposition:174 | thm | 30 | Let `p ∤ q₁ d` be prime, `φ : 𝓞 E → R` a ring map to a domain of characteristic `p`, and `c` the identity or complex conjugation, with sign `e`. |
| `zetaCorrectionUnit_spec` | NumberTheory.Field.WeilData:257 | thm | 28 | For parameters `P` and a level `s`, every root of unity of the CM field `E = P.E s = K(ζ)`, with `K = ℚ(√-d)`, is `δ / δ̄` for a unit `δ` of norm `1` over `K`. |
| `irreducible_cyclotomic` | Setting.Parameters.FieldTower:178 | thm | 25 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d`, and let `s` be a natural number. |
| `zetaExponent_spec` | Setting.Parameters.FieldsAndPlaces:292 | thm | 32 | For parameters `P : Parameters` and a level `s` (both implicit), every root of unity `y` (element of finite order) of the field `P.E s` is a power `ζ P s ^ k` with `k < P.q₁ s`. |
| `exists_rational_translate_eq_and_rel` | ThetaFunction.Galois.ConjugateTranslates:95 | thm | 32 | If `R x x'` holds for rational `x'` close enough to `β x`, a single rational multiplier `a` preserves the translate by `β γ` and satisfies `R x (a * x)` for each frame coordinate `x = zetaCoord s k (γ i)`. |
| `IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq` | ThetaFunction.Galois.ConjugateTranslates:128 | thm | 28 | Let `F` be a theta product for `cmCurve` with period `cmPeriod` and level `e`, and `F'` one for the conjugate curve by `σ` with period `Ω` and level `e'`. |
| `IsThetaProduct.isJetConjugate_translates_of_taylorVia` | ThetaFunction.Galois.ConjugateTranslates:163 | thm | 33 | For fixed CM transport data at `σ`, the conjugate of the jets of the translate of `F` by `x` is the jet series of the translate of the conjugate theta product by `β • x`, with `β` included into the finite adeles of `P.E s`. |
| `exists_isJetConjugate_translates` | ThetaFunction.Galois.ConjugateTranslates:197 | thm | 38 | For each automorphism `σ` of `ℂ` over `K` there is a finite adele `B σ` of `E` such that every standard space `V` has a vector `F` of the finite part with `θ F = 1`, whose translates `ϱ(finVec x) F` span the finite part, and, for each `σ`,  |
| `Space.map_selfDualAddChar_of_isJetConjugate` | ThetaFunction.Galois.JetConjugationData:48 | thm | 51 | The Galois law of the additive character `selfDualAddChar` of the finite adeles, from the standard space `V = stdSpace E Unit` of rank one. |
| `IsJetConjugation.exists_map_schrodingerOp` | ThetaFunction.Galois.JetConjugationData:143 | thm | 26 | Let `V` be a standard hermitian space over `E P s`, a cyclotomic extension of `K P = ℚ(√-d)`. |
| `exists_isJetConjugation` | ThetaFunction.GaloisConjugation:12 | thm | 71 | Galois conjugates of jets. |
| `norm_gal_vacuumRoot` | ThetaFunction.JetScale.VacuumRoot:25 | thm | 37 | Let `E = K(ζ)` with `K = ℚ(√-d)`, and let `f` be the number of infinite places of `E`. |
| `weilFourierCoefficient_vacuumExpansion` | ThetaFunction.SpaceTheta.CyclotomicThetaProduct:29 | thm | 27 | With a theta value of one, some Fourier coefficient is nonzero. |
| `isThetaProduct_of_fourierRepresentatives` | ThetaFunction.SpaceTheta.CyclotomicThetaProduct:163 | thm | 35 | The repeated powers of `ζ` reconstruct the theta product from the given Fourier representatives and any point where the vacuum theta function is nonzero. |
| `Space.iteratedDeriv_integral_exp_mul_realVac` | ThetaFunction.SpaceTheta.JetLines:23 | thm | 34 | Differentiation under the integral: for `f` in the Schwartz space `𝒮 V` of the hermitian space `V : Space E n 1` over the CM field `E` and a continuous conjugate-linear form `L`, the `k`-th derivative at `0` of `t ↦ ∫ exp (t * L w) * g w` i |
| `Space.taylor_line_eq_subst_jetSeries` | ThetaFunction.SpaceTheta.JetLines:60 | thm | 37 | Let `V` be a hermitian space with all signs `1` and let `f` lie in `V.finitePart`, the span of the translates of the vacuum under the finite Heisenberg operators. |
| `Space.jetSeries_eq_prod_of_entireTheta_smul` | ThetaFunction.SpaceTheta.JetLines:129 | thm | 36 | Let `V` have all signs `1`, so that `xᴴJx` is the identity at the infinite places. |
| `IsResolutionProduct.jetSeries_translate` | ThetaFunction.SpaceTheta.ResolutionProducts:105 | thm | 25 | Let `V` be a standard space, `C` a lattice in `ℂ` with complex multiplication by the integers of `K`, and `F` the resolution product of the entire functions `f i`: for every rational vector `γ`, the function `entireTheta F'` of the translat |
| `IsResolutionProduct.norm_iota_apply_le_one` | ThetaFunction.SpaceTheta.ResolutionProducts:131 | thm | 42 | Let `δ δ̄ = N ≠ 0` for an integer `δ` of `K`, and let `b δ̄` lie in the lattice `C.Λ`. |
| `sum_pullForm_resolutionLinearForm_apply` | ThetaFunction.SpaceTheta.ResolutionProducts:177 | thm | 28 | Let `w` be a tight frame of length `M` with multiplicities `m`: each `α⁻¹ * w j` is integral, where `α = P.α s` is the finite idele of the Weil data, and `∑ j, m j * Φ σ (w j) * conj (Φ τ (w j)) = M δ_{σ τ}`, where `Φ` is the CM type. |
| `resolutionProductReconstruction_spec` | ThetaFunction.SpaceTheta.ResolutionProducts:245 | thm | 81 | The Fourier reconstruction is the resolution product, has integral values and satisfies the theta translation law for the lattice scaled by the conjugate of `δ`. |
| `vacuumBounds_of_fourierExpansion` | ThetaFunction.SpaceTheta.VacuumData:91 | thm | 56 | A supplied Fourier expansion proves integrality and the conjugate bound for its scale. |
| `DescentPair.blockFn_normSq` | ThetaLift.DescentPair.BlockMass:100 | thm | 48 | The squared norm of the block datum `O.blockFn`: the sum of `｜O.blockFn x｜²` over the `n × r` matrices `x` modulo the product `π_M Q = O.levelModulus 1` of the chosen places `M` and the places `Q` of the twist, two finite families of places |
| `DescentPair.exists_reductionGL_eq_submatrix_of_blockFn_ne_zero` | ThetaLift.DescentPair.BlockMass:149 | thm | 36 | Let `x` be an `n × r` matrix modulo the product `π_M Q = O.levelModulus 1` of the chosen places `M` and the places `Q` of the twist, and suppose that the block datum `O.blockFn` does not vanish at `x`: at each chosen place `x` is the inclus |
| `DescentPair.isSharpFn_blockFn` | ThetaLift.DescentPair.BlockMass:186 | thm | 26 | Let `π_M Q = O.levelModulus 1` be the product of the chosen places and the places of the twist. |
| `DescentPair.residueBlockDatum_inv_mul_mul` | ThetaLift.DescentPair.FiniteDatum:118 | thm | 41 | Here M and Q are the families of places indexed by `O.ChosenIndex` and `O.TwistIndex`, and ψ_w is `O.tamePart w`. |
| `DescentPair.omega_blockDatum_eq_smul` | ThetaLift.DescentPair.FiniteDatum:160 | thm | 49 | Here M and Q are the places `O.chosenPlace` and those indexed by `O.TwistIndex`, and ψ_w is `O.tamePart w`. |
| `DescentPair.FitsParams.isJointHighest_productOfMinors` | ThetaLift.DescentPair.Harmonics:251 | thm | 44 | If l fits O, consider the standard Fock dual pair on the variables n × r with signs 1 on the rows and `O.signs` on the columns and weights r₋ (the number of minus signs) and −(⌊n/2⌋ + `O.weight w`). |
| `DescentPair.FitsParams.lowestKType_eq_staircaseWeight` | ThetaLift.DescentPair.Harmonics:296 | thm | 33 | If l fits O, the lowest K-type of −l_w on W is `New.staircaseWeight`, the column weight of the staircase, that is, of the product over both signs and all p < n of the leading p × p minors to the powers k⁺(p) = `O.colsPlus w p` (sign 1) and  |
| `DescentPair.conjKernel_equivariant` | ThetaLift.DescentPair.NormalizedDescent:75 | thm | 25 | For rational γ in U(I_n) and k in the level, the kernel `New.DescentPair.conjKernel` with vector c(k)ρ(γ)v at (g, γxk) equals that with vector v at (g, x). |
| `DescentPair.normalizedDescent_eq_smul_star_lift_swap` | ThetaLift.DescentPair.NormalizedDescent:101 | thm | 45 | The normalized descent θΞ = `O.normalizedDescent Ξ`, for a form `Ξ : O.FormV` on V, equals d · [`stdLevel` : `O.levelGroup`] times the descent of Ξ♮ from V to W by the datum `O.fockDatum v⁺` = v_{P_{v⁺}} ⊗ `O.blockDatum`. |
| `DescentPair.vectorKernel_equivariant` | ThetaLift.DescentPair.VectorKernel:96 | thm | 36 | Let `O` be a descent pair over a CM field `E` with Weil data, let `g` be an adelic point of the unitary group of `W`, whose signs are `O.signs`, and `x` a finite point of `U(V)`. |
| `LValueData.pairLift_eq_smul_thetaLiftOfOne` | ThetaLift.PairLifts.CharacterLiftNorm:201 | thm | 28 | The lift `X.pairLift` is the theta lift `Θ_W 1` of the constant function `1` on `U(1)`, times the index of the principal level at the chosen places. |
| `LValueData.inner_thetaLift_constForm_self` | ThetaLift.PairLifts.CharacterLiftNorm:257 | thm | 59 | The inner product formula for the constant function `1` on `U(1)`. |
| `LValueData.eulerProd_indicator_placeSign` | ThetaLift.PairLifts.CharacterLiftNorm:325 | thm | 29 | For lift data `X` let the rank be `card n = 2 * k` with `1 < k`. |
| `LValueData.inner_pairLift_self_eq_L` | ThetaLift.PairLifts.CharacterLiftNorm:370 | thm | 40 | The squared norm of the lift `X.pairLift`. |
| `LValueData.pairLift_eq_stdClassSum_translate` | ThetaLift.PairLifts.CharacterPairLift:225 | thm | 25 | Let `X` be data for a lift from `U(1)`, and let `z` be a finite adelic point of `U(1)`. |
| `LValueData.fockPoly_eq_schurCoeffPoly` | ThetaLift.PairLifts.CharacterPairLift:278 | thm | 29 | The Fock polynomial of a coordinate vector `η` for the weight `κ` of `X.descentPair` is the matrix coefficient `z ↦ (ηᵀ G) S_κ(z) 1` (`New.schurCoeffPoly`) of the Schur matrix `S_κ`, where `G = weylGramOver` is the Gram matrix of the weight |
| `LValueData.theta_pairThetaKernel_omega_fockDatum` | ThetaLift.PairLifts.CharacterPairLift:310 | thm | 26 | Let `X` be data for a lift from `U(1)`. |
| `LValueData.map_pairWeilFinite_blockDatum` | ThetaLift.PairLifts.CriticalCharacterPairLift:61 | thm | 112 | Let `L` be a `σ`-semilinear map on the Schwartz space of `stdLineHom`, the space `Hom(W, V)` of columns for the standard spaces `W`, `V` of ranks `1` and `card n = 2 * m`. |
| `LValueData.conj_starConjugateEmbedding` | ThetaLift.PairLifts.PairLiftConjugateNorm:45 | thm | 49 | Conjugation by `σ` and by `star ∘ σ ∘ star` give the same lift data. |
| `Data.CriticalPair.exists_map_inner_jetScaledPairLift_eq_mul` | ThetaLift.PairLifts.PairLiftConjugateNorm:120 | thm | 64 | The Galois conjugate of the self-pairing of the jet-scaled lift. |
| `pairLiftLogConstant_spec` | ThetaLift.PairLifts.PairLiftConjugateNorm:247 | thm | 31 | The squared norm of a pair lift of rank `2 * k` with `2 ≤ k` and no twist places is nonzero. |
| `_private.New.ThetaLift.PairLifts.PairLiftConjugateNorm.0.New.Data.CriticalPair.exists_common_log_norm_term` | ThetaLift.PairLifts.PairLiftConjugateNorm:279 | thm | 45 | The additive term common to the logarithms for one embedding, rank and level. |
| `Data.CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq` | ThetaLift.PairLifts.PairLiftConjugateNorm:325 | thm | 16 | The logarithmic difference of normalized untwisted lifts of the same rank. |
| `LValueData.map_pairLift` | ThetaLift.PairLifts.PairLiftGaloisEquivariance:35 | thm | 87 | Conjugates of the lift. |
| `LValueData.fockPairing_fockPoly_highestVector` | ThetaLift.PairLifts.PairLiftLocalFactors:64 | thm | 29 | Let `X` be lift data and `κ = X.descentPair.columnCount` the weight with one row of length `X.rowLength τ` at each infinite place `τ`. |
| `LValueData.blockMass_eq_blockMeanSquare_div` | ThetaLift.PairLifts.PairLiftLocalFactors:133 | thm | 26 | For lift data `X` the block datum `Ψ = X.descentPair.blockFn` is a function of the columns `x` of length `card n` modulo the places of `X`: it is zero unless `x` reduces at each `X.chosenPlace` to one fixed basis vector, and then it is the  |
| `LValueData.blockMeanSquare_mul_relIndex_mul_prod_eq_pow` | ThetaLift.PairLifts.PairLiftLocalFactors:174 | thm | 37 | A place of the lift data `X` of norm `q` enters the norm of the lift, besides the index of `X.chosenLevel` at a chosen place, through three factors: * its factor in `blockMeanSquare`, the mean square of the block datum: `q ^ (-N)` at a plac |
| `LValueData.integral_fockInner_realPairWeil` | ThetaLift.PairLifts.PairLiftLocalFactors:212 | thm | 33 | For lift data `X` let `v` be the Fock vector (`polyVector`) of the polynomial `fockPoly η` of the highest weight vector `η` of the weight `X.descentPair.columnCount`, which has one row of length `X.rowLength τ` at each infinite place `τ`; t |

Lib の入り口：New の宣言が直接使う Lib の宣言 718。フォルダごと：`Lib.Adelic.AutomorphicForms`（70）、`Lib.Weil.Construction`（63）、`Lib.General.LinearAlgebra`（60）、`Lib.General.NumberTheory`（58）、`Lib.Weil.DualPair`（51）、`Lib.Adelic.FiniteAdeles`（48）、`Lib.Adelic.Unitary`（33）、`Lib.Weil.ThetaExpansions`（32）、`Lib.CM.Sigma`（21）、`Lib.DiscreteSeries.UnitaryLieActions`（18）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `map_star_complex` | Lib.General.NumberTheory.NumberFieldEmbeddings:104 | 9 |
| `IsConjApart.injective` | Lib.Adelic.UnitaryArithmetic.CongruenceLevels:265 | 6 |
| `FinPlace.q_bounds` | Lib.General.NumberTheory.FinitePlaces:43 | 6 |
| `card_ResField` | Lib.Adelic.FiniteAdeles.Basic:481 | 5 |
| `Space.IsStd.signs_eq_one` | Lib.Adelic.Unitary.StandardSpaces:23 | 4 |
| `IsConjApart.star_ne` | Lib.Adelic.UnitaryArithmetic.CongruenceLevels:267 | 4 |
| `PlaceEmbedding.mk_Φ` | Lib.General.NumberTheory.NumberFieldEmbeddings:67 | 4 |
| `rootDiscr_pos` | Lib.General.NumberTheory.EmbeddingsAndDifferent:87 | 4 |
| `Space.rho_finVec_mem_finitePart` | Lib.Weil.Construction.VacuumProjections:850 | 3 |
| `Modulus.mem_places_of_ideal_eq_prod` | Lib.Weil.DualPair.LevelModulus:123 | 3 |
| `LevelPlaces.ideal_levelModulus_one` | Lib.Weil.DualPair.LevelModulus:92 | 3 |
| `Modulus.matrix_eq_iff_map_modulusResidue_eq` | Lib.Weil.DualPair.LevelModulus:128 | 3 |
| `QuadField.sqrtNegD_coe` | Lib.General.NumberTheory.ImaginaryQuadraticField:108 | 3 |
| `Rows.reductionGL_map_modulusResidue` | Lib.Weil.DualPair.LevelModulus:164 | 3 |
| `levelOf_le_stdLevel` | Lib.Adelic.UnitaryArithmetic.CongruenceLevels:280 | 3 |

