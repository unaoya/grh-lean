## grh-snapshot：② の証明（New の部分）

根 `New.Data.CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize`（New.ThetaLift.HeckeValues.PairLiftConjugateNorm:277）。閉包：New の宣言 487（定理 310、行数の合計 5242）、Lib の宣言 5477、New のモジュール：`AutomorphicForm.Levels.TwistLevels`、`NumberTheory.Fields.ChosenPlaces`、`NumberTheory.Fields.ChosenPlaces.ArchimedeanGeneratorNorm`、`NumberTheory.Fields.ChosenPlaces.ChosenPlaceFamily`、`NumberTheory.Fields.ChosenPlaces.ChosenResidueGroupOrders`、`NumberTheory.Fields.ChosenPlaces.TwistConductorPlaces`、`NumberTheory.Fields.CriticalPairs`、`NumberTheory.Fields.CyclotomicDifferent`、`NumberTheory.Fields.InfinitePlacePermutation`、`NumberTheory.Fields.LiftWeightsLevelsAndTwists`、`NumberTheory.Fields.PrimeDecomposition`、`NumberTheory.Fields.SplitPrimePlaces`、`NumberTheory.Fields.WeilData`、`Setting.AdmissibleData`、`Setting.CMConstants.CMCurve`、`Setting.CMConstants.VacuumCMConstants`、`Setting.FieldTower`、`Setting.FieldsAndPlaces`、`Setting.Magnitudes`、`ThetaFunction.Galois.ConjugateTranslates`、`ThetaFunction.Galois.JetConjugationData`、`ThetaFunction.GaloisConjugation`、`ThetaFunction.General.AdelicRepresentatives`、`ThetaFunction.JetScale.Periods`、`ThetaFunction.SpaceTheta.JetLines`、`ThetaFunction.SpaceTheta.ResolutionProducts`、`ThetaFunction.SpaceTheta.VacuumData`、`ThetaFunction.TightFrames.Basic`、`ThetaLift.AuxiliaryPair`、`ThetaLift.HeckeValues.CharacterLiftNorm`、`ThetaLift.HeckeValues.CriticalCharacterPairLift`、`ThetaLift.HeckeValues.PairLiftConjugateNorm`、`ThetaLift.HeckeValues.PairLiftGaloisEquivariance`、`ThetaLift.Norms.AdjointThetaLift`、`ThetaLift.Norms.VectorKernel`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["CyclotomicDifferent：The different of E and an imaginary generator"]
    d38["map_differentIdeal_adjoin_eq_span"]
    d48["zetaFactorPhase_spec"]
  end
  subgraph s1["PrimeDecomposition：Decomposition of rational primes in E"]
    d36["forall_map_galOfPlaceInt_eq_pow_iff"]
    d39["map_galOfPlaceInt_eq_pow_iff_eq_frobElem_pow"]
  end
  subgraph s2["WeilData：The idele α and the Weil data of E"]
    d46["zetaCorrectionUnit_spec"]
  end
  subgraph s3["WeilData：The number s₀ and the absolute values of its conjugates"]
    d40["norm_gal_vacuumRoot"]
  end
  subgraph s4["FieldTower：準備"]
    d37["irreducible_cyclotomic"]
  end
  subgraph s5["FieldsAndPlaces：Roots of unity of E and norms to K"]
    d47["zetaExponent_spec"]
  end
  subgraph s6["ConjugateTranslates：準備"]
    d30["IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq"]
    d31["IsThetaProduct.isJetConjugate_translates_of_taylorVia"]
    d32["exists_isJetConjugate_translates"]
    d35["exists_rational_translate_eq_and_rel"]
  end
  subgraph s7["JetConjugationData：準備"]
    d27["IsJetConjugation.exists_map_schrodingerOp"]
    d51["Space.map_selfDualAddChar_of_isJetConjugate"]
  end
  subgraph s8["GaloisConjugation：準備"]
    d33["exists_isJetConjugation"]
  end
  subgraph s9["Periods：準備"]
    d42["sum_mul_conj_mem_quadInt"]
  end
  subgraph s10["JetLines：準備"]
    d49["Space.iteratedDeriv_integral_exp_mul_realVac"]
    d50["Space.jetSeries_eq_prod_of_entireTheta_smul"]
    d52["Space.taylor_line_eq_subst_jetSeries"]
  end
  subgraph s11["ResolutionProducts：Vectors built from sections along a tight frame"]
    d28["IsResolutionProduct.jetSeries_translate"]
    d29["IsResolutionProduct.norm_iota_apply_le_one"]
    d41["resolutionProductReconstruction_spec"]
    d43["sum_pullForm_resolutionLinearForm_apply"]
  end
  subgraph s12["VacuumData：The integral vacuum in rank one"]
    d34["exists_isThetaProduct_of_fourierRepresentatives"]
    d44["vacuumBounds_of_fourierExpansion"]
    d45["weilFourierCoefficient_vacuumExpansion"]
  end
  subgraph s13["AuxiliaryPair：The block datum as a sum of translates, and the action of the level on it"]
    d10["DescentPair.omega_blockDatum_eq_smul"]
    d11["DescentPair.residueBlockDatum_inv_mul_mul"]
  end
  subgraph s14["AuxiliaryPair：The real datum and the normalized descent"]
    d3["DescentPair.FitsParams.isJointHighest_productOfMinors"]
    d4["DescentPair.FitsParams.lowestKType_eq_staircaseWeight"]
    d6["DescentPair.conjKernel_equivariant"]
    d9["DescentPair.normalizedDescent_eq_smul_star_lift_swap"]
  end
  subgraph s15["CharacterLiftNorm：The lift of the constant function and the squared norm"]
    d13["LValueData.blockMass_eq_blockMeanSquare_div"]
    d14["LValueData.blockMeanSquare_mul_relIndex_mul_prod_eq_pow"]
    d16["LValueData.eulerProd_indicator_placeSign"]
    d17["LValueData.fockPairing_fockPoly_highestVector"]
    d19["LValueData.inner_pairLift_self_eq_L"]
    d20["LValueData.inner_thetaLift_constForm_self"]
    d21["LValueData.integral_fockInner_realPairWeil"]
    d24["LValueData.pairLift_eq_smul_thetaLiftOfOne"]
  end
  subgraph s16["CriticalCharacterPairLift：The lift and the descent"]
    d18["LValueData.fockPoly_eq_schurCoeffPoly"]
    d25["LValueData.pairLift_eq_stdClassSum_translate"]
    d26["LValueData.theta_pairThetaKernel_omega_fockDatum"]
  end
  subgraph s17["CriticalCharacterPairLift：Galois conjugates of the lift"]
    d23["LValueData.map_pairWeilFinite_blockDatum"]
  end
  subgraph s18["PairLiftConjugateNorm：準備"]
    d0[["Data.CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize"]]
    d1["Data.CriticalPair.exists_map_inner_jetScaledPairLift_eq_mul"]
    d2["Data.pairLiftLogConstant_spec"]
    d15["LValueData.conj_starConjugateEmbedding"]
  end
  subgraph s19["PairLiftGaloisEquivariance：Galois conjugates of the lift"]
    d22["LValueData.map_pairLift"]
  end
  subgraph s20["AdjointThetaLift：Formulas for lift and descent, and the block datum"]
    d5["DescentPair.blockFn_normSq"]
    d7["DescentPair.exists_reductionGL_eq_submatrix_of_blockFn_ne_zero"]
    d8["DescentPair.isSharpFn_blockFn"]
  end
  subgraph s21["VectorKernel：準備"]
    d12["DescentPair.vectorKernel_equivariant"]
  end
  d0 --> d1
  d0 --> d2
  d0 --> d44
  d1 --> d15
  d1 --> d22
  d1 --> d39
  d2 --> d19
  d2 --> d38
  d2 --> d46
  d4 --> d3
  d6 --> d10
  d8 --> d5
  d8 --> d7
  d8 --> d10
  d9 --> d6
  d10 --> d11
  d12 --> d6
  d19 --> d14
  d19 --> d16
  d19 --> d20
  d19 --> d24
  d20 --> d4
  d20 --> d8
  d20 --> d13
  d20 --> d21
  d21 --> d17
  d21 --> d18
  d22 --> d23
  d22 --> d25
  d22 --> d27
  d22 --> d33
  d23 --> d38
  d23 --> d46
  d24 --> d4
  d24 --> d9
  d24 --> d12
  d24 --> d25
  d24 --> d26
  d25 --> d10
  d26 --> d10
  d26 --> d18
  d27 --> d40
  d27 --> d52
  d28 --> d38
  d28 --> d46
  d28 --> d50
  d29 --> d42
  d30 --> d38
  d30 --> d46
  d31 --> d30
  d31 --> d35
  d32 --> d31
  d32 --> d34
  d32 --> d40
  d32 --> d45
  d33 --> d32
  d33 --> d51
  d34 --> d28
  d34 --> d41
  d35 --> d38
  d35 --> d46
  d36 --> d37
  d36 --> d38
  d39 --> d36
  d40 --> d38
  d40 --> d46
  d40 --> d48
  d41 --> d29
  d41 --> d43
  d42 --> d38
  d42 --> d46
  d43 --> d38
  d43 --> d46
  d44 --> d38
  d44 --> d46
  d46 --> d47
  d47 --> d37
  d50 --> d52
  d51 --> d52
  d52 --> d49
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。25 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 434 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `map_differentIdeal_adjoin_eq_span` | NumberTheory.Fields.CyclotomicDifferent:122 | thm | 25 | Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. |
| `zetaFactorPhase_spec` | NumberTheory.Fields.CyclotomicDifferent:293 | thm | 29 | Each explicitly phased factor is real and its phase has norm one. |
| `forall_map_galOfPlaceInt_eq_pow_iff` | NumberTheory.Fields.PrimeDecomposition:105 | thm | 39 | Let `E = P.E s`, `p ∤ q₁ = P.q₁ s` be prime, and `φ : 𝓞 E → R` a ring map to characteristic `p`. |
| `map_galOfPlaceInt_eq_pow_iff_eq_frobElem_pow` | NumberTheory.Fields.PrimeDecomposition:174 | thm | 30 | Let `p ∤ q₁ d` be prime, `φ : 𝓞 E → R` a ring map to a domain of characteristic `p`, and `c` the identity or complex conjugation, with sign `e`. |
| `zetaCorrectionUnit_spec` | NumberTheory.Fields.WeilData:259 | thm | 28 | For parameters `P` and a level `s`, every root of unity of the CM field `E = P.E s = K(ζ)`, with `K = ℚ(√-d)`, is `δ / δ̄` for a unit `δ` of norm `1` over `K`. |
| `norm_gal_vacuumRoot` | NumberTheory.Fields.WeilData:390 | thm | 37 | Let `E = K(ζ)` with `K = ℚ(√-d)`, and let `f` be the number of infinite places of `E`. |
| `irreducible_cyclotomic` | Setting.FieldTower:176 | thm | 25 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d`, and let `s` be a natural number. |
| `zetaExponent_spec` | Setting.FieldsAndPlaces:292 | thm | 32 | For parameters `P : Parameters` and a level `s` (both implicit), every root of unity `y` (element of finite order) of the field `P.E s` is a power `ζ P s ^ k` with `k < P.q₁ s`. |
| `exists_rational_translate_eq_and_rel` | ThetaFunction.Galois.ConjugateTranslates:95 | thm | 32 | If `R x x'` holds for rational `x'` close enough to `β x`, a single rational multiplier `a` preserves the translate by `β γ` and satisfies `R x (a * x)` for each frame coordinate `x = zetaCoord s k (γ i)`. |
| `IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq` | ThetaFunction.Galois.ConjugateTranslates:128 | thm | 28 | Let `F` be a theta product for `cmCurve` with period `cmPeriod` and level `e`, and `F'` one for the conjugate curve by `σ` with period `Ω` and level `e'`. |
| `IsThetaProduct.isJetConjugate_translates_of_taylorVia` | ThetaFunction.Galois.ConjugateTranslates:163 | thm | 33 | For fixed CM transport data at `σ`, the conjugate of the jets of the translate of `F` by `x` is the jet series of the translate of the conjugate theta product by `β • x`, with `β` included into the finite adeles of `P.E s`. |
| `exists_isJetConjugate_translates` | ThetaFunction.Galois.ConjugateTranslates:197 | thm | 38 | For each automorphism `σ` of `ℂ` over `K` there is a finite adele `B σ` of `E` such that every standard space `V` has a vector `F` of the finite part with `θ F = 1`, whose translates `ϱ(finVec x) F` span the finite part, and, for each `σ`,  |
| `Space.map_selfDualAddChar_of_isJetConjugate` | ThetaFunction.Galois.JetConjugationData:47 | thm | 51 | The Galois law of the additive character `selfDualAddChar` of the finite adeles, from the standard space `V = stdSpace E Unit` of rank one. |
| `IsJetConjugation.exists_map_schrodingerOp` | ThetaFunction.Galois.JetConjugationData:142 | thm | 26 | Let `V` be a standard hermitian space over `E P s`, a cyclotomic extension of `K P = ℚ(√-d)`. |
| `exists_isJetConjugation` | ThetaFunction.GaloisConjugation:12 | thm | 71 | Galois conjugates of jets. |
| `sum_mul_conj_mem_quadInt` | ThetaFunction.JetScale.Periods:152 | thm | 27 | Let `x`, `y` in the CM field `E = P.E s` lie in `𝔞₀ = E ∩ α Ô`: the finite adeles `finiteImage id x = α⁻¹ x` and `finiteImage id y = α⁻¹ y`, with `α = P.α s`, lie in the ring `Ô E` of integral adeles. |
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
| `DescentPair.residueBlockDatum_inv_mul_mul` | ThetaLift.AuxiliaryPair:579 | thm | 41 | Here M and Q are the families of places indexed by `O.ChosenIndex` and `O.TwistIndex`, and ψ_w is `O.tamePart w`. |
| `DescentPair.omega_blockDatum_eq_smul` | ThetaLift.AuxiliaryPair:621 | thm | 49 | Here M and Q are the places `O.chosenPlace` and those indexed by `O.TwistIndex`, and ψ_w is `O.tamePart w`. |
| `DescentPair.FitsParams.isJointHighest_productOfMinors` | ThetaLift.AuxiliaryPair:876 | thm | 44 | If l fits O, consider the standard Fock dual pair on the variables n × r with signs 1 on the rows and `O.signs` on the columns and weights r₋ (the number of minus signs) and −(⌊n/2⌋ + `O.weight w`). |
| `DescentPair.FitsParams.lowestKType_eq_staircaseWeight` | ThetaLift.AuxiliaryPair:921 | thm | 33 | If l fits O, the lowest K-type of −l_w on W is `New.staircaseWeight`, the column weight of the staircase, that is, of the product over both signs and all p < n of the leading p × p minors to the powers k⁺(p) = `O.colsPlus w p` (sign 1) and  |
| `DescentPair.conjKernel_equivariant` | ThetaLift.AuxiliaryPair:1028 | thm | 25 | For rational γ in U(I_n) and k in the level, the kernel `New.DescentPair.conjKernel` with vector c(k)ρ(γ)v at (g, γxk) equals that with vector v at (g, x). |
| `DescentPair.normalizedDescent_eq_smul_star_lift_swap` | ThetaLift.AuxiliaryPair:1054 | thm | 45 | The normalized descent θΞ = `O.normalizedDescent Ξ`, for a form `Ξ : O.FormV` on V, equals d · [`stdLevel` : `O.levelGroup`] times the descent of Ξ♮ from V to W by the datum `O.fockDatum v⁺` = v_{P_{v⁺}} ⊗ `O.blockDatum`. |
| `LValueData.pairLift_eq_smul_thetaLiftOfOne` | ThetaLift.HeckeValues.CharacterLiftNorm:195 | thm | 28 | The lift `X.pairLift` is the theta lift `Θ_W 1` of the constant function `1` on `U(1)`, times the index of the principal level at the chosen places. |
| `LValueData.fockPairing_fockPoly_highestVector` | ThetaLift.HeckeValues.CharacterLiftNorm:284 | thm | 29 | Let `X` be lift data and `κ = X.descentPair.columnCount` the weight with one row of length `X.rowLength τ` at each infinite place `τ`. |
| `LValueData.blockMass_eq_blockMeanSquare_div` | ThetaLift.HeckeValues.CharacterLiftNorm:353 | thm | 26 | For lift data `X` the block datum `Ψ = X.descentPair.blockFn` is a function of the columns `x` of length `card n` modulo the places of `X`: it is zero unless `x` reduces at each `X.chosenPlace` to one fixed basis vector, and then it is the  |
| `LValueData.blockMeanSquare_mul_relIndex_mul_prod_eq_pow` | ThetaLift.HeckeValues.CharacterLiftNorm:394 | thm | 37 | A place of the lift data `X` of norm `q` enters the norm of the lift, besides the index of `X.chosenLevel` at a chosen place, through three factors: * its factor in `blockMeanSquare`, the mean square of the block datum: `q ^ (-N)` at a plac |
| `LValueData.integral_fockInner_realPairWeil` | ThetaLift.HeckeValues.CharacterLiftNorm:432 | thm | 33 | For lift data `X` let `v` be the Fock vector (`polyVector`) of the polynomial `fockPoly η` of the highest weight vector `η` of the weight `X.descentPair.columnCount`, which has one row of length `X.rowLength τ` at each infinite place `τ`; t |
| `LValueData.inner_thetaLift_constForm_self` | ThetaLift.HeckeValues.CharacterLiftNorm:468 | thm | 59 | The inner product formula for the constant function `1` on `U(1)`. |
| `LValueData.eulerProd_indicator_placeSign` | ThetaLift.HeckeValues.CharacterLiftNorm:536 | thm | 29 | For lift data `X` let the rank be `card n = 2 * k` with `1 < k`. |
| `LValueData.inner_pairLift_self_eq_L` | ThetaLift.HeckeValues.CharacterLiftNorm:566 | thm | 43 | The squared norm of the lift `X.pairLift`. |
| `LValueData.pairLift_eq_stdClassSum_translate` | ThetaLift.HeckeValues.CriticalCharacterPairLift:267 | thm | 25 | Let `X` be data for a lift from `U(1)`, and let `z` be a finite adelic point of `U(1)`. |
| `LValueData.fockPoly_eq_schurCoeffPoly` | ThetaLift.HeckeValues.CriticalCharacterPairLift:320 | thm | 29 | The Fock polynomial of a coordinate vector `η` for the weight `κ` of `X.descentPair` is the matrix coefficient `z ↦ (ηᵀ G) S_κ(z) 1` (`New.schurCoeffPoly`) of the Schur matrix `S_κ`, where `G = weylGramOver` is the Gram matrix of the weight |
| `LValueData.theta_pairThetaKernel_omega_fockDatum` | ThetaLift.HeckeValues.CriticalCharacterPairLift:352 | thm | 26 | Let `X` be data for a lift from `U(1)`. |
| `LValueData.map_pairWeilFinite_blockDatum` | ThetaLift.HeckeValues.CriticalCharacterPairLift:569 | thm | 112 | Let `L` be a `σ`-semilinear map on the Schwartz space of `stdLineHom`, the space `Hom(W, V)` of columns for the standard spaces `W`, `V` of ranks `1` and `card n = 2 * m`. |
| `LValueData.conj_starConjugateEmbedding` | ThetaLift.HeckeValues.PairLiftConjugateNorm:45 | thm | 49 | Conjugation by `σ` and by `star ∘ σ ∘ star` give the same lift data. |
| `Data.CriticalPair.exists_map_inner_jetScaledPairLift_eq_mul` | ThetaLift.HeckeValues.PairLiftConjugateNorm:120 | thm | 64 | The Galois conjugate of the self-pairing of the jet-scaled lift. |
| `Data.pairLiftLogConstant_spec` | ThetaLift.HeckeValues.PairLiftConjugateNorm:226 | thm | 50 | The squared norm of an untwisted pair lift of rank `2 * k` with `2 ≤ k` is nonzero. |
| `Data.CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize` | ThetaLift.HeckeValues.PairLiftConjugateNorm:277 | thm | 60 | Size of the conjugates of `‖φ‖²`, where `φ = normalizedPairLift H .one` is the normalised theta lift to the definite `U(n)` of the character `ν` of a pair `p = (ν, z)`, without twist. |
| `LValueData.map_pairLift` | ThetaLift.HeckeValues.PairLiftGaloisEquivariance:35 | thm | 87 | Conjugates of the lift. |
| `DescentPair.blockFn_normSq` | ThetaLift.Norms.AdjointThetaLift:531 | thm | 48 | The squared norm of the block datum `O.blockFn`: the sum of `｜O.blockFn x｜²` over the `n × r` matrices `x` modulo the product `π_M Q = O.levelModulus 1` of the chosen places `M` and the places `Q` of the twist, two finite families of places |
| `DescentPair.exists_reductionGL_eq_submatrix_of_blockFn_ne_zero` | ThetaLift.Norms.AdjointThetaLift:580 | thm | 35 | Let `x` be an `n × r` matrix modulo the product `π_M Q = O.levelModulus 1` of the chosen places `M` and the places `Q` of the twist, and suppose that the block datum `O.blockFn` does not vanish at `x`: at each chosen place `x` is the inclus |
| `DescentPair.isSharpFn_blockFn` | ThetaLift.Norms.AdjointThetaLift:616 | thm | 26 | Let `π_M Q = O.levelModulus 1` be the product of the chosen places and the places of the twist. |
| `DescentPair.vectorKernel_equivariant` | ThetaLift.Norms.VectorKernel:96 | thm | 36 | Let `O` be a descent pair over a CM field `E` with Weil data, let `g` be an adelic point of the unitary group of `W`, whose signs are `O.signs`, and `x` a finite point of `U(V)`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 717。フォルダごと：`Lib.Adelic.AutomorphicForms`（70）、`Lib.Weil.Construction`（61）、`Lib.General.NumberTheory`（58）、`Lib.Weil.DualPair`（57）、`Lib.GLn.SchurModule`（55）、`Lib.Adelic.FiniteAdeles`（48）、`Lib.Adelic.Unitary`（34）、`Lib.Weil.ThetaExpansions`（32）、`Lib.Adelic.Hecke`（25）、`Lib.CM.Sigma`（21）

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
| `Space.rho_finVec_mem_finitePart` | Lib.Weil.Construction.VacuumProjections:797 | 3 |
| `Modulus.mem_places_of_ideal_eq_prod` | Lib.Weil.DualPair.LevelModulus:123 | 3 |
| `LevelPlaces.ideal_levelModulus_one` | Lib.Weil.DualPair.LevelModulus:92 | 3 |
| `Modulus.matrix_eq_iff_map_modulusResidue_eq` | Lib.Weil.DualPair.LevelModulus:128 | 3 |
| `QuadField.sqrtNegD_coe` | Lib.General.NumberTheory.ImaginaryQuadraticField:108 | 3 |
| `Rows.reductionGL_map_modulusResidue` | Lib.Weil.DualPair.LevelModulus:164 | 3 |
| `levelOf_le_stdLevel` | Lib.Adelic.UnitaryArithmetic.CongruenceLevels:280 | 3 |

