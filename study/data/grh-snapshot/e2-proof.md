## grh-snapshot：② の証明（New の部分）

根 `New.Data.CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq`（New.ThetaLift.PairLifts.PairLiftConjugateNorm:329）。閉包：New の宣言 150（定理 83、行数の合計 1715）、Lib の宣言 5829、New のモジュール：`AutomorphicForm.Levels.TwistLevels`、`NumberTheory.Levels.LevelM.ArchimedeanGeneratorNorm`、`NumberTheory.Levels.LevelM.ChosenPlaceFamily`、`NumberTheory.Levels.LevelM.ChosenPlaces`、`NumberTheory.Levels.LevelM.ChosenResidueGroupOrders`、`NumberTheory.Twists.CriticalPairs`、`NumberTheory.Twists.TameCharacters`、`NumberTheory.Twists.TwistConductorPlaces`、`Setting.Data`、`Setting.Sizes.Magnitudes`、`ThetaLift.PairLifts.CharacterLiftNorm`、`ThetaLift.PairLifts.CharacterPairLift`、`ThetaLift.PairLifts.CriticalCharacterPairLift`、`ThetaLift.PairLifts.PairLiftConjugateNorm`、`ThetaLift.PairLifts.PairLiftGaloisEquivariance`、`ThetaLift.PairLifts.PairLiftLocalFactors`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["CharacterLiftNorm：The lift of the constant function and the squared norm"]
    d4["LValueData.eulerProd_indicator_placeSign"]
    d7["LValueData.inner_pairLift_self_eq_L"]
    d8["LValueData.inner_thetaLift_constForm_self"]
    d13["LValueData.pairLift_eq_smul_thetaLiftOfOne"]
  end
  subgraph s1["CharacterPairLift：The lift and the descent"]
    d6["LValueData.fockPoly_eq_schurCoeffPoly"]
    d14["LValueData.pairLift_eq_stdClassSum_translate"]
    d15["LValueData.theta_pairThetaKernel_omega_fockDatum"]
  end
  subgraph s2["CriticalCharacterPairLift：準備"]
    d12["LValueData.map_pairWeilFinite_blockDatum"]
  end
  subgraph s3["PairLiftConjugateNorm：準備"]
    d0["Data.CriticalPair.exists_map_inner_jetScaledPairLift_eq_mul"]
    d1[["Data.CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq"]]
    d3["LValueData.conj_starConjugateEmbedding"]
    d16["pairLiftLogConstant_spec"]
    d17["_private.New.ThetaLift.PairLifts.PairLiftConjugateNorm.0.New.Data.CriticalPair.exists_common_log_norm_term"]
  end
  subgraph s4["PairLiftGaloisEquivariance：Galois conjugates of the lift"]
    d11["LValueData.map_pairLift"]
  end
  subgraph s5["PairLiftLocalFactors：準備"]
    d2["LValueData.blockMass_eq_blockMeanSquare_div"]
    d5["LValueData.fockPairing_fockPoly_highestVector"]
    d9["LValueData.integral_fockInner_realPairWeil"]
    d10["LValueData.levelEulerCorrection_eq_twistNorm_pow"]
  end
  d0 --> d3
  d0 --> d11
  d1 --> d17
  d7 --> d4
  d7 --> d8
  d7 --> d10
  d7 --> d13
  d8 --> d2
  d8 --> d9
  d9 --> d5
  d9 --> d6
  d11 --> d12
  d11 --> d14
  d13 --> d14
  d13 --> d15
  d15 --> d6
  d16 --> d7
  d17 --> d0
  d17 --> d16
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。25 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 132 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `LValueData.pairLift_eq_smul_thetaLiftOfOne` | ThetaLift.PairLifts.CharacterLiftNorm:205 | thm | 28 | The lift `X.pairLift` is the theta lift `Θ_W 1` of the constant function `1` on `U(1)`, times the index of the principal level at the chosen places. |
| `LValueData.inner_thetaLift_constForm_self` | ThetaLift.PairLifts.CharacterLiftNorm:261 | thm | 59 | The inner product formula for the constant function `1` on `U(1)`. |
| `LValueData.eulerProd_indicator_placeSign` | ThetaLift.PairLifts.CharacterLiftNorm:329 | thm | 29 | For lift data `X` let the rank be `card n = 2 * k` with `1 < k`. |
| `LValueData.inner_pairLift_self_eq_L` | ThetaLift.PairLifts.CharacterLiftNorm:374 | thm | 40 | The squared norm of the lift `X.pairLift`. |
| `LValueData.pairLift_eq_stdClassSum_translate` | ThetaLift.PairLifts.CharacterPairLift:242 | thm | 25 | Let `X` be data for a lift from `U(1)`, and let `z` be a finite adelic point of `U(1)`. |
| `LValueData.fockPoly_eq_schurCoeffPoly` | ThetaLift.PairLifts.CharacterPairLift:295 | thm | 29 | The Fock polynomial of a coordinate vector `η` for the weight `κ` of `X.descentPair` is the matrix coefficient `z ↦ (ηᵀ G) S_κ(z) 1` (`ThetaLift.schurCoeffPoly`) of the Schur matrix `S_κ`, where `G = weylGramOver` is the Gram matrix of the  |
| `LValueData.theta_pairThetaKernel_omega_fockDatum` | ThetaLift.PairLifts.CharacterPairLift:327 | thm | 26 | Let `X` be data for a lift from `U(1)`. |
| `LValueData.map_pairWeilFinite_blockDatum` | ThetaLift.PairLifts.CriticalCharacterPairLift:63 | thm | 113 | Let `L` be a `σ`-semilinear map on the Schwartz space of `stdLineHom`, the space `Hom(W, V)` of columns for the standard spaces `W`, `V` of ranks `1` and `card n = 2 * m`. |
| `LValueData.conj_starConjugateEmbedding` | ThetaLift.PairLifts.PairLiftConjugateNorm:49 | thm | 49 | Conjugation by `σ` and by `star ∘ σ ∘ star` give the same lift data. |
| `Data.CriticalPair.exists_map_inner_jetScaledPairLift_eq_mul` | ThetaLift.PairLifts.PairLiftConjugateNorm:124 | thm | 64 | The Galois conjugate of the self-pairing of the jet-scaled lift. |
| `pairLiftLogConstant_spec` | ThetaLift.PairLifts.PairLiftConjugateNorm:251 | thm | 31 | The squared norm of a pair lift of rank `2 * k` with `2 ≤ k` and no twist places is nonzero. |
| `_private.New.ThetaLift.PairLifts.PairLiftConjugateNorm.0.New.Data.CriticalPair.exists_common_log_norm_term` | ThetaLift.PairLifts.PairLiftConjugateNorm:283 | thm | 45 | The additive term common to the logarithms for one embedding, rank and level. |
| `Data.CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq` | ThetaLift.PairLifts.PairLiftConjugateNorm:329 | thm | 16 | The logarithmic difference of normalized untwisted lifts of the same rank. |
| `LValueData.map_pairLift` | ThetaLift.PairLifts.PairLiftGaloisEquivariance:37 | thm | 87 | Conjugates of the lift. |
| `LValueData.fockPairing_fockPoly_highestVector` | ThetaLift.PairLifts.PairLiftLocalFactors:68 | thm | 29 | Let `X` be lift data and `κ = X.descentPair.columnCount` the weight with one row of length `X.rowLength τ` at each infinite place `τ`. |
| `LValueData.blockMass_eq_blockMeanSquare_div` | ThetaLift.PairLifts.PairLiftLocalFactors:137 | thm | 26 | For lift data `X` the block datum `Ψ = X.descentPair.blockFn` is a function of the columns `x` of length `card n` modulo the places of `X`: it is zero unless `x` reduces at each `X.chosenPlace` to one fixed basis vector, and then it is the  |
| `LValueData.levelEulerCorrection_eq_twistNorm_pow` | ThetaLift.PairLifts.PairLiftLocalFactors:178 | thm | 38 | A place of the lift data `X` of norm `q` enters the norm of the lift, besides the index of `X.chosenLevel` at a chosen place, through three factors: * its factor in `blockMeanSquare`, the mean square of the block datum: `q ^ (-N)` at a plac |
| `LValueData.integral_fockInner_realPairWeil` | ThetaLift.PairLifts.PairLiftLocalFactors:217 | thm | 33 | For lift data `X` let `v` be the Fock vector (`polyVector`) of the polynomial `fockPoly η` of the highest weight vector `η` of the weight `X.descentPair.columnCount`, which has one row of length `X.rowLength τ` at each infinite place `τ`; t |

Lib の入り口：New の宣言が直接使う Lib の宣言 435。フォルダごと：`AutomorphicTheory.ThetaLift.DescentPair`（49）、`AutomorphicTheory.AutomorphicForm.Adelic`（48）、`Representations.UnitaryGroups.Adelic`（47）、`Representations.SchurModule.General`（34）、`NumberTheory.NumberFields.Adelic`（28）、`Foundations.LinearAlgebra.General`（25）、`AutomorphicTheory.Weil.DualPair`（24）、`NumberTheory.NumberFields.General`（23）、`NumberTheory.CyclotomicTower.Setting`（20）、`AutomorphicTheory.ThetaLift.Weil`（17）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `CyclotomicTower.Parameters.apply_Phi_eq_Phi_placePerm` | NumberTheory.CyclotomicTower.NumberTheory.Field.InfinitePlacePermutation:38 | 5 |
| `NumberFields.FinPlace.q_bounds` | NumberTheory.NumberFields.General.NumberTheory.FinitePlaces:45 | 5 |
| `UnitaryGroups.IsConjApart.star_ne` | Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels:273 | 4 |
| `NumberFields.map_star_complex` | NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings:106 | 3 |
| `DiscreteSeries.Exchange.negCount_one_and_neg_one` | Representations.DiscreteSeries.HarishChandra.Parameters:186 | 3 |
| `ThetaLift.DescentPair.isHCParam_paramV` | AutomorphicTheory.ThetaLift.DescentPair.Harmonics:81 | 3 |
| `NumberFields.card_ResField` | NumberTheory.NumberFields.Adelic.FiniteAdeles.Basic:483 | 3 |
| `UnitaryGroups.IsConjApart.injective` | Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels:271 | 2 |
| `DiscreteSeries.Exchange.nablaBasis_eq_one` | Representations.DiscreteSeries.UnitaryLieActions.SchurOrthogonality:111 | 2 |
| `NumberFields.FinPlace.one_lt_q` | NumberTheory.NumberFields.General.NumberTheory.FinitePlaces:35 | 2 |
| `Weil.Rows.places_levelModulus` | AutomorphicTheory.Weil.DualPair.LevelModulus:117 | 2 |
| `NumberFields.map_classSum` | NumberTheory.NumberFields.Adelic.Hecke.ClassSums:246 | 2 |
| `ClassField.AutChar.HasWeight.of_weight_eq` | AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters:73 | 2 |
| `UnitaryGroups.relIndex_ne_zero_of_isLevel` | Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels:330 | 2 |
| `ThetaLift.DescentPair.normalizedDescent_eq_inner_vectorKernelForm` | AutomorphicTheory.ThetaLift.DescentPair.VectorKernel:168 | 2 |

