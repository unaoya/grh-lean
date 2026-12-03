## grh-snapshot：下界 C から ①（アルキメデス的な jet の大きさ）へ

根（上界の不等式）：`mul_totalRemainder_le_of_short_target_family`。目標（箱）：`CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（AutomorphicTheory.ThetaFunction.JetEstimates.Size.GaloisJetBounds:342）。

根の閉包（New の中の辺、目標は箱）：New の宣言 1893。そのうち**橋**（根から目標への道の上）16（行数 983）。目標に届く根：`mul_totalRemainder_le_of_short_target_family`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["LowerBound"]
    b3["chainVolumeReciprocalAtVacuumPoint_one_ne_zero"]
    b4["exists_normalizedChainVolume_at_goodTwists"]
    b5["exists_spanningAuxiliaryForms_at_goodTwists"]
    b10["norm_map_chainVolumeReciprocalAtVacuumPoint_one_le"]
    b11["norm_padic_chainVolumeReciprocalAtVacuumPoint_le"]
    b13["span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer"]
  end
  subgraph s1["LowerBound.AuxiliaryForms"]
    b9["norm_lastPathPeriod_le"]
    b14["sqrt_weylNormSq_lastPathKernel_le"]
  end
  subgraph s2["LowerBound.HeckeValues"]
    b6["integralAlgebraicPartGeometricMean_spec"]
    b7["mainPairTestCoefficient_spec"]
    b12["norm_padic_normalizedMainPairReciprocal_le"]
  end
  subgraph s3["MainInequality.Application"]
    b8[["mul_totalRemainder_le_of_short_target_family"]]
  end
  subgraph s4["ThetaLift.PairLifts"]
    b1["CriticalPair.norm_map_integralAlgebraicPart_le"]
    b2["CriticalPair.norm_map_integralAlgebraicPart_le_classBound"]
    b15["norm_map_integralAlgebraicPart_le_of_flatLift"]
    b16["_private.New.ThetaLift.PairLifts.AlgebraicPartJetBounds.0.sqrt_weylNormSq_flatKernel_le"]
  end
  subgraph tg["目標"]
    b0(["CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
  end
  b1 --> b2
  b2 --> b15
  b3 --> b7
  b4 --> b3
  b4 --> b10
  b4 --> b11
  b5 --> b13
  b6 --> b1
  b7 --> b6
  b8 --> b4
  b8 --> b5
  b9 --> b14
  b10 --> b7
  b11 --> b12
  b12 --> b7
  b13 --> b9
  b14 --> b0
  b15 --> b16
  b16 --> b0
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `LowerBound.ChainVolumeBounds` | 8 | 846 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.AuxiliaryForms` | 47 | 837 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.RegularFamily` | 13 | 741 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.ComparisonOperators` | 9 | 686 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.ChainDeterminants` | 3 | 652 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.HeckeValues` | 30 | 450 | mul_totalRemainder_le_of_short_target_family |
| `ThetaLift.LowerRow` | 13 | 390 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.AuxiliaryFormSpanning` | 6 | 380 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.GridPaths` | 27 | 343 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.SingleLiftVolumeReciprocal` | 3 | 319 | mul_totalRemainder_le_of_short_target_family |
| `ThetaLift.SingleLifts` | 6 | 315 | mul_totalRemainder_le_of_short_target_family |
| `ThetaLift.PairLifts` | 35 | 313 | mul_totalRemainder_le_of_short_target_family |
| `AutomorphicForm.FormSpaces` | 14 | 305 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.TheoremC` | 3 | 236 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.Chain` | 10 | 189 | mul_totalRemainder_le_of_short_target_family |
| `YoungDiagram.Grids` | 15 | 184 | mul_totalRemainder_le_of_short_target_family |
| `JetEstimates.Sharpness` | 1 | 179 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.CarrierForms` | 2 | 170 | mul_totalRemainder_le_of_short_target_family |
| `NumberTheory.Twists` | 34 | 160 | mul_totalRemainder_le_of_short_target_family |
| `NumberTheory.Levels` | 16 | 143 | mul_totalRemainder_le_of_short_target_family |
| `NumberTheory.PrimeSums` | 5 | 137 | mul_totalRemainder_le_of_short_target_family |
| `AutomorphicForm.Levels` | 10 | 133 | mul_totalRemainder_le_of_short_target_family |
| `AutomorphicForm.Spaces` | 3 | 112 | mul_totalRemainder_le_of_short_target_family |
| `Setting.Sizes` | 37 | 106 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.ChainVolumeReciprocal` | 2 | 85 | mul_totalRemainder_le_of_short_target_family |
| `YoungDiagram.Indices` | 10 | 49 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.ComparisonGeometry` | 9 | 46 | mul_totalRemainder_le_of_short_target_family |
| `Setting.Data` | 27 | 33 | mul_totalRemainder_le_of_short_target_family |
| `YoungDiagram.Weights` | 2 | 29 | mul_totalRemainder_le_of_short_target_family |
| `MainInequality.Application` | 2 | 2 | mul_totalRemainder_le_of_short_target_family |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` | LowerBound.AuxiliaryFormSpanning:49 | thm | 198 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The normalized first-path scalar is nonzero, is one at the trivial twist, and has the prescribed modulus. |
| `sqrt_weylNormSq_lastPathKernel_le` | LowerBound.AuxiliaryForms.LastPathBounds:176 | thm | 35 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For the trivial twist, the theta kernel `lastPathKernel 1 z j` lifts forms from the `j`-th to the next space of the half `z` of the last path. |
| `norm_lastPathPeriod_le` | LowerBound.AuxiliaryForms.LastPathBounds:212 | thm | 83 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Conjugates of `Ξ = lastPathPeriod Ψ y` for the trivial twist. |
| `chainVolumeReciprocalAtVacuumPoint_one_ne_zero` | LowerBound.ChainVolumeBounds:197 | thm | 25 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | A nonzero vacuum value ensures the reciprocal at the trivial twist is nonzero. |
| `norm_map_chainVolumeReciprocalAtVacuumPoint_one_le` | LowerBound.ChainVolumeBounds:223 | thm | 46 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | At the trivial twist, the archimedean bound is the sum of the bounds for the stage reciprocals. |
| `norm_padic_chainVolumeReciprocalAtVacuumPoint_le` | LowerBound.ChainVolumeBounds:270 | thm | 78 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Evaluate the reciprocal at the good twist of coprime modulus supplied at the finite place. |
| `norm_padic_normalizedMainPairReciprocal_le` | LowerBound.HeckeValues.MainPairReciprocal:124 | thm | 33 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Use the test forms at `ι` and its conjugate, at the same twist, to bound the normalized reciprocal at `ι`. |
| `integralAlgebraicPartGeometricMean_spec` | LowerBound.HeckeValues.TestFormPairings:696 | thm | 33 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `χ` run over the finite group `tameChars` of characters of `U(1)(𝔸)` of weight zero whose tame part is trivial off the chosen places. |
| `mainPairTestCoefficient_spec` | LowerBound.HeckeValues.TestFormPairings:780 | thm | 152 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | If `y` is a nonzero point of the integral vacuum, the test coefficient is nonzero, has the stated bound at infinity, and bounds a test-form pairing at each prime and twist of coprime modulus. |
| `exists_normalizedChainVolume_at_goodTwists` | LowerBound.TheoremC:56 | thm | 73 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The normalized reciprocal is obtained from the same comparison data at every twist. |
| `exists_spanningAuxiliaryForms_at_goodTwists` | LowerBound.TheoremC:168 | thm | 15 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The normalized first-path scalar gives a spanning set of auxiliary forms. |
| `mul_totalRemainder_le_of_short_target_family` | MainInequality.Application.VolumeProductFormula:42 | thm | 59 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Apply the short-family lattice bound with the normalized chain reciprocal and the auxiliary forms of Theorem C. |
| `_private.New.ThetaLift.PairLifts.AlgebraicPartJetBounds.0.sqrt_weylNormSq_flatKernel_le` | ThetaLift.PairLifts.AlgebraicPartJetBounds:35 | thm | 42 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination |  |
| `norm_map_integralAlgebraicPart_le_of_flatLift` | ThetaLift.PairLifts.AlgebraicPartJetBounds:85 | thm | 57 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The conjugates of the algebraic part are bounded using the two actual class counts. |
| `CriticalPair.norm_map_integralAlgebraicPart_le_classBound` | ThetaLift.PairLifts.AlgebraicPartJetBounds:184 | thm | 30 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The conjugate of the integral algebraic part is bounded by its integer multiplier and the squared-norm bound with the actual class counts. |
| `CriticalPair.norm_map_integralAlgebraicPart_le` | ThetaLift.PairLifts.AlgebraicPartJetBounds:215 | thm | 24 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For a flat pair, `‖σ (integralAlgebraicPart hp.2 TameChar.one)‖ ≤ exp (D.x ^ 34)`. |

