## grh-snapshot：下界 C から ①（アルキメデス的な jet の大きさ）へ

根（上界の不等式）：`integral_forms_long_of_targetIndexNorm_le`。目標（箱）：`CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（AutomorphicTheory.ThetaFunction.JetEstimates.Size.GaloisJetBounds:342）。

根の閉包（New の中の辺、目標は箱）：New の宣言 2553。そのうち**橋**（根から目標への道の上）13（行数 821）。目標に届く根：`integral_forms_long_of_targetIndexNorm_le`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["LowerBound"]
    b4[["integral_forms_long_of_targetIndexNorm_le"]]
    b9["span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer"]
  end
  subgraph s1["LowerBound.AuxiliaryForms"]
    b5["lowerChain_integral_and_weylNormSq_le"]
    b7["norm_lastPathPeriod_le"]
    b10["span_short_lifts_eq_top"]
    b11["sqrt_weylNormSq_lastPathKernel_le"]
  end
  subgraph s2["LowerBound.HeckeValues"]
    b3["integralAlgebraicPartGeometricMean_spec"]
    b6["mainPairTestCoefficient_spec"]
    b8["norm_padic_normalizedMainPairReciprocal_le"]
  end
  subgraph s3["ThetaLift.PairLifts"]
    b1["CriticalPair.norm_map_integralAlgebraicPart_le"]
    b2["CriticalPair.norm_map_integralAlgebraicPart_le_classBound"]
    b12["norm_map_integralAlgebraicPart_le_of_flatLift"]
    b13["_private.New.ThetaLift.PairLifts.AlgebraicPartJetBounds.0.sqrt_weylNormSq_flatKernel_le"]
  end
  subgraph tg["目標"]
    b0(["CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
  end
  b1 --> b2
  b2 --> b12
  b3 --> b1
  b4 --> b8
  b4 --> b9
  b5 --> b7
  b6 --> b3
  b7 --> b11
  b8 --> b6
  b9 --> b10
  b10 --> b5
  b11 --> b0
  b12 --> b13
  b13 --> b0
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `LowerBound.AuxiliaryForms` | 52 | 1138 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ComparisonOperators` | 7 | 1026 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.RegularFamily` | 12 | 743 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ChainDeterminants` | 4 | 726 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ChainVolumeReciprocal` | 7 | 632 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.HeckeValues` | 29 | 628 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.SingleLiftVolumeReciprocal` | 6 | 469 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.LowerRow` | 10 | 457 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.AuxiliaryFormSpanning` | 6 | 398 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.PairLifts` | 36 | 315 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.TheoremC` | 6 | 303 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.GridPaths` | 18 | 265 | integral_forms_long_of_targetIndexNorm_le |
| `JetEstimates.Sharpness` | 5 | 202 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.CarrierForms` | 1 | 170 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.Grids` | 7 | 164 | integral_forms_long_of_targetIndexNorm_le |
| `AutomorphicForm.FormSpaces` | 8 | 153 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.SingleLifts` | 1 | 135 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.Chain` | 8 | 134 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.Levels` | 13 | 124 | integral_forms_long_of_targetIndexNorm_le |
| `AutomorphicForm.Levels` | 7 | 122 | integral_forms_long_of_targetIndexNorm_le |
| `AutomorphicForm.Spaces` | 1 | 109 | integral_forms_long_of_targetIndexNorm_le |
| `Setting.Sizes` | 35 | 106 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.Twists` | 29 | 95 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ComparisonGeometry` | 11 | 62 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.Indices` | 6 | 45 | integral_forms_long_of_targetIndexNorm_le |
| `Setting.Data` | 24 | 31 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.Weights` | 2 | 29 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.PrimeSums` | 2 | 25 | integral_forms_long_of_targetIndexNorm_le |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` | LowerBound.AuxiliaryFormSpanning:47 | thm | 45 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The normalized first-path scalar is nonzero, is one at the trivial twist, and has the prescribed modulus. |
| `sqrt_weylNormSq_lastPathKernel_le` | LowerBound.AuxiliaryForms.LastPathBounds:279 | thm | 34 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For the trivial twist, the theta kernel `lastPathKernel 1 z j` lifts forms from the `j`-th to the next space of the half `z` of the last path. |
| `norm_lastPathPeriod_le` | LowerBound.AuxiliaryForms.LastPathBounds:314 | thm | 71 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Conjugates of `Ξ = lastPathPeriod Ψ y` for the trivial twist. |
| `lowerChain_integral_and_weylNormSq_le` | LowerBound.AuxiliaryForms.SpanningForms:63 | thm | 79 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The explicit scale makes the chains of integral forms integral and bounds the conjugate norms for the trivial twist. |
| `span_short_lifts_eq_top` | LowerBound.AuxiliaryForms.SpanningForms:170 | thm | 21 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Short forms with integral lifts span the forms of principal level, for the given period transfer factors. |
| `norm_padic_normalizedMainPairReciprocal_le` | LowerBound.HeckeValues.MainPairReciprocal:128 | thm | 76 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Use the test forms at `ι` and its conjugate, at the same twist, to bound the normalized reciprocal at `ι`. |
| `integralAlgebraicPartGeometricMean_spec` | LowerBound.HeckeValues.TestFormPairings:696 | thm | 33 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `χ` run over the finite group `tameChars` of characters of `U(1)(𝔸)` of weight zero whose tame part is trivial off the chosen places. |
| `mainPairTestCoefficient_spec` | LowerBound.HeckeValues.TestFormPairings:780 | thm | 152 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | If `y` is a nonzero point of the integral vacuum, the test coefficient is nonzero, has the stated bound at infinity, and bounds a test-form pairing at each prime and twist of coprime modulus. |
| `integral_forms_long_of_targetIndexNorm_le` | LowerBound.TheoremC:110 | thm | 159 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Theorem C. |
| `_private.New.ThetaLift.PairLifts.AlgebraicPartJetBounds.0.sqrt_weylNormSq_flatKernel_le` | ThetaLift.PairLifts.AlgebraicPartJetBounds:34 | thm | 42 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination |  |
| `norm_map_integralAlgebraicPart_le_of_flatLift` | ThetaLift.PairLifts.AlgebraicPartJetBounds:84 | thm | 57 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The conjugates of the algebraic part are bounded using the two actual class counts. |
| `CriticalPair.norm_map_integralAlgebraicPart_le_classBound` | ThetaLift.PairLifts.AlgebraicPartJetBounds:189 | thm | 29 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The conjugate of the integral algebraic part is bounded by its integer multiplier and the squared-norm bound with the actual class counts. |
| `CriticalPair.norm_map_integralAlgebraicPart_le` | ThetaLift.PairLifts.AlgebraicPartJetBounds:219 | thm | 23 | CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For a flat pair, `‖σ (integralAlgebraicPart hp.2 TameChar.one)‖ ≤ exp (D.x ^ 34)`. |

