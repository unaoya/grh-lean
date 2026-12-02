## grh-snapshot：下界 C から ①（アルキメデス的な jet の大きさ）へ

根（上界の不等式）：`integral_forms_long_of_targetIndexNorm_le`。目標（箱）：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（JetEstimates.Size.GaloisJetBounds:332）。

根の閉包（New の中の辺、目標は箱）：New の宣言 6311。そのうち**橋**（根から目標への道の上）13（行数 811）。目標に届く根：`integral_forms_long_of_targetIndexNorm_le`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["LowerBound"]
    b3[["integral_forms_long_of_targetIndexNorm_le"]]
    b8["span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer"]
  end
  subgraph s1["LowerBound.AuxiliaryForms"]
    b4["lowerChain_integral_and_weylNormSq_le"]
    b6["norm_lastPathPeriod_le"]
    b9["span_short_lifts_eq_top"]
    b10["sqrt_weylNormSq_lastPathKernel_le"]
  end
  subgraph s2["LowerBound.HeckeValues"]
    b2["algebraicPartMean_spec"]
    b5["mainPairTestCoefficient_spec"]
    b7["norm_padic_normalizedMainPairReciprocal_le"]
  end
  subgraph s3["ThetaLift.PairLifts"]
    b0["CriticalPair.norm_map_integralAlgebraicPart_le"]
    b1["CriticalPair.norm_map_integralAlgebraicPart_le_classBound"]
    b12["norm_map_integralAlgebraicPart_le_of_flatLift"]
    b13["_private.New.ThetaLift.PairLifts.AlgebraicPartJetBounds.0.sqrt_weylNormSq_flatKernel_le"]
  end
  subgraph tg["目標"]
    b11(["sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
  end
  b0 --> b1
  b1 --> b12
  b2 --> b0
  b3 --> b7
  b3 --> b8
  b4 --> b6
  b5 --> b2
  b6 --> b10
  b7 --> b5
  b8 --> b9
  b9 --> b4
  b10 --> b11
  b12 --> b13
  b13 --> b11
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `LowerBound.RegularFamily` | 12 | 3576 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.AuxiliaryForms` | 51 | 2387 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ComparisonOperators` | 7 | 2072 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ChainDeterminants` | 4 | 1448 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ChainVolumeReciprocal` | 7 | 1301 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.HeckeValues` | 29 | 1207 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.PairLifts` | 36 | 837 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.SingleLiftVolumeReciprocal` | 6 | 807 | integral_forms_long_of_targetIndexNorm_le |
| `JetEstimates.Sharpness` | 5 | 800 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.LowerRow` | 10 | 695 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.AuxiliaryFormSpanning` | 6 | 587 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.TheoremC` | 6 | 516 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.GridPaths` | 18 | 420 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.Fields` | 41 | 334 | integral_forms_long_of_targetIndexNorm_le |
| `AutomorphicForm.FormSpaces` | 8 | 313 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.CarrierForms` | 1 | 291 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.Chain` | 8 | 267 | integral_forms_long_of_targetIndexNorm_le |
| `AutomorphicForm.Spaces` | 1 | 266 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.SingleLifts` | 1 | 257 | integral_forms_long_of_targetIndexNorm_le |
| `AutomorphicForm.Levels` | 7 | 237 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.TargetParameter` | 1 | 195 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.Chains` | 4 | 190 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaFunction.IntegralVacuum` | 1 | 164 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaFunction.SpaceTheta` | 3 | 159 | integral_forms_long_of_targetIndexNorm_le |
| `Setting.Magnitudes` | 32 | 137 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ComparisonGeometry` | 11 | 126 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.GridNodes` | 6 | 94 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaFunction.JetScale` | 1 | 93 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.LValues` | 3 | 85 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.Indices` | 6 | 83 | integral_forms_long_of_targetIndexNorm_le |
| `Setting.AdmissibleData` | 24 | 72 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.Twist` | 1 | 69 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.Size` | 2 | 68 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.Weights` | 2 | 68 | integral_forms_long_of_targetIndexNorm_le |
| `Setting.LiftIndices` | 1 | 51 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.DescentPair` | 22 | 49 | integral_forms_long_of_targetIndexNorm_le |
| `ProductFormula.ProductFormula` | 2 | 46 | integral_forms_long_of_targetIndexNorm_le |
| `ProductFormula.TwistedLattice` | 9 | 26 | integral_forms_long_of_targetIndexNorm_le |
| `Setting.FieldsAndPlaces` | 1 | 23 | integral_forms_long_of_targetIndexNorm_le |
| `JetEstimates.Size` | 2 | 21 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaFunction.Galois` | 1 | 15 | integral_forms_long_of_targetIndexNorm_le |
| `Setting.FieldTower` | 12 | 14 | integral_forms_long_of_targetIndexNorm_le |
| `ProductFormula.CoordinateMinors` | 1 | 6 | integral_forms_long_of_targetIndexNorm_le |
| `ProductFormula.PrimePadicIso` | 6 | 6 | integral_forms_long_of_targetIndexNorm_le |
| `ProductFormula.RationalProductFormula` | 1 | 6 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.General` | 3 | 4 | integral_forms_long_of_targetIndexNorm_le |
| `AutomorphicForm.General` | 1 | 1 | integral_forms_long_of_targetIndexNorm_le |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` | LowerBound.AuxiliaryFormSpanning:43 | thm | 45 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The normalized first-path scalar is nonzero, is one at the trivial twist, and has the prescribed modulus. |
| `sqrt_weylNormSq_lastPathKernel_le` | LowerBound.AuxiliaryForms.SpanningForms:314 | thm | 34 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For the trivial twist, the theta kernel `lastPathKernel 1 z j` lifts forms from the `j`-th to the next space of the half `z` of the last path. |
| `norm_lastPathPeriod_le` | LowerBound.AuxiliaryForms.SpanningForms:349 | thm | 68 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Conjugates of `Ξ = lastPathPeriod Ψ y` for the trivial twist. |
| `lowerChain_integral_and_weylNormSq_le` | LowerBound.AuxiliaryForms.SpanningForms:727 | thm | 79 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The explicit scale makes the chains of integral forms integral and bounds the conjugate norms for the trivial twist. |
| `span_short_lifts_eq_top` | LowerBound.AuxiliaryForms.SpanningForms:834 | thm | 21 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Short forms with integral lifts span the forms of principal level, for the given period transfer factors. |
| `norm_padic_normalizedMainPairReciprocal_le` | LowerBound.HeckeValues.MainPairReciprocal:120 | thm | 76 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Use the test forms at `ι` and its conjugate, at the same twist, to bound the normalized reciprocal at `ι`. |
| `algebraicPartMean_spec` | LowerBound.HeckeValues.TestFormPairings:672 | thm | 32 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `χ` run over the finite group `tameChars` of characters of `U(1)(𝔸)` of weight zero whose tame part is trivial off the chosen places. |
| `mainPairTestCoefficient_spec` | LowerBound.HeckeValues.TestFormPairings:755 | thm | 148 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | If `y` is a nonzero point of the integral vacuum, the test coefficient is nonzero, has the stated bound at infinity, and bounds a test-form pairing at each prime and twist of coprime modulus. |
| `integral_forms_long_of_targetIndexNorm_le` | LowerBound.TheoremC:104 | thm | 157 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Theorem C. |
| `_private.New.ThetaLift.PairLifts.AlgebraicPartJetBounds.0.sqrt_weylNormSq_flatKernel_le` | ThetaLift.PairLifts.AlgebraicPartJetBounds:30 | thm | 42 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination |  |
| `norm_map_integralAlgebraicPart_le_of_flatLift` | ThetaLift.PairLifts.AlgebraicPartJetBounds:80 | thm | 57 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The conjugates of the algebraic part are bounded using the two actual class counts. |
| `CriticalPair.norm_map_integralAlgebraicPart_le_classBound` | ThetaLift.PairLifts.AlgebraicPartJetBounds:180 | thm | 29 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The conjugate of the integral algebraic part is bounded by its integer multiplier and the squared-norm bound with the actual class counts. |
| `CriticalPair.norm_map_integralAlgebraicPart_le` | ThetaLift.PairLifts.AlgebraicPartJetBounds:210 | thm | 23 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For a flat pair, `‖σ (integralAlgebraicPart hp.2 TameChar.one)‖ ≤ exp (D.x ^ 34)`. |

