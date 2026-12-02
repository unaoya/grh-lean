## grh-snapshot：下界 C から ①（アルキメデス的な jet の大きさ）へ

根（上界の不等式）：`integral_forms_long_of_signedIndexAtLe`。目標（箱）：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（JetEstimates.Size.GaloisJetBounds:332）。

根の閉包（New の中の辺、目標は箱）：New の宣言 6251。そのうち**橋**（根から目標への道の上）13（行数 807）。目標に届く根：`integral_forms_long_of_signedIndexAtLe`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["LowerBound"]
    b3[["integral_forms_long_of_signedIndexAtLe"]]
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
| `LowerBound.RegularFamily` | 13 | 3561 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.AuxiliaryForms` | 49 | 2375 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.ComparisonOperators` | 7 | 2061 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.ChainDeterminants` | 4 | 1427 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.ChainDeterminantHeight` | 7 | 1288 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.HeckeValues` | 29 | 1202 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.PairLifts` | 36 | 837 | integral_forms_long_of_signedIndexAtLe |
| `JetEstimates.Sharpness` | 5 | 800 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.LiftDeterminantHeight` | 6 | 798 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.LowerRow` | 9 | 685 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.AuxiliaryFormSpanning` | 6 | 581 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.TheoremC` | 6 | 516 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.GridPaths` | 18 | 420 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.Fields` | 40 | 334 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.FormSpaces` | 6 | 313 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.CarrierForms` | 1 | 291 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.Chain` | 8 | 267 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.Spaces` | 1 | 266 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.SingleLifts` | 1 | 257 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.Levels` | 7 | 237 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.TargetParameter` | 1 | 195 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.Chains` | 4 | 190 | integral_forms_long_of_signedIndexAtLe |
| `ThetaFunction.IntegralVacuum` | 1 | 164 | integral_forms_long_of_signedIndexAtLe |
| `ThetaFunction.SpaceTheta` | 3 | 159 | integral_forms_long_of_signedIndexAtLe |
| `Setting.Magnitudes` | 32 | 137 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.ComparisonGeometry` | 11 | 126 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.LiftIndicesAndLabels` | 10 | 106 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.GridNodes` | 6 | 94 | integral_forms_long_of_signedIndexAtLe |
| `ThetaFunction.JetScale` | 1 | 93 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.LValues` | 3 | 85 | integral_forms_long_of_signedIndexAtLe |
| `Setting.AdmissibleData` | 24 | 72 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.Twist` | 1 | 69 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.Size` | 2 | 68 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.WeightColumns` | 1 | 66 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.WeightParameters` | 1 | 58 | integral_forms_long_of_signedIndexAtLe |
| `Setting.LiftIndices` | 1 | 51 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.DescentPair` | 22 | 49 | integral_forms_long_of_signedIndexAtLe |
| `ProductFormula.TwistedLattice` | 9 | 29 | integral_forms_long_of_signedIndexAtLe |
| `ProductFormula.ProductFormula` | 2 | 23 | integral_forms_long_of_signedIndexAtLe |
| `Setting.FieldsAndPlaces` | 1 | 23 | integral_forms_long_of_signedIndexAtLe |
| `JetEstimates.Size` | 2 | 21 | integral_forms_long_of_signedIndexAtLe |
| `ThetaFunction.Galois` | 1 | 15 | integral_forms_long_of_signedIndexAtLe |
| `Setting.FieldTower` | 12 | 14 | integral_forms_long_of_signedIndexAtLe |
| `ProductFormula.RationalProductFormula` | 1 | 6 | integral_forms_long_of_signedIndexAtLe |
| `ProductFormula.PrimePadicIso` | 5 | 5 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.General` | 1 | 1 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.RegularParameters` | 1 | 1 | integral_forms_long_of_signedIndexAtLe |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` | LowerBound.AuxiliaryFormSpanning:43 | thm | 45 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The normalized first-path scalar is nonzero, is one at the trivial twist, and has the prescribed modulus. |
| `sqrt_weylNormSq_lastPathKernel_le` | LowerBound.AuxiliaryForms.SpanningForms:315 | thm | 34 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For the trivial twist, the theta kernel `lastPathKernel 1 z j` lifts forms from the `j`-th to the next space of the half `z` of the last path. |
| `norm_lastPathPeriod_le` | LowerBound.AuxiliaryForms.SpanningForms:350 | thm | 68 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Conjugates of `Ξ = lastPathPeriod Ψ y` for the trivial twist. |
| `lowerChain_integral_and_weylNormSq_le` | LowerBound.AuxiliaryForms.SpanningForms:713 | thm | 88 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The explicit scale makes the chains of integral forms integral and bounds the conjugate norms for the trivial twist. |
| `span_short_lifts_eq_top` | LowerBound.AuxiliaryForms.SpanningForms:829 | thm | 21 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Short forms with integral lifts span the forms of principal level, for the given period transfer factors. |
| `norm_padic_normalizedMainPairReciprocal_le` | LowerBound.HeckeValues.InverseRatioHeight:119 | thm | 71 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Use the test forms at `ι` and its conjugate, at the same twist, to bound the normalized reciprocal at `ι`. |
| `algebraicPartMean_spec` | LowerBound.HeckeValues.TestFormPairings:672 | thm | 32 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `χ` run over the finite group `tameChars` of characters of `U(1)(𝔸)` of weight zero whose tame part is trivial off the chosen places. |
| `mainPairTestCoefficient_spec` | LowerBound.HeckeValues.TestFormPairings:755 | thm | 148 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | If `y` is a nonzero point of the integral vacuum, the test coefficient is nonzero, has the stated bound at infinity, and bounds a test-form pairing at each prime and twist of coprime modulus. |
| `integral_forms_long_of_signedIndexAtLe` | LowerBound.TheoremC:104 | thm | 149 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Theorem C with a signed local index. |
| `_private.New.ThetaLift.PairLifts.AlgebraicPartJetBounds.0.sqrt_weylNormSq_flatKernel_le` | ThetaLift.PairLifts.AlgebraicPartJetBounds:30 | thm | 42 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination |  |
| `norm_map_integralAlgebraicPart_le_of_flatLift` | ThetaLift.PairLifts.AlgebraicPartJetBounds:80 | thm | 57 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The conjugates of the algebraic part are bounded using the two actual class counts. |
| `CriticalPair.norm_map_integralAlgebraicPart_le_classBound` | ThetaLift.PairLifts.AlgebraicPartJetBounds:180 | thm | 29 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The conjugate of the integral algebraic part is bounded by its integer multiplier and the squared-norm bound with the actual class counts. |
| `CriticalPair.norm_map_integralAlgebraicPart_le` | ThetaLift.PairLifts.AlgebraicPartJetBounds:210 | thm | 23 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For a flat pair, `‖σ (integralAlgebraicPart hp.2 TameChar.one)‖ ≤ exp (D.x ^ 34)`. |

