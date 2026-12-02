## grh-snapshot：下界 C から ①（アルキメデス的な jet の大きさ）へ

根（上界の不等式）：`integral_forms_long_of_signedIndexAtLe`。目標（箱）：`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（JetEstimates.Size.GaloisJetBounds:332）。

根の閉包（New の中の辺、目標は箱）：New の宣言 6144。そのうち**橋**（根から目標への道の上）14（行数 795）。目標に届く根：`integral_forms_long_of_signedIndexAtLe`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["LowerBound"]
    b7["heightLe_liftDeterminant_ratio"]
    b8[["integral_forms_long_of_signedIndexAtLe"]]
    b11["span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer"]
  end
  subgraph s1["LowerBound.AuxiliaryForms"]
    b9["lowerChain_integral_and_weylNormSq_le"]
    b10["norm_lastPathPeriod_le"]
    b12["span_short_lifts_eq_top"]
    b13["sqrt_weylNormSq_lastPathKernel_le"]
  end
  subgraph s2["LowerBound.HeckeValues"]
    b3["algebraicPartMean_spec"]
    b4["exists_isTestForm_le_norm_inner_normalizedPairLift"]
    b5["heightLe_inv_heckeValueProd_div"]
    b6["heightLe_inv_ratio"]
  end
  subgraph s3["ThetaLift.HeckeValues"]
    b0["CriticalPair.norm_map_integralAlgebraicPart_le"]
    b1["CriticalPair.norm_map_integralAlgebraicPart_le_classBound"]
    b2["CriticalPair.sqrt_weylNormSq_pointKernel_le"]
  end
  subgraph tg["目標"]
    b14(["sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"])
  end
  b0 --> b1
  b1 --> b2
  b2 --> b14
  b3 --> b0
  b4 --> b3
  b5 --> b6
  b6 --> b4
  b7 --> b5
  b8 --> b7
  b8 --> b11
  b9 --> b10
  b10 --> b13
  b11 --> b12
  b12 --> b9
  b13 --> b14
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `LowerBound.RegularFamily` | 2 | 3512 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.AuxiliaryForms` | 48 | 2364 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.ComparisonOperators` | 11 | 2044 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.ChainDeterminantHeight` | 2 | 1453 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.ChainDeterminants` | 2 | 1279 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.HeckeValues` | 20 | 1182 | integral_forms_long_of_signedIndexAtLe |
| `JetEstimates.Sharpness` | 5 | 787 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.AuxiliaryFormSpanning` | 7 | 687 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.GoodProjectionLifts` | 2 | 656 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.LiftDeterminantHeight` | 2 | 653 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.TargetLattice` | 2 | 625 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.Chain` | 1 | 574 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.TwistRatios` | 1 | 568 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.RowChain` | 4 | 560 | integral_forms_long_of_signedIndexAtLe |
| `GoodTwists.Statement` | 7 | 555 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.HeckeValues` | 31 | 497 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.PairLifts` | 4 | 467 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.GoodLifts` | 1 | 455 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.GridPaths` | 18 | 420 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.GoodFormMultiplicities` | 1 | 411 | integral_forms_long_of_signedIndexAtLe |
| `GoodTwists.LocalExponents` | 11 | 353 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.Fields` | 43 | 335 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.Forms` | 6 | 312 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.CarrierForms` | 1 | 291 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.GoodProjection` | 1 | 281 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.Spaces` | 2 | 269 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.RowLiftData` | 1 | 255 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.Levels` | 6 | 236 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.TargetParameter` | 2 | 198 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.VacuumDatumCombinations` | 3 | 189 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.Chain` | 6 | 181 | integral_forms_long_of_signedIndexAtLe |
| `ThetaFunction.Vacuum` | 5 | 169 | integral_forms_long_of_signedIndexAtLe |
| `Setting.Magnitudes` | 32 | 137 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.ChosenLevelPlaces` | 1 | 130 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.Size` | 3 | 127 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.ComparisonGeometry` | 11 | 126 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.LiftIndicesAndLabels` | 11 | 108 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.GridNodes` | 6 | 94 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.LValues` | 4 | 85 | integral_forms_long_of_signedIndexAtLe |
| `Setting.AdmissibleData` | 28 | 76 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.Twist` | 1 | 69 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.WeightColumns` | 1 | 66 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.PrimeSums` | 2 | 62 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.WeightParameters` | 1 | 58 | integral_forms_long_of_signedIndexAtLe |
| `Setting.LiftIndices` | 1 | 51 | integral_forms_long_of_signedIndexAtLe |
| `Lattice.TwistedLattice` | 4 | 47 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.Descent` | 1 | 42 | integral_forms_long_of_signedIndexAtLe |
| `Setting.FieldsAndPlaces` | 1 | 23 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.AuxiliaryPair` | 16 | 21 | integral_forms_long_of_signedIndexAtLe |
| `JetEstimates.Size` | 2 | 21 | integral_forms_long_of_signedIndexAtLe |
| `Lattice.TwistedLatticeIndex` | 2 | 15 | integral_forms_long_of_signedIndexAtLe |
| `Setting.FieldTower` | 12 | 14 | integral_forms_long_of_signedIndexAtLe |
| `Lattice.Heights` | 10 | 10 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.ShortForms` | 1 | 1 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.RegularParameters` | 1 | 1 | integral_forms_long_of_signedIndexAtLe |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` | LowerBound.AuxiliaryFormSpanning:43 | thm | 45 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The normalized first-path scalar is nonzero, is one at the trivial twist, and has the prescribed modulus. |
| `sqrt_weylNormSq_lastPathKernel_le` | LowerBound.AuxiliaryForms.SpanningForms:315 | thm | 34 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For the trivial twist, the theta kernel `lastPathKernel 1 z j` lifts forms from the `j`-th to the next space of the half `z` of the last path. |
| `norm_lastPathPeriod_le` | LowerBound.AuxiliaryForms.SpanningForms:350 | thm | 68 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Conjugates of `Ξ = lastPathPeriod Ψ y` for the trivial twist. |
| `lowerChain_integral_and_weylNormSq_le` | LowerBound.AuxiliaryForms.SpanningForms:713 | thm | 88 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The explicit scale makes the chains of integral forms integral and bounds the conjugate norms for the trivial twist. |
| `span_short_lifts_eq_top` | LowerBound.AuxiliaryForms.SpanningForms:829 | thm | 21 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Short forms with integral lifts span the forms of principal level, for the given period transfer factors. |
| `heightLe_inv_ratio` | LowerBound.HeckeValues.InverseRatioHeight:77 | thm | 125 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `θ ι` be `m`-fold twists (characters of weight zero whose first `m` powers are ramified at every place of the modulus), one for each prime `p` and isomorphism `ι : ℂ ≃ ℚ̄_p`. |
| `heightLe_inv_heckeValueProd_div` | LowerBound.HeckeValues.InverseRatioHeight:203 | thm | 39 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `θ ι` be `m`-fold twists, one for each prime `p` and isomorphism `ι : ℂ ≃ ℚ̄_p`. |
| `algebraicPartMean_spec` | LowerBound.HeckeValues.TestFormPairings:671 | thm | 32 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Let `χ` run over the finite group `tameChars` of characters of `U(1)(𝔸)` of weight zero whose tame part is trivial off the chosen places. |
| `exists_isTestForm_le_norm_inner_normalizedPairLift` | LowerBound.HeckeValues.TestFormPairings:704 | thm | 164 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | A form with small pairing. |
| `heightLe_liftDeterminant_ratio` | LowerBound.LiftDeterminantHeight:79 | thm | 48 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The cost of one lift: for a family of twists `ξ_ι = θ ι` as in `IsRegularFamily`, the ratio `Z_j (1) / Z_j (ξ_ι ^ j)` has height at most `d (liftDeterminantRatioLogError - k directionAmount)`. |
| `integral_forms_long_of_signedIndexAtLe` | LowerBound.TheoremC:52 | thm | 52 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Theorem C with a signed local index. |
| `CriticalPair.sqrt_weylNormSq_pointKernel_le` | ThetaLift.HeckeValues.AlgebraicPartJetBounds:23 | thm | 32 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | Archimedean bound for one value of the theta kernel of a flat pair `p = (ν, z)`. |
| `CriticalPair.norm_map_integralAlgebraicPart_le_classBound` | ThetaLift.HeckeValues.AlgebraicPartJetBounds:115 | thm | 24 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | The conjugate of the integral algebraic part is bounded by its integer multiplier and the squared-norm bound with the actual class counts. |
| `CriticalPair.norm_map_integralAlgebraicPart_le` | ThetaLift.HeckeValues.AlgebraicPartJetBounds:140 | thm | 23 | sqrt_weylNormSq_schurJet_le_of_isVacuumCombination | For a flat pair, `‖σ (integralAlgebraicPart hp.2 TameChar.one)‖ ≤ exp (D.x ^ 34)`. |

