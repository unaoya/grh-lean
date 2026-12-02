## grh-snapshot：下界 C から ④（鋭さ）へ

根（上界の不等式）：`integral_forms_long_of_signedIndexAtLe`。目標（箱）：`sharpnessVacuumScale_spec`（JetEstimates.Sharpness.BoundAttained:193）。

根の閉包（New の中の辺、目標は箱）：New の宣言 5764。そのうち**橋**（根から目標への道の上）5（行数 428）。目標に届く根：`integral_forms_long_of_signedIndexAtLe`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["LowerBound"]
    b3["heightLe_liftDeterminant_ratio"]
    b4[["integral_forms_long_of_signedIndexAtLe"]]
  end
  subgraph s1["LowerBound.HeckeValues"]
    b0["exists_isTestForm_le_norm_inner_normalizedPairLift"]
    b1["heightLe_inv_heckeValueProd_div"]
    b2["heightLe_inv_ratio"]
  end
  subgraph tg["目標"]
    b5(["sharpnessVacuumScale_spec"])
  end
  b0 --> b5
  b1 --> b2
  b2 --> b0
  b3 --> b1
  b4 --> b3
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `LowerBound.RegularFamily` | 2 | 3512 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.AuxiliaryFormSpanning` | 8 | 2502 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.ComparisonOperators` | 11 | 2044 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.AuxiliaryForms` | 3 | 1479 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.ChainDeterminantHeight` | 2 | 1453 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.ChainDeterminants` | 2 | 1279 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.HeckeValues` | 21 | 1253 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.LiftDeterminantHeight` | 2 | 653 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.HeckeValues` | 17 | 633 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.TargetLattice` | 2 | 625 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.Chain` | 1 | 574 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.TwistRatios` | 1 | 568 | integral_forms_long_of_signedIndexAtLe |
| `GoodTwists.Statement` | 7 | 555 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.PairLifts` | 4 | 467 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.GoodLifts` | 1 | 455 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.GoodFormMultiplicities` | 1 | 411 | integral_forms_long_of_signedIndexAtLe |
| `GoodTwists.LocalExponents` | 11 | 353 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.Forms` | 6 | 312 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.CarrierForms` | 1 | 291 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.Fields` | 39 | 273 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.Spaces` | 2 | 269 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.RowLiftData` | 1 | 255 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.Levels` | 6 | 236 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.TargetParameter` | 2 | 198 | integral_forms_long_of_signedIndexAtLe |
| `JetEstimates.Sharpness` | 4 | 190 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.RowChain` | 2 | 176 | integral_forms_long_of_signedIndexAtLe |
| `ThetaFunction.Vacuum` | 4 | 167 | integral_forms_long_of_signedIndexAtLe |
| `AutomorphicForm.ChosenLevelPlaces` | 1 | 130 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.Size` | 3 | 127 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.ComparisonGeometry` | 10 | 116 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.LiftIndicesAndLabels` | 10 | 108 | integral_forms_long_of_signedIndexAtLe |
| `Setting.Magnitudes` | 9 | 102 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.LValues` | 4 | 85 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.GridNodes` | 1 | 82 | integral_forms_long_of_signedIndexAtLe |
| `Setting.AdmissibleData` | 24 | 73 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.Twist` | 1 | 69 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.WeightColumns` | 1 | 66 | integral_forms_long_of_signedIndexAtLe |
| `LowerBound.Chain` | 2 | 66 | integral_forms_long_of_signedIndexAtLe |
| `NumberTheory.PrimeSums` | 2 | 62 | integral_forms_long_of_signedIndexAtLe |
| `YoungDiagram.WeightParameters` | 1 | 58 | integral_forms_long_of_signedIndexAtLe |
| `Lattice.TwistedLattice` | 4 | 47 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.Descent` | 1 | 42 | integral_forms_long_of_signedIndexAtLe |
| `Setting.FieldsAndPlaces` | 1 | 23 | integral_forms_long_of_signedIndexAtLe |
| `ThetaLift.AuxiliaryPair` | 9 | 16 | integral_forms_long_of_signedIndexAtLe |
| `Lattice.TwistedLatticeIndex` | 2 | 15 | integral_forms_long_of_signedIndexAtLe |
| `Setting.FieldTower` | 8 | 10 | integral_forms_long_of_signedIndexAtLe |
| `Lattice.Heights` | 10 | 10 | integral_forms_long_of_signedIndexAtLe |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `heightLe_inv_ratio` | LowerBound.HeckeValues.InverseRatioHeight:77 | thm | 125 | sharpnessVacuumScale_spec | Let `θ ι` be `m`-fold twists (characters of weight zero whose first `m` powers are ramified at every place of the modulus), one for each prime `p` and isomorphism `ι : ℂ ≃ ℚ̄_p`. |
| `heightLe_inv_heckeValueProd_div` | LowerBound.HeckeValues.InverseRatioHeight:203 | thm | 39 | sharpnessVacuumScale_spec | Let `θ ι` be `m`-fold twists, one for each prime `p` and isomorphism `ι : ℂ ≃ ℚ̄_p`. |
| `exists_isTestForm_le_norm_inner_normalizedPairLift` | LowerBound.HeckeValues.TestFormPairings:704 | thm | 164 | sharpnessVacuumScale_spec | A form with small pairing. |
| `heightLe_liftDeterminant_ratio` | LowerBound.LiftDeterminantHeight:79 | thm | 48 | sharpnessVacuumScale_spec | The cost of one lift: for a family of twists `ξ_ι = θ ι` as in `IsRegularFamily`, the ratio `Z_j (1) / Z_j (ξ_ι ^ j)` has height at most `d (liftDeterminantRatioLogError - k directionAmount)`. |
| `integral_forms_long_of_signedIndexAtLe` | LowerBound.TheoremC:52 | thm | 52 | sharpnessVacuumScale_spec | Theorem C with a signed local index. |

