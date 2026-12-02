## grh-snapshot：下界 C から ④（鋭さ）へ

根（上界の不等式）：`integral_forms_long_of_targetIndexNorm_le`。目標（箱）：`sharpnessVacuumScale_spec`（JetEstimates.Sharpness.AdmissibleData:342）。

根の閉包（New の中の辺、目標は箱）：New の宣言 5920。そのうち**橋**（根から目標への道の上）3（行数 381）。目標に届く根：`integral_forms_long_of_targetIndexNorm_le`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["LowerBound"]
    b0[["integral_forms_long_of_targetIndexNorm_le"]]
  end
  subgraph s1["LowerBound.HeckeValues"]
    b1["mainPairTestCoefficient_spec"]
    b2["norm_padic_normalizedMainPairReciprocal_le"]
  end
  subgraph tg["目標"]
    b3(["sharpnessVacuumScale_spec"])
  end
  b0 --> b2
  b1 --> b3
  b2 --> b1
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `LowerBound.RegularFamily` | 12 | 3576 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.AuxiliaryFormSpanning` | 7 | 2505 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ComparisonOperators` | 7 | 2072 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.AuxiliaryForms` | 4 | 1489 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ChainDeterminants` | 4 | 1448 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ChainVolumeReciprocal` | 7 | 1301 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.HeckeValues` | 30 | 1285 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.PairLifts` | 17 | 904 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.SingleLiftVolumeReciprocal` | 6 | 807 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.LowerRow` | 6 | 630 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.TheoremC` | 6 | 516 | integral_forms_long_of_targetIndexNorm_le |
| `AutomorphicForm.FormSpaces` | 7 | 312 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.CarrierForms` | 1 | 291 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.Fields` | 38 | 272 | integral_forms_long_of_targetIndexNorm_le |
| `AutomorphicForm.Spaces` | 1 | 266 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.SingleLifts` | 1 | 257 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.Chain` | 4 | 238 | integral_forms_long_of_targetIndexNorm_le |
| `AutomorphicForm.Levels` | 7 | 237 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.TargetParameter` | 1 | 195 | integral_forms_long_of_targetIndexNorm_le |
| `JetEstimates.Sharpness` | 4 | 191 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaFunction.IntegralVacuum` | 1 | 164 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaFunction.SpaceTheta` | 2 | 158 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ComparisonGeometry` | 10 | 116 | integral_forms_long_of_targetIndexNorm_le |
| `Setting.Magnitudes` | 9 | 102 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaFunction.JetScale` | 1 | 93 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.LValues` | 3 | 85 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.Indices` | 5 | 83 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.GridNodes` | 1 | 82 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.Twist` | 1 | 69 | integral_forms_long_of_targetIndexNorm_le |
| `Setting.AdmissibleData` | 21 | 68 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.Size` | 2 | 68 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.Weights` | 2 | 68 | integral_forms_long_of_targetIndexNorm_le |
| `ProductFormula.ProductFormula` | 2 | 46 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.DescentPair` | 10 | 42 | integral_forms_long_of_targetIndexNorm_le |
| `ProductFormula.TwistedLattice` | 9 | 26 | integral_forms_long_of_targetIndexNorm_le |
| `Setting.FieldsAndPlaces` | 1 | 23 | integral_forms_long_of_targetIndexNorm_le |
| `Setting.FieldTower` | 7 | 9 | integral_forms_long_of_targetIndexNorm_le |
| `ProductFormula.CoordinateMinors` | 1 | 6 | integral_forms_long_of_targetIndexNorm_le |
| `ProductFormula.PrimePadicIso` | 6 | 6 | integral_forms_long_of_targetIndexNorm_le |
| `ProductFormula.RationalProductFormula` | 1 | 6 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.General` | 2 | 3 | integral_forms_long_of_targetIndexNorm_le |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `norm_padic_normalizedMainPairReciprocal_le` | LowerBound.HeckeValues.MainPairReciprocal:120 | thm | 76 | sharpnessVacuumScale_spec | Use the test forms at `ι` and its conjugate, at the same twist, to bound the normalized reciprocal at `ι`. |
| `mainPairTestCoefficient_spec` | LowerBound.HeckeValues.TestFormPairings:755 | thm | 148 | sharpnessVacuumScale_spec | If `y` is a nonzero point of the integral vacuum, the test coefficient is nonzero, has the stated bound at infinity, and bounds a test-form pairing at each prime and twist of coprime modulus. |
| `integral_forms_long_of_targetIndexNorm_le` | LowerBound.TheoremC:104 | thm | 157 | sharpnessVacuumScale_spec | Theorem C. |

