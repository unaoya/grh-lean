## grh-snapshot：下界 C から ④（鋭さ）へ

根（上界の不等式）：`integral_forms_long_of_targetIndexNorm_le`。目標（箱）：`sharpnessVacuumScale_spec`（JetEstimates.Sharpness.AdmissibleData:344）。

根の閉包（New の中の辺、目標は箱）：New の宣言 2489。そのうち**橋**（根から目標への道の上）3（行数 387）。目標に届く根：`integral_forms_long_of_targetIndexNorm_le`。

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
| `LowerBound.AuxiliaryFormSpanning` | 7 | 1183 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ComparisonOperators` | 7 | 1026 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.RegularFamily` | 12 | 743 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ChainDeterminants` | 4 | 726 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.AuxiliaryForms` | 4 | 725 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.HeckeValues` | 30 | 664 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ChainVolumeReciprocal` | 7 | 632 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.SingleLiftVolumeReciprocal` | 6 | 469 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.LowerRow` | 6 | 406 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.PairLifts` | 17 | 321 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.TheoremC` | 6 | 303 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.CarrierForms` | 1 | 170 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.Grids` | 2 | 161 | integral_forms_long_of_targetIndexNorm_le |
| `AutomorphicForm.FormSpaces` | 7 | 152 | integral_forms_long_of_targetIndexNorm_le |
| `ThetaLift.SingleLifts` | 1 | 135 | integral_forms_long_of_targetIndexNorm_le |
| `AutomorphicForm.Levels` | 7 | 122 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.Levels` | 11 | 116 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.Chain` | 4 | 110 | integral_forms_long_of_targetIndexNorm_le |
| `AutomorphicForm.Spaces` | 1 | 109 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.Twists` | 29 | 95 | integral_forms_long_of_targetIndexNorm_le |
| `Setting.Sizes` | 10 | 62 | integral_forms_long_of_targetIndexNorm_le |
| `LowerBound.ComparisonGeometry` | 10 | 53 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.Indices` | 5 | 45 | integral_forms_long_of_targetIndexNorm_le |
| `YoungDiagram.Weights` | 2 | 29 | integral_forms_long_of_targetIndexNorm_le |
| `Setting.Data` | 21 | 27 | integral_forms_long_of_targetIndexNorm_le |
| `JetEstimates.Sharpness` | 4 | 26 | integral_forms_long_of_targetIndexNorm_le |
| `NumberTheory.PrimeSums` | 2 | 25 | integral_forms_long_of_targetIndexNorm_le |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `norm_padic_normalizedMainPairReciprocal_le` | LowerBound.HeckeValues.MainPairReciprocal:128 | thm | 76 | sharpnessVacuumScale_spec | Use the test forms at `ι` and its conjugate, at the same twist, to bound the normalized reciprocal at `ι`. |
| `mainPairTestCoefficient_spec` | LowerBound.HeckeValues.TestFormPairings:780 | thm | 152 | sharpnessVacuumScale_spec | If `y` is a nonzero point of the integral vacuum, the test coefficient is nonzero, has the stated bound at infinity, and bounds a test-form pairing at each prime and twist of coprime modulus. |
| `integral_forms_long_of_targetIndexNorm_le` | LowerBound.TheoremC:110 | thm | 159 | sharpnessVacuumScale_spec | Theorem C. |

