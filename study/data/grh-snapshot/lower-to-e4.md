## grh-snapshot：下界 C から ④（鋭さ）へ

根（上界の不等式）：`mul_totalRemainder_le_of_short_target_family`。目標（箱）：`sharpnessVacuumScale_spec`（JetEstimates.Sharpness.AdmissibleData:242）。

根の閉包（New の中の辺、目標は箱）：New の宣言 1847。そのうち**橋**（根から目標への道の上）7（行数 466）。目標に届く根：`mul_totalRemainder_le_of_short_target_family`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["LowerBound"]
    b0["chainVolumeReciprocalAtVacuumPoint_one_ne_zero"]
    b1["exists_normalizedChainVolume_at_goodTwists"]
    b4["norm_map_chainVolumeReciprocalAtVacuumPoint_one_le"]
    b5["norm_padic_chainVolumeReciprocalAtVacuumPoint_le"]
  end
  subgraph s1["LowerBound.HeckeValues"]
    b2["mainPairTestCoefficient_spec"]
    b6["norm_padic_normalizedMainPairReciprocal_le"]
  end
  subgraph s2["MainInequality.Application"]
    b3[["mul_totalRemainder_le_of_short_target_family"]]
  end
  subgraph tg["目標"]
    b7(["sharpnessVacuumScale_spec"])
  end
  b0 --> b2
  b1 --> b0
  b1 --> b4
  b1 --> b5
  b2 --> b7
  b3 --> b1
  b4 --> b2
  b5 --> b6
  b6 --> b2
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `LowerBound.TheoremC` | 3 | 900 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.ChainVolumeBounds` | 8 | 846 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.RegularFamily` | 12 | 741 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.ComparisonOperators` | 9 | 686 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.ChainDeterminants` | 3 | 652 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.HeckeValues` | 31 | 489 | mul_totalRemainder_le_of_short_target_family |
| `ThetaLift.LowerRow` | 6 | 387 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.AuxiliaryFormSpanning` | 5 | 379 | mul_totalRemainder_le_of_short_target_family |
| `ThetaLift.PairLifts` | 17 | 319 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.SingleLiftVolumeReciprocal` | 3 | 319 | mul_totalRemainder_le_of_short_target_family |
| `ThetaLift.SingleLifts` | 6 | 315 | mul_totalRemainder_le_of_short_target_family |
| `AutomorphicForm.FormSpaces` | 13 | 263 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.CarrierForms` | 2 | 170 | mul_totalRemainder_le_of_short_target_family |
| `YoungDiagram.Grids` | 3 | 164 | mul_totalRemainder_le_of_short_target_family |
| `NumberTheory.Twists` | 33 | 160 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.Chain` | 4 | 152 | mul_totalRemainder_le_of_short_target_family |
| `NumberTheory.PrimeSums` | 5 | 137 | mul_totalRemainder_le_of_short_target_family |
| `AutomorphicForm.Levels` | 7 | 122 | mul_totalRemainder_le_of_short_target_family |
| `NumberTheory.Levels` | 11 | 116 | mul_totalRemainder_le_of_short_target_family |
| `AutomorphicForm.Spaces` | 2 | 110 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.ChainVolumeReciprocal` | 2 | 85 | mul_totalRemainder_le_of_short_target_family |
| `Setting.Sizes` | 10 | 62 | mul_totalRemainder_le_of_short_target_family |
| `YoungDiagram.Indices` | 7 | 47 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.ComparisonGeometry` | 8 | 37 | mul_totalRemainder_le_of_short_target_family |
| `YoungDiagram.Weights` | 2 | 29 | mul_totalRemainder_le_of_short_target_family |
| `Setting.Data` | 22 | 27 | mul_totalRemainder_le_of_short_target_family |
| `MainInequality.Application` | 2 | 2 | mul_totalRemainder_le_of_short_target_family |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `chainVolumeReciprocalAtVacuumPoint_one_ne_zero` | LowerBound.ChainVolumeBounds:197 | thm | 25 | sharpnessVacuumScale_spec | A nonzero vacuum value ensures the reciprocal at the trivial twist is nonzero. |
| `norm_map_chainVolumeReciprocalAtVacuumPoint_one_le` | LowerBound.ChainVolumeBounds:223 | thm | 46 | sharpnessVacuumScale_spec | At the trivial twist, the archimedean bound is the sum of the bounds for the stage reciprocals. |
| `norm_padic_chainVolumeReciprocalAtVacuumPoint_le` | LowerBound.ChainVolumeBounds:270 | thm | 78 | sharpnessVacuumScale_spec | Evaluate the reciprocal at the good twist of coprime modulus supplied at the finite place. |
| `norm_padic_normalizedMainPairReciprocal_le` | LowerBound.HeckeValues.MainPairReciprocal:124 | thm | 33 | sharpnessVacuumScale_spec | Use the test forms at `ι` and its conjugate, at the same twist, to bound the normalized reciprocal at `ι`. |
| `mainPairTestCoefficient_spec` | LowerBound.HeckeValues.TestFormPairings:780 | thm | 152 | sharpnessVacuumScale_spec | If `y` is a nonzero point of the integral vacuum, the test coefficient is nonzero, has the stated bound at infinity, and bounds a test-form pairing at each prime and twist of coprime modulus. |
| `exists_normalizedChainVolume_at_goodTwists` | LowerBound.TheoremC:56 | thm | 73 | sharpnessVacuumScale_spec | The normalized reciprocal is obtained from the same comparison data at every twist. |
| `mul_totalRemainder_le_of_short_target_family` | MainInequality.Application.VolumeProductFormula:42 | thm | 59 | sharpnessVacuumScale_spec | Apply the short-family lattice bound with the normalized chain reciprocal and the auxiliary forms of Theorem C. |

