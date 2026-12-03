## grh-snapshot：下界 C から ②（大きさ＝L 値）へ

根（上界の不等式）：`mul_totalRemainder_le_of_short_target_family`。目標（箱）：`CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq`（ThetaLift.PairLifts.PairLiftConjugateNorm:329）。

根の閉包（New の中の辺、目標は箱）：New の宣言 1876。そのうち**橋**（根から目標への道の上）5（行数 247）。目標に届く根：`mul_totalRemainder_le_of_short_target_family`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["LowerBound"]
    b1["exists_normalizedChainVolume_at_goodTwists"]
    b3["norm_map_chainVolumeReciprocalAtVacuumPoint_one_le"]
  end
  subgraph s1["LowerBound.HeckeValues"]
    b4["norm_map_untwistedNormMultiplier_le"]
  end
  subgraph s2["MainInequality.Application"]
    b2[["mul_totalRemainder_le_of_short_target_family"]]
  end
  subgraph tg["目標"]
    b0(["CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq"])
  end
  b1 --> b3
  b2 --> b1
  b3 --> b4
  b4 --> b0
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `LowerBound.ChainVolumeBounds` | 9 | 990 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.TheoremC` | 3 | 900 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.RegularFamily` | 7 | 737 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.ComparisonOperators` | 9 | 686 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.ChainDeterminants` | 3 | 652 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.HeckeValues` | 14 | 520 | mul_totalRemainder_le_of_short_target_family |
| `ThetaLift.LowerRow` | 6 | 387 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.AuxiliaryFormSpanning` | 5 | 379 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.SingleLiftVolumeReciprocal` | 3 | 319 | mul_totalRemainder_le_of_short_target_family |
| `ThetaLift.SingleLifts` | 6 | 315 | mul_totalRemainder_le_of_short_target_family |
| `AutomorphicForm.FormSpaces` | 13 | 263 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.CarrierForms` | 2 | 170 | mul_totalRemainder_le_of_short_target_family |
| `YoungDiagram.Grids` | 3 | 164 | mul_totalRemainder_le_of_short_target_family |
| `ThetaLift.PairLifts` | 18 | 153 | mul_totalRemainder_le_of_short_target_family |
| `NumberTheory.Levels` | 12 | 141 | mul_totalRemainder_le_of_short_target_family |
| `NumberTheory.PrimeSums` | 4 | 136 | mul_totalRemainder_le_of_short_target_family |
| `AutomorphicForm.Spaces` | 2 | 110 | mul_totalRemainder_le_of_short_target_family |
| `NumberTheory.Twists` | 28 | 91 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.Chain` | 1 | 87 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.ChainVolumeReciprocal` | 2 | 85 | mul_totalRemainder_le_of_short_target_family |
| `NumberTheory.Sizes` | 1 | 73 | mul_totalRemainder_le_of_short_target_family |
| `Setting.Sizes` | 16 | 69 | mul_totalRemainder_le_of_short_target_family |
| `YoungDiagram.Indices` | 6 | 47 | mul_totalRemainder_le_of_short_target_family |
| `AutomorphicForm.Levels` | 2 | 40 | mul_totalRemainder_le_of_short_target_family |
| `LowerBound.ComparisonGeometry` | 8 | 37 | mul_totalRemainder_le_of_short_target_family |
| `YoungDiagram.Weights` | 2 | 29 | mul_totalRemainder_le_of_short_target_family |
| `Setting.Data` | 22 | 28 | mul_totalRemainder_le_of_short_target_family |
| `MainInequality.Application` | 2 | 2 | mul_totalRemainder_le_of_short_target_family |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `norm_map_chainVolumeReciprocalAtVacuumPoint_one_le` | LowerBound.ChainVolumeBounds:223 | thm | 46 | CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq | At the trivial twist, the archimedean bound is the sum of the bounds for the stage reciprocals. |
| `norm_map_normalizedMainPairReciprocal_one_le` | LowerBound.HeckeValues.MainPairReciprocal:109 | thm | 14 | CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq | The archimedean bound for the reciprocal at the trivial twist. |
| `norm_map_untwistedNormMultiplier_le` | LowerBound.HeckeValues.UntwistedPairNorm:126 | thm | 55 | CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq | The bound at infinity for the multiplier of the untwisted main lift. |
| `exists_normalizedChainVolume_at_goodTwists` | LowerBound.TheoremC:56 | thm | 73 | CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq | The normalized reciprocal is obtained from the same comparison data at every twist. |
| `mul_totalRemainder_le_of_short_target_family` | MainInequality.Application.VolumeProductFormula:42 | thm | 59 | CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq | Apply the short-family lattice bound with the normalized chain reciprocal and the auxiliary forms of Theorem C. |

