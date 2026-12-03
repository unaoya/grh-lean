## grh-snapshot

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。モジュール名は `New.` を省く。）

### ⓪ 準備：正規形（フロベニウス合同）：`CyclotomicTower.Parameters.hasNormalForm_atRoot`（AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm:382）

閉包：New の宣言 1（定理 1、行数の合計 44）、Lib の宣言 1085、New のモジュール 1。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["AutomorphicTheory.ThetaFunction.ThetaProducts"]
    m0[["⓪ NormalForm（1）"]]
  end
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|

### ① 大きさ ≤ s_∞：`CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（AutomorphicTheory.ThetaFunction.JetEstimates.Size.GaloisJetBounds:342）

閉包：New の宣言 1（定理 1、行数の合計 39）、Lib の宣言 3487、New のモジュール 1。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["AutomorphicTheory.ThetaFunction.JetEstimates.Size"]
    m0[["① GaloisJetBounds（1）"]]
  end
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|

### ② 大きさ = s_∞（L 値）：`CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq`（New.ThetaLift.PairLifts.PairLiftConjugateNorm:329）

閉包：New の宣言 150（定理 83、行数の合計 1715）、Lib の宣言 5829、New のモジュール 16。別の評価は使わない。

```mermaid
flowchart TD
  subgraph f0["AutomorphicForm.Levels"]
    m0["TwistLevels（1）"]
  end
  subgraph f1["NumberTheory.Levels.LevelM"]
    m1["ArchimedeanGeneratorNorm（1）"]
    m2["ChosenPlaceFamily（2）"]
    m3["ChosenPlaces（11）"]
    m4["ChosenResidueGroupOrders（3）"]
  end
  subgraph f2["NumberTheory.Twists"]
    m5["CriticalPairs（10）"]
    m6["TameCharacters（13）"]
    m7["TwistConductorPlaces（1）"]
  end
  subgraph f3["Setting"]
    m8["Data（26）"]
  end
  subgraph f4["Setting.Sizes"]
    m9["Magnitudes（1）"]
  end
  subgraph f5["ThetaLift.PairLifts"]
    m10["CharacterLiftNorm（15）"]
    m11["CharacterPairLift（34）"]
    m12["CriticalCharacterPairLift（6）"]
    m13[["② PairLiftConjugateNorm（13）"]]
    m14["PairLiftGaloisEquivariance（1）"]
    m15["PairLiftLocalFactors（12）"]
  end
  m0 --> m4
  m0 --> m7
  m1 --> m8
  m2 --> m3
  m3 --> m9
  m4 --> m2
  m5 --> m3
  m6 --> m8
  m7 --> m3
  m7 --> m6
  m9 --> m8
  m10 --> m0
  m10 --> m5
  m10 --> m15
  m12 --> m11
  m13 --> m1
  m13 --> m10
  m13 --> m14
  m14 --> m12
  m15 --> m11
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `_private.New.ThetaLift.PairLifts.PairLiftConjugateNorm.0.New.Data.CriticalPair.exists_common_log_norm_term` | ThetaLift.PairLifts.PairLiftConjugateNorm:283 | 45 | 149 |  |
| `instNumberFieldE` | Setting.Data:190 | 1 | 8 |  |

### ③ jet の付値 ≥ s_fin：`CyclotomicTower.Parameters.norm_schurJet_jetSeries_le_of_charges`（AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.VacuumJetBounds:195）

閉包：New の宣言 1（定理 1、行数の合計 24）、Lib の宣言 3725、New のモジュール 1。証明の中で使う別の評価：⓪ `CyclotomicTower.Parameters.hasNormalForm_atRoot`。

```mermaid
flowchart TD
  subgraph f0["AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility"]
    m0[["③ VacuumJetBounds（1）"]]
  end
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|

### ③′ 持ち上げ一本の付値 ≥ s_fin：`CyclotomicTower.Parameters.mem_raises_predictedDivisibility_factorialLoss`（AutomorphicTheory.ThetaLift.Kernels.SchurJetGauge:173）

閉包：New の宣言 1（定理 1、行数の合計 21）、Lib の宣言 3974、New のモジュール 1。証明の中で使う別の評価：⓪ `CyclotomicTower.Parameters.hasNormalForm_atRoot`。

```mermaid
flowchart TD
  subgraph f0["AutomorphicTheory.ThetaLift.Kernels"]
    m0[["③′ SchurJetGauge（1）"]]
  end
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|

### ④ 付値 ≤ s_fin（鋭さ）：`sharpnessVacuumScale_spec`（New.JetEstimates.Sharpness.AdmissibleData:344）

閉包：New の宣言 202（定理 148、行数の合計 1372）、Lib の宣言 3851、New のモジュール 10。証明の中で使う別の評価：⓪ `CyclotomicTower.Parameters.hasNormalForm_atRoot`。

```mermaid
flowchart TD
  subgraph f0["JetEstimates.Sharpness"]
    m0[["④ AdmissibleData（21）"]]
    m1["LevelFrame（9）"]
  end
  subgraph f1["NumberTheory.Levels.LevelM"]
    m2["ChosenPlaces（1）"]
  end
  subgraph f2["NumberTheory.PrimeSums"]
    m3["LocalPrimeSums（2）"]
    m4["NearPairs（41）"]
  end
  subgraph f3["Setting"]
    m5["Data（57）"]
  end
  subgraph f4["Setting.Sizes"]
    m6["Field（3）"]
    m7["Magnitudes（64）"]
    m8["ScaleAndTowerBounds（1）"]
    m9["Weights（3）"]
  end
  m0 --> m1
  m0 --> m2
  m0 --> m3
  m0 --> m4
  m1 --> m6
  m2 --> m5
  m3 --> m5
  m4 --> m8
  m4 --> m9
  m6 --> m7
  m7 --> m5
  m8 --> m5
  m9 --> m7
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `sharpnessVacuumScale_spec_of_degreeConditions` | JetEstimates.Sharpness.AdmissibleData:306 | 37 | 186 |  |
| `IsDegreeInWeightInterval.toSharpnessDegreeConditions` | JetEstimates.Sharpness.AdmissibleData:43 | 7 | 105 |  |
| `sharpnessVacuumConjugateBound_le` | JetEstimates.Sharpness.AdmissibleData:269 | 36 | 89 |  |
| `instIsCMFieldE` | Setting.Data:190 | 1 | 10 |  |
| `instNumberFieldE` | Setting.Data:190 | 1 | 8 |  |

