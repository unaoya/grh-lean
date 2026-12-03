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

### ④ 付値 ≤ s_fin（鋭さ）：`sharpnessVacuumScale_spec`（New.JetEstimates.Sharpness.AdmissibleData:242）

閉包：New の宣言 179（定理 136、行数の合計 1184）、Lib の宣言 3866、New のモジュール 9。証明の中で使う別の評価：⓪ `CyclotomicTower.Parameters.hasNormalForm_atRoot`。

```mermaid
flowchart TD
  subgraph f0["JetEstimates.Sharpness"]
    m0[["④ AdmissibleData（7）"]]
  end
  subgraph f1["NumberTheory.Levels.LevelM"]
    m1["ChosenPlaces（1）"]
  end
  subgraph f2["NumberTheory.PrimeSums"]
    m2["LocalPrimeSums（2）"]
    m3["NearPairs（41）"]
  end
  subgraph f3["Setting"]
    m4["Data（57）"]
  end
  subgraph f4["Setting.Sizes"]
    m5["Field（3）"]
    m6["Magnitudes（64）"]
    m7["ScaleAndTowerBounds（1）"]
    m8["Weights（3）"]
  end
  m0 --> m1
  m0 --> m2
  m0 --> m3
  m0 --> m5
  m1 --> m4
  m2 --> m4
  m3 --> m7
  m3 --> m8
  m5 --> m6
  m6 --> m4
  m7 --> m4
  m8 --> m6
```

図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。

評価の証明が直接使う New の定理（閉包の大きい順）：

| 定理 | 場所 | 行数 | 閉包（New） | その定理を含む別の評価 |
|---|---:|---:|---:|---:|
| `sharpnessVacuumScale_spec_of_degreeConditions` | JetEstimates.Sharpness.AdmissibleData:180 | 61 | 164 |  |
| `sharpnessDegreeConditions_of_degreeInWeightInterval` | JetEstimates.Sharpness.AdmissibleData:23 | 10 | 101 |  |
| `instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg` | Setting.Sizes.Magnitudes:515 | 7 | 50 |  |
| `hasLogBound_f` | Setting.Sizes.Magnitudes:553 | 6 | 48 |  |
| `instHasLogBoundCastRealTowerDegTowerExpHAddHMulOfNatLogXIteEqBoolTrueHDivLogLogB` | Setting.Sizes.Magnitudes:537 | 15 | 44 |  |
| `instHasLogUpperLogHAddRealMaxOfNatLogBHSubNegHMul` | Setting.Sizes.Magnitudes:373 | 15 | 30 |  |
| `instHasLogBoundCastRealMHMulIteEqBoolTrueOfNatLogB` | Setting.Sizes.Magnitudes:582 | 4 | 24 |  |
| `instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue` | Setting.Sizes.Magnitudes:446 | 4 | 20 |  |
| `instHasLogUpperConstantBoundLogLogB` | Setting.Sizes.Magnitudes:456 | 3 | 18 |  |
| `scale_inequalities` | Setting.Sizes.Magnitudes:82 | 11 | 14 |  |
| `instHasLogLowerInvRealNegOfHasLogUpper` | Setting.Sizes.Magnitudes:319 | 5 | 13 |  |
| `le_of_hasLogBound` | Setting.Sizes.Magnitudes:428 | 3 | 13 |  |
| `instHasLogUpperInvRealNegOfHasLogLower` | Setting.Sizes.Magnitudes:313 | 5 | 13 |  |
| `instHasLogBoundOfNatRealIteEqBoolTrue` | Setting.Sizes.Magnitudes:241 | 3 | 13 |  |
| `instHasLogBoundHDivRealHAddOfInv` | Setting.Sizes.Magnitudes:325 | 2 | 13 |  |
| `instHasLogBoundHPowRealNatHMulCast` | Setting.Sizes.Magnitudes:253 | 9 | 12 |  |
| `hasLogBound_add` | Setting.Sizes.Magnitudes:290 | 22 | 12 |  |
| `hasLogBound_mul` | Setting.Sizes.Magnitudes:275 | 14 | 12 |  |
| `hasLogBound_natCast` | Setting.Sizes.Magnitudes:230 | 10 | 12 |  |
| `instIsCMFieldE` | Setting.Data:190 | 1 | 10 |  |
| `instNeZeroNatM` | Setting.Data:251 | 1 | 10 |  |
| `instNumberFieldE` | Setting.Data:190 | 1 | 8 |  |
| `instHasLogUpperAbsReal` | Setting.Sizes.Magnitudes:366 | 2 | 8 |  |
| `instHasLogBoundCastRealCeilIteEqBoolTrueOfHasLogUpperHAddAbsOfNat` | Setting.Sizes.Magnitudes:337 | 5 | 8 |  |
| `instHasLogBoundOfNatReal` | Setting.Sizes.Magnitudes:245 | 2 | 7 |  |
| `instHasLogBoundExp` | Setting.Sizes.Magnitudes:248 | 2 | 7 |  |
| `instHasLogBoundCastRealHMulNat` | Setting.Sizes.Magnitudes:328 | 2 | 7 |  |
| `le_constantBound` | Setting.Sizes.Magnitudes:61 | 20 | 2 |  |

