## grh-snapshot：上界での大きさの側（①）と整除性の側（③）

大きさの側：`ThetaLift.ChainConjugateNormBound.weylNormSq_le_exp`（AutomorphicTheory.ThetaLift.Chains.ConjugateNorm:112）。整除性の側：`localSourceModule_gauge`（UpperBound.Divisibility.LocalDivisibility:103）。それぞれの閉包の New の宣言から、jet の評価の閉包とデータの設定を除いて比べた。

|  | 宣言の数 |
|---|---:|
| 大きさの側 | 1 |
| 整除性の側 | 622 |
| 共有する道具 | 0 |
| 大きさの側だけ | 1 |
| 整除性の側だけ | 622 |

### 共有する道具

モジュール：

定義：

定理（8 行以上）：

### 片方だけ

大きさの側だけのモジュール：`AutomorphicTheory.ThetaLift.Chains.ConjugateNorm`（1）

整除性の側だけのモジュール：`Setting.Data`（77）、`Setting.Sizes.Magnitudes`（76）、`NumberTheory.Marked.MarkedPlaces`（43）、`ThetaLift.UpperRow.ColumnLiftData`（36）、`NumberTheory.Levels.LevelM.ChosenPlaces`（34）、`NumberTheory.PrimeSums.PrimeLossBounds`（29）、`ThetaLift.UpperRow.LiftLawsModuloN`（25）、`YoungDiagram.Weights.WeightParameters`（24）、`ThetaLift.UpperRow.HeckeTransfer`（23）、`AutomorphicForm.SourceForms.RamificationProjection`（20）、`YoungDiagram.Weights.WeightColumns`（19）、`UpperBound.Divisibility.NeighborLiftValuation`（17）

### 合流点と、根がどちらの側を使うか

合流点（両方の側に依存する New の宣言のうち極小のもの）：`star_inequality`（MainInequality.MainInequality:106）

| 根 | 宣言 | 大きさの側を使う | 整除性の側を使う |
|---|---:|---:|---:|
| A(a) | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | ○ | — |
| A(b) | `ProductFormula.coordinateMinorNorm_le_of_colengthNorm` | — | — |
| B | `MatrixAlgebra.exists_few_translates_finrank_map_ge` | — | — |

```mermaid
flowchart TD
  s0["A(a) 短い形式が張る<br/>span_setOf_normSqAt_projectedPoincare_le_eq_top"]
  s1["A(b) 整数性と指数<br/>ProductFormula.coordinateMinorNorm_le_of_colengthNorm"]
  s2["正規化の因子 c_B の大きさ<br/>sum_gain_mul_log_sub_sum_gainExponent_mul_log_le"]
  s3["シーソー：下の鎖 = 合成持ち上げ<br/>exists_lowerChain_poincare_eq"]
  s4["合成持ち上げの大きさ<br/>ThetaLift.ChainConjugateNormBound.weylNormSq_le_exp"]
  s5["合成持ち上げの整除性<br/>localSourceModule_gauge"]
  s6["鎖を核の積の和に展開<br/>ThetaLift.IsJointlyInvariant.sum_chain_eq_sum_kernelProduct"]
  s7["鎖のデータを平行移動の和に<br/>IsChainDatum.gluedTensor_eq_sum_translates"]
  s10["持ち上げ一本の大きさ<br/>CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"]
  s9["衝突の勘定<br/>IsWeakChainDatum.gaugeLe_chain_collisionSum"]
  s10["①<br/>CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"]
  s11["③′ 持ち上げ一本<br/>CyclotomicTower.Parameters.mem_raises_predictedDivisibility_factorialLoss"]
  s12["ヤング図形<br/>columnCount"]
  s0 --> s10
  s0 --> s12
  s0 --> s4
  s0 --> s6
  s0 --> s7
  s2 --> s12
  s3 --> s12
  s5 --> s12
  s5 --> s6
  s5 --> s7
  s5 --> s9
  s7 --> s12
  s9 --> s11
  s9 --> s12
  s9 --> s6
```

図：主な宣言だけを残し、間を飛ばした依存（X → Y は、X からほかの節点を通らずに Y に届くこと）。

