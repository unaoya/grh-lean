## grh-snapshot：① の証明（New の部分）

根 `CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（AutomorphicTheory.ThetaFunction.JetEstimates.Size.GaloisJetBounds:342）。閉包：New の宣言 1（定理 1、行数の合計 39）、Lib の宣言 3487、New のモジュール：`AutomorphicTheory.ThetaFunction.JetEstimates.Size.GaloisJetBounds`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["GaloisJetBounds：準備"]
    d0[["CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"]]
  end
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。15 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 0 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` | AutomorphicTheory.ThetaFunction.JetEstimates.Size.GaloisJetBounds:342 | thm | 39 | Size of Schur jets. |

Lib の入り口：New の宣言が直接使う Lib の宣言 48。フォルダごと：`NumberTheory.CyclotomicTower.Setting`（7）、`Representations.SchurModule.General`（6）、`Representations.UnitaryGroups.Adelic`（5）、`NumberTheory.NumberFields.General`（4）、`AutomorphicTheory.ThetaFunction.JetEstimates`（4）、`AutomorphicTheory.Weil.Construction`（3）、`AutomorphicTheory.Weil.DualPair`（3）、`AutomorphicTheory.ThetaLift.Weil`（3）、`AutomorphicTheory.ThetaFunction.Weil`（2）、`NumberTheory.NumberFields.Adelic`（2）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `SchurModule.sqrt_weylNormSq_le_of_dual` | Representations.SchurModule.General.LinearAlgebra.SchurModule.GramMatrix:642 | 1 |
| `ThetaLift.dotProduct_schurJet_mulVec` | AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs:228 | 1 |
| `CyclotomicTower.Parameters.norm_jet_le_of_isVacuumCombination` | AutomorphicTheory.ThetaFunction.JetEstimates.Size.GaloisJetBounds:198 | 1 |
| `CyclotomicTower.Parameters.hasConjugateGrowth_schurCoeffPoly` | AutomorphicTheory.ThetaFunction.JetEstimates.Size.GaloisJetBounds:302 | 1 |

