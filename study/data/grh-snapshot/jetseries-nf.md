## grh-snapshot：標準データのテータ級数は正規形を持つ

根 `CyclotomicTower.Parameters.hasNormalForm_jetSeries_atRoot`（AutomorphicTheory.ThetaFunction.JetNormalForm:139）。閉包：New の宣言 1（定理 1、行数の合計 40）、Lib の宣言 3387、New のモジュール：`AutomorphicTheory.ThetaFunction.JetNormalForm`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。箱として扱い中に入らない宣言：`CyclotomicTower.Parameters.hasNormalForm_atRoot`。）

```mermaid
flowchart TD
  subgraph s0["JetNormalForm：準備"]
    d0[["CyclotomicTower.Parameters.hasNormalForm_jetSeries_atRoot"]]
  end
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根、丸は箱。25 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data`・`New.Derivatives.Field` の宣言（合わせて 0 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `CyclotomicTower.Parameters.hasNormalForm_jetSeries_atRoot` | AutomorphicTheory.ThetaFunction.JetNormalForm:139 | thm | 40 | **Normal form at a non-split prime.** Let `V` be a standard hermitian space over the cyclotomic extension `E = P.E s` of `ℚ(√-d)` (`IsStd`: all signs are `+1` and the adelic point is the identity matrix), and let `p` be non-split: the chara |

Lib の入り口：New の宣言が直接使う Lib の宣言 60。フォルダごと：`NumberTheory.CyclotomicTower.Setting`（11）、`AutomorphicTheory.ThetaFunction.CM`（8）、`NumberTheory.NumberFields.General`（8）、`AutomorphicTheory.ThetaFunction.General`（4）、`AutomorphicTheory.ThetaFunction.JetScale`（4）、`AutomorphicTheory.ThetaFunction.ThetaProducts`（4）、`AutomorphicTheory.Weil.Construction`（3）、`AutomorphicTheory.ThetaFunction.SpaceTheta`（3）、`AutomorphicTheory.ThetaFunction.Weil`（2）、`NumberTheory.CyclotomicTower.NumberTheory`（2）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `ThetaFunction.map_rescale` | AutomorphicTheory.ThetaFunction.General.LinearSubstitution:20 | 1 |
| `ThetaFunction.HasNormalForm.rescale` | AutomorphicTheory.ThetaFunction.General.CouplingNormalForm:256 | 1 |
| `UnitaryGroups.Space.jetSeries_mul_eq_rescale` | AutomorphicTheory.ThetaFunction.SpaceTheta.JetLines:182 | 1 |
| `ThetaFunction.CMLattice.scaledFormalSeries_spec` | AutomorphicTheory.ThetaFunction.CM.FormalGroup.FormalParameter:351 | 1 |
| `CyclotomicTower.Parameters.chiK_eq_one_of_dvd` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower:111 | 1 |
| `CyclotomicTower.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` | AutomorphicTheory.ThetaFunction.JetNormalForm:28 | 1 |
| `CyclotomicTower.Parameters.hasNormalForm_atRoot` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm:382 | 1 |
| `CyclotomicTower.Parameters.norm_iota_periodFactor_eq_one` | AutomorphicTheory.ThetaFunction.JetScale.Periods:282 | 1 |
| `CyclotomicTower.Parameters.isIntegralAbove_of_finiteImage_mem` | AutomorphicTheory.ThetaFunction.JetNormalForm:118 | 1 |

