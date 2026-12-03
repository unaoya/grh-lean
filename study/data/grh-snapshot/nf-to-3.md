## grh-snapshot：正規形から ③ jet の付値 ≥ s_fin

評価の頂点 `CyclotomicTower.Parameters.norm_schurJet_jetSeries_le_of_charges`（AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.VacuumJetBounds:195）。閉包（New の部分。正規形の存在定理と定義は箱）：1 宣言。そのうち**正規形の側** 0（箱を含む）、**ほかの入力** 1。正規形の側が直接使うほかの入力（入口）0。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph NF["正規形の側"]
  end
  subgraph OT["ほかの入力（入口のモジュール）"]
  end
```

実線：正規形の側の中の依存（推移的な辺は省いた）。点線：正規形の側の宣言のどれかが、そのモジュールの入口を直接使う（どの宣言がどれを使うかは下の表）。二重枠が評価の頂点、丸が箱（正規形の存在定理と定義）、「性質：」は正規形の存在定理には届かず定義にだけ届く宣言（正規形を仮定にとる補題）。台形の括弧は（入口の数、入口から届く New の宣言の数。正規形の側は除く）。

### 正規形の側の宣言

| 宣言 | 場所 | 役割 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|

### ほかの入力の入口（モジュール順）

| 入口の宣言 | 場所 | 種類 | 届く New の宣言 | 使う正規形の側の宣言 |
|---|---:|---:|---:|---:|

