## grh-snapshot：jet の評価・上界・下界・主不等式の縮約グラフ

X → Y は「X の証明（か定義）から、ほかの節点を通らずに Y に届く」。間の宣言は飛ばした。

| から | へ | 全部 | 存在を除く | 定義の中の定理を除く |
|---|---:|---:|---:|---:|
| A(a) | ① | ○ | ○ | ○ |
| 下界 C | ① | ○ | ○ | ○ |
| 主不等式（上界の組み立てを含む） | A(a) | ○ | ○ | ○ |
| 主不等式（上界の組み立てを含む） | A(b) | ○ | ○ | ○ |
| 主不等式（上界の組み立てを含む） | B | ○ | ○ | ○ |
| 主不等式（上界の組み立てを含む） | 下界 C | ○ | ○ | ○ |

（「全部」は共有の補助の証明 `_proof_N` だけを通る辺も除いた見方。ほかの二つは depgraph の view の定義どおり。）

### 見方：全部

```mermaid
flowchart TD
  n0["①<br/>CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"]
  n1["③<br/>CyclotomicTower.Parameters.norm_schurJet_jetSeries_le_of_charges"]
  n2["A(a)<br/>span_setOf_normSqAt_projectedPoincare_le_eq_top"]
  n3["A(b)<br/>ProductFormula.coordinateMinorNorm_le_of_colengthNorm"]
  n4["B<br/>MatrixAlgebra.exists_few_translates_finrank_map_ge"]
  n5["下界 C<br/>mul_totalRemainder_le_of_short_target_family"]
  n6["主不等式（上界の組み立てを含む）<br/>star_inequality"]
  n5 --> n0
  n2 --> n0
  n6 --> n4
  n6 --> n5
  n6 --> n2
  n6 --> n3
```

### 見方：存在を除く

```mermaid
flowchart TD
  n0["①<br/>CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"]
  n1["③<br/>CyclotomicTower.Parameters.norm_schurJet_jetSeries_le_of_charges"]
  n2["A(a)<br/>span_setOf_normSqAt_projectedPoincare_le_eq_top"]
  n3["A(b)<br/>ProductFormula.coordinateMinorNorm_le_of_colengthNorm"]
  n4["B<br/>MatrixAlgebra.exists_few_translates_finrank_map_ge"]
  n5["下界 C<br/>mul_totalRemainder_le_of_short_target_family"]
  n6["主不等式（上界の組み立てを含む）<br/>star_inequality"]
  n5 --> n0
  n2 --> n0
  n6 --> n4
  n6 --> n5
  n6 --> n2
  n6 --> n3
```

### 見方：定義の中の定理を除く

```mermaid
flowchart TD
  n0["①<br/>CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"]
  n1["③<br/>CyclotomicTower.Parameters.norm_schurJet_jetSeries_le_of_charges"]
  n2["A(a)<br/>span_setOf_normSqAt_projectedPoincare_le_eq_top"]
  n3["A(b)<br/>ProductFormula.coordinateMinorNorm_le_of_colengthNorm"]
  n4["B<br/>MatrixAlgebra.exists_few_translates_finrank_map_ge"]
  n5["下界 C<br/>mul_totalRemainder_le_of_short_target_family"]
  n6["主不等式（上界の組み立てを含む）<br/>star_inequality"]
  n5 --> n0
  n2 --> n0
  n6 --> n4
  n6 --> n5
  n6 --> n2
  n6 --> n3
```

