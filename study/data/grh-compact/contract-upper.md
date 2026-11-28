## grh-compact：jet の評価・上界・下界・主不等式の縮約グラフ

X → Y は「X の証明（か定義）から、ほかの節点を通らずに Y に届く」。間の宣言は飛ばした。

| から | へ | 全部 | 存在を除く | 定義の中の定理を除く |
|---|---:|---:|---:|---:|
| A（a と b） | ① | ○ | ○ | ○ |
| A（a と b） | ③′ | ○ | ○ | ○ |
| 上界の不等式 | A（a と b） | ○ | ○ | ○ |
| 上界の不等式 | B | ○ | ○ | ○ |
| 下界 C | ① | ○ | ○ | ○ |
| 主不等式 | 上界の不等式 | ○ | ○ | ○ |
| 主不等式 | 下界 C | ○ | ○ | ○ |

（「全部」は共有の補助の証明 `_proof_N` だけを通る辺も除いた見方。ほかの二つは depgraph の view の定義どおり。）

### 見方：全部

```mermaid
flowchart TD
  n0["①<br/>norm_jet_le_of_isAdmissibleComb"]
  n1["③′<br/>IsGoodDatum.mem_raises"]
  n2["A（a と b）<br/>short_forms"]
  n3["B<br/>enough_forms"]
  n4["上界の不等式<br/>exists_family_covolumeSq_le"]
  n5["下界 C<br/>integral_forms_long"]
  n6["主不等式<br/>star_inequality"]
  n4 --> n3
  n4 --> n2
  n5 --> n0
  n2 --> n1
  n2 --> n0
  n6 --> n4
  n6 --> n5
```

### 見方：存在を除く

```mermaid
flowchart TD
  n0["①<br/>norm_jet_le_of_isAdmissibleComb"]
  n1["③′<br/>IsGoodDatum.mem_raises"]
  n2["A（a と b）<br/>short_forms"]
  n3["B<br/>enough_forms"]
  n4["上界の不等式<br/>exists_family_covolumeSq_le"]
  n5["下界 C<br/>integral_forms_long"]
  n6["主不等式<br/>star_inequality"]
  n4 --> n3
  n4 --> n2
  n5 --> n0
  n2 --> n1
  n2 --> n0
  n6 --> n4
  n6 --> n5
```

### 見方：定義の中の定理を除く

```mermaid
flowchart TD
  n0["①<br/>norm_jet_le_of_isAdmissibleComb"]
  n1["③′<br/>IsGoodDatum.mem_raises"]
  n2["A（a と b）<br/>short_forms"]
  n3["B<br/>enough_forms"]
  n4["上界の不等式<br/>exists_family_covolumeSq_le"]
  n5["下界 C<br/>integral_forms_long"]
  n6["主不等式<br/>star_inequality"]
  n4 --> n3
  n4 --> n2
  n5 --> n0
  n2 --> n1
  n2 --> n0
  n6 --> n4
  n6 --> n5
```

