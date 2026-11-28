## grh-compact：① の証明の主な宣言と、その依存（縮約）

```mermaid
flowchart TD
  subgraph L1["一段目：根"]
    n0["norm_jet_le_of_isAdmissibleComb<br/>（組み立て）"]
    n1{{"sqrt_weylNormSq_le_of_dual<br/>（組合せ）"}}
  end
  subgraph L2["二段目：二つの部品"]
    n2{{"weylNormSq_schur_le<br/>（組合せ）"}}
    n3{{"pow_le_exp_log_factorial_add<br/>（初等的な不等式）"}}
    n4{{"pairWeil_apply<br/>（代数）"}}
  end
  subgraph L3["三段目：コーシーの評価"]
    n5{{"jet_jetSeries_eq_theta<br/>（解析）"}}
    n6{{"theta_integrated<br/>（解析）"}}
    n7{{"HasGaussianIntegral.integral_exp_eq<br/>（解析）"}}
  end
  subgraph L4["四段目：ガロア共役と真空の大きさ"]
    n8["exists_semilinear_isJetConjugate<br/>（代数）"]
    n9["exists_isJetConjugate_generator<br/>（代数）"]
    n10{{"semilinear_intertwines_weil<br/>（代数）"}}
    n11["norm_intVacuum_le<br/>（代数）"]
  end
  n0 --> n1
  n0 --> n2
  n0 --> n3
  n0 --> n7
  n0 --> n8
  n0 --> n9
  n11 --> n7
  n11 --> n9
  n8 --> n10
  n8 --> n11
  n8 --> n7
  n8 --> n9
  n9 --> n7
  classDef k組 fill:#eeeeee,stroke:#888,color:#111
  classDef k代 fill:#f6d6d6,stroke:#888,color:#111
  classDef k解 fill:#d6e4f6,stroke:#888,color:#111
  classDef k合 fill:#dcf0d6,stroke:#888,color:#111
  classDef k初 fill:#f3f0d0,stroke:#888,color:#111
  class n0 k組
  class n1 k合
  class n2 k合
  class n3 k初
  class n4 k代
  class n5 k解
  class n6 k解
  class n7 k解
  class n8 k代
  class n9 k代
  class n10 k代
  class n11 k代
```

図：四角が New、六角形が Lib。色は種類（灰：組み立て、赤：代数、青：解析、緑：組合せ、黄：初等的な不等式）。X → Y は、X から、ほかの節点を通らずに Y に届くこと。jet を積分で書く基本の式（`jet_jetSeries_eq_theta`・`theta_integrated`）への辺は三段目からのものだけを描いた（ほかの節点からの辺：`exists_isJetConjugate_generator`、`exists_semilinear_isJetConjugate`、`norm_jet_le_of_isAdmissibleComb`）。

表：Claude の分類と、閉包に入る Lib の宣言の数（機械の判定）。代数＝ `Lib.Shimura`、解析＝ `Lib.General.Measure`・`Lib.General.Analysis`・`Lib.Weil.Fock`・`Lib.Weil.MixedModel`、組合せ＝ `Lib.GLn.SchurModule`。

| 層 | 宣言 |  | 場所 | Claude の分類 | 代数（Shimura） | 解析 | 組合せ（シューア加群） | 閉包 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 一段目 | `norm_jet_le_of_isAdmissibleComb` | New | Rows.MemberKernels:42 | 組み立て | 98 | 251 | 84 | 2254 |
| 一段目 | `sqrt_weylNormSq_le_of_dual` | Lib | Adelic.CuspForms.ClassReps:75 | 組合せ | 0 | 0 | 76 | 124 |
| 二段目 | `weylNormSq_schur_le` | Lib | Adelic.CuspForms.DeltaForms:43 | 組合せ | 0 | 0 | 83 | 130 |
| 二段目 | `pow_le_exp_log_factorial_add` | Lib | General.LinearAlgebra.HuaIntegral:101 | 初等的な不等式 | 0 | 0 | 0 | 1 |
| 二段目 | `pairWeil_apply` | Lib | Weil.DualPair.PairSplitting:162 | 代数 | 0 | 33 | 0 | 599 |
| 三段目 | `jet_jetSeries_eq_theta` | Lib | Weil.Construction.DataProduct:36 | 解析 | 0 | 69 | 0 | 735 |
| 三段目 | `theta_integrated` | Lib | Weil.Fock.RealData:18 | 解析 | 0 | 57 | 0 | 715 |
| 三段目 | `HasGaussianIntegral.integral_exp_eq` | Lib | General.LinearAlgebra.HuaIntegral:69 | 解析 | 0 | 0 | 0 | 2 |
| 四段目 | `exists_semilinear_isJetConjugate` | New | Curve.ConjugatesOfJets:157 | 代数 | 98 | 249 | 0 | 2097 |
| 四段目 | `exists_isJetConjugate_generator` | New | Curve.ConjugateGenerator:22 | 代数 | 98 | 100 | 0 | 1737 |
| 四段目 | `semilinear_intertwines_weil` | Lib | CM.Reciprocity.SemilinearWeilLaw:32 | 代数 | 0 | 96 | 0 | 744 |
| 四段目 | `norm_intVacuum_le` | New | Curve.IntegralVacuum:74 | 代数 | 98 | 206 | 0 | 1957 |

