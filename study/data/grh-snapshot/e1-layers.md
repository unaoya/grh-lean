## grh-snapshot：① の証明の主な宣言と、その依存（縮約）

```mermaid
flowchart TD
  subgraph L1["一段目：根"]
    n0["sqrt_weylNormSq_schurJet_le_of_isVacuumCombination<br/>（組み立て）"]
    n1{{"sqrt_weylNormSq_le_of_dual<br/>（組合せ）"}}
  end
  subgraph L2["二段目：二つの部品"]
    n2["hasConjugateGrowth_schurCoeffPoly<br/>（組合せ）"]
    n3{{"weylNormSq_schur_le<br/>（組合せ）"}}
    n4["sqrt_prod_pow_le_exp<br/>（初等的な不等式）"]
    n5["norm_jet_le_of_isVacuumCombination<br/>（組み立て）"]
    n6{{"pairWeil_apply<br/>（代数）"}}
    n7{{"exists_isOfFinOrder_finHeisenbergOp_eq_smul_rho<br/>（代数）"}}
  end
  subgraph L3["三段目：コーシーの評価"]
    n8["norm_jet_translate_le<br/>（解析）"]
    n9["map_jet_eq_integral<br/>（解析）"]
    n10{{"jet_jetSeries_eq_theta<br/>（解析）"}}
    n11{{"theta_integrated<br/>（解析）"}}
    n12["norm_integral_normalizedVolume_le<br/>（解析）"]
  end
  subgraph L4["四段目：ガロア共役と真空の大きさ"]
    n13["exists_isJetConjugation<br/>（代数）"]
    n14["exists_isJetConjugate_translates<br/>（代数）"]
    n15{{"ScalesTranslations.map_omega<br/>（代数）"}}
    n16["IsJetConjugation.norm_map_intVacuum_le<br/>（代数）"]
    n17["norm_gal_intVacuum_le<br/>（代数）"]
    n18["norm_omega_vac_le<br/>（解析）"]
  end
  n0 --> n1
  n0 --> n2
  n0 --> n5
  n13 --> n14
  n16 --> n15
  n16 --> n17
  n16 --> n18
  n2 --> n3
  n2 --> n4
  n5 --> n6
  n5 --> n7
  n5 --> n8
  n8 --> n10
  n8 --> n11
  n8 --> n12
  n8 --> n13
  n8 --> n16
  n8 --> n9
  n9 --> n10
  n9 --> n11
  classDef k組 fill:#eeeeee,stroke:#888,color:#111
  classDef k代 fill:#f6d6d6,stroke:#888,color:#111
  classDef k解 fill:#d6e4f6,stroke:#888,color:#111
  classDef k合 fill:#dcf0d6,stroke:#888,color:#111
  classDef k初 fill:#f3f0d0,stroke:#888,color:#111
  class n0 k組
  class n1 k合
  class n2 k合
  class n3 k合
  class n4 k初
  class n5 k組
  class n6 k代
  class n7 k代
  class n8 k解
  class n9 k解
  class n10 k解
  class n11 k解
  class n12 k解
  class n13 k代
  class n14 k代
  class n15 k代
  class n16 k代
  class n17 k代
  class n18 k解
```

図：四角が New、六角形が Lib。色は種類（灰：組み立て、赤：代数、青：解析、緑：組合せ、黄：初等的な不等式）。X → Y は、X から、ほかの節点を通らずに Y に届くこと。jet を積分で書く基本の式（`jet_jetSeries_eq_theta`・`theta_integrated`）への辺は三段目からのものだけを描いた（ほかの節点からの辺：`IsJetConjugation.norm_map_intVacuum_le`、`exists_isJetConjugate_translates`、`exists_isJetConjugation`、`norm_gal_intVacuum_le`、`norm_jet_le_of_isVacuumCombination`、`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`）。

表：Claude の分類と、閉包に入る Lib の宣言の数（機械の判定）。代数＝ `Lib.Shimura`、解析＝ `Lib.General.Measure`・`Lib.General.Analysis`・`Lib.Weil.Fock`・`Lib.Weil.MixedModel`、組合せ＝ `Lib.GLn.SchurModule`。

| 層 | 宣言 |  | 場所 | Claude の分類 | 代数（Shimura） | 解析 | 組合せ（シューア加群） | 閉包 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 一段目 | `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` | New | UpperBound.Kernels.JetConjugatesAndBounds:865 | 組み立て | 123 | 358 | 162 | 3269 |
| 一段目 | `sqrt_weylNormSq_le_of_dual` | Lib | General.LinearAlgebra.MatrixNormBounds:124 | 組合せ | 0 | 0 | 123 | 132 |
| 二段目 | `hasConjugateGrowth_schurCoeffPoly` | New | UpperBound.Kernels.JetConjugatesAndBounds:829 | 組合せ | 0 | 1 | 151 | 245 |
| 二段目 | `weylNormSq_schur_le` | Lib | GLn.SchurModule.SchurNorm:204 | 組合せ | 0 | 0 | 149 | 163 |
| 二段目 | `sqrt_prod_pow_le_exp` | New | UpperBound.Kernels.JetConjugatesAndBounds:788 | 初等的な不等式 | 0 | 1 | 0 | 2 |
| 二段目 | `norm_jet_le_of_isVacuumCombination` | New | UpperBound.Kernels.JetConjugatesAndBounds:730 | 組み立て | 123 | 357 | 98 | 3191 |
| 二段目 | `pairWeil_apply` | Lib | Weil.DualPair.WeilAction:243 | 代数 | 0 | 61 | 91 | 884 |
| 二段目 | `exists_isOfFinOrder_finHeisenbergOp_eq_smul_rho` | Lib | Weil.Construction.VacuumProjections:129 | 代数 | 0 | 61 | 91 | 868 |
| 三段目 | `norm_jet_translate_le` | New | UpperBound.Kernels.JetConjugatesAndBounds:617 | 解析 | 123 | 356 | 98 | 3167 |
| 三段目 | `map_jet_eq_integral` | New | UpperBound.Kernels.JetConjugatesAndBounds:587 | 解析 | 90 | 132 | 95 | 2350 |
| 三段目 | `jet_jetSeries_eq_theta` | Lib | Weil.Construction.ThetaJets:99 | 解析 | 0 | 100 | 94 | 980 |
| 三段目 | `theta_integrated` | Lib | Weil.MixedModel.RealTheta:100 | 解析 | 0 | 85 | 91 | 961 |
| 三段目 | `norm_integral_normalizedVolume_le` | New | UpperBound.Kernels.JetConjugatesAndBounds:556 | 解析 | 0 | 5 | 0 | 7 |
| 四段目 | `exists_isJetConjugation` | New | UpperBound.Kernels.JetConjugatesAndBounds:142 | 代数 | 123 | 138 | 97 | 2687 |
| 四段目 | `exists_isJetConjugate_translates` | New | Derivatives.Vacuum.IntegralVacuum:610 | 代数 | 123 | 138 | 97 | 2680 |
| 四段目 | `ScalesTranslations.map_omega` | Lib | Weil.DualPair.GaloisLaw:375 | 代数 | 2 | 106 | 91 | 1035 |
| 四段目 | `IsJetConjugation.norm_map_intVacuum_le` | New | UpperBound.Kernels.JetConjugatesAndBounds:446 | 代数 | 123 | 353 | 97 | 3139 |
| 四段目 | `norm_gal_intVacuum_le` | New | Derivatives.Vacuum.IntegralVacuum:385 | 代数 | 123 | 285 | 97 | 2783 |
| 四段目 | `norm_omega_vac_le` | New | UpperBound.Kernels.JetConjugatesAndBounds:389 | 解析 | 6 | 105 | 91 | 1853 |

