## grh-snapshot：① の証明の主な宣言と、その依存（縮約）

```mermaid
flowchart TD
  subgraph L1["一段目：根"]
    n0{{"CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination<br/>（組み立て）"}}
    n1{{"SchurModule.sqrt_weylNormSq_le_of_dual<br/>（組合せ）"}}
  end
  subgraph L2["二段目：二つの部品"]
    n2{{"CyclotomicTower.Parameters.hasConjugateGrowth_schurCoeffPoly<br/>（組合せ）"}}
    n3{{"AutomorphicForm.weylNormSq_schur_le<br/>（組合せ）"}}
    n4{{"ThetaFunction.sqrt_prod_pow_le_exp<br/>（初等的な不等式）"}}
    n5{{"CyclotomicTower.Parameters.norm_jet_le_of_isVacuumCombination<br/>（組み立て）"}}
    n6{{"Weil.pairWeil_apply<br/>（代数）"}}
    n7{{"UnitaryGroups.Space.finHeisenbergOp_eq_rho_of_dotProduct_self_eq_zero<br/>（代数）"}}
  end
  subgraph L3["三段目：コーシーの評価"]
    n8{{"CyclotomicTower.Parameters.norm_jet_translate_le<br/>（解析）"}}
    n9{{"CyclotomicTower.Parameters.map_jet_eq_integral<br/>（解析）"}}
    n10{{"UnitaryGroups.Space.jet_jetSeries_eq_theta<br/>（解析）"}}
    n11{{"UnitaryGroups.Space.theta_integrated<br/>（解析）"}}
    n12{{"ThetaFunction.norm_integral_normalizedVolume_le<br/>（解析）"}}
  end
  subgraph L4["四段目：ガロア共役と真空の大きさ"]
    n13{{"CyclotomicTower.Parameters.exists_isJetConjugation<br/>（代数）"}}
    n14{{"CyclotomicTower.Parameters.exists_isJetConjugate_translates<br/>（代数）"}}
    n15{{"UnitaryGroups.Space.ScalesTranslations.map_omega<br/>（代数）"}}
    n16{{"CyclotomicTower.Parameters.IsJetConjugation.norm_map_intVacuum_le<br/>（代数）"}}
    n17{{"CyclotomicTower.Parameters.norm_gal_intVacuum_le<br/>（代数）"}}
    n18{{"CyclotomicTower.Parameters.norm_omega_vac_le_packing<br/>（解析）"}}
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

図：四角が New、六角形が Lib。色は種類（灰：組み立て、赤：代数、青：解析、緑：組合せ、黄：初等的な不等式）。X → Y は、X から、ほかの節点を通らずに Y に届くこと。jet を積分で書く基本の式（`jet_jetSeries_eq_theta`・`theta_integrated`）への辺は三段目からのものだけを描いた（ほかの節点からの辺：`CyclotomicTower.Parameters.IsJetConjugation.norm_map_intVacuum_le`、`CyclotomicTower.Parameters.exists_isJetConjugate_translates`、`CyclotomicTower.Parameters.exists_isJetConjugation`、`CyclotomicTower.Parameters.norm_gal_intVacuum_le`、`CyclotomicTower.Parameters.norm_jet_le_of_isVacuumCombination`、`CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`）。

表：Claude の分類と、閉包に入る Lib の宣言の数（機械の判定）。代数＝ `Lib.Shimura`、解析＝ `Foundations.Analysis.General.Measure`・`Lib.General.Analysis`・`AutomorphicTheory.Weil.Fock`・`AutomorphicTheory.Weil.MixedModel`、組合せ＝ `AutomorphicTheory.AutomorphicForm.GLn.SchurModule`。

| 層 | 宣言 |  | 場所 | Claude の分類 | 代数（Shimura） | 解析 | 組合せ（シューア加群） | 閉包 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 一段目 | `CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` | Lib | AutomorphicTheory.ThetaFunction.JetEstimates.Size.GaloisJetBounds:342 | 組み立て | 0 | 167 | 7 | 3488 |
| 一段目 | `SchurModule.sqrt_weylNormSq_le_of_dual` | Lib | Representations.SchurModule.General.LinearAlgebra.SchurModule.GramMatrix:630 | 組合せ | 0 | 0 | 0 | 132 |
| 二段目 | `CyclotomicTower.Parameters.hasConjugateGrowth_schurCoeffPoly` | Lib | AutomorphicTheory.ThetaFunction.JetEstimates.Size.GaloisJetBounds:302 | 組合せ | 0 | 0 | 7 | 245 |
| 二段目 | `AutomorphicForm.weylNormSq_schur_le` | Lib | AutomorphicTheory.AutomorphicForm.GLn.SchurModule.SchurNorm:211 | 組合せ | 0 | 0 | 7 | 163 |
| 二段目 | `ThetaFunction.sqrt_prod_pow_le_exp` | Lib | AutomorphicTheory.ThetaFunction.JetEstimates.Size.GaloisJetBounds:262 | 初等的な不等式 | 0 | 0 | 0 | 2 |
| 二段目 | `CyclotomicTower.Parameters.norm_jet_le_of_isVacuumCombination` | Lib | AutomorphicTheory.ThetaFunction.JetEstimates.Size.GaloisJetBounds:198 | 組み立て | 0 | 167 | 0 | 3322 |
| 二段目 | `Weil.pairWeil_apply` | Lib | AutomorphicTheory.Weil.DualPair.WeilAction:255 | 代数 | 0 | 48 | 0 | 792 |
| 二段目 | `UnitaryGroups.Space.finHeisenbergOp_eq_rho_of_dotProduct_self_eq_zero` | Lib | AutomorphicTheory.Weil.Construction.VacuumProjections:137 | 代数 | 0 | 12 | 0 | 280 |
| 三段目 | `CyclotomicTower.Parameters.norm_jet_translate_le` | Lib | AutomorphicTheory.ThetaFunction.JetEstimates.Size.GaloisJetBounds:121 | 解析 | 0 | 166 | 0 | 3300 |
| 三段目 | `CyclotomicTower.Parameters.map_jet_eq_integral` | Lib | AutomorphicTheory.ThetaFunction.JetEstimates.Size.GaloisJetBounds:84 | 解析 | 0 | 71 | 0 | 2366 |
| 三段目 | `UnitaryGroups.Space.jet_jetSeries_eq_theta` | Lib | AutomorphicTheory.ThetaFunction.Weil.ThetaExpansions.ThetaJets:98 | 解析 | 0 | 62 | 0 | 953 |
| 三段目 | `UnitaryGroups.Space.theta_integrated` | Lib | AutomorphicTheory.Weil.Construction.RealThetaFunctions:75 | 解析 | 0 | 50 | 0 | 934 |
| 三段目 | `ThetaFunction.norm_integral_normalizedVolume_le` | Lib | AutomorphicTheory.ThetaFunction.JetEstimates.Size.GaloisJetBounds:52 | 解析 | 0 | 4 | 0 | 7 |
| 四段目 | `CyclotomicTower.Parameters.exists_isJetConjugation` | Lib | AutomorphicTheory.ThetaFunction.GaloisConjugation:14 | 代数 | 0 | 70 | 0 | 2732 |
| 四段目 | `CyclotomicTower.Parameters.exists_isJetConjugate_translates` | Lib | AutomorphicTheory.ThetaFunction.Galois.ConjugateTranslates:204 | 代数 | 0 | 70 | 0 | 2725 |
| 四段目 | `UnitaryGroups.Space.ScalesTranslations.map_omega` | Lib | AutomorphicTheory.ThetaFunction.Weil.DualPair.GaloisLaw:427 | 代数 | 0 | 81 | 0 | 962 |
| 四段目 | `CyclotomicTower.Parameters.IsJetConjugation.norm_map_intVacuum_le` | Lib | AutomorphicTheory.ThetaFunction.GaloisConjugation:129 | 代数 | 0 | 162 | 0 | 3244 |
| 四段目 | `CyclotomicTower.Parameters.norm_gal_intVacuum_le` | Lib | AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData:286 | 代数 | 0 | 123 | 0 | 2833 |
| 四段目 | `CyclotomicTower.Parameters.norm_omega_vac_le_packing` | Lib | AutomorphicTheory.ThetaFunction.Galois.JetConjugationData:313 | 解析 | 0 | 56 | 0 | 1841 |

