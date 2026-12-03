## grh：① と ③ は、ヴェイユ表現の側のテータ関数 (A) と CM 曲線のテータ関数の積 (B) をどうつなぐか

| 宣言 | 名前 | 場所 | ① の閉包 | ③ の閉包 |
|---|---:|---:|---:|---:|
| ① 第 4 段：平行移動の共役 | `CyclotomicTower.Parameters.exists_isJetConjugate_translates` | AutomorphicTheory.ThetaFunction.Galois.ConjugateTranslates:204 | ○ | — |
| ③ 正規形を持つこと | `CyclotomicTower.Parameters.hasNormalForm_jetSeries_atRoot` | AutomorphicTheory.ThetaFunction.JetNormalForm:139 | — | ○ |
| ③ 辞書：(A) = (B)^N × 整な級数（ℂ_p で） | `CyclotomicTower.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` | AutomorphicTheory.ThetaFunction.JetNormalForm:28 | — | ○ |
| ③ 多変数の正規形 | `CyclotomicTower.Parameters.hasNormalForm_atRoot` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm:382 | — | ○ |
| ③ 真空の展開 | `CyclotomicTower.Parameters.isVacuumExpansion_of_fourierRepresentatives` | AutomorphicTheory.ThetaFunction.Bridge.StandardDataProducts:457 | — | ○ |
| ① テータ積のベクトルがある：(A) = (B)（ℂ で、一つのベクトル） | `CyclotomicTower.Parameters.exists_isThetaProduct` | AutomorphicTheory.ThetaFunction.SpaceTheta.CyclotomicThetaProduct:204 | ○ | 定義を通る道だけ |
| θ° の尺度（choose） | `CyclotomicTower.Parameters.vacuumBoundConst_spec` | AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData:156 | 定義を通る道だけ | 定義を通る道だけ |
| CM の主定理（Lib） | `ThetaFunction.CMLattice.exists_complexMultiplicationData` | AutomorphicTheory.ThetaFunction.CM.ChowlaSelberg:395 | ○ | — |
| フレームから積の分解 | `CyclotomicTower.Parameters.exists_isResolutionProduct_of_isTightFrame` | AutomorphicTheory.ThetaFunction.IntegralVacuum:123 | — | — |
| テータ関数が積なら jet の級数も積 | `UnitaryGroups.Space.jetSeries_eq_prod_of_entireTheta_smul` | AutomorphicTheory.ThetaFunction.SpaceTheta.JetLines:137 | ○ | ○ |

「定義を通る道だけ」：整な真空 θ° の尺度を choose する存在定理 `CyclotomicTower.Parameters.vacuumBoundConst_spec` を通る道でしか届かない（θ° の定義から入るだけで、証明では使わない）。

```mermaid
flowchart TD
  t0["①<br/>CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"]
  t1["③<br/>CyclotomicTower.Parameters.norm_schurJet_jetSeries_le_of_charges"]
  t2["① 第 4 段：平行移動の共役<br/>CyclotomicTower.Parameters.exists_isJetConjugate_translates"]
  t3["③ 正規形を持つこと<br/>CyclotomicTower.Parameters.hasNormalForm_jetSeries_atRoot"]
  t4["③ 辞書：(A) = (B)^N × 整な級数（ℂ_p で）<br/>CyclotomicTower.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul"]
  t5["③ 多変数の正規形<br/>CyclotomicTower.Parameters.hasNormalForm_atRoot"]
  t6["③ 真空の展開<br/>CyclotomicTower.Parameters.isVacuumExpansion_of_fourierRepresentatives"]
  t7["① テータ積のベクトルがある：(A) = (B)（ℂ で、一つのベクトル）<br/>CyclotomicTower.Parameters.exists_isThetaProduct"]
  t8["θ° の尺度（choose）<br/>CyclotomicTower.Parameters.vacuumBoundConst_spec"]
  t9["CM の主定理（Lib）<br/>ThetaFunction.CMLattice.exists_complexMultiplicationData"]
  t10["フレームから積の分解<br/>CyclotomicTower.Parameters.exists_isResolutionProduct_of_isTightFrame"]
  t11["テータ関数が積なら jet の級数も積<br/>UnitaryGroups.Space.jetSeries_eq_prod_of_entireTheta_smul"]
  t0 --> t2
  t0 --> t8
  t1 --> t3
  t1 --> t8
  t2 --> t7
  t2 --> t9
  t3 --> t4
  t3 --> t5
  t3 --> t8
  t4 --> t6
  t4 --> t8
  t6 --> t11
  t6 --> t8
  t7 --> t11
  t8 --> t7
  classDef kg fill:#eeeeee,stroke:#888,color:#111
  classDef ka fill:#f6d6d6,stroke:#888,color:#111
  classDef kb fill:#d6e4f6,stroke:#888,color:#111
  classDef kc fill:#f3f0d0,stroke:#888,color:#111
  class t0 kg
  class t1 kg
  class t2 ka
  class t3 kb
  class t4 kb
  class t5 kb
  class t6 kb
  class t7 ka
  class t8 kc
  class t9 kc
  class t10 kc
  class t11 kc
```

図：選んだ宣言だけを残し、間を飛ばした依存。色は、灰：目標、赤：① だけが使う、青：③ だけが使う、黄：共通の土台。

