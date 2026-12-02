## grh：① と ③ は、ヴェイユ表現の側のテータ関数 (A) と CM 曲線のテータ関数の積 (B) をどうつなぐか

| 宣言 | 名前 | 場所 | ① の閉包 | ③ の閉包 |
|---|---:|---:|---:|---:|
| ① 第 4 段：平行移動の共役 | `exists_isJetConjugate_translates` | ThetaFunction.Vacuum.IntegralVacuum:696 | ○ | — |
| ③ 正規形を持つこと | `hasNormalForm_jetSeries_atRoot` | ThetaFunction.Vacuum.StandardDataNormalForm:38 | — | ○ |
| ③ 辞書：(A) = (B)^N × 整な級数（ℂ_p で） | `exists_jetSeries_map_eq_thetaProd_pow_mul` | ThetaFunction.Vacuum.StandardDataProducts:555 | — | ○ |
| ③ 多変数の正規形 | `hasNormalForm_atRoot` | ThetaFunction.FormalGroup.ThetaProducts:436 | — | ○ |
| ③ 真空の展開 | `exists_isVacuumExpansion` | ThetaFunction.Vacuum.StandardDataProducts:431 | — | ○ |
| ① テータ積のベクトルがある：(A) = (B)（ℂ で、一つのベクトル） | `exists_isThetaProduct` | ThetaFunction.Vacuum.IntegralVacuum:232 | ○ | — |
| θ° の尺度（choose） | `vacuumBoundConst_spec` | ThetaFunction.Vacuum.IntegralVacuum:364 | 定義を通る道だけ | 定義を通る道だけ |
| CM の主定理（Lib） | `exists_complexMultiplicationData` | CM.ChowlaSelberg:385 | ○ | — |
| フレームから積の分解 | `exists_isResolutionProduct_of_isTightFrame` | ThetaFunction.Vacuum.TightFrames:915 | — | — |
| テータ関数が積なら jet の級数も積 | `jetSeries_eq_prod_of_entireTheta_smul` | ThetaFunction.Vacuum.TightFrames:575 | ○ | ○ |

「定義を通る道だけ」：整な真空 θ° の尺度を choose する存在定理 `vacuumBoundConst_spec` を通る道でしか届かない（θ° の定義から入るだけで、証明では使わない）。

```mermaid
flowchart TD
  t0["①<br/>sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"]
  t1["③<br/>norm_schurJet_jetSeries_le_of_charges"]
  t2["① 第 4 段：平行移動の共役<br/>exists_isJetConjugate_translates"]
  t3["③ 正規形を持つこと<br/>hasNormalForm_jetSeries_atRoot"]
  t4["③ 辞書：(A) = (B)^N × 整な級数（ℂ_p で）<br/>exists_jetSeries_map_eq_thetaProd_pow_mul"]
  t5["③ 多変数の正規形<br/>hasNormalForm_atRoot"]
  t6["③ 真空の展開<br/>exists_isVacuumExpansion"]
  t7["① テータ積のベクトルがある：(A) = (B)（ℂ で、一つのベクトル）<br/>exists_isThetaProduct"]
  t8["θ° の尺度（choose）<br/>vacuumBoundConst_spec"]
  t9["CM の主定理（Lib）<br/>exists_complexMultiplicationData"]
  t10["フレームから積の分解<br/>exists_isResolutionProduct_of_isTightFrame"]
  t11["テータ関数が積なら jet の級数も積<br/>jetSeries_eq_prod_of_entireTheta_smul"]
  t0 --> t2
  t0 --> t8
  t1 --> t3
  t1 --> t8
  t2 --> t11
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
  t8 --> t11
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

