# grh：辞書（exists_jetSeries_map_eq_thetaProd_pow_mul）の部品ごとの大きさ

生成：`study/tools/dictionary_parts.py`。辺は全部、補助の証明だけを通る辺は除く。部品の振り分けは Claude の判断。

辞書の閉包：New 266、Lib 2759。部品の閉包の和に入らない宣言（辞書の証明の本体など）：15。

## 主張だけで要る部分と、証明だけで要る部分

主張（型）の閉包：New 163、Lib 2357（主な Lib：Lib.ClassField.Places 250、Lib.Weil.Construction 223、Lib.Adelic.FiniteAdeles 178、Lib.CM.Sigma 149、Lib.ClassField.GaloisCohomology 120、Lib.Weil.HeisenbergRepresentation 113、Lib.CM.Integrality 109、Lib.Weil.ThetaExpansions 107）。

証明だけで要る部分（閉包 − 主張の閉包）：New 103、Lib 402（主な Lib：Lib.Weil.MixedModel 170、Lib.CM.Integrality 68、Lib.Weil.Construction 31、Lib.Adelic.HermitianIsometries 28、Lib.Adelic.Unitary 20、Lib.General.Groups 14、Lib.Adelic.UnitaryArithmetic 13、Lib.General.LinearAlgebra 12、Lib.Weil.HeisenbergRepresentation 10、Lib.Adelic.FiniteAdeles 10）。どんな別の証明に変えても、閉包から外せるのはこの部分だけ。

## 部品ごと

| 部品 | 役割 | 根 | 閉包 New | 閉包 Lib | 固有 New | 固有 Lib | 固有の Lib の主なモジュール |
|---|---:|---:|---:|---:|---:|---:|---:|
| A 枠から θ の積の引き戻し | (a) 恒等式：タイトなフレームの一次写像で θ の積を引き戻し、テータ関数にして、ヴェイユのモデルのベクトル F を作る | `exists_isResolutionProduct_of_isTightFrame` | 109 | 2219 | 1 | 0 |  |
| B 真空の展開（フーリエ反転） | (a) 恒等式＋(b) 係数の整数性：整な真空を F の平行移動の p 整な一次結合に書く | `intVacuum_eq_sum_of_fourierRepresentatives` | 172 | 2666 | 49 | 399 | Lib.Weil.MixedModel 171、Lib.Weil.Construction 34、Lib.CM.ConjugateCurve 34、Lib.Adelic.HermitianIsometries 28 |
| C 一つの曲線の整数性 | (b) 整数性：θ の平行移動を δ̄ 倍した点で読むと θ^N × 整な級数 | `twistedTranslateThetaProdQuotient_spec` | 3 | 491 | 0 | 0 |  |
| D フレームの存在（p と素な長さ） | (c) と前提：長さが p と素なタイトなフレーム | `isTightFrame_sumElim_inv_pow_orbit` | 153 | 1177 | 54 | 9 | Lib.General.Geometry 7、Lib.General.LinearAlgebra 1、Lib.General.NumberTheory 1 |
| E 分解の整数性 | (c) 恒等の分解 u_j が p の上で整 | `finiteImage_resolutionVectors_mem`, `isResolution` | 96 | 1164 | 4 | 0 |  |
| F つなぎ | 有理点への置き換え、周期への写り、thetaMultiples への所属 | `exists_rho_finiteImage_family_eq_and_mem_integralAfter`, `mul_neg_sum_mul_conj_mem_cmCurve_lattice`, `mem_thetaMultiples_of_jetSeries_eq_prod`, `finHeisenbergOp_rho_eq_smul` | 120 | 2161 | 13 | 8 | Lib.Adelic.FiniteAdeles 6、Lib.CM.Integrality 2 |

## 部品を外したときに辞書の閉包から減る宣言

部品の根に入らないで辞書からたどり直した閉包と、元の閉包の差。根を別の証明に置き換え、その証明が何も使わないとしたときに外れる量の上限の目安。

| 部品 | 減る New | 減る Lib | 減る Lib の主なモジュール |
|---|---:|---:|---:|
| A 枠から θ の積の引き戻し | 0 | 0 |  |
| B 真空の展開（フーリエ反転） | 2 | 0 |  |
| C 一つの曲線の整数性 | 1 | 69 | Lib.CM.Integrality 63、Lib.General.Algebra 4、Lib.CM.Sigma 2 |
| D フレームの存在（p と素な長さ） | 36 | 9 | Lib.General.Geometry 7、Lib.General.LinearAlgebra 1、Lib.General.NumberTheory 1 |
| E 分解の整数性 | 2 | 0 |  |
| F つなぎ | 14 | 77 | Lib.CM.Integrality 65、Lib.Adelic.FiniteAdeles 6、Lib.General.Algebra 4、Lib.CM.Sigma 2 |

A と B を両方外すと：New 2、Lib 0 減る（主な Lib：）。

## 部品の閉包の重なり（Lib の宣言数）

|  | A | B | C | D | E | F |
|---|---:|---:|---:|---:|---:|---:|
| A 枠から θ の積の引き戻し | 2219 | 2219 | 383 | 1167 | 1164 | 2030 |
| B 真空の展開（フーリエ反転） | 2219 | 2666 | 415 | 1168 | 1164 | 2077 |
| C 一つの曲線の整数性 | 383 | 415 | 491 | 75 | 71 | 491 |
| D フレームの存在（p と素な長さ） | 1167 | 1168 | 75 | 1177 | 1161 | 1164 |
| E 分解の整数性 | 1164 | 1164 | 71 | 1161 | 1164 | 1162 |
| F つなぎ | 2030 | 2077 | 491 | 1164 | 1162 | 2161 |

## 辞書を使う宣言

直接使う宣言（2）：`New.Parameters.hasNormalForm_jetSeries_atRoot`（New.ThetaFunction.Vacuum.StandardDataNormalForm）、`New.Parameters.norm_jet_jetSeries_le_one`（New.JetEstimates.Divisibility.VacuumJetBounds）

辞書に依存する宣言の数（逆向きの閉包）：87（New 87）。

| モジュール | 依存する宣言 |
|---|---:|
| New.ThetaLift.HeckeValues.AlgebraicPartIntegrality | 7 |
| New.LowerBound.ComparisonOperators.OperatorHeight | 6 |
| Main | 5 |
| New.LowerBound.AuxiliaryForms.SpanningForms | 4 |
| New.LowerBound.HeckeValues.TestFormPairings | 4 |
| New.LowerBound.RegularFamily.Twisting.ClassSums | 4 |
| New.JetEstimates.Divisibility.VacuumJetBounds | 4 |
| New.ThetaLift.Chain.SchurJetGauge | 4 |
| New.OneSidedBound | 4 |
| New.UpperBound.Divisibility.RestrictedChainValuation | 3 |
| New.LowerBound.ComparisonOperators.GluingMaps | 3 |
| New.LowerBound.ComparisonOperators.FirstFactorPairings | 3 |
| New.LowerBound.ComparisonOperators.GluingMapBounds | 3 |
| New.UpperBound.ProjectedPoincareIndex | 3 |
| New.LowerBound.RegularFamily.Twisting.LValueSystems | 2 |

直接の利用者を使う宣言：

- `New.Parameters.hasNormalForm_jetSeries_atRoot` ← `New.Parameters.norm_schurJet_jetSeries_le_of_charges_factorialLoss`
- `New.Parameters.norm_jet_jetSeries_le_one` ← `New.Parameters.norm_jet_jetSeries_le_pow`、`New.Rows.norm_modKernelScale_mul_modKernelStdSpace_le_one`
