# grh：辞書（exists_jetSeries_map_eq_thetaProd_pow_mul）の部品ごとの大きさ

生成：`study/tools/dictionary_parts.py`。辺は全部、補助の証明だけを通る辺は除く。部品の振り分けは Claude の判断。

辞書の閉包：New 257、Lib 2759。部品の閉包の和に入らない宣言（辞書の証明の本体など）：14。

## 主張だけで要る部分と、証明だけで要る部分

主張（型）の閉包：New 158、Lib 2364（主な Lib：Lib.ClassField.Places 250、Lib.Weil.Construction 223、Lib.Adelic.FiniteAdeles 178、Lib.CM.Sigma 149、Lib.ClassField.GaloisCohomology 120、Lib.Weil.HeisenbergRepresentation 113、Lib.CM.Integrality 109、Lib.Weil.ThetaExpansions 107）。

証明だけで要る部分（閉包 − 主張の閉包）：New 99、Lib 395（主な Lib：Lib.Weil.MixedModel 170、Lib.CM.Integrality 68、Lib.Weil.Construction 31、Lib.Adelic.HermitianIsometries 28、Lib.Adelic.Unitary 20、Lib.General.Groups 14、Lib.Adelic.UnitaryArithmetic 13、Lib.General.LinearAlgebra 12、Lib.Weil.HeisenbergRepresentation 10、Lib.Adelic.FiniteAdeles 10）。どんな別の証明に変えても、閉包から外せるのはこの部分だけ。

## 部品ごと

| 部品 | 役割 | 根 | 閉包 New | 閉包 Lib | 固有 New | 固有 Lib | 固有の Lib の主なモジュール |
|---|---:|---:|---:|---:|---:|---:|---:|
| A 枠から θ の積の引き戻し | (a) 恒等式：タイトなフレームの一次写像で θ の積を引き戻し、テータ関数にして、ヴェイユのモデルのベクトル F を作る | `exists_isResolutionProduct_of_isTightFrame` | 107 | 2219 | 1 | 0 |  |
| B 真空の展開（フーリエ反転） | (a) 恒等式＋(b) 係数の整数性：整な真空を F の平行移動の p 整な一次結合に書く | `exists_intVacuum_eq_sum_of_fourierRepresentatives` | 165 | 2673 | 44 | 399 | Lib.Weil.MixedModel 171、Lib.Weil.Construction 34、Lib.CM.ConjugateCurve 34、Lib.Adelic.HermitianIsometries 28 |
| C 一つの曲線の整数性 | (b) 整数性：θ の平行移動を δ̄ 倍した点で読むと θ^N × 整な級数 | `twistedTranslateThetaProdQuotient_spec` | 3 | 491 | 0 | 0 |  |
| D フレームの存在（p と素な長さ） | (c) と前提：長さが p と素なタイトなフレーム | `exists_coprime_isTightFrame_sq` | 152 | 1177 | 54 | 2 | Lib.General.LinearAlgebra 1、Lib.General.NumberTheory 1 |
| E 分解の整数性 | (c) 恒等の分解 u_j が p の上で整 | `finiteImage_resolutionVectors_mem`, `isResolution` | 95 | 1164 | 4 | 0 |  |
| F つなぎ | 有理点への置き換え、周期への写り、thetaMultiples への所属 | `exists_rho_finiteImage_eq_and_mem_integralAfter`, `mul_neg_sum_mul_conj_mem_cmCurve_lattice`, `mem_thetaMultiples_of_jetSeries_eq_prod`, `exists_finHeisenbergOp_rho_eq_smul` | 118 | 2161 | 12 | 8 | Lib.Adelic.FiniteAdeles 6、Lib.CM.Integrality 2 |

## 部品を外したときに辞書の閉包から減る宣言

部品の根に入らないで辞書からたどり直した閉包と、元の閉包の差。根を別の証明に置き換え、その証明が何も使わないとしたときに外れる量の上限の目安。

| 部品 | 減る New | 減る Lib | 減る Lib の主なモジュール |
|---|---:|---:|---:|
| A 枠から θ の積の引き戻し | 0 | 0 |  |
| B 真空の展開（フーリエ反転） | 10 | 313 | Lib.Weil.MixedModel 170、Lib.Weil.Construction 31、Lib.Adelic.HermitianIsometries 28、Lib.Adelic.Unitary 20、Lib.General.Groups 14 |
| C 一つの曲線の整数性 | 1 | 69 | Lib.CM.Integrality 63、Lib.General.Algebra 4、Lib.CM.Sigma 2 |
| D フレームの存在（p と素な長さ） | 36 | 2 | Lib.General.LinearAlgebra 1、Lib.General.NumberTheory 1 |
| E 分解の整数性 | 2 | 0 |  |
| F つなぎ | 13 | 77 | Lib.CM.Integrality 65、Lib.Adelic.FiniteAdeles 6、Lib.General.Algebra 4、Lib.CM.Sigma 2 |

A と B を両方外すと：New 10、Lib 313 減る（主な Lib：Lib.Weil.MixedModel 170、Lib.Weil.Construction 31、Lib.Adelic.HermitianIsometries 28、Lib.Adelic.Unitary 20、Lib.General.Groups 14、Lib.Adelic.UnitaryArithmetic 13）。

## 部品の閉包の重なり（Lib の宣言数）

|  | A | B | C | D | E | F |
|---|---:|---:|---:|---:|---:|---:|
| A 枠から θ の積の引き戻し | 2219 | 2219 | 383 | 1167 | 1164 | 2030 |
| B 真空の展開（フーリエ反転） | 2219 | 2673 | 415 | 1175 | 1164 | 2077 |
| C 一つの曲線の整数性 | 383 | 415 | 491 | 75 | 71 | 491 |
| D フレームの存在（p と素な長さ） | 1167 | 1175 | 75 | 1177 | 1161 | 1164 |
| E 分解の整数性 | 1164 | 1164 | 71 | 1161 | 1164 | 1162 |
| F つなぎ | 2030 | 2077 | 491 | 1164 | 1162 | 2161 |

## 辞書を使う宣言

直接使う宣言（2）：`New.Parameters.hasNormalForm_jetSeries_atRoot`（New.JetEstimates.Vacuum.Divisibility）、`New.Parameters.norm_jet_jetSeries_le_one`（New.JetEstimates.Vacuum.Divisibility）

辞書に依存する宣言の数（逆向きの閉包）：86（New 86）。

| モジュール | 依存する宣言 |
|---|---:|
| New.LowerBound.ComparisonOperator.GluingMaps | 11 |
| New.LowerBound.ComparisonHeights.LiftVolumeHeight | 8 |
| New.JetEstimates.AlgebraicPartIntegrality | 6 |
| New.LowerBound.HeckeValues.HeckeRatioHeightBounds | 6 |
| New.UpperBound.Divisibility.LocalDivisibility | 6 |
| New.JetEstimates.Vacuum.Divisibility | 5 |
| Main | 5 |
| New.UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes | 4 |
| New.LowerBound.AuxiliaryForms.SpanningForms | 4 |
| New.GoodTwists.Selmer.ClassSums | 4 |
| New.OneSidedBound | 4 |
| New.GoodTwists.FitTwistsExist | 3 |
| New.LowerBound.Twist.LongForms | 3 |
| New.UpperBound.Divisibility.LevelPrime.ValuationAtLevel | 3 |
| New.JetEstimates.Kernels.ThetaLiftGauge | 3 |

直接の利用者を使う宣言：

- `New.Parameters.hasNormalForm_jetSeries_atRoot` ← `New.Parameters.norm_jet_minorProd_jetSeries_le`、`New.Parameters.norm_schurJet_jetSeries_le_of_charges`
- `New.Parameters.norm_jet_jetSeries_le_one` ← `New.Parameters.norm_jet_jetSeries_le_pow`、`New.Rows.norm_modKernelScale_mul_modKernelStdSpace_le_one`
