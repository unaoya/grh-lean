# grh：辞書（exists_jetSeries_map_eq_thetaProd_pow_mul）の部品ごとの大きさ

生成：`study/tools/dictionary_parts.py`。辺は全部、補助の証明だけを通る辺は除く。部品の振り分けは Claude の判断。

辞書の閉包：New 246、Lib 2714。部品の閉包の和に入らない宣言（辞書の証明の本体など）：10。

## 主張だけで要る部分と、証明だけで要る部分

主張（型）の閉包：New 157、Lib 2343（主な Lib：Lib.Weil.Construction 436、Lib.Adelic.Adeles 267、Lib.ClassField.Places 248、Lib.CM.Sigma 149、Lib.ClassField.GaloisCohomology 115、Lib.General.LinearAlgebra 91、Lib.ClassField.Global 87、Lib.Shimura.ComplexTheta 86）。

証明だけで要る部分（閉包 − 主張の閉包）：New 89、Lib 371（主な Lib：Lib.Weil.MixedModel 162、Lib.CM.Integrality 55、Lib.Weil.Construction 43、Lib.Adelic.Unitary 30、Lib.Adelic.Landherr 18、Lib.General.Groups 15、Lib.General.LinearAlgebra 13、Lib.CM.FormalGroup 13、Lib.Adelic.Adeles 11、Lib.General.Algebra 5）。どんな別の証明に変えても、閉包から外せるのはこの部分だけ。

## 部品ごと

| 部品 | 役割 | 根 | 閉包 New | 閉包 Lib | 固有 New | 固有 Lib | 固有の Lib の主なモジュール |
|---|---:|---:|---:|---:|---:|---:|---:|
| A 枠から θ の積の引き戻し | (a) 恒等式：タイトなフレームの一次写像で θ の積を引き戻し、テータ関数にして、ヴェイユのモデルのベクトル F を作る | `exists_isResolutionProduct_of_isTightFrame` | 106 | 2181 | 0 | 0 |  |
| B 真空の展開（フーリエ反転） | (a) 恒等式＋(b) 係数の整数性：整な真空を F の平行移動の p 整な一次結合に書く | `exists_intVacuum_eq_sum_of_isThetaFunction` | 163 | 2634 | 42 | 398 | Lib.Weil.MixedModel 163、Lib.Weil.Construction 56、Lib.CM.ConjugateCurve 36、Lib.Adelic.Unitary 30 |
| C 一つの曲線の整数性 | (b) 整数性：θ の平行移動を δ̄ 倍した点で読むと θ^N × 整な級数 | `twistedTranslateThetaProdQuotient_spec` | 3 | 491 | 0 | 0 |  |
| D フレームの存在（p と素な長さ） | (c) と前提：長さが p と素なタイトなフレーム | `exists_coprime_isTightFrame_sq` | 152 | 1139 | 54 | 2 | Lib.General.NumberTheory 1、Lib.General.LinearAlgebra 1 |
| E 分解の整数性 | (c) 恒等の分解 u_j が p の上で整 | `finiteImage_resolutionVectors_mem`, `isResolution` | 95 | 1126 | 4 | 0 |  |
| F つなぎ | 有理点への置き換え、周期への写り、thetaMultiples への所属 | `exists_rho_finiteImage_eq_and_coprime_mul_mem`, `mul_neg_sum_mul_conj_mem_cmCurve_lattice`, `mem_thetaMultiples_of_jetSeries_eq_prod`, `exists_finHeisenbergOp_rho_eq_smul` | 113 | 2119 | 7 | 2 | Lib.CM.Integrality 2 |

## 部品を外したときに辞書の閉包から減る宣言

部品の根に入らないで辞書からたどり直した閉包と、元の閉包の差。根を別の証明に置き換え、その証明が何も使わないとしたときに外れる量の上限の目安。

| 部品 | 減る New | 減る Lib | 減る Lib の主なモジュール |
|---|---:|---:|---:|
| A 枠から θ の積の引き戻し | 7 | 8 | Lib.CM.Integrality 3、Lib.Shimura.ComplexTheta 3、Lib.Weil.Construction 2 |
| B 真空の展開（フーリエ反転） | 9 | 295 | Lib.Weil.MixedModel 162、Lib.Weil.Construction 43、Lib.Adelic.Unitary 30、Lib.Adelic.Landherr 18、Lib.General.Groups 15 |
| C 一つの曲線の整数性 | 1 | 69 | Lib.CM.Integrality 50、Lib.CM.FormalGroup 13、Lib.General.Algebra 4、Lib.CM.Sigma 2 |
| D フレームの存在（p と素な長さ） | 36 | 2 | Lib.General.NumberTheory 1、Lib.General.LinearAlgebra 1 |
| E 分解の整数性 | 2 | 0 |  |
| F つなぎ | 8 | 71 | Lib.CM.Integrality 52、Lib.CM.FormalGroup 13、Lib.General.Algebra 4、Lib.CM.Sigma 2 |

A と B を両方外すと：New 16、Lib 304 減る（主な Lib：Lib.Weil.MixedModel 162、Lib.Weil.Construction 46、Lib.Adelic.Unitary 30、Lib.Adelic.Landherr 18、Lib.General.Groups 15、Lib.General.LinearAlgebra 12）。

## 部品の閉包の重なり（Lib の宣言数）

|  | A | B | C | D | E | F |
|---|---:|---:|---:|---:|---:|---:|
| A 枠から θ の積の引き戻し | 2181 | 2181 | 383 | 1129 | 1126 | 1994 |
| B 真空の展開（フーリエ反転） | 2181 | 2634 | 415 | 1137 | 1126 | 2041 |
| C 一つの曲線の整数性 | 383 | 415 | 491 | 75 | 71 | 491 |
| D フレームの存在（p と素な長さ） | 1129 | 1137 | 75 | 1139 | 1123 | 1126 |
| E 分解の整数性 | 1126 | 1126 | 71 | 1123 | 1126 | 1124 |
| F つなぎ | 1994 | 2041 | 491 | 1126 | 1124 | 2119 |

## 辞書を使う宣言

直接使う宣言（2）：`New.Parameters.exists_hasNormalForm_jetSeries`（New.Derivatives.Vacuum.Divisibility）、`New.Parameters.norm_jet_jetSeries_le_one`（New.Derivatives.Vacuum.Divisibility）

辞書に依存する宣言の数（逆向きの閉包）：86（New 86）。

| モジュール | 依存する宣言 |
|---|---:|
| New.OneLift.ComparisonOperator.GluingMaps | 11 |
| New.OneLift.LiftVolumeHeight | 8 |
| New.UpperBound.Divisibility.LocalDivisibility | 6 |
| New.OneLift.HeckeValues.AlgebraicPartIntegrality | 6 |
| New.OneLift.HeckeValues.TwistedValueHeights | 6 |
| Main | 5 |
| New.Derivatives.Vacuum.Divisibility | 5 |
| New.Reduction.OneSidedBound | 4 |
| New.Determinant.AuxiliaryForms.SpanningForms | 4 |
| New.Congruences.Selmer.ClassSums | 4 |
| New.UpperBound.Divisibility.ValuationAtNonSplitPrimes | 4 |
| New.UpperBound.Divisibility.ValuationAtLevel | 3 |
| New.Reduction.ShortAndEnough | 3 |
| New.Congruences.FitTwistsExist | 3 |
| New.Determinant.Twist.LongForms | 3 |

直接の利用者を使う宣言：

- `New.Parameters.exists_hasNormalForm_jetSeries` ← `New.Parameters.norm_jet_minorProd_jetSeries_le`、`New.Parameters.norm_schurJet_jetSeries_le_of_charges`
- `New.Parameters.norm_jet_jetSeries_le_one` ← `New.Parameters.norm_jet_jetSeries_le_pow`、`New.Rows.norm_modKernelScale_mul_modKernelStdSpace_le_one`
