# grh：辞書（exists_jetSeries_map_eq_thetaProd_pow_mul）の部品ごとの大きさ

生成：`study/tools/dictionary_parts.py`。辺は全部、補助の証明だけを通る辺は除く。部品の振り分けは Claude の判断。

辞書の閉包：New 243、Lib 2545。部品の閉包の和に入らない宣言（辞書の証明の本体など）：10。

## 主張だけで要る部分と、証明だけで要る部分

主張（型）の閉包：New 155、Lib 2205（主な Lib：Lib.Weil.Construction 430、Lib.Adelic.Adeles 260、Lib.ClassField.Places 230、Lib.CM.Sigma 148、Lib.ClassField.GaloisCohomology 113、Lib.Shimura.ComplexTheta 90、Lib.ClassField.Global 87、Lib.Adelic.Unitary 83）。

証明だけで要る部分（閉包 − 主張の閉包）：New 88、Lib 340（主な Lib：Lib.Weil.MixedModel 154、Lib.CM.Integrality 47、Lib.Weil.Construction 40、Lib.Adelic.Unitary 29、Lib.General.Groups 16、Lib.CM.FormalGroup 13、Lib.Adelic.Landherr 12、Lib.Adelic.Adeles 10、Lib.General.LinearAlgebra 8、Lib.General.Algebra 5）。どんな別の証明に変えても、閉包から外せるのはこの部分だけ。

## 部品ごと

| 部品 | 役割 | 根 | 閉包 New | 閉包 Lib | 固有 New | 固有 Lib | 固有の Lib の主なモジュール |
|---|---:|---:|---:|---:|---:|---:|---:|
| A 枠から θ の積の引き戻し | (a) 恒等式：タイトなフレームの一次写像で θ の積を引き戻し、テータ関数にして、ヴェイユのモデルのベクトル F を作る | `exists_isResolutionProduct_of_isTightFrame` | 104 | 2060 | 0 | 0 |  |
| B 真空の展開（フーリエ反転） | (a) 恒等式＋(b) 係数の整数性：整な真空を F の平行移動の p 整な一次結合に書く | `exists_intVacuum_eq_sum_of_isThetaFunction` | 161 | 2473 | 42 | 359 | Lib.Weil.MixedModel 155、Lib.Weil.Construction 50、Lib.CM.ConjugateCurve 31、Lib.Adelic.Unitary 29 |
| C 一つの曲線の整数性 | (b) 整数性：θ の平行移動を δ̄ 倍した点で読むと θ^N × 整な級数 | `exists_prod_twistedTranslate_eq_thetaProd_mul` | 2 | 479 | 0 | 0 |  |
| D フレームの存在（p と素な長さ） | (c) と前提：長さが p と素なタイトなフレーム | `exists_coprime_isTightFrame_sq` | 150 | 1074 | 54 | 2 | Lib.General.LinearAlgebra 1、Lib.General.NumberTheory 1 |
| E 分解の整数性 | (c) 恒等の分解 u_j が p の上で整 | `finiteImage_resolutionVectors_mem`, `isResolution` | 93 | 1061 | 4 | 0 |  |
| F つなぎ | 有理点への置き換え、周期への写り、thetaMultiples への所属 | `exists_rho_finiteImage_eq_and_coprime_mul_mem`, `mul_neg_sum_mul_conj_mem_cmCurve_lattice`, `mem_thetaMultiples_of_jetSeries_eq_prod`, `exists_finHeisenbergOp_rho_eq_smul` | 110 | 1991 | 7 | 2 | Lib.CM.Integrality 2 |

## 部品を外したときに辞書の閉包から減る宣言

部品の根に入らないで辞書からたどり直した閉包と、元の閉包の差。根を別の証明に置き換え、その証明が何も使わないとしたときに外れる量の上限の目安。

| 部品 | 減る New | 減る Lib | 減る Lib の主なモジュール |
|---|---:|---:|---:|
| A 枠から θ の積の引き戻し | 7 | 7 | Lib.Shimura.ComplexTheta 3、Lib.CM.Integrality 3、Lib.Weil.Construction 1 |
| B 真空の展開（フーリエ反転） | 9 | 272 | Lib.Weil.MixedModel 154、Lib.Weil.Construction 40、Lib.Adelic.Unitary 29、Lib.General.Groups 16、Lib.Adelic.Landherr 12 |
| C 一つの曲線の整数性 | 1 | 62 | Lib.CM.Integrality 43、Lib.CM.FormalGroup 13、Lib.General.Algebra 4、Lib.CM.Sigma 2 |
| D フレームの存在（p と素な長さ） | 36 | 2 | Lib.General.LinearAlgebra 1、Lib.General.NumberTheory 1 |
| E 分解の整数性 | 2 | 0 |  |
| F つなぎ | 7 | 63 | Lib.CM.Integrality 44、Lib.CM.FormalGroup 13、Lib.General.Algebra 4、Lib.CM.Sigma 2 |

A と B を両方外すと：New 16、Lib 280 減る（主な Lib：Lib.Weil.MixedModel 154、Lib.Weil.Construction 42、Lib.Adelic.Unitary 29、Lib.General.Groups 16、Lib.Adelic.Landherr 12、Lib.Adelic.Adeles 10）。

## 部品の閉包の重なり（Lib の宣言数）

|  | A | B | C | D | E | F |
|---|---:|---:|---:|---:|---:|---:|
| A 枠から θ の積の引き戻し | 2060 | 2060 | 380 | 1064 | 1061 | 1875 |
| B 真空の展開（フーリエ反転） | 2060 | 2473 | 411 | 1072 | 1061 | 1921 |
| C 一つの曲線の整数性 | 380 | 411 | 479 | 75 | 71 | 479 |
| D フレームの存在（p と素な長さ） | 1064 | 1072 | 75 | 1074 | 1058 | 1061 |
| E 分解の整数性 | 1061 | 1061 | 71 | 1058 | 1061 | 1059 |
| F つなぎ | 1875 | 1921 | 479 | 1061 | 1059 | 1991 |

## 辞書を使う宣言

直接使う宣言（2）：`New.Parameters.exists_hasNormalForm_jetSeries`（New.Derivatives.Vacuum.Divisibility）、`New.Parameters.norm_jet_jetSeries_le_one`（New.Derivatives.Vacuum.Divisibility）

辞書に依存する宣言の数（逆向きの閉包）：110（New 110）。

| モジュール | 依存する宣言 |
|---|---:|
| New.OneLift.ComparisonOperator.GluingMaps | 33 |
| New.OneLift.LiftVolumeHeight | 10 |
| New.OneLift.HeckeValues.TwistedValueHeights | 6 |
| New.OneLift.HeckeValues.AlgebraicPartIntegrality | 6 |
| New.UpperBound.Divisibility.LocalDivisibility | 6 |
| New.Derivatives.Vacuum.Divisibility | 5 |
| Main | 5 |
| New.Determinant.AuxiliaryForms.SpanningForms | 4 |
| New.UpperBound.Divisibility.ValuationAtNonSplitPrimes | 4 |
| New.Reduction.OneSidedBound | 4 |
| New.Congruences.Selmer.ClassSums | 4 |
| New.Reduction.ShortAndEnough | 3 |
| New.UpperBound.Kernels.ThetaLiftGauge | 3 |
| New.Congruences.FitTwistsExist | 3 |
| New.UpperBound.Divisibility.ValuationAtLevel | 3 |

直接の利用者を使う宣言：

- `New.Parameters.exists_hasNormalForm_jetSeries` ← `New.Parameters.norm_jet_minorProd_jetSeries_le`、`New.Parameters.norm_schurJet_jetSeries_le_of_charges`
- `New.Parameters.norm_jet_jetSeries_le_one` ← `New.Parameters.norm_jet_jetSeries_le_pow`、`New.Rows.norm_modKernelScale_mul_modKernelStdSpace_le_one`
