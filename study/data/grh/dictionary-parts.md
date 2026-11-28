# grh：辞書（exists_jetSeries_map_eq_thetaProd_pow_mul）の部品ごとの大きさ

生成：`study/tools/dictionary_parts.py`。辺は全部、補助の証明だけを通る辺は除く。部品の振り分けは Claude の判断。

辞書の閉包：New 218、Lib 2547。部品の閉包の和に入らない宣言（辞書の証明の本体など）：10。

## 主張だけで要る部分と、証明だけで要る部分

主張（型）の閉包：New 148、Lib 2205（主な Lib：Lib.Weil.Construction 429、Lib.Adelic.Adeles 261、Lib.ClassField.Places 236、Lib.CM.Sigma 152、Lib.ClassField.GaloisCohomology 115、Lib.Shimura.ComplexTheta 99、Lib.ClassField.Global 90、Lib.Adelic.Unitary 86）。

証明だけで要る部分（閉包 − 主張の閉包）：New 70、Lib 342（主な Lib：Lib.Weil.MixedModel 157、Lib.CM.Integrality 47、Lib.Weil.Construction 40、Lib.Adelic.Unitary 28、Lib.CM.FormalGroup 14、Lib.General.Groups 14、Lib.Adelic.Landherr 12、Lib.Adelic.Adeles 10、Lib.General.LinearAlgebra 6、Lib.General.Algebra 4）。どんな別の証明に変えても、閉包から外せるのはこの部分だけ。

## 部品ごと

| 部品 | 役割 | 根 | 閉包 New | 閉包 Lib | 固有 New | 固有 Lib | 固有の Lib の主なモジュール |
|---|---:|---:|---:|---:|---:|---:|---:|
| A 枠から θ の積の引き戻し | (a) 恒等式：タイトなフレームの一次写像で θ の積を引き戻し、テータ関数にして、ヴェイユのモデルのベクトル F を作る | `exists_isResolutionProduct_of_isTightFrame` | 99 | 2060 | 0 | 0 |  |
| B 真空の展開（フーリエ反転） | (a) 恒等式＋(b) 係数の整数性：整な真空を F の平行移動の p 整な一次結合に書く | `exists_intVacuum_eq_sum_of_isThetaFunction` | 154 | 2475 | 41 | 361 | Lib.Weil.MixedModel 158、Lib.Weil.Construction 50、Lib.CM.ConjugateCurve 31、Lib.Adelic.Unitary 28 |
| C 一つの曲線の整数性 | (b) 整数性：θ の平行移動を δ̄ 倍した点で読むと θ^N × 整な級数 | `exists_prod_twistedTranslate_eq_thetaProd_mul` | 2 | 479 | 0 | 0 |  |
| D フレームの存在（p と素な長さ） | (c) と前提：長さが p と素なタイトなフレーム | `exists_coprime_isTightFrame_sq` | 127 | 1067 | 36 | 2 | Lib.General.NumberTheory 1、Lib.PadicComparison.Descent 1 |
| E 分解の整数性 | (c) 恒等の分解 u_j が p の上で整 | `finiteImage_resolutionVectors_mem`, `isResolution` | 89 | 1049 | 4 | 0 |  |
| F つなぎ | 有理点への置き換え、周期への写り、thetaMultiples への所属 | `exists_rho_finiteImage_eq_and_coprime_mul_mem`, `mul_neg_sum_mul_conj_mem_cmCurve_lattice`, `mem_thetaMultiples_of_jetSeries_eq_prod`, `exists_finHeisenbergOp_rho_eq_smul` | 104 | 1986 | 7 | 2 | Lib.CM.Integrality 2 |

## 部品を外したときに辞書の閉包から減る宣言

部品の根に入らないで辞書からたどり直した閉包と、元の閉包の差。根を別の証明に置き換え、その証明が何も使わないとしたときに外れる量の上限の目安。

| 部品 | 減る New | 減る Lib | 減る Lib の主なモジュール |
|---|---:|---:|---:|
| A 枠から θ の積の引き戻し | 7 | 7 | Lib.Shimura.ComplexTheta 3、Lib.CM.Integrality 3、Lib.Weil.Construction 1 |
| B 真空の展開（フーリエ反転） | 10 | 274 | Lib.Weil.MixedModel 157、Lib.Weil.Construction 40、Lib.Adelic.Unitary 28、Lib.General.Groups 14、Lib.Adelic.Landherr 12 |
| C 一つの曲線の整数性 | 1 | 62 | Lib.CM.Integrality 43、Lib.CM.FormalGroup 14、Lib.General.Algebra 3、Lib.CM.Sigma 2 |
| D フレームの存在（p と素な長さ） | 36 | 2 | Lib.General.NumberTheory 1、Lib.PadicComparison.Descent 1 |
| E 分解の整数性 | 2 | 0 |  |
| F つなぎ | 7 | 63 | Lib.CM.Integrality 44、Lib.CM.FormalGroup 14、Lib.General.Algebra 3、Lib.CM.Sigma 2 |

A と B を両方外すと：New 17、Lib 282 減る（主な Lib：Lib.Weil.MixedModel 157、Lib.Weil.Construction 42、Lib.Adelic.Unitary 28、Lib.General.Groups 14、Lib.Adelic.Landherr 12、Lib.Adelic.Adeles 10）。

## 部品の閉包の重なり（Lib の宣言数）

|  | A | B | C | D | E | F |
|---|---:|---:|---:|---:|---:|---:|
| A 枠から θ の積の引き戻し | 2060 | 2060 | 380 | 1057 | 1049 | 1870 |
| B 真空の展開（フーリエ反転） | 2060 | 2475 | 411 | 1065 | 1049 | 1916 |
| C 一つの曲線の整数性 | 380 | 411 | 479 | 68 | 64 | 479 |
| D フレームの存在（p と素な長さ） | 1057 | 1065 | 68 | 1067 | 1046 | 1049 |
| E 分解の整数性 | 1049 | 1049 | 64 | 1046 | 1049 | 1047 |
| F つなぎ | 1870 | 1916 | 479 | 1049 | 1047 | 1986 |

## 辞書を使う宣言

直接使う宣言（2）：`New.Parameters.exists_hasNormalForm_jetSeries`（New.Derivatives.Vacuum.Divisibility）、`New.Parameters.norm_jet_jetSeries_le_one`（New.Derivatives.Vacuum.Divisibility）

辞書に依存する宣言の数（逆向きの閉包）：128（New 128）。

| モジュール | 依存する宣言 |
|---|---:|
| New.OneLift.ComparisonOperator.GluingMaps | 33 |
| New.Reduction.ShortAndEnough | 20 |
| New.OneLift.LiftVolumeHeight | 10 |
| New.UpperBound.Divisibility.LocalDivisibility | 7 |
| New.OneLift.HeckeValues.AlgebraicPartIntegrality | 6 |
| New.OneLift.HeckeValues.TwistedValueHeights | 6 |
| Main | 5 |
| New.Derivatives.Vacuum.Divisibility | 5 |
| New.Reduction.OneSidedBound | 4 |
| New.UpperBound.Divisibility.ValuationAtNonSplitPrimes | 4 |
| New.Congruences.Selmer.ClassSums | 4 |
| New.Determinant.AuxiliaryForms.SpanningForms | 4 |
| New.Congruences.FitTwistsExist | 3 |
| New.UpperBound.Divisibility.ValuationAtLevel | 3 |
| New.UpperBound.Kernels.ThetaLiftGauge | 3 |

直接の利用者を使う宣言：

- `New.Parameters.exists_hasNormalForm_jetSeries` ← `New.Parameters.norm_jet_minorProd_jetSeries_le`、`New.Parameters.norm_schurJet_jetSeries_le_of_charges`
- `New.Parameters.norm_jet_jetSeries_le_one` ← `New.Parameters.norm_jet_jetSeries_le_pow`、`New.Rows.norm_modKernelScale_mul_modKernelStdSpace_le_one`
