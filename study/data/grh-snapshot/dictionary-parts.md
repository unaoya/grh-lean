# grh：辞書（exists_jetSeries_map_eq_thetaProd_pow_mul）の部品ごとの大きさ

生成：`study/tools/dictionary_parts.py`。辺は全部、補助の証明だけを通る辺は除く。部品の振り分けは Claude の判断。

辞書の閉包：New 269、Lib 2756。部品の閉包の和に入らない宣言（辞書の証明の本体など）：15。

## 主張だけで要る部分と、証明だけで要る部分

主張（型）の閉包：New 165、Lib 2362（主な Lib：Lib.ClassField.Places 250、Lib.Weil.Construction 210、Lib.Adelic.FiniteAdeles 179、Lib.CM.Sigma 149、Lib.Weil.HeisenbergRepresentation 110、Lib.CM.Integrality 109、Lib.Weil.ThetaExpansions 107、Lib.ClassField.GaloisCohomology 104）。

証明だけで要る部分（閉包 − 主張の閉包）：New 104、Lib 394（主な Lib：Lib.Adelic.HermitianIsometries 141、Lib.CM.Integrality 68、Lib.Weil.MixedModel 58、Lib.Weil.Construction 30、Lib.Adelic.Unitary 20、Lib.General.Groups 14、Lib.Adelic.UnitaryArithmetic 13、Lib.General.LinearAlgebra 11、Lib.Weil.HeisenbergRepresentation 10、Lib.Adelic.FiniteAdeles 10）。どんな別の証明に変えても、閉包から外せるのはこの部分だけ。

## 部品ごと

| 部品 | 役割 | 根 | 閉包 New | 閉包 Lib | 固有 New | 固有 Lib | 固有の Lib の主なモジュール |
|---|---:|---:|---:|---:|---:|---:|---:|
| A 枠から θ の積の引き戻し | (a) 恒等式：タイトなフレームの一次写像で θ の積を引き戻し、テータ関数にして、ヴェイユのモデルのベクトル F を作る | `exists_isResolutionProduct_of_isTightFrame` | 109 | 2224 | 1 | 0 |  |
| B 真空の展開（フーリエ反転） | (a) 恒等式＋(b) 係数の整数性：整な真空を F の平行移動の p 整な一次結合に書く | `intVacuum_eq_sum_of_fourierRepresentatives` | 174 | 2671 | 51 | 399 | Lib.Adelic.HermitianIsometries 141、Lib.Weil.MixedModel 59、Lib.CM.ConjugateCurve 34、Lib.Weil.Construction 33 |
| C 一つの曲線の整数性 | (b) 整数性：θ の平行移動を δ̄ 倍した点で読むと θ^N × 整な級数 | `twistedTranslateThetaProdQuotient_spec` | 3 | 490 | 0 | 0 |  |
| D フレームの存在（p と素な長さ） | (c) と前提：長さが p と素なタイトなフレーム | `isTightFrame_sumElim_inv_pow_orbit` | 153 | 1171 | 54 | 1 | Lib.General.NumberTheory 1 |
| E 分解の整数性 | (c) 恒等の分解 u_j が p の上で整 | `finiteImage_singleCoordDivVector_mem`, `isResolution` | 97 | 1167 | 4 | 0 |  |
| F つなぎ | 有理点への置き換え、周期への写り、thetaMultiples への所属 | `exists_rho_finiteImage_family_eq_and_mem_integralAfter`, `mul_neg_sum_mul_conj_mem_cmCurve_lattice`, `mem_formsWithIntegralJetQuotient_of_jetSeries_eq_prod`, `finHeisenbergOp_rho_eq_smul` | 121 | 2167 | 13 | 8 | Lib.Adelic.FiniteAdeles 6、Lib.CM.Integrality 2 |

## 部品を外したときに辞書の閉包から減る宣言

部品の根に入らないで辞書からたどり直した閉包と、元の閉包の差。根を別の証明に置き換え、その証明が何も使わないとしたときに外れる量の上限の目安。

| 部品 | 減る New | 減る Lib | 減る Lib の主なモジュール |
|---|---:|---:|---:|
| A 枠から θ の積の引き戻し | 0 | 0 |  |
| B 真空の展開（フーリエ反転） | 2 | 0 |  |
| C 一つの曲線の整数性 | 1 | 69 | Lib.CM.Integrality 63、Lib.General.Algebra 4、Lib.CM.Sigma 2 |
| D フレームの存在（p と素な長さ） | 36 | 1 | Lib.General.NumberTheory 1 |
| E 分解の整数性 | 2 | 0 |  |
| F つなぎ | 14 | 77 | Lib.CM.Integrality 65、Lib.Adelic.FiniteAdeles 6、Lib.General.Algebra 4、Lib.CM.Sigma 2 |

A と B を両方外すと：New 2、Lib 0 減る（主な Lib：）。

## 部品の閉包の重なり（Lib の宣言数）

|  | A | B | C | D | E | F |
|---|---:|---:|---:|---:|---:|---:|
| A 枠から θ の積の引き戻し | 2224 | 2224 | 382 | 1169 | 1167 | 2036 |
| B 真空の展開（フーリエ反転） | 2224 | 2671 | 414 | 1170 | 1167 | 2083 |
| C 一つの曲線の整数性 | 382 | 414 | 490 | 75 | 71 | 490 |
| D フレームの存在（p と素な長さ） | 1169 | 1170 | 75 | 1171 | 1163 | 1166 |
| E 分解の整数性 | 1167 | 1167 | 71 | 1163 | 1167 | 1165 |
| F つなぎ | 2036 | 2083 | 490 | 1166 | 1165 | 2167 |

## 辞書を使う宣言

直接使う宣言（2）：`New.Parameters.hasNormalForm_jetSeries_atRoot`（New.ThetaFunction.JetNormalForm）、`New.Parameters.norm_jet_jetSeries_le_one`（New.JetEstimates.Divisibility.VacuumJetBounds）

辞書に依存する宣言の数（逆向きの閉包）：91（New 91）。

| モジュール | 依存する宣言 |
|---|---:|
| New.ThetaLift.PairLifts.AlgebraicPartIntegrality | 10 |
| New.LowerBound.ComparisonOperators.OperatorHeight | 6 |
| Main | 5 |
| New.LowerBound.RegularFamily.Twisting.ClassSums | 4 |
| New.ThetaLift.Kernels.DefiniteKernelSize | 4 |
| New.JetEstimates.Divisibility.VacuumJetBounds | 4 |
| New.OneSidedBound | 4 |
| New.LowerBound.HeckeValues.TestFormPairings | 4 |
| New.LowerBound.AuxiliaryForms.SpanningForms | 3 |
| New.LowerBound.ComparisonOperators.GluingMaps | 3 |
| New.UpperBound.Divisibility.RestrictedChainValuation | 3 |
| New.LowerBound.ComparisonOperators.FirstFactorPairings | 3 |
| New.LowerBound.ComparisonOperators.GluingMapBounds | 3 |
| New.ThetaLift.Kernels.SchurJetGauge | 3 |
| New.LowerBound.RegularFamily.Twisting.LValueSystems | 2 |

直接の利用者を使う宣言：

- `New.Parameters.hasNormalForm_jetSeries_atRoot` ← `New.Parameters.norm_schurJet_jetSeries_le_of_charges_factorialLoss`
- `New.Parameters.norm_jet_jetSeries_le_one` ← `New.Parameters.norm_jet_jetSeries_le_pow`、`New.Rows.norm_modKernelScaleAt_mul_modKernelStdSpace_le_one`
