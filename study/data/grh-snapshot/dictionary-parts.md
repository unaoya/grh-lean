# grh：辞書（exists_jetSeries_map_eq_thetaProd_pow_mul）の部品ごとの大きさ

生成：`study/tools/dictionary_parts.py`。辺は全部、補助の証明だけを通る辺は除く。部品の振り分けは Claude の判断。

辞書の閉包：New 0、Lib 3025。部品の閉包の和に入らない宣言（辞書の証明の本体など）：15。

## 主張だけで要る部分と、証明だけで要る部分

主張（型）の閉包：New 0、Lib 2527（主な Lib：AutomorphicTheory.ThetaFunction.CM 304、NumberTheory.NumberFields.ClassField 292、NumberTheory.NumberFields.Adelic 257、AutomorphicTheory.Weil.Construction 203、NumberTheory.NumberFields.General 159、Foundations.LinearAlgebra.General 142、Representations.UnitaryGroups.Adelic 117、AutomorphicTheory.ThetaFunction.Weil 112）。

証明だけで要る部分（閉包 − 主張の閉包）：New 0、Lib 498（主な Lib：Representations.UnitaryGroups.Adelic 174、AutomorphicTheory.ThetaFunction.CM 70、AutomorphicTheory.Weil.MixedModel 58、AutomorphicTheory.ThetaFunction.NumberTheory 44、AutomorphicTheory.ThetaFunction.Bridge 34、AutomorphicTheory.Weil.Construction 30、Foundations.LinearAlgebra.General 25、NumberTheory.NumberFields.Adelic 14、AutomorphicTheory.ThetaFunction.SpaceTheta 10、AutomorphicTheory.Weil.HeisenbergRepresentation 10）。どんな別の証明に変えても、閉包から外せるのはこの部分だけ。

## 部品ごと

| 部品 | 役割 | 根 | 閉包 New | 閉包 Lib | 固有 New | 固有 Lib | 固有の Lib の主なモジュール |
|---|---:|---:|---:|---:|---:|---:|---:|
| A 枠から θ の積の引き戻し | (a) 恒等式：タイトなフレームの一次写像で θ の積を引き戻し、テータ関数にして、ヴェイユのモデルのベクトル F を作る | `exists_isResolutionProduct_of_isTightFrame` | 0 | 2333 | 0 | 1 | AutomorphicTheory.ThetaFunction.IntegralVacuum 1 |
| B 真空の展開（フーリエ反転） | (a) 恒等式＋(b) 係数の整数性：整な真空を F の平行移動の p 整な一次結合に書く | `intVacuum_eq_sum_of_fourierRepresentatives` | 0 | 2845 | 0 | 450 | Representations.UnitaryGroups.Adelic 174、AutomorphicTheory.ThetaFunction.CM 60、AutomorphicTheory.Weil.MixedModel 59、AutomorphicTheory.ThetaFunction.SpaceTheta 38 |
| C 一つの曲線の整数性 | (b) 整数性：θ の平行移動を δ̄ 倍した点で読むと θ^N × 整な級数 | `twistedTranslateThetaProdQuotient_spec` | 0 | 493 | 0 | 0 |  |
| D フレームの存在（p と素な長さ） | (c) と前提：長さが p と素なタイトなフレーム | `isTightFrame_sumElim_inv_pow_orbit` | 0 | 1324 | 0 | 55 | AutomorphicTheory.ThetaFunction.NumberTheory 44、AutomorphicTheory.ThetaFunction.Bridge 5、NumberTheory.CyclotomicTower.NumberTheory 4、NumberTheory.CyclotomicTower.Setting 1 |
| E 分解の整数性 | (c) 恒等の分解 u_j が p の上で整 | `finiteImage_singleCoordDivVector_mem`, `isResolution` | 0 | 1264 | 0 | 4 | AutomorphicTheory.ThetaFunction.Bridge 3、AutomorphicTheory.ThetaFunction.ThetaProducts 1 |
| F つなぎ | 有理点への置き換え、周期への写り、thetaMultiples への所属 | `exists_rho_finiteImage_family_eq_and_mem_integralAfter`, `mul_neg_sum_mul_conj_mem_cmCurve_lattice`, `mem_formsWithIntegralJetQuotient_of_jetSeries_eq_prod`, `finHeisenbergOp_rho_eq_smul` | 0 | 2288 | 0 | 21 | NumberTheory.NumberFields.NumberTheory 7、NumberTheory.NumberFields.Adelic 6、AutomorphicTheory.ThetaFunction.Bridge 5、AutomorphicTheory.ThetaFunction.CM 2 |

## 部品を外したときに辞書の閉包から減る宣言

部品の根に入らないで辞書からたどり直した閉包と、元の閉包の差。根を別の証明に置き換え、その証明が何も使わないとしたときに外れる量の上限の目安。

| 部品 | 減る New | 減る Lib | 減る Lib の主なモジュール |
|---|---:|---:|---:|
| A 枠から θ の積の引き戻し | 0 | 0 |  |
| B 真空の展開（フーリエ反転） | 0 | 2 | AutomorphicTheory.ThetaFunction.Bridge 2 |
| C 一つの曲線の整数性 | 0 | 70 | AutomorphicTheory.ThetaFunction.CM 65、Foundations.PowerSeries.General 4、AutomorphicTheory.ThetaFunction.Bridge 1 |
| D フレームの存在（p と素な長さ） | 0 | 37 | AutomorphicTheory.ThetaFunction.NumberTheory 30、NumberTheory.CyclotomicTower.NumberTheory 4、NumberTheory.CyclotomicTower.Setting 1、AutomorphicTheory.ThetaFunction.Bridge 1、NumberTheory.NumberFields.General 1 |
| E 分解の整数性 | 0 | 2 | AutomorphicTheory.ThetaFunction.Bridge 2 |
| F つなぎ | 0 | 91 | AutomorphicTheory.ThetaFunction.CM 67、NumberTheory.NumberFields.NumberTheory 7、AutomorphicTheory.ThetaFunction.Bridge 7、NumberTheory.NumberFields.Adelic 6、Foundations.PowerSeries.General 4 |

A と B を両方外すと：New 0、Lib 2 減る（主な Lib：AutomorphicTheory.ThetaFunction.Bridge 2）。

## 部品の閉包の重なり（Lib の宣言数）

|  | A | B | C | D | E | F |
|---|---:|---:|---:|---:|---:|---:|
| A 枠から θ の積の引き戻し | 2333 | 2332 | 382 | 1261 | 1253 | 2128 |
| B 真空の展開（フーリエ反転） | 2332 | 2845 | 414 | 1269 | 1254 | 2182 |
| C 一つの曲線の整数性 | 382 | 414 | 493 | 75 | 71 | 493 |
| D フレームの存在（p と素な長さ） | 1261 | 1269 | 75 | 1324 | 1249 | 1258 |
| E 分解の整数性 | 1253 | 1254 | 71 | 1249 | 1264 | 1257 |
| F つなぎ | 2128 | 2182 | 493 | 1258 | 1257 | 2288 |

## 辞書を使う宣言

直接使う宣言（2）：`New.Parameters.hasNormalForm_jetSeries_atRoot`（AutomorphicTheory.ThetaFunction.JetNormalForm）、`New.Parameters.norm_jet_jetSeries_le_one`（AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.VacuumJetBounds）

辞書に依存する宣言の数（逆向きの閉包）：91（New 83）。

| モジュール | 依存する宣言 |
|---|---:|
| New.ThetaLift.PairLifts.AlgebraicPartIntegrality | 10 |
| New.LowerBound.ComparisonOperators.OperatorHeight | 6 |
| Main | 5 |
| New.LowerBound.RegularFamily.Twisting.ClassSums | 4 |
| New.ThetaLift.Kernels.DefiniteKernelSize | 4 |
| New.OneSidedBound | 4 |
| New.LowerBound.HeckeValues.TestFormPairings | 4 |
| New.LowerBound.AuxiliaryForms.SpanningForms | 3 |
| New.LowerBound.ComparisonOperators.GluingMaps | 3 |
| New.UpperBound.Divisibility.RestrictedChainValuation | 3 |
| New.LowerBound.ComparisonOperators.FirstFactorPairings | 3 |
| New.LowerBound.ComparisonOperators.GluingMapBounds | 3 |
| New.LowerBound.RegularFamily.Twisting.LValueSystems | 2 |
| New.UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes | 2 |
| New.LowerBound.AuxiliaryForms.LastPathBounds | 2 |

直接の利用者を使う宣言：

- `New.Parameters.hasNormalForm_jetSeries_atRoot` ← `New.Parameters.norm_schurJet_jetSeries_le_of_charges_factorialLoss`
- `New.Parameters.norm_jet_jetSeries_le_one` ← `New.Parameters.norm_jet_jetSeries_le_pow`、`New.Rows.norm_modKernelScaleAt_mul_modKernelStdSpace_le_one`
