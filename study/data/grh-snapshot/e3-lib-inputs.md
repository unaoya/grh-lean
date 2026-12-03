## grh：③ の部品が使う Lib

| 部品 | Lib の宣言 | データの設定を除くと | フォルダ（データの設定を除く） |
|---|---:|---:|---:|
| 勘定 | 276 | 276 | `AutomorphicTheory.ThetaFunction.JetEstimates`（61）、`NumberTheory.NumberFields.ClassField`（41）、`Foundations.PowerSeries.General`（39）、`NumberTheory.NumberFields.General`（35）、`NumberTheory.CyclotomicTower.Setting`（32）、`AutomorphicTheory.ThetaFunction.CM`（19）、`AutomorphicTheory.ThetaFunction.General`（19）、`Foundations.LinearAlgebra.NumberTheory`（8）、`Representations.SchurModule.General`（7）、`Representations.SchurModule.YoungDiagram`（6） |
| 正規形を持つこと | 3387 | 3387 | `AutomorphicTheory.ThetaFunction.CM`（573）、`NumberTheory.NumberFields.ClassField`（299）、`Representations.UnitaryGroups.Adelic`（293）、`NumberTheory.NumberFields.Adelic`（272）、`AutomorphicTheory.Weil.Construction`（233）、`NumberTheory.NumberFields.General`（198）、`Foundations.LinearAlgebra.General`（167）、`AutomorphicTheory.Weil.HeisenbergRepresentation`（120）、`AutomorphicTheory.ThetaFunction.Weil`（116）、`NumberTheory.ClassField.GaloisCohomology`（104） |

正規形を持つことの部品で、New の宣言が直接使う Lib の定理（閉包の大きい順）：

| Lib の定理 | モジュール | 閉包 | 使う New の宣言 |
|---|---:|---:|---:|
| `CyclotomicTower.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` | AutomorphicTheory.ThetaFunction.JetNormalForm | 3025 | `hasNormalForm_jetSeries_atRoot` |
| `CyclotomicTower.Parameters.norm_iota_periodFactor_eq_one` | AutomorphicTheory.ThetaFunction.JetScale.Periods | 1824 | `hasNormalForm_jetSeries_atRoot` |
| `CyclotomicTower.Parameters.isIntegralAbove_of_finiteImage_mem` | AutomorphicTheory.ThetaFunction.JetNormalForm | 1252 | `hasNormalForm_jetSeries_atRoot` |
| `CyclotomicTower.Parameters.hasNormalForm_atRoot` | AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm | 1085 | `hasNormalForm_jetSeries_atRoot` |
| `UnitaryGroups.Space.jetSeries_mul_eq_rescale` | AutomorphicTheory.ThetaFunction.SpaceTheta.JetLines | 949 | `hasNormalForm_jetSeries_atRoot` |
| `ThetaFunction.CMLattice.scaledFormalSeries_spec` | AutomorphicTheory.ThetaFunction.CM.FormalGroup.FormalParameter | 673 | `hasNormalForm_jetSeries_atRoot` |
| `ThetaFunction.HasNormalForm.rescale` | AutomorphicTheory.ThetaFunction.General.CouplingNormalForm | 26 | `hasNormalForm_jetSeries_atRoot` |
| `CyclotomicTower.Parameters.chiK_eq_one_of_dvd` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower | 19 | `hasNormalForm_jetSeries_atRoot` |
| `CyclotomicTower.Parameters.instNumberFieldE` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower | 12 | `hasNormalForm_jetSeries_atRoot` |
| `CyclotomicTower.Parameters.instPrimeSevenModEight` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower | 7 | `hasNormalForm_jetSeries_atRoot` |
| `NumberFields.CMType.toNumberField` | NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings | 3 | `hasNormalForm_jetSeries_atRoot` |
| `NumberFields.PrimeSevenModEight.toFact` | NumberTheory.NumberFields.General.NumberTheory.ImaginaryQuadraticField | 2 | `hasNormalForm_jetSeries_atRoot` |
| `ThetaFunction.map_rescale` | AutomorphicTheory.ThetaFunction.General.LinearSubstitution | 1 | `hasNormalForm_jetSeries_atRoot` |

辞書 `CyclotomicTower.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`（AutomorphicTheory.ThetaFunction.JetNormalForm:28）の閉包：New の宣言 1、Lib の宣言 3025。辞書と、正規形を持つこと（`hasNormalForm_jetSeries_atRoot`）の閉包に入るか：

| 宣言 | 辞書の閉包 | 正規形を持つことの閉包 |
|---|---:|---:|
| 多変数の正規形 `hasNormalForm_atRoot`（定理 5） | — | ○ |
| 一変数の正規形 `CMLattice.exponentAtRoot_spec`（命題 6） | — | ○ |
| フロベニウス合同 `thetaRescaleQuotientSubOneDivPrime_spec` | — | ○ |
| 正規形の定義 `HasNormalForm` | — | ○ |
| 一つの曲線の整数性 `twistedTranslateThetaProdQuotient_spec` | ○ | ○ |
| タイトなフレームから恒等の分解 `IsTightFrame.isResolution` | ○ | ○ |
| 真空の展開 `isVacuumExpansion_of_fourierRepresentatives` | ○ | ○ |

辞書は正規形（一変数・多変数・定義）もフロベニウス合同も使わない。正規形を持つことの部品は、辞書と多変数の正規形を組み合わせ、一変数の正規形は多変数の正規形を経由してだけ使う。

