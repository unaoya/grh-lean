## grh：③ の部品が使う Lib

| 部品 | Lib の宣言 | データの設定を除くと | フォルダ（データの設定を除く） |
|---|---:|---:|---:|
| 勘定 | 154 | 97 | `Lib.General.Algebra`（42）、`Lib.CM.FormalGroup`（29）、`Lib.GLn.SchurModule`（12）、`Lib.General.NumberTheory`（11）、`Lib.Weil.Construction`（1）、`Lib.Cohomology.Etale`（1）、`Lib.Adelic.Hecke`（1） |
| 正規形を持つこと | 2824 | 2821 | `Lib.Weil.Construction`（479）、`Lib.Adelic.Adeles`（280）、`Lib.ClassField.Places`（255）、`Lib.Weil.MixedModel`（171）、`Lib.CM.Sigma`（152）、`Lib.CM.Integrality`（117）、`Lib.Adelic.Unitary`（117）、`Lib.ClassField.GaloisCohomology`（115）、`Lib.General.LinearAlgebra`（104）、`Lib.General.NumberTheory`（100） |

正規形を持つことの部品で、New の宣言が直接使う Lib の定理（閉包の大きい順）：

| Lib の定理 | モジュール | 閉包 | 使う New の宣言 |
|---|---:|---:|---:|
| `Space.vacElem_apply_eq_prod_lineTheta` | Lib.Weil.Construction.CanonicalTheta | 1877 | `intVacuum_finVec_eq_prod` |
| `Space.thetaFourierReconstruction_spec` | Lib.Weil.Construction.FourierInversion | 1199 | `exists_isResolutionProduct_of_isTightFrame` |
| `Space.weilFourierCoefficient_spec` | Lib.Weil.Construction.FourierInversion | 1192 | `exists_intVacuum_eq_sum_of_isThetaFunction`、`exists_smul_vac_eq_sum` |
| `Cohomology.upsilon_atUniformizer_eq_neg_one` | Lib.ClassField.Global.CMSplittingCharacters | 976 | `instWeilDataE` |
| `nonempty_splittingChar` | Lib.ClassField.Global.CMSplittingCharacters | 963 | `instWeilDataE` |
| `Space.range_apply_finVec_eq_range_ratShift_entireTheta` | Lib.Weil.Construction.ThetaDictionary | 962 | `vacuumBoundConst_spec` |
| `card_representatives_idealLattice` | Lib.Weil.Construction.FourierInversion | 948 | `exists_smul_vac_eq_sum` |
| `Space.jet_jetSeries_eq_theta` | Lib.Weil.Construction.ThetaJets | 942 | `taylor_line_eq_subst_jetSeries` |
| `Space.entireTheta_rho` | Lib.Weil.Construction.ThetaDictionary | 939 | `vacuumBoundConst_spec` |
| `Space.jetSeries_apply` | Lib.Weil.Construction.ThetaJets | 937 | `jetSeries_mul_eq_rescale` |
| `Space.entireTheta_vacElem_ne_zero` | Lib.Weil.Construction.ThetaDictionary | 932 | `exists_isResolutionProduct_of_isTightFrame` |
| `entireTheta_translate_finiteImage` | Lib.Weil.Construction.ThetaJets | 931 | `exists_isResolutionProduct_of_isTightFrame` |
| `Space.entireTheta_eq_integral` | Lib.Weil.MixedModel.RealTheta | 931 | `taylor_line_eq_subst_jetSeries` |
| `Space.norm_mul_vacElem_le_one_of_eq_sum` | Lib.Weil.Construction.FourierInversion | 930 | `vacuumBoundConst_spec` |
| `Space.exists_sum_finHeisenbergOp_apply_eq` | Lib.Weil.Construction.FourierInversion | 926 | `vacuumBoundConst_spec` |

辞書 `Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`（New.Derivatives.Vacuum.StandardDataProducts:532）の閉包：New の宣言 246、Lib の宣言 2714。辞書と、正規形を持つこと（`exists_hasNormalForm_jetSeries`）の閉包に入るか：

| 宣言 | 辞書の閉包 | 正規形を持つことの閉包 |
|---|---:|---:|
| 多変数の正規形 `exists_hasNormalForm`（定理 5） | — | ○ |
| 一変数の正規形 `CMLattice.exists_exponent_tsum`（命題 6） | — | ○ |
| フロベニウス合同 `thetaFrobeniusRemainder_spec` | — | ○ |
| 正規形の定義 `HasNormalForm` | — | ○ |
| 一つの曲線の整数性 `twistedTranslateThetaProdQuotient_spec` | ○ | ○ |
| タイトなフレームから恒等の分解 `IsTightFrame.isResolution` | ○ | ○ |
| 真空の展開 `exists_isVacuumExpansion` | ○ | ○ |

辞書は正規形（一変数・多変数・定義）もフロベニウス合同も使わない。正規形を持つことの部品は、辞書と多変数の正規形を組み合わせ、一変数の正規形は多変数の正規形を経由してだけ使う。

