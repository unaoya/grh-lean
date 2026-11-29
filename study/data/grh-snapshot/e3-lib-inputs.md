## grh：③ の部品が使う Lib

| 部品 | Lib の宣言 | データの設定を除くと | フォルダ（データの設定を除く） |
|---|---:|---:|---:|
| 勘定 | 152 | 97 | `Lib.General.Algebra`（42）、`Lib.CM.FormalGroup`（29）、`Lib.GLn.SchurModule`（12）、`Lib.General.NumberTheory`（11）、`Lib.Cohomology.Etale`（1）、`Lib.Adelic.Hecke`（1）、`Lib.Weil.Construction`（1） |
| 正規形を持つこと | 2727 | 2625 | `Lib.Weil.Construction`（476）、`Lib.Adelic.Adeles`（262）、`Lib.ClassField.Places`（230）、`Lib.Weil.MixedModel`（169）、`Lib.CM.Sigma`（151）、`Lib.CM.Integrality`（116）、`Lib.Adelic.Unitary`（113）、`Lib.ClassField.GaloisCohomology`（107）、`Lib.General.LinearAlgebra`（103）、`Lib.Shimura.ComplexTheta`（90） |

正規形を持つことの部品で、New の宣言が直接使う Lib の定理（閉包の大きい順）：

| Lib の定理 | モジュール | 閉包 | 使う New の宣言 |
|---|---:|---:|---:|
| `Space.vacElem_apply_eq_prod_lineTheta` | Lib.Weil.Construction.CanonicalTheta | 1810 | `intVacuum_finVec_eq_prod` |
| `Space.exists_entireTheta_eq_of_isThetaFunction` | Lib.Weil.Construction.FourierInversion | 1177 | `exists_isResolutionProduct_of_isTightFrame` |
| `Space.exists_fourier_coefficients` | Lib.Weil.Construction.FourierInversion | 1171 | `exists_intVacuum_eq_sum_of_isThetaFunction`、`exists_smul_vac_eq_sum` |
| `Cohomology.upsilon_atUniformizer_eq_neg_one` | Lib.ClassField.Global.CMSplittingCharacters | 940 | `instWeilDataE` |
| `Space.range_apply_finVec_eq_range_ratShift_entireTheta` | Lib.Weil.Construction.ThetaDictionary | 938 | `vacuumBoundConst_spec` |
| `Space.jet_jetSeries_eq_theta` | Lib.Weil.Construction.ThetaJets | 918 | `taylor_line_eq_subst_jetSeries` |
| `Space.entireTheta_rho` | Lib.Weil.Construction.ThetaDictionary | 915 | `vacuumBoundConst_spec` |
| `Space.jetSeries_apply` | Lib.Weil.Construction.ThetaJets | 913 | `jetSeries_mul_eq_rescale` |
| `entireTheta_translate_finiteImage` | Lib.Weil.Construction.ThetaJets | 908 | `exists_isResolutionProduct_of_isTightFrame` |
| `Space.entireTheta_eq_integral` | Lib.Weil.MixedModel.RealTheta | 907 | `taylor_line_eq_subst_jetSeries` |
| `Space.norm_mul_vacElem_le_one_of_eq_sum` | Lib.Weil.Construction.FourierInversion | 904 | `vacuumBoundConst_spec` |
| `nonempty_splittingChar` | Lib.ClassField.Global.CMSplittingCharacters | 904 | `instWeilDataE` |
| `Space.exists_sum_finHeisenbergOp_apply_eq` | Lib.Weil.Construction.FourierInversion | 899 | `vacuumBoundConst_spec` |
| `Space.theta_integrated` | Lib.Weil.MixedModel.RealTheta | 899 | `taylor_line_eq_subst_jetSeries` |
| `Space.theta_rho` | Lib.Weil.Construction.AdelicRepresentation | 893 | `norm_iota_apply_le_one`、`exists_intVacuum_eq_sum_of_isThetaFunction` |

辞書 `Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`（New.Derivatives.Vacuum.StandardDataProducts:516）の閉包：New の宣言 245、Lib の宣言 2619。辞書と、正規形を持つこと（`exists_hasNormalForm_jetSeries`）の閉包に入るか：

| 宣言 | 辞書の閉包 | 正規形を持つことの閉包 |
|---|---:|---:|
| 多変数の正規形 `exists_hasNormalForm`（定理 5） | — | ○ |
| 一変数の正規形 `CMLattice.exists_exponent_tsum`（命題 6） | — | ○ |
| フロベニウス合同 `exists_rescale_theta_eq_pow_mul_one_add_smul` | — | ○ |
| 正規形の定義 `HasNormalForm` | — | ○ |
| 一つの曲線の整数性 `exists_prod_twistedTranslate_eq_thetaProd_mul` | ○ | ○ |
| タイトなフレームから恒等の分解 `IsTightFrame.isResolution` | ○ | ○ |
| 真空の展開 `exists_isVacuumExpansion` | ○ | ○ |

辞書は正規形（一変数・多変数・定義）もフロベニウス合同も使わない。正規形を持つことの部品は、辞書と多変数の正規形を組み合わせ、一変数の正規形は多変数の正規形を経由してだけ使う。

