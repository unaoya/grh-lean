## grh：③ の部品が使う Lib

| 部品 | Lib の宣言 | データの設定を除くと | フォルダ（データの設定を除く） |
|---|---:|---:|---:|
| 勘定 | 151 | 96 | `Lib.General.Algebra`（35）、`Lib.CM.FormalGroup`（29）、`Lib.GLn.SchurModule`（16）、`Lib.General.NumberTheory`（10）、`Lib.Cohomology.Etale`（3）、`Lib.CM.Sigma`（1）、`Lib.Weil.Construction`（1）、`Lib.Adelic.Adeles`（1） |
| 正規形を持つこと | 2654 | 2552 | `Lib.Weil.Construction`（469）、`Lib.Adelic.Adeles`（259）、`Lib.ClassField.Places`（237）、`Lib.Weil.MixedModel`（166）、`Lib.CM.Sigma`（155）、`Lib.Adelic.Unitary`（115）、`Lib.ClassField.GaloisCohomology`（109）、`Lib.CM.Integrality`（109）、`Lib.Shimura.ComplexTheta`（99）、`Lib.General.Groups`（76） |

正規形を持つことの部品で、New の宣言が直接使う Lib の定理（閉包の大きい順）：

| Lib の定理 | モジュール | 閉包 | 使う New の宣言 |
|---|---:|---:|---:|
| `Space.vacElem_apply_eq_prod_lineTheta` | Lib.Weil.Construction.CanonicalTheta | 1737 | `intVacuum_finVec_eq_prod` |
| `Space.exists_entireTheta_eq_of_isThetaFunction` | Lib.Weil.Construction.FourierInversion | 1116 | `exists_isResolutionProduct_of_isTightFrame` |
| `Space.exists_fourier_coefficients` | Lib.Weil.Construction.FourierInversion | 1110 | `exists_intVacuum_eq_sum_of_isThetaFunction`、`exists_smul_vac_eq_sum` |
| `Cohomology.upsilon_atUniformizer_eq_neg_one` | Lib.ClassField.Global.CMSplittingCharacters | 928 | `instWeilDataE` |
| `nonempty_splittingChar` | Lib.ClassField.Global.CMSplittingCharacters | 887 | `instWeilDataE` |
| `Space.range_apply_finVec_eq_range_ratShift_entireTheta` | Lib.Weil.Construction.ThetaDictionary | 877 | `exists_mul_vacElem_integral_bounded` |
| `Space.entireTheta_rho` | Lib.Weil.Construction.ThetaDictionary | 854 | `exists_mul_vacElem_integral_bounded` |
| `Space.jet_jetSeries_eq_theta` | Lib.Weil.Construction.ThetaJets | 850 | `taylor_line_eq_subst_jetSeries` |
| `entireTheta_translate_finiteImage` | Lib.Weil.Construction.ThetaJets | 847 | `exists_isResolutionProduct_of_isTightFrame` |
| `Space.jetSeries_apply` | Lib.Weil.Construction.ThetaJets | 845 | `jetSeries_mul_eq_rescale` |
| `Space.entireTheta_eq_integral` | Lib.Weil.MixedModel.RealTheta | 839 | `taylor_line_eq_subst_jetSeries` |
| `Space.norm_mul_vacElem_le_one_of_eq_sum` | Lib.Weil.Construction.FourierInversion | 836 | `exists_mul_vacElem_integral_bounded` |
| `Space.theta_integrated` | Lib.Weil.MixedModel.RealTheta | 831 | `taylor_line_eq_subst_jetSeries` |
| `Space.exists_sum_finHeisenbergOp_apply_eq` | Lib.Weil.Construction.FourierInversion | 831 | `exists_mul_vacElem_integral_bounded` |
| `Space.theta_rho` | Lib.Weil.Construction.AdelicRepresentation | 825 | `norm_iota_apply_le_one`、`exists_intVacuum_eq_sum_of_isThetaFunction` |

辞書 `Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`（New.Derivatives.Vacuum.StandardDataProducts:478）の閉包：New の宣言 218、Lib の宣言 2547。辞書と、正規形を持つこと（`exists_hasNormalForm_jetSeries`）の閉包に入るか：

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

