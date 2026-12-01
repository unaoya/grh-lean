## grh：③ の部品が使う Lib

| 部品 | Lib の宣言 | データの設定を除くと | フォルダ（データの設定を除く） |
|---|---:|---:|---:|
| 勘定 | 156 | 156 | `Lib.General.Algebra`（49）、`Lib.CM.FormalGroup`（29）、`Lib.ClassField.Places`（27）、`Lib.General.NumberTheory`（26）、`Lib.ClassField.GaloisActions`（12）、`Lib.GLn.SchurModule`（7）、`Lib.Adelic.Hecke`（2）、`Lib.ClassField.GaloisCohomology`（2）、`Lib.Weil.ThetaExpansions`（1）、`Lib.General.Topology`（1） |
| 正規形を持つこと | 3053 | 3053 | `Lib.CM.Integrality`（258）、`Lib.Weil.Construction`（258）、`Lib.ClassField.Places`（257）、`Lib.Adelic.FiniteAdeles`（189）、`Lib.Weil.MixedModel`（171）、`Lib.CM.Sigma`（152）、`Lib.General.NumberTheory`（130）、`Lib.Weil.HeisenbergRepresentation`（123）、`Lib.ClassField.GaloisCohomology`（120）、`Lib.Weil.ThetaExpansions`（107） |

正規形を持つことの部品で、New の宣言が直接使う Lib の定理（閉包の大きい順）：

| Lib の定理 | モジュール | 閉包 | 使う New の宣言 |
|---|---:|---:|---:|
| `Space.vacElem_apply_eq_prod_lineTheta` | Lib.Weil.ThetaFunctionals.CanonicalTheta | 1934 | `intVacuum_finVec_eq_prod` |
| `Space.thetaFourierReconstruction_spec` | Lib.Weil.ThetaExpansions.FourierInversion | 1204 | `exists_isResolutionProduct_of_fourierRepresentatives` |
| `Space.weilFourierCoefficient_spec` | Lib.Weil.ThetaExpansions.FourierInversion | 1197 | `exists_intVacuum_eq_sum_of_fourierRepresentatives`、`exists_smul_vac_eq_sum_of_fourierRepresentatives` |
| `Cohomology.upsilon_atUniformizer_eq_neg_one` | Lib.ClassField.Global.CMSplittingCharacters | 1009 | `instWeilDataE` |
| `nonempty_splittingChar` | Lib.ClassField.Global.CMSplittingCharacters | 999 | `instWeilDataE` |
| `Space.range_apply_finVec_eq_range_ratShift_entireTheta` | Lib.Weil.ThetaExpansions.ThetaDictionary | 967 | `vacuumBounds_of_fourierExpansion` |
| `card_representatives_idealLattice` | Lib.Weil.ThetaExpansions.FourierInversion | 953 | `exists_smul_vac_eq_sum_of_fourierRepresentatives` |
| `Space.jet_jetSeries_eq_theta` | Lib.Weil.ThetaExpansions.ThetaJets | 947 | `taylor_line_eq_subst_jetSeries` |
| `Space.entireTheta_rho` | Lib.Weil.ThetaExpansions.ThetaDictionary | 944 | `vacuumBounds_of_fourierExpansion` |
| `Space.jetSeries_apply` | Lib.Weil.ThetaExpansions.ThetaJets | 942 | `jetSeries_mul_eq_rescale` |
| `Space.entireTheta_vacElem_ne_zero` | Lib.Weil.ThetaExpansions.ThetaDictionary | 937 | `exists_isVacuumExpansion`、`exists_isThetaProduct_cmCurve_and_vacuumExpansion` |
| `entireTheta_translate_finiteImage` | Lib.Weil.ThetaExpansions.ThetaJets | 936 | `exists_isResolutionProduct_of_fourierRepresentatives` |
| `Space.entireTheta_eq_integral` | Lib.Weil.Construction.RealThetaFunctions | 936 | `taylor_line_eq_subst_jetSeries` |
| `Space.norm_mul_vacElem_le_one_of_eq_sum` | Lib.Weil.ThetaExpansions.FourierInversion | 935 | `vacuumBounds_of_fourierExpansion` |
| `Space.sum_finHeisenbergOp_apply_eq` | Lib.Weil.ThetaExpansions.FourierInversion | 930 | `vacuumBounds_of_fourierExpansion` |

辞書 `Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`（New.ThetaFunction.Vacuum.StandardDataProducts:555）の閉包：New の宣言 257、Lib の宣言 2759。辞書と、正規形を持つこと（`hasNormalForm_jetSeries_atRoot`）の閉包に入るか：

| 宣言 | 辞書の閉包 | 正規形を持つことの閉包 |
|---|---:|---:|
| 多変数の正規形 `hasNormalForm_atRoot`（定理 5） | — | ○ |
| 一変数の正規形 `CMLattice.exponentAtRoot_spec`（命題 6） | — | ○ |
| フロベニウス合同 `thetaFrobeniusRemainder_spec` | — | ○ |
| 正規形の定義 `HasNormalForm` | — | ○ |
| 一つの曲線の整数性 `twistedTranslateThetaProdQuotient_spec` | ○ | ○ |
| タイトなフレームから恒等の分解 `IsTightFrame.isResolution` | ○ | ○ |
| 真空の展開 `exists_isVacuumExpansion` | ○ | ○ |

辞書は正規形（一変数・多変数・定義）もフロベニウス合同も使わない。正規形を持つことの部品は、辞書と多変数の正規形を組み合わせ、一変数の正規形は多変数の正規形を経由してだけ使う。

