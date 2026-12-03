# 依存の辺の種類と、star_inequality の下の構造

生成：`study/tools/edge_kinds.py`。材料は `decls.deps.tsv` と、Lean の環境から拾った `decls.choose.tsv`（`choose_uses.lean`）。機械の集計。

辺の種類：**主張**（型に現れる）／**存在を構成に**（定義の値の中で、本体の定理が `choose` で選ばれる）／**定義の中の証明**（定義の値の中の、選ばれない定理。添字の範囲などの証明）／**証明**（それ以外）。

## 1. 辺の数

| 種類 | New → New | New → Lib | Lib → Lib |
|---|---:|---:|---:|
| 主張 | 43881 | 27790 | 206012 |
| 証明 | 33092 | 27736 | 150319 |
| 定義の中の証明 | 976 | 805 | 3952 |
| 存在を構成に | 10 | 3 | 69 |

## 2. 存在定理を選んで作る定義

定義の値の中で、本体の定理が `choose` で選ばれている所。データと性質に分ける整理（型 12）の候補。「主張で使う宣言」は、その定義を主張（型）に含む宣言の数。

| 定義 | モジュール | 選ばれる定理 | 定理のモジュール | 主張で使う宣言 | 定理は枝の頂点か |
|---|---|---|---|---:|---|
| `New.Data.spaceY` | New.AutomorphicForm.Spaces.GradedLiftSpaces | `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` | New.AutomorphicForm.Spaces.GradedLiftSpaces | 170 |  |
| `New.Parameters.cmCurve` | New.ThetaFunction.CMConstants.CMCurve | `New.Parameters.instPrimeSevenModEight` | New.Setting.Parameters.FieldTower | 27 |  |
| `New.Parameters.cmCurve` | New.ThetaFunction.CMConstants.CMCurve | `New.QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal` | Lib.CM.Integrality.GoodReduction | 27 |  |
| `New.Parameters.vacuumScale` | New.ThetaFunction.SpaceTheta.VacuumData | `New.Parameters.vacuumBoundConst_spec` | New.ThetaFunction.SpaceTheta.VacuumData | 22 |  |
| `New.Parameters.cmPeriod` | New.ThetaFunction.CMConstants.CMCurve | `New.Parameters.cmCurve` | New.ThetaFunction.CMConstants.CMCurve | 14 |  |
| `New.Parameters.cmPeriod` | New.ThetaFunction.CMConstants.CMCurve | `New.Parameters.instPrimeSevenModEight` | New.Setting.Parameters.FieldTower | 14 |  |
| `New.Parameters.cmPeriod` | New.ThetaFunction.CMConstants.CMCurve | `New.QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal` | Lib.CM.Integrality.GoodReduction | 14 |  |
| `New.Data.chiM` | New.NumberTheory.Levels.LevelM.ChosenPlaces | `New.Data.exists_char_hasWeight` | New.NumberTheory.Levels.LevelM.ChosenPlaces | 3 |  |
| `New.Data.chiM` | New.NumberTheory.Levels.LevelM.ChosenPlaces | `New.Data.instNumberFieldE` | New.Setting.Data | 3 |  |
| `New.Parameters.chowlaSelbergUnit` | New.ThetaFunction.JetScale.Periods | `New.CMLattice.chowla_selberg` | Lib.CM.ChowlaSelberg | 2 |  |
| `New.Parameters.chowlaSelbergUnit` | New.ThetaFunction.JetScale.Periods | `New.Parameters.instPrimeSevenModEight` | New.Setting.Parameters.FieldTower | 2 |  |
| `New.Data.chiZero` | New.NumberTheory.Levels.LevelM.ChosenPlaces | `New.Data.exists_char_hasWeight` | New.NumberTheory.Levels.LevelM.ChosenPlaces | 1 |  |
| `New.Data.chiZero` | New.NumberTheory.Levels.LevelM.ChosenPlaces | `New.Data.instNumberFieldE` | New.Setting.Data | 1 |  |
| `New.Data.conjCongruenceExponent` | New.AutomorphicForm.Levels.TwistLevels | `New.Data.exists_conj_localCongruence_le` | New.AutomorphicForm.Levels.TwistLevels | 1 |  |

Lib の定義の分：92 件（表は `edge-kinds.json`）。

## 3. 見方ごとに、C と A＋B から道具の枝に届くか

New の宣言だけを、その見方の辺でたどる。

`New.star_inequality` が直接使う枝（主な枝）：New.Data.integral_forms_long_of_targetIndexNorm_le（`New.Data.integral_forms_long_of_targetIndexNorm_le`）、シーソー恒等式（`New.Data.seesaw_identity`）、New.Data.exists_targetMinorCoordinates_projectedPoincare（`New.Data.exists_targetMinorCoordinates_projectedPoincare`）、New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top（`New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top`）、New.Data.sum_allowedLoss_mul_log_le（`New.Data.sum_allowedLoss_mul_log_le`）、New.Data.le_finrank_ramifiedSourceForm（`New.Data.le_finrank_ramifiedSourceForm`）、New.exists_few_translates_finrank_map_ge（`New.exists_few_translates_finrank_map_ge`）、New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le（`New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le`）、New.Data.compositeLiftLogError_le_errorUnit（`New.Data.compositeLiftLogError_le_errorUnit`）。各欄は、主な枝それぞれから届くか（○）届かないか（×）を、この順に並べたもの：New.Data.integral_forms_long_of_targetIndexNorm_le／シーソー恒等式／New.Data.exists_targetMinorCoordinates_projectedPoincare／New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top／New.Data.sum_allowedLoss_mul_log_le／New.Data.le_finrank_ramifiedSourceForm／New.exists_few_translates_finrank_map_ge／New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le／New.Data.compositeLiftLogError_le_errorUnit

| 道具の枝 | 全部 | 存在を除く | 定義の中の定理を除く | 仮に整理の案 2 も |
|---|---|---|---|---|
| New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | ○×××××××× | ○×××××××× | ○×××××××× | ○×××××××× |
| New.Parameters.hasNormalForm_atRoot | ○×○×××××× | ○×○×××××× | ○×○×××××× | ○×○×××××× |
| New.DiscreteSeries.IsSteep.stationaryMatrices_spec | ○×××××××× | ○×××××××× | ○×××××××× | ○×××××××× |
| New.Data.instHasLevelAndSizeBoundsEFilling | ×××××××○× | ×××××××○× | ×××××××○× | ×××××××○× |

○＝届く、×＝届かない。

## 4. 見方ごとの、star_inequality の直下の枝

New の宣言だけの部分グラフで、`star_inequality` を根に支配木を作り、直下の枝（New の宣言 10 以上）を出す。

**全部**：New の宣言 5633。枝：New.Data.integral_forms_long_of_targetIndexNorm_le 2805、シーソー恒等式 488、New.Data.exists_targetMinorCoordinates_projectedPoincare 449、New.Parameters.hasNormalForm_atRoot 58、New.Data.instHasLevelAndSizeBoundsEFilling 50、New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top 37、`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` 37、New.exists_few_translates_finrank_map_ge 26、New.Data.sum_allowedLoss_mul_log_le 26、`New.Parameters.norm_jet_le_of_isVacuumCombination` 21、`New.Parameters.norm_jet_jetSeries_le_one` 20、`New.Parameters.pairedOrbitLength_spec` 20、New.Data.le_finrank_ramifiedSourceForm 16、`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` 16、`New.Parameters.exists_isJetConjugation` 13、`New.Data.trace_heckeOnGood_eq` 12、`New.CMLattice.negLogThetaFrobeniusQuotient_spec` 12、New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le 11、`New.Data.mainAmount_nonneg` 11、`New.CMLattice.exponentCongruenceCoeff_spec` 11、New.Data.compositeLiftLogError_le_errorUnit 11、`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` 11、`New.Data.card_stdClasses_le_exp_mul_log` 10、`New.Parameters.instWeilDataE` 10。枝の外（共有と小さい枝）：1451

**存在を除く**：New の宣言 5633。枝：New.Data.integral_forms_long_of_targetIndexNorm_le 2805、シーソー恒等式 488、New.Data.exists_targetMinorCoordinates_projectedPoincare 449、New.Parameters.hasNormalForm_atRoot 58、New.Data.instHasLevelAndSizeBoundsEFilling 50、New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top 37、`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` 37、New.exists_few_translates_finrank_map_ge 26、New.Data.sum_allowedLoss_mul_log_le 26、`New.Parameters.norm_jet_le_of_isVacuumCombination` 21、`New.Parameters.norm_jet_jetSeries_le_one` 20、`New.Parameters.pairedOrbitLength_spec` 20、New.Data.le_finrank_ramifiedSourceForm 16、`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` 16、`New.Parameters.exists_isJetConjugation` 13、`New.Data.trace_heckeOnGood_eq` 12、`New.CMLattice.negLogThetaFrobeniusQuotient_spec` 12、New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le 11、`New.Data.mainAmount_nonneg` 11、`New.CMLattice.exponentCongruenceCoeff_spec` 11、New.Data.compositeLiftLogError_le_errorUnit 11、`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` 11、`New.Data.card_stdClasses_le_exp_mul_log` 10、`New.Parameters.instWeilDataE` 10。枝の外（共有と小さい枝）：1451

**定義の中の定理を除く**：New の宣言 5549。枝：New.Data.integral_forms_long_of_targetIndexNorm_le 2790、シーソー恒等式 482、New.Data.exists_targetMinorCoordinates_projectedPoincare 444、New.Parameters.hasNormalForm_atRoot 95、New.Data.instHasLevelAndSizeBoundsEFilling 51、New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top 37、`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` 35、New.exists_few_translates_finrank_map_ge 26、New.Data.sum_allowedLoss_mul_log_le 26、`New.Parameters.norm_jet_le_of_isVacuumCombination` 21、`New.Parameters.pairedOrbitLength_spec` 21、`New.Parameters.norm_jet_jetSeries_le_one` 20、`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` 17、New.Data.le_finrank_ramifiedSourceForm 16、`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` 16、New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le 13、`New.Parameters.exists_isJetConjugation` 13、`New.Data.trace_heckeOnGood_eq` 12、`New.Data.mainAmount_nonneg` 11、New.Data.compositeLiftLogError_le_errorUnit 11、`New.Data.lowerChain_principalRep` 10、`New.Data.card_stdClasses_le_exp_mul_log` 10。枝の外（共有と小さい枝）：1371

**仮に整理の案 2 も**：New の宣言 5549。枝：New.Data.integral_forms_long_of_targetIndexNorm_le 2790、シーソー恒等式 482、New.Data.exists_targetMinorCoordinates_projectedPoincare 444、New.Parameters.hasNormalForm_atRoot 95、New.Data.instHasLevelAndSizeBoundsEFilling 51、New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top 37、`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` 35、New.exists_few_translates_finrank_map_ge 26、New.Data.sum_allowedLoss_mul_log_le 26、`New.Parameters.norm_jet_le_of_isVacuumCombination` 21、`New.Parameters.pairedOrbitLength_spec` 21、`New.Parameters.norm_jet_jetSeries_le_one` 20、`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` 17、New.Data.le_finrank_ramifiedSourceForm 16、`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` 16、New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le 13、`New.Parameters.exists_isJetConjugation` 13、`New.Data.trace_heckeOnGood_eq` 12、`New.Data.mainAmount_nonneg` 11、New.Data.compositeLiftLogError_le_errorUnit 11、`New.Data.lowerChain_principalRep` 10、`New.Data.card_stdClasses_le_exp_mul_log` 10。枝の外（共有と小さい枝）：1371

## 5. 枝の頂点を、外から直接使う定理

「存在を除く」見方で、枝の外の New の定理が、道具の枝の頂点を証明で直接使っている所。主張が小さい（主張に現れる本体の宣言が少ない）ものは、小さな事実を重い定理で示している候補（例：`finrank_rows_ne_zero`）。

| 使う定理 | モジュール | 使う枝の頂点 | 主張に現れる本体の宣言 |
|---|---|---|---:|
| `New.DiscreteSeries.IsSteep.stationaryMatrices_even` | New.DiscreteSeries.StationaryPeriod | New.DiscreteSeries.IsSteep.stationaryMatrices_spec | 7 |
| `New.DiscreteSeries.IsSteep.stationaryPeriodPoint_spec` | New.DiscreteSeries.StationaryPeriod | New.DiscreteSeries.IsStationary.period_lower_bound_of_surjective | 11 |
| `New.Data.hasAmplitudeBlocks_scaledPoincare` | New.BesselPoincare.AmplitudeBlocks | New.Data.instHasLevelAndSizeBoundsEFilling | 24 |
| `New.IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot` | New.JetEstimates.Sharpness.ResolutionForms | New.Parameters.hasNormalForm_atRoot | 33 |
| `New.Parameters.hasNormalForm_jetSeries_atRoot` | New.ThetaFunction.JetNormalForm | New.Parameters.hasNormalForm_atRoot | 33 |
| `New.Data.isNearIsometry_e₀_comp_scaledPoincare` | New.BesselPoincare.NearIsometry | New.Data.instHasLevelAndSizeBoundsEFilling | 46 |
| `New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` | New.MainInequality.Application.SecondMoment | New.Data.instHasLevelAndSizeBoundsEFilling | 48 |

