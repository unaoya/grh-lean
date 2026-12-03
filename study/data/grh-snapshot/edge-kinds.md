# 依存の辺の種類と、star_inequality の下の構造

生成：`study/tools/edge_kinds.py`。材料は `decls.deps.tsv` と、Lean の環境から拾った `decls.choose.tsv`（`choose_uses.lean`）。機械の集計。

辺の種類：**主張**（型に現れる）／**存在を構成に**（定義の値の中で、本体の定理が `choose` で選ばれる）／**定義の中の証明**（定義の値の中の、選ばれない定理。添字の範囲などの証明）／**証明**（それ以外）。

## 1. 辺の数

| 種類 | New → New | New → Lib | Lib → Lib |
|---|---:|---:|---:|
| 主張 | 27880 | 26347 | 224410 |
| 証明 | 22242 | 24939 | 164440 |
| 定義の中の証明 | 723 | 611 | 4470 |
| 存在を構成に | 6 | 0 | 0 |

## 2. 存在定理を選んで作る定義

定義の値の中で、本体の定理が `choose` で選ばれている所。データと性質に分ける整理（型 12）の候補。「主張で使う宣言」は、その定義を主張（型）に含む宣言の数。

| 定義 | モジュール | 選ばれる定理 | 定理のモジュール | 主張で使う宣言 | 定理は枝の頂点か |
|---|---|---|---|---:|---|
| `New.Data.spaceY` | New.AutomorphicForm.Spaces.GradedLiftSpaces | `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` | New.AutomorphicForm.Spaces.GradedLiftSpaces | 170 |  |
| `New.Data.chiM` | New.NumberTheory.Levels.LevelM.ChosenPlaces | `New.Data.exists_char_hasWeight` | New.NumberTheory.Levels.LevelM.ChosenPlaces | 3 |  |
| `New.Data.chiM` | New.NumberTheory.Levels.LevelM.ChosenPlaces | `New.Data.instNumberFieldE` | New.Setting.Data | 3 |  |
| `New.Data.chiZero` | New.NumberTheory.Levels.LevelM.ChosenPlaces | `New.Data.exists_char_hasWeight` | New.NumberTheory.Levels.LevelM.ChosenPlaces | 1 |  |
| `New.Data.chiZero` | New.NumberTheory.Levels.LevelM.ChosenPlaces | `New.Data.instNumberFieldE` | New.Setting.Data | 1 |  |
| `New.Data.conjCongruenceExponent` | New.AutomorphicForm.Levels.TwistLevels | `New.Data.exists_conj_localCongruence_le` | New.AutomorphicForm.Levels.TwistLevels | 1 |  |

Lib の定義の分：0 件（表は `edge-kinds.json`）。

## 3. 見方ごとに、C と A＋B から道具の枝に届くか

New の宣言だけを、その見方の辺でたどる。

`New.star_inequality` が直接使う枝（主な枝）：New.Data.integral_forms_long_of_targetIndexNorm_le（`New.Data.integral_forms_long_of_targetIndexNorm_le`）、New.Data.exists_targetMinorCoordinates_projectedPoincare（`New.Data.exists_targetMinorCoordinates_projectedPoincare`）、シーソー恒等式（`New.Data.seesaw_identity`）、New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top（`New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top`）、New.Data.sum_allowedLoss_mul_log_le（`New.Data.sum_allowedLoss_mul_log_le`）、New.Data.le_finrank_ramifiedSourceForm（`New.Data.le_finrank_ramifiedSourceForm`）、New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le（`New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le`）。各欄は、主な枝それぞれから届くか（○）届かないか（×）を、この順に並べたもの：New.Data.integral_forms_long_of_targetIndexNorm_le／New.Data.exists_targetMinorCoordinates_projectedPoincare／シーソー恒等式／New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top／New.Data.sum_allowedLoss_mul_log_le／New.Data.le_finrank_ramifiedSourceForm／New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le

| 道具の枝 | 全部 | 存在を除く | 定義の中の定理を除く | 仮に整理の案 2 も |
|---|---|---|---|---|
| New.Data.instHasLevelAndSizeBoundsEFilling | ××××××○ | ××××××○ | ××××××○ | ××××××○ |

○＝届く、×＝届かない。

## 4. 見方ごとの、star_inequality の直下の枝

New の宣言だけの部分グラフで、`star_inequality` を根に支配木を作り、直下の枝（New の宣言 10 以上）を出す。

**全部**：New の宣言 3424。枝：New.Data.integral_forms_long_of_targetIndexNorm_le 2001、New.Data.exists_targetMinorCoordinates_projectedPoincare 268、シーソー恒等式 147、New.Data.instHasLevelAndSizeBoundsEFilling 50、New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top 34、New.Data.sum_allowedLoss_mul_log_le 24、`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` 14、New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le 11、New.Data.le_finrank_ramifiedSourceForm 11、`New.Data.trace_heckeOnGood_eq` 10。枝の外（共有と小さい枝）：853

**存在を除く**：New の宣言 3424。枝：New.Data.integral_forms_long_of_targetIndexNorm_le 2001、New.Data.exists_targetMinorCoordinates_projectedPoincare 268、シーソー恒等式 147、New.Data.instHasLevelAndSizeBoundsEFilling 50、New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top 34、New.Data.sum_allowedLoss_mul_log_le 24、`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` 14、New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le 11、New.Data.le_finrank_ramifiedSourceForm 11、`New.Data.trace_heckeOnGood_eq` 10。枝の外（共有と小さい枝）：853

**定義の中の定理を除く**：New の宣言 3388。枝：New.Data.integral_forms_long_of_targetIndexNorm_le 1999、New.Data.exists_targetMinorCoordinates_projectedPoincare 265、シーソー恒等式 147、New.Data.instHasLevelAndSizeBoundsEFilling 51、New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top 34、New.Data.sum_allowedLoss_mul_log_le 24、`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` 14、New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le 13、New.Data.le_finrank_ramifiedSourceForm 11、`New.Data.trace_heckeOnGood_eq` 10。枝の外（共有と小さい枝）：819

**仮に整理の案 2 も**：New の宣言 3388。枝：New.Data.integral_forms_long_of_targetIndexNorm_le 1999、New.Data.exists_targetMinorCoordinates_projectedPoincare 265、シーソー恒等式 147、New.Data.instHasLevelAndSizeBoundsEFilling 51、New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top 34、New.Data.sum_allowedLoss_mul_log_le 24、`New.Data.IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` 14、New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le 13、New.Data.le_finrank_ramifiedSourceForm 11、`New.Data.trace_heckeOnGood_eq` 10。枝の外（共有と小さい枝）：819

## 5. 枝の頂点を、外から直接使う定理

「存在を除く」見方で、枝の外の New の定理が、道具の枝の頂点を証明で直接使っている所。主張が小さい（主張に現れる本体の宣言が少ない）ものは、小さな事実を重い定理で示している候補（例：`finrank_rows_ne_zero`）。

| 使う定理 | モジュール | 使う枝の頂点 | 主張に現れる本体の宣言 |
|---|---|---|---:|
| `New.Data.hasAmplitudeBlocks_scaledPoincare` | New.BesselPoincare.AmplitudeBlocks | New.Data.instHasLevelAndSizeBoundsEFilling | 24 |
| `New.Data.isNearIsometry_e₀_comp_scaledPoincare` | New.BesselPoincare.NearIsometry | New.Data.instHasLevelAndSizeBoundsEFilling | 46 |
| `New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` | New.MainInequality.Application.SecondMoment | New.Data.instHasLevelAndSizeBoundsEFilling | 48 |

