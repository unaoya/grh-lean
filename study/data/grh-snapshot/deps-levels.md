# 依存の三つの水準の突き合わせ：`study/data/grh-snapshot/decls`

生成：`study/tools/deps_levels.py`。材料は `dump_decls.lean` の生の出力（`modules.tsv`、`deps.tsv`）。機械の集計。

## 1. 宣言の依存は、import の推移閉包に入っているか

- 宣言の辺から作ったモジュールの組：25687。import の推移閉包の組：256280（宣言で実際に使われる組の割合 10.0%）
- 閉包の外の組：1（0 でなければ材料の誤り）

## 2. 直接の import の分類（ファイルの水準）

直接の import（本体どうし）：5039

| 分類 | 本数 | 割合 |
|---|---:|---:|
| 直接使う | 3237 | 64.2% |
| 経由で要る | 229 | 4.5% |
| 要らない候補 | 1573 | 31.2% |

「要らない候補」は、宣言の依存からは要らないが、記法・属性・`simp` の集合・インスタンスのためかもしれない。`lake shake` で確かめる前の候補。

要らない候補の多いフォルダ（import する側）：`New.LowerBound` 374、`New.ThetaLift` 360、`New.AutomorphicForm` 242、`AutomorphicTheory.ThetaLift` 116、`KeyTheorems.PoincareMap` 107、`KeyTheorems.GoodTwists` 42、`AutomorphicTheory.ThetaFunction` 41、`New.UpperBound` 34、`AutomorphicTheory.AutomorphicForm` 29、`GaloisRepresentations.Existence` 28

## 3. ディレクトリの水準

- フォルダ（2 段目）：39。import から作ったフォルダの辺：346。宣言から作った辺：396
- import にだけある辺（その import を通って宣言を直接は使わない）：29。宣言にだけある辺（直接の import は無く、推移的に届いて使う）：79
- 輪（2 つ以上のフォルダの強連結成分）：import の水準 1、宣言の水準 1
    - import：26 フォルダ：`AutomorphicTheory.AutomorphicForm`、`AutomorphicTheory.ThetaFunction`、`AutomorphicTheory.ThetaLift`、`AutomorphicTheory.Weil`、`Foundations.Analysis`、`Foundations.LinearAlgebra`、`Foundations.PowerSeries`、`GaloisRepresentations.Existence`、`GaloisRepresentations.PadicHodge`、`GaloisRepresentations.Selmer`、`KeyTheorems.Exchange`、`KeyTheorems.HeckeColength`、`KeyTheorems.PoincareMap`、`New.AutomorphicForm`、`New.JetEstimates`、`New.NumberTheory`、`New.Setting`、`New.YoungDiagram`、`NumberTheory.ClassField`、`NumberTheory.CyclotomicTower`、`NumberTheory.NumberFields`、`NumberTheory.ProductFormula`、`Representations.DiscreteSeries`、`Representations.FiniteGL`、`Representations.SchurModule`、`Representations.UnitaryGroups`
    - 宣言：26 フォルダ：`AutomorphicTheory.AutomorphicForm`、`AutomorphicTheory.ThetaFunction`、`AutomorphicTheory.ThetaLift`、`AutomorphicTheory.Weil`、`Foundations.Analysis`、`Foundations.LinearAlgebra`、`Foundations.PowerSeries`、`GaloisRepresentations.Existence`、`GaloisRepresentations.PadicHodge`、`GaloisRepresentations.Selmer`、`KeyTheorems.Exchange`、`KeyTheorems.HeckeColength`、`KeyTheorems.PoincareMap`、`New.AutomorphicForm`、`New.NumberTheory`、`New.Setting`、`New.ThetaLift`、`New.YoungDiagram`、`NumberTheory.ClassField`、`NumberTheory.CyclotomicTower`、`NumberTheory.NumberFields`、`NumberTheory.ProductFormula`、`Representations.DiscreteSeries`、`Representations.FiniteGL`、`Representations.SchurModule`、`Representations.UnitaryGroups`

import にだけある辺（上位 20。数は import の本数）：

- `AutomorphicTheory.ThetaLift` → `New.NumberTheory`：11
- `AutomorphicTheory.ThetaLift` → `New.AutomorphicForm`：7
- `KeyTheorems.GoodTwists` → `New.AutomorphicForm`：6
- `Foundations.PowerSeries` → `Foundations.LinearAlgebra`：5
- `AutomorphicTheory.ThetaLift` → `New.YoungDiagram`：5
- `New.AutomorphicForm` → `GaloisRepresentations.Selmer`：5
- `KeyTheorems.GoodTwists` → `New.ThetaLift`：5
- `KeyTheorems.GoodTwists` → `New.YoungDiagram`：5
- `AutomorphicTheory.Weil` → `AutomorphicTheory.ThetaFunction`：4
- `AutomorphicTheory.Weil` → `GaloisRepresentations.Existence`：4
- `KeyTheorems.GoodTwists` → `New.NumberTheory`：4
- `AutomorphicTheory.ThetaFunction` → `New.YoungDiagram`：3
- `AutomorphicTheory.ThetaLift` → `New.Setting`：3
- `KeyTheorems.GoodTwists` → `New.Setting`：3
- `New.BesselPoincare` → `New.ThetaLift`：3
- `NumberTheory.NumberFields` → `GaloisRepresentations.Existence`：2
- `KeyTheorems.PoincareMap` → `New.NumberTheory`：2
- `NumberTheory.NumberFields` → `KeyTheorems.PoincareMap`：1
- `Representations.UnitaryGroups` → `NumberTheory.CyclotomicTower`：1
- `Representations.UnitaryGroups` → `GaloisRepresentations.Existence`：1

宣言にだけある辺（上位 20。数は宣言の辺の本数）：

- `New.LowerBound` → `NumberTheory.CyclotomicTower`：11234
- `New.UpperBound` → `New.Setting`：6669
- `New.ThetaLift` → `NumberTheory.NumberFields`：4324
- `New.BesselPoincare` → `New.Setting`：3687
- `New.UpperBound` → `NumberTheory.NumberFields`：1737
- `New.BesselPoincare` → `NumberTheory.CyclotomicTower`：1432
- `KeyTheorems.GoodTwists` → `Representations.UnitaryGroups`：1296
- `KeyTheorems.Exchange` → `NumberTheory.ClassField`：1288
- `KeyTheorems.Exchange` → `Foundations.Analysis`：1063
- `New.UpperBound` → `Representations.DiscreteSeries`：761
- `KeyTheorems.HeckeColength` → `NumberTheory.NumberFields`：661
- `New.BesselPoincare` → `NumberTheory.NumberFields`：656
- `GaloisRepresentations.Selmer` → `Representations.SchurModule`：633
- `New.JetEstimates` → `New.Setting`：561
- `New.UpperBound` → `Representations.SchurModule`：462
- `KeyTheorems.HeckeColength` → `Representations.UnitaryGroups`：387
- `New.JetEstimates` → `NumberTheory.CyclotomicTower`：338
- `New.MainInequality` → `New.Setting`：315
- `New.UpperBound` → `Foundations.LinearAlgebra`：204
- `New.BesselPoincare` → `Representations.SchurModule`：180

