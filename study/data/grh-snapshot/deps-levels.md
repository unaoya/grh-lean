# 依存の三つの水準の突き合わせ：`study/data/grh-snapshot/decls`

生成：`study/tools/deps_levels.py`。材料は `dump_decls.lean` の生の出力（`modules.tsv`、`deps.tsv`）。機械の集計。

## 1. 宣言の依存は、import の推移閉包に入っているか

- 宣言の辺から作ったモジュールの組：26756。import の推移閉包の組：274642（宣言で実際に使われる組の割合 9.7%）
- 閉包の外の組：1（0 でなければ材料の誤り）

## 2. 直接の import の分類（ファイルの水準）

直接の import（本体どうし）：5337

| 分類 | 本数 | 割合 |
|---|---:|---:|
| 直接使う | 3500 | 65.6% |
| 経由で要る | 240 | 4.5% |
| 要らない候補 | 1597 | 29.9% |

「要らない候補」は、宣言の依存からは要らないが、記法・属性・`simp` の集合・インスタンスのためかもしれない。`lake shake` で確かめる前の候補。

要らない候補の多いフォルダ（import する側）：`New.ThetaLift` 361、`New.LowerBound` 340、`New.AutomorphicForm` 247、`AutomorphicTheory.ThetaLift` 118、`KeyTheorems.PoincareMap` 106、`New.UpperBound` 72、`AutomorphicTheory.ThetaFunction` 42、`KeyTheorems.GoodTwists` 42、`AutomorphicTheory.AutomorphicForm` 33、`GaloisRepresentations.Existence` 28

## 3. ディレクトリの水準

- フォルダ（2 段目）：39。import から作ったフォルダの辺：349。宣言から作った辺：399
- import にだけある辺（その import を通って宣言を直接は使わない）：27。宣言にだけある辺（直接の import は無く、推移的に届いて使う）：77
- 輪（2 つ以上のフォルダの強連結成分）：import の水準 1、宣言の水準 1
    - import：29 フォルダ：`AutomorphicTheory.AutomorphicForm`、`AutomorphicTheory.ThetaFunction`、`AutomorphicTheory.ThetaLift`、`AutomorphicTheory.Weil`、`Foundations.Analysis`、`Foundations.LinearAlgebra`、`Foundations.PowerSeries`、`GaloisRepresentations.Existence`、`GaloisRepresentations.PadicHodge`、`GaloisRepresentations.Selmer`、`KeyTheorems.Exchange`、`KeyTheorems.GoodTwists`、`KeyTheorems.HeckeColength`、`KeyTheorems.PoincareMap`、`New.AutomorphicForm`、`New.JetEstimates`、`New.LowerBound`、`New.NumberTheory`、`New.Setting`、`New.ThetaLift`、`New.YoungDiagram`、`NumberTheory.ClassField`、`NumberTheory.CyclotomicTower`、`NumberTheory.NumberFields`、`NumberTheory.ProductFormula`、`Representations.DiscreteSeries`、`Representations.FiniteGL`、`Representations.SchurModule`、`Representations.UnitaryGroups`
    - 宣言：29 フォルダ：`AutomorphicTheory.AutomorphicForm`、`AutomorphicTheory.ThetaFunction`、`AutomorphicTheory.ThetaLift`、`AutomorphicTheory.Weil`、`Foundations.Analysis`、`Foundations.LinearAlgebra`、`Foundations.PowerSeries`、`GaloisRepresentations.Existence`、`GaloisRepresentations.PadicHodge`、`GaloisRepresentations.Selmer`、`KeyTheorems.Exchange`、`KeyTheorems.GoodTwists`、`KeyTheorems.HeckeColength`、`KeyTheorems.PoincareMap`、`New.AutomorphicForm`、`New.JetEstimates`、`New.LowerBound`、`New.NumberTheory`、`New.Setting`、`New.ThetaLift`、`New.YoungDiagram`、`NumberTheory.ClassField`、`NumberTheory.CyclotomicTower`、`NumberTheory.NumberFields`、`NumberTheory.ProductFormula`、`Representations.DiscreteSeries`、`Representations.FiniteGL`、`Representations.SchurModule`、`Representations.UnitaryGroups`

import にだけある辺（上位 20。数は import の本数）：

- `AutomorphicTheory.ThetaLift` → `New.NumberTheory`：8
- `AutomorphicTheory.ThetaLift` → `New.AutomorphicForm`：7
- `KeyTheorems.GoodTwists` → `New.AutomorphicForm`：6
- `Foundations.PowerSeries` → `Foundations.LinearAlgebra`：5
- `New.AutomorphicForm` → `GaloisRepresentations.Selmer`：5
- `KeyTheorems.GoodTwists` → `New.ThetaLift`：5
- `KeyTheorems.GoodTwists` → `New.YoungDiagram`：5
- `AutomorphicTheory.Weil` → `AutomorphicTheory.ThetaFunction`：4
- `AutomorphicTheory.Weil` → `GaloisRepresentations.Existence`：4
- `KeyTheorems.GoodTwists` → `New.NumberTheory`：4
- `AutomorphicTheory.ThetaFunction` → `New.YoungDiagram`：3
- `KeyTheorems.GoodTwists` → `New.Setting`：3
- `New.BesselPoincare` → `New.ThetaLift`：3
- `NumberTheory.NumberFields` → `GaloisRepresentations.Existence`：2
- `AutomorphicTheory.ThetaLift` → `New.Setting`：2
- `KeyTheorems.PoincareMap` → `New.NumberTheory`：2
- `NumberTheory.NumberFields` → `KeyTheorems.PoincareMap`：1
- `Representations.UnitaryGroups` → `NumberTheory.CyclotomicTower`：1
- `Representations.UnitaryGroups` → `GaloisRepresentations.Existence`：1
- `AutomorphicTheory.AutomorphicForm` → `GaloisRepresentations.PadicHodge`：1

宣言にだけある辺（上位 20。数は宣言の辺の本数）：

- `New.LowerBound` → `NumberTheory.CyclotomicTower`：10002
- `New.ThetaLift` → `NumberTheory.NumberFields`：4036
- `New.BesselPoincare` → `New.Setting`：2962
- `New.UpperBound` → `NumberTheory.NumberFields`：1346
- `KeyTheorems.GoodTwists` → `Representations.UnitaryGroups`：1296
- `KeyTheorems.Exchange` → `NumberTheory.ClassField`：1288
- `New.BesselPoincare` → `NumberTheory.CyclotomicTower`：1119
- `KeyTheorems.Exchange` → `Foundations.Analysis`：1063
- `KeyTheorems.HeckeColength` → `NumberTheory.NumberFields`：661
- `GaloisRepresentations.Selmer` → `Representations.SchurModule`：633
- `New.BesselPoincare` → `NumberTheory.NumberFields`：491
- `KeyTheorems.HeckeColength` → `Representations.UnitaryGroups`：387
- `New.MainInequality` → `New.Setting`：372
- `New.UpperBound` → `Representations.DiscreteSeries`：312
- `New.JetEstimates` → `New.Setting`：287
- `New.UpperBound` → `Foundations.LinearAlgebra`：267
- `New.UpperBound` → `Representations.SchurModule`：247
- `New.BesselPoincare` → `Representations.SchurModule`：162
- `New.JetEstimates` → `NumberTheory.CyclotomicTower`：157
- `GaloisRepresentations.PadicHodge` → `Representations.UnitaryGroups`：129

