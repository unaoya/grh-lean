# 依存の三つの水準の突き合わせ：`study/data/grh-snapshot/decls`

生成：`study/tools/deps_levels.py`。材料は `dump_decls.lean` の生の出力（`modules.tsv`、`deps.tsv`）。機械の集計。

## 1. 宣言の依存は、import の推移閉包に入っているか

- 宣言の辺から作ったモジュールの組：25680。import の推移閉包の組：256277（宣言で実際に使われる組の割合 10.0%）
- 閉包の外の組：1（0 でなければ材料の誤り）

## 2. 直接の import の分類（ファイルの水準）

直接の import（本体どうし）：5038

| 分類 | 本数 | 割合 |
|---|---:|---:|
| 直接使う | 3236 | 64.2% |
| 経由で要る | 229 | 4.5% |
| 要らない候補 | 1573 | 31.2% |

「要らない候補」は、宣言の依存からは要らないが、記法・属性・`simp` の集合・インスタンスのためかもしれない。`lake shake` で確かめる前の候補。

要らない候補の多いフォルダ（import する側）：`New.ThetaLift` 472、`New.LowerBound` 374、`New.AutomorphicForm` 250、`KeyTheorems.PoincareMap` 107、`KeyTheorems.GoodTwists` 44、`Lib.General` 41、`New.NumberTheory` 34、`New.UpperBound` 34、`New.ThetaFunction` 26、`Lib.Adelic` 25

## 3. ディレクトリの水準

- フォルダ（2 段目）：42。import から作ったフォルダの辺：279。宣言から作った辺：307
- import にだけある辺（その import を通って宣言を直接は使わない）：35。宣言にだけある辺（直接の import は無く、推移的に届いて使う）：63
- 輪（2 つ以上のフォルダの強連結成分）：import の水準 1、宣言の水準 2
    - import：22 フォルダ：`KeyTheorems.Exchange`、`KeyTheorems.HeckeColength`、`KeyTheorems.PoincareMap`、`Lib.Adelic`、`Lib.CM`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`、`New.AutomorphicForm`、`New.DiscreteSeries`、`New.NumberTheory`、`New.Setting`、`New.ThetaFunction`、`New.YoungDiagram`
    - 宣言：20 フォルダ：`KeyTheorems.Exchange`、`KeyTheorems.HeckeColength`、`Lib.Adelic`、`Lib.CM`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`、`New.DiscreteSeries`、`New.NumberTheory`、`New.Setting`、`New.ThetaFunction`、`New.YoungDiagram`
    - 宣言：2 フォルダ：`KeyTheorems.PoincareMap`、`New.AutomorphicForm`

import にだけある辺（上位 20。数は import の本数）：

- `New.ThetaLift` → `Lib.Shimura`：11
- `New.AutomorphicForm` → `Lib.Shimura`：9
- `KeyTheorems.PoincareMap` → `Lib.Shimura`：8
- `New.YoungDiagram` → `Lib.Speed`：7
- `KeyTheorems.GoodTwists` → `New.AutomorphicForm`：6
- `New.LowerBound` → `Lib.Shimura`：6
- `New.AutomorphicForm` → `Lib.GaloisRep`：5
- `Lib.DiscreteSeries` → `Lib.Shimura`：4
- `Lib.Weil` → `Lib.Cohomology`：4
- `KeyTheorems.GoodTwists` → `New.Setting`：3
- `New.NumberTheory` → `Lib.Base`：3
- `New.BesselPoincare` → `New.ThetaLift`：3
- `Lib.Adelic` → `Lib.Cohomology`：2
- `Lib.Cohomology` → `Lib.Adelic`：2
- `New.LinearAlgebra` → `Lib.Base`：2
- `Lib.Base` → `Lib.Speed`：1
- `Lib.Adelic` → `KeyTheorems.PoincareMap`：1
- `Lib.GLn` → `Lib.Cohomology`：1
- `Lib.ClassField` → `Lib.Cohomology`：1
- `Lib.GaloisRep` → `Lib.PadicComparison`：1

宣言にだけある辺（上位 20。数は宣言の辺の本数）：

- `New.UpperBound` → `New.Setting`：9489
- `New.BesselPoincare` → `New.Setting`：5089
- `Lib.SiegelWeil` → `Lib.General`：3181
- `New.UpperBound` → `Lib.Adelic`：2458
- `New.UpperBound` → `Lib.General`：1943
- `New.JetEstimates` → `New.Setting`：1606
- `Lib.SiegelWeil` → `Lib.ClassField`：626
- `New.BesselPoincare` → `Lib.Adelic`：583
- `New.MainInequality` → `New.Setting`：421
- `New.JetEstimates` → `Lib.Adelic`：200
- `Lib.PadicComparison` → `Lib.ClassField`：150
- `KeyTheorems.GoodTwists` → `Lib.Cohomology`：139
- `New.OneSidedBound` → `New.Setting`：132
- `New.UpperBound` → `Lib.CM`：89
- `New.MainInequality` → `Lib.General`：75
- `New.AutomorphicForm` → `Lib.DiscreteSeries`：70
- `Lib.PadicHodge` → `Lib.Adelic`：55
- `New.LowerBound` → `Lib.PadicHodge`：50
- `Lib.Cohomology` → `Lib.ClassField`：48
- `Lib.CM` → `Lib.Adelic`：45

