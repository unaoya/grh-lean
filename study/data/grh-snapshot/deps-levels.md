# 依存の三つの水準の突き合わせ：`study/data/grh-snapshot/decls`

生成：`study/tools/deps_levels.py`。材料は `dump_decls.lean` の生の出力（`modules.tsv`、`deps.tsv`）。機械の集計。

## 1. 宣言の依存は、import の推移閉包に入っているか

- 宣言の辺から作ったモジュールの組：24806。import の推移閉包の組：242927（宣言で実際に使われる組の割合 10.2%）
- 閉包の外の組：1（0 でなければ材料の誤り）

## 2. 直接の import の分類（ファイルの水準）

直接の import（本体どうし）：4931

| 分類 | 本数 | 割合 |
|---|---:|---:|
| 直接使う | 3193 | 64.8% |
| 経由で要る | 192 | 3.9% |
| 要らない候補 | 1546 | 31.4% |

「要らない候補」は、宣言の依存からは要らないが、記法・属性・`simp` の集合・インスタンスのためかもしれない。`lake shake` で確かめる前の候補。

要らない候補の多いフォルダ（import する側）：`New.ThetaLift` 468、`New.LowerBound` 374、`New.AutomorphicForm` 249、`New.PoincareMap` 101、`Lib.General` 43、`New.GoodTwists` 42、`New.NumberTheory` 33、`New.UpperBound` 31、`Lib.Adelic` 24、`Lib.Weil` 21

## 3. ディレクトリの水準

- フォルダ（2 段目）：41。import から作ったフォルダの辺：267。宣言から作った辺：296
- import にだけある辺（その import を通って宣言を直接は使わない）：31。宣言にだけある辺（直接の import は無く、推移的に届いて使う）：60
- 輪（2 つ以上のフォルダの強連結成分）：import の水準 4、宣言の水準 4
    - import：12 フォルダ：`Lib.Adelic`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`
    - import：3 フォルダ：`New.NumberTheory`、`New.Setting`、`New.ThetaFunction`
    - import：2 フォルダ：`New.LinearAlgebra`、`New.ProductFormula`
    - import：2 フォルダ：`New.AutomorphicForm`、`New.ThetaLift`
    - 宣言：12 フォルダ：`Lib.Adelic`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`
    - 宣言：3 フォルダ：`New.NumberTheory`、`New.Setting`、`New.ThetaFunction`
    - 宣言：2 フォルダ：`New.LinearAlgebra`、`New.ProductFormula`
    - 宣言：2 フォルダ：`New.AutomorphicForm`、`New.ThetaLift`

import にだけある辺（上位 20。数は import の本数）：

- `New.ThetaLift` → `Lib.Shimura`：11
- `New.AutomorphicForm` → `Lib.Shimura`：9
- `New.PoincareMap` → `Lib.Shimura`：8
- `New.YoungDiagram` → `Lib.Speed`：6
- `New.GoodTwists` → `New.AutomorphicForm`：6
- `New.LowerBound` → `Lib.Shimura`：6
- `New.AutomorphicForm` → `Lib.GaloisRep`：5
- `Lib.DiscreteSeries` → `Lib.Shimura`：4
- `Lib.Weil` → `Lib.Cohomology`：4
- `New.NumberTheory` → `Lib.Base`：4
- `New.BesselPoincare` → `New.ThetaLift`：3
- `New.GoodTwists` → `New.Setting`：3
- `Lib.Adelic` → `Lib.Cohomology`：2
- `Lib.Cohomology` → `Lib.Adelic`：2
- `New.LinearAlgebra` → `Lib.Base`：2
- `Lib.Base` → `Lib.Speed`：1
- `Lib.Adelic` → `Lib.SiegelWeil`：1
- `Lib.GLn` → `Lib.Cohomology`：1
- `Lib.Adelic` → `Lib.PadicComparison`：1
- `Lib.Analytic` → `Lib.Base`：1

宣言にだけある辺（上位 20。数は宣言の辺の本数）：

- `New.UpperBound` → `New.Setting`：8927
- `New.BesselPoincare` → `New.Setting`：5103
- `New.UpperBound` → `Lib.Adelic`：2410
- `New.UpperBound` → `Lib.General`：1804
- `New.JetEstimates` → `New.Setting`：1623
- `New.Exchange` → `Lib.ClassField`：975
- `New.BesselPoincare` → `Lib.Adelic`：587
- `New.MainInequality` → `New.Setting`：421
- `New.JetEstimates` → `Lib.Adelic`：203
- `Lib.PadicComparison` → `Lib.ClassField`：150
- `New.GoodTwists` → `Lib.Cohomology`：139
- `New.OneSidedBound` → `New.Setting`：132
- `New.UpperBound` → `Lib.CM`：80
- `New.MainInequality` → `Lib.General`：75
- `New.AutomorphicForm` → `Lib.DiscreteSeries`：71
- `Lib.PadicHodge` → `Lib.Adelic`：55
- `New.LowerBound` → `Lib.PadicHodge`：50
- `Lib.Cohomology` → `Lib.ClassField`：48
- `Lib.CM` → `Lib.Adelic`：45
- `Lib.Weil` → `Lib.GLn`：41

