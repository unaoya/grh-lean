# 依存の三つの水準の突き合わせ：`study/data/grh-snapshot/decls`

生成：`study/tools/deps_levels.py`。材料は `dump_decls.lean` の生の出力（`modules.tsv`、`deps.tsv`）。機械の集計。

## 1. 宣言の依存は、import の推移閉包に入っているか

- 宣言の辺から作ったモジュールの組：22431。import の推移閉包の組：204742（宣言で実際に使われる組の割合 11.0%）
- 閉包の外の組：1（0 でなければ材料の誤り）

## 2. 直接の import の分類（ファイルの水準）

直接の import（本体どうし）：4465

| 分類 | 本数 | 割合 |
|---|---:|---:|
| 直接使う | 2973 | 66.6% |
| 経由で要る | 149 | 3.3% |
| 要らない候補 | 1343 | 30.1% |

「要らない候補」は、宣言の依存からは要らないが、記法・属性・`simp` の集合・インスタンスのためかもしれない。`lake shake` で確かめる前の候補。

要らない候補の多いフォルダ（import する側）：`New.ThetaLift` 365、`New.LowerBound` 296、`New.AutomorphicForm` 239、`New.PoincareMap` 88、`New.Lattice` 49、`Lib.General` 37、`New.GoodTwists` 34、`New.UpperBound` 30、`New.NumberTheory` 23、`New.ThetaFunction` 21

## 3. ディレクトリの水準

- フォルダ（2 段目）：42。import から作ったフォルダの辺：282。宣言から作った辺：313
- import にだけある辺（その import を通って宣言を直接は使わない）：32。宣言にだけある辺（直接の import は無く、推移的に届いて使う）：63
- 輪（2 つ以上のフォルダの強連結成分）：import の水準 2、宣言の水準 2
    - import：12 フォルダ：`Lib.Adelic`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`
    - import：3 フォルダ：`New.AutomorphicForm`、`New.ElementaryDivisors`、`New.Lattice`
    - 宣言：12 フォルダ：`Lib.Adelic`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`
    - 宣言：3 フォルダ：`New.AutomorphicForm`、`New.ElementaryDivisors`、`New.Lattice`

import にだけある辺（上位 20。数は import の本数）：

- `New.ThetaLift` → `Lib.Shimura`：9
- `New.GoodTwists` → `New.AutomorphicForm`：6
- `New.LowerBound` → `Lib.Shimura`：5
- `Lib.DiscreteSeries` → `Lib.Shimura`：4
- `Lib.Weil` → `Lib.Cohomology`：4
- `New.NumberTheory` → `Lib.Base`：4
- `New.GoodTwists` → `New.Setting`：3
- `Lib.Adelic` → `Lib.Cohomology`：2
- `Lib.Cohomology` → `Lib.Adelic`：2
- `New.Lattice` → `Lib.GLn`：2
- `New.Lattice` → `Lib.Shimura`：2
- `New.Lattice` → `New.Setting`：2
- `Lib.Base` → `Lib.Speed`：1
- `Lib.Adelic` → `Lib.SiegelWeil`：1
- `Lib.GLn` → `Lib.Shimura`：1
- `Lib.GLn` → `Lib.Cohomology`：1
- `Lib.Adelic` → `Lib.PadicComparison`：1
- `Lib.Analytic` → `Lib.Base`：1
- `Lib.ClassField` → `Lib.Cohomology`：1
- `Lib.GaloisRep` → `Lib.PadicComparison`：1

宣言にだけある辺（上位 20。数は宣言の辺の本数）：

- `New.UpperBound` → `New.Setting`：8489
- `New.BesselPoincare` → `New.Setting`：5198
- `New.UpperBound` → `Lib.Adelic`：1976
- `New.JetEstimates` → `New.Setting`：1364
- `New.UpperBound` → `Lib.General`：1241
- `New.BesselPoincare` → `Lib.Adelic`：596
- `New.GoodTwists` → `Lib.Cohomology`：509
- `New.MainInequality` → `New.Setting`：420
- `Lib.Cohomology` → `Lib.PadicHodge`：380
- `New.LowerBound` → `Lib.GaloisRep`：373
- `New.UpperBound` → `Lib.GLn`：275
- `New.BesselPoincare` → `Lib.GLn`：196
- `New.GoodTwists` → `Lib.GLn`：194
- `New.JetEstimates` → `Lib.Adelic`：150
- `Lib.PadicComparison` → `Lib.ClassField`：150
- `New.OneSidedBound` → `New.Setting`：132
- `New.JetEstimates` → `Lib.GLn`：109
- `New.UpperBound` → `New.Heights`：99
- `New.UpperBound` → `Lib.CM`：80
- `New.Exchange` → `Lib.DiscreteSeries`：80

