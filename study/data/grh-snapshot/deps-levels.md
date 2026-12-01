# 依存の三つの水準の突き合わせ：`study/data/grh-snapshot/decls`

生成：`study/tools/deps_levels.py`。材料は `dump_decls.lean` の生の出力（`modules.tsv`、`deps.tsv`）。機械の集計。

## 1. 宣言の依存は、import の推移閉包に入っているか

- 宣言の辺から作ったモジュールの組：18648。import の推移閉包の組：146857（宣言で実際に使われる組の割合 12.7%）
- 閉包の外の組：1（0 でなければ材料の誤り）

## 2. 直接の import の分類（ファイルの水準）

直接の import（本体どうし）：4966

| 分類 | 本数 | 割合 |
|---|---:|---:|
| 直接使う | 2807 | 56.5% |
| 経由で要る | 58 | 1.2% |
| 要らない候補 | 2101 | 42.3% |

「要らない候補」は、宣言の依存からは要らないが、記法・属性・`simp` の集合・インスタンスのためかもしれない。`lake shake` で確かめる前の候補。

要らない候補の多いフォルダ（import する側）：`New.UpperBound` 404、`New.LowerBound` 352、`New.ThetaLift` 265、`New.AutomorphicForm` 220、`New.PoincareMap` 199、`New.Spanning` 106、`New.GoodTwists` 93、`New.NumberTheory` 88、`New.JetEstimates` 88、`New.Exchange` 55

## 3. ディレクトリの水準

- フォルダ（2 段目）：38。import から作ったフォルダの辺：309。宣言から作った辺：293
- import にだけある辺（その import を通って宣言を直接は使わない）：56。宣言にだけある辺（直接の import は無く、推移的に届いて使う）：40
- 輪（2 つ以上のフォルダの強連結成分）：import の水準 1、宣言の水準 1
    - import：12 フォルダ：`Lib.Adelic`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`
    - 宣言：12 フォルダ：`Lib.Adelic`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`

import にだけある辺（上位 20。数は import の本数）：

- `New.Exchange` → `New.NumberTheory`：11
- `New.UpperBound` → `Lib.Shimura`：9
- `New.Exchange` → `New.AutomorphicForm`：8
- `New.Spanning` → `New.ThetaLift`：8
- `New.ThetaLift` → `Lib.Shimura`：7
- `New.GoodTwists` → `New.PoincareMap`：7
- `New.LowerBound` → `Lib.Shimura`：7
- `New.Spanning` → `Lib.Shimura`：7
- `New.Exchange` → `New.YoungDiagram`：6
- `New.Exchange` → `New.ThetaLift`：6
- `New.JetEstimates` → `New.YoungDiagram`：6
- `New.YoungDiagram` → `Lib.ClassField`：6
- `New.JetEstimates` → `New.Lattice`：5
- `Lib.DiscreteSeries` → `Lib.Shimura`：4
- `Lib.Weil` → `Lib.Cohomology`：4
- `New.NumberTheory` → `Lib.Shimura`：4
- `New.NumberTheory` → `Lib.LocalGL`：4
- `New.GoodTwists` → `New.ThetaFunction`：3
- `Lib.Adelic` → `Lib.Cohomology`：2
- `Lib.Cohomology` → `Lib.Adelic`：2

宣言にだけある辺（上位 20。数は宣言の辺の本数）：

- `New.Spanning` → `Lib.DiscreteSeries`：673
- `New.GoodTwists` → `Lib.Cohomology`：501
- `Lib.Cohomology` → `Lib.PadicHodge`：380
- `Lib.PadicComparison` → `Lib.ClassField`：150
- `New.OneSidedBound` → `New.Setting`：132
- `New.MainInequality` → `New.Setting`：69
- `New.Exchange` → `Lib.DiscreteSeries`：68
- `New.ThetaLift` → `Lib.DiscreteSeries`：62
- `Lib.PadicHodge` → `Lib.Adelic`：52
- `New.ThetaFunction` → `Lib.ClassField`：48
- `Lib.Cohomology` → `Lib.ClassField`：48
- `New.AutomorphicForm` → `Lib.DiscreteSeries`：45
- `Lib.CM` → `Lib.Adelic`：45
- `Lib.Shimura` → `Lib.GaloisRep`：37
- `Lib.Cyclotomic` → `Lib.Adelic`：22
- `Lib.SiegelWeil` → `Lib.GLn`：19
- `Lib.CM` → `Lib.Weil`：13
- `Lib.GaloisRep` → `Lib.Cohomology`：13
- `New.Main` → `Statements`：10
- `Lib.Weil` → `Lib.Base`：9

