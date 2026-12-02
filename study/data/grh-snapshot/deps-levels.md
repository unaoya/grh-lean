# 依存の三つの水準の突き合わせ：`study/data/grh-snapshot/decls`

生成：`study/tools/deps_levels.py`。材料は `dump_decls.lean` の生の出力（`modules.tsv`、`deps.tsv`）。機械の集計。

## 1. 宣言の依存は、import の推移閉包に入っているか

- 宣言の辺から作ったモジュールの組：19737。import の推移閉包の組：162842（宣言で実際に使われる組の割合 12.1%）
- 閉包の外の組：1（0 でなければ材料の誤り）

## 2. 直接の import の分類（ファイルの水準）

直接の import（本体どうし）：4475

| 分類 | 本数 | 割合 |
|---|---:|---:|
| 直接使う | 2861 | 63.9% |
| 経由で要る | 82 | 1.8% |
| 要らない候補 | 1532 | 34.2% |

「要らない候補」は、宣言の依存からは要らないが、記法・属性・`simp` の集合・インスタンスのためかもしれない。`lake shake` で確かめる前の候補。

要らない候補の多いフォルダ（import する側）：`New.ThetaLift` 353、`New.LowerBound` 286、`New.AutomorphicForm` 223、`New.PoincareMap` 186、`New.NumberTheory` 96、`New.Lattice` 63、`New.Spanning` 48、`New.YoungDiagram` 47、`Lib.General` 37、`New.JetEstimates` 30

## 3. ディレクトリの水準

- フォルダ（2 段目）：39。import から作ったフォルダの辺：290。宣言から作った辺：300
- import にだけある辺（その import を通って宣言を直接は使わない）：46。宣言にだけある辺（直接の import は無く、推移的に届いて使う）：56
- 輪（2 つ以上のフォルダの強連結成分）：import の水準 1、宣言の水準 1
    - import：12 フォルダ：`Lib.Adelic`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`
    - 宣言：12 フォルダ：`Lib.Adelic`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`

import にだけある辺（上位 20。数は import の本数）：

- `New.ThetaLift` → `Lib.Shimura`：9
- `New.YoungDiagram` → `Lib.ClassField`：6
- `New.LowerBound` → `Lib.Shimura`：6
- `New.Spanning` → `Lib.Shimura`：5
- `Lib.DiscreteSeries` → `Lib.Shimura`：4
- `Lib.Weil` → `Lib.Cohomology`：4
- `New.NumberTheory` → `Lib.Shimura`：4
- `New.NumberTheory` → `Lib.LocalGL`：4
- `New.NumberTheory` → `Lib.Base`：3
- `Lib.Adelic` → `Lib.Cohomology`：2
- `Lib.Cohomology` → `Lib.Adelic`：2
- `New.Setting` → `Lib.Weil`：2
- `New.ElementaryDivisors` → `Lib.LocalGL`：2
- `New.JetEstimates` → `New.Lattice`：2
- `New.YoungDiagram` → `New.Lattice`：2
- `New.Lattice` → `Lib.GLn`：2
- `New.Lattice` → `Lib.Shimura`：2
- `New.Lattice` → `New.Setting`：2
- `New.PoincareMap` → `Lib.CM`：2
- `New.Spanning` → `New.ThetaLift`：2

宣言にだけある辺（上位 20。数は宣言の辺の本数）：

- `New.UpperBound` → `Lib.Adelic`：1741
- `New.UpperBound` → `Lib.General`：955
- `New.Spanning` → `Lib.DiscreteSeries`：673
- `New.JetEstimates` → `Lib.Adelic`：652
- `New.GoodTwists` → `Lib.Cohomology`：509
- `Lib.Cohomology` → `Lib.PadicHodge`：380
- `New.Spanning` → `New.Setting`：345
- `New.MainInequality` → `New.Setting`：249
- `New.UpperBound` → `Lib.GLn`：249
- `New.GoodTwists` → `Lib.GLn`：199
- `New.JetEstimates` → `Lib.GLn`：172
- `Lib.PadicComparison` → `Lib.ClassField`：150
- `New.OneSidedBound` → `New.Setting`：132
- `New.JetEstimates` → `Lib.ClassField`：113
- `New.Spanning` → `Lib.Weil`：85
- `New.ThetaLift` → `Lib.DiscreteSeries`：71
- `New.Exchange` → `Lib.DiscreteSeries`：69
- `New.AutomorphicForm` → `Lib.DiscreteSeries`：53
- `Lib.PadicHodge` → `Lib.Adelic`：52
- `Lib.Cohomology` → `Lib.ClassField`：48

