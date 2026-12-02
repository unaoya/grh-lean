# 依存の三つの水準の突き合わせ：`study/data/grh-snapshot/decls`

生成：`study/tools/deps_levels.py`。材料は `dump_decls.lean` の生の出力（`modules.tsv`、`deps.tsv`）。機械の集計。

## 1. 宣言の依存は、import の推移閉包に入っているか

- 宣言の辺から作ったモジュールの組：22090。import の推移閉包の組：198288（宣言で実際に使われる組の割合 11.1%）
- 閉包の外の組：1（0 でなければ材料の誤り）

## 2. 直接の import の分類（ファイルの水準）

直接の import（本体どうし）：4386

| 分類 | 本数 | 割合 |
|---|---:|---:|
| 直接使う | 2935 | 66.9% |
| 経由で要る | 141 | 3.2% |
| 要らない候補 | 1310 | 29.9% |

「要らない候補」は、宣言の依存からは要らないが、記法・属性・`simp` の集合・インスタンスのためかもしれない。`lake shake` で確かめる前の候補。

要らない候補の多いフォルダ（import する側）：`New.ThetaLift` 360、`New.LowerBound` 293、`New.AutomorphicForm` 227、`New.PoincareMap` 81、`New.Lattice` 64、`Lib.General` 37、`New.GoodTwists` 34、`New.UpperBound` 30、`New.NumberTheory` 22、`Lib.Adelic` 20

## 3. ディレクトリの水準

- フォルダ（2 段目）：41。import から作ったフォルダの辺：279。宣言から作った辺：313
- import にだけある辺（その import を通って宣言を直接は使わない）：32。宣言にだけある辺（直接の import は無く、推移的に届いて使う）：66
- 輪（2 つ以上のフォルダの強連結成分）：import の水準 1、宣言の水準 1
    - import：12 フォルダ：`Lib.Adelic`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`
    - 宣言：12 フォルダ：`Lib.Adelic`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`

import にだけある辺（上位 20。数は import の本数）：

- `New.ThetaLift` → `Lib.Shimura`：9
- `New.LowerBound` → `Lib.Shimura`：5
- `Lib.DiscreteSeries` → `Lib.Shimura`：4
- `Lib.Weil` → `Lib.Cohomology`：4
- `New.NumberTheory` → `Lib.Base`：4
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
- `Lib.LocalGL` → `Lib.Shimura`：1
- `Lib.ClassField` → `Lib.PadicComparison`：1

宣言にだけある辺（上位 20。数は宣言の辺の本数）：

- `New.UpperBound` → `New.Setting`：8550
- `New.BesselPoincare` → `New.Setting`：5240
- `New.UpperBound` → `Lib.Adelic`：1957
- `New.JetEstimates` → `New.Setting`：1461
- `New.UpperBound` → `Lib.General`：1187
- `New.BesselPoincare` → `Lib.Adelic`：602
- `New.GoodTwists` → `Lib.Cohomology`：509
- `New.MainInequality` → `New.Setting`：416
- `Lib.Cohomology` → `Lib.PadicHodge`：380
- `New.LowerBound` → `Lib.GaloisRep`：343
- `New.UpperBound` → `Lib.GLn`：277
- `New.BesselPoincare` → `Lib.GLn`：198
- `New.GoodTwists` → `Lib.GLn`：196
- `Lib.PadicComparison` → `Lib.ClassField`：150
- `New.JetEstimates` → `Lib.Adelic`：142
- `New.OneSidedBound` → `New.Setting`：132
- `New.JetEstimates` → `Lib.GLn`：109
- `New.Exchange` → `Lib.DiscreteSeries`：80
- `New.UpperBound` → `Lib.CM`：77
- `New.ThetaLift` → `Lib.DiscreteSeries`：72

