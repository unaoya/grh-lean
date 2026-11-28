# 依存の三つの水準の突き合わせ：`study/data/grh-compact/decls`

生成：`study/tools/deps_levels.py`。材料は `dump_decls.lean` の生の出力（`modules.tsv`、`deps.tsv`）。機械の集計。

## 1. 宣言の依存は、import の推移閉包に入っているか

- 宣言の辺から作ったモジュールの組：15801。import の推移閉包の組：96940（宣言で実際に使われる組の割合 16.3%）
- 閉包の外の組：1（0 でなければ材料の誤り）

## 2. 直接の import の分類（ファイルの水準）

直接の import（本体どうし）：1398

| 分類 | 本数 | 割合 |
|---|---:|---:|
| 直接使う | 1028 | 73.5% |
| 経由で要る | 232 | 16.6% |
| 要らない候補 | 138 | 9.9% |

「要らない候補」は、宣言の依存からは要らないが、記法・属性・`simp` の集合・インスタンスのためかもしれない。`lake shake` で確かめる前の候補。

要らない候補の多いフォルダ（import する側）：`Lib.General` 27、`Lib.Adelic` 16、`Lib.ClassField` 16、`Lib.Weil` 11、`New.Rows` 10、`Lib.PadicHodge` 8、`Lib.Shimura` 6、`Lib.DiscreteSeries` 5、`Lib.SiegelWeil` 5、`Lib.GaloisRep` 5

## 3. ディレクトリの水準

- フォルダ（2 段目）：40。import から作ったフォルダの辺：230。宣言から作った辺：391
- import にだけある辺（その import を通って宣言を直接は使わない）：14。宣言にだけある辺（直接の import は無く、推移的に届いて使う）：175
- 輪（2 つ以上のフォルダの強連結成分）：import の水準 2、宣言の水準 2
    - import：16 フォルダ：`Lib.Adelic`、`Lib.Analytic`、`Lib.CM`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.Cyclotomic`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.General`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`
    - import：18 フォルダ：`New.Columns`、`New.Core`、`New.Curve`、`New.Data`、`New.DiscreteSeries`、`New.Endgame`、`New.Exchange`、`New.Filling`、`New.Forms`、`New.GaloisRep`、`New.Patching`、`New.RealPlace`、`New.Rows`、`New.Seesaw`、`New.Selmer`、`New.SiegelWeil`、`New.Trace`、`New.TwistedHecke`
    - 宣言：16 フォルダ：`Lib.Adelic`、`Lib.Analytic`、`Lib.CM`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.Cyclotomic`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.General`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`
    - 宣言：18 フォルダ：`New.Columns`、`New.Core`、`New.Curve`、`New.Data`、`New.DiscreteSeries`、`New.Endgame`、`New.Exchange`、`New.Filling`、`New.Forms`、`New.GaloisRep`、`New.Patching`、`New.RealPlace`、`New.Rows`、`New.Seesaw`、`New.Selmer`、`New.SiegelWeil`、`New.Trace`、`New.TwistedHecke`

import にだけある辺（上位 20。数は import の本数）：

- `Lib.ClassField` → `Lib.GaloisRep`：2
- `Lib.DiscreteSeries` → `Lib.Shimura`：1
- `Lib.CM` → `Lib.GaloisRep`：1
- `Lib.Weil` → `Lib.LocalGL`：1
- `Lib.Weil` → `Lib.CM`：1
- `Lib.Adelic` → `Lib.CM`：1
- `Lib.Adelic` → `Lib.LocalGL`：1
- `Lib.ClassField` → `Lib.CM`：1
- `Lib.GLn` → `Lib.Cohomology`：1
- `Lib.Weil` → `Lib.GaloisRep`：1
- `New.Curve` → `New.Rows`：1
- `New.Data` → `Lib.SiegelWeil`：1
- `New.SiegelWeil` → `New.Exchange`：1
- `New.Exchange` → `New.SiegelWeil`：1

宣言にだけある辺（上位 20。数は宣言の辺の本数）：

- `New.Exchange` → `New.Data`：11795
- `New.Exchange` → `Lib.Adelic`：9082
- `New.Rows` → `New.Data`：8371
- `New.Lift` → `Lib.General`：4345
- `New.Exchange` → `Lib.General`：3561
- `New.Filling` → `New.Data`：3021
- `New.Seesaw` → `Lib.General`：2909
- `New.Columns` → `Lib.Adelic`：2798
- `New.Trace` → `New.Data`：1594
- `New.Selmer` → `New.Seesaw`：1384
- `New.Columns` → `Lib.General`：1242
- `New.Endgame` → `New.Data`：1064
- `New.Curve` → `Lib.Adelic`：892
- `New.Trace` → `Lib.Adelic`：709
- `New.Columns` → `Lib.Weil`：678
- `New.Forms` → `Lib.Adelic`：663
- `New.Patching` → `Lib.Adelic`：636
- `New.SiegelWeil` → `Lib.Adelic`：633
- `Lib.Cohomology` → `Lib.PadicHodge`：590
- `New.Rows` → `Lib.GLn`：567

