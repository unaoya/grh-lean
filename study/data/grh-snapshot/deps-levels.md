# 依存の三つの水準の突き合わせ：`study/data/grh-snapshot/decls`

生成：`study/tools/deps_levels.py`。材料は `dump_decls.lean` の生の出力（`modules.tsv`、`deps.tsv`）。機械の集計。

## 1. 宣言の依存は、import の推移閉包に入っているか

- 宣言の辺から作ったモジュールの組：14433。import の推移閉包の組：95514（宣言で実際に使われる組の割合 15.1%）
- 閉包の外の組：3（0 でなければ材料の誤り）

## 2. 直接の import の分類（ファイルの水準）

直接の import（本体どうし）：1733

| 分類 | 本数 | 割合 |
|---|---:|---:|
| 直接使う | 1668 | 96.2% |
| 経由で要る | 13 | 0.8% |
| 要らない候補 | 52 | 3.0% |

「要らない候補」は、宣言の依存からは要らないが、記法・属性・`simp` の集合・インスタンスのためかもしれない。`lake shake` で確かめる前の候補。

要らない候補の多いフォルダ（import する側）：`Lib.General` 13、`Lib.Shimura` 6、`Lib.Adelic` 5、`New.Spanning` 5、`Lib.Cohomology` 3、`New.Determinant` 3、`Lib.ClassField` 2、`Lib.GLn` 2、`Lib.Weil` 2、`New.UpperBound` 2

## 3. ディレクトリの水準

- フォルダ（2 段目）：29。import から作ったフォルダの辺：189。宣言から作った辺：262
- import にだけある辺（その import を通って宣言を直接は使わない）：7。宣言にだけある辺（直接の import は無く、推移的に届いて使う）：80
- 輪（2 つ以上のフォルダの強連結成分）：import の水準 2、宣言の水準 2
    - import：16 フォルダ：`Lib.Adelic`、`Lib.Analytic`、`Lib.CM`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.Cyclotomic`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.General`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`
    - import：7 フォルダ：`New.Congruences`、`New.Derivatives`、`New.Determinant`、`New.OneLift`、`New.Reduction`、`New.Spanning`、`New.UpperBound`
    - 宣言：16 フォルダ：`Lib.Adelic`、`Lib.Analytic`、`Lib.CM`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.Cyclotomic`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.General`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`
    - 宣言：7 フォルダ：`New.Congruences`、`New.Derivatives`、`New.Determinant`、`New.OneLift`、`New.Reduction`、`New.Spanning`、`New.UpperBound`

import にだけある辺（上位 20。数は import の本数）：

- `Lib.Cohomology` → `Lib.Adelic`：2
- `Lib.Base` → `Lib.Speed`：1
- `Lib.ClassField` → `Lib.Base`：1
- `Lib.Analytic` → `Lib.Base`：1
- `New.Spanning` → `Lib.CM`：1
- `New.UpperBound` → `Lib.Base`：1
- `New.Main` → `New.Reduction`：1

宣言にだけある辺（上位 20。数は宣言の辺の本数）：

- `New.OneLift` → `New.Reduction`：17855
- `New.Congruences` → `Lib.Adelic`：8339
- `New.Spanning` → `New.Reduction`：6794
- `New.Determinant` → `Lib.ClassField`：2241
- `New.OneLift` → `Lib.GLn`：1675
- `New.Reduction` → `Lib.Adelic`：1473
- `New.OneLift` → `Lib.ClassField`：1467
- `New.Determinant` → `New.Derivatives`：665
- `New.Determinant` → `Lib.DiscreteSeries`：594
- `New.Congruences` → `New.Derivatives`：587
- `Lib.Cohomology` → `Lib.PadicHodge`：432
- `Lib.Weil` → `Lib.GLn`：394
- `New.Congruences` → `Lib.GLn`：199
- `New.Congruences` → `Lib.Cohomology`：198
- `Lib.DiscreteSeries` → `Lib.Shimura`：195
- `New.Derivatives` → `Lib.GLn`：187
- `New.Spanning` → `New.Derivatives`：160
- `Lib.General` → `Lib.PadicHodge`：140
- `Lib.Shimura` → `Lib.ClassField`：118
- `Lib.PadicComparison` → `Lib.ClassField`：118

