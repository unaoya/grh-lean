# 依存の三つの水準の突き合わせ：`study/data/grh-snapshot/decls`

生成：`study/tools/deps_levels.py`。材料は `dump_decls.lean` の生の出力（`modules.tsv`、`deps.tsv`）。機械の集計。

## 1. 宣言の依存は、import の推移閉包に入っているか

- 宣言の辺から作ったモジュールの組：17454。import の推移閉包の組：131435（宣言で実際に使われる組の割合 13.3%）
- 閉包の外の組：0（0 でなければ材料の誤り）

## 2. 直接の import の分類（ファイルの水準）

直接の import（本体どうし）：2349

| 分類 | 本数 | 割合 |
|---|---:|---:|
| 直接使う | 2102 | 89.5% |
| 経由で要る | 63 | 2.7% |
| 要らない候補 | 184 | 7.8% |

「要らない候補」は、宣言の依存からは要らないが、記法・属性・`simp` の集合・インスタンスのためかもしれない。`lake shake` で確かめる前の候補。

要らない候補の多いフォルダ（import する側）：`Lib.General` 37、`Lib.Weil` 20、`Lib.Adelic` 18、`New.Spanning` 15、`New.UpperBound` 13、`Lib.ClassField` 11、`Lib.GaloisRep` 9、`Lib.DiscreteSeries` 9、`Lib.Shimura` 8、`Lib.Cohomology` 6

## 3. ディレクトリの水準

- フォルダ（2 段目）：30。import から作ったフォルダの辺：195。宣言から作った辺：215
- import にだけある辺（その import を通って宣言を直接は使わない）：23。宣言にだけある辺（直接の import は無く、推移的に届いて使う）：43
- 輪（2 つ以上のフォルダの強連結成分）：import の水準 2、宣言の水準 2
    - import：12 フォルダ：`Lib.Adelic`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`
    - import：9 フォルダ：`New.Appendix`、`New.Congruences`、`New.Derivatives`、`New.Determinant`、`New.Foundation`、`New.OneLift`、`New.Reduction`、`New.Spanning`、`New.UpperBound`
    - 宣言：12 フォルダ：`Lib.Adelic`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`
    - 宣言：9 フォルダ：`New.Appendix`、`New.Congruences`、`New.Derivatives`、`New.Determinant`、`New.Foundation`、`New.OneLift`、`New.Reduction`、`New.Spanning`、`New.UpperBound`

import にだけある辺（上位 20。数は import の本数）：

- `Lib.DiscreteSeries` → `Lib.Shimura`：4
- `Lib.Weil` → `Lib.Cohomology`：4
- `New.UpperBound` → `New.Spanning`：3
- `Lib.Adelic` → `Lib.Cohomology`：2
- `Lib.Cohomology` → `Lib.Adelic`：2
- `New.UpperBound` → `New.OneLift`：2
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
- `Lib.Cyclotomic` → `Lib.PadicComparison`：1
- `New.Appendix` → `Lib.Shimura`：1
- `New.Derivatives` → `Lib.Cohomology`：1
- `New.Spanning` → `Lib.CM`：1

宣言にだけある辺（上位 20。数は宣言の辺の本数）：

- `New.OneLift` → `New.Reduction`：15132
- `New.Spanning` → `New.Reduction`：5304
- `New.Determinant` → `Lib.ClassField`：2445
- `New.OneLift` → `Lib.ClassField`：1609
- `New.Reduction` → `Lib.Adelic`：684
- `New.Reduction` → `New.Foundation`：605
- `New.Determinant` → `Lib.GLn`：585
- `New.Congruences` → `Lib.Cohomology`：501
- `New.Determinant` → `Lib.DiscreteSeries`：387
- `Lib.Cohomology` → `Lib.PadicHodge`：380
- `New.Congruences` → `Lib.GLn`：197
- `Lib.PadicComparison` → `Lib.ClassField`：150
- `New.Reduction` → `Lib.GLn`：127
- `Lib.PadicHodge` → `Lib.Adelic`：52
- `New.Derivatives` → `Lib.ClassField`：50
- `Lib.Cohomology` → `Lib.ClassField`：48
- `Lib.CM` → `Lib.Adelic`：45
- `New.Spanning` → `Lib.LocalGL`：43
- `Lib.Shimura` → `Lib.GaloisRep`：37
- `Lib.Cyclotomic` → `Lib.Adelic`：22

