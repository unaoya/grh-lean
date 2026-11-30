# 依存の三つの水準の突き合わせ：`study/data/grh-snapshot/decls`

生成：`study/tools/deps_levels.py`。材料は `dump_decls.lean` の生の出力（`modules.tsv`、`deps.tsv`）。機械の集計。

## 1. 宣言の依存は、import の推移閉包に入っているか

- 宣言の辺から作ったモジュールの組：16134。import の推移閉包の組：117579（宣言で実際に使われる組の割合 13.7%）
- 閉包の外の組：0（0 でなければ材料の誤り）

## 2. 直接の import の分類（ファイルの水準）

直接の import（本体どうし）：2099

| 分類 | 本数 | 割合 |
|---|---:|---:|
| 直接使う | 1931 | 92.0% |
| 経由で要る | 34 | 1.6% |
| 要らない候補 | 134 | 6.4% |

「要らない候補」は、宣言の依存からは要らないが、記法・属性・`simp` の集合・インスタンスのためかもしれない。`lake shake` で確かめる前の候補。

要らない候補の多いフォルダ（import する側）：`Lib.General` 28、`Lib.Adelic` 13、`Lib.Weil` 13、`New.UpperBound` 10、`New.Spanning` 9、`Lib.DiscreteSeries` 8、`Lib.ClassField` 7、`Lib.Shimura` 7、`Lib.GaloisRep` 6、`New.Derivatives` 5

## 3. ディレクトリの水準

- フォルダ（2 段目）：30。import から作ったフォルダの辺：204。宣言から作った辺：251
- import にだけある辺（その import を通って宣言を直接は使わない）：16。宣言にだけある辺（直接の import は無く、推移的に届いて使う）：63
- 輪（2 つ以上のフォルダの強連結成分）：import の水準 2、宣言の水準 2
    - import：15 フォルダ：`Lib.Adelic`、`Lib.Analytic`、`Lib.CM`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.General`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`
    - import：8 フォルダ：`New.Congruences`、`New.Derivatives`、`New.Determinant`、`New.Foundation`、`New.OneLift`、`New.Reduction`、`New.Spanning`、`New.UpperBound`
    - 宣言：15 フォルダ：`Lib.Adelic`、`Lib.Analytic`、`Lib.CM`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.General`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`
    - 宣言：8 フォルダ：`New.Congruences`、`New.Derivatives`、`New.Determinant`、`New.Foundation`、`New.OneLift`、`New.Reduction`、`New.Spanning`、`New.UpperBound`

import にだけある辺（上位 20。数は import の本数）：

- `Lib.DiscreteSeries` → `Lib.Shimura`：4
- `Lib.Cohomology` → `Lib.Adelic`：2
- `New.UpperBound` → `New.OneLift`：2
- `Lib.Base` → `Lib.Speed`：1
- `Lib.ClassField` → `Lib.Base`：1
- `Lib.Adelic` → `Lib.SiegelWeil`：1
- `Lib.GLn` → `Lib.Shimura`：1
- `Lib.Adelic` → `Lib.PadicComparison`：1
- `Lib.Analytic` → `Lib.Base`：1
- `Lib.GaloisRep` → `Lib.PadicComparison`：1
- `Lib.ClassField` → `Lib.PadicComparison`：1
- `Lib.Cyclotomic` → `Lib.PadicComparison`：1
- `New.Spanning` → `Lib.CM`：1
- `New.OneLift` → `New.Congruences`：1
- `New.UpperBound` → `Lib.Base`：1
- `New.Main` → `New.Reduction`：1

宣言にだけある辺（上位 20。数は宣言の辺の本数）：

- `New.OneLift` → `New.Reduction`：18031
- `New.Congruences` → `Lib.Adelic`：7534
- `New.Spanning` → `New.Reduction`：6753
- `New.Derivatives` → `New.Reduction`：5014
- `New.Determinant` → `Lib.ClassField`：2363
- `New.OneLift` → `Lib.ClassField`：1502
- `New.OneLift` → `Lib.GLn`：1486
- `New.Reduction` → `Lib.Adelic`：1063
- `New.Congruences` → `Lib.Cohomology`：591
- `New.Determinant` → `Lib.DiscreteSeries`：399
- `Lib.Cohomology` → `Lib.PadicHodge`：380
- `Lib.CM` → `Lib.Weil`：354
- `Lib.Weil` → `Lib.GLn`：344
- `New.Congruences` → `Lib.GLn`：198
- `New.Derivatives` → `Lib.GLn`：124
- `Lib.PadicComparison` → `Lib.ClassField`：123
- `Lib.Cyclotomic` → `Lib.Adelic`：79
- `Lib.PadicHodge` → `Lib.Adelic`：76
- `Lib.CM` → `Lib.Adelic`：73
- `New.Reduction` → `Lib.GLn`：70

