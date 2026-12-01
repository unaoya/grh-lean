# 依存の三つの水準の突き合わせ：`study/data/grh-snapshot/decls`

生成：`study/tools/deps_levels.py`。材料は `dump_decls.lean` の生の出力（`modules.tsv`、`deps.tsv`）。機械の集計。

## 1. 宣言の依存は、import の推移閉包に入っているか

- 宣言の辺から作ったモジュールの組：18650。import の推移閉包の組：172767（宣言で実際に使われる組の割合 10.8%）
- 閉包の外の組：1（0 でなければ材料の誤り）

## 2. 直接の import の分類（ファイルの水準）

直接の import（本体どうし）：2814

| 分類 | 本数 | 割合 |
|---|---:|---:|
| 直接使う | 2182 | 77.5% |
| 経由で要る | 168 | 6.0% |
| 要らない候補 | 464 | 16.5% |

「要らない候補」は、宣言の依存からは要らないが、記法・属性・`simp` の集合・インスタンスのためかもしれない。`lake shake` で確かめる前の候補。

要らない候補の多いフォルダ（import する側）：`New.UpperBound` 106、`New.Spanning` 67、`New.OneLift` 53、`Lib.General` 37、`New.Determinant` 33、`New.Foundation` 24、`New.Reduction` 21、`Lib.Adelic` 20、`Lib.Weil` 20、`New.Derivatives` 14

## 3. ディレクトリの水準

- フォルダ（2 段目）：30。import から作ったフォルダの辺：199。宣言から作った辺：215
- import にだけある辺（その import を通って宣言を直接は使わない）：23。宣言にだけある辺（直接の import は無く、推移的に届いて使う）：39
- 輪（2 つ以上のフォルダの強連結成分）：import の水準 2、宣言の水準 2
    - import：12 フォルダ：`Lib.Adelic`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`
    - import：9 フォルダ：`New.Appendix`、`New.Congruences`、`New.Derivatives`、`New.Determinant`、`New.Foundation`、`New.OneLift`、`New.Reduction`、`New.Spanning`、`New.UpperBound`
    - 宣言：12 フォルダ：`Lib.Adelic`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`
    - 宣言：9 フォルダ：`New.Appendix`、`New.Congruences`、`New.Derivatives`、`New.Determinant`、`New.Foundation`、`New.OneLift`、`New.Reduction`、`New.Spanning`、`New.UpperBound`

import にだけある辺（上位 20。数は import の本数）：

- `Lib.DiscreteSeries` → `Lib.Shimura`：4
- `Lib.Weil` → `Lib.Cohomology`：4
- `Lib.Adelic` → `Lib.Cohomology`：2
- `Lib.Cohomology` → `Lib.Adelic`：2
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
- `New.OneLift` → `Lib.Speed`：1
- `New.Spanning` → `Lib.CM`：1
- `New.Spanning` → `Lib.Cohomology`：1

宣言にだけある辺（上位 20。数は宣言の辺の本数）：

- `New.Spanning` → `New.Reduction`：5292
- `New.OneLift` → `Lib.ClassField`：1644
- `New.Determinant` → `Lib.GLn`：534
- `New.Congruences` → `Lib.Cohomology`：501
- `Lib.Cohomology` → `Lib.PadicHodge`：380
- `New.Reduction` → `Lib.Adelic`：321
- `New.Congruences` → `Lib.GLn`：182
- `Lib.PadicComparison` → `Lib.ClassField`：150
- `New.Reduction` → `Lib.GLn`：69
- `Lib.PadicHodge` → `Lib.Adelic`：52
- `New.Derivatives` → `Lib.ClassField`：50
- `Lib.Cohomology` → `Lib.ClassField`：48
- `New.Spanning` → `Lib.LocalGL`：46
- `Lib.CM` → `Lib.Adelic`：45
- `Lib.Shimura` → `Lib.GaloisRep`：37
- `Lib.Cyclotomic` → `Lib.Adelic`：22
- `Lib.SiegelWeil` → `Lib.GLn`：19
- `Lib.CM` → `Lib.Weil`：13
- `Lib.GaloisRep` → `Lib.Cohomology`：13
- `New.Determinant` → `New.Derivatives`：13

