# 依存の三つの水準の突き合わせ：`study/data/grh-snapshot/decls`

生成：`study/tools/deps_levels.py`。材料は `dump_decls.lean` の生の出力（`modules.tsv`、`deps.tsv`）。機械の集計。

## 1. 宣言の依存は、import の推移閉包に入っているか

- 宣言の辺から作ったモジュールの組：15746。import の推移閉包の組：104423（宣言で実際に使われる組の割合 15.1%）
- 閉包の外の組：0（0 でなければ材料の誤り）

## 2. 直接の import の分類（ファイルの水準）

直接の import（本体どうし）：1986

| 分類 | 本数 | 割合 |
|---|---:|---:|
| 直接使う | 1862 | 93.8% |
| 経由で要る | 26 | 1.3% |
| 要らない候補 | 98 | 4.9% |

「要らない候補」は、宣言の依存からは要らないが、記法・属性・`simp` の集合・インスタンスのためかもしれない。`lake shake` で確かめる前の候補。

要らない候補の多いフォルダ（import する側）：`Lib.General` 22、`Lib.Adelic` 10、`Lib.DiscreteSeries` 8、`Lib.Weil` 7、`Lib.Shimura` 7、`New.Spanning` 7、`Lib.ClassField` 6、`Lib.GaloisRep` 5、`Lib.GLn` 4、`Lib.Cohomology` 4

## 3. ディレクトリの水準

- フォルダ（2 段目）：29。import から作ったフォルダの辺：191。宣言から作った辺：238
- import にだけある辺（その import を通って宣言を直接は使わない）：14。宣言にだけある辺（直接の import は無く、推移的に届いて使う）：61
- 輪（2 つ以上のフォルダの強連結成分）：import の水準 2、宣言の水準 2
    - import：15 フォルダ：`Lib.Adelic`、`Lib.Analytic`、`Lib.CM`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.General`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`
    - import：7 フォルダ：`New.Congruences`、`New.Derivatives`、`New.Determinant`、`New.OneLift`、`New.Reduction`、`New.Spanning`、`New.UpperBound`
    - 宣言：15 フォルダ：`Lib.Adelic`、`Lib.Analytic`、`Lib.CM`、`Lib.ClassField`、`Lib.Cohomology`、`Lib.DiscreteSeries`、`Lib.GLn`、`Lib.GaloisRep`、`Lib.General`、`Lib.LocalGL`、`Lib.PadicComparison`、`Lib.PadicHodge`、`Lib.Shimura`、`Lib.SiegelWeil`、`Lib.Weil`
    - 宣言：7 フォルダ：`New.Congruences`、`New.Derivatives`、`New.Determinant`、`New.OneLift`、`New.Reduction`、`New.Spanning`、`New.UpperBound`

import にだけある辺（上位 20。数は import の本数）：

- `Lib.DiscreteSeries` → `Lib.Shimura`：4
- `Lib.Cohomology` → `Lib.Adelic`：2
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
- `New.UpperBound` → `Lib.Base`：1
- `New.Main` → `New.Reduction`：1

宣言にだけある辺（上位 20。数は宣言の辺の本数）：

- `New.OneLift` → `New.Reduction`：17961
- `New.Congruences` → `Lib.Adelic`：8784
- `New.Spanning` → `New.Reduction`：6889
- `New.Determinant` → `Lib.ClassField`：2348
- `New.OneLift` → `Lib.ClassField`：1481
- `New.OneLift` → `Lib.GLn`：1475
- `New.Reduction` → `Lib.Adelic`：1462
- `New.Determinant` → `New.Derivatives`：665
- `New.Congruences` → `New.Derivatives`：593
- `New.Congruences` → `Lib.Cohomology`：550
- `New.Determinant` → `Lib.DiscreteSeries`：396
- `Lib.Cohomology` → `Lib.PadicHodge`：382
- `Lib.Weil` → `Lib.GLn`：344
- `New.Congruences` → `Lib.GLn`：194
- `New.Spanning` → `New.Derivatives`：160
- `New.Derivatives` → `Lib.GLn`：124
- `Lib.PadicComparison` → `Lib.ClassField`：118
- `Lib.CM` → `Lib.Weil`：110
- `Lib.Cyclotomic` → `Lib.Adelic`：81
- `New.Reduction` → `Lib.GLn`：81

