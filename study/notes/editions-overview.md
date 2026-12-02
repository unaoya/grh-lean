# 二つの版の外観の比較（2026-11-27）

書いたのは Claude。数字は `study/data/grh-compact/` と `study/data/grh/` の機械の集計から写した（同じ道具を両方に当てた）。解釈は推測を含み、そう書いた所がある。

## 検査

| | grh-compact | grh |
|---|---|---|
| ビルド | 成功（9843 ジョブ、エラー 0、`sorry` 0、警告 300） | 成功（9852 ジョブ、エラー 0、`sorry` 0、警告 10） |
| 五つの定理の公理 | `propext`・`Classical.choice`・`Quot.sound` | 同じ |

## 規模と書き方

| | grh-compact | grh |
|---|---:|---:|
| ファイル | 794 | 803 |
| 行（空行・注釈を含む） | 112,827 | 477,124 |
| 宣言（自動生成を親に寄せた後） | 12,741 | 26,626 |
| うち Lib ／ New | 9,636 ／ 3,096 | 16,321 ／ 10,296 |
| docstring のある宣言 | 49% | 89% |
| `New.grh` の閉包 | 12,309（96.6%） | 25,654（96.3%） |
| `star_inequality` の下の New の宣言 | 3,018 | 9,824 |
| その New の中での深さ | 72 | 86 |

- 宣言の名前が同じもの（`New.` の有無を無視）：5,978。New に限ると、compact の 3,096 のうち 997（32%）。パスが同じファイル 74、中身まで同じファイルは `Statements.lean` だけ。**二つは独立した書き直しで、名前で対応を付けられるのは一部だけ**。

## 議論の骨格

| | grh-compact | grh |
|---|---|---|
| 主定理から主不等式まで | `New.grh` → `eventually_primeError_le_rpow` → `star_inequality` | `New.grh` → `eventually_primeRemainder_le_rpow` → `eventually_primeRemainder_natCast_le` → `Data.primeRemainder_le` → `New.star_inequality` |
| 主不等式が使う A・B・C | C（`integral_forms_long`）と、A と B をまとめた `exists_family_covolumeSq_le` | A（`span_short_integralRamified_eq_top`・`indexLe_normalizedPoincare` の二つ）、B（`enough_forms`）、C（`integral_forms_long`）を別々に。GUIDE の書き方どおり |
| `star_inequality` の直下の枝（New の宣言 10 以上） | 7 | 37 |
| 一番大きい枝 C | 793 宣言・97 ファイル・17 フォルダ | 3,887 宣言・144 ファイル・8 フォルダ |

- grh では、枝が細かく分かれている（37 本）。小さめの補題が、複数の枝から使われて支配木で主不等式の直下に出るため（推測：grh は中間の主張を細かく名前で立てている）。

## ファイルとディレクトリ

| | grh-compact | grh |
|---|---:|---:|
| 直接の import のうち、宣言を直接使うもの | 74% | 96% |
| 宣言の依存からは要らない import の候補 | 138（10%） | 51（3%） |
| New の 2 段目のフォルダ | 18 | 9（議論の段の順：Reduction、Derivatives、UpperBound、Spanning、Determinant、OneLift、Congruences、Appendix） |
| New のフォルダの輪 | 18 フォルダ全部で一つ | 9 フォルダのうち 7 で一つ |
| New のフォルダの逆向きの辺（並べた時の重み） | 5.4% | 1.3% |
| 逆向きの辺を持つ New のファイル | 62 / 219 | 36 / 306 |
| 枝に対して純度 100% のファイル | 142 / 219 | 186 / 304 |

- Lib はどちらも 16〜18 フォルダが一つの輪で、逆向きの辺は 6.2%（同じ程度）。Lib は New を使わない（両方）。

## 見立て（推測を含む）

- **grh は、読むための版として作られている**：docstring が 9 割、フォルダが議論の段に沿い、import がきれいで、フォルダの逆向きの辺が少ない。A・B・C が GUIDE と同じ名前の別々の定理になっている。付属の `CONTENTS.md`（全ファイルの題）と `INDEX.md`（結果と出典）もある。
- **compact は、短く書くために作られている**（README）：New が 3,096 宣言と小さく、骨格（支配木の枝 7 本）が見やすい。その代わり、A と B が一つの定理にまとめられ、存在定理を `choose` で定義に埋め込む書き方がある（`edge-kinds.md`）。docstring は半分。
- **両方の役に立て方**：二つは独立した書き直しなので、両方に同じ形で現れる中間の主張は、議論の本質である見込みが高い。片方にしかない段は「別の議論」の候補（両方の README）。

## 選び方の案

1. **grh を主に読み、compact を見取り図と照合に使う**：本文（主張・docstring・ファイルの題）は grh で読む。compact の小さい骨格（7 本の枝）を全体の地図にし、grh の 37 本の枝を compact の枝に対応付ける。
2. **compact を主に読む**：小さいので速いが、docstring が少なく、書き方の癖（`choose`、A＋B のまとめ）を毎回ほどく必要がある。
3. **段ごとに選ぶ**：骨格と枝の対応は compact で、各枝の中は grh で。

まだ確かめていないこと：grh にも存在定理を `choose` する定義があるか（`choose_uses.lean` は 3 分で走る）。二つの版の同じ名前の宣言の主張が同じか（型の指紋がまだ無い）。grh の概念の木（定義 5,322、New の定義は compact の約 2.5 倍）。

## 追加の確認（2026-11-27）

1. **grh にも、存在定理を `choose` して作る定義がある**（New で 59 か所。`decls.choose.tsv`）。`Data.filling`（`exists_besselSystem`）、`Filling.Fits.poincareMap`、`Data.besselForm` など。シーソーの定数は `Data.seesawConst` として定義に立ててあるが、中身は定義の中の存在の証明を `choose` している。辺の種類で見直すと（`grh/edge-kinds.md`）、合成持ち上げとシーソー恒等式は A だけの道具になる（B から届くのは存在の辺だけ）。
2. **C が Spanning（filling 側）の道具に入る道は、grh でも「目標の形式の空間 ≠ 0」（`Data.finrank_targetForms_ne_zero`）を通る**。compact の `finrank_rows_ne_zero` と同じ形。二つの独立した書き直しが同じ形なので、これはカスプ形式の存在をポアンカレ級数から示す、本当に重い段かもしれない（推測。`refactor-ideas.md` の案 2 に注記した）。
3. **枝の対応**（`editions-branch-map.md`。同じ名前の宣言での照合）：compact の C ↔ grh の C、compact の A＋B（中身は A）↔ grh の合成持ち上げの評価 `exists_err_gaugeLe_compositeLift`（UpperBound）、compact の filling ↔ grh の B `enough_forms` と Filling の評価の枝（振幅の和、項の大きさ、リンクの分割、二次モーメント）、compact のシーソー ↔ grh のシーソー恒等式と `exists_poincareAt_eq_poincareMap_comp`、ベッセルの系 ↔ ベッセルの系。compact の交換恒等式は grh では C の中。名前が重ならない枝も多い（grh の Appendix の離散系列、Derivatives の正規形など）。
4. **概念の木を grh で作る場合の規模**：New の定義 2,138（compact 1,039）。compact の分類を名前で移せるのは 406 で、新たに読む定義は 1,732。compact で 1,044 を読んだエージェントの費用の約 1.7 倍。

## 訂正（2026-12-03。短い版との比べの調査 `findings-compact-*.md` による）

- 「追加の確認」の 2（目標の形式の空間 ≠ 0 は、二つの版が同じ形なので、本当に重い段かもしれない）：いまの整理した版（`grh-snapshot`）では、二つのレベルの素数での射影の跡で、解析を使わずに示している。重い段ではなかった。
- 「見立て」の「二つは独立した書き直しなので、両方に同じ形で現れる中間の主張は、議論の本質である見込みが高い」：二つの版は、共通の原型（Alpöge の証明）から分かれた書き直しで、名前の半分ほどと、定数までが一致する所がある。一致は、同じ原型を写した結果と読むべきで、この見方は取り下げる。
- 指紋の比べの「Cohomology と PadicComparison は別の形式化」：grh の側の名前の頭に `New.Variety.` が付いていたための見かけ。外すと、compact の名前の 7〜8 割が grh にもある。
