# study：grh-lean を理解するための作業場

このフォルダは、リポジトリ `grh-lean`（`grh/` と `grh-compact/`）を**読んで理解する**ための作業場。元の二つのフォルダは読むだけにして、書き換えない。Lean のコードの整理（リファクタリング）は、案を記録するだけで実施しない。

**この資料について**：既存の Lean の形式化の構造を調べた読解資料。両版のビルドと、五つの主定理の公理の出力を確かめた（Comparator は走らせていない）。解説には AI による読解と分類を含む。grh-lean の証明は機械の検査を通っただけで、数学者が通して読んだものではない。この資料は、証明が正しいとは主張しない。

作った日：2026-11-27、更新：2026-11-28。Naoya Umezaki が Claude（AI）と作った。文章はすべて Claude が書いた。人間の著者は、内容をすべて理解・確認しているわけではない。事実はファイルを開いて確かめたことだけを書き、確かめていないことはそう書いてある。機械の値と AI の判断は分けて置く（HTML では「生」「集計」「AI」の印）。コードを調べるときは、両方の版で調べて版を明記する。

## まず読むもの

ブラウザで読むなら <https://unaoya.github.io/grh-lean/>（下の PDF と HTML を置いたサイト。`main` にプッシュすると `.github/workflows/pages.yml` が作り直す）。

| 目的 | ファイル |
|---|---|
| 証明の全体の筋（数学） | [notes/outline-jet.pdf](notes/outline-jet.pdf)：jet の評価を軸にした大枠（下書き）。付録に両版の Lean の場所 |
| 主不等式の仕組み（数学） | [notes/mainineq-grh.pdf](notes/mainineq-grh.pdf)：上界・下界の中身、主項の出どころ、数論幾何の役割 |
| 主不等式から GRH まで（数学） | [notes/endgame-grh.pdf](notes/endgame-grh.pdf)：誤差項、片側の評価、Landau の補題、GRH |
| コードの分析（一覧） | [report/index.html](report/index.html)（二つの版を一枚に。各節の見出しの下のボタンで grh と grh-compact を切り替える。目次の上のボタンで全部の節をまとめて切り替える）：依存の地図、部とステップ、合流点、数論幾何への到達、choose、二つの版の比較。**ダウンロードしてブラウザで開く**（GitHub の画面では HTML として表示されない。開くと Google Fonts と cdnjs を読み込む） |
| 調査の要約 | [notes/findings-grh.md](notes/findings-grh.md)、[notes/findings-grh-compact.md](notes/findings-grh-compact.md)、二つの版の比較 [notes/editions-overview.md](notes/editions-overview.md) |

## 方針の文書（最初に書いたもの）

| ファイル | 中身 |
|---|---|
| [01-what-is-here.md](01-what-is-here.md) | このリポジトリに何が在るか。規模と見取り図 |
| [02-approach.md](02-approach.md) | 考え方と進め方（段 0〜4） |
| [03-existing-tools.md](03-existing-tools.md) | 既存の道具で使えるもの（`tools/vendor/`） |
| [04-new-tools-spec.md](04-new-tools-spec.md) | 新しく作る道具の仕様と、全部に共通の決まり |

## フォルダ

| フォルダ | 中身 |
|---|---|
| `notes/` | 文書。数学の解説は TeX と PDF（`outline-jet`・`mainineq-grh`・`endgame-grh` の `.tex`・`.pdf`。作り方は `latexmkrc`：このフォルダで `latexmk`）、調査の要約と記録は Markdown。詳しくは [notes/README.md](notes/README.md) |
| `report/` | コードの分析の HTML（`index.html`：二つの版を一枚に、データを中に埋め込んだもの。`tools/build_html_combined.py` で作る） |
| `data/<版>/` | Lean から取り出した生のデータ（`decls.*.tsv`：宣言の表と依存、`decls.choose.tsv`）と、その集計（`summary.md`、`new-graph.md`、`star-structure.*`、`edge-kinds.*`、`bound-composition*.md`、`main-term-frontier.md` ほか）。compact の概念の木は `data/grh-compact/concept/`（エージェントの出力は `agent/`） |
| `data/parts/` | 主不等式の宣言の、部とステップへの振り分け。振り分け表・頂点の表・土台の名前（`*.csv`）は AI の判断、結果（`parts-*`、`steps-*`）は集計 |
| `data/choose/` | choose で作る定義と、選ばれる存在定理が構成的かの分類 |
| `data/editions/` | 二つの版の同じ名前の宣言の主張の比べ（型の指紋） |
| `data/`（直下） | ビルドのログ（`build-*.log`）、公理の表示（`axioms-*.txt`）、二つの版の枝の対応、数論幾何への到達（`lib-arith-reach.txt`）、台帳（`reading-ledger.csv`、`questions.csv`） |
| `tools/` | 道具（全部読むだけ）。一覧と使い方は [tools/README.md](tools/README.md)。調べるときは、まず `tools/dg.py`（両方の版で `both`） |
| `site/` | 上のサイトの入口のページ（`index.html`）。サイトには、これと `report/index.html`、`notes/` の PDF を置く |
| `tools/adhoc/` | 一度だけ実行した作業のスクリプト。今後も使えそうなものは `tools/` の道具にする |
| `tools/vendor/` | ほかのプロジェクトから写した道具（`PROVENANCE.md`） |
| `background/lessons-2026-11-27/` | 三つの形式化プロジェクトから洗い出した知見（考え方の出どころ） |

## いまの状態（2026-11-28）

- **段 0（検査の再現）**：済み。両版ともビルド成功（compact 9,843 ジョブ、grh 9,852 ジョブ）、`sorry` なし。五つの定理の公理は `propext`・`Classical.choice`・`Quot.sound` だけ（`data/axioms-*.txt`）。Comparator は走らせていない。
- **段 1（自前の地図）**：済み。両版の宣言の表、閉包、支配木、三つの水準の依存、引用数、`star_inequality` の枝、辺の種類、New から使われる Lib の宣言（出口）（`report/`）。出口の主張の一覧と `notes/map.md` は作っていない（地図は HTML にまとめた）。
- **段 2（上から読む）**：主に grh で進めた。主不等式から GRH まで（`endgame`）、主不等式の上界・下界の仕組み（`mainineq`）、jet の評価を軸にした大枠（`outline`）。主項が上界と下界の両方に出る理由（同じ jet を反対向きに評価する）と、数論幾何の役割（良いひねりの存在のためだけ。compact はトレースの比較にも）を、両版のコードで確かめた。
- **コードの構造**：主不等式の宣言を大枠の部とステップに振り分け、共通の土台に名前を付けた（`data/parts/`、`notes/parts-and-steps.md`）。choose の書き換えの見込み、Lean の整理の案は `notes/refactor-ideas.md`（記録だけ）。
- **段 4（二つの版の比較）**：一部。外観、枝の対応、同じ名前の宣言の主張の比べ（Lib も独立の書き直しで、同じ名前の約 7 割は主張が同じ）、議論の違いの例（B の次元の等式を、grh は跡公式、compact はガロア表現で示す）。
- **まだ**：段 3（Lib の背景の点検。既知の結果として深追いしない方針）、証明の細部（鋭さの定理、交換恒等式、Congruences など）、仕様の道具 3〜7・9。台帳（`reading-ledger.csv`、`questions.csv`）は作った日のままで、その後の調査を反映していない。
- **git**：2026-11-28 に、公開する分をコミットした（下の「公開しているもの・していないもの」）。

## 公開しているもの・していないもの

GitHub のリポジトリには、次のものを入れていない（ルートの `.gitignore`）。手元の作業場にはある。

- `data/` の `.tsv`・`.json` と、`report/` の下のフォルダ（版ごとの中間の HTML と、横に置く JSON）：道具の出力で、作り直せる（下の「作り直す例」）。二つの版を一枚にした `report/index.html` は、データを中に埋め込んでいるので、そのまま入れてある。
- `notes/` の TeX の途中ファイル（`latexmk` は `.build/` に出して、終わったら消す）。
- `tools/vendor/`（ほかのプロジェクトから写した道具）、`background/`（ほかのプロジェクトの記録）：ほかのプロジェクトの内部の情報と、手元の環境の情報を含むため。

### 作り直す例

宣言の表を作って、`New.grh` を問い合わせるまで（grh の版。compact は `grh` を `grh-compact` に替える）。道具の全体は [tools/README.md](tools/README.md)。

1. 版をビルドする（ルートの README の Build。`cd grh && lake exe cache get && lake build`）。
2. 宣言の表と依存を書き出す（同梱の `data/grh/module-list.txt` を使う）：
   ```
   cd grh
   lake env lean --run ../study/tools/dump_decls.lean ../study/data/grh/module-list.txt ../study/data/grh/decls
   lake env lean --run ../study/tools/choose_uses.lean ../study/data/grh/module-list.txt ../study/data/grh/decls.choose.tsv
   cd ..
   ```
3. 問い合わせる：`python3 -I study/tools/dg.py grh info New.grh`

期待する結果：`New.grh` は `New.Reduction.OneSidedBound` の定理で、閉包が 25,678 宣言（うち New 9,953）。3 は、2 の出力（`decls.decls.tsv`・`decls.deps.tsv`・`decls.choose.tsv`）だけで動くことを確かめた（2026-11-28）。2 を何もない所から走らせ直すことは、まだ試していない。

## ライセンス

study/ は Naoya Umezaki が Claude とともに作ったもので、元のリポジトリには含まれない。
Copyright (c) 2026 Naoya Umezaki。Apache License 2.0 で公開する（ルートの [LICENSE](../LICENSE)）。

- `grh/`・`grh-compact/` のコード・文書から引いた部分（宣言の名前、主張、docstring など）は、元の表示に従う：Apache License 2.0、Copyright 2026 Anthropic, PBC（各フォルダの `NOTICE`・`ATTRIBUTION.md`）。
- `tools/dump_decls.lean` と `tools/concept_tree.py` は、SerrePositivity（Copyright (c) 2026 Naoya Umezaki、Apache License 2.0）の道具を直したもの。
