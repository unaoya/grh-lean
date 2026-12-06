# 道具の一覧

grh-lean を読むための道具。全部読むだけで、元の `grh/`・`grh-compact/` は書き換えない。出力は `study/data/`（生と集計）、`study/report/`（HTML）、`study/notes/`（文書）。決まりは `study/04-new-tools-spec.md` の「全部に共通の決まり」。

**調べるときは、まず `dg.py`**。その場でスクリプトを書く前に、ここのサブコマンドで足りるかを見る。足りなければ、部品を `depgraph.py` に足してから使う（その場で書いたスクリプトが今後も使えそうなら、道具にする）。

## 1. Lean から取り出す（生）

各版のフォルダ（`grh/` か `grh-compact/`）で `lake env lean --run ../study/tools/<道具>.lean …` として実行する。ビルド済みであること。

| 道具 | 出すもの | 仕様の道具 |
|---|---|---|
| `dump_decls.lean` | 宣言の表と依存（`data/<版>/decls.*.tsv`） | 道具 1 |
| `extract_defs.lean` | 定義の読み札（名前・型・docstring） | 道具 4 の材料 |
| `choose_uses.lean` | 定義の値の中で choose される存在定理（`decls.choose.tsv`） | 道具 1 の `uses_choice_def` |
| `choose_witness.lean` | choose される存在定理の証明が構成的か（`data/choose/`） | — |
| `type_fingerprints.lean` | 宣言の主張の指紋（`data/editions/`） | 道具 8 |
| `snapshot_decls.lean` | 一つの時点の宣言の表（名前・モジュール・種類・型の指紋・値の指紋・自動生成か・表示した主張の指紋と冒頭）。module system のファイルも読める。`snapshot_diff.py` の入力 | — |
| `exists_theorems.lean` | `New` の定理のうち、結論の先頭が `∃`・`∃!` のものの一覧（存在定理を値の定義に書き換える作業の、対象と残りの数。監視のチャットの道具） | — |
| `decl_users.lean` | 宣言ごとに、それを使っている宣言がどのフォルダにあるか（主張で／証明や定義の中身で）。並列の作業で、持ち場をまたいで使われている宣言を取り出す（監視のチャットの道具） | — |
| `struct_exists_fields.lean` | フィールドに存在命題を持つ構造体と、それに触れている宣言（監視のチャットの道具） | — |
| `exists_graph.lean` | 存在定理どうしの参照（`New` の存在定理が、どの `Lib`・Mathlib の存在定理に届くか。監視のチャットの道具） | — |
| `section_files.py` | TeX の文書の小節ごとに、その小節の `\\leanhead` が引く Lean のファイルの一覧の行（「Lean のファイル：…」）を置く・作り直す。既定は、もう行がある小節だけ。`--init` で、`\\leanhead` のある全部の小節に置く。`fill_leanhead.py` の後に回す（取り込みの道具が回す） | 文書（TeX） |
| `intake_snapshot.sh` | 印の取り込みを一続きで行う：`grh-export` の版の確かめ → `grh-snapshot` へ写す → 集計の作り直し → 文書の名前と場所の付け替え → 公開用の写し `grh-refactored/` の取り出し → 確かめ（**`grh-snapshot/src` と `grh-refactored/src` が同じこと**、文書の参照、案内の文書、まとまりの順と独立、読み合い）。`--build` で PDF とサイトも。コミットと知らせはしない。使い方は冒頭の注釈 | `grh-snapshot/`、`grh-refactored/`、`study/data/grh-snapshot/`、文書 |
| `import_use.py` | import の行ごとに、その先の宣言を実際に使っているかを、宣言の依存で調べる。(1) 先の宣言を直接使っていない import の行（通り道としても要らないものに印）、(2) 同じまとまりの中で別の下位フォルダを import している行と原因の宣言、互いに import し合う下位フォルダの組。記法・属性・instance だけのための import は見えないので、出た行は候補 | `study/data/<版>/import-use-unused.tsv`、`import-use-cross.tsv` |
| `unreached_decls.py` | 主定理（既定は Main の五つ）から、型と値の参照をたどって届かない宣言の一覧。自動生成かどうか、親が届くか、行数つき（`dead_decls.lean` と同じ問いを、取り出し済みのデータから答える。ビルドの成果物が要らない） | `study/data/<版>/unreached-decls.tsv` |
| `dead_decls.lean` | 五つの主定理から、型と証明の項の参照をたどって届かない宣言の一覧（`New`・`Lib`。使われていない宣言の整理に。監視のチャットの道具） | — |
| `unused_decls.lean` | `New` の宣言のうち、ほかの宣言から直接参照されていないものの一覧。**構造体のフィールドの取り出しを数え落とすので、数は多めに出る**。二つの時点を比べて、新しく使われなくなったものを探すのに使う。全体の数を見るなら `dead_decls.lean` | — |

## 2. 依存グラフを調べる（共通の部品とコマンド）

| 道具 | 中身 |
|---|---|
| `depgraph.py` | 共通の部品：読み込み（辺の見方つき）、名前の解決、閉包（除く・止まる頂点つき）、最短の道、フォルダごとの数、合流点、入口の辺、名前の検索。ほかの道具もこれを使う（`bound_composition.edges` 経由を含む） |
| `dg.py` | 調べるコマンド。`python3 -I study/tools/dg.py <grh｜grh-compact｜both> [--view 見方] <search｜info｜closure｜path｜compare｜frontier｜entries｜graph｜names> …`。`both` で両方の版。使い方は先頭の注釈。`graph` は依存の図（辺の種類の描き分け、`--elide` で入りも出も一本の節点を省く、`--nodes` で挙げた宣言だけの縮約）。`names` は呼び名の表 |
| `summarize_decls.py` | 宣言の表の集計、自動生成の宣言を親に寄せる `fold_parents`、`resolve`（道具 2） |
| `concept_tree.py` | 概念の木と、宣言の表の読み込み `load`（ほかの道具の土台） |

## 3. 報告を作る道具（`data/` に結果を書く）

一度決めた問いの結果を作り直すためのもの。結果のファイル名は各道具の先頭の注釈にある。

| 道具 | 結果 | 問い |
|---|---|---|
| `graph_new.py` | `new-graph.md`、支配木 | New の構造 |
| `deps_levels.py` | `deps-levels.*` | ディレクトリ・ファイル・宣言の依存の対応 |
| `folder_order.py` | `folder-order.*` | フォルダを一列に並べると |
| `cite_counts.py` | `cites.md`、`topdown.json` | 引用数と主定理から下る構造 |
| `star_structure.py`、`branch_layout.py`、`edge_kinds.py`、`edition_map.py` | `star-structure.*` ほか | star_inequality の枝、辺の種類、二つの版の枝の対応 |
| `slice_report.py` | `slice-*.md` | 一つの名前空間の宣言の分布 |
| `bound_composition.py` | `bound-composition*.md` | 上界と下界の閉包の比べ |
| `common_frontier.py` | `main-term-frontier.md` | 上界と下界の主項の合流点 |
| `lib_arith_reach.py` | `data/lib-arith-reach.txt` | 数論幾何はどこから届くか |
| `parts_assign.py` | `data/parts/parts-*.md` | 大枠の文書の部への振り分け |
| `step_owners.py` | `data/parts/steps-*` | ステップ固有の宣言と共通の土台 |
| `choose_summary.py` | `data/choose/witness-summary.*` | choose は構成的か |
| `compare_fingerprints.py` | `data/editions/fingerprints-compare.*` | 二つの版の主張の比べ |
| `star_split.py` | `data/star-split.md` | 主不等式が直接使う宣言を上界・下界に分け、二つの閉包の大きさと共通部分を数える |
| `deduction_layer.py` | `data/<版>/deduction-layer.md` | 主不等式を上界・下界の不等式から出す段の宣言と依存（mermaid の図。HTML の節「主不等式を出す段」） |
| `deduction_parts.py` | `data/deduction-parts.md` | その段の、上界・下界以外の部品の行数と閉包の大きさ |
| `jet_estimates_graph.py` | `data/<版>/jet-estimates-graph.md` | jet の四つの評価それぞれの証明の依存（モジュール単位の図と、直接使う定理の表）。HTML の節「jet の評価の証明の依存」 |
| `decl_graph.py` | `data/<版>/<出力名>.md` | 一つの宣言の証明の依存（New の部分）を宣言ごとの図と表に。節の見出しで枠、`--min-lines` で短い補題を図から省く。例：正規形の一変数の場合（`normal-form-proof`） |
| `contract_graph.py` | `data/<版>/contract-upper.md` | 名前を挙げた宣言だけを残した縮約グラフを、辺の三つの見方（全部・存在を除く・定義の中の定理を除く）で比べる（① ③ と上界・下界・主不等式） |
| `divisibility_error_experiment.py`・`divisibility_error_experiment_axioms.lean` | `data/grh-edit/divisibilityError-experiment/` の前後比較 | `divisibilityError` 実験の型指紋・公理・依存比較。実行手順は [実験報告](../notes/findings-divisibilityError-experiment.md) を参照。 |
| `divisibility_error_experiment_overlay.sh` | 実験用の独立した成果物で利用側を順に検査した記録 | 全体のビルド待ちの間に、対象ファイルの利用側と主定理を単体コンパイルして検査 |
| `divisibility_error_experiment_lock.py` | 全体ビルドの排他実行 | 既存のビルド待ち列で順番を待ち、通常の二枠を同時に取得する |
| `upper_to_e3.py` | `data/<版>/upper-to-e3.md`、`--out` で `upper-to-e1.md`・`lower-to-e1.md`・`lower-to-e2.md`・`lower-to-e4.md` など | 根（上界・下界の不等式）から目標（jet の評価）までの橋と、橋が使うほかの入力。既定は上界から ③。`--edition`・`--roots`・`--targets` で任意の根と目標に使える |
| `check_doc_refs.py` | （標準出力） | 文書（TeX）が名前を挙げている宣言が、ある版のソースに在るか。`--diff` で監視の差分の表と突き合わせる。使い方：`<版のフォルダ> <文書.tex>…` |
| `survey_index.py` | `study/notes/refactor-survey/index.tsv`、`GROUPED.md` | 整理の候補の一覧（`index-*.tsv`）を一つにまとめ、主題 × 型の集計と、主題ごとの一覧を作る。分類の決まりは同じフォルダの `GROUPING.md`。`--edition <版>` で、候補の宣言をその版で引き直し、`index.tsv` に列 now（今の場所）と gone（その版に無い名前）を足す |
| `check_edition_docs.py` | （標準出力） | 版に付いている説明の文書（README、GUIDE、INDEX、CONTENTS など）が、その版のソースと合っているか：パス、宣言の名前、一覧の行数と題、載っていないファイル。使い方：`<版のフォルダ> <データの版> <文書.md>…` |
| `sync_edition_contents.py` | （文書を書き換える） | 版の CONTENTS.md（ファイルの一覧）を、ソースに合わせる：行数、題、無くなったファイル、足されたファイル。最後に大きさのまとめを出す。使い方：`<版のフォルダ> <データの版> [--apply]` |
| `fix_edition_paths.py` | （文書を書き換える） | 版に付いている説明の文書（README、GUIDE、INDEX、CONTENTS）の中の、動いたファイルのパスを付け替える。同じファイル名のファイルが src/ にちょうど一つあるときだけ。決まらないものは一覧で出す。使い方：`<版のフォルダ> <文書.md>… [--apply]` |
| `tex_to_html.py` | 引数のフォルダ（セクションごとの `*.html`、`fig-*.svg`、`style.css`） | TeX の文書（study/notes の様式）から、セクションごとに分けた HTML のページを作る。PDF と同じソースから作るための道具。番号（章、セクション、定理環境、式、図）は TeX と同じ決まりで数え直すので、PDF と一致する。`\ref` は行き先のページへのリンク、`\lean{名前}` と場所は、版の宣言の表で引いてソースの行へのリンクにする。図は lualatex と pdftocairo で SVG に。本文の変換は pandoc。使い方：`<文書.tex> <出力のフォルダ> [--edition 版] [--source-url URL] [--pdf 相対パス]` |
| `build_site.sh` | `study/site/` | 文書（`mainproof`、`endgame-grh`）の HTML のページと、文書の一覧のページを作り直す。使い方：`sh study/tools/build_site.sh [版] [ソースの URL]`。文書を直したら、`latexmk`（PDF）とこの道具（HTML）の両方を回す |
| `dup_fingerprints.lean` | `study/data/<版>/dup-fingerprints.tsv` | 重複を探すための、宣言の型と値の指紋（定理は型、定義は型と値、値の大きさ、値の先頭の定数）。使い方：対象のフォルダで `lake env lean --run ../study/tools/dup_fingerprints.lean <モジュールの一覧> <モジュール名の先頭> <出力.tsv>`。数分かかる |
| `dup_decls.py` | `study/data/<版>/dup-decls.md` | 上の指紋から、主張の式が同じ定理の組、型も値も同じ定義の組、薄い包み（値の小さい定義）を出す。使い方：`<版>` |
| `fill_leanhead.py` | （文書を書き換える） | 文書（TeX）の `\leanhead{宣言}{場所}` のうち場所が空のものを、版の宣言の表から「ファイル:行」で埋める。使い方：`<版> <文書.tex>…`。`--refresh` を付けると、場所が版と合わないもの（ファイルが無い、その行の近くに宣言の名前が無い）を、名前から作り直す |
| `tex_sections.py` | （文書を書き換える） | TeX の文書から、ラベルで区切った範囲を取り出す・差し替える。一つの文書を、章ごとに分担して書き直すときに使う。`extract TEX START END OUT`（`\label{START}` の行から `\label{END}` の行の直前までを書き出す）、`replace TEX START END FRAGMENT`（その範囲を差し替える）、`assemble TEX START END FRAGMENT OUT`（差し替えた全体を別の場所に書く。ビルドの確かめ用） |
| `layout_check.py` | （読むだけ） | フォルダの組み替えの案を、依存のデータで確かめる。案は JSON（まとまりの順と、モジュール名の正規表現 → まとまり）で渡す。まとまりごとの宣言の数と、下のまとまりが上のまとまりを使っている所（逆向きの辺）を、ファイルごとに出す。`layout_check.py 版 案.json`。案の例は `study/notes/layout-plan.json`。ファイルを分ける案は、宣言の単位の上書きの TSV（列：宣言名、行き先のまとまり、行き先のファイル名の案、任意で今のファイル）を `--split 表.tsv` で渡す（何度でも。例は `study/notes/layout-split.tsv`）。そのときは、分けた後のファイルの間の輪も出す。案に無いまとまりは `--group 新=直前のまとまり` で足す。`--decls` で逆向きの辺を宣言の対で一本ずつ出す。`--drop-shared-proofs` で、Lean が使い回す補助の証明 `P._proof_N` だけを通る見かけの辺を除く。使う側から import で届かないモジュールへの辺（後のファイルで作られた `f.eq_1` などを親に寄せたためのもの）は、いつも数えずに別に出す。案の JSON に `"independent": [[まとまり, …], …]` を書くと、違う組のまとまりの間の辺を向きによらず「独立の違反」として出す。`"assume_removed": [[使う宣言, 使われる宣言, 注記], …]` を書くと、Lean の主張の書き換えで消える辺として検査から外し、仮定しなければどの検査の違反になるかを別に出す。ほかに、同じファイル名が二つ以上のまとまりにできる所を注意として出す。`--group` で足すまとまりが案にもう同じ位置にあるときは何もしない |
| `cited_decls.py` | `study/data/cited-decls.txt`（ほかに `.missing.txt`、`.ambiguous.txt`） | 文書（TeX）と道具の設定（JSON）が名前で引いている宣言を、完全な名前の一覧にする（一行に一つ）。監視が、印ごとの差分メモで、この一覧の宣言の変化を別に出すのに使う。`rebuild_data.sh` が作り直す。使い方：`<版> <出力.txt> <文書や設定のファイル>…` |
| `relocate_refs.py` | 文書（TeX）を書き換える | 文書の「ファイル:行」を、ある版から別の版の行に付け直す。使い方：`<元の版> <新しい版> <文書.tex>…`。宣言が別のファイルへ移ったとき（同じ名前の宣言が新しい版にちょうど一つ）は、パスごと付け替える。ファイルごと移った場合（新しい版に元のファイルが無い）も、宣言の名前で追う |
| `rename_refs.py` | （標準出力。`--apply` で文書を書き換える） | 文書の `\lean{…}` の名前を、監視の差分の表（`renamed.tsv`）に沿って付け替える。決まらないものは候補を並べる。使い方：`<renamed.tsv> <文書.tex>… [--apply]` |
| `names.json` | — | 呼び名の表：呼び名（`star`、`Aa`、`e1` など）→ 日本語の名前、宣言の名前、版ごとの違い。`depgraph.Graph.resolve` と `dg.py` が読む。宣言の名前が変わったら、ここだけ直す |
| `rebuild_data.sh` | `data/<版>/` の集計の全部、`--html` で `report/index.html`・`ref.html` | 一つの版について、HTML の材料を全部作り直す。使い方：`sh study/tools/rebuild_data.sh <版> <版のフォルダ> [--lean] [--html]`。失敗した道具は最後に一覧で出る（記録は `data/<版>/rebuild.log`）。`--tables <フォルダ>` で、Lean の表を `lean_tables.sh` の出力から取り込む（`--lean` の代わり。版のフォルダにビルドの成果物が要らない）。同点の行の並びが揺れないように、ハッシュの種を固定して走らせる（`python3 -P -s`、`PYTHONHASHSEED=0`） |
| `lean_tables.sh` | 引数のフォルダ（`module-list.txt`、`decls.*.tsv`、`choose-*.txt`、`choose-witness.tsv`） | Lean から取り出す表（宣言の表、choose の表、choose される存在定理の証明が構成的か）を、一つのフォルダに作る。ビルド済みのプロジェクトのフォルダの中で呼ぶ（手元でも、`par_remote.sh exec` で借りた機械でも）。使い方：`sh ../study/tools/lean_tables.sh <出力のフォルダ>` |
| `folder_backrefs.py` | `data/<版>/backrefs-<接頭辞>.tsv`・`.md` | フォルダの輪を解くための材料：逆向きに使われている宣言と、動かすときに一緒に動く宣言の数。使い方：`<版> [--prefix Lib] [--level 2]` |
| `folder_pair_refs.py` | （標準出力、`--out` で tsv） | 二つのフォルダが互いに読み合っているとき、どの宣言がその原因か（向きごとに、使われる宣言と、使う側のファイル）、相手のフォルダへ移すなら何が一緒に動くか（move_with）。フォルダは何段でもよい。使い方：`<版> <フォルダ A> <フォルダ B> [--out 出力.tsv] [--show 30]` |
| `young_diagram.py` | `data/<版>/young-diagram.md` | ヤング図形（grh `columnCount`、compact `κ`）を使う宣言の分布（主張か中身か、フォルダ）、依存する宣言、主な部品が図形と一般論 `Lib.GLn.SchurModule` に依存するか |
| `theta_lift.py` | `data/<版>/theta-lift.md` | テータ持ち上げ（Lib `Kernel`・`Kernel.lift`・`thetaKernel`）を使う宣言の分布、New の中の具体的な持ち上げ、主な部品の依存、核が本物のテータ持ち上げであること（`isThetaLift_thetaKernel`）を使う所 |
| `direct_inputs.py` | （標準出力。`--out` で `data/<版>/<出力名>.md`） | 一つの宣言が直接使う宣言（入力）ごとに、閉包（New）の大きさ、その入力だけが運ぶ数、決めた目印に届くか、入力どうしの重なり。使い方：`<版> <宣言> [--marks 宣言…] [--out 名] [--min-closure N]`。例：下界 C の五つの入力（`c-inputs`） |
| `quantity_uses.py` | `data/<版>/quantities.md` | 決めた量（main・rem・s_∞・s_fin・s_main など）が主張に現れる宣言を一つずつ並べ、主張の式・役割・使う側・主な定理との関係と、互いの依存の図を出す。量と注記は `quantities.json`（人が Lean の主張を読んで書く。注記の無い宣言は印が付く）。使い方：`<版> [--spec JSON] [--out 名]` |
| `quantities.json` | — | 上の道具の入力：量の一覧と式、宣言ごとの「主張（式）」「役割」「組」 |
| `decl_usage.py` | `data/<版>/<出力名>.md` | 決めた宣言（定義や構造体のフィールド）ごとに、直接使う宣言の数、フォルダごとの数、主な定理の閉包に入るか、使う宣言が少ないときはその名前。対象と役割の注記は JSON で渡す。使い方：`<版> --spec <JSON> [--out 名]`。例：データ D の成分（`data-roles.json` → `data-roles.md`） |
| `data-roles.json` | — | 上の道具の入力：データ D の成分の組分け、記号、役割の注記 |
| `data_dependence.py` | `data/<版>/<出力名>.md`・`.tsv`・`-logbound.tsv` | 宣言ごとに、構造体（データ D、パラメータ P）のどの成分に依存するか：主張に直接現れるフィールド、主張の台（定義をたどって届くフィールド）、証明に直接現れるフィールド、証明の閉包（Prop だけをたどる）の条件、大きさの比較（HasLogBound）とその原子のインスタンス、比較の場所の不等式（ソースから）。成分を段（ア〜オ）に分けて数え、条件への門（条件を持ち込む補題）と、決めた補題を仮定とみなした場面も出す。使い方：`<版> --spec <JSON> [--out 名] [--folders 接頭辞,…] [--roots 名前,…] [--all]`。例：上界（`data-dependence.json` → `data-dependence.md`） |
| `data-dependence.json` | — | 上の道具の入力：構造体、対象のフォルダと根、成分の区分と段、比較の補題、仮定の場面 |
| `concept_position.py` | `data/<版>/<出力名>.md` | 一つの概念（芯になる宣言の集まり）が、どこに、どう現れるか：直接使う宣言（主張か中身か、フォルダごと）、芯を引数に持つ定義、推移的に依存する宣言、主な部品との関係。対象は JSON で渡す。使い方：`<版> --spec <JSON> [--out 名]`。例：ひねり（`twist-position.json`） |
| `lib_inputs.py` | `data/<版>/<出力名>.md` | 一つの宣言の証明が、決まった Lib のフォルダから直接使う定理（外部の入力）。例：② が使う L 値の Lib（`e2-lib-inputs`） |
| `galois_entry.py` | `data/<版>/galois-entry.md` | ガロア表現・ガロアコホモロジー・合同とセルマーが、主な部品のどこに入るかの数と、下界 C からの入口 |
| `decl_parts.py` | `data/<版>/<出力名>.md` | 一つの宣言の証明を、直接使う New の定理（部品）ごとに測る（閉包、その部品だけが届く宣言、直接使う Lib の定理）。`--expand` で部品の部品。例：①（`e1-parts`） |
| `e1_layers.py` | `data/<版>/e1-layers.md` | ① の証明の四つの層の主な宣言だけを残した縮約グラフ。種類（代数・解析・組合せ）の色と、閉包の Lib のフォルダの数 |
| `theta_links.py` | `data/grh/theta-links.md` | ① と ③ が、ヴェイユ表現の側のテータ関数と CM 曲線のテータ関数の積をどうつなぐか（辞書を使うか、テータ積のベクトルを使うか）。閉包の表と縮約グラフ |
| `size_vs_div.py` | `data/<版>/size-vs-div.md` | 上界で ① を使う大きさの側と ③ を使う整除性の側が共有する道具、片方だけの道具、合流点、縮約グラフ |
| `dictionary_structure.py` | `data/grh/dictionary-structure.md` | 辞書（標準データのテータ級数 = θ の積 × 整な級数）の部品ごとの大きさと、その部品だけが届く Lib |
| `e3_parts.py` | `data/<版>/e3-parts.md` | ③ の証明を「正規形を持つこと」と「勘定」に分け、大きさを数える |
| `hypothesis_uses.py` | `data/<版>/nf-hypotheses.md` | 一変数の正規形の仮定（d ≡ 7 mod 8、CM 格子のフィールド）を直接使う宣言 |
| `nf_multi_inputs.py` | `data/<版>/nf-multi-inputs.md` | 一変数から多変数への段で新しく入る New のモジュールと Lib |
| `nf_to_estimate.py` | `data/<版>/nf-to-3.md`、`nf-to-4.md` | 正規形から ③・④ を出す段を、正規形にたどり着く議論とそれ以外の入力に分ける |
| `dictionary_parts.py` | `data/grh/dictionary-parts.md` | 標準データのテータ級数の辞書（`exists_jetSeries_map_eq_thetaProd_pow_mul`）の証明を部品に分け、閉包、外したときに減る量、主張だけで要る量、使う側を数える（`notes/findings-dictionary-isogeny.md` の材料） |
| `normal_form_users.py` | `data/<版>/normal-form-users.md` | 正規形（⓪）の宣言を jet の評価のどれが使うか |
| `show_decl.py` | （標準出力） | 宣言の docstring と主張をソースから写す（`--proof` で証明まで） |
| `jet_to_bounds.py` | `data/<版>/jet-to-bounds.md` | jet の四つの評価から上界・下界を出す段（根から評価の頂点への道の上の宣言）。HTML の節「jet から上界・下界へ」 |
| `rem_sites.py` | `data/rem-sites.md` | 誤差項 rem が関わる宣言が主不等式・上界・下界の閉包に入るか、例外的な素数の枝だけが使う宣言の数 |
| `rebuild_cost.py` | `data/rebuild-cost.md` | ファイルを一つ直したときの作り直しの量と時間の見積もり（書き換えの計画に） |
| `codex_messages.py` | （標準出力） | Codex のセッションログから、人の指示と Codex の返答を時刻順に取り出す（書き換えの作業の記録の材料。出力は git に入れない `study/private/` に置く） |
| `snapshot_diff.py` | `grh-edit/snapshots/<印>/*.tsv` | 二つの時点の宣言の表を比べる：名前が変わった、主張が変わった、無くなった、中身が変わった定義、足された。リファクタリングの印ごとの差分のメモの材料（監視のチャットの道具） |
| `comment_only_commit.py` | （標準出力） | コミットが注釈だけを変えたかを確かめる：`src` の下で変わったファイルについて、注釈（`/- -/` と `--`）と空白を除いた本文が前後で同じかを比べる。使い方：`<リポジトリ> <コミット>`（監視のチャットの道具） |
| `par_merge.sh` | （標準出力、`study/private/par/`） | 並列の作業の写し（`grh-par-a/b/c`、`grh-edit`）のコミットを、まとめ用の写し `grh-par-merge` に合わせ、全体のビルド、公理の検査、残りの存在定理の数、担当の外の編集の有無を出す（監視のチャットの道具） |
| `par_daemon.sh` | `grh-par-verified/`、`study/private/par/PAR_STATUS.md` | 並列の作業を、止めずに合わせ続ける：新しいコミットがあれば五つのレーンを合わせ、全体のビルドと公理の検査を回し、通ったら検査済みの写しと持ち場ごとの待ち行列を作り直す。切り離して動かす（監視のチャットの道具） |
| `par_sync_lane.sh` | 呼んだレーンの作業フォルダ | レーンが自分で同期する：検査済みの状態を取り込み、ビルドの成果物と待ち行列を入れ替え、まとめの状態を表示する（各レーンの Codex が区切りで呼ぶ） |
| `par_remote.sh` | 借りた機械の `~/grh/<写しの名前>` | 写しのビルドを、借りた Linux の機械で回す：作業ツリーを送り、向こうで `lake build`・`lake env lean` を呼んで、出力と終了コードを返す。接続先は `study/private/par/remote.conf`。これがあると、`par_daemon.sh` と `par_sync_lane.sh` も向こうを使う |
| `archive_logs.py` | `study/private/logs/`（git 外） | このプロジェクトについての Claude Code と Codex のセッションログ（生の jsonl）を写して残す。`--loop 分` でくり返す。利用者の発言がそのまま入るので、`study/private/` の外に出さない |
| `folder_imports.py` | 画面、`--out` の TSV | フォルダの間の `import` の向きを調べ、「下から上へ」の順番の案（逆向きの本数が最小の並べ方）と、その順番に逆らう `import` の一覧を出す。`--pairs` で、順番を決めずにフォルダの組ごとの本数と輪を出す（`--depth 2` で二段めのフォルダ）。`--within` で、主題ごとに、その中だけで見た輪。`--remap <TSV>` で、ファイルを移す計画を、動かす前に試す。`--order` で順番を与えて数える、`--check` で検査に使う。ソースだけを読む |
| `auto_lemma_homes.py` | 画面、`--out` の TSV | 定義から Lean が自動で作る補題（`eq_1`…、`eq_def`、`eq_unfold`、`congr_simp`）のうち、元の定義とは別のモジュールで作られているものの一覧。依存の表（`lean_tables.sh` の出力）とソースだけを読む |
| `par_redistribute.sh` | 四つの作業場 | 並列の作業の配り直し：まとめ用の写し `grh-par-merge` の状態を、ビルドの成果物ごと `grh-par-a/b/c` と `grh-edit` に写す（各作業場での作り直しが要らない。監視のチャットの道具） |
| `snapshot_make.sh` | `grh-export/`、`grh-edit/snapshots/<印>/` | リファクタリングの区切りに印を付ける：`grh-export/` を指定のコミットの写しに置き換え、ビルド・公理・五定理の型を検査し、起点の印との差分の表を作り、タグを付ける（監視のチャットの道具。決まりは `notes/refactor-handoff.md`） |
| `build_html.py` | `report/parts/<版>/index.html` | 版ごとの HTML（中間のもの） |
| `key_map.py` | `data/grh/key-map.json` | 鍵となる主張（24 個）の閉包の大きさと、主張どうしの依存（縮約グラフ）。概念（テータ持ち上げ、テータ関数、jet、ヤング図形、CM、格子と高さ、代数的保型形式など）ごとに、属する宣言が各主張の閉包にいくつあるか。HTML の「鍵となる主張の地図」「概念と、鍵となる主張」の材料 |
| `borders.py` | `data/grh/borders.json` | 六つの部分の境目の定理と、その合流点（支配木）。土台の候補、置き場所の候補、データ（`Parameters`・`Data`）によらない宣言、フォルダの輪と理想の並びに逆らう辺。HTML の「境目と合流点」の材料 |
| `layer_blockers.py` | 引数のフォルダ（`direction*.tsv`、`blockers.tsv`、`units.tsv`、`movable.tsv`、`unlisted.tsv`、`waves.tsv`、`order.tsv`、`*-summary.txt`） | 層の向きと、ファイルの移動の詰まりの元を、宣言ごとの依存で数える（監視の道具）。`direction`：層のフォルダで、上の層と `New` の宣言を使う所。`blockers --dest <行き先の表>`：`New` の各ファイルの一般の部分について、行き先の層より上の相手と、相手ごとに外すと動かせるようになるファイルの数、いま動かせるファイル（import でも確かめる）、回ごとの見込み。入力は `dump_decls.lean` の表。使い方は冒頭の docstring |
| `build_html_combined.py` | `report/index.html`、`report/ref.html` | 分析の HTML（grh だけ）。本体は、鍵となる主張とその依存／jet の評価の証明の構造／概念ごと／コードの構造。参照用の表は別のページ。重なる節は一つにまとめ、各節に文書 `notes/mainproof.pdf` の対応する所を一行入れる（`build_html.py` も呼ぶ。`--no-build` で呼ばない） |

表の中の振り分け表・頂点の表・土台の名前の表（`data/parts/*.csv`）は AI の判断。

## 4. 記録

| 道具 | 中身 |
|---|---|
| `adhoc/` | 一度だけ実行した作業のスクリプト（`adhoc/README.md`）。今後も使えそうなものは、ここではなく道具にする |
| `vendor/` | 以前のプロジェクトから写した道具（`vendor/PROVENANCE.md`） |

## 仕様の道具でまだ無いもの

道具 3（骨組みの表示）、道具 4（定義を開く）の全体、道具 5（仮定を外して試す）、道具 6（読むページの生成）、道具 7（台帳）、道具 9（Lib の出口と標準の定理の対照表）。
