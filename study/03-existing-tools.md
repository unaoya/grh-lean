# 03　既存の道具で使えるもの

ほかの三つのプロジェクトで作った道具のうち、ここで使えるものを `tools/vendor/` に**そのまま**写した。**まだ、このリポジトリでは動かしていない**。使う前に、下の「直す所」を直した版を `tools/` に置く（`vendor/` の中は書き換えない）。

出どころと、道具ごとの詳しい説明は `background/lessons-2026-11-27/` の `part_arxiv_tools.md`、`part_origin.md`（3 章）、`part_tools.md`。

## 1. このリポジトリの形（道具を直す時の前提）

- Lake のプロジェクトは `grh/` と `grh-compact/` の二つ。ソースは、それぞれの `src/`。
- ライブラリは三つ：`Lib`（`src/Lib/…`）、`New`（`src/New/…`）、`Main`（`src/Statements.lean` と `src/Main.lean`）。モジュール名の頭は `Lib.`、`New.`、`Main`、`Statements`。
- 名前空間は、ほとんど `New`（`Lib` の下のファイルも）。**名前空間で、どのフォルダの宣言かは分からない。モジュール名で見る**。
- 主定理：`riemannHypothesis` ほか五つ（名前空間なし）。中の出口は `New.grh`。
- `sorry` は無い（粗い grep で 0）。`sorry` を追う道具は、要らない。

## 2. 写した道具

### 2.1 読む・探す（ビルド不要）

| 道具 | 場所 | 何をするか | 直す所 |
|---|---|---|---|
| **宣言の検索** `decl.py` | `vendor/arxiv_formalization/` | `def <名前>`：定義の場所・docstring・主張。`refs`：使う所。`outline <ファイル>`：宣言の一覧。`imports`／`importers` | ソースの根が `ArxivFormalization/` に固定（28 行、170 行）。`grh/src` に替える。`grh-compact/src` も選べるようにする |

テキストの近似（コメントの中も拾う。マクロが作る宣言は見えない）。確かなことは、環境を使う道具で確かめる。**最初に動かす道具**。読むページの下書きにも、人の問いに答える時にも使う。

### 2.2 環境を使う（ビルドの後）

| 道具 | 場所 | 何をするか | 直す所 |
|---|---|---|---|
| **公理の一行表示** `AxiomsLine.lean` | `vendor/arxiv_formalization/` | `#axioms_line <名前>`：公理を並べ替えて一行で出し、標準の三つ以外が在れば RED。`private` の名前も解決する | `import ArxivFormalization.Meta.SorryTree` に依る。依存の閉包をたどる部分だけを取り出して、一つのファイルにする |
| **依存の問い合わせ** `DepOracle.lean` | 同上 | `#rev_deps`：使う所（コードの上で）。`#depends_on 根 葉`：推移的に依るか、最短の道つき。`#orphans`：どこからも使われない宣言 | 同上の import。「本体の宣言」の判定を、モジュール名の頭が `Lib`／`New`／`Main`／`Statements` に |
| **全宣言の採取** `dump_all.lean` | `vendor/serre-original/` | 環境を作って、宣言ごとの表（種類、instance、Prop、行、内部名、docstring の長さ、依存の辺、直接使う公理）を TSV に | 「本体のモジュール」の判定が `SerrePositivity` の頭（24 行）。ここの四つの頭に替える。ここは 805 モジュールなので、塊に分けなくてよい見込み |
| **畳んで、層と種類を付ける** `whole.py`、`kinds.py`、`lib.py` | 同上 | 自動で作られた宣言を親に寄せる。層（主定理が使う／届くが使われない／届かない）、種類（結果／再利用／分割／言い換え／未使用）を付ける | 主定理の名前（`SerrePositivity.main_statement`）を、五つの定理と `New.grh` に。文献の対応表を使う層（層 2）は、ここには無いので外す（代わりに `INDEX.md` を使えるか、後で見る） |
| **宣言の書き出し** `Extract.lean` | `vendor/serre2/` | 宣言の名前・種類・モジュール・公理・主張などを JSON に | `SerrePositivity2` と、その文献の印の仕組みに依る。印の部分を外す。`dump_all.lean` と役割が重なるので、**どちらか一つを土台にする**（04 の道具 1） |
| **記録監査** `Artifacts.lean`、`Inspection.lean`、`audit.py`、`diff.py`、`README-audit2.md` | `vendor/serre-original/` | 成果物を直接読んで、全宣言の表を作る（速い）。前後の差分 | 36 万宣言向けの作り。ここ（約 2.3 万宣言）では、`dump_all.lean` で足りる見込み。**参考として置いた** |

### 2.3 試す

| 道具 | 場所 | 何をするか | 直す所 |
|---|---|---|---|
| **試し書き** `probe.py` | `vendor/arxiv_formalization/` | 試しのファイルに置換を当てて、`lake env lean` にかけ、結果を要約する。置換の対象が無ければ止まる | 試しのファイルの置き場を、`study/` の下（パッケージの外）に。`lake env` を `grh/` で呼ぶ形に |
| **ビルドの鍵** `with_build_lock.sh` | `vendor/serre2/` | 同じ機械で、複数の作業が `lake` を取り合わないようにする | 鍵の置き場。ほかのプロジェクトの作業と同じ機械で動かすなら、同じ鍵を使う |

### 2.4 作業の振り返り

| 道具 | 場所 | 何をするか |
|---|---|---|
| **テレメトリ** `mine_transcripts.py` | `vendor/arxiv_formalization/` | AI のセッションの記録を読んで、道具の使われ方と、詰まっている所（同じコマンドの連打、三連続の失敗）を出す。読む作業が進んでから、道具が使われているかを測るのに使う |

## 3. 使わないもの・ここには要らないもの

- `sorry` の木、`sorry` の許可表の照合：`sorry` が無い。
- 文献の印（`@[cite]`）の仕組み：元のコードを書き換えないので、付けられない。文献との対応は、`study/` の側の表で持つ（04 の道具 6）。
- 取り込みの道具、段の表、カードの照合：書く作業が無い。
- 標準検査（リンターなど）：直さないので要らない。ビルドと公理の表示だけ。

## 4. リポジトリに付いているもの（道具ではないが、使う）

| もの | 場所 | 使い方 | 注意 |
|---|---|---|---|
| 公理の表示 | `grh/scripts/PrintAxioms.lean` | 段 0 | — |
| Comparator の設定 | `grh/comparator.json`、`Challenge.lean` | 段 0（できれば）。README によると、メモリ 64 GB・数時間 | 手元で走らせるかは、後で決める |
| 読む順・用語・大きさの表 | `grh/GUIDE.md` | 読む順の手がかり。用語の表は、読むページの下書きに使う | AI が書いたもの。コードで確かめる |
| 全ファイルの題 | `grh/CONTENTS.md` | 地図の下書き | 同上 |
| 結果と、出典・関連の文献 | `grh/INDEX.md` | 文献との対応の表の下書き。最初の表が、A・B・C を一行ずつ言う | 同上 |
| 引用の一覧と、出典と照合したかどうか | `grh/REFERENCES.md` | 段 3 で、どれが照合済みかを見る | 同上 |
| 元の Lean の由来 | `grh/ATTRIBUTION.md` | どの宣言が、元の証明から移したものか | — |
