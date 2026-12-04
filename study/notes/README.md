# notes

文書を置く。数学の解説は TeX と PDF、調査の要約と記録は Markdown。書いたのは Claude（AI）で、推測を含む所はそう書いてある。

## 数学の解説（TeX・PDF。このフォルダで `latexmk`）

数学の説明だけを書く（説明の中の Lean の宣言名や主張の引用は残す）。Lean のコード全体の分析（依存の閉包、フォルダの集計、Lean での場所の表）は HTML（`study/report/index.html`）に置く。

| ファイル | 中身 |
|---|---|
| `mainproof.pdf` | 主不等式の証明：テータ持ち上げを中心に（grh 版）。目標と全体の形、テータ持ち上げ（一般論とAlpöge の証明で使うもの）、jet の評価、上界、下界、主不等式、まだ読んでいない所、付録。**公開しない（2026-12-04 から。git の外。手元にだけ置く）** |
| `endgame-grh.pdf` | 主不等式からリーマン予想まで（grh）：誤差項、片側の評価、Landau の補題、関数等式 |
| `understanding.pdf` | 人間の著者の、その時点での理解の記録（口頭で述べたものを、文体と記号だけ整えて書き起こす。日付ごとに足す）。**公開しない（2026-12-04 から。git の外。手元にだけ置く）** |
| `archive/` | 2026-11-28 までに書いた古い文書（大枠、主不等式の仕組み、正規形、① と ③、上界、テータ持ち上げと jet）。`mainproof.pdf` に書き直している。一覧は `archive/README.md`。**公開しない（2026-12-04 から。git の外。手元にだけ置く）** |

## 調査の要約と記録（Markdown）

| ファイル | 中身 |
|---|---|
| `findings-grh.md`、`findings-grh-compact.md` | 版ごとの調査の要約（HTML の冒頭にも出る） |
| `editions-overview.md` | 二つの版の外観の比較 |
| `code-analysis.md` | 数学の文書から移したコードの分析（HTML の節「文書から移したコードの分析」の元） |
| `build-strategy.md` | Lean のコードを書き換えるときのビルドの時間への備え（案） |
| `parts-and-steps.md` | 主不等式の宣言を部とステップに振り分けた作業の記録、choose の調査 |
| `findings-dictionary-isogeny.md` | 標準データのテータ級数の辞書は同種を通す方が簡単に証明できるか（結論：大きくは簡単にならない。今の証明がすでに引き戻しの形） |
| `refactor-ideas.md` | Lean のコードの整理の案（記録だけ。実施しない） |
| `reading-endgame-grh.md` | 主不等式から GRH までの最初の読み（`endgame-grh.pdf` に置き換わった） |

仕様の道具 6 の「概念・定理ごとの読むページ」は、まだ作っていない。
