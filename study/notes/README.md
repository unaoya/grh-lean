# notes

文書を置く。数学の解説は TeX と PDF、調査の要約と記録は Markdown。書いたのは Claude（AI）で、推測を含む所はそう書いてある。

## 数学の解説（TeX・PDF。このフォルダで `latexmk`）

数学の説明だけを書く（説明の中の Lean の宣言名や主張の引用は残す）。Lean のコード全体の分析（依存の閉包、フォルダの集計、Lean での場所の表）は HTML（`study/report/index.html`）に置く。

| ファイル | 中身 |
|---|---|
| `outline-jet.pdf` | 主不等式の証明の大枠（下書き）：jet の四つの評価を軸に、橋渡し、二つの不等式、a-place の長い行と rem、誤差の制御、GRH へ |
| `mainineq-grh.pdf` | 主不等式の仕組み（grh を主に、compact と比べる）：ねじれた格子、上界・下界の中身、主項の出どころ、jet、数論幾何の役割 |
| `normalform.pdf` | テータ積の正規形（jet の評価の準備 ⓪）の主張：設定、材料（相手、結合 Γ_e、c_ϖ、λ）、各部分の p 進の大きさ、正規形の性質とそれを使う評価、compact 版との対応（証明はまだ） |
| `estimate1.pdf` | ① アルキメデス的な jet の大きさの主張と、証明の四つの段のゴール。なぜ共役と CM 理論がいるか（積公式）、① と ③ のテータ関数の関係、compact の主張 |
| `estimate3.pdf` | ③ jet の付値の下からの評価の主張：三段（勘定・③ 標準データの jet・③′ 持ち上げ一本）、予測される整除性 D、compact の対応する主張（証明はまだ） |
| `understanding.pdf` | 人間の著者の、その時点での理解の記録（口頭で述べたものを、文体と記号だけ整えて書き起こす。日付ごとに足す） |
| `upperbound.pdf` | 上界の不等式を jet の評価から出す所（③ の側が中心）：上界の三つの不等式、大きさと整除性の差し引き、③ から上界への橋（衝突だけが失う、合成持ち上げの整除性）、rem の出どころ |
| `endgame-grh.pdf` | 主不等式からリーマン予想まで（grh）：誤差項、片側の評価、Landau の補題、関数等式 |

## 調査の要約と記録（Markdown）

| ファイル | 中身 |
|---|---|
| `findings-grh.md`、`findings-grh-compact.md` | 版ごとの調査の要約（HTML の冒頭にも出る） |
| `editions-overview.md` | 二つの版の外観の比較 |
| `code-analysis.md` | 数学の文書から移したコードの分析（HTML の節「文書から移したコードの分析」の元） |
| `build-strategy.md` | Lean のコードを書き換えるときのビルドの時間への備え（案） |
| `parts-and-steps.md` | 主不等式の宣言を部とステップに振り分けた作業の記録、choose の調査 |
| `refactor-ideas.md` | Lean のコードの整理の案（記録だけ。実施しない） |
| `reading-endgame-grh.md` | 主不等式から GRH までの最初の読み（`endgame-grh.pdf` に置き換わった） |

仕様の道具 6 の「概念・定理ごとの読むページ」は、まだ作っていない。
