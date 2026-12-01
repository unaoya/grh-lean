# 定理 A(a) の文書の見直し：下準備

> 文章はすべて Claude が作成した。人間は全部は理解していない。

2026-12-02。対象は `study/notes/theoremA.tex`（486 行、4 章）。見た版は、印 `snap-20261202-2`（候補 90 が済んだ版）。候補 91〜93 が済んだ印が付いたら、これを元に文書を整理する。**この文書は調べただけで、`theoremA.tex` は直していない。**

## 1. 文書の節と、Lean のファイルの対応（いまの印で）

文書が引く宣言 45 個の、いまの置き場所を全部調べた。

| 文書の節 | 引く主な宣言 | Lean のファイル |
|---|---|---|
| 1.2 最小限の定義 | `jetSize`、`primeSum`、`mainAmount`、`totalRemainder` | `Setting/AdmissibleData`、`NumberTheory/PrimeSums`、`NumberTheory/Size/PrimeSumRemainder` |
| | `RamifiedSourceForm`、`integralRamified`、`TargetForm` | `AutomorphicForm/RamifiedSourceForms/…`、`AutomorphicForm/Forms` |
| | `normalizedPoincare`、`Θ` | `UpperBound/NormalizedPoincare`、`ThetaLift/Chain/RowChainLift` |
| 1.3 定理 A(a) | `span_short_integralRamified_eq_top` | **`UpperBound/TheoremASpanning`**（この定理だけのファイル。110 行） |
| 2.1 舞台 | `X`、`FormX`、`SourceForm` | `YoungDiagram/LiftIndicesAndLabels`、`AutomorphicForm/SourceForms` |
| | `liftKernel`、`Translations`、`translateDatum`、`chainCombination`、`IsWeakChainDatum`、`IsChainDatum` | **`ThetaLift/ColumnLiftData`**（全部ここ） |
| 2.2 サブゴール | `weylNormSq_chainCombination_le_chainSize`、`…_le`、`chainSize` | **`UpperBound/Size/ChainSize`** |
| 2.3 部品 1 | `chainCombination_eq_sum`、`kernelProduct` | `ThetaLift/ColumnLiftData`、`ThetaLift/LiftChains` |
| 2.3 部品 2、3 | `sqrt_weylNormSq_jetMap_le`、`rowSizeSum`、`sum_rowSizeSum_le` | `UpperBound/Size/ChainSize` |
| 2.3 証明 | `card_stdClasses_le_exp` | `AutomorphicForm/ClassCounts/ClassNumberBounds` |
| 3.1 張る | `span_isShort_ramifiedSourceForm_eq_top` | **`AutomorphicForm/RamifiedShortSpanning`** |
| 3.2 シーソー | `seesaw_identity` | `UpperBound/Seesaw/SeesawIdentity` |
| | `exists_lowerChain_poincare_eq` | `UpperBound/NormalizedPoincare` |
| 3.3 制限とレベル N | `restrictToY`、`restrictedChain` | `ThetaLift/ColumnLiftData` |
| | `weylNormSq_restrictToY_le`、`chainSize_sub_le`、`weylNormSq_restrictedChain_le`、`weylNormSq_compositeLift_le` | **`UpperBound/Size/CompositeLiftSize`**（全部ここ） |
| | `expandedChainDatum_spec` | `ThetaLift/ChainDatumExpansion` |
| | `sum_branchExponent` | `YoungDiagram/Weights` |
| 3.4 定数 c_B | `log_invGainFactor_le` | **`NumberTheory/Size/PrimeLossBounds`** |
| | `normSqAt_goodProjTranslate_le` | `ThetaLift/GoodProjectionLifts` |

**見て分かること**

- 文書の章と、UpperBound のファイルが、一対一に近い：2 章 ＝ `Size/ChainSize`、3.3 節 ＝ `Size/CompositeLiftSize`、3.2 節 ＝ `Seesaw` と `NormalizedPoincare`、定理そのもの ＝ `TheoremASpanning`。
- 文書が「源の側だけの話」「純粋に大きさの主張」と書いた所は、Lean でもその層に置かれた：3.1 節（張る）は AutomorphicForm、c_B は NumberTheory。
- **候補 91〜93 で動くファイルに、この文書が引く宣言は無い**（91 はシーソーの一般論、92 は単因子、93 は割り切れ方）。なので、次の印で変わるのは、場所の付け替え（機械で済む）と、下の 3 の数字だけの見込み。

## 2. 文書の側で、直した方がよい所（見つけたもの）

### 2.1 定理 A(a) の証明そのものが、文書に無い

いまの 3 章は、部品を四つ並べ、3.4 節の終わりに「これで出る」と一行書いてあるだけである。Lean の証明（`TheoremASpanning.lean` の本文。約 35 行）を読んだ。骨組みは次のとおりで、文書に「定理 A(a) の証明」として、そのまま書ける。

1. 値が e^{errorUnit}-短い形式が張るので（3.1）、そういう φ が定理の意味で短いことを言えばよい。整であることは、値が短いことの定義に入っている。
2. シーソー（3.2）で、Θ₁(c_ss⁻¹ 𝒫 φ) ＝ 合成持ち上げ。
3. 合成持ち上げの大きさ（3.3）で、値の二乗 ≤ exp(errorUnit + β)。β ＝ main − m·rem + 2Σ gain_p log p + errorUnit。
4. #Ḡ·e₀·s を掛ける（`normSqAt_goodProjTranslate_le`）：ノルムの二乗 ≤ exp(x^99 + errorUnit + β)。
5. c_B を掛ける（`normSqAt_normalizedPoincare`、`log_invGainFactor_le`）：2 log c_B ≤ −2Σ gain_p log p + 2 errorUnit + 2b。gain が打ち消す。
6. 誤差：x^99 + 4 errorUnit + 2b ≤ fa(log b)^4。

→ **案**：3 章の最後に「組み立て」の小節を置き、この 6 行を証明として書く。いまの 3 章の冒頭の一覧（四つをつなぐ）は、これと重なるので、短くする。

### 2.2 Lean の名前を、そのまま数学の記号にしている所

名前の決まり（主張の数学で呼ぶ）と、書き方の決まり（局所の定数に記号を置かない）に照らして：

| いまの書き方 | 何か | 案 |
|---|---|---|
| `compositeLift_{1,c}` | 糊付けしたシュワルツ関数での、上の列の反復持ち上げを、Y_m に制限したもの | 記号にする（例：res∘Θ^{X,糊}_c）か、「合成持ち上げ」と言葉で書く |
| `jetMap_j(φ)` | 核の成分の行列 | J_j(φ) など（2.3 節では、もう J_j と書いている。4 章の名残） |
| `gain_p`、`err_p` | 素数 p で求める割り切れ方、許される損 | 主不等式の文書と揃える（そちらも同じ書き方）。**定義を書く**（下の 2.3） |
| `res` | 制限 | そのままでよい |

### 2.3 定義が曖昧な所

- **err_p**：文書は「素数ごとの小さい損」としか書いていない。Lean では `divisibilityError p = allowedLoss p`：分解しない p < x₁ では 2·loss_p（loss_p ＝ fa(log b)²/p、p ≡ ±1 mod m なら m 倍）、p ＝ N では 2mfb、ほかは 0。c_B ＝ ∏_{p ∈ 𝒫_ns ∪ {N}} p^{−⌊gain_p − err_p⌋}。
- **gain_p**：文書は恒等式（2Σ gain_p log p ＝ …）でしか与えていない。定義は gain_p ＝ m(Σ_{τ∈Φ_a} s_p(a, τ) + k Σ_τ s_p(w(τ), τ))。s_p（素数の和の p の部分）の定義が要る。
- **「値が B-短い」**（3.1）と「短い」（定理 A(a)）の二つがあり、呼び分けが節をまたぐ。1.2 節の定義に、両方を並べて置く方がよい。
- **類 Cl_j と代表 g_j**（部品 1）：何の類かを書いていない（レベル `levelX j` についての、有限アデールの点の類）。

### 2.4 節の並びと、ファイルの並びを合わせるなら

いまの 3 章は「証明の順」（張る → シーソー → 制限 → c_B）で並べてある。ファイルの層の順（下から）は、張る（AutomorphicForm）→ c_B（NumberTheory）→ サブゴール（Size/ChainSize）→ 制限とレベル N（Size/CompositeLiftSize）→ シーソー（Seesaw）→ s𝔭（NormalizedPoincare）→ 定理（TheoremASpanning）。

→ **案**：章立ては「部品」と「組み立て」に分ける。部品は、依存の浅い順（上の列だけ → Y_m への制限 → 源の側 → シーソー）に並べ、最後に 2.1 の組み立てを置く。どの部品がどのファイルかを、章の冒頭の表（上の 1 の表を縮めたもの）で示す。

### 2.5 古くなる・古くなった記述

- 2.5 節の表「下にある宣言」（3,467、3,869、571）と、「定理 A(a) の全体は 9,586」：印 snap-20261201-4 の数。次の印で数え直す。
- 4 章「これから書くこと」：書いた時の候補のまま。3 章を直した後に、書き直す。
- 「この文書について」の「いまの範囲」：章立てを変えたら直す。
- 図 1（四角形）：「制限」の矢印はあるが、s𝔭 の中身（c_B・c_ss⁻¹・#Ḡ e₀ s・𝒫）は図に無い。組み立ての節に、s𝔭 を分解した図を一つ足すと、6 行の証明が追いやすい。

### 2.6 言葉で書いてある定義を、式にする（2026-12-02、利用者の指示）

定義、式、集合の中身は、言葉でなく、できるだけ式と記号で書く（`writing-style.md` に足した）。この文書で、言葉のままになっている所：

- 1.2 節の分岐した源の保型形式：「$N$ の上の素点で決まった条件を満たすもの」→ 条件の式（各 $w \mid \pi_N$ で $\sum_{i=0}^{N-2}\rho(z_w)^i\varphi = 0$）。
- 1.2 節の整な形式：「値が、ι で読んで整」→ 式（座標の ι-進の絶対値が 1 以下）。
- 1.2 節の目標の保型形式：「決まった重さとレベル」「冪等元 $e_0$ の像に入るもの」→ 重さとレベルを記号で、$\mathcal{T} = e_0\,\mathcal{A}(Y_0, \lambda)^{K}$ の形で。
- 定理 A(a) の「短い」と、3.1 節の「値が $B$-短い」→ 集合として式で。
- 2.1 節の代数的保型形式、源の保型形式：「ある開部分群で右不変」「決まったレベルのもの」→ レベルの記号を置いて式で。
- 2.1 節の弱い係数の四つの条件：(1)(2)(4) が言葉 → 式で。
- 2.3 節の部品 1 の「類」「代表」→ 類の集合 $\mathrm{Cl}_j = G_j(\mathbb{Q})\backslash G_j(\mathbb{A}_f)/K_j$ の形で。
- 3.3 節の制限：三つの操作を言葉で並べている → 一つの式で（$\mathrm{res}\,F(h) = c\cdot B\,F(\mathrm{diag}(h,1))$、$c = \prod_\tau\tau(\bar\pi_N)^{-n_\tau}$）。
- 3.4 節の $c_B$、$\mathrm{err}_p$、$\mathrm{gain}_p$：上の 2.3 のとおり、定義の式を書く。
- ヤング図形 $\kappa_X$ の説明（列の本数）：箇条書きの言葉 → $\kappa_{X,\tau}(h)$ の式（場合分け）と、行の長さの式。

式にするには、Lean の定義を読み直す必要がある所が多い（レベルの定義、重さ、$\kappa_X$ の列の数の正確な値）。次の印で、定義を読んでから書く。

## 3. 次の印が付いたら、やること（順に）

1. 取り込み（`sh study/tools/intake_snapshot.sh <印> --build`）。場所の付け替えは、ここで済む。
2. 1 の表を、新しい印で作り直し、ずれが無いかを見る（このノートの表を書いた台本を回すだけ）。
3. 数を数え直す：サブゴール、部品三つ、合成持ち上げの大きさ、定理 A(a) の、下にある宣言の数。**UpperBound の中で使う宣言の数**も出す（いまの見込み：A(a) が UpperBound の中で使うのは、Size の 2 ファイル、Seesaw、NormalizedPoincare、TheoremASpanning だけ）。
4. 文書を直す：2.1（証明を書く）、2.2（記号）、2.3（定義）、2.4（並び）、2.5（数と古い記述）。
5. 「Lean のファイルとの対応」の表を、文書に入れる。

## 4. Lean の側で気づいたこと

- **`divisibilityError` は、`allowedLoss` を言い直しただけの定義**である（`def divisibilityError : ℕ → ℝ := D.allowedLoss`）。補題 `divisibilityError_nonneg`、`divisibilityError_eq_zero`、`sum_divisibilityError_mul_log_le` も、`allowedLoss` の同じ補題を引くだけ。品質の約束の 7.4（同じ対象を二度定義しない、一〜二か所でしか使わない略記を増やさない）に当たる。どちらか一つにできる（候補 94。まだ依頼していない）。
- `divisibilityError_nonneg` の docstring に「The proof now applies …」という、作業の経過の文がある（約束の 5 節：注釈に作業の記録を書かない）。
- `gainExponent`、`invGainFactor`（c_B）、`divisibilityError`（err）は、名前が主張と合っているかを、名前の見直しの時に見る（「gain の逆数の因子」は、定義のとおりではある）。

## 5. 確かめたこと、確かめていないこと

- 1 の表：宣言の表（印 snap-20261202-2）から機械で作った。
- 2.1：`TheoremASpanning.lean` の証明の本文を読んだ。
- 2.3 の定義：`PrimeLossBounds.lean` の `divisibilityError`、`gainExponent`、`invGainFactor` の定義を読んだ。`loss`、`allowedLoss`、`gain` は、前に読んだ docstring による。
- 「候補 91〜93 で、この文書が引く宣言は動かない」は、依頼の中身と 1 の表を突き合わせた見込みで、次の印で確かめる。
