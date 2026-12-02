# 張ること（Spanning）の構造と配置：出口から

文章はすべて Claude が作成した。人間は全部は理解していない。著者：Naoya Umezaki、Claude。調査はサブエージェント（Opus）による（2026-12-02）。

**対象**
- 版：`grh-snapshot/`（印 snap-20261202-7）の `New/Spanning/`。18 ファイル、9,456 行、宣言 387（自動生成の宣言は親に寄せた数）。
- 依存のデータ：`study/data/grh-snapshot/decls.*.tsv`（2026-12-02 14:52）。
- 行番号：断りがなければ依存のデータの行。宣言の docstring の始まりの行で、`theorem` の行より数行前のことがある。
- 前の調査 `study/notes/spanning-survey.md` は、PoincareMap が分かれる前の配置（94 ファイル）を見たもの。ここでは使っていない。

**文字**
- 素数は $p$ と書く。レベルの素数は $p_0,p_1$（Lean では `levelPrime i`）。
- $D$ はデータ（`Data P`）。$S$ は `Filling`（ポアンカレ写像の設定を抽象化した構造体。PM にある。$S$ = `D.filling`）。
- $\bar G$ = `D.chosenGL` = `S.ResidueGL`。選んだ素点の剰余体の上の GL の積で、有限群。
- $V$ = `D.SourceForm`、$V_{\rm ram}$ = `D.RamifiedSourceForm`、$T$ = `D.TargetForm`、$d_T$ = `D.targetDim`。
- $D_X$ = `S.sourceDim`（$=\dim V$）。
- $b$ = `D.b`、$f$ は無限素点の数、$N$ は補助の素数、$k$ = `𝔰.k`、$n=\varrho+1$。
- $\Pi$ = `D.poincare`。$P$ = `D.scaledPoincare`（$\Pi$ を座標で読み、スカラー倍したもの）。
- $e_0$ = `D.e₀`（良い型への中心的な射影）。$\mathrm{good}_s$ = `D.goodPoincare s` $=\#\bar G\cdot e_0\rho(s)\Pi$。
- $M_2$ = `S.mainSecondMoment` $=D_X^2/(\deg\cdot\mathrm{mass})$、$I$ = `S.identitySecondMoment` $=|\bar R|D_X$、$\nu$ = `S.unipotentCovolume`、$u=b^{-4}$。

**道具**
- `study/tools/cluster_deps.py`（まとまりの表 `study/tools/spanning-clusters.json`）。
- `study/tools/data_dependence.py`（入力 `study/tools/data-dependence-spanning.json`、出力 `study/data/grh-snapshot/data-dependence-spanning.{md,tsv}`）。
- `study/tools/cluster_tiers.py`。
- 新しく作った道具：
- `study/tools/decl_placement_rows.py`：宣言ごとに、主張が取るものと使い手を出す。
- `study/tools/exclusive_support.py`：基礎のフォルダの中で、あるフォルダを通ってしか届かない宣言を数える。

## 結論（25 行以内）

1. 外へ渡すのは定理 B `exists_le_finrank_iSup_map_goodPoincare`（`EnoughForms:77`）の一つだけ。使い手は `New.star_inequality` だけ（import と宣言の依存の両方で確かめた）。
2. 定理 B の主張は二つの不等式で、どちらも**丸めた数**である（1.2 節）。
 - $\#t\dim V_{\rm ram}\le5d_T\log(1+2b^2)$ と $(1-4/b^2)d_T\le\dim\sum_{s\in t}\mathrm{good}_s(V_{\rm ram})$。
 - 中身は、$\varepsilon=(8b^2)^{-1}$ での貪欲法の $16\varepsilon$ と $\tfrac52(1+\log\tfrac1{16\varepsilon})$、それに制限の損 $\#t\cdot f/(N-1)$。
 - 主不等式は $\#t\dim V_{\rm ram}$ を $\dim V\le2\dim V_{\rm ram}$ で $\#t\dim V$ に戻して使う（往復で 2 倍の損）。
3. 証明は三段で、下に主項がつながる。
 - ①一般の線形代数（`FewTranslates`）：二次モーメントとほぼ等長から、一つの平行移動で逆像が小さいことを出し、貪欲法で張る。
 - ②D への当てはめ（`SpanningTheorem`）：$d_T\le\#\bar G\deg\mathrm{mass}$ と、$\sum_s\|P^*sP\|^2\le(1+6u)M_2$。ほぼ等長は PM から受け取る。
 - ③$S$ の上の二次モーメント：正型性、開いた元と閉じた元、重み付き最大。入力は主項（`MainTerm`）と、残りの項（PM）。
 - 主項は 5 段：大胞への還元、局所化（クルースターマン和）、ジーゲルの一歩、篩（大域の片側ポアソン和と、有限素点の篩の系）、定数。
4. D を取るのは 387 のうち 10 だけ（`EnoughForms` 4、`SpanningTheorem` 6）。残りは $S$ を取るもの 193、局所 84、一般 100。
5. 18 ファイルは 12 のまとまり（B0〜B11）に分かれる。下位フォルダの間の依存は今も一方向。主題とずれる所は次のとおり。
 - `GlobalToLocal` は二つの主題、`EnergyEstimate` は四つの主題を持つ。
 - `SiegelTopBound` は、ほかの段と共有する設定を抱える。
 - `Frequencies` は一般の数論である。
 - `LocalDensities/FinitePlaces` と `KloostermanSum` は PM の主題（局所）である。
6. PM との境目。
 - Spanning は PM の 361 宣言を使う（辺 2,811、大半は Filling の設定）。
 - PM の 3,226 宣言のうち、Spanning を通ってしか届かないのは 73。その中には篩の公理 `SieveSystem`（25 のうち 19）がある。
 - 実素点の主項の局所入力（`BesselSystem.bandLimit`・`hasLocalBounds`）は PM にあり、有限素点の分は Spanning にある。**非対称**。
7. 案（6 節）。
 - 一番上に五つ：`TheoremB`（出口）、`FewTranslates`（一般の定理）、`OneTranslate`（D から確かめる）、`SecondMoment`（$S$ の上の出口）、`MainTerm`（主項の出口）。
 - サブディレクトリは `SecondMoment/`（3 ファイル）と `MainTerm/`（7 ファイル）。依存は SecondMoment → MainTerm の一方向。
8. 移すもの（約 2,950 行。残る Spanning は約 6,500 行）。
 - `Frequencies` → NumberTheory。
 - `LocalDensities/FinitePlaces/*` と `KloostermanSum` → PM の `LocalDensities/FinitePlaces`。
 - `PositiveType` → PM の `Abstract`。
 - `finrank_principalForm_spaceW` → AutomorphicForm。
9. 消すもの：使い手のない宣言 6。使わない import 50 行（そのうち Spanning の中の 12 行）。
10. 整理の候補の上位 5：(1) 出口の丸め、(2) 二次モーメントと主項の丸め、(3) 置き場所、(4) ファイルの切り直しと消すもの、(5) 名前と文字。

## 読んだ範囲

| 対象 | 読み方 |
|---|---|
| `EnoughForms`、`Abstract/FewTranslates`、`Abstract/PositiveType`、`SecondMoment/SpanningTheorem`、`SecondMoment/MomentBounds/{HilbertSchmidtBounds, AmplitudeSecondMomentBounds}` | 全部（主張と証明） |
| `MainTerm/EnergyEstimate` | 冒頭の注釈。`sieve_constant_le`・`scaledSiegelConst_mul_decayConst_le`・`IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le` の主張。`sum_norm_sum_cosetAmplitude_sq_le`・`linkSecondMoment_isOpenElement_le` の主張と証明 |
| `MainTerm/GlobalSieve` | `sum_ratPoint_le_mul_add_integral_of_fourier_le`・`IsGlobalSieveSystem`・`BoundsDecay`・`sieve`・`sq_sum_globalWeight_le` の主張と docstring |
| `MainTerm/{SiegelTopBound, FiniteSieveSystem, FixedLines, GlobalToLocal}` | 冒頭の注釈と、出口の主張（docstring） |
| `MainTerm/{Frequencies, KloostermanSum, CosetAmplitude}`、`LocalDensities/FinitePlaces/*` | 冒頭の注釈だけ（`sum_height_inv_cube_le` は主張も） |
| PM：`NearIsometry/SecondMomentNearIsometry` | 主張（一部は証明も） |
| PM：`Abstract/HilbertSchmidt`（`IsNearIsometry`）、`RemainingTerms/SquareExpansion:560–660` | 主張 |
| PM：`Terms/Contributing/Climbing`、`SecondMoment/Moments`、`Abstract/SieveSystem` | 宣言の見出しだけ |
| `MainInequality.lean:1–280` | 冒頭と、定理 B の使われ方 |
| 報告 | `SIMPLIFY_B_REPORT.md` の「人が書く数学」「調べ 1」「調べ 3」「調べ 4」の冒頭。`REPORT_B.md` の検証の表と判断。`AUDIT_B_REPORT.md` は Spanning を扱っていない（GoodTwists と Lib だけ）。`GUIDE.md`・`INDEX.md`・`CONTENTS.md` は Spanning の行 |
| 依存 | depgraph、cluster_deps、data_dependence、cluster_tiers、新しく作った二つの道具の出力 |

## 1. 出口の主張

**読み方：主張と証明の本文を読んだ。**

### 1.1 定理 B（`New/Spanning/EnoughForms.lean:77`、名前空間 `New.Data`）

```lean
theorem exists_le_finrank_iSup_map_goodPoincare :
  ∃ t : Finset D.chosenGL,
    #t * finrank ℂ D.RamifiedSourceForm ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) ∧
    (1 - 4 / D.b ^ 2) * D.targetDim ≤
      finrank ℂ ↥(⨆ s ∈ t, D.RamifiedSourceForm.map (D.goodPoincare s))
```

式で書くと、有限集合 $t\subset\bar G$ があって、次の二つが成り立つ。

$$\#t\cdot\dim V_{\rm ram}\le 5\,d_T\log(1+2b^2),\qquad (1-4/b^2)\,d_T\le\dim\sum_{s\in t}\mathrm{good}_s(V_{\rm ram}).$$

ここで $\mathrm{good}_s=\#\bar G\cdot e_0\circ\rho(s)\circ\Pi:V\to T$ である（`PoincareMap/NearIsometry/SecondMomentNearIsometry:28`）。

大域の主張である。$\bar G$ は素点ごとの群の積だが、主張はそれを一つの有限群として扱う。

### 1.2 数の出どころ（証明の本文から）

1. **貪欲法。** `IsSpread.exists_few_le_finrank_iSup_range`（`Abstract/FewTranslates:270`）を、$\varepsilon=(8b^2)^{-1}$ で使う。入力は、一つの平行移動の評価 `isSpread_goodPoincare`（誤差 $\tfrac32\varepsilon$）。
 - 個数：$\#t\dim V\le\tfrac52(1+\log\tfrac1{16\varepsilon})\,d_T=\tfrac52(1+\log\tfrac{b^2}2)d_T$。
 - 次元の不足：$\dim\sum_s\mathrm{good}_s(V)\ge(1-16\varepsilon)d_T=(1-2/b^2)d_T$。
2. **個数の丸め。** `five_halves_mul_one_add_log_le`（`:31`）で $\tfrac52(1+\log\tfrac{b^2}2)\le5\log(1+2b^2)$ に丸める。使う大きさの条件は $2\le b^2$。
3. **源の制限の損。** `finrank_biSup_range_le`（`FewTranslates:330`）で、損は $\#t\cdot\mathrm{codim}\,V_{\rm ram}$ 以下。そのあと三つの不等式で $2/b^2$ にまとめる。
 - $\mathrm{codim}\le\frac f{N-1}\dim V$（`le_finrank_ramifiedSourceForm`、`AutomorphicForm/RamifiedSourceForms/RamificationProjection.lean:514`）。
 - $\frac f{N-1}\le b^{-8}$（`f_div_N_sub_one_le`、同 `:525`。$f\le b$ と $b^9+1\le N$ から）。
 - $b^{-8}\cdot5\log(1+2b^2)\le2/b^2$（`le_of_hasLogBound`）。
4. **合計。** $1-2/b^2-2/b^2=1-4/b^2$。
5. **個数の形の書き換え。** 個数は、いったん $\#t\dim V$ で得てから、$\dim V_{\rm ram}\le\dim V$ で $\#t\dim V_{\rm ram}$ に弱めて渡している（`:100`）。

$\varepsilon=(8b^2)^{-1}$ は、二つの解析の誤差をまとめて押さえるために選んだ数である（`isSpread_goodPoincare` の中。2.2 節）。
- ほぼ等長の誤差 $5b^{-4}$ と、二次モーメントの誤差 $6b^{-4}$ が、どちらも $\varepsilon$ 以下になる。
- 後者は $6b^{-4}\le 9b^{-4}\le(8b^2)^{-1}$ と二度丸めている（$72\le b^2$ を使う）。

### 1.3 主不等式での使われ方（`New/MainInequality.lean:108–278`）

- **一つめの不等式（個数）** は、局所の指数の和に入る（`:167–178`）。
- 主不等式は $\#t\cdot\dim V$ が欲しい。そこで `finrank_sourceForm_le_two_mul` で $\dim V\le2\dim V_{\rm ram}$ として、$\#t\dim V_{\rm ram}$ の評価に戻す。
- 結果：$\sum_p\#t\dim V\cdot\mathrm{allowedLoss}_p\log p\le 5d_T\log(1+2b^2)\cdot2\,\mathrm{errorUnit}$。
- **定理 B の中には $\#t\dim V$ の評価があるのに、それを弱めて渡し、使う側で 2 倍して戻している。**
- **二つめの不等式（次元）** は二か所で使う。
- 族の大きさ $n\ge(1-4/b^2)d_T$。
- そこから $d_T-n\le 4b^{-2}d_T$（補助の形式で補う費用、`:230–239`）と、$n\ge d_T/2$（`:275–278`。$4/b^2\le1/2$）。

### 1.4 外から使われる宣言

Spanning の宣言で外から使われるのは、`exists_le_finrank_iSup_map_goodPoincare` だけ（`cluster_deps.py` の 4 節）。

主不等式は、ほかに PM の `Data.targetDim_pos` と `Data.goodPoincare` を直接使う。ほかのまとまり（UpperBound、LowerBound、GoodTwists）は Spanning を使わない。

## 2. 証明の骨組み

**読み方：第一層と第二層は主張と証明を読んだ。第三層は主張だけ。主項の下（M1〜M5）は主張（docstring）と注釈だけ。**

### 2.1 第一層（定理 B の証明が直接使うもの）

| 段 | 宣言 | 主張 | 局所／大域 | 定数 |
|---|---|---|---|---|
| S1 | `Data.isSpread_goodPoincare`（`SecondMoment/SpanningTheorem:135`） | `IsSpread D.goodPoincare (3/2·(8b²)⁻¹)`。$T$ の任意の部分空間 $F$（$\alpha=\dim F/d_T$）に対して、ある $s$ で $\dim\mathrm{good}_s^{-1}(F)\le(\frac{1+\alpha}2+\frac32\varepsilon)\dim V$ | 大域（D） | $\varepsilon=(8b^2)^{-1}$ は丸めた数 |
| S2 | `IsSpread.exists_few_le_finrank_iSup_range`（`Abstract/FewTranslates:270`） | $0<\varepsilon<1/16$ で、写像の族 $B_s$ が `IsSpread`（誤差 $\frac32\varepsilon$）なら、$\#t\dim V\le\frac52(1+\log\frac1{16\varepsilon})\dim W$ かつ $(1-16\varepsilon)\dim W\le\dim\sum_{s\in t}\mathrm{im}B_s$ となる $t$ がある | 一般 | 仮定の数から結論の数を出す形（7.3.1 の手本） |
| S3 | `finrank_biSup_range_le`（`FewTranslates:330`） | $\dim\sum_{s\in t}\mathrm{im}B_s\le\dim\sum_{s\in t}B_s(U)+\#t(\dim V-\dim U)$ | 一般 | 丸めなし |
| S4 | `le_finrank_ramifiedSourceForm`、`f_div_N_sub_one_le`（AutomorphicForm）、`five_halves_mul_one_add_log_le`（`EnoughForms:31`）、`le_of_hasLogBound` | 1.2 節の 2・3 | 大域（D） | 丸める（$b^{-8}$、$5\log(1+2b^2)$、$2/b^2$） |

### 2.2 第二層

**S1 の下**（`SpanningTheorem:135` の証明）：

| 宣言 | 主張 | 局所／大域 | 定数 |
|---|---|---|---|
| `isSpread_of_second_moment`（`FewTranslates:105`。一般） | 下の囲みを見よ | 一般 | $\varepsilon$ は仮定の数のまま |
| `Data.isNearIsometry_e₀_comp_scaledPoincare`（PM `NearIsometry/SecondMomentNearIsometry:166`） | $e_0P$ は誤差 $5b^{-4}$ のほぼ等長：任意の $U\subset V$ で $\|e_0P\,\mathrm{pr}_U\|^2_{HS}\ge\dim U-5b^{-4}D_X$ | 大域（D） | $5b^{-4}$ |
| `Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le`（`:99`） | $d_T\sum_s\|P^*\rho(s)P\|^2\le\#\bar G(1+6u)D_X^2$ | 大域（D） | $1+6u$ |
| ← `Data.targetDim_le_card_mul_besselDegree_mul_mass`（`:56`） | $d_T\le\#\bar G\cdot\deg\cdot\mathrm{mass}_r$ | 大域 | 等式と包含だけ |
| ← `Data.finrank_principalForm_spaceW`（`:28`） | 自由なレベルの形式の次元 $=\#\bar G\cdot\mathrm{mass}_r\cdot\prod_v(\text{形式次数})$ | 大域 | — |
| ← `Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le`（`:82`） | $\sum_s\|P^*\rho(s)P\|^2\le(1+6u)M_2$。$S$ の上の定理（2.3 節の $\Sigma$）を、$\bar G$ の添字の付け替えで当てはめる | 大域 | — |
| `Data.comap_scaledPoincare_eq_comap_goodPoincare`（`:121`） | 逆像は、座標と 0 でないスカラーでは変わらない | — | — |

$\varepsilon=(8b^2)^{-1}$ への丸めは `:150–158` で行う：$6b^{-4}\le9b^{-4}\le\varepsilon$、$5b^{-4}\le6b^{-4}\le\varepsilon$。

> `isSpread_of_second_moment` の主張。仮定は次の三つ。
> - 有限群 $\Gamma$ が $T$ にユニタリに働く。$\mathrm{pr}_0$ は $\Gamma$ と可換な直交射影。
> - $\mathrm{pr}_0B$ は誤差 $\varepsilon$ のほぼ等長。
> - $\dim T_0\cdot\sum_s\|B^*sB\|^2\le|\Gamma|(1+\varepsilon)(\dim S)^2$。
>
> 結論：$(\mathrm{pr}_0 sB)_s$ は誤差 $\frac32\varepsilon$ で `IsSpread`。

**S2 の下**：
- `IsSpread.exists_codim_le`（`:199`）：不足の割合が $16\varepsilon$ より大きいうちは、一歩で余次元が $(1-\frac{2\dim V}{5\dim W})$ 倍以下になる。
- `IsSpread.exists_codim_le_max`（`:226`）：$l$ 歩のあとの不足は $\max(16\varepsilon,e^{-l\cdot\mathrm{rate}})$ 以下。
- `finrank_sup_range_add_finrank_comap`（`:187`）：次元の加法。

**S3 の下**：`finrank_biSup_map_le`（`:316`）。

### 2.3 第三層：$S$ の上の二次モーメント（主張だけ）

$S$ の上の出口は二つある。

- **Σ**：`Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le`（`SecondMoment/MomentBounds/HilbertSchmidtBounds:91`）。
- 仮定：$S$ が admissible、Weil データがある、$\rho$ はユニタリ、$P$ は `HasAmplitudeBlocks`（PM の定義）。
- 結論：$\sum_{s\in\bar G}\|P^*\rho(s)P\|^2\le(1+6u)M_2$。
- 証明：$\|P_s\|^2$ が $s$ での二次モーメントに等しいこと（`hilbertSchmidtNorm_sq_eq_secondMoment`、`:31`）、正型性（`inner_hilbertSchmidtVector_translate`、`FewTranslates:53`）、$\|P^*P\|^2\le2D_X$（`:57`）から出る。
- **出口の評価**：`Filling.sum_secondMoment_le`（`AmplitudeSecondMomentBounds:477`）。
- $\beta(s)$ を $s$ での二次モーメントとする。$\beta$ が正型で $\beta(1)\le2D_X$ なら、$\sum_s\beta(s)\le(1+6u)M_2$。
- 丸める前の形は private の `sum_secondMoment_le_div`（`:397`）で、$\le\frac{1+4u}{1-u}M_2$。

`sum_secondMoment_le_div` の証明の筋：
1. 選んだ素点の集合と、各素点のベクトルの組を取り、$b^{6k\#\mathrm{places}}\cdot\sum_{s\in\mathrm{fixer}}\beta(s)$ を最大にする（`Finite.exists_max`）。
2. 全部の素点を固定したとき：`secondMoment_fixer_univ_le`（`:149`）で $\le b^{-6kf}M_2$。内訳は次の三つ。
 - スカラー剰余類の個数（`card_inScalarCoset_le`、`:43`）。
 - 残りの項（PM の `sqrt_secondMoment_compl_besselS_le`）。
 - リンクの減衰（PM の `linkSecondMoment_le_of_le_meetNorm`）。
3. そうでないとき：固定していない素点 $w$ を一つ取る。最大性から、$w$ での固定群の質量は小さい。
 - 開いていない元：`sum_not_isOpenElement_le`（`:345`。$w$ だけの局所の評価）で $\le u\cdot\mathrm{mass}$。中身は `sum_leadingMinor_eq_zero_le`（`:275`）と、有限体の指標和 `card_mul_sum_det_eq_zero_le`（`Abstract/PositiveType:151`。$q\,\Theta\{\det(A_1^\top\pi(s)A_0)=0\}\le2\Theta(G)+q^{|m|+|n|/2}Y$）。
 - 開いた元：`secondMoment_fixer_isOpenElement_le`（`:212`）で $\le(1+4u)b^{-6k\#\mathrm{places}}M_2$。入力は主項 `linkSecondMoment_isOpenElement_le` と、PM の残りの項。
 - 二つを合わせて $\mathrm{mass}\le(1+4u)C+u\cdot\mathrm{mass}$ を解く。

**主項**の出口は `Filling.linkSecondMoment_isOpenElement_le`（`MainTerm/EnergyEstimate:659`）。

$$\sum_{\text{リンク, 類の組},\ s\in\mathrm{fixer}(Sg,d)\text{ が開いた元}}\|\text{切断した振幅の類和}\|^2\le(1+b^{-4})\,b^{-6k|Sg|}M_2\nu^2.$$

その下は 5 段（M1〜M5）。

| 段 | 宣言 | 主張（要約） | 局所／大域 |
|---|---|---|---|
| M1 大胞 | `exists_amplitudeSum_eq_sum_cosetAmplitude`（`GlobalToLocal:337`）、`IsOpenElement.leadingMinor_ne_zero`（`EnergyEstimate:114`） | 開いた元の上の項の和は、頭 $p\in\mathrm{entrySet}^\varrho$ についての $w_p\sigma$ の剰余類和 `cosetAmplitude` の有限和になる | 大域 |
| M2 局所化 | `IsFillingData.cosetAmplitude_eq_kloostermanSum_smul`（`:798`）→ `scaledOrbitalIntegral_smul_eq_cosetAmplitude`（`:874`） | 剰余類和 ＝ $T$ でのクルースターマン和 × 無限素点の軌道積分 | 大域 → 局所 |
| M3 ジーゲルの一歩 | `IsFillingData.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity`（`SiegelTopBound:910`）、`siegel_sum_le_lintegral_sphere`（`:803`）、頭の組の版 `IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le`（`EnergyEstimate:501`） | $r^2\sum_i\|\sum_p\mathrm{cosetAmp}\|^2\le(1+b^{-6})\,\mathrm{scaledSiegelConst}\cdot\mathrm{Re}\sum_{t,p,q}\prod_v\mathrm{bandLimit}_v\cdot\mathrm{lastEntryDensity}_T/\mathrm{massRatio}$ | 大域（ジーゲルの公式）。$T$ の密度は局所 |
| M4 篩 | `sieve`（`GlobalSieve:1115`）、片側ポアソン和 `sum_ratPoint_le_mul_add_integral_of_fourier_le`（`:361`）、`sum_height_inv_cube_le`（`Frequencies:282`）、有限素点の系 `IsFillingData.sieveSystem_vectorFixerOnPlaces`（`FiniteSieveSystem:291`）、`vectorFixerOnPlaces_spec`（`FixedLines:751`） | 上の和 $\le\prod_i\mathrm{poissonConst}_i\cdot\bigl(\prod_v\frac{1+b^{-10}}{\deg_v}\cdot\frac{1+b^{-6}}{b^{6k|Sg|}}+b^{2403n^9f}\mathrm{decayConst}\bigr)$。<br>固定した素点のブロックごとに、利得は $b^{6k}$（`onePlaceVectorFixer_spec`） | 大域（ポアソン和、周波数の和）＋ 局所（ブロックごと、積は `massIntegral_pi_eq`） |
| M5 定数 | `sieve_constant_le`（`EnergyEstimate:291`）、`scaledSiegelConst_mul_decayConst_le`（`:203`） | 定数を合わせて $r^2(1+b^{-4})b^{-6k|Sg|}M_2\nu^2$ にまとめる | 大域 |

M3 の右辺の局所の入力は、素点で分かれて置かれている。
- 有限素点の最後の成分の密度 `Floors.PlaceData.lastEntryDensity`（`LocalDensities/FinitePlaces/TopFloor:610`）と、ファイバーの測度（`FiberMeasures:467`）は Spanning にある。
- 実素点の `bandLimit` は、PM の `BesselSystem` の欄（`BesselFunctions/Basic/BesselBasic:1123` の `hasLocalBounds`）にある。

### 2.4 「二次モーメント」「ほぼ等長」「少ない平行移動で張る」の中身

**一般の議論（D も $S$ も取らない。`FewTranslates`）**
1. ほぼ等長（PM の `IsNearIsometry A ε`）は「任意の $U$ で $\|A\,\mathrm{pr}_U\|^2\ge\dim U-\varepsilon\dim S$」である。$A$ が平均として等長に近い、という意味。
2. 二次モーメントは $\frac1{|\Gamma|}\sum_s\|B^*sB\|^2$ である。これは平均の作用素 $\mathcal A=\mathbb E_s\,sBB^*s^{-1}$ のヒルベルト＝シュミットノルムの二乗に等しい（トレースの巡回性と、群の平行移動）。$\dim T_0\cdot\|\mathcal A\|^2\le(1+\varepsilon)(\dim S)^2$ は、$\mathcal A$ がほぼスカラー（タイトなフレームに近い）ことを言う。
3. 部分空間 $W$ への射影を考えると、コーシー＝シュワルツで $\mathbb E_s\|\mathrm{pr}_W sB\|^2\le\sqrt{\alpha(1+\varepsilon)}\dim S$。
4. 平均以下の $s$ を一つ取る（確率の議論：平均より大きくない元がある）。その $s$ の逆像の上で、ほぼ等長を使う。
5. 算術平均と幾何平均の比較で $\dim\le(\frac{1+\alpha}2+\frac32\varepsilon)\dim S$。
6. 最後は貪欲な被覆である。一歩ごとに不足の割合が $(1-\frac{2\dim V}{5\dim W})$ 倍になり、$1-x\le e^{-x}$ で段数を数える。

**当てはめ（D。`SpanningTheorem`）**
- 作用がユニタリ（`Space.inner_formRep`）。
- $e_0$ が中心的な直交射影（`isCentralProj_e₀`）。
- ほぼ等長は PM、二次モーメントは $S$ の上の定理と次元の式から。
- 座標とスカラーの取り替えでは逆像が変わらない。

**$S$ の上の二次モーメント（`MomentBounds`）**
- $s\mapsto\|P_s\|^2$ は正型の関数である（$u_s$ を $sPP^*s^{-1}$ のヒルベルト＝シュミットのベクトルとすると $\|P_{a^{-1}b}\|^2=\langle u_a,u_b\rangle$）。
- 正型の関数の一般の事実を使う：$\beta(s)\le\beta(1)$（PM の `le_apply_one_of_inner_eq`）と、有限体の上の特異な小行列式の割合（`PositiveType`）。
- 開いた元には主項を、それ以外には固定群の小ささを当てる。
- 重み付き最大で、固定する素点を一つずつ増やす。

**解釈（調査者の読み。確かめていない）**：定理 B は「フレームとしてほぼタイトで、各像がほぼ等長なら、少数の平行移動の像で張れる」という有限次元の線形代数の定理を、ポアンカレ写像の平行移動に当てはめたものである。数論は、タイトさ（二次モーメント）の評価にだけ入る。

### 2.5 文献（注釈のまま。中身は確かめていない）

| 場所 | 注釈が挙げる文献 | 読み方 |
|---|---|---|
| `FewTranslates` | 二次モーメントからの階数の評価：Welch 1974。対数の損のある貪欲な被覆：Wolsey 1982 | 注釈 |
| `EnergyEstimate`（`Frequencies` を除く MainTerm と LocalDensities の各ファイルは「EnergyEstimate を見よ」） | Jacquet–Ye 1999、Y. Liu 2014、Siegel 1935 | 注釈 |
| `SpanningTheorem` | Petersson 1932、Benedetto–Fickus 2003、Muić 2010 | `INDEX.md` による。ファイルの冒頭には文献の節が無い |
| `GlobalSieve` | Jacquet 2003、2004、Blomer–Buttcane 2015、Deshouillers–Iwaniec 1982 | `INDEX.md` による。ファイルの冒頭には文献の節が無い |
| `PositiveType` | 「PM の Moments を見よ」。Moments の文献は Herman 2011、Iwaniec–Li 2007、Michel–Ramakrishnan–Yang 2023 | `INDEX.md` |

## 3. PoincareMap との境目

**読み方：依存の集計と、PM の宣言の見出し。名前が重なる所は主張を読んだ。**

### 3.1 Spanning が使う PM の宣言

PM の 361 宣言を、辺 2,811 本で直接使う。PM の下位フォルダごとに：

| PM の下位フォルダ | 宣言 | 辺 | 主なもの |
|---|---:|---:|---|
| `Terms/Setting` | 142 | 1,668 | `Filling` とその欄（`b`、`IsAdmissible`、`ResidueGL`、`Classes`、`latticeMiddle`、`IsFillingData`、`toPlaces`） |
| `LocalDensities/FinitePlaces` | 46 | 403 | `PlaceData.IntermediateGroup`、`congruenceSubgroup`、`IsLargeLatticeData`、`vectorOfLastEntry` |
| `LocalDensities/Places` | 49 | 322 | `Floors.PlaceData`、`levelUnit`、`groupMeasure`、`headDensity` |
| `BesselFunctions/Basic` | 25 | 193 | `BesselSystem`、`besselOrbitalIntegral`、`FullOrCut`、`latticeMiddleGram` |
| `Terms/Contributing` | 16 | 59 | `FrameVector`、`vectorFixer`、`fixer`、`IsOpenElement`、`InScalarCoset`、`meetNorm` |
| `Terms/Cells` | 14 | 29 | `two_le_b`、`pow_mul_identitySecondMoment_le_mainSecondMoment`、`termDiscNorm` |
| `Abstract/HilbertSchmidt` | 14 | 28 | `hilbertSchmidtNorm`、`orthoProj`、`IsNearIsometry` |
| `Abstract/SieveSystem` | 11 | 24 | `SieveSystem`、`headWeight`、`SieveSystem.pi` |
| `NearIsometry` | 11 | 18 | `goodPoincare`、`scaledPoincare`、`hasAmplitudeBlocks_scaledPoincare`、`isNearIsometry_e₀_comp_scaledPoincare`、`targetDim_pos` |
| `RemainingTerms` | 15 | 29 | `secondMoment`、`linkSecondMoment`、`sqrt_secondMoment_compl_besselS_le`、`linkSecondMoment_le_of_le_meetNorm` |
| ほか（`SecondMoment/Moments` 5、`PoincareSeries` 7、`Terms/Cutoffs` 5） | 17 | 38 | `HasAmplitudeBlocks`、`hilbertSchmidtNorm_sub_one_sq_le`、`filling`、`sourceFormCoords` |

まとまりごとに見ると、PM の宣言を最も多く使うのは主項（B7 128、B9 103、B10 108、B8 102）と、組み立ての B4（81）である。

### 3.2 PM の出口のうち、Spanning だけが使うもの／ほかとも共有するもの

**共有するもの（3）**
- `Data.goodPoincare`：主不等式と UpperBound も使う。
- `Data.poincare`：UpperBound も使う。
- `Data.targetDim_pos`：主不等式も使う。

Spanning が使う PM の宣言のうち、残りの 358 は、PM の外では Spanning だけが使う。

**Spanning のほかに使い手が一つもない PM の宣言（27）**

| 種類 | 宣言 |
|---|---|
| 一般の補題 | `le_apply_one_of_inner_eq`、`sum_subgroup_filter`（`RemainingTerms/SquareExpansion`） |
| 残りの項の出口 | `Filling.sqrt_secondMoment_compl_besselS_le`、`inScalarCoset_one`、`InScalarCoset.not_isOpenElement`（同）。`Filling.secondMoment_nonneg`（`RemainingTermsSize`） |
| fixer の API | `mem_vectorFixer_true`／`_false`、`meetsAt_of_mem_vectorFixer`、`mem_fixer_insert`（`Climbing`） |
| 大きさの比較 | `pow_mul_identitySecondMoment_le_mainSecondMoment`（`Cells/Terms`）。`half_pow_le_inv_pow_six`、`rootDiscr_le_b`（`FillingDataAndTerms`） |
| 有限素点の局所 | `enorm_floorForm_le`、`modulus_le_volume_nonunits`、`lintegral_formMajorant_ne_top`（`FiniteShells`）。`continuous_vectorOfLastEntry`、`form_vectorOfLastEntry`、`lastIsotropicDual_spec`（`FramesStandardLevel`）。`floorForm_zero_eq_integral`（`Densities`） |
| 篩・ベッセル系 | `SieveSystem.pi`、`BesselSystem.hasLocalBounds` |
| D の上の補題 | `Data.poincareScale_pos`、`Data.levelRepresentation_apply` |
| 項の分類 | `frameDisc_weylElem_mul`、`link_weylElem_mul_eq_iff`（`Cells/Link`）、`termsOfLink` |

### 3.3 Spanning のためだけにある PM の部分

`exclusive_support.py` で、Spanning の入口からの閉包と、ほかのフォルダ（UpperBound、LowerBound、MainInequality）の入口からの閉包を比べた。
- PM の 3,226 宣言のうち、Spanning を通ってしか届かないのは **73**（見方「全部」）。見方「定義の中の定理を除く」では 101。
- 内訳：`Abstract/SieveSystem` 25 のうち 19、`Climbing` 76 のうち 10、`FiniteShells` 30 のうち 9、`FramesFiniteDepth` 26 のうち 8、`SquareExpansion` 42 のうち 6。後者の見方では、さらに `Places/Densities` 13、`Places/Gains` 9。

PM がほとんど全部共有になる理由は、主不等式の `targetDim_pos` にある。`targetDim_pos` → `finrank_targetForm_ne_zero` → ほぼ等長 → 有限素点の質量積分（`Floors.PlaceData.massIntegral`）と、ほぼ等長の段で PM のほとんど全体に届く。UpperBound の `goodPoincare` も、定義の値を通って `besselSystem` に届く。

### 3.4 名前が重なる所の比べ

| PM | Spanning | 中身の比べ |
|---|---|---|
| `NearIsometry/SecondMomentNearIsometry`（187 行） | `SecondMoment/SpanningTheorem`（177 行） | **PM**：$\mathrm{good}_s$、$P$、$\bar G$ の付け替え、`levelRepresentation` を定義する。展開 `hasAmplitudeBlocks_scaledPoincare`（$P^*\rho(s)P$ の区画は振幅の和）、`bad_types_rare`、ほぼ等長 $5b^{-4}$ を示す。名前の「SecondMoment」は、ベッセル部分群の近くの対角の誤差 $\|P^*P-1\|$ のこと。<br>**Spanning**：群の全体での和と、目標の次元。<br>同じ対象（$P$、$\rho$）を両方が使い、定義は PM にある。境目は自然 |
| `SecondMoment/Moments`（1,169 行） | `SecondMoment/MomentBounds`（625 行） | どちらも `HasAmplitudeBlocks` の上の議論。<br>**PM**：ベッセル部分群の近く（`besselTranslate`、$\|P^*P-1\|$、悪い型）。<br>**Spanning**：群の全体（正型性、fixer、開いた元と閉じた元）。<br>`HilbertSchmidtBounds` の翻訳の二補題（`:31`、`:57`）は PM の `hilbertSchmidtNorm_sub_one_sq_le` だけを使い、主題は Moments に近い。ただ使い手は Spanning だけなので、Spanning に残す案にした |
| `LocalDensities/{Places, FinitePlaces, RealPlace}` | `LocalDensities/FinitePlaces/{FiberMeasures, TopCorrelation, TopFloor}` | 名前空間はどちらも `New.Floors`。対象も同じ（`PlaceData`、`IsLargeLatticeData`、`IntermediateGroup`、`besselVector`）。<br>Spanning の三つは「最後の床（$\varrho$）の密度」で、篩の最上段の形式になる。実素点の最上段の形式 `bandLimit` は PM の `RealPlace/RealBandLimits` にある。**素点の種類で置き場所が割れている** |
| `Abstract/{HilbertSchmidt, SieveSystem}` | `Abstract/{FewTranslates, PositiveType}` | どれも D を取らない。`SieveSystem` は、PM の中では `BesselBasic` と `RealBandLimits` の 2 か所だけが使い、あとは Spanning の主項が使う。`PositiveType` は PM が使わない。<br>`le_apply_one_of_inner_eq` と `sum_subgroup_filter`（PM の `SquareExpansion`）は正型性の一般の事実で、使い手は Spanning だけ |
| `RemainingTerms` | （無し） | Spanning は出口（`sqrt_secondMoment_compl_besselS_le`、`linkSecondMoment_le_of_le_meetNorm`）と定義（`secondMoment`、`linkSecondMoment`）だけを使う。自然 |

### 3.5 境目は自然か

おおむね自然である。PM は写像 $P$ の構成、その展開、局所の密度、残りの項、ほぼ等長を受け持つ。Spanning は群の全体での二次モーメント、主項、線形代数を受け持つ。

不自然な所は三つ。
1. **有限素点の主項の局所入力**（Spanning の `LocalDensities/FinitePlaces` と `KloostermanSum`）と、**実素点の主項の局所入力**（PM の `BesselSystem.bandLimit`・`hasLocalBounds`・`RealBandLimits`）が、別のまとまりにある。前者を PM へ移すと揃う。
2. 正型性の一般の事実が、Spanning（`PositiveType`）と PM（`SquareExpansion` の二補題）に割れている。
3. 篩の公理 `SieveSystem` が PM にある。ほとんど主項だけのものだが、PM の `BesselSystem` が欄に持つので、Spanning へは移せない。`BesselSystem` から主項の欄を外すかどうかは、PM の側の判断になる。

## 4. 主題の切れ目

**読み方：依存の集計（`cluster_deps.py`）と、ファイル冒頭の注釈。**

### 4.1 まとまり（`study/tools/spanning-clusters.json`）

| まとまり | ファイル | 行 | 宣言 | D を取る | 何を示す所か | 出口 |
|---|---|---:|---:|---:|---|---|
| B0 出口 | `EnoughForms` | 119 | 4 | 4 | 定理 B | `exists_le_finrank_iSup_map_goodPoincare` |
| B1 少ない平行移動で張る | `Abstract/FewTranslates` | 346 | 10 | 0 | 二次モーメント＋ほぼ等長 → 広がり → 貪欲法 | `isSpread_of_second_moment`、`IsSpread.exists_few_le_finrank_iSup_range`、`finrank_biSup_range_le` |
| B2 正型の関数 | `Abstract/PositiveType` | 215 | 8 | 0 | 正型の関数の和。有限体の上の特異な小行列式の割合 | `card_mul_sum_det_eq_zero_le`、`inner_sum_sum_eq_card_mul` |
| B3 D への当てはめ | `SecondMoment/SpanningTheorem` | 177 | 6 | 6 | 目標の次元、D の二次モーメント、一つの平行移動 | `isSpread_goodPoincare` |
| B4 二次モーメントの組み立て | `SecondMoment/MomentBounds/*` | 625 | 19 | 0 | $\sum_s\|P_s\|^2\le(1+6u)M_2$ | `HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le` |
| B5 数体の周波数の和 | `MainTerm/Frequencies` | 314 | 22 | 0 | $\sum_\nu\prod_v[\nu]_v^{-3}\le(64\cdot38e^4)^f$ | `sum_height_inv_cube_le` |
| B6 大域の篩 | `MainTerm/GlobalSieve` | 1,205 | 68 | 0 | 片側ポアソン和を頭の成分ごとに繰り返す篩 | `sieve` |
| B7 振幅の局所化 | `MainTerm/{CosetAmplitude, KloostermanSum, GlobalToLocal}` | 1,327 | 63 | 0 | 大胞への還元と、剰余類和 ＝ クルースターマン和 × 軌道積分 | `exists_amplitudeSum_eq_sum_cosetAmplitude`、`scaledOrbitalIntegral_smul_eq_cosetAmplitude` |
| B8 ジーゲルの一歩 | `MainTerm/SiegelTopBound` | 1,050 | 31 | 0 | ジーゲルの公式を上界として使い、類和を最後の成分の密度で押さえる | `sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity` |
| B9 有限素点の篩の系 | `MainTerm/{FixedLines, FiniteSieveSystem}` | 1,192 | 49 | 0 | 固定した直線（ブロックごとの利得 $b^{6k}$）と、$T$ の `SieveSystem` | `sieveSystem_vectorFixerOnPlaces`、`vectorFixerOnPlaces_spec` |
| B10 主項の組み立て | `MainTerm/EnergyEstimate` | 730 | 17 | 0 | M1〜M5 を合わせる | `linkSecondMoment_isOpenElement_le` |
| B11 最後の成分の密度 | `LocalDensities/FinitePlaces/*` | 2,156 | 90 | 0 | 有限素点のファイバーの測度、スケールした軌道積分、最後の成分の密度 | `lastEntryDensity` とその性質 |

### 4.2 依存（直接の辺の数。$A\to B$ は「$A$ が $B$ を使う」）

- B0 → B1（2）、B3（1）。
- B3 → B1（2）、B4（1）。
- B4 → B1（1）、B2（1）、B10（1）。
- B1 → B2（1）。
- B10 → B7（17）、B6（9）、B8（3）、B9（3）、B11（2）。
- B9 → B11（9）、B8（5）、B6（3）、B7（1）。
- B8 → B11（34）、B7（15）。
- B7 → B11（1）。
- B6 → B5（6）。
- 葉：B2、B5、B11。輪は無い。

B9 → B8 の 5 本は、`adelicFrequency`・`piNAt`・`piNAt_mul_star`（共有の設定）を通るだけ。B8 → B7 は大胞の補題と局所化の両方を使う。

### 4.3 今の下位フォルダとの比べ

下位フォルダの間の依存は一方向である（ルート → SecondMoment・Abstract、SecondMoment → MainTerm・Abstract、MainTerm → LocalDensities）。逆向きの宣言の辺は 0。ずれは次のとおり。

| 今のフォルダ | 依存から見た中身 |
|---|---|
| `SecondMoment/` | D の当てはめ（B3。定理 B の直接の入力）と、$S$ の上の組み立て（B4）が同居する。層が違う |
| `MainTerm/` | 一般の数論（B5）、局所（`KloostermanSum`）、大域が混ざる。`GlobalToLocal` は大胞（`:45–337`）と局所化（`:441–874`）の二主題。`EnergyEstimate` は大胞（`:61–114`）、定数（`:128–386`）、ジーゲルの一歩（`:396–501`）、出口（`:589–`）の四主題 |
| `LocalDensities/FinitePlaces/` | PM の `LocalDensities/FinitePlaces` と同じ主題、同じ名前空間 |
| `Abstract/` | 一般（D も $S$ も取らない）。`FewTranslates` は定理 B の核心の議論、`PositiveType` は B4 の道具 |

## 5. 宣言の単位の配置の表

**読み方：依存の集計（`decl_placement_rows.py` と同じ方法）。案は 3〜4 節の主題と、6 節の形から決めた。Lean では試していない。**

**列の意味**
- 「D／S」：主張が取るもの。
- D（段）＝データを取る。段は `data_dependence.py` の証明の段。
- S ＝`Filling` を取る。
- 局所 ＝`Floors.PlaceData` などを取る。
- 一般 ＝主張に New の構造体が無い。「一般（New の型）」は、主張に外の New の型（HS ノルムなど）が出る。
- 「使い手」：
- 外 ＝Spanning の外。
- 他 ＝Spanning の中の、ほかのファイル。
- 同 n ＝同じファイルの中の使い手の数。
- 行は、ファイルの中のデータの行。

ファイルごとに既定の案を書き、そこから外れる宣言だけ、表の「案」の列に書く。

**`EnoughForms`**　既定の案：`TheoremB`（出口）

| 宣言 | 場所 | D／S | 使い手 | 案（既定と違えば） |
|---|---|---|---|---|
| `Data.five_halves_mul_one_add_log_le` | `:31` thm | D（エ） | 同 1 | 既定（丸めを主不等式へ移すなら、主不等式へ） |
| `Data.bestGoodTranslateSubset` | `:44` def | D（ウ） | 同 1（spec だけ） | 消す（使い手なし。T1 の後に残った選択の定義） |
| `Data.bestGoodTranslateSubset_spec` | `:50` thm | D（ウ） | — | 消す |
| `Data.exists_le_finrank_iSup_map_goodPoincare` | `:77` thm | D（オ） | 外：MainInequality | 既定 |

**`Abstract/FewTranslates`**　既定の案：`FewTranslates`（一般の定理。D も S も取らない）

| 宣言 | 場所 | D／S | 使い手 | 案 |
|---|---|---|---|---|
| `IsSpread` | `:33` def | 一般 | 他：SpanningTheorem；同 4 | 既定 |
| `inner_hilbertSchmidtVector_translate` | `:53` thm | 一般（New の型） | 他：HilbertSchmidtBounds；同 1 | 既定 |
| `sq_sum_hilbertSchmidtNorm_orthoProj_comp_le` | `:75` thm | 一般（New の型） | 同 1 | 既定 |
| `isSpread_of_second_moment` | `:105` thm | 一般（New の型） | 他：SpanningTheorem | 既定 |
| `IsSpread.exists_codim_le` | `:199` thm | 一般 | 同 2 | 既定 |
| `IsSpread.exists_codim_le_max` | `:226` thm | 一般 | 同 1 | 既定 |
| `IsSpread.exists_few_le_finrank_iSup_range` | `:270` thm | 一般 | 他：EnoughForms | 既定 |
| `finrank_biSup_map_le` | `:316` thm | 一般 | 同 1 | 既定 |
| `finrank_biSup_range_le` | `:330` thm | 一般 | 他：EnoughForms | 既定 |
| 残りの補題 1 個（`finrank_sup_range_add_finrank_comap`） | | 一般 | 同 | 既定 |

**`Abstract/PositiveType`**　既定の案：移す：PM `Abstract/PositiveType`（新しいファイル）。一般（有限群・有限体）で、PM の `HilbertSchmidt` の隣に置く。PM の `SquareExpansion` の `le_apply_one_of_inner_eq`・`sum_subgroup_filter` も、ここへ集める。

| 宣言 | 場所 | D／S | 使い手 | 案 |
|---|---|---|---|---|
| `inner_sum_sum_eq_card_mul` | `:41` thm | 一般 | 他：FewTranslates；同 2 | 既定 |
| `re_sum_addChar_dotProduct_mul_le` | `:102` thm | 一般 | 同 1 | 既定 |
| `card_mul_sum_det_eq_zero_le` | `:151` thm | 一般 | 他：AmplitudeSecondMomentBounds | 既定 |
| 残りの補題 5 個 | | 一般 | 同 | 既定 |

**`SecondMoment/SpanningTheorem`**　既定の案：`OneTranslate`（D から一般の定理の仮定を確かめる）

| 宣言 | 場所 | D／S | 使い手 | 案 |
|---|---|---|---|---|
| `Data.finrank_principalForm_spaceW` | `:28` thm | D（オ） | 同 1 | 移す：`New/AutomorphicForm`（次元の式）。依存は AutomorphicForm 以下（YoungDiagram、Setting、Lib）だけ |
| `Data.targetDim_le_card_mul_besselDegree_mul_mass` | `:56` thm | D（オ） | 同 1 | 既定（`filling.besselDegree` が PM なので、AutomorphicForm へは移せない） |
| `Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` | `:82` thm | D（オ） | 同 1 | 既定 |
| `Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le` | `:99` thm | D（オ） | 同 1 | 既定 |
| `Data.comap_scaledPoincare_eq_comap_goodPoincare` | `:121` thm | D（ウ） | 同 1 | 既定 |
| `Data.isSpread_goodPoincare` | `:135` thm | D（オ） | 他：EnoughForms | 既定 |

**`SecondMoment/MomentBounds/HilbertSchmidtBounds`**　既定の案：`SecondMoment/HilbertSchmidt`（HasAmplitudeBlocks を ‖P_s‖ に翻訳）

| 宣言 | 場所 | D／S | 使い手 | 案 |
|---|---|---|---|---|
| `Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_sq_eq_secondMoment` | `:31` thm | S | 同 1 | 既定（代案：PM `SecondMoment/Moments`） |
| `Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_adjoint_comp_sq_le` | `:57` thm | S | 同 1 | 既定（代案：同） |
| `Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le` | `:91` thm | S | 他：SpanningTheorem | `SecondMoment`（出口） |

**`SecondMoment/MomentBounds/AmplitudeSecondMomentBounds`**　既定の案：`SecondMoment/FixerBounds`（fixer の上の評価）

| 宣言 | 場所 | D／S | 使い手 | 案 |
|---|---|---|---|---|
| `Filling.card_inScalarCoset_le` | `:43` thm | S | 同 1 | 既定 |
| `Filling.pow_mul_identitySecondMoment_le_mul_mainSecondMoment` | `:67` thm | S | 同 2 | 既定 |
| `Filling.sum_secondMoment_inScalarCoset_le` | `:99` thm | S | 同 1 | 既定 |
| `Filling.eight_mul_M_pow_mul_identitySecondMoment_le` | `:115` thm | S | 同 1 | 既定 |
| `Filling.div_levelPrime_pow_mul_mainSecondMoment_le` | `:130` thm | S | 同 1 | 既定 |
| `Filling.secondMoment_fixer_univ_le` | `:149` thm | S | 同 1 | 既定 |
| `Filling.secondMoment_fixer_isOpenElement_le` | `:212` thm | S | 同 1 | 既定 |
| `Filling.levelPrime_pow_mul_sqrt_le` | `:258` thm | S | 同 1 | `SecondMoment/ClosedElements`（開いていない元の割合。一つの $w$ での局所の評価） |
| `Filling.sum_leadingMinor_eq_zero_le` | `:275` thm | S | 同 1 | `SecondMoment/ClosedElements` |
| `Filling.sum_not_isOpenElement_le` | `:345` thm | S | 同 1 | `SecondMoment/ClosedElements` |
| `Filling.le_one_add_six_mul_of_le_add` | `:388` thm | 一般 | — | 消す（使い手なし。前の署名の名残） |
| `Filling.sum_secondMoment_le` | `:477` thm | S | 他：HilbertSchmidtBounds | `SecondMoment`（出口） |
| 残りの補題 2 個（`secondMoment_univ_eq_secondMoment_compl_besselS`、`levelPrime_pow_le_meetNorm_of_mem_fixer`） | | S | 同 | 既定 |
| 残りの補題 2 個（private の `div_one_sub_le_one_add_six_mul`、`sum_secondMoment_le_div`） | | 一般・S | 同 | `SecondMoment`（出口）。`sum_secondMoment_le_div` は丸める前の形なので、公開を勧める |

**`MainTerm/EnergyEstimate`**　既定の案：`MainTerm/Constants`（定数の比較）

| 宣言 | 場所 | D／S | 使い手 | 案 |
|---|---|---|---|---|
| `Filling.integralFrameMinor` | `:71` def | S | 同 4 | `MainTerm/BigCell`（開いた元なら先頭の小行列式は 0 でない） |
| `Filling.termIntegralTranslate` | `:76` def | S | 同 2 | `MainTerm/BigCell` |
| `Filling.IsOpenElement.leadingMinor_ne_zero` | `:114` thm | S | 同 1 | `MainTerm/BigCell` |
| `Filling.normalizingConst` | `:167` def | S | 同 6 | `MainTerm/SiegelStep`（ジーゲルの一歩も使うので、下の段に置く） |
| `Filling.scaledSiegelConst_mul_decayConst_le` | `:203` thm | S | 同 1 | 既定 |
| `Filling.sieve_constant_le` | `:291` thm | S | 同 1 | 既定 |
| `Filling.prod_bandLimit_eq_gram` | `:448` thm | S | 同 1 | `MainTerm/SiegelStep` |
| `Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le` | `:501` thm | S | 同 1 | `MainTerm/SiegelStep`（頭の組についてのジーゲルの一歩） |
| `Filling.sum_norm_sum_cosetAmplitude_sq_le` | `:589` thm | S | 同 1 | `MainTerm`（出口） |
| `Filling.linkSecondMoment_isOpenElement_le` | `:659` thm | S | 他：AmplitudeSecondMomentBounds | `MainTerm`（出口） |
| 残りの補題 2 個（`leadingMinor_frameGram_map`、`integralFrameMinor_spec`） | | S | 同 | `MainTerm/BigCell` |
| 残りの補題 4 個（`one_add_inv_pow_ten_pow_le`、`one_add_pow_six_mul_add_pow_ten_le_one_add_pow_four`、`prod_poissonConst_eq`、`normalizingConst_sq_pos`） | | S・一般 | 同 | 既定 |
| 残りの補題 1 個（`gramScalar_mul_headDensity`） | | S | 同 | `MainTerm/SiegelStep` |

**`MainTerm/GlobalSieve`**　既定の案：`MainTerm/GlobalSieve`（大域の篩）

| 宣言 | 場所 | D／S | 使い手 | 案 |
|---|---|---|---|---|
| `Filling.globalChar` | `:43` def | S | 他：FiniteSieveSystem；同 26 | 既定 |
| `Filling.frequencyDecay` | `:51` def | S | 他：EnergyEstimate、FiniteSieveSystem；同 3 | 既定 |
| `Filling.ratPoint` | `:57` def | 一般 | 同 9 | 既定 |
| `Filling.sum_frequencies_le` | `:126` thm | S | 同 1 | 既定 |
| `Filling.extendToAdeles` | `:249` def | 一般 | 同 8 | 既定（一般のアデールの補題。移すなら NumberTheory。確かでない） |
| `Filling.sum_ratPoint_le_mul_add_integral_of_fourier_le` | `:361` thm | S | 同 1 | 既定 |
| `Filling.GlobalHead` | `:435` def | 一般 | 同 16 | 既定 |
| `Filling.unitOrOneAtPlaces` | `:439` def | 一般 | 同 10 | 既定 |
| `Filling.IsGlobalSieveSystem` | `:446` def | S | 同 8 | 既定 |
| `Filling.BoundsDecay` | `:461` def | S | 同 7 | 既定 |
| `Filling.scaledEntry` | `:471` def | S | 同 8 | 既定 |
| `Filling.scaledHead` | `:476` def | S | 同 17 | 既定 |
| `Filling.poissonConst` | `:481` def | S | 他：EnergyEstimate；同 7 | 既定 |
| `Filling.entryDensity` | `:490` def | S | 同 7 | 既定 |
| `Filling.densitySum` | `:498` def | S | 同 6 | 既定 |
| `Filling.densitySum_le` | `:695` thm | S | 同 1 | 既定 |
| `Filling.prod_abs_realM` | `:731` thm | S | 他：EnergyEstimate | 既定 |
| `Filling.frequencyScaleBound`（private） | `:748` def | S | 同 3 | 既定 |
| `Filling.decayConst` | `:764` def | S | 他：EnergyEstimate；同 4 | 既定 |
| `Filling.boundsDecay_prod` | `:837` thm | S | — | 消す（使い手なし。局-3 の後に残った前の署名） |
| `Filling.headProduct` | `:852` def | 一般 | 同 7 | 既定 |
| `Filling.globalWeight` | `:914` def | S | 同 7 | 既定 |
| `Filling.sq_sum_globalWeight_le` | `:1088` thm | S | 同 1 | 既定 |
| `Filling.sieve` | `:1115` thm | S | 他：EnergyEstimate | 既定 |
| 残りの補題 42 個 | | S・一般 | 同 | 既定 |
| 残りの補題 1 個（`absNorm_denominator_le`） | | 一般 | 同 | 移す：NumberTheory（`Frequencies` と一緒に） |
| 自動生成の `densitySum.match_1.splitter` | `:0` | — | — | 親に従う |

**`MainTerm/Frequencies`**　既定の案：移す：`New/NumberTheory/Fields/FrequencySums`（仮）。一般の数論で、D も S も PM も使わない。全 22 宣言が既定どおり。
- 定義（8）：`denominator`（`:31`）、`integralDenominatorMul`（`:48`）、`denominatorCosetSubgroup`（`:69`）、`denominatorCosetNumerator`（`:74`）、`denominatorCosetLabel`（`:82`）、`squareCorner`（`:138`）、`squareIndex`（`:142`）。
- 外のファイル（GlobalSieve）から使われる定理：`mem_denominator`（`:39`）、`denominator_ne_bot`（`:43`）、`sum_height_inv_cube_le`（`:282`）。
- 残りの補題：12 個。

**`MainTerm/CosetAmplitude`**　既定の案：`MainTerm/BigCell`（項の剰余類和の定義）

| 宣言 | 場所 | D／S | 使い手 | 案 |
|---|---|---|---|---|
| `Filling.cosetAmplitude` | `:28` def | S | 他：EnergyEstimate、GlobalToLocal、SiegelTopBound | 既定 |
| `Filling.boundedNonzeroIntegers` | `:36` def | S | 他：GlobalToLocal；同 3 | 既定 |
| `Filling.finite_quotient_boundedNonzeroIntegers` | `:51` thm | S | 他：GlobalToLocal；同 1 | 既定 |
| `Filling.entrySet` | `:57` def | S | 他：EnergyEstimate、GlobalToLocal | 既定 |
| `Filling.eventually_mem_integralOff` | `:60` thm | 一般 | — | 消す（使い手なし） |
| `Filling.nonIntegralPlaces` | `:70` def | 一般 | 同 3 | 既定 |
| `Filling.integralOffPlaces` | `:81` def | S | 他：EnergyEstimate；同 1 | 既定 |
| `Filling.integralOffPlaces_spec` | `:90` thm | S | 他：EnergyEstimate | 既定 |
| `Filling.ratToInf_weylElem_mul` | `:147` thm | S | 他：EnergyEstimate | `MainTerm/SiegelStep`（`prod_bandLimit_eq_gram` だけが使う） |
| 残りの補題 2 個 | | S・一般 | 同 | 既定 |
| 残りの補題 1 個（`ratToInf_weylElem`） | | S | 同 | `MainTerm/SiegelStep` |

**`MainTerm/GlobalToLocal`**　既定の案：二つに分ける。`:45–337` は `MainTerm/BigCell`（開いた元の上の項は大胞に入る）、`:441–874` は `MainTerm/Localization`（剰余類和 ＝ クルースターマン和 × 軌道積分）。

| 宣言 | 場所 | D／S | 使い手 | 案 |
|---|---|---|---|---|
| `Filling.translateByClassReps_mem_floorGroup` | `:54` thm | S | 他：SiegelTopBound；同 1 | BigCell |
| `Filling.orbitPoint_top_translateByClassReps_inv` | `:62` thm | S | 他：SiegelTopBound | BigCell |
| `Filling.mul_star_dotProduct_eq_last_frameProducts` | `:92` thm | S | 他：SiegelTopBound；同 1 | BigCell |
| `Filling.isIntegralOff_weylElem_mul` | `:225` thm | S | 他：SiegelTopBound | BigCell |
| `Filling.NamesLink` | `:238` inductive | S | 他：EnergyEstimate；同 8 | BigCell |
| `Filling.NamesLink.{mem_floorGroup, frameProducts_top_top, sq_lt_norm_sq, reduction_eq, link_eq, mem_entrySet, isIntegralOff}` | `:245–257` thm（7 つ。欄の写し） | S | 他：EnergyEstimate | BigCell |
| `Filling.exists_amplitudeSum_eq_sum_cosetAmplitude` | `:337` thm | S | 他：EnergyEstimate | BigCell |
| `Filling.vectorOfLastEntry_evalPlaces` | `:441` thm | S | 他：SiegelTopBound | Localization |
| `Floors.IntegralPlace.modulus_evalPlaces_rpow_half` | `:472` thm | 局所 | 他：EnergyEstimate、SiegelTopBound；同 1 | 移す：PM `LocalDensities/FinitePlaces/LastEntry/`（局所の事実） |
| `Filling.IsFillingData.modulus_levelUnit` | `:494` thm | S | 他：FiniteSieveSystem；同 1 | Localization（代案：PM `FillingLevelData`） |
| `Filling.IsFillingData.unipotentOrder_mul_unipotentMass_eq_one` | `:507` thm | S | 他：SiegelTopBound | Localization（代案：同） |
| `Filling.IsFillingData.card_reducedImage_mul_measure_congruenceSubgroup_eq` | `:530` thm | S | 他：SiegelTopBound | Localization（代案：同） |
| `Filling.hasSum_besselOrbitalIntegral_cosetAmplitude` | `:581` thm | S | 同 1 | Localization |
| `Filling.IsFillingData.integralOffCosetRepresentative` | `:680` def | S | 同 2 | Localization |
| `Filling.IsFillingData.cosetAmplitude_eq_kloostermanSum_smul` | `:798` thm | S | 同 1 | Localization |
| `Filling.IsFillingData.scaledOrbitalIntegral_smul_eq_cosetAmplitude` | `:874` thm | S | 他：SiegelTopBound | Localization |
| 残りの補題 11 個 | | S・一般 | 同 | BigCell |
| 残りの補題 5 個 | | S | 同 | Localization |

**`MainTerm/KloostermanSum`**　既定の案：移す：PM `LocalDensities/FinitePlaces/LastEntry/KloostermanSum`（仮）。局所で、PM の `LocalDensities/FinitePlaces/BesselVector` だけを使う。全 13 宣言が既定どおり。
- 定義（3）：`Floors.PlaceData.UnipotentCosets`（`:80`）、`Floors.PlaceData.kloostermanSum`（`:87`）、`Floors.PlaceData.unipotentCoset`（`:114`）。
- 外のファイル（GlobalToLocal）から使われる定理：`Floors.PlaceData.inv_mul_out_mem`（`:102`）、`unipotentCosets_eq_of_inv_mul_mem`（`:106`）、`Floors.IntegralPlace.extendedBesselChar_eq_of_inv_mul_mem`（`:142`）、`Floors.IntegralPlace.IsLargeLatticeData.besselOrbitalIntegral_besselVector_apply`（`:210`）。
- 残りの補題：6 個。一般の `integral_comp_quotientMk`（`:42`）と `inv_mul_out_coe_mem`（`:69`）を含む。

**`MainTerm/SiegelTopBound`**　既定の案：`MainTerm/SiegelStep`（ジーゲルの一歩）

| 宣言 | 場所 | D／S | 使い手 | 案 |
|---|---|---|---|---|
| `Filling.adelicFrequency` | `:88` def | S | 他：FiniteSieveSystem；同 15 | 移す：PM `Terms/Setting/FillingLevel/FillingLocalCharacter`（仮）。$T$ での周波数で、B8・B9・B10 が共有する。`charOnPlaces` の隣 |
| `Filling.localFrequency` | `:96` def | S | 同 6 | 同上 |
| `Filling.piNAt` | `:250` def | S | 他：EnergyEstimate、FiniteSieveSystem；同 4 | 同上（$T$ での $\pi_N$） |
| `Filling.piNAt_mul_star` | `:253` thm | S | 他：FiniteSieveSystem；同 3 | 同上 |
| `Filling.IsFillingData.scaledSiegelConst_eq_and_massRatio_le` | `:261` thm | S | 同 1 | 既定 |
| `Filling.IsFillingData.enorm_normDensity_le_mul_lintegral_normFiberMeasure` | `:439` thm | S | 同 1 | 既定 |
| `Filling.stepSumFiberPairing` | `:535` def | S | 同 2 | 既定 |
| `Filling.localMultiplier` | `:577` def | 一般 | 同 2 | 既定 |
| `Filling.IsFillingData.exists_step_sum_fiberPairing` | `:598` thm | S | 同 1 | 既定 |
| `Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing` | `:698` thm | S | 同 1 | 既定 |
| `Filling.IsFillingData.siegel_sum_le_lintegral_sphere` | `:803` thm | S | 同 1 | 既定 |
| `Filling.IsFillingData.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity` | `:910` thm | S | 他：EnergyEstimate | 既定 |
| 残りの補題 7 個（`:102–149` の周波数の補題） | | S | 同 | `adelicFrequency` と一緒に移す |
| 残りの補題 12 個 | | S・一般 | 同 | 既定 |

**`MainTerm/FixedLines`**　既定の案：`MainTerm/FiniteSieve/FixedLines`（ブロックごとの局所と、その積）

| 宣言 | 場所 | D／S | 使い手 | 案 |
|---|---|---|---|---|
| `Filling.fixedLineExponent` | `:165` def | 一般 | 同 2 | 既定 |
| `Filling.onePlaceVectorFixer` | `:259` def | S | 同 10 | 既定 |
| `Filling.IsFillingData.onePlaceVectorFixer_spec` | `:267` thm | S | 同 1 | 既定 |
| `Filling.placeFiber` | `:342` def | 一般 | 同 22 | 既定（一般の、素点のブロック分け。移すなら PM `Terms/Setting`。確かでない） |
| `Filling.evalFiber` | `:347` def | 一般 | 同 15 | 同上 |
| `Filling.evalFiber_apply` | `:357` thm | 一般 | —（データの上では無い。`eq_iff_evalFiber_eq` の `simp only` が使う rfl の補題） | 既定（残す） |
| `Filling.toFibers` | `:407` def | S | 同 13 | 既定 |
| `Filling.massIntegralPiFactor` | `:583` def | S | 同 2 | 既定 |
| `Filling.IsFillingData.massIntegral_pi_eq` | `:592` thm | S | 同 1 | 既定 |
| `Filling.IsFillingData.massIntegral_pi_mul_le` | `:658` thm | S | 同 1 | 既定 |
| `Filling.selectedPlaceIndex?` | `:694` def | S | 同 3 | 既定 |
| `Filling.conjugatePlaceBlock?` | `:715` def | S | 同 5 | 既定 |
| `Filling.vectorFixerOnPlaces` | `:742` def | S | 他：EnergyEstimate、FiniteSieveSystem；同 1 | 既定 |
| `Filling.IsFillingData.vectorFixerOnPlaces_spec` | `:751` thm | S | 他：EnergyEstimate、FiniteSieveSystem | 既定 |
| 残りの補題 26 個 | | S・一般 | 同 | 既定 |

**`MainTerm/FiniteSieveSystem`**　既定の案：`MainTerm/FiniteSieve/SieveSystem`（$T$ の篩の系）

| 宣言 | 場所 | D／S | 使い手 | 案 |
|---|---|---|---|---|
| `Filling.IsFillingData.massIntegral_full_le` | `:81` thm | S | 同 1 | 既定 |
| `Filling.IsFillingData.norm_floorForm_div_le_vectorFixerOnPlaces` | `:229` thm | S | 同 1 | 既定 |
| `Filling.IsFillingData.sieveSystem_vectorFixerOnPlaces` | `:291` thm | S | 他：EnergyEstimate | 既定 |
| 残りの補題 6 個 | | S | 同 | 既定 |

**`LocalDensities/FinitePlaces/FiberMeasures`**　既定の案：移す：PM `LocalDensities/FinitePlaces/LastEntry/FiberMeasures`（仮）。局所で、名前空間 `New.Floors` は PM と同じ。全 19 宣言が既定どおり。
- 定義（4）：`Floors.Place.normFiberMeasure`（`:81`）、`Floors.lastEntrySphereIndex`（`:90`）、`Floors.lastVectorQuadric`（`:136`）、`Floors.middleBasisMatrix`（`:166`）。
- ほかのファイルから使われる定理：`Floors.Place.IsDisintegration.continuous_integral`（`:47`）、`Floors.continuous_lastEntrySphereIndex`（`:98`）、`Floors.isClosedEmbedding_vectorOfLastEntry`（`:143`）、`Floors.IntegralPlace.isDisintegration_normFiberMeasure`（`:231`）、`Floors.IntegralPlace.ae_vectorOfLastEntry_mem_lastVectorQuadric`（`:291`）、`Floors.HyperbolicBasis.integral_floorQuadricMeasure_top`（`:467`、このファイルの主定理）。
- 残りの補題：9 個。

**`LocalDensities/FinitePlaces/TopCorrelation`**　既定の案：移す：PM `LocalDensities/FinitePlaces/LastEntry/ScaledOrbitalIntegrals`（仮）。
- 消す：`Floors.exists_unit_forall_apply_eq_of_inv_smul_sub_mem`（`:106`。使い手なし）。
- 残りの 32 宣言は既定どおり。
- 定義（4）：`Floors.stepFunctionExtension`（`:125`）、`Floors.PlaceData.scaledOrbitalIntegral`（`:273`。GlobalToLocal、SiegelTopBound、TopFloor が使う）、`Floors.PlaceData.unfoldedPairing`（`:328`）、`Floors.IntegralPlace.IsLargeLatticeData.scaledOrbitalSupport`（`:456`）。
- ほかのファイルから使われる定理：`Floors.sum_sum_mul_integral_nonneg`（`:60`）、`lintegral_ofReal_re_sum_sum_mul`（`:69`）、`eventually_forall_apply_add_smul_eq`（`:87`）、`stepFunctionExtension_spec`（`:130`）、`besselOrbitalIntegral_congr`（`:226`）、`PlaceData.besselVector_mul_left`（`:287`）、`IsLargeLatticeData.eventually_scaledOrbitalIntegral_mul_eq_self`（`:403`）、`scaledOrbitalSupport_spec`（`:461`）、`integrable_inner_scaledOrbitalIntegral`（`:607`）、`floorForm_top_eq_integral`（`:724`）。
- 主な定理：`IsLargeLatticeData.inner_scaledOrbitalIntegral`（`:495`）。
- 残りの補題：17 個。

**`LocalDensities/FinitePlaces/TopFloor`**　既定の案：移す：PM `LocalDensities/FinitePlaces/LastEntry/LastEntryDensity`（仮）。全 38 宣言が既定どおり。
- 定義（7）：`Floors.PlaceData.fiberPairing`（`:63`）、`PlaceData.headSumNormSq`（`:139`）、`IsLargeLatticeData.fiberPairingSupport`（`:335`）、`orbitPointSection`（`:372`）、`FiberPairingStepScale`（`:453`）、`fiberPairingMultipliers`（`:460`）、`fiberPairingStep`（`:496`）、`Floors.PlaceData.lastEntryDensity`（`:610`。EnergyEstimate、FiniteSieveSystem、SiegelTopBound が使う）。
- ほかのファイルから使われる定理：`conj_fiberPairing`（`:115`）、`headSumNormSq_eq_sum`（`:145`）、`orbitPoint_mem_lastVectorQuadric`（`:170`）、`two_le_card`（`:184`）、`sum_headSumNormSq_le_fiberPairing`（`:255`）、`fiberPairingMultipliers_mem_nhds`（`:467`）、`fiberPairingStepScale_of_mem`（`:480`）、`fiberPairingStep_spec`（`:501`）、`integral_lastEntryDensity`（`:625`）、`continuous_lastEntryDensity`（`:682`）、`sum_lastEntryDensity_nonneg`（`:784`）、`sum_lastEntryDensity_nonneg_and_eq_inv_mul_lintegral`（`:801`）。
- 主な定理：`floorForm_top_eq_integral_floorQuadric`（`:546`）。
- 残りの補題：17 個。

**PM から Spanning へ移すもの**：主題の上では無い。PM にある Spanning 専用の宣言（3.2 節の 27）は、どれも定義の隣にある API か、PM の主題（残りの項、局所）の出口である。例外は正型性の二補題で、これは上のとおり PM `Abstract/PositiveType` に集める（Spanning へは動かさない）。

## 6. ゴールのファイルとサブディレクトリの案

**読み方：3〜5 節の依存の数と主張から作った案。Lean では試していない。**

### 6.1 形

```
New/Spanning/
TheoremB.lean          出口：exists_le_finrank_iSup_map_goodPoincare（今の EnoughForms）
FewTranslates.lean     一般の定理：IsSpread、二次モーメント→一つの平行移動、貪欲法、制限の損
OneTranslate.lean      D から確かめる：目標の次元、D の二次モーメント、isSpread_goodPoincare
SecondMoment.lean      S の上の出口：sum_secondMoment_le（と分母の形）、HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le
SecondMoment/
  HilbertSchmidt.lean    ‖P_s‖² ＝ s での二次モーメント、‖P*P‖² ≤ 2D_X
  FixerBounds.lean       fixer の上：スカラー剰余類、全素点の fixer、開いた元
  ClosedElements.lean    開いていない元の割合（一つの w で、正型性と有限体の指標和）
MainTerm.lean          主項の出口：linkSecondMoment_isOpenElement_le、sum_norm_sum_cosetAmplitude_sq_le
MainTerm/
  BigCell.lean           項 → 頭 w_p と σ の剰余類和（CosetAmplitude ＋ GlobalToLocal:45–337 ＋ EnergyEstimate:61–114）
  Localization.lean      剰余類和 ＝ クルースターマン和 × 無限素点の軌道積分（GlobalToLocal:441–874）
  SiegelStep.lean        ジーゲルの一歩（SiegelTopBound の大半 ＋ EnergyEstimate:167, 396–501 ＋ ratToInf_weylElem）
  GlobalSieve.lean       片側ポアソン和と篩（大域）
  FiniteSieve/
    FixedLines.lean      固定した直線：ブロックごとの利得 b^{6k} と、その積
    SieveSystem.lean     T の篩の系（今の FiniteSieveSystem）
  Constants.lean         定数の比較（EnergyEstimate:128–386 から normalizingConst を除いたもの）
```

一番上の五つのファイルを読めば、次のことが分かる。
- 定理 B は、一般の定理 `FewTranslates` と、その仮定を D で確かめる `OneTranslate` から出る。
- `OneTranslate` の入力は、$S$ の上の二次モーメント（`SecondMoment`）と、PM のほぼ等長である。
- 二次モーメントの入力は、主項（`MainTerm`）と、PM の残りの項である。

### 6.2 依存の向き

- `TheoremB` → `FewTranslates`、`OneTranslate`（と AutomorphicForm の余次元）。
- `OneTranslate` → `FewTranslates`、`SecondMoment`（と PM の `NearIsometry`）。
- `SecondMoment` → `SecondMoment/*`、`MainTerm`。`SecondMoment/FixerBounds` → `MainTerm`。
- `MainTerm` → `MainTerm/*`。
- `MainTerm/` の中：
- `Localization` → `BigCell`。
- `SiegelStep` → `BigCell`、`Localization`。
- `FiniteSieve/SieveSystem` → `FiniteSieve/FixedLines`、`GlobalSieve`、`Localization`（`modulus_levelUnit`）。
- `Constants` → `SiegelStep`、`GlobalSieve`。
- サブディレクトリの間は SecondMoment → MainTerm の一方向だけ。MainTerm は SecondMoment を読まない。

### 6.3 外へ移すもの

| 今 | 移し先 | 行 |
|---|---|---:|
| `MainTerm/Frequencies` ＋ `absNorm_denominator_le` | `New/NumberTheory/Fields/FrequencySums`（仮） | 約 330 |
| `LocalDensities/FinitePlaces/{FiberMeasures, TopCorrelation, TopFloor}` ＋ `MainTerm/KloostermanSum` ＋ `modulus_evalPlaces_rpow_half` | PM `LocalDensities/FinitePlaces/LastEntry/`（仮） | 約 2,440 |
| `Abstract/PositiveType` ＋ PM の `le_apply_one_of_inner_eq`・`sum_subgroup_filter` | PM `Abstract/PositiveType`（新しいファイル） | 約 240 |
| `Data.finrank_principalForm_spaceW` | `New/AutomorphicForm`（次元の式） | 約 30 |
| `adelicFrequency`・`localFrequency`・`piNAt` とその補題（`SiegelTopBound:88–149, 250–253`） | PM `Terms/Setting/FillingLevel/FillingLocalCharacter`（仮） | 約 70 |

### 6.4 分けるファイル・まとめるファイル

**分ける**
- `GlobalToLocal`（2 つへ）。
- `EnergyEstimate`（4 か所へ：BigCell、SiegelStep、Constants、出口）。
- `AmplitudeSecondMomentBounds`（3 か所へ：FixerBounds、ClosedElements、出口）。
- `SiegelTopBound`（共有の設定を外す）。

**まとめる**
- `CosetAmplitude` を BigCell に入れる。
- `HilbertSchmidtBounds` の出口を `SecondMoment.lean` に移す。

### 6.5 確かでない所

- PM へ移すもの（B11、`KloostermanSum`、`PositiveType`、周波数）は、並行して進んでいる PM の調査の配置と合わせる必要がある。
- `FewTranslates` は数学としては一般なので、PM `Abstract` へ移す案もある。ここでは「定理 B の核心の議論を、Spanning の一番上で読めるように」残す案にした。

## 7. D への依存

**読み方：`data_dependence.py`（`--spec study/tools/data-dependence-spanning.json`）と、`cluster_tiers.py` の機械の集計。**

### 7.1 数

- 宣言は 387（定理 317）。証明の段はア 377、ウ 3、エ 1、オ 6。
- **D を取るのは 10 だけ**（B0 の 4、B3 の 6）。
- 主張の段 → 証明の段は、ウ→オ 2、エ→オ 4 などで、証明が主張より多くの条件を使う。オになる理由は、`Data.filling` が admissible であること（`instIsAdmissibleEFilling`）の閉包に、レベルの素数などの条件が入るから。
- 大きさの比較（`HasLogBound`）を直接使う場所は 6 か所：`EnoughForms:35`（$2\le b^2$）、`:95`（$\varepsilon<1/16$）、`:104`（$b^{-8}\cdot5\log(1+2b^2)\le2/b^2$）、`SpanningTheorem:152`（$9b^{-4}\le(8b^2)^{-1}$）、`:41`・`:71`（レベル）。
- 残りの 377 は「ア」だが、中身は三種類ある（`decl_placement_rows.py` の分け方）。
- $S$ を取るもの 193（B4、B6〜B10）。
- 局所 `Floors.PlaceData` を取るもの 84（B11、Kloosterman）。
- 主張が一般のもの 100（B1、B2、B5、その他の補題）。

### 7.2 「一般の定理＋D から仮定を確かめる補題」の形

この形は、すでにほぼできている。

| 一般の定理 | 確かめる所 |
|---|---|
| `IsSpread.exists_few_le_finrank_iSup_range`、`finrank_biSup_range_le`（D を取らない） | `TheoremB`（ε と余次元を入れる） |
| `isSpread_of_second_moment`（D を取らない） | `isSpread_goodPoincare`。ユニタリ、中心的な射影、ほぼ等長（PM）、二次モーメント |
| $S$ の上の定理（`sum_secondMoment_le` など。仮定は型クラス `S.IsAdmissible` の欄） | PM の `instIsAdmissibleEFilling`（D の大きさから欄を確かめる） |
| `card_mul_sum_det_eq_zero_le`（一般） | `sum_leadingMinor_eq_zero_le`（$S$ の上） |
| PM の `SieveSystem` の公理と、`sieve`（$S$ の上） | `sieveSystem_vectorFixerOnPlaces`（有限素点）、PM の `RealBandLimits`（実素点） |

### 7.3 まだ分けられそうな所

1. **定理 B の一般形。** 仮定を $\varepsilon$ と余次元の比 $c$ にして、「`IsSpread B (3/2 ε)` と $\mathrm{codim}\,U\le c\dim V$ なら、丸めない数で $\exists t$」という一般の定理を `FewTranslates` に置く。`TheoremB` は $\varepsilon$ と $c$ を入れるだけになる。
2. **型クラス `S.IsAdmissible` の欄の数。** 指数（$b^{6k}$、$b^{11kf}$、$b\ge1000$ など）は欄で固定されている。$S$ の上の定理を、欄でなく引数の数で述べれば、丸めの場所が主張に出る（8 節の 2）。どの欄を Spanning が使うかは数えていない。
3. **`targetDim_le_card_mul_besselDegree_mul_mass`。** 次元の式（AutomorphicForm）と、形式次数の積 ＝ `besselDegree`（PM）の二つに分けられる。

## 8. 気づいた点（整理の候補）

**読み方：証明の本文（1・2 節の範囲）と、依存の集計。**

### 8.1 上位 5

**1 位 出口の丸めと、2 倍の往復（7.3.1）。**
- 定理 B は $(1-4/b^2)$ と $5\log(1+2b^2)$ という丸めた数で渡している。主不等式で一度だけ丸める決まりに反する。
- 丸める前の量：
- 不足 $16\varepsilon+\#t\cdot\mathrm{codim}/d_T$。
- 個数 $\tfrac52(1+\log\frac1{16\varepsilon})d_T$。
- $\varepsilon$ は二つの誤差 $5b^{-4}$、$6b^{-4}$ の上界として選んだ数。今の $\varepsilon=(8b^2)^{-1}$ は $b^{-4}$ の大きさの誤差を $b^{-2}$ に膨らませている。$\varepsilon=6b^{-4}$ で足りる見込みで、そうすれば不足は $96b^{-4}$ の大きさになる（推測。主不等式の側の条件 $4/b^2\le1/2$ などは見ていない）。
- 制限の損は、$f/(N-1)$ を $b^{-8}$ に、$b^{-8}\cdot5\log(1+2b^2)$ を $2/b^2$ に丸めている。
- **2 倍の往復**：定理 B の中には $\#t\dim V\le\ldots$ があるのに、$\#t\dim V_{\rm ram}$ に弱めて渡す。主不等式は `finrank_sourceForm_le_two_mul` で 2 倍して戻す。$\#t\dim V$ のまま渡せば、2 倍は不要になる。
- 案：定理 B を「名前の付いた誤差（$\varepsilon$、余次元）から結論の数を出す」形にし、丸めは主不等式で行う。

**2 位 二次モーメントと主項の丸め。**
- `sum_secondMoment_le`：$\frac{1+4u}{1-u}\to1+6u$。丸める前の形は private（`sum_secondMoment_le_div`）にある。
- `secondMoment_fixer_isOpenElement_le`：$(1+u)^2\to1+4u$、$b^{-15}\le u/2$。
- `sum_not_isOpenElement_le`：$3n/b^{10}\to b^{-4}$。
- `sum_leadingMinor_eq_zero_le`：$p_0^l\sqrt{p_0^r}\le b^{6k}$（`levelPrime_pow_mul_sqrt_le`）。
- `eight_mul_M_pow_mul_identitySecondMoment_le`：$8M^f\le b^{5kf}$。
- `sieve_constant_le`：$(1+b^{-6})((1+b^{-9})^2(1+b^{-6})+b^{-10})+b^{2403n^9f}\cdot\ldots\le1+b^{-4}$。
- `sq_sum_globalWeight_le`：$b^{400n^9f}$。
- `hilbertSchmidtNorm_adjoint_comp_sq_le`：$\|P^*P\|^2\le2D_X$。中身は $(1+1/3)^2<2$ で、$\|P^*P-1\|^2\le b^{-12}D_X$ からは $(1+b^{-6})^2D_X$ が出る。
- 固定群の利得 $b^{6k}$ と、それに合わせた割合 $b^{-6k}$ は、局所の量（$p_0$ の冪）を共通の $b^{6k}$ に丸めた数。
- 型の中の直書きの数：`PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) … (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)`（`EnergyEstimate:501` ほか、B8・B9 の全部）。意味を書く必要がある（7.5）。

**3 位 置き場所（7.6・方針 3）。**
- 有限素点の局所入力（B11、Kloosterman）が Spanning にあり、実素点の分は PM にある。
- 一般の数論（`Frequencies`）が Spanning にある。
- 正型性の補題が二か所に割れている。
- `finrank_principalForm_spaceW` は AutomorphicForm の主題。
- 共有の設定（`adelicFrequency`、`piNAt`）が `SiegelTopBound` にあり、`FiniteSieveSystem` がそこを読む。

**4 位 ファイルの切り直しと、消すもの。**
- ファイルの切り直しは 6.4 節のとおり。
- 消す宣言（使い手なし。属性で使われるものは除いた）は 6 つ：
- `Data.bestGoodTranslateSubset`・`_spec`（`EnoughForms:44, 50`）
- `Floors.exists_unit_forall_apply_eq_of_inv_smul_sub_mem`（`TopCorrelation:106`）
- `Filling.eventually_mem_integralOff`（`CosetAmplitude:60`）
- `Filling.boundsDecay_prod`（`GlobalSieve:837`）
- `Filling.le_one_add_six_mul_of_le_add`（`AmplitudeSecondMomentBounds:388`）
- 使わない import は 50 行（`import-use-unused.tsv`）。そのうち Spanning の中の 12 行は、`FixedLines`・`FiniteSieveSystem`・`GlobalToLocal`・`SiegelTopBound` が読む `CosetAmplitude`・`Frequencies`・`GlobalSieve`・`KloostermanSum`。どのファイルも、推移的な import を平らに書き並べている。

**5 位 名前と文字（7.5）。**

| 名前 | 主張の中身 | 案 |
|---|---|---|
| `EnoughForms`（ファイル） | 定理 B | `TheoremB` |
| `SpanningTheorem`（ファイル） | 目標の次元と、一つの平行移動 | `OneTranslate` |
| `EnergyEstimate`（ファイル） | リンクの二次モーメントの主項の評価。「energy」は主張に無い | `MainTerm` |
| `TopFloor`、`TopCorrelation`（ファイル） | 最後の成分の密度、スケールした軌道積分 | `LastEntryDensity`、`ScaledOrbitalIntegrals` |
| `NamesLink` | 役割の名前（「リンクを名指す」）。中身は、$\sigma$ が床の群に入り、最後のフレーム積が $t$、$\|t\|^2>N^2$、リンク ＝ $\mathrm{link}(w\sigma)$、簡約が $s$、など | 主張に合う名前（要検討） |
| `sieve`（定理） | 方法の名前。主張は $\mathrm{Re}\sum\ldots\le\ldots$ | 例：`re_sum_bandLimit_mul_lastEntryDensity_le` |
| `goodPoincare`（PM） | $\#\bar G\,e_0\rho(s)\Pi$。「good」は像が良い形式に入ること | 名前は PM の側で判断 |
| `Filling`・`IsFillingData`（PM） | 「充填の定理」に由来する名前 | PM の側で判断 |
| `Exchange.weightsOfRegularParameter_spec` | 名前空間 `Exchange` だが、YoungDiagram にある | 名前空間を直す |

文字の重なり：
- $D$：データと、ベクトルの組（`D : ∀ w, S.FrameVector w`、`EnergyEstimate:589, 659`）。
- $t$：平行移動の集合、最後の成分 $t\in E^\times$、階数 `D.t`。
- $P$：Parameters、`IntegralPlace` のインスタンス、ポアンカレ写像。
- $T$：素点の集合（MainTerm）と、目標の空間（`FewTranslates`）。
- $n$：`𝔰.n` と `n : ι → latticeStabilizer`。
- $M$：レベルと、二次モーメント（報告の $M_2$）。

### 8.2 そのほか

- **存在に隠れた量**。どれも値は要らず、7.3 の上では問題ない。
- 定理 B の $\exists t$ と、`IsSpread` の $\exists s$（出口そのもの）。
- `sum_secondMoment_le_div` の `Finite.exists_max`（証明の中の最大値の選択）。
- `exists_isFillingData`（PM。$T$ での局所の座標の存在）。
- `exists_amplitudeSum_eq_sum_cosetAmplitude` を `choose` すること。
- **docstring と主張の食い違い**：`norm_floorForm_div_le_vectorFixerOnPlaces`、`sieveSystem_vectorFixerOnPlaces` の docstring は「There is a subgroup Z」と書くが、主張は名前の付いた `vectorFixerOnPlaces` を `let` で使っている（データが名指しされていて、よい形。docstring を直す）。
- **INDEX とファイルの食い違い**：`SpanningTheorem` と `GlobalSieve` の文献は `INDEX.md` にだけあり、ファイルの冒頭に無い。
- **報告の古い数**：`SIMPLIFY_B_REPORT.md` の「調べ 1」は二次モーメントの係数を $1+9b^{-4}$ と書くが、今の Lean は $1+6b^{-4}$（T2 で変わった）。

## 確かでない所

- **PM へ移す案**（B11、`KloostermanSum`、`PositiveType`、`adelicFrequency`・`piNAt`）は、PM の調査が並行して進んでいるので、PM の配置の案と合わせる必要がある。PM の `LocalDensities/FinitePlaces` に、新しいサブディレクトリ `LastEntry/` を作るかは仮。
- **`FewTranslates` の置き場所**：Spanning の一番上に残すか、PM の `Abstract` へ移すかは判断が要る。
- **`placeFiber`・`evalFiber`・`toFibers`（`FixedLines`）と `extendToAdeles` 系（`GlobalSieve`）** は、主張が一般のアデールの事実である。もっと基礎へ移せるかは見ていない。
- **丸めを外したときの影響**：$\varepsilon=6b^{-4}$ で足りるという見込みは推測で、主不等式の側（$4/b^2\le1/2$、補う費用）の直しは確かめていない。
- **ファイルの分け方の行数**（6 節）は目安で、分けた後の import と、private の宣言の扱いは試していない。
- **使わない import の表**は宣言の依存から数えたもので、記法・instance だけを使う import は見えない。
- **主項の下（M1〜M5）と B11** は、主張（docstring）と注釈だけを読んだ。証明の中で隠れた丸めや存在があるかは確かめていない。
- **`IsAdmissible` の欄**のうち、どれを Spanning が使うかは数えていない（7.3 の 2）。
