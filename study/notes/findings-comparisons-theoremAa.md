# 大きさの比べの下調べ：定理 A(a) の道筋

## 結論（25 行以内）
読み方：機械の集計と、証明を読んだ結果。
- 出口 `New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top` の閉包（`New` の中、1069 宣言）で、比べの補題を直接使う宣言は **24 個、比べの場所は 27 か所**です。どれも依存のデータから機械で出し、証明を読んで確かめました。
- **主な鎖には、比べが一つもありません。** `weylNormSq_compositeLift_le`、`weylNormSq_restrictedChain_le`、`normSqAt_projectedPoincare_le`、出口そのものが、これに当たります。比べは葉の方、YoungDiagram・NumberTheory・AutomorphicForm の小さな補題にあります。
- 出口の主張は、すでにほぼ丸めない形です。誤差の和は `rowSizeSlack + chainCombinationLogError + restrictionLogError + stirlingLevelExcess + log classFactor + B` です。丸め（`≤ errorUnit`、`≤ exp (x^99)`）は、閉包の外の系の宣言でだけ起きています。系は `compositeLiftLogError_le_errorUnit`、`projectedPoincareClassFactor_le_exp`、`shortSpanningThreshold_le_exp_errorUnit` の三つです。
- 27 か所の内訳：
  - (イ) 本当に要る比べ：16（うち 1 か所は仮定なしで出る）
  - (ア) 丸め：9（うち 6 か所は大きさの表を作るためだけの比べ、3 か所はこの道では使わない側）
  - (ウ) 出口の定義に合わせる比べ：2
  - (エ) 判断できない：0
- (イ) で残る仮定は、まとめると **9 個の関係**です。
  - 周期：$\Omega \le M$
  - 重さ：$\Delta/2 \le \kappa(\tau)$、$\kappa(\tau) \le a$、$x \le x_1$
  - 素数の和の台：$1 \le x_1$、$\lceil x_1\rceil \le a$
  - 階数：$500(4n_m)^3+t+2 \le \Delta$、$500r^3 \le \Delta/2$
  - レベル：$(2\#n)^2 < p_i$、$p_i \ne N$
- 主題ごとに四つか五つの小さな束（周期・重さ・素数の和の台・階数・レベル）に収まります。どの束も 1〜5 行です。
- 比べの多くは遠回りをしています。
  - $p_i \ne N$ を示すのに、大きさの表を 6 段たどっています（$\log N$ の窓、`logLevelTarget` の窓、$k$ の指数など）。
  - $\Delta \le w_{l+1}(\tau)$（`gap_le_liftWeight_succ`）は、`liftWeight_eq` から仮定なしで出ます。
- (ウ) の 2 か所は、`rowSizeSlack` の定義を変えれば消えます。いまの定義は $(\Delta/2)^2$ と $\log(2a+1)$ を使っています。これを出どころの $m\Delta+\Delta/2$ と、行の長さの上界 $a + (b + a/x_1) + m\Delta + \Delta/2$ に戻します。その時に要る比べは、定義から出る算術だけです。
- 定理 A(b) の閉包には、比べを直接使う宣言が 38 個あります。そのうち A(a) に無いものは 23 個、38 か所です。こちらは式を読んだだけの粗い分類です（最後の節に書きました）。

## 比べの場所の一覧（定理 A(a)）
読み方：両辺は、証明の文面と、道具が拾った式から取りました。分類と残る仮定は、証明を読んで決めました。S 列は式を見ての推測で、実験はしていません。

| # | 宣言（モジュール:行） | 両辺 | 何のため | 分類 | 残る仮定の案 | S（推測） |
|---|---|---|---|---|---|---|
| 1 | `sum_rowSizeSum_le`（YoungDiagram.RowSize:161） | $1 \le M/\Omega$ | 箱の費用 `rowSizeBoxCost` $\ge 0$ | イ | $\Omega \le M$ | S1,S2 |
| 2 | `jetSize_le_add`（…FieldSizes.JetSizeBound:40） | $1 \le M/\Omega$ | $l\log(M/\Omega)$ が $l$ について増える | イ | $\Omega \le M$ | S1,S2 |
| 3 | `jetSize_rowMainLength_zero_le`（RowSize:142） | $\kappa(\tau) \le a$ | `jetSize_mem_Icc` を通して $s_\infty(\kappa)\ge 0$ を出す（遠回り） | イ | $\Omega \le M$ で足りる | S1,S2 |
| 4 | `jetSize_mem_Icc`（…ArithmeticScaleBounds:106） | $a \le b^2$ | 上界 $\log y! \le 2y\log b$。この道では使わない | ア | なし | S3,S4 |
| 5 | `log_M_div_bigOmega_mem_Icc`（同:94） | $M/\Omega \le b^{23}$ | $\log(M/\Omega)$ の上界。この道では使わない | ア | なし | S1–S4 |
| 6 | `rowMainLength_add_halfGap_sq_le`（RowSize:86） | $b + a/x_1 + (\Delta/2)^2 \le a$ | 行の長さ $\le 2a$。箱の費用 $\log(2a+1)$ に合わせる | ウ | なし（行の長さの上界を式のまま運ぶ） | S3,S4 |
| 7 | `diagramWeight_le_rowMainLength_add_halfGap_sq`（RowSize:73） | $m\Delta+\Delta/2 \le (\Delta/2)^2$ | はみ出しを $(\Delta/2)^2$ に丸める（`rowSizeSlack` に合わせる） | ウ | なし | S1,S2 |
| 8 | `gap_le_liftWeight_succ`（YoungDiagram.GridCentres:40） | $\Delta \le w_{l+1}(\tau)$ | 母数の単射 | イ（仮定なしで出る） | なし：$w_{l+1}=\kappa+(l+1)\Delta+\Delta/2$ | 不要 |
| 9 | `halfGap_le_targetParameter_add_liftWeight`（GridCentres:58） | $\Delta \le w_j(\tau)$ | 目標の母数が、中心より $\Delta/2$ 上にある | イ | $\Delta/2 \le \kappa(\tau)$ | S3,S4 |
| 10 | `three_mul_halfGap_le_abs_targetParameter_add_liftWeight`（GridCentres:268） | $2\Delta \le w_{o+l+1}(\tau)$ | 中心から $3\Delta/2$ 離れる | イ | $\Delta/2 \le \kappa(\tau)$ | S3,S4 |
| 11 | `two_mul_gap_le_abs_gridParam_sub`（YoungDiagram.Parameters:107） | $2\Delta \le w_{l+1}(\tau)$ | 符号の違う母数が $2\Delta$ 離れる | イ | $\Delta/2 \le \kappa(\tau)$ | S3,S4 |
| 12 | `mul_card_gridIndex_add_pow_three_le`（Parameters:197） | $500(4n_m)^3+t+2 \le \Delta$ | ブロックの規則のための中心の離れ | イ | 階数の関係として、このまま | S1,S2（＋`r_mem`,`m_mem`） |
| 13 | `isCuspKernel_typeKernel_paramW`（AutomorphicForm.FormSpaces.PrincipalForms:80） | $500r^3 \le \Delta/2$ | 尖点核のギャップのしきい値 | イ | $500r^3 \le r^8$（$r\ge4$ と同値。階数） | `r_mem`,S1,S2 |
| 14 | `classAut_eq_bot_of_le_levelOf_chosenPlace`（AutomorphicForm.Levels.ChosenLevel:46） | $(8n_m)^2 < p_i$ | ミンコフスキー型：固定化群が自明 | イ | $(2\#n)^2 < p_i$ | S2–S4（＋`levelPrime_mem`） |
| 15 | $k$ の大きさのインスタンス（Setting.Magnitudes:516） | $m \le r/2$ | 14 に要る、$k$（と $n_m$）の指数の表 | ア（表） | 14 を仮定にすれば不要 | `m_mem`,`r_mem` |
| 16 | `gain_eq_zero`（NumberTheory.Size.PrimeLossBounds:197） | $\kappa(\sigma) \le a$ | $p \ge x_1$ で局所の項が消える | イ | $\kappa(\sigma)\le a$ | S1,S2 |
| 17 | `localPrimeSum_eq_zero`（PrimeLossBounds:187） | $1 \le x_1$ | $p \le p^e$ | イ | $1 \le x_1$ | S2,S3 |
| 18 | `primeSum_eq_sum_localPrimeSum`（NumberTheory.Size.PrimeSumBounds:72） | $\lceil x_1\rceil \le a$ | 和の台が $[1,a]$ に入る | イ | $\lceil x_1\rceil \le a$ | S4 |
| 19 | `two_mul_sum_gain_mul_log`（NumberTheory.Size.PrimeSumRemainder:401） | $\kappa(\tau) \le a$ | 18 を $y=\kappa(\tau)$ で使う | イ | $\kappa(\tau)\le a$ | S1,S2 |
| 20 | `weight_mem_Icc`（NumberTheory.Fields.LiftWeightsLevelsAndTwists:63） | $a/x_1 \le a/x$ | 重さの範囲 $[a/x_1, a/x]$ | イ | $x \le x_1$ | S3 |
| 21 | `levelPrime_mem_Ioo`（ArithmeticScaleBounds:77、左） | $b^2 < p_i$ | この道では使わない | ア（道の外） | なし | S1 |
| 22 | `levelPrime_mem_Ioo`（同、右） | $p_i < N$ | $N$ の上の素点は、選んだ素点でない（`not_isChosen_of_N_mem`） | イ | $p_i \ne N$ | S1,S2（＋`m_mem`、`log_N_mem`） |
| 23 | $N$ の下界のインスタンス（LiftWeightsLevelsAndTwists:262） | $101\log b \le \log N$ | 22 のための表 | ア（表） | 22 を仮定にすれば不要 | S1,S2 |
| 24 | `log_N_mem_Icc`（同:245） | $\sqrt{\log b} \le 6m\log b$ | 同上 | ア（表） | 同上 | S2 |
| 25–27 | `logLevelTarget_mem_Icc`（同:223,226,227） | $1 \le \kappa(\tau)$、$7 \le \log b$、$q_1d \le b$ | `Parameters.logLevelMin_mem_Icc` の仮定を埋める（22 のため） | ア（表）×3 | 同上 | S1,S2 |

### 数
読み方：機械の集計（宣言の数、場所の数）と、上の表の分類を数えたもの。
- 場所は 27 か所、宣言は 24 個です。比べの補題そのもの（`le_of_hasLogBound` など 3 個）は数えていません。
- 内訳：(イ) 16（うち 8 は仮定なしで出る）、(ア) 9（表 6、道の外 3）、(ウ) 2、(エ) 0。
- 尺度の条件 `scale_inequalities` を直接使う宣言は 31 個です。比べの使い手 24 個に、大きさのインスタンスが加わった数です。
- 比べの補題を通らない階数の小さな補題も、閉包の中でよく使われています（直接の使い手の数）。主張はすでに階数だけの式です。
  - `k_pos` 22
  - `k_add_t_add_one_le_halfGap` 14
  - `hundred_mul_m_le_k` 13
  - `k_le_r` 7、`r_add_six_le_t` 7
  - `ten_thousand_le_m` 4

### 根から比べまでの道（主なもの）
読み方：機械の集計（最短の道）。
- 1–7（行の大きさ）：出口 → `normSqAt_projectedPoincare_le` → `weylNormSq_compositeLift_le` → `weylNormSq_restrictedChain_le` → `sum_rowSizeSum_le` → …
- 16–19（素数の和）：同じ道の `weylNormSq_restrictedChain_le` から → `mainAmount_sub_add_two_mul_sum_gain` → `two_mul_sum_gain_mul_log` → …
- 8–11, 20（格子の母数）：出口の主張の `IsSeesawScale` → `lowerChain` → `isHCParam_paramY` → `hasGap_gridParam` → …
- 12：`lowerChainAtLevel` → … → `paramsCorrespond_grid_succ_right`
- 13：`IsSeesawScale` → `poincareAt` → `PrincipalForm` の有限次元のインスタンス
- 14, 15：`span_isShort_ramifiedSourceForm_eq_top` → `span_isShort_eq_top` → `classAut_levelX_zero_eq_bot` → …
- 21–27：`weylNormSq_compositeLift_le` → `expandedChainDatum_isWeakChainDatum_and_compositeLift_eq` → `gluedTensor_eq_sum_translates` → `M_mul_normQ_notMem_of_N_mem` → `not_isChosen_of_N_mem` → `levelPrime_mem_Ioo` → …

## 見本：比べを無くした形
読み方：主張の案です。コンパイルしていません。ファイルに残しました。
- **段階 1 の考え方。** D は、定義（`rowSizeSum` など）を通してまだ取ります。比べと尺度の条件は使いません。D を完全に外すのは、定義の引数を替える仕事と一緒になります。段階 2 の署名は見当だけ書きました。
- **`sum_rowSizeSum_le'`**
  - 仮定：`h_period : P.bigOmega D.towerExp ≤ D.M` の一つだけ。
  - 誤差 `rowSizeSlack'` を、丸めずに式のまま運びます：
    $m f\,(\log(L+1)+\log(M/\Omega))\,(b + a/x_1 + n_m(m\Delta+\Delta/2))$、ただし $L = a + (b + a/x_1) + m\Delta + \Delta/2$。
  - 主張の長さは、いまと同じ 1 行です。定義が二つ増えます（`rowLengthBound`、`rowSizeBoxCost'`）。
- **`two_mul_gap_le_abs_gridParam_sub'`**：束を二つ取ります。
  - 重さの束 `WeightGapRelation`：$\Delta/2 \le \kappa(\tau)$。1 行です。
  - 階数の束 `RankRelation`：$r+1=k+m$、$t=5r$、$\Delta=2r^8$、$3\le r$、格子の離れ。5 行です。
  - 主張の本体はいまと同じで、引数が 2 個増えます。
- **`classAut_eq_bot_of_le_levelOf_chosenPlace'`**
  - いまの `card n ≤ 4 n_m` と比べを、一つの仮定 `(2 * card n)^2 < p_i` に替えます。
  - 表の比べ 15 が消えます。$n_m$ も $b$ も主張から消えます。
- **`two_mul_sum_gain_mul_log'`**：束 `PrimeSumSupport`（$\kappa\le a$、$1\le x_1$、$\lceil x_1\rceil\le a$）を一つ取ります。
- **出口の案 `span_setOf_normSqAt_projectedPoincare_le_eq_top'`**
  - 仮定が 5 個増えます：周期 1 行と、四つの束（重さ・階数・素数の和の台・レベル `LevelRelation`：$p_i\ne N$、ミンコフスキー型）。
  - 結論は、`rowSizeSlack` を `rowSizeSlack'` に替えるだけです。
- **束の分け方。** 主題ごとに分け、大きな構造体は作りません。どの束も、使う定理が違います。
  - 重さ：格子の母数の 4 か所
  - 階数：格子と尖点核
  - 素数の和の台：利得
  - レベル：類の自己同型と、$N$ の素点
  - 周期：行の大きさ

## 出口の形
読み方：定義と、系の宣言の証明を読みました。
- **出口の誤差の項（出どころごと）。**
  - `rowSizeSlack`：はみ出しの箱です。いまは $(\Delta/2)^2$ と $\log(2a+1)$ で、丸めの名残が 2 か所あります。これが (ウ) で、上の `rowSizeSlack'` に替えれば消えます。
  - `chainCombinationLogError C`：$2(\log\#\text{類の組} + C + \sum_j(\text{jet の指数}_j - \text{行の大きさ}_j/2))$ です。$C$ は `expandedTranslationLogBound` $= \log(M^{3fmn_m^2}N^{fmn_m})$ です。
  - `restrictionLogError`：$6\ell\log\ell + f\,m\,(\Delta/2)\log N$ です。
  - `stirlingLevelExcess`：$\#\Phi_a\,(m(s_\infty(a)-s_{\mathrm{main}}) - a\log N)$ です。
  - $\log$ `projectedPoincareClassFactor`：$\log(\#\text{類}\cdot\#GL^4)$ です。
  - $B$：仮定は `shortSpanningThreshold` $= 4^f\,c^{6(kf+fa)} \le e^B$ です。
- **主不等式の側で要る比べ。** 閉包の外の系 12 宣言に、比べが 19 か所あります。どれも (ア) の丸めです。
  - `rowSizeSlack ≤ u/2`：$2a+1\le b^2$、`rowSizeSlack_le_errorUnit_div_two`
  - `branchingLogNormSqBound ≤ x^70`
  - `expandedTranslationLogBound ≤ x^60`
  - jet の指数と行の差 $\le x^{50}$
  - 類の数 $\le e^{x^{30}}$：`card_stdClasses_le_exp`、`card_stdClasses_le_exp_mul_log`
  - `log_chosenGroupOrder_le`
  - `projectedPoincareClassFactor ≤ e^{x^99}`
  - `shortSpanningThreshold ≤ e^u`
  - `abs_log_M_mul_rootDisc_le`：$1 \le M\,\mathrm{rd}_E/2\pi \le b^{23}$
  - `mul_jetSize_sub_mainPrimeSum_sub_le`：$m(1+\tfrac12\log a) \le a\log b$
  - 全部の和 $\le u/2$（`compositeLiftLogError_le_errorUnit`）
- **本当の打ち消し。** `stirlingLevelExcess` だけは中身があります。$N$ の窓（`log_N_mem_Icc_logLevelTarget`）で $m\,a(\bar w+G)$ が打ち消されます。これは D の $N$ の選び方そのものなので、主不等式の側で行うのが自然です。

## 気づいたこと
読み方：証明を読んだことからの推測を含みます。
- **`HasLogBound` を尺度の束だけで取る形にできそうか。** 型の上ではできそうです。
  - 主張の不等式は D によりません（docstring にそう書いてあります）。D は、既定の引数で `D.scale_inequalities` を grind に渡すためと、D の量（$m,r,k,f,N,\kappa,p_i$）のインスタンスのためだけにあります。
  - 前者は、尺度の束（$\log x,\log x_1,\log b$、S1–S5）にできます。後者には、`m_mem`、`r_mem`、`levelPrime_mem`、`log_N_mem`、`weight_eq` などが要ります。
  - ただし束にしても、どの条件を使ったかは隠れたままです。仕組みは、主不等式の当てはめのファイルの中だけで使うのがよいと思います。
- **派生の量は、比べの中でこう使われています。**
  - `errorUnit`：A(a) の閉包には一度も出てきません（直接の使い手 0）。系の宣言の中だけです。
  - `jetSize`：本物の量で、閉包の 13 宣言が使います。比べは、その大きさの表（`jetSize_mem_Icc`）に入っていますが、この道で要るのは $s_\infty\ge0$ だけです。
  - `halfGap`／`gap`：階数の量です（47 宣言）。比べは $\Delta$ と $\kappa$、$r$、$n_m$ の関係だけです。
  - `constantBound`：閉包の 41 宣言から届きます。$f$、$\Omega$ などのインスタンスの中です。主張に出るものはありません。
- **形の手本はすでにあります。** `Parameters.logLevelMin_mem_Icc` は、すでに「仮定の数から結論の数」の形です（$7\le L$、$2\le m$、$\kappa\in[1,e^L]$、$M\in[e^{20L},e^{22L}]$、$q_1d\le e^L$）。比べはその当てはめ（25–27）にだけあります。
- **束ねた補題が比べを引き込んでいます。** `jetSize_mem_Icc`、`levelPrime_mem_Ioo` は、上下の評価を一つの区間にまとめた補題です。片方しか使わない道にも、もう片方の比べ（4、5、21）を持ち込んでいます。分けるだけで、この道の (ア) が 3 か所消えます。
- **依頼文の名前について。** `normSqAt_goodProjTranslate_le` は、grh-snapshot にありません。`weylNormSq_restrictToY_le` は閉包に入っていて、比べはありません。

## 確かでない所
読み方：推測と、読んでいない所。
- **S 列はすべて推測です。** 式の両辺の指数を見て書きました。grind が実際に使う条件は確かめていません。
- **残る仮定の向きと十分さは、確かめていません。** 例：「$\Delta/2\le\kappa(\tau)$ で 9–11 が足りる」は、$w_j=\kappa+j\Delta+\Delta/2$ と、添字が 0 になりうることから出したもので、omega の場合分けまでは確かめていません。
- **「Ω ≤ M」の扱い。** `bigOmega_le_one` 自身が大きさのインスタンス（$|\Omega|\le e^0$）から出ています。D を外すと、これも仮定（または体の判別式の条件）になります。
- **`rowSizeSlack'` の案。** 行 0 の長さの上界（長い行＋短い行）が $L$ 以下で足りるかは、式だけで判断しました。
- **定理 A(b) は、式を見ただけの粗い分類です。** A(a) に無い 23 宣言、38 か所を、次のように見ました。
  - (ア) 約 16：`lowBoxes_le`、`lowColumns_le`、`one_add_logb_boxes_le`、`shiftedWeight_mem_Icc`（$\le x^{42}$）、`weight_add_x_pow_le_two_mul_b`、`x₁_pow_le_sqrt_b`、`expandedTranslationLogBound_le`、`isWeakChainDatum_of_exp`（$\le x^{60}$）など
  - (ウ) 約 10：`loss` に合わせるもの。`card_mul_transferExponent_add_sum_lowColumns_le`×4、`mul_sum_heckeScalingExponent_le_loss`、`mul_collisionSum_le_loss`、`diagramComparisonLoss_le_loss_div`×3、`gaugeLe_compositeLift_at_N`（$\sum r_j\le mfb$）
  - (イ) 約 9：`not_dvd_M_mul_N`（$x_1\le N$、$x_1\le p_i$）、`scaledLiftTransferCoeff_spec`（$\lceil\log\rceil\le t,k$）、`isLargeDegree_of_le_card`×2、`localSourceModule_spec`×3
  - (エ) 3：`gammaPrime_mul_lowColumns_le`、`three_mul_card_mul_inverse_powers_le`、`diagramWeightBounds_of_data`
  - 証明は読んでいません。
- **閉包の取り方。** 依存のデータ（`drop_shared_proofs` あり）の閉包を、`New` の中に限っています。grind の中で暗に使う補題は、データに出ない可能性があります。

### 作ったファイル（絶対パス）
- 主張の案（コンパイルしていない）：/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/cmpA/drafts_no_compare.lean
- 道具：
  - 比べ・尺度・インスタンスの直接の使い手を、閉包に限って出す：/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/cmpA/cmp_sites.py
  - 根からの最短の道と使い手：/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/cmpA/site_paths.py
  - `study/tools/data_dependence.py` の写し（出力先を環境変数 `OUTDIR` に替えただけ）：/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/cmpA/data_dependence_out.py
- 集計の出力：
  - /private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/cmpA/thmAa-logbound.tsv
  - /private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/cmpA/thmAa.md
  - /private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/cmpA/thmAa.tsv
  - /private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/cmpA/thmAa_sites.tsv
  - /private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/cmpA/thmAb-logbound.tsv
  - /private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/cmpA/thmAb_sites.tsv
  - /private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/cmpA/exitRound-logbound.tsv
  - /private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/cmpA/exit_rounding_sites.tsv
