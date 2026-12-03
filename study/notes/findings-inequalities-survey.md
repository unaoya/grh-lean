# 不等式の評価の点検：数の出どころと、丸め（文書を書き直す前の、読みの記録）

書いたのは Claude（メイン）。2026-12-03 から。人の方針：ほかも全部読んでから、文書を書き直す。素数ごとの評価は、素数の種類で分ける（`code-quality.md` 7.3.2）。読み方は、定義と、主張と、証明の骨組み。証明の全体は、読んでいない所が多い。大きさの「本当の値」は、書き手の概算。

## 済んだもの（文書に書いた）

- ポアンカレ写像の大きさの条件：`mainInequality.tex` の `int:PM-sizes`、`int:MI-translates-open`。
- 良いひねりの素数ごとの数：`int:C-primekinds`（候補 142）。
- 定理 A(b) の $p_N$ での損：`int:MI-pNflow`（候補 143）。
- 定理 A(b) の、小さい非分裂の素数での損：`int:Ab-loss`（候補 144）。
- データの大きさの比べの全体：`findings-log-bounds.md`。

## 素数の和と、その余り（`New/NumberTheory/PrimeSums/`）

- **等式が中心で、丸めは少ない。**
  - 素数の和 $s_{\mathrm{fin}}(y, \sigma) = \sum_{\nu \le a}\Lambda_K(\nu)(y/\nu - \kappa(-\nu\sigma))_+$、$\Lambda_K = \Lambda\cdot(1 - \chi_K)$。非分裂の素数の冪だけが効く。重さは $b$ の素点で $a/x$、ほかで $a/x_1$ なので、$\nu$ は、$b$ の素点へ行く時は $x$ まで、ほかは $x_1$ まで。
  - 余りは、等式で出る：$\mathrm{rem} = a\bigl(\#\Phi_b(R_{q_0}(x) - R_{q_0}(x_1)) + \#\Phi_a R_1(x_1)\bigr)$（`totalRemainder_eq`。$R_q$ は、$q$ を法として $1$ の類での、素数定理の余り）。
  - 利得の和も、等式：$2\sum_p\mathrm{gain}_p\log p = m\sum_{\tau \in \Phi_a}s_{\mathrm{fin}}(a, \tau) + mk\sum_\tau s_{\mathrm{fin}}(\kappa(\tau), \tau)$（`two_mul_sum_gain_mul_log`）。大きさの上界の中で、素数の和は、ちょうど消える（`mainAmount_sub_add_two_mul_sum_gain`）。
- **素数の種類**（ここでの分け方）：大きさ（$p < x$／$x \le p < x_1$／$x_1 \le p$）と、$q_0$ を法とする類（$-p^e\tau$ が $b$ の素点か、$a$ の素点か）と、$K$ での分解。余りの式の三つの項が、それに当たる。
- **丸めている所**：$s_{\mathrm{fin}}(y, \tau) \le 4y\log x_1 \le y\log b$（`primeSum_mem_Icc`）、$s_\infty(y) \in [20y\log b, 25y\log b]$、$\mathrm{main} \ge x^4fa$（`le_mainAmount`。本当は $m\,k\,\#\Phi_b\cdot b\cdot 20\log b$ の程度）。どれも、主不等式では、主な量が打ち消した後の、粗い大きさとしてだけ使う。

## 定理 A(a) の、大きさの誤差（`compositeLiftLogError`。四つ）

| 項 | 式 | 本当の大きさ |
|---|---|---|
| 行の余り `rowSizeSlack` | $m\,f\cdot c_{\mathrm{box}}(b + a/x_1 + n_m\Delta^2/4)$、$c_{\mathrm{box}} \approx 25\log b$ | $m\,f\,b\log b$ の定数倍。$f\,a\log b$ より $\sqrt{x}$ 倍小さい |
| 鎖の展開 | $2(\log\#\text{類の組} + C + \cdots) \le 2(mx^{30} + x^{60} + mx^{50})$ | $x$ の冪。無視できる |
| 制限 | $6\,l\log l + f\,m\,\tfrac{\Delta}{2}\log p_N$、$l = f\,n_m^2\Delta$ | $x^{70}$ と $f\,x^{41}\log b$。無視できる |
| スターリングとレベルの超過 | $\#\Phi_a\bigl(m(s_\infty(a) - s_{\mathrm{main}}) - a\log p_N\bigr)$ | **$f\,a\log b$ の定数倍。主な項** |

- **超過が打ち消しきれない理由**：`mul_jetSize_sub_mainPrimeSum_sub_le` の証明では、$m$ 本ぶんの超過は $m\,a(w + G)$（$w = \log\bar\kappa$、$G = \log(M\,\mathrm{rd}_E/2\pi)$）で、$\log p_N \ge m(w + G) - (G + \tfrac{15}{2}\log b)$。差は $a(G + \tfrac{15}{2}\log b) + m(1 + \tfrac12\log a) \le 32\,a\log b$（$G \le 23\log b$、$15/2 \le 8$ で丸め。本当は $28\,a\log b$ ほど）。**$p_N$ は、超過を全部消す大きさ $\bar\kappa^{\,m}(M\,\mathrm{rd}/2\pi)^{m}$ より、$(M\,\mathrm{rd}/2\pi)\,b^{15/2}$ 倍だけ小さく取ってある。**これは、ポアンカレ写像の側の、源の次元の窓（`int:PM-sizes`）が、指数 $m - 1$ と $b^{-15/2}$ を要るからである。二つの役目は、一つの因子ぶん、ずれていて、その分の $28\,a\log b$ を、定理 A(a) の誤差として払っている。
- 誤差の単位 $f\,a(\log b)^3$ は、主な項 $32\,f\,a\log b$ より、$(\log b)^2$ 倍大きい。

## ここまでの、主不等式の誤差の、本当の大きさ（概算）

- $f\,a\log b$ の定数倍のもの：定理 A(a) のレベルの超過の残り（$\approx 28$）、定理 A(b) の $p_N$ での損（$\approx 60m^2/x \le 240$。これに、平行移動の個数の対数 $10\log(1 + 2b^2)$ が掛かって、$f\,a(\log b)^2$ の定数倍）。
- 定義の単位は $f\,a(\log b)^3$、主不等式の右辺は $f\,a(\log b)^5$。$(\log b)$ の冪の余裕は、一律化と丸めから来ている。

## 定理 C の費用（ひねり以外も含めて）

定理 C の結論：$d\bigl(\mathrm{main} - (m\cdot E_{\mathrm{lift}} + E_{\mathrm{chain}})\bigr) \le c + 2\delta + (d - n)(b_{\mathrm{aux}} + b_\gamma)$。

**持ち上げ一本の誤差**（`liftDeterminantRatioLogError`）：
$$E_{\mathrm{lift}} = 3fmb(\log b)^2 + r\,\mathcal{B} + 10mx_1 + k\bigl(x^{33} + 8f + \mathcal{B} + 2x_1 + 2(\tfrac{fm}{k}b + 3x^{34})\bigr),\qquad \mathcal{B} = \frac{fa(\log b)^3}{mk}.$$

| 項 | 出どころ | 本当の大きさ（$m$ 本ぶん） |
|---|---|---|
| $3fmb(\log b)^2$ | 比較作用素の行列式。三つの因子が、それぞれ $\exp(fmb\log^2b)$ 以下（`firstFactorSize_sq_le_exp`、`Rows.M_pow_denominatorExponent_sq_mul_le_exp`）。中身は、$M$ の冪の分母 $M^{l_1}$、$l_1 \le 3fm(b + a/x_1 + \Delta + m\Delta) + ft^2\Delta$ と、$(M^9)^{(12m+1)q}$、$q = f(b + \cdots)$ | $f\,m^2\,b\log M$ の定数倍（定数は数百）$= f\,a\log b$ の定数倍。**$(\log b)^2$ は、$\log M \approx 21\log b$ と、定数を合わせて抑えた数** |
| $(r + k)\mathcal{B}$ | 射影の分母の和 $\Pi$（良いひねり）。$\Pi \le \mathcal{B}$ に丸めてある | 候補 142 の後は $4\cdot10^6f\tfrac{m}{k}\cdot2b\log b$ が主。$m$ 本・$r + k$ 倍で、$f\,a\log b$ の定数倍（定数は $10^7$ の程度） |
| $2k\cdot\tfrac{fm}{k}b$ | 主な組の試験形式（`sharpnessVacuumConjugateBound_le`：$12f\log M + 2f\lceil6b/k\rceil\log(2b + \cdots) \le \tfrac{fm}{k}b$。$12\log b \le m$ を使う） | $f\,m^2\,b = 4fa$ 以下。本当は $f\,m\,b\log b$ の程度 |
| $10mx_1$、$2kx_1$ | $L$ 値の比の和 $R \le x_1$（本当は $88\log b$ 程度） | 無視できる |
| $k(x^{33} + 8f + 6x^{34})$ | 類の個数、有限群の位数の対数 | 無視できる |

**鎖のスカラー** $E_{\mathrm{chain}} = \binom{m}{2}t\,x_1$：比の和 $R$ を $x_1$ に丸めたもの。無視できる。

**補助の保型形式** $b_{\mathrm{aux}} = x^{99} + x^{202}b^2$、$b_\gamma = 2m^2tx_1$。$(d - n) \le 4d/b^2$ と掛けて、$4x^{202}d$。
- **$b^2$ は、この作りでは、本当の大きさである**（`LastPathBounds.lean`、`LastPathData.lean`、`GridPaths/PathData.lean` の定義と、`lastPathPeriodDenominator_spec` の証明を読んだ）。補助の形式は、「最後の道」に沿った $2m$ 本の持ち上げで作る。その格子の空間のレベルは、$\mathfrak{b} = \pi_M^{\,b}$ を法として $1$、という深いレベルである（`gridLevelGen = piM ^ natB`）。持ち上げ一本の分母は `liftDenominator` $= (M^b)^{2f(2n_m)^2}\cdot(M^b\,d)^{b\,r^4}$ で、対数は、箱の数 $b\,r^4$ $\times$ $b\log M$ が主。類の個数も、レベル $M^b$ の主合同部分群から、$\exp(x^{c}\,b\log M)$ の程度。$x^{99}$、$x^{200}$ は、$f$、$n_m$、$r^4$、$m$、$\log M$ を包んだ数。
- **だから、ポアンカレ写像の精度は、$b$ の負の冪が要る**：張る空間の欠け $(d - n)/d$ は、$b_{\mathrm{aux}} \approx x^{202}b^2$ と掛けて、予算 $f\,a(\log b)^5$ に入らなければならず、$b^{-1}x^{-190}$ 以下が要る。ポアンカレ写像の出口の誤差 $4/b^2$ は、ここで使われている。$2^{-\varrho} \le b^{-6}$（$m \gtrsim \log b$）は、指数の余裕を別にすれば、本当に要る条件である。前に書いた「$b$ の冪への換算は、要らなくなる見込み」は、出口の精度については、当たらない。
- **残る問い**：補助の形式のレベルが、なぜ $\pi_M^{\,b}$ と深いのか（重さ $b$ の jet を、$\pi_M$ 進で $b$ 桁まで見るためか）。浅いレベルで作れれば、$b_{\mathrm{aux}}$ は $b\log b$ の程度になり、ポアンカレ写像の精度の条件も、$m \gtrsim \log b$ も、要らなくなる。

**素数ごとの数（定理 C の証明の中）**：
$$\text{lift}_p = d\bigl(r\,\pi_p + k(d_p + 2\rho_p + 2F(p)\log p) + 10m\rho_p\bigr),\quad \text{chain}_p = d\tbinom{m}{2}t\rho_p + m\cdot\text{lift}_p,\quad \text{aux}_p = 2m^2t\rho_p.$$
良いひねりの数（$\rho_p$、$\pi_p$、$d_p$）と、素数の和の局所の項 $F(p)$（`localPrimeSumTotal`。非分裂の小さい素数だけ）。定理 C の側の素数の種類は、良いひねりの種類（`int:C-primekinds`）と、非分裂の小さい素数、の二系統。

## $f\,m^2\,b$ の型の誤差の、まとめ（概算）

| 出どころ | 定義の数 | 本当の大きさ |
|---|---|---|
| A(a)：レベルの超過の残り | $32fa\log b$ | $\approx 28fa\log b$ |
| A(b)：$p_N$ での損（$\times$ 平行移動の対数） | $20\log b\cdot fa(\log b)^3$ | $\approx 20\log b\cdot 240fa\log b$ 以下 |
| C：比較作用素の分母 | $3fm^2b(\log b)^2 \le 12fa(\log b)^2$ | $fa\log b$ の数百倍 |
| C：射影の分母 | $3fa(\log b)^3$ | $fa\log b$ の $10^7$ 倍の程度（定数 $10^6$ が丸めなら、もっと小さい） |

どれも、本当の大きさは $f\,a\log b$（A(b) だけ $f\,a(\log b)^2$）の定数倍で、定数が大きい。$(\log b)^2$、$(\log b)^3$ は、定数と $\log M/\log b$ を抑えるための数。

## ヘッケの余長（単因子の定理）の定数

- 主定理（`FrobeniusCycle.elementary_divisors`）：$Y L + p^{j}L$ の、$L$ の中での余長は、$p^l$ を割り、$l \le (3c_{\mathrm{div}} + \theta j)\cdot|X|\cdot|I|$。$c_{\mathrm{div}} = N\,a\,(P^{-2r} + r^2/(kP))$（`divisorConstant`。$N$ は文字の数、$P$ は $p$ の冪、$a$ は次数、$r$ は最初のブロックの大きさ）。仮定：$q \ge n^4$、$n \ge (Nk\log q/\theta)^5P^{3r}$、$0 < r \le k/2$、$0 < \theta \le 1$。
- 当てはめ（例外の素数。`MarkOperator.lean`、`ExceptionalSourceValuation.lean`）：$r = \lceil\log_pm\rceil$、$\theta = 1/(m^2f)$、$j = j_p = \lceil2mfa/p\rceil$。$3c_{\mathrm{div}} \le 12A_{\mathfrak{l}}/(mp)$（`three_mul_divisorConstant_le`。$P^{-2r} \le 1/(mp)$ と $r^2/k \ll 1/m$ から。定数は $3 \times 4$）。$m$ 本ぶんと、$\Lambda$ の素点について足すと $(14fa + p/m)/p$：$12fa/p$ が $c_{\mathrm{div}}$ の分、$2fa/p$ が $\theta j_p$ の分。
- **$\theta$ は、利用者が選ぶ割合**で、$\theta j$ の項と、仮定の $n \ge (\cdots/\theta)^5$ の間の取り引きになっている。当てはめでは $\theta = 1/(m^2f)$ と小さく取り、仮定の側は、$a$ が巨大なので通る。丸めは、$3c_{\mathrm{div}} \le 12A/(mp)$ の定数 $4$ だけ。

## 主不等式の後（`New/OneSidedBound.lean`）

- $\mathrm{rem}$ の等式に、主不等式 $m\cdot\mathrm{rem} \le fa(\log b)^5$ を入れて、$m\,a\,\#\Phi_b$ で割る：
  $$R_{q_0}(x) \le \varphi(q_0)\frac{(\log b)^6}{m} + |R_{q_0}(x_1)| + \log b\cdot|R_1(x_1)|$$
  （`Data.primeRemainder_le`。$f = \varphi(q_0)\#\Phi_a$、$\#\Phi_a \le \#\Phi_b\log b$ を使う）。
- データは、$\log b \le 2x^{\varepsilon}$、$m \ge \sqrt{x}$、$\log x_1 \ge x^{\varepsilon/12}$ と取れる（`eventually_exists_data_scales`）。$x_1$ での余りは、古典的な素数定理の誤差で小さい。
- **だから、$\log b$ の冪は、最後の定理に効かない**（$x^{6\varepsilon}$ になるだけ）。効くのは $1/m$ で、$m$ を $\sqrt{x}$ まで取れることが、指数 $1/2$ を与える。$m^2 \lesssim x$ の釣り合いが、臨界線そのものである。

## 全体図

`mainInequality.tex` の \S「不等式の評価の全体図」（図と、評価ごとの表）。

## まだ読んでいないもの

- 補助の保型形式のレベルが $\pi_M^{\,b}$ である理由。
- 比較作用素の分母の、定数（数百）の内訳。射影の分母の $10^6$。
- 図形の比べの五つの項を、$u$ に丸めずに足した大きさ。
