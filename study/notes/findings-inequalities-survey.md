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
- $x^{99}b^2$ は、類の個数や、$\log(M\cdot d^m\cdot d^m)$ を包む、粗い数（`LastPathBounds.lean`）。$x^{200}b^2$ は、最後の道の周期。**$b^2$ が本当の大きさか（$b\log b\cdot x^c$ で済むのか）は、読んでいない。**
- **ここが、ポアンカレ写像の精度を決めている**：張る空間の欠け $(d - n)/d$ は、$b_{\mathrm{aux}}$ と掛けて、予算 $f\,a(\log b)^5$ に入らなければならない。$b_{\mathrm{aux}} \approx x^{202}b^2$ なら、欠けは $b^{-1}x^{-190}$ 以下が要る。ポアンカレ写像の誤差が、$b$ の負の冪（$4/b^2$）で出ていることは、ここで使われている。もし $b_{\mathrm{aux}}$ が $b\log b\cdot x^c$ の程度なら、欠けは $x$ の負の冪で足り、$2^{-\varrho}$ の精度で済む（`int:PM-sizes` の「換算」の条件が、本当に要らなくなる）。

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

## まだ読んでいないもの

- 補助の保型形式の大きさ $x^{202}b^2$ の $b^2$ が、本当の大きさか（ポアンカレ写像の精度を決めている）。
- ヘッケの余長（単因子の定理）の定数。
- 余りの下界（零点から余りが大きくなる所。主不等式の後）。
