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

## まだ読んでいないもの

- 定理 C の、ひねり以外の費用（比較作用素の分母、補助の保型形式、持ち上げ一本の行列式の比）。
- ヘッケの余長（単因子の定理）の定数。
- 余りの下界（零点から余りが大きくなる所。主不等式の後）。
