# データの大きさの比べ（`le_of_hasLogBound` の仲間）：どれが、ぎりぎりか

書いたのは Claude（メイン）。2026-12-03。機械の集計と、その読み。Lean の証明は、読んでいない所が多い。

## 材料と数え方

- 道具：`study/tools/log_bound_uses.lean`（証明の項から、比べの補題を使う所を全部拾う。借りた機械の、検査済みの版 f61b685b で走らせた）と、`study/tools/log_bound_table.py`（指数の差の段を出す）。生の出力は `study/data/log-bound-uses-f61b685b.tsv`、表は `study/notes/log-bound-table.tsv`。
- 比べは、全部で 392 か所（宣言の値の中の、補題の適用の数。ソースの 341 か所より多いのは、instance の中の分など）。
- 余裕は、指数の差 l′ − l を、目盛りの不等式が全部等号になる点（許される範囲の角）で計算し、その大きさが、どの段か、で測った：定数／log log b の段（余裕は log b の冪）／log x の段（x の冪）／log x₁ の段／log b の段（b の冪）。**角での値なので、厳密な最小ではない。**
- 54 か所は、式に `P.q₀`、`P.d` などが出て、道具が読めなかった（未分類）。

## 結果

| 余裕の大きさ | か所 |
|---|---|
| b の冪 | 152 |
| x₁ の冪 | 14 |
| x の冪 | 124 |
| log b の冪 | 48 |
| 読めない | 54 |

余裕が log b の 3 乗以下のものは 19 か所で、次のまとまりに分かれる（括弧は、余裕の、log b の指数）：

- **主不等式の最後の比べ**（`star_inequality` の中の 4 つ。0.8、0.8、0.8、2.8）。
- **指数の損の和**（`sum_allowedLoss_mul_log_le`）：$T\cdot4(1 + \log x_1) \le f\,a(\log b)^3$（0.46）と、$2mfb\log N \le T$（0.96。$p_N$ での損。$m^2 \lesssim x$ の釣り合い）。
- **二次モーメントの比の漸近**（`abs_log_mainSecondMoment_div_identitySecondMoment_sub_le` の中。0.3）：$|f(m-1)(\varrho\log(M\,\mathrm{rd}/2\pi) + \cdots) - m\sum_v\log\kappa_v|$ を $kf\log b/4$ から引いた残りに収める所。
- **定理 C の、比較の分母**（`firstFactorSize_sq_le_exp`、`Rows.M_pow_denominatorExponent_sq_mul_le_exp`。0.81）。
- **定理 A(a) の誤差**（`compositeLiftLogError_le_errorUnit`。1.8）と、**例外の素数**（`IsMarked.…`。1.8）。
- 目盛りそのもの（`x₁_pow_le_sqrt_b`、`primeSum_mem_Icc`。0.5、0.83）と、自明なもの（$7 \le \log b$ など）。

x の段で、余裕が x の 1.5 乗以下のもの（自明なものを除く）：

- $1000(2\varrho + 2)^9 \le k$（余裕 $x^{1/2}$。$k \approx x^5$、$m^9 \approx x^{4.5}$）、$n^7 \le k$（$x^{1.5}$）、$10^{10}n^4 \le n^6$（$x$）。ポアンカレ写像の、損の指数。**$k \approx x^5$ という大きさは、$m^9 \le k$ から決まっている**ように見える。
- $x^4fa \le mk\,b\cdot\deg$（`le_mainAmount`。$x^{1/2}$）。
- $2(\kappa + x^{60}) \le a/m$、$m\,f\cdot25\log b(\cdots) \le$ 誤差の単位$/2$（$x^{1/2}$）。
- 有限群の位数と類数の対数を $x^{32}$、$x^{33}$、$f$ で抑える所（$x^{1}$ 前後）。

## 読めること

- 392 か所のうち、**ぎりぎり（余裕が log b の小さい冪）なのは 20 か所ほど**で、主不等式の最後、指数の損の和、比較の分母、定理 A(a) の誤差に集まっている。前に「本当の釣り合い」と読んだ所と、合う。
- 残りの大半（b の冪、x₁ の冪の余裕。166 か所）は、段をまたぐ比べで、余裕は巨大。換算のための比べである。
- x の段の中の比べ（124 か所）は、$x$ の冪の指数（$m \approx x^{1/2}$、$k, r, t \approx x^5$、$f \approx x^{11}$、$\Delta \approx x^{40}$）の間の関係で、ここに、$k \ge 512000\,n^9$ のような、設計を決めている比べがある。

## 確かでない所

- 余裕は、角の一点での値。厳密には、許される範囲での最小を、線形計画で出すべきである。
- 読めなかった 54 か所の中に、ぎりぎりの比べが在るかもしれない。
- 比べの補題を通らない大きさの比べ（`D.le_of_hasLogBound` を使わず、直接 `linarith` などで示したもの）は、入っていない。
