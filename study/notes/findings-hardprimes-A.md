# 良いひねりの存在：素数の種類が、証明のどこに効くか（骨組みの側）

## 1. 結論

- **出口の定理は、素数 $p$ に何の条件も付けていない。**`exists_isRegularFamily`、`exists_mFoldTwist_hasDenominatorsLe` と、その直下の四つの定理（主成分、ひねり、リベの方法の二つ）は、仮定が `[ThePrime p]` だけである。$p\ne2$ や $p$ 奇という仮定は、`New/GoodTwists`、`New/LowerBound/RegularFamily`、Lib の主な系統のどこにも無い（grep で確認）。
- **素数の種類は、ほとんど「数」として効く。**$r_p$、$\mathrm{sel}_p$、$\eta_p$、$v_p(h_1)$ は、決まった整数（$p_i-1$、$N_{\mathrm{GL}}$、$h_{\mathrm{odd}}$、$h_1$）の $p$ 進付値である。議論は、すべての $p$ で同じである。難しい素数では、付値が $0$ でなくなるだけである。
- **本当に別の議論になるのは、ほぼ一か所だけ。**$p$ の上の局所の損 $\lambda_p$（`normLength_dualDefect_le_of_isSummandClass`）で、四つに分かれる。
  - (T) $p=p_0,p_1$：馴分岐の型の、潜在的にクリスタリンな格子。
  - (S) $p\le Q=kt$：小さい素数。b 素点の符号が揃い、b 素点が疎であることを使う。データの体の作り方で、そうしてある。
  - (C) $Q<p$ で、$p$ が $b$ の近くの整数を割る。
  - (F) $Q<p$ で、$p$ が $b$ の近くの整数を割らない。$p>2b$ ではここで損が $0$ になる（フォンテーヌ・ラファイユの型）。
- **一般の素数でも、重い理論は要る。**四つの分かれ道は、どれも共通の約 1,580 宣言（キシン加群 368、周期環 287、`GoodTwists/Lifting` 260 など）を使う。分かれ道に固有の部分は小さい：(T) 74、(S) 14、(C) 8、(F) 75 宣言。一般の素数で損が $0$ になること（(F)）も、キシン加群の全体を通して証明されている。
- **「難しい素数」は、有限個の小さい集合ではない。**$\mathrm{crys}_p=v_p\bigl((2b)!\cdot\prod_{|k-b|\le30h^3}k^{h^3}\bigr)$ は、$p\le2b$ ならすべて正で、$p>2b$ なら $0$ である（$30h^3\le b$ から）。$\Pi$ の本当の主な項は、$p\le2b$ のすべての素数から来る：$\log C_{\mathrm{crys}}\approx2b\log b$。
- **$b\log M$ の項は、丸めでできた大きさである。**$p=p_i$ で本当に要る損は、馴分岐の型の定数 $2\bigl(3r^2((r+t)r+1)^2+150(h^2+4t+2)\bigr)$ で、$b$ によらない（$h=r^8$）。それを $10^6\frac mk b$ で上から抑えて、損の上界に入れてある（`two_mul_tame_exponent_le_defectBound`）。
- **予算には、$(\log b)^2/10^9$ 倍ほどの余裕がある**（手計算）。$A\log N_{\mathrm{GL}}$、類数の項、$R$ は、$\mathcal{B}$ に比べて無視できる。
- **外に分ける案の見通し。**
  - 「一般の $p$ の定理と、悪い素数の定理」に分けても、得は小さい（約 150〜250 宣言）。
  - いちばん筋がよいのは、**局所の損の評価を、一つの形の仮定として外に出す**ことである。仮定は素数ごとの一つの図式で、三つの型がある（$p>2b$ では $0$、$p\le2b$ では $v_p((2b)!)$ の程度、$p=p_i$ では定数）。外れるのは約 805 宣言で、そのうち 508 が良いひねりのまとまりの中にある。ただし、これは「難しい素数だけ」を外す整理ではない。
  - 悪い素数で、ひねらずに（$\psi=1$ で）済ませる案は、無理である。セルマー群が長くなる素数は、悪い素数の集合と関係なく、どこにあるか分からないからである。

## 2. 本文

### 2.1 証明の地図

読み方：主張と証明を読んだ宣言には「証明」、主張だけ読んだ宣言には「主張」と書く。

**段 0：族にまとめる。**`New.exists_isRegularFamily`（`New/LowerBound/RegularFamily.lean:14`、証明）。$\iota=(p,\iota)$ ごとに、段 1 の結果を `choose` するだけである。素数の条件は無い。

**段 1：素数一つの存在定理。**`New.Selmer.exists_mFoldTwist_hasDenominatorsLe`（`TwistAtOnePrime.lean:36`、証明）。仮定は `[ThePrime p]` と `ι : PadicIso p` だけ。結論は次の三つ。
- $p\nmid q_\tau$。
- $\|\iota(\varrho^{-1})\|\le e^{r_p\log p}$。
- すべての $j$ で、射影の分母が $c_p\log p$ 以下、主な組の内積が $e^{(c_p+v_p(h_1))\log p}$ 以下。

証明は四つの部品を呼ぶ。
- (A) `exists_isMainSummand_descentPair`、`mainPairSummandRep_spec`（主成分。主張）
- (B) `exists_mFoldTwist_selmerLengthLe_inv_ratio_le`（ひねり。証明）
- (C) `denominatorLe_range_goodLift`、`denominatorLe_span_normalizedPairLift`（リベの方法。主張）
- (D) `DenominatorLe.norm_inner_starProjection_le`（主張）。$v_p(h_1)$ はここで足される。

依存の閉包（`depgraph`、段 1 から全体で 17,980 宣言）を、三つの部品に分けた。

| 部品 | 閉包 | うち良いひねりのまとまり内 | その部品だけが使う（まとまり内） |
|---|---|---|---|
| (A) 主成分 | 11,349 | 154 | 64 |
| (B) ひねり | 9,702 | 627 | 531 |
| (C) リベ | 15,301 | 1,342 | 1,189 |

**段 (B)：ひねり。**`exists_mFoldTwist_hasDivisibleSelmerLengthLe`（`Twisting/TwistingTheorem.lean:181`、証明）。中身は次のとおり。
- $w_0=$ `offPrimeChosenPlace D p`（$p$ と違う方のレベルの素数の上の、選んだ素点）を取る。$g_0$ はその馴分岐の生成元。
- セルマーのデータは `exists_selmerData_isTorsionLevel` で作る。$\beta_T\le c=(4f+3)\,r\,v_p(N_{\mathrm{GL}})$。
- スティッケルベルガーの系は `exists_stickelbergerSystem_ellVal_ratio_le` で作る。
- 一般のひねりの定理 `exists_anticyclotomic_twist` を $\varepsilon=2^{-p}$ で当てはめる。
- $p$ に依るのは、$w_0$ の選び方（`offPrimeLevelIndex`）と、数 $c$、$\varepsilon$ だけである。

**段 (C)：リベ。**`denominatorLe_projectionDenominatorValuationBound_of_admissibleData`（`DenominatorForLifts.lean:338`、証明）。
- 生成元一つの作用素は `exists_linearMap_eq_smul_mem_integralForm_of_admissibleData`（証明）。固有値の付値は次の右辺以下：
  $$\mathrm{sel}+2t'\,\mathrm{ram}+r'\lambda_p+\eta_p\quad(\texttt{liftValuationBound}).$$
- これを使う下の理論は四つ。
  - 補助の素点のヘッケ環と、三角の素点。`exists_ellVal_le_and_diagOp_mem_ellIntegralForm`（主張）。
  - 局所の損 `HasLiftLocalDefectBound`。`summand_defect_le_at_place` から来る（証明）。
  - 奇の類 `eventually_length_shaOdd_le`。
  - 円分の損 `exists_cyclotomicGenerator_pow_sub_one_dvd`（証明）。

**項ごとの出どころ。**

| 項 | 式 | 出る補題と不等式 | 使う理論 |
|---|---|---|---|
| $\mathrm{ram}_p$ | $2^{-p}$ | `exists_anticyclotomic_twist` の (4)、$\varepsilon=2^{-p}$。リベの側では `characterCost_add_groupVal_le` の $2t\cdot\mathrm{ram}$ | ひねりの定理（$1$ の冪根） |
| $\mathrm{sel}_p$ の $(4f+3)rv_p(N_{\mathrm{GL}})$ | | `eventually_exists_selmerDatum`。内訳は次の三つ | セルマー群、主成分のガロア表現 |
| 　合同の項 | $\le n\,v_p(N_{\mathrm{GL}})$ | `normLength_congruenceTerm_le`。$\mathrm{cyc}(g)=p_l^{n}$ のスカラー $g$ から $v_p(1-p_l^d)$ | |
| 　局所の項 | 素点ごとに $\le n\,v_p(N_{\mathrm{GL}})$ | `normLength_localTerm_le`。$p$ と素な、$M$ の上の $\le4f$ 個の素点で $v(\det(R\gamma-1))$ | |
| 　生成元の項 | $\le 2n\,v_p(N_{\mathrm{GL}})$ | `normLength_firstPrimeTerms_le` | |
| $\mathrm{sel}_p$ の $+2^{-p}$ | | ひねりの定理の (2) | |
| $r_p$ | $4v_p(p_{i(p)}-1)+2^{-p}$ | `exists_stickelbergerSystem_ellVal_ratio_le`：$\beta_Y\le v(1(\Theta_\emptyset))+4v(\mathrm N w_0-1)$、$\mathrm N w_0=p_{i(p)}$。ひねりの定理の (3) で $+\varepsilon$ | スティッケルベルガー（群環の元） |
| $\lambda_p$ の $b\,v_p(M)$ | | `two_mul_tame_exponent_le_defectBound`。分かれ道 (T) で、本当の量は $2(3r^2((r+t)r+1)^2+150(h^2+4t+2))$。$b$ で上から抑えた丸め | キシン加群、馴分岐の型（`hasCupExponent_of_isTameType`） |
| $\lambda_p$ の $\mathrm{crys}_p$ | | `crystalline_bound_le_defectBound`：$10^5(\rho\lfloor2\mathrm{crys}_p/(kt)\rfloor m+\lfloor\rho m/(kx)\rfloor\mathrm{crys}_p)\le\rho\cdot\mathrm{defectBound}/x$ | キシン加群、クマーの座標（分かれ道 S、C、F） |
| $\lambda_p$ の $4f$ | | `sum_index_mul_defectBound_le`（$p$ の上の素点の指数と階数の和） | |
| $\eta_p$：$t\,v_p(h_{\mathrm{odd}})$ | | `ribetError_le_denominatorError`。`shaOdd` の長さ | 奇の類（`Lib.Cyclotomic.Kolyvagin.OddSha`） |
| $\eta_p$：$8ft\,v_p(N_{\mathrm{GL}})$ | | `ribetError` の $2\cdot(4f)\cdot t\cdot v_p(N_{\mathrm{GL}})$（レベルの素点での馴分岐の費用） | 補助の素点のヘッケ環 |
| $\eta_p$：$2v_p(N_{\mathrm{GL}})$ | | `ribetError` の $2\cdot\mathrm{groupVal}$ | |
| $\eta_p$：$((4t+1)h^{22}+h)\,v_p(N_{\mathrm{GL}})$ | | `ribetError` の $(4t+1)h^{22}\cdot c+h\cdot c$。$c$ = `cyclotomicLossExponent p (h²) N_GL` $\le v_p(N_{\mathrm{GL}})$ | 三角の素点 |
| 最後の $+v_p(N_{\mathrm{GL}})$ | | `denominatorLe_projectionDenominatorValuationBound`：類の安定化群の位数の公倍数 | |
| $v_p(h_1)$ | | `DenominatorLe.norm_inner_starProjection_le` | $U(1)$ の類数 |

### 2.2 素数についての仮定（主張に出るもの）

grep で拾った（宣言の主張の行。数は行の数で、宣言の数とほぼ同じ）。

| 種類 | 出る所 | 分かれ道 |
|---|---|---|
| $7\le p$ | `CutExponentBounds`（5）、`CupOrthogonalityBounds`（2）、`CrystallineCocycles`（`LettersReadThick` の欄と 3 補題）、`CrystallineLetters`（`h_seven`） | C、F（と S の一部） |
| $p\le Q$ / $Q<p$（$Q=kt$） | `LettersReadThick.hasCupExponent_of_le`、`hasCupExponent_of_cube_le`、`notMem_bPlaces_of_short_arc`（$p\le kt$） | S と C・F の境 |
| $p$ が大きい：$b+6(W+\eta)+r^2(N+1)^2+2<p$ | `CupOrthogonalityBounds:468`、`CrystallineDefect:209`、`TameCharts:385`（$n+\kappa+2<p$） | T（$p=p_i$） |
| $p\nmid$ 何か | `TameChartData`（$p\nmid e$、$p\nmid f$）、`TaylorWilesPlaces`（$p\perp N_{\mathrm{cyc}}$、$a<p-1$）、`CrystallineCocycles`（$\forall u\in(b-c,b+c],\,p\nmid u$） | T、F、円分の損 |
| $p=$ `levelPrime n` | `IsSummandClass.tame_or_crystalline`、`normLength_dualDefect_le_of_isSummandClass` の 3 仮定、`isTameType_atLevelPrime` | T |
| $p\equiv1\pmod{N_{\mathrm{cyc}}}$ | `mem_range_of_modEq_one`（$p=p_i$ に当てはめ） | T |
| $p\mid N_{\mathrm{cyc}}$、$p\mid q_1$ / $p=d$ | `eventually_exists_lettersReadThick`（`h_small`、`h_sign_const`）、`cmSign_eq_of_mem_bPlaces` | S |
| 素点が $p$ の上に無い（$v\notin$ `placesDividing E p`） | セルマーの全体（`SelmerData`、`Descent`、`GeneralTheorem` など、十数か所）、`inertia_above_M_spec` | 全部（$p$ によらない形） |
| $p\ne2$、$p$ 奇 | **無い** | — |

**条件が付かない段。**次の段は、すべて $p$ によらず同じ議論である。
- 段 0、段 1。
- ひねりの定理 `exists_anticyclotomic_twist` と、セルマーの降下の全体。
- セルマーのデータの評価。
- スティッケルベルガーの系。
- リベの組み立て `exists_operator_ellVal_le_liftValuationBound`。
- 補助の素点のヘッケ環。

**場合分けをしている段**（`by_cases`／`rcases` を証明で読んだ）。
1. `normLength_dualDefect_le_of_isSummandClass`：`tame_or_crystalline` で T とクリスタリンに分ける。
2. `normLength_dualDefect_le_of_crystallineSizes`：`by_cases p ≤ Q`、次に `by_cases h³ ≤ v` で S、C、F に分ける。
3. `eventually_exists_lettersReadThick`：`by_cases p ∣ conductor`。
4. `cmSign_eq_of_mem_bPlaces`：`by_cases p ∣ q₁`（でなければ $p=d$）。
5. `exists_cyclotomicGenerator_pow_sub_one_dvd`：`by_cases p ≤ h²`。小さい $p$ では損を $v_p(N_{\mathrm{GL}})$ とし、$w_0$ のフロベニウスを使う。大きい $p$ では $p\nmid N_{\mathrm{cyc}}$ から損が $0$。
6. `offPrimeLevelIndex`、`levelPrimeIndex`：$p=p_0$ かどうかの `if`。
7. `not_q₂_dvd_mul_pow_mul`：`by_cases 2 = p`。$p$ と違う方の素数（2 か 5）を取るだけで、形の上の分岐である。

### 2.3 素数の種類ごとに起きること

- **(a) 一般の $p$。**ここでは $p>2b$、$p\notin\{p_0,p_1\}$、$p\nmid N_{\mathrm{GL}}(p_i-1)h_{\mathrm{odd}}h_1N_{\mathrm{cyc}}$ とする。
  - 数は $r_p=2^{-p}$、$c_p=(1+2t)2^{-p}$ になる。
  - 局所の損は、分かれ道 F で $0$ になる：$v=0$、$K=0$ で、上界 $y=0$。
  - それでも `dualDefect_eq_zero_and_dualDefect_le` を通る（閉包 1,669 宣言。キシン 371 を含む）。
  - ひねりは、この $p$ でも要る（2.5 節）。
- **(b) $p\mid M$（$p=p_i$）。** 
  - 主成分 $R$ は `IsConjSelfDualOfLevel (placesAboveM)` なので、$p_i$ の上では「潜在的にクリスタリン」だけが仮定される。
  - その型は `isTameType_atLevelPrime` で与えられる。惰性は $X^{e'}-1$（$e'=\mathrm{lcm}_{a\le r}(p^a-1)$）と、次数 $\le(r+t)r$ のモニック多項式で消される。
  - 局所の損は分かれ道 T（`hasCupExponent_of_isTameType`）を通る。ここで次の二つを使う。
    - $p_i>b+\cdots$（データの条件。$p_i\approx b^{10\sim11}$）。
    - $p_i\equiv1\pmod{N_{\mathrm{cyc}}}$（完備化の群が $G_{\mathbb Q_p}$ の全体になる）。
  - 損の本当の大きさは定数 $C_{\mathrm{tame}}(r)\approx300r^{16}$ の程度である。上界の側は $10^6\frac mk b$ にしてある。
  - セルマーとスティッケルベルガーの側は、もう一方の素数 $p_{1-i}$ を使う（`offPrimeLevelIndex`）。$\beta_T$ の局所の項も、$p$ と素な $M$ の上の素点だけで取る。
  - 別の議論が要るのは、局所の損の段だけである。
- **(c) $p=p_N$。**特別な扱いは無い。$D.N$ が出るのは `admissibleBadPlaces`（ひねりの導手 $Q$ が避ける素点）だけである。主成分は $N$ の上で不分岐として扱われる（`ramifiedPlaces = placesAboveM`）。主張とその使い方を grep で確かめた。
- **(d) $p\mid N_{\mathrm{GL}}$、$p\mid p_i-1$。**数だけ悪くなる。
  - $v_p(N_{\mathrm{GL}})$ が $\mathrm{sel}_p$、$\eta_p$、最後の項に入る。
  - $v_p(p_{i(p)}-1)$ が $r_p$ に入る。
  - 議論は同じである。`offPrimeLevelIndex` は、$w_0$ を $p$ の上に無い素点にするためだけに使う。
- **(e) $p$ が類数を割る。**数だけ悪くなる。
  - $v_p(h_{\mathrm{odd}})$ は $\eta_p$ に、$v_p(h_1)$ は $d_p$ に入る。
  - $h_E$ は、$h_{\mathrm{odd}}\le2^{4(N_{\mathrm{cyc}}+t+3)^{27}}h_E$ を通してだけ効く。
- **(f) 重さに比べて小さい $p$。**
  - 定義（`crystallineLoss`）：$\mathrm{crys}_p=v_p\Bigl((2b)!\cdot\bigl(\prod_{b-30h^3<k\le b+30h^3}k\bigr)^{h^3}\Bigr)$、$h=r^8$。
  - $30h^3\le b$（`LocalExponents` の `h_width`）なので、窓は $(0,2b]$ に入る。したがって
    $$\mathrm{crys}_p=0\iff p>2b .$$
  - $p\le2b$ では $\mathrm{crys}_p\ge\lfloor2b/p\rfloor$。$p$ が窓の整数を割れば $\mathrm{crys}_p\ge h^3$。とくに $p\le60h^3$ なら、いつも $\mathrm{crys}_p\ge h^3$。
  - 決めているのは $b$（重さ）と $h$（半分の隙間）である。証明が $\mathrm{crys}_p$ について使う性質は二つだけである：$2b<p(v+1)$ と、「$p$ が窓の整数を割れば $h^3\le v$」。
  - 議論は、$p$ によって S、C、F に分かれる。費用の式（`defectBound`）は一つである。
- **(g) $p=2,3,5,7$、$p<7$。**
  - $E$ は $1$ の 5040 乗根を含み、$1680\mid q_0$ である。だから、これらの $p$ は $N_{\mathrm{cyc}}$ を割り、分かれ道 S に入る。
  - S では、クマーの座標が分岐していてもよい。その代わり、b 素点の符号が揃い、b 素点がフロベニウスの軌道で疎であることを使う（データの `sparse` と `cmSign_eq_of_mem_bPlaces`）。
  - 費用は同じ式で、$p=2$ の特別な仮定は無い。「$7\le p$」は、$p\nmid N_{\mathrm{cyc}}$ から出る（`h_seven`）。
- **(h) $p$ の分解、$p=d$。**
  - $K$ での分解は、$p\mid N_{\mathrm{cyc}}=q_1d$ の時の符号の議論（$p\mid q_1$ か $p=d$）にだけ出る。
  - $p\nmid N_{\mathrm{cyc}}$ なら、$E$ は $p$ で不分岐である。剰余次数は一般で、座標の $f$ が指数に等しい形で扱う。
  - $p_i$ では、$E$ が $p_i$ で完全分解することを使う。

### 2.4 費用の集まり方（手計算）

大きさは、文書 `mainInequality.tex` の \ref{sec:MI-sizes} の評価を使う。
- 主な量：$h\approx x^{40}$、$Q\approx x^{10}$、$m^2\in[x,4x]$、$b\ge x_1^{10^6}$、$\mathcal{B}\approx x^{6.5}b(\log b)^3$。
- $\Pi$ の項ごとの大きさは、次の表のとおり。

| 項 | どの素数から | 大きさ |
|---|---|---|
| $4\cdot10^6f\frac mk\,b\log M$ | $p_0,p_1$ のみ | $\approx10^8x^{6.5}b\log b$。**丸め**。本当の量は $4f\,C_{\mathrm{tame}}\log M\approx x^{11}r^{16}\log b$ の程度 |
| $4\cdot10^6f\frac mk\log C_{\mathrm{crys}}$ | $p\le2b$ のすべて | $\log C_{\mathrm{crys}}\approx2b\log 2b+120h^6\log2b$。$\Sigma_{p\le y}(2b/p)\log p\approx2b\log y$ なので、$\log p$ の目盛りで一様に広がる。**本当の主な項** |
| $A\log N_{\mathrm{GL}}$ | $p_i$ と、$p_i^a-1$（$a\le rt$）の素因数 | $A\sim(4t+1)h^{22}\approx x^{885}$、$\log N_{\mathrm{GL}}\approx x^{31}\log b$。$\mathcal{B}$ に比べて無視できる |
| $t(4(N_{\mathrm{cyc}}+t+3)^{27}\log2+\log h_E)$ | $h_{\mathrm{odd}}$ を割る素数 | $\lesssim x^{2200}$（$\log h_E\le x^{30}$ で丸めてある）。無視できる |
| $\log h_1$ | $h_1$ を割る素数 | $\le x^{30}$。無視できる |
| $2(1+2t)$ | すべて（$2^{-p}$ の級数） | 無視できる |
| $R$ | $p_i-1$ を割る素数 | $\le88\log b+2$。$x_1$ と比べる |

- **余裕。**$\Pi_{\text{主}}/\mathcal{B}\approx4\cdot10^6\cdot27\cdot m^2/(x(\log b)^2)\lesssim4\cdot10^8/(\log b)^2$（$f$ は両辺で消える）。
- だから、悪い素数での局所の損を、いまの和の $(\log b)^2/10^9$ 倍ほどまで粗くしてよい。
- ただし、悪い素数は約 $2b/\log b$ 個ある。$p$ ごとに $b$ の程度の付値を払う粗い評価（和にして $b^2$ の程度）は、入らない。
- `regularDenominatorLogSumBound_le_projectionDenominatorLogBudget` は、$\Pi$ を $27b\log b$ などに丸めてから比べる。上の割合は、その丸めの前の式で出した。

### 2.5 外に分ける案の検討

2.1〜2.4 から、検討に要る事実を三つにまとめる。
1. 重い議論（ひねりの定理、リベの方法、ヘッケ環）は、$p$ によらない。
2. ひねりは、悪い素数の集合と関係なく要る。ひねらないセルマー群が長くなる素数は、データからは分からないからである。
3. $p$ によって議論が変わるのは、局所の損だけである。

案ごとの評価は、3 節に書く。

## 3. 「難しい素数の分を、外に分ける」ための案

**案 1：「一般の $p$ の定理」と「悪い素数の定理」に分ける。**
- **何を分けるか。**$S_{\mathrm{bad}}=\{p\le2b\}\cup\{p_0,p_1\}\cup\{p\mid N_{\mathrm{GL}}(p_0-1)(p_1-1)h_{\mathrm{odd}}h_1N_{\mathrm{cyc}}\}$ とする。
- **主張の形。**$p\notin S_{\mathrm{bad}}$ なら、ひねり $\tau$ があって、$r_p=2^{-p}$、$c_p=(1+2t)2^{-p}$。
- **易しい側に残るもの。**セルマーの降下（まとまり内で約 530）、リベとヘッケ（約 680）、キシン加群の共通部分（約 1,580。$\lambda_p=0$ の証明に要る）。外れるのは、分かれ道 T、S、C の固有部分と、b 素点の符号・疎の議論、円分の損の小さい側で、約 150〜250 宣言（目安）。
- **障害。**
  - $S_{\mathrm{bad}}$ は有限だが、約 $2b/\log b$ 個ある。
  - 主な費用は、ちょうど悪い側に入る。
  - 一般の側でも、局所の損が $0$ になることに、整な $p$ 進ホッジ理論が要る。
- **評価。**成り立つが、得は小さい。

**案 2：局所の損の評価を、仮定として外に出す（いちばん筋がよい）。**
- **何を分けるか。**`DenominatorForLifts` の `h_def`（`HasLiftLocalDefectBound`）を作る所、つまり `summand_defect_le_at_place` を仮定にする。
- **主張の形。**素数ごとの一つの図式である。
  - $p$ の上の素点ごとに、主成分と円分指標の格子 $L_c$ が、ある類 `InClass F K U` に入るとき、$\mathrm{normLength}(\mathrm{dualDefect})\le[G_p:\Gamma]\cdot\mathrm{rank}\cdot\lambda/x$。
  - 類は、$p\ne p_i$ ではクリスタリン、$p=p_i$ では馴分岐の型である。
  - 型は三つ：
    - $p>2b$ で $\lambda=0$（フォンテーヌ・ラファイユの型。既知）。
    - $p\le2b$ で $\lambda\approx3\cdot10^5\frac mk\mathrm{crys}_p$。注釈に挙がっている文献の型（T. Liu 2007、Chang–Diamond。中身は確かめていない）。
    - $p=p_i$ で $\lambda=C_{\mathrm{tame}}(r)$。
- **大きさ。**外れるのは約 805 宣言（`GoodTwists/Lifting` 470、キシン 260、`LocalLoss` 29 など）。うち良いひねりのまとまり内は 508。
- **障害。**
  - 「難しい素数だけ」ではない。一般の素数でも、仮定（$\lambda=0$）が要る。
  - 分かれ道 S は、データの b 素点の設計（`sparse`、符号）に依る。仮定の形にも、b 素点の条件が入る。
- **確かさ。**分ける位置は、証明を読んで確かめた（一つの仮定で受けている）。仮定が文献の結果そのものかは、確かめていない。

**案 3：悪い素数では、ひねらない（$\psi=1$）で粗く評価する。**
- **無理だと思う。**
  - $\psi=1$ なら、$L$ 値の比は $1$ で、導手の条件も自明である。
  - しかし、分母の評価は「セルマー群が短い」を通る。ひねらない $\mathrm{Sel}(T)$ の長さは、データからは抑えられない。
  - そもそも、セルマー群が長くなる素数は、$S_{\mathrm{bad}}$ と関係なく、どこにあるか分からない。だから、ひねりの定理は、すべての $p$ で要る。
- **別の道。**ひねらずに、射影の分母を合同加群で直接粗く抑える道はありうる。それが $\mathcal{B}$ に入る大きさかは、分からない（4 節の問 1）。

**案 4：$b\log M$ の丸めを外す（外に分ける案ではないが、見通しがよくなる）。**
- $\lambda_p$ の $b\,v_p(M)$ を $C_{\mathrm{tame}}(r)\,v_p(M)$ に置き換える。
- そうすると、$\Pi$ の主な項は $\log C_{\mathrm{crys}}$（$p\le2b$ の素数）だけになり、どの素数の費用が主かが、式から読める。
- Lean では、`defectBound` と `two_mul_tame_exponent_le_defectBound` の書き換えで済みそうである（推測。試していない）。

## 4. 人に聞くこと

1. ひねらずに、持ち上げの空間への射影の分母（合同加群）を直接抑える評価で、$\sum_p$ が $\mathcal{B}\approx x^{6.5}b(\log b)^3$ に入るものは、知られているか。あれば、良いひねりの全体が要らなくなる。
2. 局所の損を三つの型の仮定（$p>2b$ で $0$、$p\le2b$ で $v_p((2b)!)$ の程度、$p=p_i$ で馴分岐の型の定数）として外に出すとき、それぞれが文献のどの定理に当たるか。とくに $p\le2b$ の型（ホッジ・テイトの重みが $\pm b$ の近くの窓に入る、クリスタリンな格子の、トーションの $H^1_f$ のずれ）。
3. 小さい素数（$p\le kt$、$p\mid N_{\mathrm{cyc}}$）を、体と b 素点の設計（符号が揃う、疎）で処理するのは、自然な道か。別の扱い（例えば、その素数では損を粗く払う）で、データの条件を減らせるか。
4. $b\log M$ を $C_{\mathrm{tame}}\log M$ に戻す書き換え（案 4）を、Lean の依頼に出す価値はあるか。$\Pi$ の主な項の出どころが読めるようになる。

## 5. 確かでない所

- **2.1 の表。**次の宣言は、証明を読んだ：段 0、段 1、`exists_mFoldTwist_selmerLengthLe_inv_ratio_le`、`exists_mFoldTwist_hasDivisibleSelmerLengthLe`、`exists_selmerData_isTorsionLevel`、`exists_linearMap_eq_smul_mem_integralForm_of_admissibleData`、`denominatorLe_projectionDenominatorValuationBound_of_admissibleData`、`exists_cyclotomicGenerator_pow_sub_one_dvd`、`ribetError_le_denominatorError`。
  - `normLength_congruenceTerm_le`、`normLength_localTerm_le`、`normLength_firstPrimeTerms_le` は、主張と冒頭だけ読んだ。
  - `ribetError` の各項の意味（「レベルの素点での馴分岐」「三角の素点」）は、`LocalExponents` の注釈と、定義の引数の名前による。
- **2.2 の表。**grep による。行の数で、宣言の重複は除いていない。Lib の下の層（キシン加群の中など）に $p$ の条件が隠れている可能性は、`Lib/PadicHodge` などの grep で $p\ne2$ と $p$ 奇の形だけ確かめた。
- **2.3。**場合分けの証明（`normLength_dualDefect_le_of_isSummandClass`、`..._of_crystallineSizes`、`eventually_exists_lettersReadThick`、`cmSign_eq_of_mem_bPlaces`、`summand_defect_le_at_place`）は読んだ。
  - 分かれ道の中の補題（`hasCupExponent_sparse_thick`、`hasCupExponent_any_pattern`、`dualDefect_eq_zero_and_dualDefect_le`、`hasCupExponent_of_isTameType`）は、主張だけである。
  - (b) の「主成分は $p_i$ の上で潜在的にクリスタリンだけ」は、`IsConjSelfDualOfLevel.local_conditions` の主張と `isTameType_atLevelPrime` による。
- **2.4。**手計算で、機械では確かめていない。
  - 大きさの評価は文書の \ref{sec:MI-sizes} による。
  - $C_{\mathrm{tame}}\approx300r^{16}$ は、`two_mul_tame_exponent_le_defectBound` の左辺から読んだ。それが証明の本当の必要量か（さらに下の補題で、もっと小さくてよいか）は見ていない。
  - 「$\mathrm{crys}_p$ が本当の主な項」は、この証明の方法の中での話である。
- **宣言の数**（閉包、部品ごとの固有部分、案 2 で外れる 805）は、`depgraph.Graph('grh-snapshot')`、辺は「全部」で数えた。使ったスクリプトは作業用フォルダ `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/hardA/` にある（`g2.py`〜`g5.py`。一回限りのもの）。
- **Lean では何も試していない。**ビルドも、書き換えも、していない。
