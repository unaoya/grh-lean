# 良いひねりの存在：素数の種類が、証明のどこに効くか（p 進ホッジとガロア表現の側）

## 1. 結論

- **p 進ホッジの Lib（約 700 定理）は、全部、素数について一様です。**主張に $p\ne2$、$7\le p$、$p>$ 何か、が一つもありません（正規表現での集計）。$p=2$ も同じ議論で扱っています。
- **素数による場合分けは、`New/GoodTwists/LocalLoss` の一つの補題と、その近くだけにあります。**`normLength_dualDefect_le_of_crystallineSizes` の証明が三つに分かれます。(i) $p\le Q=kt$、(ii) $p>Q$ かつ $\mathrm{crys}_p\ge h^3$、(iii) $p>Q$ かつ $\mathrm{crys}_p<h^3$。
- **三つの場合も、レベルの素数の場合（tame）も、共通の核を使います。**核は、キシン加群（ブロイユ・キシン型、$E=z+p$）の議論で、約 1,570 宣言です（Kisin 368、KummerCharts 156、PeriodRings 287、Lifting 260 など）。場合ごとに固有の部分は、7〜73 宣言しかありません。
- **$\mathrm{crys}_p=v_p\bigl((2b)!\cdot\Pi^{h^3}\bigr)$ は、$p>2b$ のとき、そのときに限り $0$ です。**$\Pi=\prod_{b-30h^3<k\le b+30h^3}k$、$h=r^8$ です。証明が使うのは二つの事実だけです。$2b<p(\mathrm{crys}_p+1)$ と、「窓の中の整数を $p$ が割るなら $\mathrm{crys}_p\ge h^3$」。
- **損失の大きさは、ほぼ「跳びの高さ ÷ $(p-3)$」です。**核の補題（`killsCokernel_of_isUnramified`）は、跳びが $(p-3)(s+t)$ 以下のとき、$p^sE^t$ が余核を殺す、と言います。だから、$p$ が重さより大きいと、費用が $0$ になります。フォンテーヌ・ラファイユの範囲が、別の理論でなく、同じ議論の特別な場合として出てきます。
- **ただし、$p>2b$ でも、核は丸ごと要ります。**損失 $0$ を示す道（`dualDefect_eq_zero_and_dualDefect_le`）が、核を全部使うからです。小さい素数に固有の道は約 93 宣言（CutLatticeBounds、LongGap、CutExponentBounds）だけです。
- **「導手を割らない素数は 7 以上」は、不分岐な図の補題の定数のためです。**$5\le p$ は $(p-3)$ とルジャンドルの式、$7\le p$ は $K\cdot7\le K\cdot p$ に使います。$\mu_{5040}\subset E$ なので、2、3、5、7 はいつも導手を割ります。導手を割る素数は、全部 $p\le Q$ の道（分岐した図、符号は一定）へ行きます。そのために、データ D の b 素点が、$q_0$ を法として $-1$ の類にあり、疎になっています。
- **レベルを割る素数 $p_0,p_1$ は、p 進的には難しくありません。**$p_i$ は重さより大きく、$p_i\equiv1 \bmod N_{\mathrm{cyc}}$ で、tame な型です。費用は定数 $2\bigl(3r^2(N+1)^2+150(\eta+W+1)\bigr)$ です。$\lambda_p$ の $b\,v_p(M)$ は、この定数を「$b$ は大きい」で上から押さえた**過大評価**です。数学から出てくる $b$ ではありません。
- **ガロア表現の存在と整合性（Lib）にも、$\ell$ についての条件はありません。**`sphericalCompat_std`、`exists_rep_of_cuspidal_type`、`local_global_of_eigencharacter` が該当します。$\ell$ の上でも、潜在的に結晶的、という形で一様に述べてあります。
- **セルマー群・類体論・円分体の側も、$\ell$ について一様です。**素数への依存は、$v_p(N_{\mathrm{GL}})$ と $v_p(h_{\mathrm{odd}})$ を通してだけ出ます。小さい素数は、$p-1\le rt$ なら必ず $N_{\mathrm{GL}}$ を割るので、自動的に「難しい」側に入ります。「奇部分」は複素共役でのマイナス部分の意味で、$\ell$ が奇という意味ではありません。
- **$p=2$ を分ける所は、一か所だけ見つかりました。**`four_dvd_cyclotomicChar_sub_one` です（$\mu_4\subset E$ から、$\mathrm{Gal}(\Omega/E)$ の上で円分指標は $\equiv1\bmod4$）。
- **外に分ける案。**局所の欠損の評価を丸ごと仮定にすると、805 宣言が消えます。小さい素数の分だけを仮定にすると、93 宣言しか消えません。だから、「難しい素数だけを外に分ける」ことは、今の作りでは、ほとんど効きません。

## 2. 本文

### 2.1 結晶的な損失の正体

**定義**（`New/GoodTwists/LocalLoss/Basic.lean:65,70`。読んだ）。

$$C_{\mathrm{crys}}(h,b)=(2b)!\cdot\Bigl(\prod_{k\in(b-30h^3,\,b+30h^3]}k\Bigr)^{h^3},\qquad \mathrm{crys}_p=v_p(C_{\mathrm{crys}}).$$

D では $h=\Delta/2=r^8$、$b$ は `natB` です。大きさの条件（`CrystallineSizes`：$99(Gh^3+G)\le b$）から、窓は $(0,2b]$ に入ります。だから、

$$\mathrm{crys}_p=0\iff p>2b.$$

証明が $\mathrm{crys}_p$ について使うのは、次の二つだけです（`CrystallineCocycles.lean:68,80`。証明も読んだ）。
- $2b<p(\mathrm{crys}_p+1)$。$(2b)!$ だけから出ます。
- $p\mid k$ となる $k$ が窓にあれば、$h^3\le\mathrm{crys}_p$。

つまり、$C_{\mathrm{crys}}$ は「付値がこの二つを満たす整数」として選んだものです。$\sum_p\mathrm{crys}_p\log p=\log C_{\mathrm{crys}}\approx2b\log 2b$ となるように選んであります。

**何を測っているか。**`dualDefect (InClass ⊤ ⊥ U) L` は、次の長さです。
- 分子：$L$ の結晶的な余輪体 $Z_f(L)$（整な $H^1_f$ の型）。
- 分母：類の中の、全部の結晶的な格子の $Z_f$ とのカップ積で消えるもの（`cupOrthogonal`）。

有理的には、ブロック・加藤により、$H^1_f$ と、双対の $H^1_f$ は、ちょうど互いの零化域です。だから、この長さは**整な双対性の崩れ**を測っています。

評価の仕組み（`CupProductBound.lean` の docstring と主張を読んだ）は、キシン加群型の「持ち上げのイデアル」です。
- $z^a\in J_0(i)$、ただし $(p-1)a\le e(\omega+\kappa)$（`liftIdealExponent_spec`）。
- 不分岐で $p\ge5$ なら、跳びが $(p-3)(s+t)$ 以下のとき $p^sE^t\in J_0(i)$（`killsCokernel_of_isUnramified`）。

費用は「跳びの高さ$/(p-3)$」の程度です。$v_p((2b)!)\approx 2b/(p-1)$ は、その整数版です。

**三つの場合**（`normLength_dualDefect_le_of_crystallineSizes`、`CrystallineCocycles.lean:423`。証明を読んだ）。記号は $v=\mathrm{crys}_p$、$K=\lfloor2v/Q\rfloor$、$Q=kt$ です。

| 場合 | 道 | 条件 | 費用（指数・欠損） |
|---|---|---|---|
| (i) $p\le Q$ | `LettersReadThick.hasCupExponent_of_le` → `hasCupExponent_sparse_thick` | 図は分岐してよい（$e\le h$）。符号は一定。太い文字が $z\mapsto z^p$ に沿って疎 | 指数 $10^4K(\lfloor\log_ph^3\rfloor+1)$ |
| (ii) $p>Q$、$v\ge h^3$ | `CrystallineSizes.hasCupExponent_of_cube_le` → `hasCupExponent_any_pattern` | 不分岐、$7\le p$ | 指数 $10^4Km$ |
| (iii) $p>Q$、$v<h^3$ | `normLength_dualDefect_le_of_noMultipleNear` → `dualDefect_eq_zero_and_dualDefect_le` | 不分岐、$5\le p$。$p$ は $0,\pm a$ の近くの整数を割らない。高さの条件 $a+W+\eta\le(p-3)\cdot2(v+1)$ | 低い跳びが無ければ $0$。あれば $11f\bigl(\mu(2(v+1)+1)+\mathrm{rank}(W+1)\bigr)$ |

まとめた形は $y\ge10^5\bigl(\mathrm{rank}\cdot K\cdot m+\mu v\bigr)$ です。$v=0$ なら $y=0$ です。

$\lambda_p$ への換算は `crystalline_bound_le_defectBound` です（`CrystallineDefectData.lean`。読んだ）。$10^5(\cdots)\le3\cdot10^5\rho mv/(kx)\le10^6\rho m(b\,v_p(M)+v)/(kx)$ です。結晶の計算に要るのは $3\cdot10^5$ だけで、$10^6$ は丸めです（docstring にもそう書いてあります）。

**カップ積の指数 $3r^2(N+1)^2+150(\eta+W+1)$** は、レベルの素数（tame）の場合のものです（`hasCupExponent_of_isTameType`、`CupOrthogonalityBounds.lean:462`。証明を読んだ）。
- tame な図を使います：$e=\mathrm{lcm}(p^i-1)_{i\le r}\le p^{r^2}$。
- $\kappa=r^2(N+1)^2$ と、`differentBound` $\le1$ から出ます。
- 仮定は $p>b+6(W+\eta)+r^2(N+1)^2+2$ です。

**「導手を割らない素数は 7 以上」の使われ方**（`eventually_exists_lettersReadThick`、`CrystallineLetters.lean:76`。証明を読んだ）。分け方は「$p\mid N_{\mathrm{cyc}}$ か否か」です。
- $p\nmid N_{\mathrm{cyc}}$ のとき：図は不分岐で、$7\le p$。$7\le p$ は、$\mathrm{primorial}(7)\mid q_0\mid N_{\mathrm{cyc}}$ から出します（`CrystallineDefectData.lean`）。
- $p\mid N_{\mathrm{cyc}}$ のとき：$p\le Q$ で、太い素点の符号は一定です。符号が一定なのは、b 素点がすべて $q_0$ を法として $-1$ の類にあるからです（`cmSign_eq_of_mem_bPlaces`）。疎であることは `notMem_bPlaces_of_short_arc` から出ます。

$7\le p$ が要る所は次のとおりです。
- `cutSizes_of_isUnramified`：$K\cdot7\le K\cdot p$。
- `hasCupExponent_any_pattern`。
- $5\le p$ は `killsCokernel_of_isUnramified`（$p-3$、$p-2>0$ とルジャンドルの式）と、FewLowJumps の 10 補題。

### 2.2 整な p 進ホッジ理論の、どの部分が、どの素数のためか

**良いひねりの閉包に入る Lib/PadicHodge**（`depgraph`、`exists_mFoldTwist_hasDenominatorsLe` から、全部の辺）。

| フォルダ | 閉包の宣言数 | 主な入口 |
|---|---|---|
| Kisin | 391 | 局所の欠損の核（260 は欠損専用）、`CrystallineDuality`（GalLattice、InClass） |
| PeriodRings | 288 | 核、PadicComparison（存在の側の比較定理） |
| KummerCharts | 156 | 核。`exists_kummerChart` は CrystallineLetters と PadicComparison からも使う |
| Crystalline | 120 | 核（Hodge–Tate の跳び、Tate–Sen） |
| BlochKato | 27 | 核（$Z_f$ の階数 = $\mathrm{rank}\,L$ + 負の跳び） |
| CrystallineRegularity | 26 | 核 |
| Characters | 44 | **ガロア表現の側**（局所条件のひねり、`PolyKillsAt`、avatar） |
| Limit | 24 | **ガロア表現の側**（`Lib.GaloisRep.Main.TraceLimit`：トレースの極限の結晶性） |
| HeckeAvatars / PeriodRatios | 7 / 10 | avatar（D の当てはめも使う） |

New の側は Lifting 471、LocalLoss 62 です。

**四つの出口の閉包**（$p$ の種類ごと）。

| 出口 | 担当する素数 | 閉包 | 固有の部分 |
|---|---|---|---|
| `hasCupExponent_of_isTameType` | レベルの素数（$p>$ 重さ、tame） | 1,664 | 72（TameChart 系 38、ClassField.Places.TameInertia 17） |
| `dualDefect_eq_zero_and_dualDefect_le` | $p>Q$、$v<h^3$（$p>2b$ を含む） | 1,669 | 73（FewLowJumps 18、DeepConstantBounds 14、FittingIdeals 13） |
| `hasCupExponent_any_pattern` | $p>Q$、$v\ge h^3$ | 1,656 | 7 |
| `hasCupExponent_sparse_thick` | $p\le Q$ | 1,657 | 8 |
| 四つ全部の共通部分 | — | **1,569** | Kisin 368、KummerCharts 156、PeriodRings 287、Crystalline 108、BlochKato 18、Lifting 260（KisinOrders 61、SidePoints 52、SafeMoves 41、ScaledCupPairing 31、CupProductBound 28、HodgeExpansion 22、ExponentLattices 18） |

any と sparse は、カット格子の部品（CutLatticeBounds 37、LongGap 22、CutExponentBounds 12 など）を共有します。この部品は tame の道でも generic の道でも使いません。これを合わせて約 93 宣言です。

**フォンテーヌ・ラファイユの範囲を仮定したら、何が要らなくなるか。**
- 要らなくなるもの：(i)・(ii) の道（約 93 宣言）、`LettersReadThick` の小さい $p$ の条項、プライム三角形の円分の損（$h=0$ になる）。
- 要るまま：キシン加群の核（約 1,570）。$p>2b$ の損失 $0$ も、核を通る `dualDefect_eq_zero_and_dualDefect_le` で示しているからです。
- フォンテーヌ・ラファイユ加群の理論は、リポジトリにありません。それで核を置き換えれば、数学としては易しい議論になります。それでも、新しい理論を一つ形式化することになります（推測）。

**キシン加群は、どの $p$ でも使う作りです。**場合分けは、出口の補題の段だけにあります。核の中の補題には、$5\le p$ / $7\le p$（不分岐の図の定数）と、$3\le p^{l}$ の形の条件しかありません。

**$p=2$。**Lib/PadicHodge には $p\ne2$ も、$p=2$ の場合分けもありません。小さい $p$（2、3、5、7 を含む）は、いつも導手を割ります。だから (i) の道（分岐した図、符号は一定）に行き、$5\le p$ を要る補題は通りません。

### 2.3 ガロア表現の存在と整合性

- 次の三つは、どれも `[ThePrime ℓ]` だけで、$\ell$ に条件がありません（主張を読んだ）。
  - `sphericalCompat_std`（AllRanks:458）
  - `exists_rep_of_cuspidal_type`（SeedRepresentation:819）
  - `Attached.local_global_of_eigencharacter`（IwahoriCompatibility:449）
- 内容は次のとおりです。
  - `IsCompatibleAt`：球的な素点で「不分岐または結晶的、跳びは $\kappa$、ヘッケ多項式がフロベニウスを殺す」。
  - 原 $p$ のイワホリ固有の素点（$\ell$ の上を含む）：`local_global_of_eigencharacter` が「有限型（$\ell$ の上では潜在的に結晶的）、跳び、$\prod(X-\iota\xi_i(x))$ が殺す」を与えます。
  - `PolyKillsAt` は、$\ell$ の上ではヴェイユ・ドリーニュ表現（モノドロミーなし）の言葉です（LocalConditions:107）。
- **$\ell$ がレベルを割るとき**、良いひねりの局所の場合分け（`IsSummandClass` の `h_type`）は「tame な型で $p=$ レベルの素数」か「結晶的」です（`normLength_dualDefect_le_of_isSummandClass`。証明を読んだ）。前者の仮定は三つです。
  - 完備化の群が $G_p$ 全体（`mem_range_of_modEq_one`：$p_i\equiv1\bmod N_{\mathrm{cyc}}$）。
  - $p_i>$ 窓 $+6(4t+\eta)+r^2((r+t)r+1)^2+2$（`h_large`、データの大きさの比べ）。
  - 惰性は型の多項式で殺される（`isTameType_atLevelPrime`）。
- つまり、**レベルの素数を、tame な型の「フォンテーヌ・ラファイユ的な範囲」に入るほど大きく選んでいます。**小さい素数がレベルを割る場合は、そもそも起きない作りです。
- **$b\,v_p(M)$ の出どころ**は `two_mul_tame_exponent_le_defectBound` です（証明を読んだ）。定数の指数の 2 倍を、`D.le_of_hasLogBound`（大きさの比べ）で $10^6(m/k)b/t$ 以下と見積もっています。$b$ は数学から出てくるのではなく、丸めです。
- 小さい $\ell$ のための特別な議論は、存在の側には見つかりませんでした。

### 2.4 セルマー群、類体論、円分体

- **$\mathrm{sel}_p=(4f+3)r\,v_p(N_{\mathrm{GL}})$** は `IsConjSelfDualWithInertiaBounds.eventually_exists_selmerDatum` から出ます（`Twisting/MainSummands.lean`。主張と証明の骨格を読んだ）。$\beta_T$ は二つの項の和です。
  - 大域の項 `congruenceTerm`（$\mathrm{Hom}_G(W,W^{*c})$ の長さ）が $\le\mathrm{rank}\cdot v_p(N_{\mathrm{GL}})$。
  - $p_0p_1$ の上で $p$ と素な素点の局所の項が $\le(4f+2)\mathrm{rank}\cdot v_p(N_{\mathrm{GL}})$。
  
  $p$ の上の素点は、局所の項に入りません。結晶的な関係（$Z_v$ = `crysCocyclesAt`）として入り、その階数をブロック・加藤で数えます（`sum_finrank_Z_le`）。$\ell$ について一様です。惰性の元のスカラー $\zeta$ で $\zeta^2-1$ が単数、という条件を使いますが、$p=2$ も除いていません。
- **$\eta_p$ の $t\,v_p(h_{\mathrm{odd}})$ と $t(4(N_{\mathrm{cyc}}+t+3)^{27}\log2+\log h_E)$** は `New.exists_length_shaOdd_le` から出ます（`Lib/Cyclotomic/Kolyvagin/OddSha.lean:662`。主張を読んだ）。
  - 一つの整数 $X\le2^{4(N+t+3)^{27}}h_E$ があって、**すべての素数 $\ell$** と $e<t$ について $\mathrm{length}(\mathrm{shaOdd})\le v_O(X)$ です。
  - 流れは、Voronoi（ねじれたスティッケルベルガー和）→ Stickelberger（ヤコビ和）→ Kolyvagin 系です。
  - 「Odd」は複素共役でのマイナス部分です。$\ell=2$ も含みます。
- **$\eta_p$ の残り**は $8ft\,v_p(N_{\mathrm{GL}})+2v_p(N_{\mathrm{GL}})+((4t+1)(\Delta/2)^{22}+\Delta/2)v_p(N_{\mathrm{GL}})$ です。最後の項は、プライム三角形（Taylor–Wiles の補助素点）の費用です。
  - `exists_taylorWilesPlaces_hasRootChain` の分離 $\Delta/2\cdot h$ と、全損 $(\Delta/2)^{22}h$ から来ます。
  - $h$ は `cyclotomicLossExponent` で、$p\le\text{閾値}$ なら $v_p(N_{\mathrm{GL}})$、それ以外は $0$ です。
  - $p\nmid N$、$a<p-1$ なら $\mathrm{cyc}(\gamma)^a-1$ は単数です（`one_mem_cyclotomicPowerDifferenceIdeal`）。
  - **ここが、セルマー側で唯一の「小さい素数」の場合分けです**（`hy : p ≤ y^2 ∨ h = 0`）。この対応は、docstring と定義から読みました。
- **$p=2$**：`four_dvd_cyclotomicChar_sub_one`（PrimeTriangles/EvenClasses.lean:136）の `eq_two_or_odd'` だけです。$p=2$ では $\mu_{5040}\supset\mu_4$ から $4\mid\mathrm{cyc}-1$ を出し、奇の $p$ では $2$ が単数であることを使います。
- 局所の双対、グリーンバーグ・ワイルズ、TaylorWiles.lean、LocalDuality にも、係数の素数についての条件は見つかりませんでした（集計による）。

### 2.5 素数についての仮定の集計

定理と補題の主張（`:=` の前）を、正規表現で数えました。道具は `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/hardB/primeconds.py` です。条件が重なる定理は、二度数えています。

| フォルダ | 定理 | 条件なし | 条件の内訳 |
|---|---|---|---|
| Lib/PadicHodge（PeriodRings 162、Crystalline 76、CrystallineRegularity 27、BlochKato 25、KummerCharts 96、Kisin 247、Limit 13、Characters 41、HeckeAvatars 6、PeriodRatios 10） | 703 | 701 | 係数の素数の条件は 0。2 件は補助の補題の互いに素（`isUnit_geom_sum`、`dvd_of_dvd_prime_pow_mul`） |
| New/GoodTwists/Lifting | 347 | 302（87%） | NoMultipleNear 24、$5\le p$ 14、$7\le p$ 8、$3\le p$ 6、$X<p$ 6、互いに素 3 |
| New/GoodTwists/LocalLoss | 27 | 20 | $X<p$ 6、NoMultipleNear 3、$p\le Q$ 2、$7\le p$ 2 |
| Lib/GaloisRep（Main、LocalGlobal、BaseChange、Pseudocharacter、QuadraticDescent、TaylorWiles） | 520 | 516 | 係数の $\ell$ の条件は 0（当たった 4 件は shaOdd の誤検出か、別の素数） |
| Lib/ClassField | 833 | 818 | 15 件は補助・レベルの素数の互いに素や「$q$ が奇素数」（例：`artin_reciprocity_cyclotomic`） |
| Lib/Cyclotomic | 126 | 126 | なし |

$p\ne2$ を仮定する定理は、どこにもありません。

### 2.6 小さい素数で、粗い評価はできるか

- 予算は $\Pi\le\mathcal{B}=fa(\log b)^3/(mk)$ です。$a=xb$、$m\le2\sqrt x$ を入れると、結晶の分に許されるのは $\log C_{\mathrm{crys}}\lesssim b(\log b)^3/(1.6\cdot10^7)$ です（概算）。今は $\log C_{\mathrm{crys}}\approx2b\log b$ なので、$(\log b)^2/\text{定数}$ の余裕があります。
- 素数ごとの費用を、$p$ によらない $c\,b$ にすると、$\sum_{p\le y}c\,b\log p\approx c\,b\,y$ になります。だから、許されるのは $y\lesssim(\log b)^3/(1.6\cdot10^7c)$ までです。$p\le2b$ 全体（$\sum\log p\approx2b$）では $\approx2cb^2$ で、まったく足りません。
- したがって、$(\mathrm{polylog}\,b,\,2b]$ の素数では、費用は $(b/p)\cdot(\log b)^2$ 程度に減っていく必要があります。これは「高さ$/(p-1)$」の形で、整な理論（キシン型）が与える形そのものです。
- 「整な構造を使わず、$p$ の冪で割るだけ」という議論は、成り立ちません。欠損が有限であることは有理的なブロック・加藤から分かりますが、**冪の大きさを明示的に与えるのは、整な比較の定理だけ**だからです。粗い評価にも、何らかの整な理論が要ります。今の $\mathrm{crys}_p$ は、すでに、$p$ によらない一つの粗い議論の出力です（$v_p((2b)!)$ という過大評価を使っています）。

## 3. 「難しい素数の分を、外に分ける」案

宣言の数は、`exists_mFoldTwist_hasDenominatorsLe` の閉包から、その宣言を禁じた時に消える数です（道具は `exits.py`、同じ作業用フォルダ）。

**案 A：局所の欠損の評価を、丸ごと仮定にする。**
- 分けるもの：`normLength_dualDefect_le_of_isSummandClass`（D なしの形）。
- 主張の形：$p$、開部分群 $\Gamma\subset G_p$、跳びが窓 $[-\eta,\eta]\cup\pm[a,a+W]$ に入る結晶的な格子 $L$（または、$p>$ 重さ の tame な型）について、$\mathrm{normLength}(\mathrm{dualDefect})\le[G_p:\Gamma]\cdot\mathrm{rank}\,L\cdot C\cdot(\mathrm{crys}_p\ \text{または定数})$。
- 消えるもの：**805**（Lifting 470、Kisin 260、LocalLoss 29、KummerCharts 18、PeriodRings 15）。
- 障害：これは難しい素数だけでなく、全部の素数を外に出します。文献にそのままの明示的な定理があるかは未確認です（Lean の注釈は Iovita–Marmora、Gao–Liu、Čoupek–Gazaki–Marmora を挙げています）。
- 確かさ：数は確か。数学としての妥当性は、人の判断が要ります。

**案 B：損失が正の素数の道だけを仮定にし、$p>2b$ は証明に残す。**
- 分けるもの：(i)・(ii) の道。
- 消えるもの：**93**。$p>2b$ が核を全部使うからです。
- 確かさ：高い。**効き目が小さいので、勧めません。**

**案 C：tame（レベルの素数）だけを仮定にする。**消えるもの 46。tame の道は核を共有するからです。

**案 D（外に分けるのではなく、整理）：$\lambda_p$ の $b\,v_p(M)$ を、tame の定数 $\cdot\,v_p(M)$ に替える。**
- そうすると、$\Pi$ の主な項 $f\frac mk b\log M$（$\approx21b\log b$）が消えます。残るのは $\log C_{\mathrm{crys}}\approx2b\log b$ です。
- 大きさの次数（$f\frac mk b\log b$）は変わりません。定数が約 1/10 になります。
- Lean では、`defectBound` と `two_mul_tame_exponent_le_defectBound` を書き直せば足りるはずです（推測。試していません）。

**案 E：フォンテーヌ・ラファイユで、$p>2b$ を別に証明し、核は小さい素数専用にする。**
- 理論がリポジトリに無いので、新しく書く必要があります。
- 核（約 1,570）は、小さい素数のために残ります。全体は減りません。
- 意味があるのは、案 A と組んで「小さい素数は仮定、大きい素数は FL で」とする時だけです。

**この側からの結論。**今の作りは「一つの整な議論で、全部の素数を一様に扱い、損失が素数の大きさに応じて自然に変わる」型です。「難しい素数のときだけ議論が大変になる」型ではありません。大変さは、どの素数でも同じ核にあります。だから、難しい素数の分だけを切り出しても、易しい側はほとんど小さくなりません。

## 4. 人に聞くこと

1. $p\le2b$ での整な双対性の崩れが、ランクあたり $\approx2b/(p-1)$ 程度、というのは、数学として期待どおりの大きさか。もっと小さいはずなら、$\mathrm{crys}_p$ は大きな過大評価です。
2. 案 A のように、局所の欠損の評価を仮定にする整理を、受け入れるか。受け入れるなら、仮定の主張は文献のどの形に合わせるか。
3. $b\,v_p(M)$ を tame の定数に替える整理（案 D）を、勧めてよいか。
4. レベルの素数を、重さより大きく、$\equiv1\bmod N_{\mathrm{cyc}}$ に選ぶ、という設計を、解説で「小さい素数がレベルを割る場合を避けるため」と書いてよいか。
5. b 素点の設計（$q_0$ を法として $-1$、疎）は、小さい素数（$p\mid N_{\mathrm{cyc}}$）の符号と疎さのためにも使われています。ただし、疎さは定理 C のほかの所（`notMem_bPlaces_of_two_partners`、HeckeValues と Sharpness、計 23 の利用者）でも使われます。どちらを主な理由と見るか。

## 5. 確かでない所

- **2.1**：`crystallineLoss`、`CrystallineSizes`、三つの場合の補題、`CupOrthogonalityBounds` の四つの出口、`killsCokernel_*` は、主張と証明を読みました。`liftIdealExponent_spec` と核の中（Kisin、SafeMoves など）は、docstring と主張だけです。「損失＝整な双対性の崩れ」という解釈は、定義からの私の読みです。
- **2.2**：宣言の数は `depgraph` の「全部」の辺（証明の中の依存を含む）で数えました。別の見方では変わります。FL 理論での置き換えの大きさは推測です。
- **2.3**：存在の側の三つの定理は、主張だけ読みました。結晶的な素点の上で $p\nmid$ D の補助レベル $N$ となることは、確かめていません。
- **2.4**：$\mathrm{sel}_p$ の分解は、MainSummands の証明の骨格を読みました（局所の項の評価の中身は未読）。$\eta_p$ の $(\Delta/2)^{22}$ の項とプライム三角形の対応は、docstring と定義から読みました。シャの評価は主張だけです。
- **2.5**：正規表現による機械的な集計です。型クラスに隠れた条件（例：`CMFieldWithRoot5040` が小さい素数を導手に入れること）は拾えません。誤検出は、目で見た数件だけ除きました。
- **2.6**：予算の比べは、文書の $a=xb$、$m\le2\sqrt x$ と、$\log M\approx21\log b$ を使った概算です。
- **Lean では何も試していません。**作業用フォルダ `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/hardB/` に、集計の道具（`primeconds.py`、`exits.py`、`clos.py`、`moddoc.py`）を置きました。汎用に使えそうなら、`study/tools` に移す候補です。
