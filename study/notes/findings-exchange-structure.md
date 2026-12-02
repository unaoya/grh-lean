# 交換の恒等式のまとまり（New/Exchange）の構造：出口から

文章はすべて Claude が作成した。人間は全部は理解していない。著者：Naoya Umezaki、Claude。調査はサブエージェント（Opus）による（2026-12-02）。

対象：`grh-snapshot/`（印 snap-20261202-6）。依存のデータは `study/data/grh-snapshot/decls.*.tsv`。
場所の行は、ソース（`grh-snapshot/src/`）を grep した宣言の行。データの表の行は docstring の始まりなので、数行ずれる。
文字：素数は $p$。この文書では、Lean の添字の型 `p`（`p ⊕ a ≃ m` など）は `p` と書いて区別する。$E$ は CM 体（`CMType E`、`WeilData E`）。$W,V,V'$ はエルミート空間（`Space E n s` などで、`s` は無限素点の符号）。$q=\mathrm{negCount}\,s$ は負の符号の数。$\mathfrak m$ は法（`Modulus E`）、$S$ はその素点の集合。$\nu$ は $[U(1)]$ の指標（`AutChar E`）。

道具：
- `study/tools/cluster_deps.py`。まとまりの表は `study/tools/exchange-clusters.json`。
- `study/tools/data_dependence.py`。入力は `study/tools/data-dependence-exchange.json`。出力は `study/data/grh-snapshot/data-dependence-exchange.{md,tsv}`。

## 結論（25 行以内）

1. 出口は二つの主張と、その一つの特別な場合。
   - `exchange_identity`（`New/Exchange/TheoremForPartners.lean:1154`）。下界の OneSquare が使う。
   - 定値空間の類和の形 `exists_classSum_eq_thetaIntegral_up_to_scale`（`ExplicitMatching/DefiniteExchange.lean:883`）。下界の CarrierFormExchanges が使う。
   - その $m=2e$、$V'=0$ の場合 `exists_mul_stdClassSum_modKernelStdSpace_eq_one`（`FirstExchange.lean:32`）。下界と良いひねりの両方が使う。
2. 外から使われる宣言：下界 23、良いひねり 6。両方が使うのは 1 つ。宣言を使うファイルは、下界 6、良いひねり 1（`import` だけなら下界 13、良いひねり 2）。
3. D（`New.Data`）にも、Exchange 以外の New にも依存しない。D を取る宣言は 0 で、閉包 4,481 宣言の中の New は Exchange の 359 宣言だけ。交換の恒等式は一般の設定で述べてあり、D から仮定を確かめるのは使う側である。
4. 定数は「$\exists K>0$、$(\mathfrak m,\nu,\chi)$ ごとに $\exists c\ne0$、$|c|^2=K\cdot L_*(\mathrm{gap})$」の形。$c$ は $\alpha,\alpha',\Phi,\Psi,g$ の前に取られていて、それらに共通。$K$ の値は式で与えていないが、使う側も値を要らない。
5. $L$ 値の入口は、平面を一枚除く段の $|\gamma|^2L_*(e)=\mathrm{planeSize}\cdot L_*(e+1)$（Lib の、定数項がテイト積分になる定理から）。塔の頂上と等階数の周期では、$L_*$ は正規化として出る。
6. 証明は 7 段（2 節）。局所の段は二つ（法から局所へ、有限素点 $S$ での「標準データが生成する」）と、無限素点での構成（RealVectors、NegativeIndices、ConeImage の解析）。大域の段は、塔の頂上の展開、平面を除く降下、等階数の周期。積公式は出てこない。
7. 18 ファイル 9,446 行は 9 のまとまりに分かれ、まとまりの間の依存は一方向。今のフォルダの (直下) ⇄ ExplicitMatching の読み合いの原因は、`FirstExchange`（直下）→ `DefiniteExchange` → `TheoremForPartners`（直下）という並び。
8. 主題の外：`DeterminantProducts/`（369 行）と `PeriodAtOne`（305 行）。逆に、`LowerBound/Exchange/`（1,729 行）と `CarrierClassSumIntegral`（509 行）は Exchange と Lib だけで書けている。
9. 上界のシーソー恒等式との比較：形が対応するのは `exchange_identity` ではなく、下界の OneSquare（「上ってから下る」と「下ってから上る」）である。New の道具は共有していない。
10. 整理の候補 上位 5（8 節）：(1) ゴールのファイルと `TheoremForPartners` の分割、(2) 主題の外のものを出す、(3) `FirstExchange` の定数の性質の落とし方、(4) 使い道で付けた名前と名前空間、(5) 出口ごとの文字の向きと、同じものの二つの名前。

## 読んだ範囲

| 対象 | 読み方 |
|---|---|
| `TheoremForPartners` | 冒頭の注釈。`exchange_identity`、`exchange_theorem`、`exchange_of_matches`、`exists_standardExchangeAt_of_even_rank`、`ramifiedThetaIntegral_eq_smul_of_areMatched`、`thetaIntegral_eq_mul_of_standardExchangeAt`、`exists_normalizedEqualRankPeriod_eq_const`、`exists_normalizedEqualRankPeriod_sq_eq` の末尾は、主張と証明。そのほかの EqualRankValue の補題は主張だけ |
| `RemovingPlanes` | 470 行以降（`removePlaneVector` から `exists_standardExchangeAt_removePlanes` まで）は主張と証明。それより前は宣言の一覧と注釈 |
| `RealVectors` | `exists_standardExchangeAt_sum_of_realSlice` の主張と証明。ほかは一覧と注釈 |
| `LargeTriple` | `normalizedEqualRankPeriod`、`StandardExchangeAt`、`norm_sq_and_standardExchangeAt_of_periodIdentity` は主張と証明。ほかは一覧と注釈 |
| `EquivariantDifference`、`StableSpacesStandardData`、`VanishingDescends`、`ConeImage`、`NegativeIndices`、`MatchingPartners` | 冒頭の注釈と、主な定理の主張だけ |
| `DefiniteExchange` | `exists_twistedClassSum_comparison`、`exists_classSum_eq_thetaIntegral_up_to_scale`、`standardFrameDeterminantPoly_classSum` は主張と証明。ほかは一覧 |
| `FirstExchange` | 全部 |
| `PeriodAtOne`、`DeterminantProducts/*`、`Setup` | 注釈・定義・主張 |
| Lib | `FiniteTateIntegral` の `lValueProd`・`lValueProdInt`・`lSharp` の定義。`IsTameFor` の定義。`LargeSideConstantTerm`・`FunctionalEquation` の注釈 |
| 使う側 | `LowerBound/Exchange/OneSquare` の注釈と `exchange_identity` を使う所。`GoodTwists/Selmer/ClassSums:205–235`。`CarrierFormExchanges:200–235` |
| theoremA.tex | 4 章の 602–800 行（シーソーの定理と解釈、証明の概略の冒頭）だけ |
| 報告 | `SIMPLIFY_D_REPORT.md` の「交換恒等式」「出口1・2」「Lean との照合」「調べ2 の Exchange」「調べ3 の交換の各段」。`GUIDE.md`・`INDEX.md` の Exchange の行。`REPORT_D.md` は grep だけ。`AUDIT_D_REPORT.md` には Exchange の語が無い |
| 依存 | `depgraph.py` で閉包・直接の辺・使い手を数えた。`cluster_deps.py`、`data_dependence.py` を回した |

## 1. 出口の主張

**読み方：主張を読んだ（`exchange_identity`、類和の二つ、`FirstExchange` は証明も）。**

### 1.1 `exchange_identity`（`New/Exchange/TheoremForPartners.lean:1154`）

**設定**
- $W$ は `Space E n s`、$V$ は `Space E a t`、$V'$ は `Space E b t'`（`:938` 付近の `variable`）。

**仮定**
- $\sigma : b\sqcup a\simeq n$。つまり $\mathrm{rk}\,W=\mathrm{rk}\,V'+\mathrm{rk}\,V$。
- $\mathrm{negCount}\,s=\mathrm{negCount}\,t+\mathrm{negCount}\,t'$。
- $|a|=|b|+2\,\mathrm{gap}$。
- `ExchangeRange s μ`（`Setup.lean:53`）：$2q+2\le|n|$、かつすべての $\tau$ で $|n|\le2\mu_\tau+2q$。
- $v\in$ `PairFock E t' s` は Schwartz（`IsSchwartzVector`：Fock の積率がすべて有限）。

**結論**
$$\exists K>0,\ \exists x\in\mathrm{PairFock}(s,t)\text{ Schwartz},\ \forall(\mathfrak m,\nu,\chi)\text{ with }\mathrm{IsTameFor}\,\mathfrak m\,\nu\,\mu\,\chi,\ \exists c\in\mathbb C,$$
$$c\ne0,\qquad |c|^2=K\cdot\mathrm{lValueProd}(S_{\mathfrak m},\nu,\mathrm{gap}),$$
さらに、次の三つを満たすすべての $\alpha,\alpha'$、$\Phi$、$\Psi$ について、すべての $g\in U(W)(\mathbb A)$ で下の等式が成り立つ。
- $\alpha,\alpha'$ は $\alpha.\mathrm{spaceChar}(|a|)\cdot\alpha'.\mathrm{spaceChar}(|b|)=(\nu.\mathrm{baseChange})^{-1}$ を満たす。
- $\Phi : M_{a\times n}(O/\mathfrak m)\to\mathbb C$、$\Psi : M_{n\times b}(O/\mathfrak m)\to\mathbb C$。
- `AreMatched ⊤ σ χ Φ Ψ`。

$$\int_{[U(V)]}\theta^{W,V}_{\mathrm{rankTwist}\,\nu^{-1},\,\alpha}\bigl(x\otimes\Phi\bigr)(g,h)\,dh\;=\;c\int_{[U(V')]}\theta^{V',W}_{\alpha',\,\mathrm{rankTwist}\,\nu^{-1}}\bigl(v\otimes\Psi\bigr)(h,g)\,dh .$$

**記号**
- $\mathrm{rankTwist}\,\nu^{-1}\,n=\nu^{-1}\upsilon^{\lfloor|n|/2\rfloor}$。
- `modDatum`：$\Phi$ を $\mathfrak m$ の素点に置き、ほかの有限素点では真空にする。
- `IsTameFor`（`Lib/ClassField/HeckeCharacter/TameModulus.lean:336`）は次の三つ：$\mathfrak m\ne(1)$；$\nu$ は重さ $\mu$ で、馴分岐の部分 $\psi_w$ が「$\psi_w\ne1\iff w\mid\mathfrak m$」を満たす；$\chi=\prod_{w\mid\mathfrak m}\psi_w$。
- $\mathrm{lValueProd}(S,\nu,e)=(\prod_{w\in S}q_w)^{e^2}\prod_{z=1}^{e}|L^S(z,\nu)|^2$（`Lib/SiegelWeil/Tower/FiniteTateIntegral.lean:56`）。$L^S$ は、$S\cup\bar S$ の外の、基底変換のオイラー積。

**定数の扱い（7.3 の三つの調べ）**

| 量 | 生まれる所で、式か | 使う所で要るもの | 途中で落ちるか |
|---|---|---|---|
| $K$ | $K=\mathrm{period}/\mathrm{denominator}$（`exchange_theorem`、`:1071`）。分母は塔の因子の積（`periodExchangeScale`$^{-2}$×各平面の $\mathrm{planeSize}/|\mathrm{vacuum}|^2$）で、各因子は定義で与えられている。$\mathrm{period}$ は等階数の周期の値で、式ではない（3 段の議論から出る正の数） | 正で、$(\mathfrak m,\nu,\chi)$ によらないこと。値は要らない | 落ちない。`exchange_identity` は $\mathrm{period}$、$\mathrm{denominator}$、ベクトル $z$ を捨てるが、使う側は誰も要らない |
| $x$ | 存在（RealVectors の隆起関数と、平面を除く錐積分から作る） | $\mathfrak m,\nu$ より先に決まること | 落ちない |
| $c$ | 証明の中では式の連鎖：$c=$`periodExchangeCoefficient`×各段の $\mathrm{vacuum}/\gamma$×円周の数×`adjointIntegralPhase`。主張では存在 | $c\ne0$、$|c|^2$ の式、$\alpha,\alpha',\Phi,\Psi,g$ に共通であること | 落ちない。7.3 の「同じ定数である」は、量化の順で主張に書いてある |

**$L$ 値の入口**
- `exists_planeExchange_size`（`RemovingPlanes.lean:484`）。
- Lib の `planeConstantTerm_eq_thetaLarge_cone_of_test`（`Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean:914`）が $|\gamma|=C\cdot L^\sharp(z+1)$ を出す。$L^\sharp(z)=|L^S(z,\nu)|\prod_{w\in S}q_w^{z-1/2}$。
- そこから $|\gamma|^2L_*(e)=\mathrm{planeSize}\cdot L_*(e+1)$ が出る（2 節の段 6）。

### 1.2 定値空間の類和（`DefiniteExchange.lean:796`、`:883`）

`exists_twistedClassSum_comparison`（`:796`）は、`exchange_identity` を $V=I_a$（標準の正定値空間）に当てはめたもの。
- 実ベクトルを行列式の積に移すために、比較の数 $\kappa$ を入れる（$\kappa=0$ でもよい）。
- 結論：$\exists K>0$、$\exists v,\kappa$；$(\mathfrak m,\alpha,\chi)$ ごとに $\exists c\ne0$、$|c|^2=K\cdot L_*$、そして次の等式。

$$\kappa\cdot\sum_{h}\frac{\theta^{W,I_a}(\ldots,\mathrm{stackedDetProd})(g,h)}{\#\mathrm{Aut}\,h}=c\int_{[U(V')]}\theta^{V',W}(\ldots,\mathrm{signedBlockDeterminantPoly})(x,g)\,dx .$$

`exists_classSum_eq_thetaIntegral_up_to_scale`（`:883`）は、これを $c$ で割ったもの。
- $\exists C\in\mathbb R$（**$0$ でもよい**。$C=|\kappa|^2/K$）があって、$(\mathfrak m,\alpha,\chi)$ ごとに $\exists c$ で、次の二つ。
- $|c|^2=C/\mathrm{lValueProd}(S,\alpha^{-1}\upsilon^{|b|+\mathrm{gap}},\mathrm{gap})$。
- $c\cdot(\text{類和})=\int_{[U(V')]}(\ldots)$。向きが 1.1 と逆である。

`exists_mul_stdClassSum_modKernelStdSpace_eq_one`（`FirstExchange.lean:32`）は、$W=I_m$、$V'=0$、$m=2e$ の場合。
- 結論：$\exists C\in\mathbb R$、$(\mathfrak m,\alpha,\chi)$ ごとに $\exists\gamma$ で、次の二つ。
- $|\gamma|^2=C/\mathrm{lValueProd}(S,\alpha^{-1}\upsilon^{m/2},m/2)$。
- $\gamma\cdot\sum_h\theta^{I_m,I_m}(\chi\circ\det,\prod_\tau\det^{k_\tau})(g,h)/\#\mathrm{Aut}=1$。
- （b）から $\gamma\ne0$、したがって $C>0$ が従うが、**主張には書いていない**（8 節）。

### 1.3 外から使われる宣言（使う側つき）

**読み方：依存のデータ（`cluster_deps.py` の 4 節と、手元の集計）。**

| 宣言 | 場所 | 使う側 |
|---|---|---|
| **両方** | | |
| `Rows.exists_mul_stdClassSum_modKernelStdSpace_eq_one` | `FirstExchange.lean:32` | 下界 `ComparisonOperator/CarrierFormExchanges`；良いひねり `Selmer/ClassSums` |
| **下界だけ（22）** | | |
| `exchange_identity`、`spaceChar_mul_spaceChar_eq_iff` | `TheoremForPartners.lean:1154`、`:928` | `LowerBound/Exchange/OneSquare` |
| `ExchangeRange`、`exchangeWeight` | `Setup.lean:53`、`:49` | OneSquare |
| `blockDeterminantRowFn`、`blockDeterminantColFn`、`areMatched_blockDeterminantFns` | `MatchingPartners.lean:61`、`:68`、`:78` | `LowerBound/Exchange/SquareLaw`、`CarrierClassSumIntegral` |
| `exists_classSum_eq_thetaIntegral_up_to_scale`、`blockSigns`、`posBlockEmb`、`posFockVector`、`realPairWeil_stackedDetProd`、`signedBlockDeterminantPoly` | `DefiniteExchange.lean:883`、`:91`、`:96`、`:164`、`:190`、`:146` | CarrierFormExchanges |
| `Rows.isRapid_modKernel` | `ExplicitMatching/ModifiedKernelDecay.lean:27` | CarrierFormExchanges、CarrierClassSumIntegral |
| `Rows.stackedDet` | `DeterminantProducts/StackedDeterminant.lean:23` | LineCoordinates、CarrierFormExchanges |
| `Rows.stackedDetProd`、`Rows.twoSidedSubst_stackedDetProd` | `TwoSidedSubstitution.lean:162`、`:170` | CarrierFormExchanges、LineCoordinates、FirstFactorBounds |
| `Rows.twoSidedSubst`、`Rows.modKernelStdSpace_embFin_mul` | `Substitutions.lean:21`、`:44` | FirstFactorBounds（前者は LineCoordinates も） |
| `Rows.firstColsCoord`、`Rows.inFirstCols`、`Rows.twoSidedSubst_firstColsCoord` | `TwoSidedSubstitution.lean:200`、`:154`、`:215` | LineCoordinates、FirstFactorBounds（**Exchange の中では使われない**） |
| **良いひねりだけ（5）** | | |
| `Rows.detKernel`、`Rows.detPeriod`、`Rows.detKernel_stdEmbFin_mul`、`Rows.detPeriod_eq_stdClassSum_sum`、`Rows.detPeriod_insert` | `PeriodAtOne.lean:60`、`:69`、`:138`、`:169`、`:269` | `GoodTwists/Selmer/ClassSums`（$z=1$ の $L$ 値の積分の測度） |

`import` はしているが宣言を使っていないファイル：
- 下界：`GridFirstColumns`、`PathData`、`Moduli`、`ThetaKernelEstimates`（→ `StackedDeterminant`）、`TriangleLifts`（→ `RemovingPlanes`）、`GluedLattices`、`ProductsSpan`、`HeckeRatioHeightBounds`。
- 良いひねり：`RowsFromEigensystems`（→ `StackedDeterminant`）。
- `StackedDeterminant` は `Lib.Speed` しか読まないので、これらの import は、ほかの道でも届くものを通しているだけと推測する（`import-use-unused.tsv` に載っている）。

## 2. 証明の骨組み（上から二層）

**読み方：第一層と第二層は主張と証明を読んだ（1 節の表のとおり）。第三層は主張か注釈だけ。**

第一層（`exchange_identity` → `exchange_theorem`、`:1071`）は、二つの部品を組む。
- `exchange_of_matches`（`:388`）：$S$ での対の関数についての交換。定数は「$C|c|^2=L_*(\cdot)\cdot r(z)$」で、$r(z)$ は**指標の関数として未知のまま**。
- `exists_normalizedEqualRankPeriod_eq_const`（`:878`）：$r(z)$ が指標によらない正の数 $C_0$ であること。

これに、段 1・2 を足す。段は七つある。

| 段 | 主張（名前、場所） | 数式 | 局所／大域 | 定数 | ファイル |
|---|---|---|---|---|---|
| 1 法から局所へ | `matchedLocalReduction_spec`（`TheoremForPartners.lean:973`） | $O/\mathfrak m$ 上の対の関数を、$\prod_{w\in S}O_w$ 上の、局所定数の対の関数に持ち上げる | 局所（中国剰余） | なし | TheoremForPartners |
| 2 指標の取り替え | `spaceChar_mul_spaceChar_eq_iff`（`:928`）、Lib の `pairTheta_twist` | $\alpha.\mathrm{sc}(p)\,\alpha'.\mathrm{sc}(q)=\nu_E^{-1}\iff\alpha\alpha'=\mathrm{rankTwist}\,\nu^{-1}$。両辺に同じ $\alpha(\det g)^{-1}$ が掛かる | 大域の指標の等式 | $c$ はそのまま | TheoremForPartners |
| 3 標準データ → 全ての対の関数 | `ramifiedThetaIntegral_eq_smul_of_areMatched`（`:265`）。中は `exists_equivariantLift_for_ramifiedThetaDifference`（`EquivariantDifference.lean:312`）と `match_mem_of_stdColDatum`（`StableSpacesStandardData.lean:187`） | 差 $\mathcal D\Psi=I_V(\Phi)-c\,I_{V'}(\Psi)$ は、$\Psi$ だけの線形写像で、$GL_n(F_S)$ に同変。その核は安定な空間で、標準データ $\mathrm{stdColDatum}\,\chi\,z$ を含むので、対の関数をすべて含む | 値は大域の関数。議論は $S$ での局所の表現論 | 同じ $c$ を保つ | MatchingPartners、StableSpacesStandardData、EquivariantDifference |
| 4 随伴の位相 | `adjointIntegralPhase_spec`（`:225`）、`thetaIntegral_eq_mul_of_standardExchangeAt`（`:343`） | $(V',W)$ と $(W,V'^-)$ を行き来する。$|d|=1$ | 大域の変数変換 | $c\mapsto c\,d$。$|c|$ は不変 | TheoremForPartners |
| 5 塔の頂上 | `exists_standardExchangeAt_sum_of_realSlice`（`RealVectors.lean:1072`）。中は `norm_sq_and_standardExchangeAt_of_periodIdentity`（`LargeTriple.lean:1273`） | $X=W_1\oplus H^{|b|}$、$V=V'\oplus W_1$ で、標準データについて $I_V=c\,I_{V'}$。$\mathrm{scale}^{-2}|c|^2=L_*(\mathrm{idx})\cdot r_{W_1}(v_1)$。頂上では $\mathrm{idx}=\mathrm{rk}W_1/2$ なので、$L_*$ は $r$ の分母と打ち消し合う | 大域（放物的な展開とフーリエ係数）。無限素点での構成（なめらかな Witt の定理、隆起関数）。NegativeIndices は無限素点で、負でない形でフーリエ係数が消えること | $c=$`periodExchangeCoefficient`（`LargeTriple.lean:1076`）。$\mathrm{scale}=$`periodExchangeScale`（`:1096`）$>0$ | NegativeIndices、LargeTriple、RealVectors |
| 6 平面を除く降下 | `exists_standardExchangeAt_removePlanes`（`RemovingPlanes.lean:652`）。一枚は `exists_standardExchangeAt_removePlane`（`:612`）、`removePlaneVector_spec`（`:574`）、`exists_planeExchange_size`（`:484`） | $|\gamma|^2L_*(e)=\mathrm{planeSize}\cdot L_*(e+1)$、$c_{\mathrm{down}}=c_{\mathrm{up}}\,\mathrm{vacuum}/\gamma$、$\mathrm{denominator}\mapsto\mathrm{denominator}\cdot\mathrm{planeSize}/|\mathrm{vacuum}|^2$ | 大域（等方直線での定数項＝テイト積分。$e<0$ の側は Poisson の向こうの双対錐） | 「$\mathrm{denominator}\cdot|c|^2=L_*(\cdot)\,\ell(\mathfrak c)$」の形を保ち、$\ell$ は段から段へ同じ（7.3 の手本） | RemovingPlanes（と、組み立て `exists_standardExchangeAt_of_even_rank`、`TheoremForPartners.lean:305`） |
| 7 等階数の周期の値 | `exists_normalizedEqualRankPeriod_eq_const`（`:878`）。部品は `_ne_zero`（`:603`）、`_sq_eq`（`:753`）、`exists_positive_..._const`（`:782`）、`_add_plane`（`:809`）、`_eq_of_signs_eq`（`:858`） | $r_Y(v)=|I(v)(1)|^2/L_*(\mathrm{rk}Y/2)$ は、$v$ をうまく取ると指標によらない $C_0>0$。理由は二つ。(i) $(J,J,0)$ と $(J,0,J)$ に段 3〜6 の交換（`exchange_of_matches`）を二度使うと $r^2=BC|\xi|^2$。(ii) $r=0$ なら消えることが平面に沿って下り（`RamifiedThetaVanishes.of_add_planes`、`VanishingDescends.lean:162`）、$(J,0)$ で矛盾する | 大域（$L$ の関数等式、錐積分の $z$ についての解析接続） | $C_0>0$ は存在。値は式でない。平面を足すごとに正の因子が掛かる | TheoremForPartners の EqualRankValue、ConeImage、VanishingDescends |

まとめ：$K=C_0/C$（$C$ は段 5・6 の分母）。段 7 は段 3〜6 の結論（`exchange_of_matches`）を、ランクの小さい場合に使っている。数学的には自分自身を使うブートストラップの形だが、Lean では、主張の中の $r(z)$ を未知の関数のまま一度閉じてから、それを定数にしている（循環ではない）。

### 2.1 既知の理論との対応（注釈の「Relation to the literature」のまま。文献は確かめていない）

- 全体（`TheoremForPartners` の注釈）：補い合うランクの群の上のテータ積分が、対の分岐データ上で、定数倍で一致する。$|c|^2$ だけが、計算していない因子を除いて、導手と $1,\dots,e$ での Hecke の $L$ 値で与えられる。自明な指標の場合は Siegel–Weil、ほかに $O(3),O(1)\to Mp(2)$ が知られている。関連：Snitz 2007、Erez 2024、Gan–Qiu–Takeda 2014（第二項の恒等式、Rallis の内積公式）。
- 段 6（Lib `LargeSideConstantTerm` の注釈）：等方直線に沿うテータ持ち上げの定数項の塔の性質（Rallis 1984 Thm I.1.1、ユニタリでは Wu 2013 Prop 3.1）。文献では持ち上げるのが尖点形式だが、ここでは指標で、データが分岐し、等方軌道がテイト積分として残る。それで $L$ 値が出る。テイト積分の $L$ 値は Tate の学位論文（`FunctionalEquation`、`FiniteTateIntegral`）。
- 段 5 の無限素点（`RealVectors` → Lib `IwasawaDecomposition`）：Witt の延長定理（First 2015、Dieudonné、Jacobowitz、Tits）。
- 段 3（`MatchingPartners` → Lib `Hecke/ClassSums`）：重みつきの類和（Shimura、Gross、Greenberg–Voight）。
- 定値の出口（`DefiniteExchange`）：第一項の恒等式と、行列式による調和多項式（GQT 2014、Kudla–Rallis 1994、Ichino 2004、Kashiwara–Vergne 1978、Böcherer–Schulze-Pillot 1991）。等階数 $2e$ の Rallis の公式（INDEX の CarrierFormExchanges の行：Li 1992、Yang 1997、Yamana 2014）。
- 正方形（`LowerBound/Exchange/OneSquare`）：シーソー（Kudla 1984）、Chan 2020、He 2005。
- `PeriodAtOne` → `GoodTwists/Selmer/ClassSums`：Katz 1978、Bertolini–Darmon 1996、Chida–Hsieh 2018、Tamagawa 1963（オイラー因子）。

## 3. 主題の切れ目

**読み方：依存の集計（`cluster_deps.py`）と、ファイル冒頭の注釈、第二層までの主張。**

### 3.1 まとまり（`study/tools/exchange-clusters.json`）

| まとまり | ファイル | 行 | 何を示す所か | 出口 |
|---|---|---:|---|---|
| X0 約束 | Setup | 82 | 言葉と文字の表、`exchangeIndex`、`ExchangeRange`、`ramifiedThetaIntegral` | 定義 |
| X1 対の関数（有限素点） | MatchingPartners、StableSpacesStandardData、EquivariantDifference | 1,956 | 対の関数、剰余類の切断、安定な空間は標準データで生成されること、差の同変性 | `match_mem_of_stdColDatum`、`exists_equivariantLift_for_ramifiedThetaDifference` |
| X2 塔の頂上 | NegativeIndices、LargeTriple、RealVectors | 3,003 | 放物的な展開、等階数の周期の取り出し、無限素点のデータ | `exists_standardExchangeAt_sum_of_realSlice` |
| X3 平面を除く降下 | RemovingPlanes | 699 | 符号と点の取り替え、平面を一枚ずつ除く | `exists_standardExchangeAt_removePlanes`、`exists_planeExchange_size` |
| X4 等階数の周期 | ConeImage、VanishingDescends | 704 | 錐積分の像、消えることが下りること | `exists_cone_preserving_ramifiedThetaIntegral`、`RamifiedThetaVanishes.of_add_planes` |
| X5 組み立て | TheoremForPartners | 1,204 | 段 1〜4 と 7、出口 | `exchange_identity` |
| X6 定値空間の類和 | ExplicitMatching の 2、FirstExchange | 1,124 | $V=I_a$ で、行列式の積を実データにする | `exists_classSum_eq_thetaIntegral_up_to_scale`、`exists_mul_stdClassSum_modKernelStdSpace_eq_one` |
| X7 行列成分の多項式 | DeterminantProducts の 3 | 369 | 行列成分の多項式、両側からの代入、積み重ねた行列式 | `stackedDetProd`、`firstColsCoord` |
| X8 行列式核の周期 | PeriodAtOne | 305 | $(I_n,I_n)$ の行列式核の類和と、素点を一つ足すときの $q$-Pochhammer の因子 | `detPeriod_insert` |

### 3.2 依存（直接の辺の数。$A\to B$ は「$A$ が $B$ を使う」）

- X1 → X0（4）
- X2 → X0（22）、X1（18）
- X3 → X0（13）、X2（5）、X1（4）
- X4 → X0（9）、X3（2）、X1（1）
- X5 → X2（41）、X0（21）、X1（9）、X3（6）、X4（4）
- X6 → X7（21）、X1（3）、X0（1）、X5（1：`exchange_identity`）
- X8 → X7（5）

輪は無い。X7 と X8 は交換の恒等式の閉包に入らない（`exchange_identity` の閉包は X0〜X5 の 11 ファイルだけ）。X8 は X7 だけを使う。

### 3.3 今の下位フォルダとの比べ

- 今の下位フォルダは `DeterminantProducts/` と `ExplicitMatching/` だけで、交換の恒等式の本体（X1〜X5、11 ファイル 7,566 行）は直下に平らに並んでいる。
- **(直下) ⇄ ExplicitMatching の原因**：直下の `FirstExchange` が `ExplicitMatching/DefiniteExchange` を読み、`DefiniteExchange` は直下の `TheoremForPartners`・`MatchingPartners` を読む。`FirstExchange` は定値の場合の系なので、`ExplicitMatching`（案では `DefiniteSpace/`）に入れれば解ける。
- `TheoremForPartners` は三つの主題を持つ：段 1〜4 の組み立て（`ExchangeCore`、`:82–421`）、段 7（`EqualRankValue`、`:457–910`）、出口（`ExchangeTheorem`、`:921–1200`）。
- `StandardExchangeAt`・`normalizedEqualRankPeriod`（`LargeTriple.lean:442`、`:437`）は X2〜X5 の全部が使う述語なので、X0 に置くのが自然。
- `adjoint…`（`TheoremForPartners.lean:90–255`）は段 4 の部品で、別のファイルに分けられる。

## 4. ゴールのファイルとサブディレクトリの案

**読み方：3 節からの提案。確かでない所は表の後に書く。**

| 今の場所 | 案の場所 | 理由 |
|---|---|---|
| `Setup` ＋ `LargeTriple` の `StandardExchangeAt`・`normalizedEqualRankPeriod` | `Exchange/Setup.lean` | 全段で使う述語 |
| `TheoremForPartners` の `ExchangeTheorem` 節（`exchange_theorem`、`exchange_identity`、`matchedLocalReduction*`、`spaceChar_mul_spaceChar_eq_iff`） | **`Exchange/ExchangeIdentity.lean`（ゴール）** | 外へ渡す主定理 |
| `ExplicitMatching/DefiniteExchange` の出口二つ ＋ `FirstExchange` の主定理 | **`Exchange/DefiniteClassSums.lean`（ゴール）** | 下界と良いひねりへの出口 |
| （取り込むなら）`LowerBound/Exchange/OneSquare` の出口 | **`Exchange/Squares.lean`（ゴール）** | 「上ってから下る＝下ってから上る」 |
| MatchingPartners、StableSpacesStandardData、EquivariantDifference、`ramifiedThetaIntegral_eq_smul_of_areMatched` | `Exchange/MatchedFunctions/` | 段 3（有限素点の表現論） |
| NegativeIndices、LargeTriple、RealVectors | `Exchange/TopOfTower/`（名前は案） | 段 5 |
| RemovingPlanes、`exists_standardExchangeAt_of_even_rank` | `Exchange/PlaneDescent/` | 段 6 |
| `TheoremForPartners` の `ExchangeCore`（`exchange_of_matches`、随伴） | `Exchange/StandardExchange.lean` か `PlaneDescent/` の上の一ファイル | 段 3〜6 の組み立て。段 7 が使う |
| ConeImage、VanishingDescends、`EqualRankValue` 節 | `Exchange/EqualRankPeriod/` | 段 7 |
| `ExplicitMatching/*`、`FirstExchange` の残り | `Exchange/DefiniteSpace/` | 定値の場合の明示 |
| `LowerBound/Exchange/SquareLaw`、OneSquare の残り | `Exchange/Squares/`（取り込むなら） | 下の 4.1 |
| `DeterminantProducts/*` | 外へ（5 節） | 主題が固有でない |
| `PeriodAtOne` | 外へ（5 節） | 交換を使わない |

サブディレクトリの間の依存は、MatchedFunctions ← TopOfTower ← PlaneDescent ← (StandardExchange) ← EqualRankPeriod ← ゴール、の一方向。DefiniteSpace と Squares はゴールの後に来る。3.2 の辺の向きと合う。

### 4.1 `LowerBound/Exchange/`（交換の正方形）との関係

- OneSquare・SquareLaw（1,729 行）は、D を使わず、ほかの LowerBound も使わない。閉包の中の New は、New.Exchange と自分だけ。名前空間もすでに `New.Exchange`。
  - OneSquare は、`exchange_identity` を $W=U_1\oplus U_2$ に当てはめ、核を $U_1$、$U_2$ の核の積に分けて、持ち上げの正方形として読み直したもの。
  - SquareLaw は、有限環の上の対の関数の線形代数。
  - **下界の設定への当てはめではなく、交換の恒等式の一般の系**である（読み方：注釈と依存）。SIMPLIFY_D_REPORT も「出口1 四角形」と呼んでいる（報告による）。
- 下界からの使い手：Chain/ChainNorms、AuxiliaryForms/Turns・DiagonalTurns・FirstPath・GridFirstColumns・LastPath、Chain/PathData・TriangleLifts。
- 案：`New/Exchange/Squares/`（SquareLaw）と、ゴール `New/Exchange/Squares.lean`（`one_square_identity_of_isEdgeFamily` など）に移す。そうすれば名前の重なりは消える。移さないなら、`LowerBound/Exchange` を `LowerBound/LiftSquares` のように、中身の名前に変える。
- 確かでない所：
  - OneSquare の比較の数 $\kappa$ は $0$ でもよく、下界で使うときに持ち上げの単射性で補っている（SIMPLIFY_D_REPORT による）。これは「一般の系」として外に出す形としては弱い。
  - 移すと、下界の 9 ファイルの import が Exchange に向く。下界の整理と同時にやる必要がある。

### 4.2 確かでない所

- `TopOfTower`、`PlaneDescent` などの名前は、主題の言葉としての案。たとえば「塔の頂上」は、放物的な展開で周期の恒等式に帰着する段。
- `EqualRankPeriod` は `exchange_of_matches` を使う。そのため、段 3〜6 の組み立てを、ゴールより下の別のファイルに置く必要がある。

## 5. 外への出入口と、移すべきもの

**読み方：依存の集計。(b) の「一般」は名前・注釈・主張からの判断で、全部の証明は読んでいない。**

### 5.1 (a) Exchange が使う外の宣言

直接使う外の宣言は 966 で、**すべて Lib**。

| Lib のフォルダ | 宣言の数 |
|---|---:|
| Lib.Weil | 360 |
| Lib.Adelic | 265 |
| Lib.General | 154 |
| Lib.SiegelWeil | 89 |
| Lib.ClassField | 66 |
| Lib.GLn | 20 |
| Lib.DiscreteSeries | 10 |

よく使うモジュール：`Adelic.Unitary.Defs`（48）、`General.Groups.CongruenceSubgroups`（38）、`Weil.MixedModel.IsotropicSplitting`（35）、`Adelic.SemilocalAnalysis.LocalFactors`（30）、`ClassField.HeckeCharacter.SplitTameCharacters`（27）、`Weil.DualPair.Defs`（27）。

- ThetaLift、AutomorphicForm、Lattice、NumberTheory、ThetaFunction、Setting の宣言は**一つも使わない**。
- それなのに `TwoSidedSubstitution` は New を約 30 読み込む（AutomorphicForm、ThetaLift、YoungDiagram、NumberTheory、Setting、Lattice、ThetaFunction）。`Substitutions` は New.NumberTheory を、`PeriodAtOne` は New.JetEstimates を読み込む。どれも宣言の上では使われていない（`import-use-unused.tsv`。記法・instance・simp の集合のためかは確かめていない）。
- Lib の中に名前空間 `New.Exchange` の宣言が 605 あり、Exchange はそのうち 182 を使う：`SplitTameChar`、`IsTameFor`、`lValueProd`、`thetaIntegral`、`localDatum`、`IntegralFrame`（`Lib/Weil/TameGaussSum`）、`IsEquivariantLift`（`Lib/SiegelWeil/SingularForms/CentreCoefficients`）、`planeConstantTerm`、`cone` など。主題としては、交換の恒等式の部品が Lib に置かれている。

### 5.2 (b) Exchange の中にあり、より基礎のまとまりへ移すのがよいもの

| 宣言かファイル | 移し先の案 | 理由 |
|---|---|---|
| `DeterminantProducts/StackedDeterminant`（`stackedDet`）、`TwoSidedSubstitution` の `stackedDetProd`・`firstColsCoord`・`inFirstCols`・`twoSidedSubst_*`、`Substitutions.twoSidedSubst` | `New/YoungDiagram`（`ProductsOfMinors` の隣。シューア行列 `schur`・`nablaBasis` を使う） | 行列成分の多項式の代数。`firstColsCoord` 系は下界しか使わない |
| `TwoSidedSubstitution` の `New.detFromCols*`、`New.complexPairSplit`（`:95–150`） | 同上か、一般の線形代数の基礎 | 列から行列式を取り出す、体の上の一般の事実 |
| `Substitutions.modKernelStdSpace_embFin_mul`（`:44`） | `New/ThetaLift`（核の法則） | 標準空間のテータ核を有理点で平行移動したときの法則。交換によらない |
| `PeriodAtOne`（ファイル全体） | `GoodTwists/Selmer`（使い手は一つ）か、定値核の基礎（ThetaLift） | 交換の恒等式を使わない。素点を一つ足すとオイラー因子が掛かる（局所の計算） |
| `spaceChar_mul_spaceChar_eq_iff`（`TheoremForPartners.lean:928`） | `New/NumberTheory`（`spaceChar` の隣） | Hecke 指標の恒等式。OneSquare も使う |
| `NegativeIndices.apply_eq_zero_of_forall_fixed_eq_zero`（`:293`）、`haar_map_mul_right_of_isCompact`（`:407`）、`RealVectors.exists_contDiff_witt`（`:157`）・`smoothMatrixInverse`、`ConeImage.HasPosMellinTransform`（`:174`）、`StableSpacesStandardData.sum_mul_addChar_lift_eq_zero`（`:272`） | **問い**：自然な置き場は Lib（解析・線形代数・有限フーリエ）だが、方針で Lib へは移さない。New にそれに当たる基礎フォルダは無い | 主題が固有でない |
| `MatchingPartners` の `New.AreMatched.*`（`:509–654`）、剰余類の代表（`IsCommonCosetRep`）、原始行列 | 7.6 なら `AreMatched` の定義（Lib `PartnerAlgebra`）の隣だが、Lib へは移さないので、`MatchedFunctions/` に残す | 同上 |

### 5.3 (c) 下界や良いひねりにあり、Exchange に置くのがよいもの

- `LowerBound/Exchange/OneSquare`、`SquareLaw`（4.1）。
- `LowerBound/ComparisonOperator/CarrierClassSumIntegral`（509 行）：15 宣言すべてが D を使わず、使うのは Exchange（MatchingPartners、ModifiedKernelDecay）と Lib だけ。中身は「二つの交換を、類和でつなぐ」（`mul_stdClassSum_eq_integral_mul_modKernel` など）。案：`DefiniteSpace/`。
- `CarrierFormExchanges` の D を使わない 3 宣言：`Rows.stdClassSumNegPhase`（`:154`）、`_spec`（`:158`）、`fockInner_realPairWeil_variableMinor_pow_eq_self`（`:338`）。同上。
- 確かでない所：これらの使い手は下界の比較作用素だけで、ほかの定理からの使い道は今は無い。「一般の系」として外に出す価値があるかは、数学の判断。

### 5.4 (d) 使われていない宣言

データの上で、`New.grh` などからの閉包に入らないのは 7 件。ソースで確かめると、どれも消す対象ではない。
- `periodVacuumFactor_eq`、`scaledPartnerDeterminant_eq`、`adjointCoords_finEquiv_apply`：rfl の補題で、`simp [...]` の中で使われている（証明の項に残らない）。
- `ExchangeRange.rankLower`・`rankUpper`：構造体の欄で、無名の構成子で分解して使われる。
- `IsCommonCosetRep.coe_eq`：構造体の欄。
- `val_inv_posBlockEmb_apply_coe`：`@[simps!]` の自動生成。

つまり、使われていない宣言は実質 0。外の版の「使われていない」に当たるのは、5.1 の使われていない New の import の方である。

## 6. D への依存

**読み方：`data_dependence.py` の出力（`study/data/grh-snapshot/data-dependence-exchange.md`）。段の決め方は `findings-data-dependence.md` の 1 節。**

- 根：`exchange_identity`、類和の二つ、`detPeriod_*`、`twoSidedSubst_*`、`areMatched_blockDeterminantFns` など 11 個。閉包は 352 宣言（定理 254）。**主張の台・主張・直接・証明の四つの見方すべてで、全部が段ア**（D も P も取らない）。
- Exchange のすべての宣言の閉包（4,481 宣言）に `New.Data` も `New.Parameters` も入らない。
- 交換の恒等式は、D によらない一般の設定（CM 体 $E$ と Weil のデータ、任意の符号の空間、任意の法と馴分岐の指標）で述べてある。
- 「一般の定理＋D から仮定を確かめる補題」の形は、すでにできている。D の側への当てはめは使う側にある：`CarrierFormExchanges` の `Data.exchangePair`、`Data.signOrder`、`Data.signs_eq_blockSigns_signOrder` など。良いひねりでは `ClassSums` の `isTameFor_of_hasWeight`。
- 不等式（7.3.1）：Exchange には大きさの比較が無い（`HasLogBound` の比較 0）。丸めの問題は無い。

## 7. 上界のシーソー恒等式との対応

**読み方：theoremA.tex 4 章の 602–800 行（定理と解釈と、証明の概略の冒頭）と、両方の閉包の集計。シーソーの証明は読んでいない。**

| | シーソー恒等式（`New.Data.seesaw_identity`、`UpperBound/Seesaw/SeesawIdentity.lean:338`） | 交換の恒等式（`exchange_identity`） |
|---|---|---|
| 二つの道 | 四角形：$\mathcal P$ の後に $\Theta_\psi$、と、上の列の反復持ち上げの後に制限 | 補い合うランクの二つの群の上の積分。四角形の形にしたのは下界の OneSquare |
| 設定 | D を取る（下の列 $Y_j$、上の列 $X_j$、$Y_m$ は定値） | D を取らない。$W$ は $2q+2\le\mathrm{rk}W$、$V,V'$ の符号は任意（負の符号の数は足し算）。定値は出口の一つ（$V=I_a$）だけ |
| 定数 | $c\in\mathbb C^\times$ が存在し、ひねり $\psi$ によらない。値も大きさも式でない（`seesawConst` は存在から取り出す） | $K>0$ が存在し、$(\mathfrak m,\nu,\chi)$ によらない。$c$ は指標ごとで、$|c|^2=K\cdot L_*$。**大きさが $L$ 値で分かる**ことが本質 |
| 周期の種類 | ベッセル周期（弦の写像の定数項で一段ずつほどく） | 等階数のテータ積分の値 $I(z)(1)$（Siegel–Weil・Rallis 型）と、等方直線の定数項（テイト積分） |
| 大域の議論の場所 | $Y_m$ 上のすべての形式 $z$ との内積と、ポアンカレ級数をほどくこと | 放物的な展開（フーリエ係数）と、平面ごとの定数項。等階数の周期の非零は、関数等式と消えることの降下 |
| 局所の部分 | 分岐の条件（補題 ss-supp） | 有限素点 $S$ の表現論（段 3）と、無限素点の構成（段 5） |

- 共有している道具：**New の道具は共有していない**（Exchange は Exchange 以外の New を使わない）。`ThetaLift/EdgePairs/Evaluation` が使うのは `Exchange.negCount`（Lib の宣言）だけ。
- 直接使う Lib の宣言で両方に共通するのは 289。主なものは `Adelic.Unitary.Defs`（35）、`Weil.MixedModel.IsotropicSplitting`（20、等方的な分解の混合模型）、`Weil.Construction.AdelicRepresentation`、`Weil.Fock.Basic`。基礎の Weil 表現と等方的な分解までが共通で、その上は別々。
- 解釈（推測）：シーソーで「定数が $\psi$ によらない」ことに当たるのは、交換では「$K$ が指標によらない」こと。ただし交換では、$c$ そのものは指標ごとに変わる。それでも $|c|^2/L_*$ が一定なので、下界は $L$ 値を取り出せる。シーソーの $c$ は、整であることの議論で $\psi$ によらない一つの数として使われ、大きさは要らない（theoremA.tex 解釈 cssuse）。

## 8. 気づいた点（整理の候補）

### 8.1 ゴールのファイルと分割。**候補の 1 位。**

- `TheoremForPartners`（1,204 行）は三つの主題を持つ（3.3）。分けて、`ExchangeIdentity.lean` をゴールにする。
- `exchange_theorem`（`:1071`）は `exchange_identity` だけが使う。余分に返す `period`・`denominator`・$z$ は誰も使わない（SIMPLIFY_D_REPORT も両方の形を挙げている。報告による）。どちらか一つにする。
- `FirstExchange` を定値の場所へ移して、読み合いを解く。

### 8.2 主題の外のものを出す。**候補の 2 位。**

DeterminantProducts、PeriodAtOne、`modKernelStdSpace_embFin_mul`、使われていない New の import（5.1、5.2）。DeterminantProducts の `firstColsCoord` 系は、Exchange の中では使われず、下界の ComparisonOperator だけが使う。

### 8.3 定数（7.3）。**候補の 3 位。**

- `FirstExchange.lean:32` は $\exists C\in\mathbb R$ で、$C>0$（$C\ne0$）を落としている。
  - (b) の $\gamma\cdot\Lambda=1$ から従うのに書いていない。
  - そのため `GoodTwists/Selmer/ClassSums.lean:216–235` で、$C\ne0$ を取り戻し、さらに `h_constant : C = detPeriodComparisonConstant p` で、$\vartheta=1$ での値から定数を名付け直している。7.3 の「使う側が要る性質は、生まれる所から運ぶ」と「値を後で取り出す細工を作らない」に当たる。
- `exists_classSum_eq_thetaIntegral_up_to_scale` の $C=|\kappa|^2/K$ は $0$ でもよい（$\kappa$ が $0$ でもよいので、理由がある）。ただし $|c|^2=C/L_*$ と、`exchange_identity` と逆向きに書いてある。「何の比か」（$|\kappa|^2/K$）は docstring にしか無い。
- 正のまま運ぶ所（`exists_standardExchangeAt_removePlanes` の $\mathrm{denominator}\cdot\mathrm{scale}$、`exists_planeExchange_size` の $\ell$ を保つ形）は手本になる。

### 8.4 名前（7.5）。**候補の 4 位。**

- ファイル名
  - 使い道・順番で付いたもの：`FirstExchange`（下界の「三つの交換」の一番目）、`PeriodAtOne`（$z=1$ の $L$ 値に使う）、`TheoremForPartners`、`LargeTriple`。
  - 中身と合わないもの：`NegativeIndices`（中身は「負定値でない形でフーリエ係数が消える」）、`RealVectors`（中身は無限素点のデータと、なめらかな Witt の定理）、`ExplicitMatching/ModifiedKernelDecay`。
- 宣言名：`exchangeWeight`（中身は $\lfloor\mathrm{rk}/2\rfloor-\mu_\tau$）、`exchangeIndex`（$\mathrm{rk}V-\mathrm{rk}W/2$）、`ExchangeRange`（ランクと重さの不等式）は、使い道の名前。
- 名前空間 `New.Rows`：DeterminantProducts、FirstExchange、PeriodAtOne、ModifiedKernelDecay と、下界・ThetaLift・JetEstimates の 20 ファイルにまたがる。主題を表していない。
- Lib の `New.Exchange` 名前空間の 605 宣言（`SplitTameChar`、`IsTameFor`、`lValueProd`、`thetaIntegral`、`IntegralFrame`、`IsEquivariantLift` など）は、使い道（交換）で名前空間が付いている。7.5 は Lib にも当てはまる。

### 8.5 文字と、同じものの二つの名前。**候補の 5 位。**

- 出口ごとに向きが違う。
  - `exchange_identity` は `AreMatched ⊤ σ χ` と $L_*(\nu)$。
  - 類和の二つは `AreMatched ⊤ σ χ⁻¹` と $L_*((\alpha/\upsilon^{s_0})^{-1})$、$L_*(\alpha^{-1}\upsilon^{|b|+\mathrm{gap}})$。
  - $\nu$ と $\alpha$ の役も入れ替わる（`exchange_identity` では $\alpha,\alpha'$ は分解の指標、類和では $\alpha$ が主な指標）。
- 同じものの二つの名前。
  - `ramifiedThetaIntegral`（`Setup.lean:74`。docstring に「Lib の定数項の主張の `thetaLarge`」とある）。
  - `lValueProd`/`lValueProdInt` と、橋渡しの `exchangeLValueProd_nat`（`Setup.lean:60`）。これは Lib の `lValueProdInt_natCast` の書き換えだけ。
- 一つの文字の複数の意味（7.5「一つの文字は一つの意味」）。
  - `p`：添字の型（`p ⊕ a ≃ m`、`IntegralFrame F m n p`、`Splitting W p`）と、自然数（最初の `p` 列）。素数の文字とも重なる。
  - `Φ`：有限の関数と、無限素点の添字の型（`Rows` の `{Φ : Type}`）、CM 型の埋め込み `Φ τ`。
  - `σ`：添字の全単射。プロジェクトの他の所では $\sigma\in\mathrm{Aut}\,\mathbb C$。
  - `e`：gap と、全単射 `e : p ⊕ a ≃ m`。
  - `C`：Setup では「実解析的な上界」、類和では $|\kappa|^2/K$、FirstExchange では別の数。

### 8.6 そのほか

- `exchange_identity` の docstring は主張の言い換えとして読みやすい。ただし $\mathrm{gap}$ を $e$ と書いている（Setup の表では `gap`）。
- `IntegralFrame` が Lib にあり、StableSpacesStandardData がその名前空間に宣言を足している。そのため依存の表で、`Lib.Weil.TameGaussSum` が Exchange の使い手のように見える（自動生成の宣言を親に寄せる処理の見かけ）。

## 確かでない所

- 段 5・7 の第三層（`LargeTriple` の展開、`RealVectors` の隆起関数、`NegativeIndices`、`ConeImage` の錐積分、`VanishingDescends` の関数等式）の証明は読んでいない。表の数式は主張と注釈から書いた。
- 段 7 が段 3〜6 を小さいランクで使う（ブートストラップ）という読みは、依存（`exists_sourceThetaPeriod_from_zeroPartner` などが `exchange_of_matches` を使う）と注釈からのもの。数学として正しい筋かは確かめていない。
- 5.2 の移し先の名前、4 節のサブフォルダの名前は案。`PeriodAtOne` を GoodTwists に入れるか基礎に置くかは、数学の判断。
- 「New の import が宣言では使われていない」は、記法・instance・simp の集合だけのための import を見ていない（`import-use-unused.tsv` の注意書き）。
- シーソーとの比較は、theoremA.tex 4 章の抜粋に基づく。シーソーの Lean の証明は読んでいない。
- SIMPLIFY_D_REPORT から引いた所（出口の呼び方、`exchange_theorem` の二つの形、OneSquare の $\kappa$ の扱い）は報告による。
