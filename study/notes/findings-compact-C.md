# 短い版との比べ：下界の側（定理 C）と、ガロア表現の理論

文章はすべて Claude が作成した。人間は全部は理解していない。調査は Claude（Opus）。良いひねりの中身（2 節）と Lib のガロア表現（6 節）の読み込みは、それぞれサブエージェントに任せた。2026-12-03、印 snap-20261203-4 のデータで調べた。

## 1. 結論

1. **簡略化の候補（(ii)・(iv)）は、この担当の範囲ではほとんど無い。** 宣言の数の比は約 5 倍ある（C の枝で compact 793、grh 3,887、snapshot 4,742）。比が大きい所を全部読んだが、次の三つで説明が付いた。
   - (i) 書き方：補題を立てない、`have`・`choose` を一つの証明に詰める、docstring が無い。
   - 置き場所の違い：同じ宣言が別のフォルダや Lib にある。
   - (iii) 粗い丸め：$x^{999}$、`rowBudget`。
2. 良いひねりの族の存在（compact 394 宣言、snapshot 1,977 宣言。5.0 倍）は、六つの部分すべてで、両版が同じ主張と同じ骨組みを持つ。
   - リベの補題の結論の式は、両版で一字一句同じ：$v(c)\le b_0+\sum_e b_e+t(\sum_v v(o_v(1))+2\#s\,v(C))+(\#J+1)v(C)$。
   - カップ積の指数も同じ：$3r^2(N+1)^2+150(\eta+W+1)$。
   - 損失の数も同じ：$10^6\frac{m}{k}(b\,v_p(M)+v_p((2b)!\,\Pi^{h^3}))$。
   - 共通の原型から分かれた書き直しと見るのが自然（推測）。
3. **小さい候補が一つだけある（見込み小、利用者の判断が要る）：セルマー群の係数を、終始 $O/p^M$ にすること。**
   - compact は、ひねりの定理からリベの方法まで、先に決めた法 $\ell^M$ で通す。$M=\lfloor r\cdot\mathrm{rowBudget}\rfloor+1$。
   - snapshot は、間に割り切れる係数 $\mathrm{Frac}(O)/O$ を挟み、$O/p^M$ との間を二度行き来する。
   - 持ち込むと、次が消える見込み（推測）：`DivisibleSelmerModules`、`Selmer/DivisibleTwists`、RibetLemma の割り切れる部分、Lib `BlockFittingBound` の割り切れる版。合わせて 500〜700 行。
   - 代価がある。数学として標準的な形（ブロッホ＝加藤型のセルマー群）を捨てることになる。
4. **ガロア表現の理論（Lib）は、主定理の主張も、作り方の道筋も同じ。** 中身は (i) と置き場所の違いだけ。
   - 主定理 `sphericalCompat_std`：定値ユニタリ群 $U(n)$ の固有形式に、球の素点だけで整合な表現が付く。
   - 作り方：PEL 模型のコホモロジーから作り、ℓ 進極限、二次の段での降下、テータ持ち上げ $U(n)\to U(2n+1)$、弱い底変換と進む。
   - compact の「Wach」フォルダの中身は、Kisin 加群である。snapshot の Kisin・KummerCharts と、宣言の名前が約 9 割一致する。
5. **化身（階数 1）の局所大域整合性は、compact も同じ回り道をしている。**
   - compact の `avatarCompatAt_of_stablyUnram` も、主定理の階数 1 の場合から出す。注釈には「Lubin–Tate は使わない」とある。
   - 類体論から直接出す道は、どちらの版にも無い。
6. **仮定は同じ。**
   - 5040 乗根：compact は `StablyUnram`（中身は 1 の原始 5040 乗根）、snapshot は `HasPrimitiveRoot5040`。
   - 二次部分体：両版とも $d\equiv3\pmod4$。
   - $d\equiv7\pmod8$ は、どちらの版でもガロア表現の部分には出ず、Curve・CM・Endgame の側だけ。
7. **逆向き：snapshot の方が軽く、自然な所が二つある（これが一番大きい差）。**
   - ラベルの剛性：
     - compact は、二つのユニタリ群の良い形式の跡が等しいこと（`trace_heckeOnGood_eq`）を、ガロア表現で示す。手順は「固有系ごとに現れるラベルは一つ」（`occurringLabels_subsingleton`）からである。閉包は 8,359 宣言で、Shimura・Cohomology・PadicHodge を含む。
     - snapshot は、原始ラベルの素点でカスプ的な試験関数を使った跡公式の比べ（`trace_eq_of_mul_lift_tupleIdem`）で直接示す。閉包は 4,011 宣言で、ガロア表現を含まない。
   - 目標の空間が 0 でないこと：
     - compact `finrank_rows_ne_zero` は、filling 定理からの背理法で示す。閉包 9,977 宣言、Filling 586 を含む。
     - snapshot `finrank_targetForm_ne_zero` は、次元を直接数える。閉包 4,458 宣言で、PoincareMap を含まない。
   - その結果、snapshot の定理 C の閉包に入る志村・ガロア・p 進の宣言は、**全部** `exists_isRegularFamily` を通る（機械の集計）。数論幾何の入口は一つになっている。compact では入口が二つ（良いひねりとラベルの剛性）である。
8. **組み立て（積公式の使い方）は、両版で同じ形。** compact は「数 $F$」を高さの述語 `HeightLe` の中の存在（乗数 $H$）に隠している。snapshot は $F$ を式で作っている。この点は snapshot の方が方針（量で書く）に合っている。

## 2. 段ごとの対応表

数え方は次の三つ。
- **支配**：`decls.domtree.tsv` の New だけの支配木で、その宣言が支配する New の宣言の数。自動生成の宣言は親に寄せた。
- **行**：支配する宣言の `end_line − line + 1` の和。
- **閉包**：`depgraph.Graph(...).closure` の、Lib を含む全部の数。

道具は作業用フォルダの `dom.py`、`domlines.py`、`clos.py`、`folders.py`。

| 段 | compact | grh | snapshot | 比（snap/compact、支配） | 主張 |
|---|---|---|---|---:|---|
| 定理 C（全体） | `Data.integral_forms_long`（`Endgame/LongForms.lean`）<br>793 宣言・9,602 行。閉包 11,995（New 2,758） | `integral_forms_long`<br>3,887・67,215 | `integral_forms_long_of_targetIndexNorm_le`（`LowerBound/TheoremC.lean:111`）<br>4,742・74,253。閉包 21,526（New 6,383） | 6.0 | 下の注 1 |
| 2 良いひねりの族 | `exists_isFitFamily`<br>394・4,972 | `exists_isRegularFamily`<br>1,693・29,904 | `exists_isRegularFamily`<br>1,977・32,197 | 5.0 | 同じ（局所＋大域の和）。compact は $L$ 比を $x^{999}$、分母を $B_0$ に丸める |
| 3 持ち上げ一本の費用 | `heightLe_volume_ratio_sq` 208・2,603。うち `heightLe_liftVolume_ratio` 207：比較形式 `exists_comparison_forms` 132、ヘッケ値 31、偽の持ち上げ `stdClassSum_period_eq_zero` 10 | `heightLe_liftDeterminant_ratio` 829・14,992 | 比較作用素 305（6,613 行）、試験係数 `mainPairTestCoefficient_spec` 305（4,591）、偽の持ち上げ 142（2,127）、逆数の評価・貼り合わせなど約 100。計約 850 | 約 4 | 同じ形：$\lambda_j(1)/\lambda_j(\theta_\iota^j)$ の局所の評価 |
| 4a 鎖の行列式 | `volume_iota_eq_prod_liftVolume` 6・108 | 72＋三角 60 | `exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant` 93＋`exists_isTriangle` 73＋13 | 約 30（小さい数どうし） | 同じ：$\mathfrak z(\vartheta)=\lvert c(\vartheta)\rvert^{d}\prod_{j\le m}\lambda_j(\vartheta^j)$ |
| 4b 行・補助の形式 | `heightLe_volume_rows` 110・1,307（`crude_rows` 107） | `exists_span_isAuxiliaryForm_eq_top` 452・6,915 | 補助の形式 183＋143＋38。計約 364・約 5,800 | 3.3 | 同じ：族を、スカラー $c(\vartheta)/c(1)$ で整になる補助の形式で基底に延ばす |
| 4c 交換恒等式 | `exchange_theorem` 42・969（**C の枝の外**。A＋B と共有） | 214・5,575 | 331＋48＋33。計 412・約 8,500 | 約 10 | 同じ主張（注 2） |
| 5 積公式と高さ | `Heights/Heights.lean`、`OneDeterminant.lean`。18 宣言＋α、約 226 行 | `Lattice` | `ProductFormula/`。84 宣言、1,315 行（`Colength` 353 行を含む） | 約 4 | 同じ：積公式。compact は `HeightLe.nonneg`、snapshot は `nonneg_of_norm_le_of_sum_mul_log_le` |
| 7 ラベルの剛性・跡の比べ | `Trace/` 46＋`GaloisRep/LabelUniqueness` 2。`finrank_rows_eq_finrank_goodForms` の閉包 8,359 | 試験関数と跡公式 | `AutomorphicForm/FormSpaces/GoodFormMultiplicities`。`trace_heckeOnGood_eq` の閉包 4,011 | 閉包で 0.48 | 結論は同じ（跡・次元が等しい）。**議論が違う**（5 節） |
| 6 Lib のガロア側 | GaloisRep 251、PadicHodge 832、Shimura 946、Cohomology 815、PadicComparison 355、ClassField 798 | 825、1,132、1,557、1,116、578、1,263 | 812、1,142、1,388、1,142、581、1,301 | 1.0〜3.2 | 同じ主張（6 節） |

注 1：定理 C の主張の違い。
- compact：$d\,(h_{\text{main}}-3fa\log^4 b)\le V+2\delta$。
  - 仮定は、$n\ge(1-4/b^2)d$、指数 $\le\delta$（`IndexLe`）、共体積 $\le e^V$。
  - 定数は丸めて一つにしている。
- snapshot：$d\,(\mathrm{main}-(m\,E_{\mathrm{lift}}+E_{\mathrm{chain}}))\le c+2\delta+(d-n)(A_{\mathrm{aux}}+A_{\mathrm{scal}})$。
  - 仮定は、素数ごとの指数 $e_p$ と、$\sum_{p\in U}e_p\log p\le\delta$。
  - 補った次元 $d-n$ を外に出し、丸めていない。
- 判断は (iii)：compact の方が粗い。snapshot の形が、いまの方針（丸めない、局所と大域を分ける）の形である。

注 2：交換恒等式の主張は、両版で同じ。
- 主張：$\int_{[U(V)]}\theta(x\otimes\Phi)=\zeta\int_{[U(V')]}\theta(v\otimes\Psi)$、$\lvert\zeta\rvert^2=K\cdot\mathrm{lValueProd}$。
- 違いは書き方だけ。snapshot は指標 $\alpha,\alpha'$ を明示し、`AreMatched` と名付けている。

## 3. 深く読んだ段

### 3.1 定理 C の組み立て

**読み方：** 両版の証明を全部読んだ（compact `LongForms.lean` 92 行、snapshot `TheoremC.lean` 264 行）。`Heights.lean` も全部読んだ。

compact の骨組み：
1. `exists_isFitFamily` で、$\iota$ ごとのひねり $\theta_\iota$ を取る。
2. `heightLe_volume_rows`：$\mathfrak z(\theta_\iota)/\mathfrak z(1)$ の高さ $\le V+2\delta+d\,b$。
   - 中身は `crude_rows`（補助の形式）、基底への延長、一般補題 `one_determinant`。
3. `heightLe_volume_ratio_sq`：$\mathfrak z(1)^2/\mathfrak z(\theta_\iota)^2$ の高さ $\le 2d(2fa\log^4 b-h_{\text{main}})$。
   - 中身は鎖の分解 `volume_iota_eq_prod_liftVolume` と、持ち上げ一本ずつの `heightLe_liftVolume_ratio`。
4. 二つの高さを掛けると定数の族 1 になる。`HeightLe.nonneg`（積公式）から、その高さは $\ge0$。

`HeightLe c y` の定義（`Heights.lean`）：
$$\exists H\ne0,\ \alpha,\ e:\quad \lvert\sigma H\rvert\le e^\alpha\ (\forall\sigma),\qquad \lvert\iota(Hy_\iota)\rvert\le e^{e_\ell}\ (\forall\iota),\qquad \alpha+\sum_{\ell<M}e_\ell\le c\ \ (M\gg0).$$

snapshot の骨組み：
1. ひねりの族を取る。
2. 補助の形式で基底に延ばす。
3. **$F$ を式で作る**：
   - `normalizedMainPairReciprocal` $G$：$G(\vartheta)\,R(\vartheta)=G(1)$。
   - `normalizedLiftVolumeReciprocal` $F_j$。
   - `normalizedChainVolumeReciprocal` $F$：$F(\vartheta)Z(\vartheta)=F(1)Z(1)$。
4. 一つの数 $W=F(1)\cdot\det\mathrm{Gram}(1)$ を、$\sigma$ ごとに評価する。
5. 同じ $W$ を、$\iota$ ごとに評価する（`norm_padic_mul_det_gram_one_le_of_volume_mul_eq`）。
6. 素数について一度だけ足して、`nonneg_of_norm_le_of_sum_mul_log_le` に入れる。

違いの判断は (i) で、数学は同じ。
- compact の `HeightLe` の乗数 $H$ は、snapshot の $F(1)$（と $G(1)$）の役をしている。
- compact は、高さを積・冪で合成するたびに、乗数を掛け合わせる（`HeightLe.mul` の $H\cdot K$）。
- snapshot は、その積を最初から一つの式 $F$ として作っている。

逆向き（snapshot の方が良い）：
- $F$ が式で見える。
- 素数の和が一度だけになる。
- compact は存在の述語を何度も合成するので、どの数がどこで効くかが見えない。

compact から借りられる点が一つだけある：一般補題 `one_determinant`（`Heights/OneDeterminant.lean`）。
- 主張：「Gram 行列式の共役が $\le e^\alpha$、スカラー $\gamma$ の $\lvert\gamma\rvert^{-2}$ の高さ $\le g$、$\iota$ ごとの組み替え行列 $m$ が $\lvert j(\det m)\rvert\ge e^{-e_\ell}\lvert j\gamma\rvert^k$ なら、体積比の高さ $\le\alpha+2\delta+kg$」。
- これは D を取らない一つの補題である。
- snapshot では、`ProductFormula.lean:160` の `norm_padic_mul_det_gram_one_le_of_volume_mul_eq` が、ほぼ同じ役をする。こちらは局所の形で、高さではない。
- 新たに持ち込むものは無い。

### 3.2 良いひねりの族の存在

**読み方：**
- 出口は、両版とも主張と証明を読んだ。
- 中身の六つの組（リベ、ひねりの定理、カップ積、補助素点のヘッケ環、三角の素点、主成分と局所の損失）は、サブエージェントが読んだ。各組で、代表の補題の主張と、数か所の証明を読んでいる。

出口の形は同じ：
- compact `Data.IsFitFamily`（`Selmer/FitTwists.lean`）の欄：`coprime`、`denominator_le`（$\exists\gamma$、$\sum\gamma\le B_0$、`DenominatorLe`）、`height_le`（$x^{999}$）。
- snapshot の `IsRegularFamily`／`HasPrimewiseTwistBounds` と同じ欄の並びである。
- 証明の筋も同じ：
  1. 固有系は有限個。
  2. 主成分の表現を作る（compact `exists_hasRow_auxPair`、`exists_row_for_all_twists`）。
  3. それらに効くひねりを一つ取る（compact `exists_mFoldTwist_selmerLengthLe`）。
  4. 射影の分母を払う（compact `denominatorLe_rowBudget`、一つの補題で約 140 行）。
  5. 大域の和（compact は `exists_isFitFamily` の中で `choose s s'` として行う）。

各組の行の比はおよそ 5:1、宣言の比はおよそ 3:1。
- Lib の側は、むしろ snapshot の方が厚い。Fitting は compact 491 行に対し snapshot 1,113 行。Greenberg–Wiles は 811 行に対し 4,128 行。
- だから「compact は重い所を Lib に置いたので短い」は当たらない。
- 例外が一つある。三角形の Fitting の評価は、compact では Lib（`fittingIdeal.triangle`）にあり、snapshot では New（`Ribet/TriangleFitting`、7 宣言）にある。

判断：(i) が主。係数の扱い（$O/p^M$ 対 $\mathrm{Frac}(O)/O$）だけが、(ii) に近い小さな違い。丸め（$x^{999}$、`rowBudget`）は (iii) で、候補ではない。

### 3.3 持ち上げ一本の費用

**読み方：** 主張を読んだ（compact `heightLe_liftVolume_ratio`、`exists_comparison_forms`、`stdClassSum_period_eq_zero`、snapshot の対応する宣言）。証明は冒頭だけ読んだ。

- 主張は同じ形。compact の比較形式（`exists_comparison_forms`）の中身：
  - $\gamma_\vartheta\ne0$ で、$\lvert\gamma_\vartheta/\gamma_1\rvert^2=\Gamma(\vartheta)/\Gamma(1)$。
  - $u_\vartheta^*\Xi_\vartheta=\gamma_\vartheta A$。
  - $\Xi_\vartheta$ は整で、試験される。
  - snapshot の比較作用素（`IsComparisonOperator`）と試験係数が、同じ役をする。
- 偽の持ち上げの周期が消えること：compact `stdClassSum_period_eq_zero`、snapshot `stdClassSum_gramForm_kernelVector_eq_zero` は、同じ主張（仮定の並びまで同じ）。
  - 支配の数が 10 対 142 と違うのは、compact がこの議論を SiegelWeil の共有の補題（`descentsVanish_hypSum`）に置いているため。
  - 閉包の New は 66 対 224 で、比は 3.4。(i)。
- **閉包の中身が違う**：
  - compact `exists_comparison_forms` の閉包（10,387）には、Lib.Shimura 915、Cohomology 791、PadicHodge 556、New.Filling 587 が入る。
  - snapshot `isComparisonOperator_comparisonOp` の閉包（9,960）には、それらが入らない。
  - 原因は、compact がこの段で `finrank_rows_eq_finrank_goodForms`（ラベルの剛性、ガロア表現経由）と `finrank_rows_ne_zero`（filling 経由）を使うこと（`Rows/ComparisonForms.lean:211`、`Rows/LiftVolumeHeight.lean:106`）。
  - snapshot はこの二つを軽い道に替えている（5 節）。

### 3.4 鎖の行列式と、行の体積

**読み方：** 主張を読んだ。

- 鎖の分解：compact `volume_iota_eq_prod_liftVolume` と snapshot `exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant`（`RallisProductDeterminant`）は、同じ式 $\mathfrak z(\vartheta)=\lvert c(\vartheta)\rvert^d\prod_j\lambda_j(\vartheta^j)$ を言う。
  - compact は `CostsSquares (m·m) c` という述語で、$c$ の高さを運ぶ。
  - snapshot は `HasAbsUpToNormPower` と `turnRatio` の積で運ぶ。
- 行（補助の形式）：compact `crude_rows` と snapshot `span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` は同じ形。
  - 主張：$c(\vartheta)/c(1)\cdot\iota_\vartheta y$ が整で、共役が小さい $y$ が全体を張る。
  - compact のスカラーは `CostsSquares (2m²)`、snapshot は $\prod_{i,j<m}\mathrm{turnRatio}_{ij}$ と $q^{e/2}$。
- 比（約 3〜5）は (i) と判断した。根拠は、主張の形が同じこと、compact の該当フォルダ（Exchange の GridMove 49 など）が snapshot の GridPaths・AuxiliaryForms と名前でも対応すること。ただし証明は読んでいない。

## 4. 簡略化の候補の一覧

| 候補 | 種類 | 減りそうな量 | 障害 | いまの版の書き換えとの両立 |
|---|---|---|---|---|
| セルマー群を終始 $O/p^M$ で通す（compact の `SelmerLengthLe … M`） | (ii) の小さな部分 | 500〜700 行（推測）。`Lib/GaloisRep/Main/DivisibleSelmerModules`（175 行）、`GoodTwists/Selmer/DivisibleTwists`（200 行）、RibetLemma の `length_ribetCocyclesVanishingOn_divisibleQuot_le`（約 150 行）、Lib `BlockFittingBound` の割り切れる版（約 15 宣言） | (a) $M$ を、ひねりの前に D と $p$ から決める必要がある。$c_p$ はひねりによらないので、決められる見込み（推測）。(b) 述語 `HasDivisibleSelmerLengthLe` を差し替えると、使い手（`ribet_columns`、RegularFamily/Twisting）に及ぶ。(c) 標準的な形を捨てる | 量の書き換えとは独立。丸めない方針とは両立する（$M$ は丸めでなく、法の選び方） |
| （候補ではない）$x^{999}$・`rowBudget` への丸め、一つの補題に詰めること、`HeightLe` の存在の乗数 | (iii)・(i) | — | 方針と逆 | — |

ほかの段（3・4・5・7）と Lib のガロア側には、(ii)・(iv) の候補は見つからなかった。

## 5. 逆向きと、両版に同じ形で現れる主張

**snapshot（と grh）の方が、短い・自然な議論になっている所：**

1. **ラベルの剛性を使わない跡の比べ**（読み方：両版の主張と証明の骨組みを読んだ）。
   - compact：
     - `occurringLabels_subsingleton`（`GaloisRep/LabelUniqueness.lean`）で、「固有系ごとに、選んだ素点に現れる原始ラベルは一つ」を示す。
     - これはガロア表現の主定理 `sphericalCompat_std` と `Attached.isLabelledAt` から出す。
     - そのうえで、ラリスの級数による「ヘッケ環の共通の元」（`exists_common_hecke_rallis`）と合わせて、`trace_heckeOnGood_eq` を出す。
   - snapshot（`AutomorphicForm/FormSpaces/GoodFormMultiplicities.lean`）：
     - $e_0=\sum_c e_c$ と分ける。
     - 各 $c$ について、$c_x$ が原始な素点 $x$ でカスプ的な試験関数 $Te_c$ の跡が、二つの符号で等しいことを、Lib の跡公式の比べ（`trace_eq_of_isCuspidalAt`）で示す。
   - 閉包は 8,359 から 4,011 宣言に減り、ガロア側の Lib（Shimura、Cohomology、PadicHodge、PadicComparison、GaloisRep）が 0 になる。
2. **目標の空間 $\ne0$**：
   - compact `finrank_rows_ne_zero`（`Filling/FillingTheorem.lean:45`）は、filling 定理からの背理法で示す。閉包 9,977、Filling 586。
   - snapshot `finrank_targetForm_ne_zero`（`GoodLevelDimension.lean:148`）は、上の跡の比べで $W_m$ の良い形式の次元に移し、$\dim>0$ を直接示す。閉包 4,458。
   - 前の調べ（`editions-overview.md` の追加 2）の「grh でも filling を通る、本当に重い段かもしれない」は、snapshot では当たらない。**この記述は直す必要がある。**
3. 1 と 2 の結果、snapshot の定理 C の閉包に入る Lib.Shimura 1,326、Lib.GaloisRep 793、Lib.Cohomology 1,072、Lib.PadicHodge 1,093 の宣言は、**全部が `exists_isRegularFamily` の閉包の中にある**（`lbsplit.py`）。PoincareMap は 0。数論幾何の入口は、良いひねりの一つだけになっている。
4. 定理 C の組み立てで、$F$ を式で作り、積公式を一度だけ使うこと（3.1 節）。

**両版に同じ形で現れる中間の主張（本質の見込みが高い）：**
- 鎖の分解 $\mathfrak z(\vartheta)=\lvert c(\vartheta)\rvert^d\prod_j\lambda_j(\vartheta^j)$。
- 補助の形式が、ひねりによるスカラー倍で整になって全体を張ること。
- 交換恒等式。$\lvert\zeta\rvert^2=K\cdot\mathrm{lValueProd}$ まで同じ。
- 良いひねりの出口の、局所の三つの欄：$p\nmid N(Q)$、射影の分母、$L$ 比の逆数の $\iota$ 進の評価。
- 二本の柱：ひねりの定理と、リベの方法による分母の評価。
- リベの補題の結論の式、カップ積の指数、損失の式（数まで一致）。
- ガロア表現の主定理の形と、階数 1 の整合性を主定理から読む回り道。

## 6. compact にしか無い、うまい定義や言い換え

- `one_determinant`（`Heights/OneDeterminant.lean`）：
  - 体積比の高さを、次の四つから出す一般の補題。D を取らない。
    - 基底での Gram 行列式の共役の上界。
    - スカラー $\gamma$ の高さ。
    - 素数ごとの組み替え行列の行列式の下界。
    - 整な格子の自己双対性（内積が整）。
  - snapshot の `ProductFormula` の局所の補題と役は同じ。仮定の並べ方（「組み替え行列 $m$ が、$\lvert j\det m\rvert\ge e^{-e_\ell}\lvert j\gamma\rvert^k$ を満たし、$u(\theta_\iota)\circ x$ を格子 $\Lambda$ に移す」）は、文書で定理を述べる形の参考になる。
- `CostsSquares k c`：スカラーの族 $c(\vartheta)/c(1)$ の大きさを「$k$ 個の $L$ 値の比の平方で払える」と述べる述語。
  - snapshot では `HasAbsUpToNormPower` と `turnRatio` の積で述べている。
  - compact の名前の方が、何を言うかが直接見える。ただし、名前は主張の数学で付けるという方針からは、どちらも要検討。
- `Data.IsFitFamily` は、分母（射影）と主な組の直線を、同じ述語 `DenominatorLe` と同じ $\gamma_\ell$ で述べている。
  - snapshot は、主な組の側に類数 $h_1$ の $p$ 部分を足した別の数を使う。数としては snapshot の方が正直である（逆向き）。
  - 述語を一つにする書き方は参考になる。

## 7. 確かでない所

- **1 節・2 節の表**：機械の集計。支配の数は共有の度合いに敏感で、同じ議論でも共有の補題に置けば小さく出る（例：偽の持ち上げの 10 対 142）。閉包の数と合わせて判断した。
- **3.1 節**：両版の証明を全部読んだ。
- **3.2 節**：サブエージェントの報告による。各組で代表の補題の主張と一部の証明を読んだもので、全部の証明は読んでいない。
  - 「共通の原型から分かれた」は推測。
  - $O/p^M$ の候補の減る量（500〜700 行）は推測で、障害 (a) も確かめていない。
- **3.3・3.4 節**：主張と証明の冒頭だけ読んだ。4b・4c の比（3〜10）を (i) とした判断は、主張の形と名前の対応による。証明は読んでいない。
- **5 節の 1・2**：主張と証明の骨組みを読み、閉包は機械で集計した。
  - snapshot の跡公式の比べ（`trace_eq_of_isCuspidalAt`）の Lib の中身は読んでいない。
  - snapshot が compact のどの仮定（`HasGap` など）で済ませているかの比べも、まだしていない。
- **6 節の Lib**：サブエージェントの報告による。
  - 主定理と化身の整合性の段は、両版の主張と証明の骨組みを読んだ。
  - そのほかは、名前の一致（名前空間の接頭辞を外した完全一致）と、行数の比で判断した。
  - 化身の整合性で、compact の使い手 `LevelPlacesChosen` が、$\ell$ の上を避けて `avatar_localArtin`（類体論）だけで足りる見込みがある。これは推測で、確かめていない。
- Lean では何も試していない。ビルドもしていない。リポジトリには何も書いていない。

作業用の道具はすべて `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/compactC/` に置いた。一回限りの集計で、道具にはしていない。
- 支配木の数：`dom.py`、`domlines.py`
- 閉包の数：`clos.py`
- フォルダごとの宣言の数：`folders.py`
- C の閉包のガロア側の入口：`lbsplit.py`
- サブエージェントの集計：`galois/` と `twists/` の下
