# 量への書き換え：定理 A・B の側（調査 1）

## 結論（30 行以内）
- 主不等式の道筋の余長と指数は、途中の段も含めて、**主張は**全部、量で述べられる。妨げは一か所だけ（$N=A^{-1}(\mathcal T_\iota)$）で、ひねりごとにすれば消える。
- ただし「量 $\le c$」の**証明**から存在を消せるかは、量の形で決まる。
  - 目標の側の指数 $N_\Lambda(w)=\max_I\|\iota\det C_I\|$ は最大なので、「$\le$」は全称の主張になる。規則（定数倍・ブロック・整な写像・部分格子・グラム行列式）は、コーシー・ビネと超距離で出る。
  - 源の側の余長 $\tau=\min v(\text{小行列式})$ は最小なので、「$\le$」はそれ自体が存在の主張である。積の規則 $\tau_m(AB)\le\tau_m(A)+\tau_m(B)$ は、小行列式の恒等式だけでは出ない。行列の合成（今の述語）か、長さ $v(\mathrm{Fitt}_0)$ の加法性の理論（Lib・Mathlib に無い）が要る。
- 量の候補は三つある。
  - α：座標つきの格子での小行列式の最大（実数、存在なし）。
  - β：イデアル `fittingIdeal`（Lib に既にある。格子でなくても、$\mathcal T_\iota$ でも、一般の付値整域でも定義できる）。
  - ウ：切り詰めた余長 $\tau_m(A)=\sum_i\min(v(d_i),m)$。これは $[A\mid p^m\cdot1]$ の最大次の小行列式の付値の最小に等しい（存在なし）。
- 新しく分かったこと：
  1. `ColengthDvd M N z` は「$M$ のどの族 $\Phi$ でも $z\in$ `indexIdeal N Φ`」と同値で、スミス標準形は要らない。$M=O^\iota$ なら「$z\in$ `fittingIdeal N`」と同値。
  2. 余長は指数の特別な場合である：$\mathrm{colen}(M,N)=\log_pN_{M\cap N}(b_M)$。
  3. 部分格子の規則 $N_{M\cap N}(w)\le N_M(w)\cdot N_{M\cap N}(b_M)$ は、座標を並べればコーシー・ビネだけで出る。スミスもヤコビも要らない。
  4. `IsOntoUpToColength` の自然数 $l$ と `localSourceColengthExponent` の床関数は、$p^l\in O$ と書くためだけのもので、量にすれば消える。
  5. 積公式の補題の段 3 は、行列 $u$ を出さずに量だけで書ける：$\|\iota(|\gamma|^{2n'}\mathrm{Gram})\|\le N_{\bar\iota}(\Theta y)\,N_\iota(\Theta y)$。
- (エ) グラム行列式だけを出口にするのは不可。反例がある（$y=(1,\sqrt{p^k-1})$、$z=(0,1)$）。
- 等式が要る所は無い。全部、上からの評価で足りる。
- 使われていない規則：`ColengthDvd.relLength_le`、`colengthExponent(_spec)`、`IndexAtLe.mono`。一般の `of_det_dvd`（スミス）が効くのは、`colengthDvd_mul_mul_of_smul_top_le` の中の 2 回だけ。
- 勧め：(ア)＋(オ)＋(イ)。
  - 目標の側は α で全部を量にし、`IndexAtLe`・`SignedIndexAtLe`・`MapsIntoSubmoduleWithDetNormBound`・`integralVectors` を消す。
  - 定理 A(b) の出口は、(i) 元の主張、(ii) 源の余長 $\mathrm{colen}_p\le\mathrm{allowedLoss}_p\cdot\dim$（床なし）、(iii) $N_{\iota,\vartheta}(y)\le p^{\#t\,\mathrm{colen}_p-n g_p}$ の三つにする。
  - 源の側（単因子の定理〜例外の素数）は、主張を $\tau$ か `fittingIdeal` で述べ、`ColengthDvd` は Colength.lean の中の「証人の計算」として残す。
- 源の側の証明まで量だけにするのは、割に合わないと見る。$v(\mathrm{Fitt}_0)$ の加法性を新しく作ることになり、得るものは読み方だけである。
- 定理 B の側に、同じ型（存在を隠した「以下」）は無い。`IsNearIsometry` は全称だけで、量は $\mathrm{tr}((1-A^*A)_+)$。`IsSpread` は ∀∃ だが、有限集合の最小である。
- Lean の案は 5 ファイルに残した（コンパイルしていない）。

## 0. 棚卸し
読み方：定義の本体を読んだ（`show_decl.py --proof`）。「量にできるか」は自分の判断。数は `decls.cites.tsv` の「使う宣言の数（全部／主張に出る／証明だけ）」。作る・使うの内訳は、指数と余長だけ証明を読んで数えた。

| 名前（場所） | 定義 | 存在 | 量にできるか | 使う宣言 |
|---|---|---|---|---|
| `ColengthDvd M N z`（Lattice/Colength:39） | $\forall n,\Phi\subset M,\ \exists m,\ \det m\mid z,\ m\Phi\subset N$ | ∀∃ | できる。イデアル（β）は常に。数は $M$ 自由・$M\cap N$ 座標つきの時 | 30／21／9 |
| `IsOntoUpToColength p M n y c`（同:108） | $yM\le M\wedge\exists l\in\mathbb N,\ l\le c,$ `ColengthDvd M (yM+p^nM) p^l` | ∃∀∃ | できる：$\tau_n=\sum\min(v(d_i),n)$。$l$ は消える | 9／8／1 |
| `MapsIntoSubmoduleWithDetNormBound u y M a`（Lattice/TwistedLatticeIndex:52） | $p^{-a}\le\|\iota\det u\|\wedge\forall i,\sum_ku_{ik}y_k\in M$ | 無（$u$ は引数） | 証人そのもの。量にすれば要らない | 10／3／7 |
| `IndexAtLe ι y a`（同:135） | $\exists u\in M_S(\mathcal O_\iota)$、上の構造体（$M=\mathcal T_\iota$） | ∃ | $\mathcal T_\iota$ のままではイデアルだけ。ひねりごとなら数（α） | 7／6／1 |
| `SignedIndexAtLe ι y a`（同:140） | $\exists u\in M_S(\mathbb C)$、同じ二条件 | ∃ | 同上 | 6／5／1 |
| `integralVectors ι`（同:123） | $\bigcap_{\xi\text{ 許される}}\Theta_\xi^{-1}\Lambda_{\xi,\iota}$ | 無（加群） | 無限個の共通部分。(ア) で要らなくなる | 15／5／10 |
| `CovolumeLe y c`（Lattice/TwistedLattice:74） | $\forall\sigma,\ \lvert\det\mathrm{formGram}(G,\sigma c(\Theta_1y))\rvert\le e^c$ | 無（∀） | できる：$\sup_\sigma\log\lvert\cdot\rvert$ | 6／5／1 |
| `HeightLe c y`（Lattice/Heights:45） | $\exists H\ne0,\alpha,h$ … | ∃ | そのままでは不可（下限 $-\infty$）。$H$ を名指しすれば二つの量。担当外 | 23／22／1 |
| `GaugeLe d c φ`（Lib PAdicGauge:177） | $\forall g,\ \mathrm{weylGauge}(gd,\varphi(g))\le c$ | 無（∀） | できる：$\sup_g$（類が有限なので最大） | 33／21／12 |
| `IntegralFormAt S d`、`IntegralForm`、`IntegralSourceForm`、`UpIntegralForm` | `GaugeLe d 1` の加群 | 無 | 加群。座標つきの格子になる（源は `range_sourceFormOfValues`） | 13、35、18、5 |
| `Kernel.raises d d' c`（ThetaLift/Chain/KernelGauge:34） | $\{\Phi:\forall g,h,\xi,\ \mathrm{gauge}(\ldots)\le\max(c,0)\cdot\mathrm{gauge}(\xi)\}$ | 無（∀） | できる：ゲージについての作用素ノルム。$\max(c,0)$ は $0$ を入れるための細工 | 24／18／6 |
| `LeastValLE C μ m n ν r`（ThetaFunction/FormalGroup/LeastValuation:344） | $\exists H_c,\alpha_c,\ \sum\alpha_c=\nu,\ p^{-r}\le\prod\|\mathrm{coeff}\|$ | ∃ | 下限としてはできる。実現されるかは見ていない。同じ型 | 24／17／7 |
| `IsVacuumCombination V B f`（ThetaFunction/Vacuum/VacuumCombinations:15） | $\exists r,\ \forall\sigma\ \sum\|\sigma r_x\|\le B,\ f=\sum r_x\cdot(\ldots)$ | ∃ | 表示についての下限（原子ノルム）。自然な量ではない | 5／5／0 |
| `Selmer.DenominatorLe ι O e₀ Z β`（ThetaLift/Descent/FalseLifts:130） | $\exists\Lambda\in\mathrm{End}(Z),\ e^{-\dim Z\cdot\#r\cdot\beta}\le\|\iota\det\Lambda\|,\ \forall y$ 整で直交 … $\Lambda(\mathrm{pr}\,y)$ 整 | ∃ | 指数と同じ型。射影の像の格子の指数として量になるはず（推測） | 8／7／1 |
| `ClearsProjection ι ϑ j β`（GoodTwists/Statement:47） | 同じ形（$Z$ = 持ち上げの像） | ∃ | 同上 | 5／4／1 |
| `HasDenominatorsLe`（同:59） | `ClearsProjection` ∧ $\forall$ 試験形式、$\|\iota\langle\cdot,\cdot\rangle\|\le e^{\beta'}$ | ∃＋∀ | 後半は $\sup$ | 6／4／2 |
| `HasSmallRatios θ ratioBound`（同:75） | 互いに素 ∧ $\forall\iota,j,p,s,\ \|\iota(\mathrm{ratio})^{-1}\|\le e^{\mathrm{ratioBound}(p)}$ | 無（∀） | できる：$p$ ごとの $\sup$ | 10／8／2 |
| `TwistedLengthLe`（GoodTwists/Selmer/Line:157）、`HasDivisibleSelmerLengthLe`（LiftRepresentations/SelmerHypotheses:405） | $\forall^{\mathrm f}O',\ \exists$ 模型、`normLength` $\le b$ | ∀ᶠ∃ | 大きい $O'$ で安定する値として量になるか、見ていない。担当外 | 8、21 |
| `divisibleLength`（Selmer/Line:149）、`relLength`（Lib） | 長さ（$\mathbb N_\infty$） | — | すでに量（離散付値環） | 6、52 |
| `Selmer.fittingIdeal N`（Lib FittingIdealsAndLengths:568） | $\langle\det B:B$ の行 $\in N\rangle$ | — | すでに量（イデアル）。使い手は GoodTwists/FirstOrder だけ | 14／13／1 |
| `HasLiftLocalDefectBound`、`BoundsSelmer`、`IsSmallTwist`、`IsTorsionLevel` | ガロア側の評価の束 | ∀ᶠ∃ ほか | 担当外。定義だけ見た | 5、5、12、6 |
| `HasLogBound D u F l`（Setting/Magnitudes:55） | $\lvert F\rvert\le e^l$ か $e^l\le F$（型クラス） | 無 | 量 $F$ はもう見えている | 51／41／10 |
| `IsNearIsometry A ε`（LinearAlgebra/HilbertSchmidt:139） | $\forall U,\ \dim U-\varepsilon\dim S\le\|A\,\mathrm{pr}_U\|^2$ | 無（∀） | できる：$\mathrm{tr}((1-A^*A)_+)$ | 9／8／1 |
| `IsSpread B η`（LinearAlgebra/FewTranslates:35） | $\forall F,\ \exists s,\ \dim B_s^{-1}F\le(\frac{1+\alpha}2+\eta)\dim V$ | ∀∃ | $\min_s$（有限）。量にする得は小さい | 5／4／1 |
| `HasWeightNormSqLe κ F b`（LowerBound/ComparisonGeometry/LineCoordinates:61） | $\exists\xi,\ \mathrm{toPoly}\,\xi=F\wedge\mathrm{weylNormSq}\,\xi\le b$ | ∃ | `toPoly` が単射なら量（見ていない） | 5 |
| `HasAbsUpToNormPower`（LowerBound/Chain/Moduli:190、NumberTheory 版） | $\exists C,\ \|c_\vartheta\|^2=C\,(\mathrm{Nm}Q)^kf_\vartheta^2$ | ∃（定数） | 等式の形。評価ではない | 10、7 |
| `TameChar.IsIntegralMeasure F` | $\exists$ 点と係数、係数が整 | ∃ | 整性の述語 | 7 |
| `IsIntegralAndSmall`、`IsIntegralFormTuple`、`IsTestForm` | ゲージ $\le1$、共役のノルム $\le$ | 無（∀） | 整性と大きさの束 | 4、7、13 |
| `HasDeepLevelSizes`、`DiagramWeightBounds`、`HasBoundedIncrements`、`AdmissibleFieldBounds`、`RankBoundsFromWeightAndSignature` | パラメータの不等式の束 | 無 | 量は見えている | 20、6、8 |
| `IsBoundedInCell`、`IsOpenCellBound`、`IsKernelBound`、`HasLocalBounds`、`GaugesDifferLe`、`IsIntegralBoundedOrbitCover` | PoincareMap・シーソーの評価の束 | 一部 ∃ | 担当外。定義だけ見た | 24、10、8、3、6、17 |

主不等式の道筋で、指数と余長を作る所・使う所（証明を読んだ）：
- `ColengthDvd` を初めに作るのは 4 か所：`of_le`、`colengthDvd_inf_comap_span`（行列を直接書く）、`of_det_dvd`（スミス）、`of_diagonal`。
- 使う（分解する）のは 3 か所：`indexAtLe_of_colengthDvd`、`relLength_le`（未使用）、規則の証明の中。
- `SignedIndexAtLe` を作るのは 1 か所、使うのは 1 か所（積公式の補題）。

## 1. 今の証明が実際に使っているもの
読み方：証明を読んだ（Colength.lean の全部、ElementaryDivisorTheorem の 340 行以降、HeckeEdgeCoordinates の 290 行以降、MarkOperator、ExceptionalSourceValuation、LevelPrimeColength、ColengthAtLevel、LocalDivisibility、ProjectedPoincareIndex、TwistedLatticeIndex、TwistedLattice、MainInequality の 100〜310 行、TheoremC）。

下から順に：

| # | 宣言 | 環 | $M$ | $N$ | 規則 |
|---|---|---|---|---|---|
| 1 | `colengthDvd_range_pairingMap_mul_edgeRestriction` | 一般の付値整域 $O$（標数 0） | $\top\subset O^{V\times\mathrm{Exp}}$（自由） | $\mathrm{range}(A)+p^m\top$（有限生成、$p^mM$ を含む） | `colengthDvd_mul_mul_of_smul_top_le`、`of_dvd` |
| 1' | `colengthDvd_mul_mul_of_smul_top_le` | 同 | $\top$ | $\mathrm{range}(d'Ad)+z\top$ | `of_det_dvd`×2、`trans`×4、`map`×2、`of_le`、`colengthDvd_top_smul_top`、`colengthDvd_sup_span` |
| 2 | `elementary_divisors_edgeHeckeOperator` | 同 | $\top\subset(X\to\mathrm{Exp}\times H\to O)$ | $\mathrm{range}(\text{ヘッケ})+p^m\top$ | `map`（`regroup`。像の包含だけを使う） |
| 3 | `elementary_divisors` | 同 | `f.range`（一般の加群の中。$f$ の単射は仮定しない） | $YM+p^mM$ | `map_of_intertwines`（→`map`） |
| 4 | `isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle` | `embValRing` | `IntegralSourceForm`＝`range(sourceFormOfValues)`（自由、階数 $\dim$） | $YM+p^{j_0}M$ | 無し（`range_sourceFormOfValues` で書き換え） |
| 5 | `IsMarked.isOntoUpToColength_scaledHeckeOperator` | 同 | 同 | 同 | 実数の上界を広げるだけ |
| 6 | `IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow` | 同 | 同 | $Y^mM+p^{j_p}M$ | `IsOntoUpToColength.prod`（長さ $m\cdot\#\Lambda$ のリスト。中は `comp`＝`trans`＋`map`） |
| 7 | `colengthDvd_integralFormAt_diagPointN`（$p=N$） | 同 | $\mathcal A^\vee$ | $\mathcal A^L$ | `of_diagonal`、`map`（`incl`）、`comap`（`ev`） |
| 8 | `colengthDvd_comap_upOperator_pow`、`upIntegralExponent_spec` | 同 | $\mathcal A_\iota$＝`IntegralFormAt SourceForm 1` | $(\mathrm{Up}^i)^{-1}\mathcal A^L$ | `comap`、帰納で（`trans`＋`comap`）×$(\varrho+1)$ |
| 9 | `localSourceModule_spec` | 同 | `IntegralSourceForm` | $S_p$ | 4 つの場合：`of_le`、`of_le`、`of_dvd`（床）、`comap` |
| 10 | `colengthDvd_comap_zpow_smul_projectedPoincare` | $\mathcal O_\iota$ | `integralRamifiedAt ι`＝$M\cap\mathrm{Ram}$ | $A_s^{-1}(\mathcal T_\iota)$（格子か不明） | `comap` |
| 11 | `signedIndexAtLe_projectedPoincare` | 同 | $A_s(M\cap\mathrm{Ram})$ | $\mathcal T_\iota$ | `map`、`indexAtLe_of_colengthDvd`、`indexAtLe_card_mul`（`of_comp_equiv`、`sumElim`）、`signedIndexAtLe_of_zpow_smul` |
| 12 | `star_inequality` | — | — | — | `SignedIndexAtLe.mono`、素数についての和 |
| 13 | 積公式の補題 | — | — | — | `mem_integralVectors` をひねり一つに。$\gamma\cdot1$ のブロックで延ばす |

規則ごとの使用回数（道筋の上。宣言の数／呼ぶ所の数）：

| 規則 | 宣言 | 所 | | 規則 | 宣言 | 所 |
|---|---:|---:|---|---|---:|---:|
| `of_le` | 5 | 7 | | `of_det_dvd`（スミス） | 1 | 2 |
| `of_dvd` | 3 | 3 | | `of_diagonal` | 2 | 2 |
| `trans` | 5 | 9 | | `colengthDvd_top_smul_top` | 2 | 2 |
| `comap` | 4 | 5 | | `colengthDvd_sup_span` | 1 | 1 |
| `map` | 7 | 8 | | `IsOntoUpToColength.prod` | 1 | 1 |
| `comp` | 1 | 1（`prod` の中） | | `map_of_intertwines` | 1 | 1 |
| `indexAtLe_of_colengthDvd`、`indexAtLe_card_mul`、`signedIndexAtLe_of_zpow_smul`、`SignedIndexAtLe.mono` | 各 1 | 各 1 | | | | |

- 使われていない：`ColengthDvd.relLength_le`、`colengthExponent`、`IsOntoUpToColength.colengthExponent_spec`、`IndexAtLe.mono`。
- 気づいたこと：
  - 定理 A(b) の費用は $\#t\cdot l_p$ で、族の大きさ $n$ によらない。ブロックごとに $l_p$ を一度払うからである。
  - $p=N$ の所で Lean が示しているのは包含だけ：$\mathcal A^\vee\le\mathrm{ev}^{-1}(O^J)$ と $\mathrm{ev}^{-1}(A\,O^J)\cap\mathrm{SourceForm}\le\mathcal A^L$。等号は示していない。
  - `sourceFormOfValues` の単射は、補題になっていない（`freeLevelEquiv.symm` と包含の合成なので、出る）。

## 2. 今の証明の筋のまま、途中も量にする場合
読み方：自分の数学の議論。Lean には無い。Lib にあるものは主張を読んだ。

**量の候補。**
- α（数）：座標つきの格子 $\Lambda=c^{-1}(\mathcal O^J)$（$c$ は単射）で $N_\Lambda(w)=\max_I\|\iota\det c(w)_I\|$。余長も同じ量で書ける：$M$ の基底 $b$ で $p^{\mathrm{colen}(M,N)}=N_{M\cap N}(b)$。$M\cap N$ の座標は、$M$ と $N$ の座標を並べたもの。
- β（イデアル）：`indexIdeal N Φ := fittingIdeal (N.comap (linearCombination Φ))`。仮定なしで定義できる。付値環の上で `ColengthDvd M N z` $\iff\forall\Phi\subset M,\ z\in$ `indexIdeal N Φ`。
- ウ（源の側の数）：$\tau_m(A)=\min\{v(\mu):\mu$ は $[A\mid p^m1]$ の $d$ 次の小行列式$\}=\min_k(\delta_k(A)+(d-k)m)=\sum_i\min(v(d_i),m)$。

**規則ごとに、量だけで証明するのに要るもの。**

| 規則 | 量の形 | 量だけの証明に要るもの | あるか |
|---|---|---|---|
| `of_le` | $N\supseteq M\Rightarrow\mathrm{colen}=0$ | 無し | — |
| `trans`（$P\le N\le M$、基底つき） | $\mathrm{colen}(M,P)=\mathrm{colen}(M,N)+\mathrm{colen}(N,P)$ | $\det$ の乗法性 | Mathlib |
| `trans`（包含なし） | 不等式 | 下の `comap`・`map` | — |
| `comap`（部分）、`indexAtLe_of_colengthDvd` | $N_{M\cap N}(w)\le N_M(w)\,N_{M\cap N}(b_M)$ | コーシー・ビネ＋単位列で補う議論（R6） | `det_mul_eq_sum_minors`（Lib MinorProducts:345）。補う議論は新しく書く |
| `map`（商） | $\mathrm{colen}(\pi M,\pi N)\le\mathrm{colen}(M,N)$ | ラプラス展開（複数行）と、全射を座標の射影に直すこと。または $v(\mathrm{Fitt}_0)$ の商での単調性 | 見当たらない |
| `comp`・`prod` | $\tau_m(AB)\le\tau_m(A)+\tau_m(B)$ | 完全列 $T_B\to T_{AB}\to T_A\to0$ と $v(\mathrm{Fitt}_0)$ の加法性。小行列式の恒等式だけでは出ない | 無い（Lib の長さは離散付値環だけ） |
| `of_det_dvd`（生成元で与えた部分格子） | $N\supseteq B\,M\Rightarrow N_{M\cap N}(b_M)\le\|\det B\|^{-1}$ | R1（$u=B$）。$M\cap N$ の座標が要る | 易しい |
| 同、族へ | $N_{BM}(w)\le\|\det B\|^{-1}N_M(w)$ | 「$B$ が整なら $B^{-1}$ の小行列式は $\|\det B\|^{-1}$ 以下」。ヤコビの補小行列式の恒等式か、スミス標準形 | スミスは Lib（`smith_normal_form`）。ヤコビは見当たらない |
| `of_diagonal`、`top_smul_top` | $\mathrm{colen}=\sum v(d_j)$、$d\cdot v(a)$ | 対角行列の行列式 | Mathlib |
| `mul_mul` の真ん中の段 | $\tau_m(A)\le d\,v(a)+m\,\#s$ | コーシー・ビネ二回（`TruncatedColength.lean` の注釈） | Lib |
| `mul_mul` の外側（$d'$、$d$ を掛ける） | $\tau_m(d'Ad)\le v(\det d')+v(\det d)+\tau_m(A)$ | `comp` と同じ | 無い |
| `indexAtLe_card_mul` | $N(w\sqcup w')\le N(w)N(w')$ | ラプラス展開、または R1＋R2 | 後者は易しい |
| `signedIndexAtLe_of_zpow_smul` | $N(aw)=\|\iota a\|^nN(w)$（等式） | 行についての斉次性 | Mathlib |

- **要点**：「$\min\le c$」は存在の主張である。源の側の積の規則は、証人（行列の合成）で証明するのが本来の形で、今の述語はその正直な書き方である。
- $\max$ の側（目標の指数、条件で与えた部分格子の余長）は、全称の主張で、規則は恒等式から出る。

**途中の加群が格子であること。**

| 加群 | 要ること | どう示すか |
|---|---|---|
| `IntegralSourceForm` | 基底と全単射な座標 | `range_sourceFormOfValues`＋単射（数行） |
| $YM+p^jM$ | $\tau$ は生成元で定義するので、自由性は要らない。座標が要るなら、最良の小行列 $B$ の $B\,M$ に替える | 有限の最小を選ぶだけ |
| $\mathcal A^\vee$、$\mathcal A^L$、$(\mathrm{Up}^i)^{-1}\mathcal A^L$ | 座標つき（$\mathcal A^L=\mathrm{ev}^{-1}(A\,O^J)$ の等号）。または $S_N$ の定義を明示の格子に替える | 等号の逆向きは未証明。同じ計算で出ると推測 |
| $M\cap\mathrm{Ram}$ | 座標は $M$ の座標の制限（単射） | 無料。基底は要らない |
| $\Lambda_{\vartheta,\iota}$（目標） | 座標 | 源の補題の、指標つきの写し。Lean に無い（前の調査 1・2 と同じ見立て。材料の主張は確かめた） |
| $\Theta_\vartheta^{-1}\Lambda_{\vartheta,\iota}$ | 座標 $c\circ\Theta_\vartheta$ | `injective_lift_targetLattice` |
| `f.range`（`elementary_divisors`） | 一般の加群。数にはならない | β（イデアル）で述べるか、$f$ に単射を仮定する |

- 単射な座標で定義すれば、「有限生成でねじれなし $\Rightarrow$ 自由」（主張 B）は、どこにも要らない。
- 等式が要る所：無い。well-defined（座標によらない）には R1＋R2 が要る。
- 作業の量（推測）：
  - 主張だけを量にして、証明は述語との同値で渡す：400〜600 行。
  - 源の側の規則まで量だけで証明し直す：$v(\mathrm{Fitt}_0)$ の理論で、さらに 600〜1000 行。得るものは少ない。

## 3. 証明の筋を変える場合
読み方：自分の数学の議論と案。Lean には無い。使う側（積公式の補題）は証明を読んだ。

**(ア) ひねりごとに運ぶ。**
- 変わる所：`colengthDvd_comap_zpow_smul_projectedPoincare` の $N$ を $(\Theta_\vartheta A_s)^{-1}\Lambda_{\vartheta,\iota}$ に替える。`comap` の証明は同じ（`zpow_smul_lowerChainAtLevel_projectedPoincare_mem_integralForm` を直接使う）。
- `indexAtLe_*` は、一般の部分加群についての主張にする（構造体はもう一般の $M$ で書いてある）。
- 結論は「$p\nmid q_\vartheta$ のすべての $\vartheta$ で」になり、今の「共通の $u$」より弱い。積公式の補題には足りる（`h_int` が取り出すのはひねり一つ）。
- 消える：`integralVectors`、`mem_integralVectors`、`mem_integralVectors_targetLattice`、`zpow_smul_projectedPoincare_mem_integralVectors`。
- 得：$N$ が座標つきの格子になり、数として定義できる。単独でも 50 行ほどの書き換えで済む。

**(イ) 小行列式で運ぶ。**
- 定数倍（R3）は等式。ブロック（R4）は不等式（ラプラス＋超距離）。部分族は R4 の特別な場合。整な写像（R5）は R1＋R2 で一行。
- 源の余長から目標へ（`indexNorm_image_le`）：$N_\Lambda(y)\le\|\iota a\|^{-n}\cdot N_{M\cap S}(b_M)^{\#t}$。R4・R5・R6・R3 の合成で、行列 $u$ は主張に出ない。証明の中では、クラメル（R2）を R5 の中で使う。
- R6 はコーシー・ビネだけで出る。$c_{M\cap N}(w)=C_w\cdot[1\mid G_0]$ で、$[1\mid G_0]$ の $n$ 行の小行列式は、単位列で補うと $d$ 次の小行列式になる。これが `of_det_dvd`（スミス）＋`indexAtLe_of_colengthDvd` の代わりになる。

**(ウ) 余長を行列で運ぶ。**
- 単因子の定理の結論は、もともと行列についての主張である（#1、#2 は $\top\subset O^E$ の上）。
- `IsOntoUpToColength p ⊤ m A c` $\iff\exists l\le c,\ p^l\in$ `fittingIdeal (range A + p^m ⊤)` $\iff\lceil\tau_m(A)\rceil\le c$。$\tau_m(A)=\sum_i\min(v(d_i),m)$ で、問いのとおり。
- 読み方が良くなる：「$m$ 以上の単因子の割合は $\theta$ 程度、残りの付値の和は定数倍」。
- 一般の付値整域 $O$ には実数のノルムが無い。そこでは `fittingIdeal` で述べるのが自然である。
- 積の規則の証明は、証人のままがよい（2 節）。

**(エ) グラム行列式で運ぶ。**
- 不可。$\|\iota\mathrm{Gram}(\Theta y)\|$ は指数より小さくなりうる（$\iota$ で等方的な方向）。
- 反例：$\Lambda_\iota=\mathcal O_\iota^2$、$\Lambda_{\bar\iota}=\mathcal O_{\bar\iota}^2$、$y=(1,\alpha)$、$\alpha=\sqrt{p^k-1}$、$z=(0,1)$。$\mathrm{Gram}(y)=p^k$ だが $\mathrm{Gram}(y\sqcup z)=1$、$N(y)=1$。
- 正しい形は R7：$\|\iota\det\mathrm{Gram}(\Theta w)\|\le N_{\bar\iota}(\Theta w)\,N_\iota(\Theta w)$。指数が上で、グラム行列式が下である。
- 積公式の補題は、この不等式と R4・R3 で、$u$ なしに書ける（`norm_pow_mul_det_gram_le_indexNorm_mul`）。
- 補足：$y\sqcup z$ は $V$ の基底なので、$X_\iota$ は「格子の対 $(L_{\xi,\bar\iota},L_{\xi,\iota})$ の判別式 $\times$ 基底の取り替えの行列式」である。判別式の分（$\le1$）は捨てている。

**(オ) 二つの主張に分ける。**
- (i) 元の主張：$\varphi\in S_p\cap\mathrm{Ram}$、$p\nmid q_\vartheta$ なら $p^{-g_p}\Theta_\vartheta(P_s\varphi)\in\Lambda_{\vartheta,\iota}$。今の補題二つを合わせるだけ。
- (ii) $\mathrm{colen}_p:=\mathrm{colen}(M,S_p)\le\mathrm{allowedLoss}_p\cdot\dim$。ひねりにも $\iota$ の取り方にも、主張の形としてはよらない数。`localSourceColengthExponent`（床）が消える。
- 指数への読み替え (iii) の場所：一般の補題 `indexNorm_image_le` を Lattice に置き、当てはめを UpperBound の最後（定理 A(b) の系）に置くのが自然と見る。理由：
  - 定理 C の入口は「すべての許される $\vartheta$ で $N_{\iota,\vartheta}(y)\le p^{e_p}$」という、目標の側だけの主張に保てる。
  - 主不等式は、$\#t$ と $n$ を知っている所で $e_p$ を組む（今と同じ）。

**(カ) 自分の案：直和で一度に。**
- `indexAtLe_card_mul`（$s$ ごとのブロック対角の帰納）の代わりに、源の側で $M^t\supseteq S_p^t$ を取り、$F=\sum_sA_s\circ\mathrm{pr}_s$ を一つの整な写像と見る。
- $\mathrm{colen}(M^t,S_p^t)=\#t\cdot\mathrm{colen}_p$ は、ブロック対角の基底の行列式。「$\#t$ 倍」が、源の側の量の等式として見える。
- 作業は今と同じくらい。読み方の得だけである。

**(キ) 自分の案：イデアルを量にする（β）。**
- 述語を「`fittingIdeal`／`indexIdeal` への所属」と読み替える補題を足すだけ（150 行ほど）。証明は一切変わらない。
- $\mathcal T_\iota$ のままでも、一般の $O$ でも通る。下限が実現されるかは「イデアルが単項か」で、問題にならない。
- 弱み：イデアルの定義が「運ぶ行列の行列式の全体」なので、存在を集合に畳んだだけ、とも読める。紙の「加群の指数 $[M:N]$」に当たる（文献は記憶で、確かめていない）。

## 4. 比較と勧め
読み方：自分の見立て。行数は推測。

| 道 | 消える述語 | 残る述語 | 新しく要る補題 | 変わる主張 | 量 | 危ない所 |
|---|---|---|---|---|---|---|
| 今のまま＋出口の系（前の調査の案） | 無し | 全部 | R1、目標の座標 | 系を足すだけ | 小 | 見かけだけ、という人の懸念に当たる |
| (キ) イデアル | 無し（読み替え） | 全部（同値つき） | `colengthDvd_iff_forall_mem_indexIdeal` ほか | 無し | 小（150） | 「量」と認めるかは人による |
| (ア) だけ | `integralVectors` | 指数・余長 | 無し | `colengthDvd_comap_zpow_…`、`signedIndexAtLe_projectedPoincare`、積公式の補題、定理 C、`TwistedLattice` の使い方 | 小（50〜100） | 無い |
| **(ア)＋(オ)＋(イ)（勧め）** | `IndexAtLe`、`SignedIndexAtLe`、`MapsIntoSubmoduleWithDetNormBound`（と `fromBlocks`）、`integralVectors`、`indexAtLe_of_colengthDvd`、`indexAtLe_card_mul`、`IndexAtLe.sumElim`・`of_comp_equiv`・`mono`、`signedIndexAtLe_of_zpow_smul`、`SignedIndexAtLe.mono`、`norm_pow_mul_det_gram_le_of_complex_matrix`、`localSourceColengthExponent` | `ColengthDvd`（Colength.lean・ElementaryDivisors・LevelPrimeColength の中の証人）、`IsOntoUpToColength` | `LatticeCoord`、R1〜R7、`targetCoord`、`indexNorm_image_le`、述語 $\Rightarrow$ 量（源の余長） | `localSourceModule_spec`、`signedIndexAtLe_projectedPoincare`（→三つ）、`covolume_add_index_nonneg_of_signedIndexAtLe`、`integral_forms_long_of_signedIndexAtLe`、`star_inequality` の `he` | 中（600〜900） | $p=N$ の座標（等号）。目標の座標の補題。`ι.place` と `PadicPlace` の型合わせ。ℝ≥0 と `rpow` の行き来 |
| 上＋(ウ)（主張だけ $\tau$ に） | さらに `IsOntoUpToColength` | `ColengthDvd`（Colength.lean の中だけ） | `fittingIdeal_range_sup_smul_top`、`isOntoUpToColength_top_iff` | `elementary_divisors(_edgeHeckeOperator)`、`isOntoUpToColength_*` の 3 つ | ＋200〜300 | `f.range`（単射でない $f$）の扱い |
| 全部を量だけで証明 | `ColengthDvd` も | 無し | $v(\mathrm{Fitt}_0)$ の加法性・単調性、ヤコビかスミスの小行列式版、複数行のラプラス | Colength.lean の全部、ElementaryDivisorTheorem の最後の 200 行 | 大（＋600〜1000） | 新しい理論。割に合わない |

**勧め：(ア)＋(オ)＋(イ)。余力があれば (ウ) の主張だけ。**
- 理由 1：目標の側は、量にすると証明も量だけになる（最大の側）。存在は本当に消える。積公式の補題まで $u$ が出ない。
- 理由 2：源の側は、量にしても証明は証人のままである。だから、主張だけを量にし、証人の計算を Colength.lean に閉じ込めるのが正直な形と見る。
- 理由 3：出口が、ひねりによらない一つの数 $\mathrm{colen}_p$ と、元の主張に分かれる。文書の「定理 A(b) に寄せた形」と同じになる。
- 理由 4：丸めが二つ消える（自然数 $l$、床関数）。最終の不等式の数は変わらない。
- 順番の案：(ア) → 目標の座標と R1〜R7 → 積公式の補題と定理 C の仮定 → 定理 A(b) の三つの主張 → (ウ)。
- 「全部を量に」は、源の側の証明については割に合わない。割に合うのは、主張の全部と、目標の側の証明までである。

## 5. 定理 B の側
読み方：主張と定義を読んだ（TheoremB.lean、HilbertSchmidt.lean の定義、FewTranslates.lean の定義と主定理の主張）。量の議論は自分のもの。Application の 2 ファイルは宣言の一覧だけ見た。

- 同じ型（存在を隠した「以下」）は無い。
- `IsNearIsometry A ε`：全称だけ。$\dim U-\|A\mathrm{pr}_U\|^2=\mathrm{tr}((1-A^*A)\mathrm{pr}_U)$ なので、量は $\mathrm{tr}((1-A^*A)_+)$（正の固有値の和）。上限は正の固有空間で実現される。述語は「量 $\le\varepsilon\dim S$」そのもの。使い手は 9 宣言。
- `IsSpread B η`：∀∃。$s$ は有限集合の最小で、量は $F$ ごとの $\min_s\dim B_s^{-1}F$。定理 B の中でしか使わない（5 宣言）。量にする得は小さい。
- 定理 B の結論の $\exists t$（平行移動の集合）は、選ぶものそのもので、評価を隠す存在ではない。
- 主不等式の `h_moment`、`ht_card`、`h_fill` は、数の不等式で述べてある。

## 確かでない所
- Lean の案は、どれもコンパイルしていない。添字の型（`Fin n ↪ J`、`E ⊕ E`）、転置（`fittingIdeal` は行で定義）、ℝ≥0 と `rpow` は確かめていない。
- R6 のコーシー・ビネの議論、$\tau_m$ の三つの形の一致、`mul_mul` の真ん中の段は、紙の上の議論である。
- 「$\tau_m(AB)\le\tau_m(A)+\tau_m(B)$ は小行列式の恒等式だけでは出ない」は、「私には短い道が見えない」の意味で、不可能の証明ではない。
- $p=N$ の $\mathcal A^L=\mathrm{ev}^{-1}(A\,O^J)$ の等号（逆向き）は、推測である。成り立たなければ、$S_N$ の定義を明示の格子に替える。
- 目標の側の座標の補題は、Lean に無い。材料の主張は確かめたが、指標つきの証明は書いていない。
- ヤコビの補小行列式の恒等式、複数行のラプラス展開は、Lib の MatrixMinors と名前の grep で見当たらなかっただけ。Mathlib は調べていない。
- `regroup` が全単射かは見ていない（像の包含しか使われていない）。
- `DenominatorLe`・`ClearsProjection` が量になる、は推測。GoodTwists・PoincareMap の述語は定義だけ見た。
- 棚卸しの数は、機械の集計の「使う宣言の数」で、作る所と使う所を分けていない（指数と余長だけ、読んで分けた）。
- 行数の見積もりは推測である。
- 「加群の指数」の文献は記憶で書いた。

リポジトリの中は、何も書き換えていない。ビルドもしていない。途中で、定義の写し 1 つを scratchpad に置いた（`/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantAB1_defs.txt`）。

残したファイル（コンパイルしていない。冒頭の注釈に、何の案か・依存する宣言・`sorry` の理由）：
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantAB1/IndexIdeal.lean`（β：イデアルとしての指数、述語との同値）
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantAB1/PluckerRules.lean`（α：座標つきの格子、規則 R1〜R7、量だけの積公式の段 3）
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantAB1/TruncatedColength.lean`（ウ：$\tau_m$、単因子の定理の量の形、$\mathrm{colen}_p$）
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantAB1/TheoremAbRoutes.lean`（(ア)(オ)(カ)：定理 A(b) の三つの主張、積公式の補題の仮定、(エ) の反例）
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantAB1/TheoremBDefect.lean`（定理 B：`isometryDefect`）
