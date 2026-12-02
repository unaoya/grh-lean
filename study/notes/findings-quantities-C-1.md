# 量への書き換え：定理 C の側（調査 1）

## 結論（30 行以内）
- **高さは、乗数 $H$ を名指しすれば、存在を含まない二つの量に分かれる。** (a) $\mathrm{arch}(H)=\sup_{\sigma}|\sigma H|$、(b) $\mathrm{size}_p(w)=\sup_{\iota\mid p}|\iota(w_\iota)|_p$。どちらも $[0,\infty]$ の値でいつでも定義される。
- ただし、この二つは上限なので、「量 $\le$ 数」は「すべての $\sigma$（すべての $\iota\mid p$）で $\le$」と同じ文である。消えるのは $\exists H,\alpha,h$ と、述語の中の素数の和だけである。
- 積公式の一番下の補題 `nonneg_of_norm_le_of_sum_mul_log_le` は、もうこの形である（一つの名指しした数、$\forall\sigma$、$\forall\iota$、和）。`HeightLe` を開くのは、その上の `neg_le_…` 一つだけ。
- **勧める道は (ア)**：高さという中間の概念を無くす。一つの数 $W=H\cdot\mathrm{Gram}(1)$ を置き、三種類の主張に分ける。
  - 無限：ひねらない数 $H$ について $|\sigma H|\le e^{\alpha}$。ひねりも $\iota$ も出ない。
  - 局所：一つの $\iota$ と、$\iota$ で良い一つのひねり $\vartheta$ について $|\iota(\mathcal T(\vartheta))|_p\le p^{t_p}$。族 $\theta$ は出ない。
  - 等式（すべてのひねりで）：$W=|\gamma(\vartheta)|^{2n'}\mathrm{Gram}(\vartheta)\cdot\mathcal T(\vartheta)$。
  - 素数の和と族 $\theta$ は、定理 C の証明の最後に一度だけ。
- この形で、定理 C の主張も、主不等式も変わらない。数も同じになる（正の部分への丸めも要らない）。
- 「比 $Z(1)/Z(\xi_\iota)$ の高さ」は、二つの主張になる（確かめた）。$H\ne1$ の三か所は、どれも証明の中で、無限の `have` と局所の `have` を別々に作ってから `of_mul_le` に渡している。分けるのは取り出すだけである。
- 三つのうち二つ（比較作用素の行列式）は、分けた形の補題がもうある（`norm_map_det_liftCompression_le`、`norm_padic_det_liftCompression_le`）。
- (イ)「体積 $Z(\psi)$ そのものを素点ごとに運ぶ」は、そのままでは通らない。$Z_j(\vartheta)$ の局所の値には、ひねらない定数 $C=\det U^\circ$ が入り、$C$ には $p$ 進の評価が無い。運べるのは、払った数 $H\cdot Z(1)/Z(\vartheta)$ だけで、これは (ア) である。
- $H$ を完全に名指しするには、存在定理から出ている三つ（短い基底、貼り合わせの格子、試験形式の定数 $c_0$）を、定義にするか、引数にする必要がある。比較作用素は、もう引数の形（`IsComparisonOperator j U`）。$c_0$ は証明の中では明示の式（$t\cdot L_{\mathrm{twist}}\cdot L$）。
- 主項の出どころが、主張に見えるようになる：$-\sum_\tau\mathrm{jetSize}$ は $\mathrm{mult}$ の無限素点の評価、$+\sum_\tau\mathrm{primeSum}$ は試験形式の局所の損 $\mathrm{lps}_p$ の和。
- 代数性は、量の形でも同じ所から出る。$\mathrm{size}_2(\text{定数 }W)<\infty$ が、Lib の補題の仮定そのもの。「$p$ の上のすべての $\iota$ で一様」は、上限 (b) に入っている。
- 共体積 `CovolumeLe` は $\forall\sigma$ の形で、存在を含まない。量 $\sup_\sigma\det G_\sigma(y)$ にできる。`volume`、`normSqAt` は、もう量（定義）である。
- 良いひねりの側：`HasSmallRatios` は名指しした数の評価（存在なし）。`ClearsProjection`・`DenominatorLe` は作用素 $\Lambda$ の存在を隠す（合同の指数）。`HasDenominatorsLe.mainPair` は $\forall$ の評価（存在なし）。`TwistedLengthLe`・`HasDivisibleSelmerLengthLe` は離散付値環の上の本当の長さだが、「十分大きい係数環で」と格子の存在を含む。
- `ClearsProjection` を量にするには、整な形式が自由であること（前の調査の主張 A・B）が要る。Lean に無い。ここは述語のままが割に合う。
- 作業の見立て（道 (ア)）：13 ファイル前後、主張の変更 11、削除 10、新しい補題 12 前後。新しい数学は無い。危ないのは、数の和の補題（単位が二つ）と、$c_0$ の定義化。
- Lean の案は 4 ファイルに残した。コンパイルしていない。積公式の補題の新しい形は、証明まで書いた（`sorry` 無し、未確認）。

## 共通の課題 0：棚卸し
読み方：定義は全部読んだ。作る所・使う所の数は、依存のデータ（主張に現れる宣言）を、結論側／仮定側に機械で分けたもの（道具は末尾）。自分の名前空間の補題（`HeightLe.mul` など）は数に入っていないので、括弧で足した。「量にできるか」は自分の判断。

| 名前（場所） | 定義（式） | 存在 | 量にできるか | 作る／使う |
|---|---|---|---|---|
| `HeightLe c y`（Lattice/Heights:45） | $\exists H\ne0,\alpha,h\ge0$：$\forall\sigma\,|\sigma H|\le e^\alpha$、$\forall\iota\,|\iota(Hy_\iota)|\le p^{h_p}$、$\forall T\ \alpha+\sum_T h_p\log p\le c$ | $H,\alpha,h$ | $H$ を名指しすれば、二つの上限に分かれる。$H$ を動かす下限は $-\infty$ になりうる | 10（＋計算 9）／1（＋中の 1） |
| `IndexAtLe ι y a`（Lattice/TwistedLatticeIndex:135） | $\exists u\in M_S(\mathcal O_\iota)$：$p^{-a}\le|\iota\det u|$、$u\,y\subset\mathcal T_\iota$ | $u$ | ひねり一つ分なら量（前の調査）。$\mathcal T_\iota$ のままでは不可 | 2／0（中間だけ） |
| `SignedIndexAtLe ι y a`（同:140） | 同じ、$u\in M_S(\mathbb C)$ | $u$ | 同上 | 2／2 |
| `MapsIntoSubmoduleWithDetNormBound u y M a`（同:52） | $p^{-a}\le|\iota\det u|$ かつ $u\,y\subset M$（$u$ は引数） | なし（$u$ は引数） | 構造体。`IndexAtLe` の中身 | 出現 5 か所 |
| `CovolumeLe y c`（Lattice/TwistedLattice:74） | $\forall\sigma$：$|\det\mathrm{formGram}(G,\sigma c(\Theta_1y))|\le e^c$ | なし | できる：$\sup_\sigma$（$[0,\infty]$） | 1／2 |
| `ColengthDvd M N z`（Lattice/Colength:39） | $\forall n,\Phi\subset M\ \exists m$：$\det m\mid z$、$m\Phi\subset N$ | $m$ | $M$ 自由、$M\cap N$ 格子なら $v(\det)$（前の調査） | 9（＋計算）／1 |
| `IsOntoUpToColength p M n y c`（同:108） | $yM\le M$ かつ $\exists l\le c$：`ColengthDvd M (yM+p^nM) (p^l)` | $l$、$m$ | 同上。$l$ は自然数への丸め | 5／0 |
| `GaugeLe d c φ`（Lib PAdicGauge:177） | $\forall g$：$\mathrm{weylGauge}(gd,\varphi(g))\le c$ | なし | できる：$\sup_g$（類は有限なので最大） | 13／—（使う所は展開） |
| `Kernel.raises d d' c`（ThetaLift/Chain/KernelGauge:34） | $\{\Phi:\forall g,h,\xi,\ \mathrm{gauge}(\mathrm{jet}(\omega(g,h)\Phi)\xi)\le\max(c,0)\,\mathrm{gauge}(\xi)\}$ | なし | できる：作用素のゲージのノルム（上限） | 9／8 |
| `LeastValLE C μ m n ν r`（ThetaFunction/FormalGroup/LeastValuation:344） | $\exists H_c,\alpha_c$：$\sum\alpha_c=\nu$、$p^{-r}\le\prod_c\|\mathrm{coeff}_{\alpha_c}(H_c\Theta)\|$ | $H,\alpha$ | 下限としては量。実現は不明（値群が稠密）。片向き二つになる | 13／1 |
| `IsVacuumCombination V B f`（ThetaFunction/Vacuum/VacuumCombinations:19） | $\exists r$：$\forall\sigma\ \sum_x|\sigma r_x|\le B$、$f=\sum r_x\,\varrho(x)\mathrm{vac}$ | $r$ | 下限（表し方についての $\ell^1$ ノルム）。実現は不明 | 3／2 |
| `Selmer.DenominatorLe ι O e₀ Z β`（ThetaLift/Descent/FalseLifts:130） | $\exists\Lambda\in\mathrm{End}(Z)$：$e^{-\dim Z\cdot\#r\cdot\beta}\le|\iota\det\Lambda|$、$\Lambda\,\mathrm{pr}(y)$ は整、かつ「すべての埋め込みで整な $y'$」との対が整 | $\Lambda$ | 第一の条件は格子の指数（主張 A・B が要る）。第二の条件は、無限個の埋め込みの共通部分の双対で、量にする材料が無い | 3／—（`clearsProjection` と対の評価 2 つへ） |
| `ClearsProjection ι ϑ j β`（GoodTwists/Statement:47） | 上の第一の条件だけ | $\Lambda$ | 格子 $\mathrm{pr}(M)\supseteq Z\cap\Lambda_\iota$ の指数。自由性が要る（Lean に無い） | 2／2 |
| `HasDenominatorsLe ι ϑ j β₁ β₂`（同:59） | `ClearsProjection` と、$\forall$ 試験形式 $\Xi,\Xi'$：$|\iota\langle\mathrm{pr}\Xi,\mathrm{pr}\Xi'\rangle|\le e^{\beta_2}$ | 第一成分だけ | 第二成分は上限の量（内容の積 $/\,\|\varphi\|^2$） | 1／—（成分を使う 2 か所） |
| `HasSmallRatios θ b`（同:75） | $\forall\iota$：$p\nmid N(Q_{\theta\iota})$、$\forall j,p,s$：$|\iota(\mathrm{ratio}^{-1})|\le e^{b_p}$ | なし | もう量の評価（名指しした数の $\iota$ での大きさ） | 1／1（＋補題 4） |
| `IsRegularFamily θ …`（同:85） | 上に加えて $\forall j,\iota$：`HasDenominatorsLe` | $\Lambda$ だけ | 同上 | 1／3 |
| `SelmerDatum.TwistedLengthLe T Q ψ b`（GoodTwists/Selmer/Line:157） | $\forall^{\mathrm{f}}O'$：$\exists\psi'$（$\psi$ の $O'$ での模型）、$\mathrm{normLength}(\ell_{O'}(\mathrm{Sel}))\le b$ | $\psi'$（一意）、「十分大きい $O'$」 | 中身は離散付値環の上の本当の長さ。$O'$ によらないことは Lean に無い | 2／0 |
| `HasDivisibleSelmerLengthLe ψ R Q γ ζ sel`（GoodTwists/LiftRepresentations/SelmerHypotheses:405） | $\forall^{\mathrm{f}}O$：$\exists$ 格子 $u,\psi',\zeta'$：長さ $\le sel$ | 格子 $u$ | 本当の長さ。格子の取り方による（存在が本質） | 1／2 |
| `BoundsSelmer … P`（GoodTwists/Selmer/Line:190） | $\forall O'$（離散付値環）$,x$：$\ell(\mathrm{Sel}(x))\le v(P(x))$ | なし | 量の不等式（長さ $\le$ 付値） | 2／2 |
| `HasLiftLocalDefectBound …`（GoodTwists/Denominators/TraceRelations:686） | $\forall^{\mathrm f}O$、格子ごとに $\exists$ 局所の類：$\sum\mathrm{normLength}(\mathrm{dualDefect})\le r\cdot b$ | 局所の類 | 長さは本当の長さ。類の存在が残る | 主張には出ない（4 か所で展開） |
| `liftValuationBound`（GoodTwists/Denominators/RibetOperators:21） | $sel+2\cdot len\cdot ram+rank\cdot defect+error$ | — | 数（定義） | — |
| `HasLogBound D u F l`（Setting/Magnitudes:55） | $u$ なら $|F|\le e^l$、でなければ $e^l\le F$ | なし | $F$ が量。型クラスで評価を運ぶだけ | 36／— |
| `IsNearIsometry A ε`（LinearAlgebra/HilbertSchmidt:139） | $\forall U$：$\dim U-\varepsilon\dim S\le\|A\,\mathrm{pr}_U\|_{HS}^2$ | なし | できる：$\sup_U$（コンパクトなので最大） | 3／2 |
| `IsAuxiliaryForm γ B y`（LowerBound/AuxiliaryFormSpanning:27） | $\gamma_\vartheta\Theta_\vartheta y$ が整（$p\nmid N(Q)$）、$\forall\sigma\ \mathrm{normSqAt}\le e^B$ | なし | 整性は所属、長さは上限 | 1／0 |
| `IsComparisonOperator j U`（LowerBound/ComparisonOperators/OperatorHeight:149） | 5 条件。評価は $\mathrm{normSqAt}(U_1\varphi,\sigma)\le e^{2\cdot3fmb\log^2b}\,\mathrm{normSqAt}(\varphi,\sigma)$ | なし | 作用素のノルム（上限） | 1／1（＋補題 3） |
| `IsTestForm p Ξ`（ThetaLift/Descent/FalseLifts:113） | すべての埋め込みで整、偽の持ち上げに直交 | なし | 所属の条件 | 2／2 |
| `IsIntegralAndSmall ϑ j h y`（LowerBound/CarrierForms/FirstFactorKernelBounds:309） | ゲージ $\le1$（$p\nmid N(Q)$）、$Q=\emptyset$ なら $\forall\varphi$ 共役のノルム $\le e^{fmb\log^2b}$ | なし | 同上 | 2／0 |
| `HasWeightNormSqLe κ F b`（LowerBound/ComparisonGeometry/LineCoordinates:61） | $\exists\xi$：$\mathrm{toPoly}\,\xi=F$、$\mathrm{weylNormSq}\,\xi\le b$ | $\xi$ | `toPoly` が単射なら $\xi$ は一意で量（単射かは見ていない） | 1／0 |
| `HasAbsUpToNormPower q c f k`（NumberTheory/LValues/TwistRatio/ModulusNormPowers:17） | $\exists C$：$\forall i\ |c_i|^2=C\,q_i^k f_i^2$ | $C$ | 評価でなく等式。$C=|c_1|^2$ と名指しできる（$q_1=f_1=1$） | —／1 |
| `SchurLe W D`、`RealPlace.HasSchurBound`（PoincareMap/RealPlace/Basic/BesselBasic:677、688） | $\forall\varphi$：$\int\|\int\varphi W\|^2\le D\int|\varphi|^2$。後者は $\exists$ 微分の塔 $V$ | 後者だけ | 前者は作用素のノルム | 主張には直接出ない |
| `FloorMassLe c`（PoincareMap/LocalDensities/Places/Correlations:61） | $\forall g$：$\int_{\text{near}}c\le K$ | なし | $\sup_g$ | 4／9 |
| `Size.LengthLeAt`、`InducedLengthLe`、`GaugesDifferLe`、`HasShortDual`（PoincareMap/LocalDensities/Places/Lengths:391〜426） | 所属／$\exists y'$ 合同で短い／$\forall$／$\exists\zeta$ | 二つ | 離散の値なので最小は実現（推測） | 3、1、1／0、2、0 |
| `BoundsDecay β ε`（PoincareMap/MainTerm/GlobalSieve:444） | $\forall a,c,X$：$\sum_{y\in X}\beta(\dots)\le\varepsilon$ | なし | $\sup$ | 1／5 |
| `Filling.discriminant r L`（Lattice/Sublattices/Discriminants:336） | $\inf\sqrt{\mathrm{genIndex}\det((xa)^*(xa))}$ | — | もう量（下限で定義） | — |
| `IsVacuumScale`、`HasDeepLevelSizes`、`IsOpenCellBound`、`IsSpread`、`HasBoundedIncrements` | 条件の束／$\forall F\,\exists s$ ほか | 一部 | 評価を束ねた構造体。量ではない | — |

- 存在を隠すのは：`HeightLe`、`IndexAtLe`・`SignedIndexAtLe`、`ColengthDvd`・`IsOntoUpToColength`、`ClearsProjection`・`DenominatorLe`、`LeastValLE`、`IsVacuumCombination`、セルマーの二つ、`HasLiftLocalDefectBound`、`HasWeightNormSqLe`、`InducedLengthLe`・`HasShortDual`、`HasSchurBound`。
- 残りは「すべての…で $\le$」の形で、上限の量と同じ文である。
- `GaugeLe` の類は、Lib の `GaugeLe` 一つだった（New の `GaugeLe.*` は補題）。
- PoincareMap の側は、定義を読んだだけで、使い方は見ていない。

## 1. 高さを作る所の全部
読み方：証明を読んだ（`Heights.lean`、`ModulusPowers`、`RegularFamily.lean`、`TwistedValueHeightBound`、`Chain/Moduli` の 257〜292 行、`RallisProductDeterminant` の 405〜417 行、`AuxiliaryFormSpanning`、`UntwistedLiftNormHeight`、`InverseRatioHeight`、`LiftDeterminantHeight`、`ChainDeterminantHeight`、`TheoremC`、`OperatorHeight` の 627〜740 行）。`exists_isTestForm_le_norm_inner_normalizedPairLift` は証明の前半（$c_0$ の作り方）を読んだ。

`HeightLe` を結論に持つ宣言は、`Heights.lean` の外に 10 ある（機械の集計と grep が一致）。ほかに、証明の中の `have` が 6 つ。

| 宣言（ファイル） | 族 $y_\iota$ | $H$ | $\alpha$ | 局所の評価 | 作り方 |
|---|---|---|---|---|---|
| `HasSmallRatios.height_le`（LowerBound/RegularFamily） | 分岐する対の $\mathrm{ratio}((\theta\iota)^j,s)^{-1}$ | 1 | 0 | $e^{rr_p}$、$rr_p$ = `regularRatioLogBound p` | `of_le` |
| `HasSmallRatios.heightLe_inv_rpow_mul_prod`（Chain/Moduli:271） | $(N_\iota^{e/2}\prod_{a\in s}F_a(\theta\iota))^{-1}$ | 1 | 0 | 因子ごとに $\le t$ 個の比 | `prod`、`mono`、`inv_rpow_mul_prod`（`prod`＋`rpow_mul`＋`mono`） |
| `…_quotientRatio_choose_two`（RallisProductDeterminant:411） | 上で $F$ = `quotientRatio i j` | 1 | 0 | — | 上の `simpa` |
| `…_turnRatio`（AuxiliaryFormSpanning:94） | 上で $F$ = `turnRatio i j` | 1 | 0 | — | 上の `mono` |
| `IsRegularFamily.heightLe_of_eq_zpow_mul`（TwistRatios/TwistedValueHeightBound） | $y'_\iota=N_\iota^{k}y_\iota$ | そのまま | そのまま | そのまま | `of_eq_zpow_mul_of_coprime`（`mono`）の包み |
| `heightLe_norm_normalizedPairLift_sq`（HeckeValues/UntwistedLiftNormHeight:98） | 定数 $\|\varphi_1\|^2$ | $\mathrm{mult}=I_q/\|\varphi_1\|^2$ | $x^{33}+8f-\sum_\tau\mathrm{jetSize}(\kappa_\tau)$ | $e_p=0$（$H y=I_q$ はすべての $\iota$ で整） | `of_mul_le` |
| `heightLe_inv_ratio` の中の `h_proj`（InverseRatioHeight:143） | $\langle\mathrm{pr}\,\Xi_\iota,\mathrm{pr}\,\Xi'_\iota\rangle$ | 1 | 0 | `regularDenominatorBound p` | `of_le`、`mono` |
| 同、`h_pair`（:162） | $\rho_\iota^2/(\langle\Xi_\iota,\varphi_\iota\rangle\langle\varphi_\iota,\Xi'_\iota\rangle)$ | $c_0\bar c_0$ | $2(fmb/k+3x^{34})$ | $2\,\mathrm{lps}_p\log p$ | `of_mul_le` |
| `heightLe_inv_ratio`（:86） | 主な対の $\mathrm{ratio}((\theta\iota)^j)^{-1}$ | $\mathrm{mult}\cdot c_0\bar c_0$ | 上の二つの和 | 和 | `mul`×3、`pow 2`、`mono`（$N(Q)$ の冪は整数） |
| `heightLe_inv_heckeValueProd_div`（:213） | $(\mathrm{heckeValueProd}_j((\theta\iota)^j)/\mathrm{heckeValueProd}_j(1))^{-1}$ | $(\prod_{a\in A}\mathrm{mult}_ac_{0,a}\bar c_{0,a})^2$ | $k\cdot(\dots)$ | — | `prod`×2、`mul`、`pow 2`、`heightLe_of_eq_zpow_mul` |
| `heightLe_det_liftCompression_div`（LiftDeterminantHeight:56、private） | $\det\mathrm{pr}U_{(\theta\iota)^j}/\det\mathrm{pr}U_1$ | $\det\mathrm{pr}U_1$ | $d\cdot3fmb\log^2b$ | $d\,r\,\beta_p$（`ClearsProjection` から） | `of_mul_le` |
| `heightLe_liftDeterminant_ratio`（:85） | $Z_j(1)/Z_j(\theta\iota)$ | $H_j=\det\mathrm{pr}U^{(j)}_1\cdot(\prod_a\mathrm{mult}_ac_{0,a}\bar c_{0,a})^{2d}$ | 和 | 和 | `mul`、`pow d`、`mono` |
| `heightLe_chainDeterminant_one_div`（ChainDeterminantHeight:51） | $Z(1)/Z(\theta\iota)$ | $\prod_{j=1}^mH_j$ | 和 | 和 | `pow d`、`prod`、`mul`、`mono` |
| `TheoremC` の `h_scalar`（:84） | $|\gamma(\theta\iota)|^{-2}$ | 1 | 0 | — | `pow 2`、`mono` |
| `TheoremC` の `h_volume`（:89） | `volume 1 / volume (θ ι)` | $\prod_jH_j$ | — | — | 書き換えだけ |
| 積公式の補題の `hY`（TwistedLattice:275） | $|\gamma|^{-2n'}Z(1)/Z(\theta\iota)$ | $\prod_jH_j$ | — | — | `pow n'`、`mul` |

- $H\ne1$ は三か所だけ。確かめた（`of_mul_le` の使用は 3、`of_le` は 2 と空の積）。
- 三か所とも、証明の中で、無限の評価と局所の評価を別々の `have` にしてから `of_mul_le` に渡している。
  - 比較作用素：`hU.norm_map_det_liftCompression_le` と `hU.norm_padic_det_liftCompression_le`（どちらも独立の補題）。
  - $\mathrm{mult}$：`h_conj`（116〜141 行）と `norm_integralAlgebraicPart_one_le_one`。
  - $c_0\bar c_0$：`h_pair_arch`（159 行）と `h_pair_local`（149 行）。
- 三つの $H$ は、$\iota$ にも $\theta$ にもよらない。$c_0$ は $\iota$ より前に `obtain` される。$c_0=t\cdot L_{\mathrm{twist}}\cdot L$（$t$ = `sharpnessVacuumScale`、$L_{\mathrm{twist}}$ = $q_2$ の `integralAlgebraicPart`、$L$ = `algebraicPartMean`）。
- $\det\mathrm{pr}U_1$ は、存在で取った `bases`、`L` による（`exists_shortRowBases`、`exists_gluingLattices`）。
- 主項の出どころ：`directionAmount` $=\sum_\tau(\mathrm{jetSize}-\mathrm{primeSum})$。$-\sum\mathrm{jetSize}$ は $\mathrm{mult}$ の $\alpha$ から、$+\sum\mathrm{primeSum}$ は $\sum_p2\,\mathrm{lps}_p\log p$ の上界（`sum_localPrimeSumTotal_mul_log_le`）から来る。
- `HeightLe` は、LowerBound と Lattice の外に出ない（GoodTwists のフォルダには無い）。

## 2. 高さを使う所
読み方：証明を読んだ（`Heights.lean` 167〜250 行、`TwistedLattice.lean` 229〜286 行）。

- `covolume_add_index_nonneg_of_signedIndexAtLe`：`(hγ.pow n').mul hZ` で $Y_\iota$ の高さを作り、`neg_le_of_norm_map_le_mul_of_local_norm_le` に渡す。ほかでは高さに触れない。
- `neg_le_…`：`obtain ⟨H, α, f, hH, -, hα, h_norm, h_sum⟩`。使うのは四つ。$h_p\ge0$ は捨てている。
  - $H\ne0$（$Hz\ne0$ のため）
  - $|\sigma H|\le e^\alpha$（$|\sigma(Hz)|\le e^{\alpha+c'}$）
  - $|\iota(Hy_\iota)|\le p^{f_p}$（$|\iota(Hz)|=|\iota(Hy_\iota)|\,|\iota x_\iota|\le p^{f_p+e_p}$）
  - $\alpha+\sum_Tf_p\log p\le c$
- `nonneg_of_norm_le_of_sum_mul_log_le`：一つの数 $H$（ここでは $Hz$）についての主張で、`HeightLe` を使わない。
  - 代数性：$p=2$ の評価（すべての $\iota$ で一様）から、`isAlgebraic_of_norm_complexToCp_le`。
  - $q=N_{\mathbb Q(H)/\mathbb Q}(H)$。$\log|q|\le n\alpha$、$\log|q|_p\le n\,e_p\log p$（`norm_algebraMap_norm_gen_le`。各埋め込みは、ある $\iota$ か $\sigma$ に延びる）。
  - 和は、$S$ と、$q$ の分子・分母より大きい所までの素数。$\mathbb Q$ の積公式 `log_product_formula`。
- だから、使う側が要るのは「名指しした一つの数の、$\forall\sigma$ と $\forall\iota$ の評価」だけで、高さの計算（積・冪）は、作る側の都合である。

## 3. 量の形の設計
読み方：自分の案。Lean には無い。関係する既存の補題は主張を読んだ。案は `Sizes.lean`、`ProductFormulaLemma.lean`、`TheoremCStatements.lean`。

### 定義
- (a) $\mathrm{arch}(H):=\sup_{\sigma\in\mathrm{Aut}\,\mathbb C}|\sigma H|\in[0,\infty]$。
  - 有限なのは、$H$ が代数的な時。その時、共役は有限個で、最大として実現される（共役の絶対値の最大）。
  - 超越的なら $\infty$。$H=0$ なら $0$。
- (b) $\mathrm{size}_p(w):=\sup_{\iota\mid p}|\iota(w_\iota)|_p\in[0,\infty]$。
  - 定数の族 $w_\iota=x$：$x$ が代数的な時に有限で、実現される（最小多項式のニュートン多角形の傾きの最大）。$\mathrm{size}_p<\infty$ なら $x$ は代数的（Lib の補題）。
  - 本当に変わる族：有界でも、実現されるとは限らない。上からの評価しか使わないので、困らない。
- 値は `ℝ≥0∞` で持つのがよい。実数の `⨆` は、有界でないと $0$ になる。対数（EReal）は $\log0$ と $-\infty+\infty$ が面倒。対数を取るのは、積公式の補題の中だけにする。
- 「$p$ の上のすべての $\iota$ で一様」は、(b) の上限が含む（`sizeAt_le_ofReal_iff`）。
- 正直に言うと、(a)(b) は「$\forall$ の評価」に名前を付けたものである。量にしたことで増える内容は、積の規則が不等式一本で書けること（`archSize_mul_le`、`sizeAt_mul_le`）だけ。

### $H$ を動かす量は、作れない
- $\inf_H$ を取る「族の高さ」は $-\infty$ になりうる。例を確かめ直した：$y_\iota=p$、$H=1/N$（$N$ は平方因子なし）で、$\alpha=-\log N$、$h_p=0$。
- 定数の族 $y$（$\ne0$、代数的）なら、下限は $-\log\mathrm{arch}(y)$ 以上で有限（$Hy$ の積公式から。自分の計算）。
- $H$ を名指しした $\log\mathrm{arch}(H)+\sum_p\log^+\mathrm{size}_p(Hy)$ は、$(-\infty,\infty]$ の量になる。ただ、和を主張に入れる理由が無い（次）。

### 各所の主張（宣言ごと）
「無限」はひねらない数についての一文、「局所」は一つの $\iota$ と一つのひねり $\vartheta$ についての一文。$\vartheta$ が $\iota$ で良い、を `IsRegularAt ι ϑ rr pr mp` と書く（いまの `exists_mFoldTwist_hasDenominatorsLe` の結論。`IsRegularFamily θ` は「すべての $\iota$ で `IsRegularAt ι (θ ι)`」）。

| いまの宣言 | 新しい主張 |
|---|---|
| `HasSmallRatios.height_le` | 消す。構造体の欄 `norm_inv_ratio_le` がそのまま局所の主張 |
| `heightLe_inv_rpow_mul_prod`（と包み 2 つ） | 局所：$|\iota((N(\vartheta)^{e/2}\prod_{a\in s}F_a(\vartheta))^{-1})|\le e^{\#s\cdot t\cdot rr_p}$ |
| `heightLe_of_eq_zpow_mul` | 消す（$N(Q)$ の整数乗は $\iota$ で単数、の一行） |
| `heightLe_norm_normalizedPairLift_sq` | 定義 $\mathrm{mult}$。無限：$|\sigma\,\mathrm{mult}|\le e^{x^{33}+8f-\sum\mathrm{jetSize}}$。局所：$|\iota(\mathrm{mult}\cdot\|\varphi_1\|^2)|\le1$（すべての $\iota$。ひねり無し） |
| `heightLe_inv_ratio` | 無限：$|\sigma(\mathrm{mult}\,c_0\bar c_0)|\le e^{\dots}$。局所：$|\iota(\mathrm{mult}\,c_0\bar c_0\cdot\mathrm{ratio}(\vartheta^j)^{-1})|\le e^{mp_p+2rr_p+2\mathrm{lps}_p\log p}$ |
| （その中の `h_proj`・`h_pair`） | 局所：$|\iota(c_0\bar c_0\,\rho_2(\vartheta)^2/\|\varphi_\vartheta\|^2)|\le e^{mp_p+2\mathrm{lps}_p\log p}$。試験形式 $\Xi$ は主張から消える |
| `heightLe_inv_heckeValueProd_div` | $K_j=(\prod_{a\in A}\mathrm{mult}_ac_{0,a}\bar c_{0,a})^2$。無限：$|\sigma K_j|\le e^{k(\dots)}$。局所：$|\iota(K_j\cdot\rho_j(\vartheta^j)^{-1})|\le e^{10m\,rr_p+k(mp_p+2rr_p+2\mathrm{lps}_p\log p)}$ |
| `heightLe_det_liftCompression_div` | 消す（二つの補題は、もう独立にある） |
| `heightLe_liftDeterminant_ratio` | 等式：$\det\mathrm{pr}U_1\cdot Z_j(1)/Z_j(\vartheta)=\det\mathrm{pr}U_{\vartheta^j}\cdot\rho_j(\vartheta^j)^{-d}$。無限：$|\sigma H_j|\le e^{\alpha_j}$。局所：$|\iota(H_j\,Z_j(1)/Z_j(\vartheta))|\le e^{d(r\,pr_p+\dots)}$ |
| `heightLe_chainDeterminant_one_div` | 局所：$|\iota(\prod_jH_j\cdot Z(1)/Z(\vartheta))|\le e^{\tau_p}$。無限：$|\sigma\prod_jH_j|\le e^{\sum\alpha_j}$ |

- 「比の高さ」は、二つの主張になる。比そのもの（$Z(1)/Z(\xi)$）は、どの素点でも測らない。測るのは「ひねらない数 $H$」と「ひねった数 $H\cdot$比」である。後者は、等式で、ひねった数だけの式になる。
- $2\#A=k$、$\#B=5m$（`heckeValueRatioFactors_spec`）。

### 合成
- 積・冪：無限は $|\sigma(HH')|=|\sigma H||\sigma H'|$、局所は $|\iota(ww')|=|\iota w||\iota w'|$。$\iota$ ごと、$\sigma$ ごとの掛け算で、補題は要らない。
- 単調性（`mono`、`rpow_mul`）：局所の一行（単数を掛ける）。
- 定理 C の組み立て：$H=\prod_{j=1}^mH_j$ と $\mathcal T(\vartheta)=H\,|\gamma(\vartheta)|^{-2n'}Z(1)/Z(\vartheta)$ を置く。主張は変わらない。証明は、無限の評価、局所の評価（$\theta\iota$ に当てる）、等式、数の和、積公式の補題の五つ。
- 正の部分（`of_mul_le` の $(e_p)^+$）は要らなくなる。和を一度しか取らないからである。

### 積公式の補題
- 新しい仮定：$H\ne0$、$|\sigma H|\le e^\alpha$、等式 $H\,\mathrm{Gram}(1)=|\gamma(\theta\iota)|^{2n'}\mathrm{Gram}(\theta\iota)\cdot\mathcal T_\iota$、$|\iota\mathcal T_\iota|\le p^{t_p}$、$\alpha+\sum_U(2e_p+t_p)\log p\le\delta$。結論 $0\le c+n'b_{\mathrm{short}}+\delta$。
- 補題から消えるもの：`HeightLe` の二つの仮定、`L.volume`、`h_card`、すべての $\xi$ での単射（要るのは $\Theta_1$ の単射だけ）。因数分解 $\mathrm{Gram}(\xi)=Z(\xi)\det\langle v_i,v_k\rangle$ は、等式を示す側（定理 C）に移る。
- 証明は、いまの `h_local`、`h_ne`、`h_conj` をそのまま使い、最後を `nonneg_of_norm_le_of_sum_mul_log_le` に直接渡す。全部書いた（`ProductFormulaLemma.lean`）。
- 代数性：そのまま使える。$H\,\mathrm{Gram}(1)$ の $p=2$ での一様な評価が、仮定から出る。
- 参考：量だけの形「$w\ne0$ 代数的なら $1\le\mathrm{arch}(w)\cdot\prod_p\mathrm{size}_p(w)$」も書ける（`one_le_archSize_mul_finprod_sizeAt`、`sorry`）。いまの証明には要らない。

## 4. 証明の筋を変える案
読み方：自分の議論。既存の等式（`comparisonDet_spec`、`exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant`、`heckeValueRatioFactors_spec`）は主張を読んだ。

- **(ア) 一つの数の積公式を最初に置く。**できる。3 節の設計が、そのままこれである。
  - 置く数は $w=\mathrm{Gram}(1)$ でなく $W=H\cdot\mathrm{Gram}(1)$。$w$ のままでは、$p$ 進の評価が出ない（次の点）。
  - $W$ には二つの顔がある。ひねらない数の積としては、無限素点で測れる。すべてのひねり $\vartheta$ について $W=|\gamma(\vartheta)|^{2n'}\mathrm{Gram}(\vartheta)\cdot\mathcal T(\vartheta)$ で、右辺はひねった数だけ。
  - 筋は変わらない。変わるのは、主張の切り方（無限／局所／等式／和）。
- **(イ) 体積そのものを運ぶ。**そのままでは通らない。
  - $Z_j(\vartheta)\cdot\det\mathrm{pr}U_\vartheta=C\,\rho_j(\vartheta)^d$、$C=\det U^\circ$（ひねらない）。$Z_j(\vartheta)$ の $\iota$ での値には $v_\iota(C)$ が入るが、$C$ にも $\det\mathrm{pr}U_1$ にも、$p$ 進の評価が無い（良いのは、選んだひねりだけ。自明なひねりには `ClearsProjection` が無い）。
  - 逆に、ひねった数には無限素点の評価が無い。
  - だから、素点ごとに測れるのは、$C$ が消える組み合わせ $H\cdot Z(1)/Z(\vartheta)$ だけ。これは (ア) の $\mathcal T$ である。
  - ただし、「等式は、すべてのひねりで成り立つ」という見方は使える。局所の主張を「$\iota$ と、$\iota$ で良い任意の $\vartheta$」で書け、族 $\theta$ が最後まで出ない。
- **(ウ) ほか。**
  - (ウ1) $H=1$ の評価と指数を、同じ型にまとめる。どちらも「$\iota$ での損 $p^{\cdot}$」で、和は積公式の補題の $h\_sum$ 一本になる（$2e_p+t_p$）。(ア) に含めた。
  - (ウ2) 試験形式の存在を、量「内容」$\sup_\Xi|\iota\langle\Xi,\varphi\rangle|$ の下からの評価に替える。`HasDenominatorsLe.mainPair` は「内容の積 $\le e^\beta|\iota\|\varphi\|^2|$」になり、$\Xi$ が主張から消える（`CovolumeAndDenominators.lean` の注釈）。局所の補題一つの中の話で、外には影響しない。
  - (ウ3) 高さを残して $H$ だけ名指しする（`HeightLe c H y`）。主張の変更は (ア) と同じ数で、和が述語に残る。勧めない。
  - (ウ4) すべての素数に同時に効く一つのひねり：材料が無い。調べていない。

## 5. 良いひねりの側の述語
読み方：定義を読んだ。使い方は主張だけ（`denominatorLe_range_goodLift`、`denominatorLe_span_pairLift`、`denominatorLe_clearingBound_of_admissibleData`、`TwistedLengthLe.hasDivisibleSelmerLengthLe`、`exists_operator_ellVal_le_liftValuationBound` は主張と証明の骨組み）。量にできるかは自分の議論。

| 述語 | 分類 | 量にできるか |
|---|---|---|
| `HasSmallRatios` | 量の評価（名指しした数 $\mathrm{ratio}^{-1}$ の $\iota$ での大きさ） | もう量 |
| `HasDenominatorsLe.mainPair` | 量の評価（$\forall\Xi,\Xi'$） | $\sup$。線なら $\mathrm{cont}_\iota(\varphi)\,\mathrm{cont}_{\bar\iota}(\varphi)/|\iota\|\varphi\|^2|$（合同の数） |
| `ClearsProjection` | 存在を隠す（$\Lambda$） | 格子の指数 $[\mathrm{pr}(M):Z\cap\Lambda_\iota]$ の付値。両方が自由な格子であることが要る。Lean に無い |
| `Selmer.DenominatorLe` | 存在を隠す（$\Lambda$）。条件が二つ | 第二の条件（すべての埋め込みで整な形式との対）は、無限個の共通部分の双対。$\mathcal T_\iota$ と同じ型の障害 |
| `IsRegularFamily` | 上の三つを、$\iota$ ごとに束ねたもの | — |
| `TwistedLengthLe` | 離散付値環の上の本当の長さ（`divisibleLength : ℕ∞`）を、正規化して抑える | 「十分大きい $O'$ で」が付く。$O'$ によらないことが示されていれば量。Lean に無い |
| `HasDivisibleSelmerLengthLe` | 本当の長さ。格子 $u$ の存在を含む | 長さは格子による。存在が本質 |
| `BoundsSelmer` | 量の不等式（長さ $\le$ 付値） | もう量 |
| リベの出口 | $\exists\Lambda$：ヘッケの固有空間を保ち、固有値の付値 $\le$ `liftValuationBound`、$\Lambda\,\mathrm{pr}(M)$ は整 | 対角の $\Lambda$ の全体は $\mathcal O$ 加群（証明の `h_comb`）。座標ごとの最良は、格子が自由なら実現される。Lean に無い |

- 定理 C が使うのは `ClearsProjection`（$\Lambda$ を取り出して $\det$ の評価に使う。`norm_padic_det_liftCompression_le`）と `mainPair` だけである。
- `ClearsProjection` の $\Lambda$ は、使う所で「$\Lambda\cdot\mathrm{pr}U_\vartheta$ の固有値が整」を言うのに使う。量 $\sup_\Lambda|\iota\det\Lambda|$ に替えても、使う所で $\Lambda$ を取り直すことになる。得るものが少ない。

## 6. 共体積、`normSqAt`、`volume`
読み方：定義と、使う所の証明を読んだ（`TwistedLattice.lean` 53〜157 行）。

- `volume ξ` $=(\Theta_\xi).\mathrm{normDet}^2$：もう量（複素数の定義）。
- `normSqAt y σ` $=\mathrm{Re}(\overline{\sigma c}^tG\,\sigma c)$：もう量。
- `CovolumeLe y c`：$\forall\sigma$ の形で、存在は無い。量 $\mathrm{covol}(y)=\sup_\sigma\det G_\sigma(y)\in[0,\infty]$ にできる（案 `covolume`）。$y$ の座標が代数的なら有限で、実現される。
- $\mathrm{arch}(\det\mathrm{Gram}(\Theta_1y))\le\mathrm{covol}(y)$（`norm_map_det_gram_le`）。等号とは限らない：$\sigma$ が複素共役と交換しないと、$\sigma(\mathrm{Gram})$ は $\sigma'$ と $\sigma$ の間の対の行列式で、$G_\sigma$ そのものではない。
- 共体積を $\mathrm{arch}(\mathrm{Gram})$ に替えることはできない。フィッシャーの不等式（$z$ を足す所）が、半正定値の $G_\sigma$ を要るからである。
- アダマール・フィッシャーは $\mathrm{covol}(y\sqcup z)\le\mathrm{covol}(y)\prod_i\sup_\sigma\|\Theta_1z_i\|_\sigma^2$ になる。

## 7. 比較と勧め
読み方：自分の見立て。数は 1 節の表から。

| 道 | 消える | 残る | 新しく要る | 変わる主張 | 作業 | 危ない所 |
|---|---|---|---|---|---|---|
| 今のまま | — | 全部 | — | 0 | 0 | — |
| (ア) 高さを無くす（無限／局所／等式／和） | `HeightLe` と計算 9、`neg_le_…`、包み 3（`height_le`、`heightLe_of_eq_zpow_mul`、private の 1） | 指数、`ClearsProjection`、共体積（$\forall\sigma$） | `IsRegularAt`、$\mathrm{mult}$・$K_j$ の定義、局所と無限の補題 約 10、数の和の補題 1、積公式の補題の新しい形 | 11（定理 C の中だけ。定理 C と主不等式は不変） | 中。13 ファイル前後。証明は、いまの行の並べ替え | 数の和（単位が $e^{e}$ と $p^{e}$ の二つ）。$c_0$ の定義化。$rr_p\ge0$ が要る所（因子の数を $t$ で抑える所） |
| (ア′) (ア) で $c_0$・基底を引数のまま | 同上 | $\exists c_0$ が証明の頭に残る | 同上、定義が減る | 同上 | 中（少し軽い） | $H$ が完全には名指しされない |
| (ウ3) $H$ だけ名指し | $\exists H$ | 述語、和、計算 | 計算の補題の書き直し | 12 | 中 | 得るものが少ない |
| 量 (a)(b) を定義して主張に使う | — | — | `archSize`、`sizeAt` と補題 8 前後 | 表記だけ | 小 | `ℝ≥0∞` と実数の行き来が増える |
| 共体積を量に | `CovolumeLe`（述語） | — | `covolume`、補題 3 | 3（定理 C、積公式の補題、主不等式） | 小 | $\infty$ の扱い |
| `ClearsProjection` を量に | $\exists\Lambda$ | — | 整な形式の自由性（主張 A・B）、指数の実現 | GoodTwists の出口まで | 大 | 第二の条件（`DenominatorLe`）は量にならない |

- **勧め：(ア)。**理由は三つ。
  - 人の問い「出口の見かけでなく、途中も」に答える形である。途中の主張が全部「名指しした数の、一つの素点での大きさ」になる。
  - 「局所と大域を分ける」形になる。族 $\theta$ と素数の和が、最後の一か所にしか出ない。
  - 新しい数学が要らない。三か所とも、証明はもう二つに分けて書いてある。
- (a)(b) を定義として入れるかは、どちらでもよい。主張は $\forall\sigma$、$\forall\iota$ のままの方が、Lean では軽い。文書では量の記号で書ける。
- 割に合わない所：`ClearsProjection`・`DenominatorLe` を量にすること。セルマーの長さを「$O'$ によらない量」にすること。どちらも、Lean に無い構造（自由性、底の取り替え）を先に作る必要がある。
- 指数（定理 A(b) の側）は、前の調査の案のまま使える。(ア) の積公式の補題は、指数の仮定に触れていないので、両方を別々に進められる。

## 確かでない所
- Lean の案は、どれもコンパイルしていない。`ProductFormulaLemma.lean` の証明は、いまの証明の行の写しと、`nonneg_of_norm_le_of_sum_mul_log_le` への当てはめで、`rpow_add`・`Pi.add_apply` の書き換えが通るかは見ていない。`Sizes.lean` の `iff` の証明も同じ。
- `TheoremCStatements.lean` は主張の形の案で、型（`D.Twist` と `D.MFoldTwist`、`powTwist` と `pow`、`Fact`・`ThePrime` の instance、`emptyRowPair` の証明項）は合わせていない。`h_test : True`、`hH : True` と書いた所は、仮定の中身を省いた印である。
- 数の和の補題（$\alpha+\sum_p\tau_p\le\dots$）は、式を追っただけで、Lean で書いていない。いまの数と同じになる、というのは、因子ごとの評価を足して確かめた（主な対 $mp+2rr+2\mathrm{lps}\log p$、ヘッケ $10m\,rr+k(\dots)$、一本 $d(r\,pr+\dots)$）。
- 因子の数を $t$ で抑える所（`p.z ≤ t`）で、$rr_p\ge0$ が要る。`regularRatioLogBound` が $0$ 以上かは、定義（`twistError * log ℓ`）からの推測である。いまの証明は、和を取った後の $x_1$ に対して同じことをしている。
- $c_0$、`bases`、`L` を定義にした時、ほかの所（存在定理の形で使う所）に影響が無いかは見ていない。
- `IsOrthogonalToFalseLifts` が線形の条件であること（$M$ が $\mathcal O_\iota$ 加群になること）は、定義を読んでいない。5 節の「格子の指数」「内容が単項」は、これと、前の調査の主張 A・B に頼る。
- 「超越数なら $\mathrm{arch}=\infty$」「定数の族の下限は $-\log\mathrm{arch}(y)$ 以上」「$\mathrm{covol}$ と $\mathrm{arch}(\mathrm{Gram})$ が等しいとは限らない」は、自分の議論で、Lean には無い。
- `exists_isTestForm_…` の証明は前半だけ、`heightLe_norm_normalizedPairLift_sq` の下の `exists_log_norm_map_…` は主張も読んでいない。
- 棚卸しの数は、主張の文面を最初のコロンで分けた機械の集計で、結論の中の仮定（`∀ … → …`）は結論側に数えている。PoincareMap、ThetaFunction、ElementaryDivisors の述語は、定義だけ読んだ。網羅はしていない（名前に Le・Bound・Dvd などを含む定義を grep で拾い、目で選んだ）。
- (ウ4)（一つのひねりで全部の素数）と、Mathlib の高さの理論が使えるかは、調べていない。

残したファイル（コンパイルしていない。冒頭の注釈に、依存する宣言と `sorry` の理由）：
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantC1/Sizes.lean`（量 (a)(b)、積の規則、`HeightLe` との関係、積公式の二つの顔の形）
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantC1/ProductFormulaLemma.lean`（積公式の補題の新しい形。証明つき、`sorry` 無し）
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantC1/TheoremCStatements.lean`（`IsRegularAt` と、宣言ごとの無限・局所の主張、定理 C の組み立ての手順）
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantC1/CovolumeAndDenominators.lean`（共体積の量、試験形式の内容、射影の分母の量）
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantC1/count_makers.py`（棚卸しの道具。述語ごとに、主張に現れる宣言を結論側／仮定側に分けて数える。読むだけ。使い方は冒頭。リポジトリには置いていない）
