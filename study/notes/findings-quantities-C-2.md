# 量への書き換え：定理 C の側（調査 2）

## 結論（30 行以内）
- 高さは、族そのものの量にはならない。乗数 $H$ についての下限が $-\infty$ になりうる（例で確かめた）。
- $H$ を名指しすれば、存在は全部消える。しかも、$H$ の正体は三か所とも同じ形だった：ひねりの関数 $F$ があって、$H=F(1)$、$H\,y_\iota=F(\xi_\iota)$、$y_\iota=F(\xi_\iota)/F(1)$。
- だから「比 $Z(1)/Z(\xi_\iota)$ の高さ」は、名指しした $F$（正規化した体積の逆数）についての三つの主張になる。
  - 等式：$F(\vartheta)\,Z(\vartheta)=K$（すべての $\vartheta$ で。$K$ は $\vartheta$ によらない）。
  - 無限：$|\sigma F(1)|\le e^{\alpha}$（すべての $\sigma$）。
  - 局所：$|\iota F(\vartheta)|_p\le e^{\ell}$（$\iota$ 一つ、$\vartheta$ 一つ。仮定もその $\iota$、$\vartheta$ についてだけ）。
- 積公式に乗る数は $W=F(1)\cdot\mathrm{Gram}(1)=F(\xi_\iota)\cdot\mathrm{Gram}(\xi_\iota)$（どの $\iota$ でも同じ数）。道（ア）と（イ）は、同じ一つの書き換えになる。
- この形にすると、`HeightLe`、その計算の補題 9 つ、`neg_le_of_norm_map_le_mul_of_local_norm_le` が要らなくなる。残るのは本当の積公式 `nonneg_of_norm_le_of_sum_mul_log_le` だけ。
- 途中の段（11 の宣言）は全部書き換えられる。局所の主張は「素点ごと、ひねりごと」になり、族 $\theta$ と素数についての和は定理 C の証明の中で一度だけ出る。
- 定理 C の主張（`integral_forms_long_of_signedIndexAtLe`）は変わらない。変わるのは証明と、下の出口。
- 量 (a) $\sup_\sigma|\sigma H|$ は古典的な house で、$H$ が代数的な時に有限、最大で実現される。量 (b) $\sup_{\iota\mid p}|\iota(w_\iota)|_p$ は実現されるとは限らない。
- ただし、どちらも「量 $\le$」は「すべての $\sigma$（$\iota$）で $\le$」と同値で、存在は含まない。Lean の主張に `⨆` を書いても、得るものは無い。勧めない。
- 得になるのは、`⨆` の記号ではなく、$H$ を名指しすることと、比でなく $F$ そのものを運ぶことである。
- 代数性は、いまと同じ所（$p=2$ で、すべての $\iota$ で一様に有界）から出る。$F(1)$ や $\mathrm{Gram}(1)$ が別々に代数的かは使わない。
- $Z(\psi)$ そのものは、どの素点でも測れない（定数 $K$ での正規化が要る）。（イ）は「$K/Z(\psi)$ を運ぶ」の意味でだけ成り立つ。
- 良いひねりの側：`HasSmallRatios` は、もう量の不等式。存在を隠しているのは `ClearsProjection`・`DenominatorLe`（作用素 $\Lambda$）、リベの出口（$\Lambda$）、セルマーの長さの述語（格子のモデルと、十分大きい係数環）。
- `ClearsProjection` は、$Z$ の中の二つの格子の相対的な指数として量にできる。流れの中で使うのは易しい向きだけで、実現は要らない。等式（合同加群の長さ）には、前の調査の主張 A・B が要る。
- セルマーの側の中身は、離散付値環の上の本当の長さ（$\mathbb N_\infty$）である。述語が足しているのは、格子と係数環の選び方。触らないのがよい。
- 共体積 `CovolumeLe` は存在を含まない（$\sup_\sigma$）。`normSqAt`、`volume` は、もう量（定義）である。
- 名指しの代償：$F$ は選んだもの（短い行の基底、貼り合わせの格子、試験形式の定数 $c_0$）による。引数にするか、`Classical.choose` で定義にする。
- 勧め：道 N（名指し。ア＋イ）。約 13 ファイル。`⨆` の量を主張に書く道 Q と、セルマーの側は、割に合わない。
- Lean の案は 4 ファイルに残した。コンパイルしていない。

## 0. 棚卸し
読み方：定義は全部読んだ。数は依存のデータ（`decls.deps.tsv`）の機械の集計で、「主張に現れる宣言の数／証明だけに現れる数」。構造体の欄や計算の補題も含む。作る・使うの区別は、高さと指数だけ手で数えた。

| 名前 | 場所 | 定義（式） | 存在 | 量にできるか | 数 |
|---|---|---|---|---|---|
| `HeightLe c y` | `Lattice/Heights.lean:45` | $\exists H\ne0,\alpha,h\ge0$：$\forall\sigma\,|\sigma H|\le e^\alpha$、$\forall\iota\,|\iota(Hy_\iota)|\le p^{h_p}$、$\forall T\ \alpha+\sum_T h_p\log p\le c$ | あり（$H,\alpha,h$） | 族の量は不可（$H$ の下限が $-\infty$）。$H$ を名指しすれば可 | 22／1。作る 11（＋計算 9）、使う 1 |
| `IndexAtLe ι y a` | `Lattice/TwistedLatticeIndex.lean:135` | $\exists u\in M_S(\mathcal O_\iota)$、$p^{-a}\le|\iota\det u|$、$u\,y\subset\mathcal T_\iota$ | あり | ひねり一つなら可（小行列式の最大）。$\mathcal T_\iota$ のままは不可（前の調査） | 6／1 |
| `SignedIndexAtLe ι y a` | 同 `:140` | 同じ、$u\in M_S(\mathbb C)$ | あり | 同上 | 6／1。作る 1（A(b)）、使う 1 |
| `MapsIntoSubmoduleWithDetNormBound u y M a` | 同 `:52` | $p^{-a}\le|\iota\det u|$、$u\,y\subset M$（$u$ は引数） | なし | 名指しの $u$ の性質。量でない | 7／7 |
| `integralVectors` | 同 `:124` | $\bigcap_{\xi}\Theta_\xi^{-1}(\Lambda_{\xi,\iota})$ | — | 加群。有限生成か不明 | 6／10 |
| `CovolumeLe y c` | `Lattice/TwistedLattice.lean:74` | $\forall\sigma$、$|\det\mathrm{formGram}(G,\sigma c(\Theta_1y))|\le e^c$ | なし | 可：$\sup_\sigma$。座標が代数的なら有限で実現 | 6／1 |
| `normSqAt`、`volume` | 同 `:66`、`:150` | 実数、複素数の定義 | — | もう量 | — |
| `ColengthDvd M N z` | `Lattice/Colength.lean:39` | $\forall n,\Phi\subset M\ \exists m$、$\det m\mid z$、$m\Phi\subset N$ | あり | 自由な格子なら $v(\det)$（前の調査） | 22／9 |
| `IsOntoUpToColength p M n y c` | 同 `:108` | $yM\le M$、$\exists l\le c$、`ColengthDvd M (yM+p^nM) p^l` | あり | $\sum\min(v(d_i),n)$（前の調査） | 9／1 |
| `GaugeLe c φ` | `Lib/Adelic/AutomorphicForms/PAdicGauge.lean:177` | $\forall g$、$\mathrm{gauge}(g d,\varphi(g))\le c$ | なし | 可：$\sup_g$（類は有限） | 25／11 |
| `Kernel.raises d d' c` | `ThetaLift/Chain/KernelGauge.lean:34` | $\{\Phi:\forall g,h,\xi,\ \mathrm{gauge}(\mathrm{jet}(\omega(g,h)\Phi)\xi)\le\max(c,0)\,\mathrm{gauge}(\xi)\}$ | なし | 可：ゲージについての作用素ノルム（$\infty$ ありうる） | 18／5 |
| `LeastValLE C μ m n ν r` | `ThetaFunction/FormalGroup/LeastValuation.lean:344` | $\exists H_c,\alpha_c$、$\sum\alpha_c=\nu$、$p^{-r}\le\prod|\mathrm{coeff}_{\alpha_c}(H_c\Theta)|$ | あり | 下限としては可。実現されるかは不明（$\mathbb C_p$ の付値は離散でない） | 17／1 |
| `IsVacuumCombination V B f` | `ThetaFunction/Vacuum/VacuumCombinations.lean:19` | $\exists r$（有限台）、$\forall\sigma\ \sum|\sigma r_x|\le B$、$f=\sum r_xT_x\mathrm{vac}$ | あり | 表示についての下限。自然な量でない | 5／0 |
| `DenominatorLe ι O e₀ Z β` | `ThetaLift/Descent/FalseLifts.lean:130` | $\exists\Lambda\in\mathrm{End}\,Z$、$e^{-\dim Z\cdot\#r\cdot\beta}\le|\iota\det\Lambda|$、$\Lambda(\mathrm{pr}\,y)$ が整で、対も整 | あり | 可：格子の相対的な指数（5 節） | 7／1 |
| `ClearsProjection ι ϑ j β` | `GoodTwists/Statement.lean:47` | 同じ（対の条件なし） | あり | 同上 | 8／0 |
| `HasDenominatorsLe` | 同 `:59` | `ClearsProjection` と、$\forall\Xi,\Xi'$（試験形式）$|\iota\langle\mathrm{pr}\Xi,\mathrm{pr}\Xi'\rangle|\le e^{\beta'}$ | 一つ目の欄だけ | 二つ目は $\sup$ | 12／1 |
| `HasSmallRatios θ ρ` | 同 `:75` | $\forall\iota$：$p\nmid q_{\theta\iota}$、$|\iota(r(\theta\iota^j)^{\pm})^{-1}|\le e^{\rho_p}$ | なし | もう量の不等式 | 16／0 |
| `IsRegularFamily` | 同 `:85` | 上の二つの束（$\forall j,\iota$） | 欄を通じて | 束 | 11／1 |
| `TwistedLengthLe T Q ψ b` | `GoodTwists/Selmer/Line.lean:157` | $\forall^{f}O'$、$\exists\psi'$（モデル）、$\mathrm{normLength}(\mathrm{len}_{O'}\mathrm{Sel})\le b$ | あり（モデル、係数環） | 中身は DVR の上の本当の長さ | 17／4 |
| `HasDivisibleSelmerLengthLe` | `GoodTwists/LiftRepresentations/SelmerHypotheses.lean:405` | $\forall^{f}O$、$\exists u,\psi',\zeta'$（格子）、長さ $\le$ sel | あり（格子） | 同上。格子による | 16／9 |
| `BoundsSelmer` | `Selmer/Line.lean:190` | $\forall O',x$：$\mathrm{len}\,\mathrm{Sel}(x)\le v(P(x))$ | なし | 長さと付値の不等式 | 5／1 |
| `IsAuxTwist S Q ψ c` | `Selmer/AuxiliaryTwists.lean:35` | $\exists\sigma$（生成元）、$\sum v(\psi(\sigma_k)-1)\le c$ | あり | 可のはず（生成元によらない、と推測） | 11／1 |
| `IsSmallTwist` | `Selmer/GeneralTheorem.lean:73` | (a) `TwistedLengthLe`、(b) $v(\psi(\Theta_Q))\le\beta+\varepsilon$、(c) $\forall$ 生成元 $\sum v\le\varepsilon$ | (a) だけ | (b)(c) は量の不等式 | 15／1 |
| `HasLiftLocalDefectBound` | `Denominators/TraceRelations.lean:686` | $\forall^fO$、$\forall$ モデル、$\exists$ 類、長さの和 $\le$ | あり | 長さの和 | 5／1 |
| リベの出口 `exists_operator_ellVal_le_liftValuationBound` | `Denominators/DenominatorBound.lean:368` | $\exists\Lambda$：固有値ごとに $v(\iota\mu)\le$ `liftValuationBound`、$\Lambda(\mathrm{pr}\,y)$ 整 | あり | 作用素の存在。量にするなら `ClearsProjection` と同じ | 定理 |
| `IsAuxiliaryForm γ B y` | `LowerBound/AuxiliaryFormSpanning.lean:27` | $\gamma(\vartheta)\Theta_\vartheta y$ 整、$\forall\sigma$ `normSqAt` $\le e^B$ | なし（$\gamma$ は引数） | 量の不等式 | 7／1 |
| `IsComparisonOperator` | `LowerBound/ComparisonOperators/OperatorHeight.lean:149` | 等式、整性、$\|U_1\varphi\|_\sigma^2\le e^{2\cdot3fmb\log^2b}\|\varphi\|_\sigma^2$ | なし | 作用素ノルムの上界 | 14／1 |
| `IsIntegralAndSmall`、`IsShort`、`IsTestForm` | `LowerBound/CarrierForms/…`、`AutomorphicForm/ShortForms.lean:26`、`FalseLifts.lean:117` | ゲージ $\le1$、共役のノルム $\le$ | なし | $\sup$ | 8、22、10 |
| `HasWeightNormSqLe κ F b` | `LowerBound/ComparisonGeometry/LineCoordinates.lean:61` | $\exists\xi$、$\mathrm{toPoly}\,\xi=F$、$\|\xi\|^2\le b$ | あり | $\xi$ が $F$ で決まれば量（未確認） | 5／1 |
| `HasAbsUpToNormPower` | `NumberTheory/LValues/TwistRatio/ModulusNormPowers.lean:17` | $\exists C$、$|c_i|^2=C\,q_i^kf_i^2$ | あり（$C$） | 評価でなく等式 | 4／13 |
| `IsIntegralMeasure` | `ThetaLift/HeckeValues/TameCharacterMeasures.lean:21` | $\exists$ 有限個の点と整な係数 | あり | 評価でない（整性） | 9／1 |
| `HasLogBound D u F l` | `Setting/Magnitudes.lean:55` | $|F|\le e^l$ または $e^l\le F$ | なし | $F$ が量 | 49／2 |
| `IsNearIsometry A ε` | `LinearAlgebra/HilbertSchmidt.lean:139` | $\forall U$、$\dim U-\varepsilon\dim S\le\|A\,\mathrm{pr}_U\|_{HS}^2$ | なし | 可：$\mathrm{tr}((1-A^*A)_+)/\dim S$（自分の計算） | 9／1 |
| `FloorMassLe`、`SchurLe`、`BoundsDecay` | `PoincareMap/…` | 積分・和の上界（$\forall$ の形） | なし | $\sup$ | 14、1、6 |
| `InducedLengthLe`、`AgreesModulo`、`GaugesDifferLe` | `PoincareMap/LocalDensities/Places/Lengths.lean:396`〜 | $\exists y'$（合同な代表）で長さ $\le L^i$ | あり | 商の長さ（下限） | 7、—、4 |
| `HasBoundedIncrements` | `ElementaryDivisors/RootSubstitutions.lean:280` | $\forall s$、$c(Y_s)-c(X_s)\in[1/2,1]$ | なし | 量の不等式 | — |

## 1. 高さを作る所の全部
読み方：証明を読んだ（11 全部。`OperatorHeight` の二つの補題と `exists_isTestForm_le_norm_inner_normalizedPairLift` も）。

`HeightLe` を結論に持つ宣言は 11（`Heights.lean`・`ModulusPowers.lean` の計算の補題 9 つを除く）。GoodTwists の中には無い。

| # | 宣言（場所） | 族 $y_\iota$ | $H$ | $\alpha$ | 局所 $e_p$（$|\iota(Hy_\iota)|\le e^{e_p}$） | 作り方 |
|---|---|---|---|---|---|---|
| 1 | `HasSmallRatios.height_le`（`LowerBound/RegularFamily.lean:14`） | $r_b((\theta\iota)^j)^{-1}$（分岐する対） | 1 | 0 | $\rho_p$ = `regularRatioLogBound p` | `of_le` |
| 2 | `IsRegularFamily.heightLe_of_eq_zpow_mul`（`TwistRatios/TwistedValueHeightBound.lean:31`） | $q_{\theta\iota}^k\,y_\iota$ | そのまま | そのまま | そのまま | `of_eq_zpow_mul_of_coprime`（`mono`） |
| 3 | `HasSmallRatios.heightLe_inv_rpow_mul_prod`（`Chain/Moduli.lean:271`） | $(q^{e/2}\prod_{a\in s}F_a(\theta\iota))^{-1}$ | 1 | 0 | $\le\#s\cdot t\cdot\rho_p$ | 1 → `mono` → `prod` → `inv_rpow_mul_prod` |
| 4 | `…_quotientRatio_choose_two`（`ChainDeterminants/RallisProductDeterminant.lean:411`） | 3 の特別な場合 | 1 | 0 | $\binom m2t\rho_p$ | 3 |
| 5 | `…_turnRatio`（`AuxiliaryFormSpanning.lean:94`） | 同 | 1 | 0 | $m^2t\rho_p$ | 3 → `mono` |
| 6 | `heightLe_norm_normalizedPairLift_sq`（`HeckeValues/UntwistedLiftNormHeight.lean:97`） | 定数 $\|\varphi_1\|^2$ | $n_q/\|\varphi_1\|^2$（$n_q$ = 空の行の対の `integralAlgebraicPart`） | $x^{33}+8f-\sum_\tau\mathrm{jetSize}$ | 0 | `of_mul_le` |
| 7 | `heightLe_inv_ratio`（`HeckeValues/InverseRatioHeight.lean:86`） | $r_a((\theta\iota)^j)^{-1}$（主な対） | $(n_q/\|\varphi_1\|^2)\cdot c_0\bar c_0$ | 6 の $\alpha$ $+\,2(fmb/k+3x^{34})$ | $\beta'_p+2\rho_p+2F(p)\log p$ | `((6.mul h_proj).mul (1.pow 2)).mul h_pair`、`mono` |
| 7a | 　中の `h_proj` | $\langle\mathrm{pr}\Xi_\iota,\mathrm{pr}\Xi'_\iota\rangle$ | 1 | 0 | $\beta'_p$ = `regularDenominatorBound p` | `of_le`、`mono` |
| 7b | 　中の `h_pair` | $\rho_\iota^2/(\langle\Xi,\varphi\rangle\langle\varphi,\Xi'\rangle)$ | $c_0\bar c_0$ | $2(fmb/k+3x^{34})$ | $2F(p)\log p$（$F(p)$ = `localPrimeSumTotal p`） | `of_mul_le` |
| 8 | `heightLe_inv_heckeValueProd_div`（同 `:213`） | $(\mathrm{hv}_j(\vartheta)/\mathrm{hv}_j(1))^{-1}$ | $(\prod_{a\in A}H_a)^2$ | $k\cdot\alpha_7$ | $k\cdot e_7+10m\rho_p$ | `prod`、`mul`、`pow 2`、2 |
| 9 | `heightLe_det_liftCompression_div`（private、`LiftDeterminantHeight.lean:56`） | $\Delta_j(\vartheta)/\Delta_j(1)$、$\Delta=\det(\mathrm{pr}\,U)$ | $\Delta_j(1)$ | $d\cdot3fmb\log^2b$ | $d\,r\,\beta_p$（$\beta_p$ = `regularProjectionLogBound p`） | `of_mul_le` |
| 10 | `heightLe_liftDeterminant_ratio`（同 `:86`） | $Z_j(1)/Z_j(\xi_\iota)$ | $\Delta_j(1)\cdot H_8^{\,d}$ | $d(3fmb\log^2b+k\alpha_7)$ | $d(r\beta_p+k\,e_7+10m\rho_p)$ | `9.mul (8.pow d)`、`mono` |
| 11 | `heightLe_chainDeterminant_one_div`（`ChainDeterminantHeight.lean:52`） | $Z(1)/Z(\xi_\iota)$ | $\prod_jH_{10,j}$ | 和 | 和 $+\,d\binom m2t\rho_p$ | `(4.pow d).mul (prod 10)`、`mono` |

- 定理 C の中の `h_scalar`（$|\gamma(\theta\iota)|^{-2}$）は `5.pow 2`、$H=1$。`h_volume` は 11。
- $H\ne1$ の三か所（6、7b、9）は、前の調査のとおり。ここまでは確かめ直した。
- 気づいたこと 1：三か所とも、**$H=F(1)$、$Hy_\iota=F(\xi_\iota)$** の形である。
  - 9：$F=\Delta_j$。$H=\Delta_j(1)$、$Hy_\iota=\Delta_j(\xi_\iota^j)$。
  - 6＋7：$F_a(\vartheta)=q_\vartheta^{2z-1}\,n_q\,c_0\bar c_0/\|\varphi_\vartheta\|^2$。$H_a=F_a(1)$、$H_a\,y_\iota=F_a(\xi_\iota^j)$（証明の中の `h_norm`、`h_value` から計算した）。
  - $H=1$ の所：$F=r_b^{-1}$、$F(1)=1$。
- 気づいたこと 2：7 の中の族 7a、7b は、`choose` で選んだ試験形式 $\Xi_\iota,\Xi'_\iota$ による。積を取ると消える：$\langle\mathrm{pr}\Xi,\mathrm{pr}\Xi'\rangle\cdot\rho^2/(\langle\Xi,\varphi\rangle\langle\varphi,\Xi'\rangle)=\rho^2/\|\varphi\|^2$。名指しの形では、選んだものに依存する族が主張から消える。
- 気づいたこと 3：9 の二つの材料 `norm_map_det_liftCompression_le`（無限）と `norm_padic_det_liftCompression_le`（局所、$\iota$ 一つ・$\vartheta$ 一つ）は、もう量の形である。9 はそれを `HeightLe` に包んでいるだけ。
- $c_0$ の出どころ：`exists_isTestForm_le_norm_inner_normalizedPairLift`（`HeckeValues/TestFormPairings.lean:714`）。証明の中の式は $c_0=t\cdot L_{\mathrm{twist}}\cdot L$（$t$ = `sharpnessVacuumScale`、整な真空が 0 でない点 $y$ を選んで作る）。ひねり・$\iota$ より前に決まる。

## 2. 高さを使う所
読み方：証明を読んだ（`TwistedLattice.lean:229`〜、`Heights.lean` の二つ）。

- 使うのは一か所：`covolume_add_index_nonneg_of_signedIndexAtLe`。`(hγ.pow n').mul hZ` で $Y_\iota$ の高さを作り、`neg_le_…` に渡す。
- `neg_le_of_norm_map_le_mul_of_local_norm_le`：`obtain ⟨H, α, f, hH, -, hα, h_norm, h_sum⟩`。$h_p\ge0$ は捨てている。使うのは $H\ne0$、$\alpha$、$h_p$ の三つの不等式だけ。数 $Hz$ を作って次に渡す。
- `nonneg_of_norm_le_of_sum_mul_log_le`：数 $W=Hz$ 一つについて。
  - $p=2$ で、すべての $\iota$ についての一様な評価から、$W$ が代数的（`isAlgebraic_of_norm_complexToCp_le`）。
  - $\mathbb Q(W)\to\mathbb Q$ のノルム $q$。$\log|q|\le n\alpha$、$\log|q|_p\le n\,e_p\log p$。どちらも、すべての共役（すべての $\sigma$、$p$ の上のすべての $\iota$）での評価を使う。
  - `log_product_formula` を、$S$ と $q$ の分子・分母の素数を含む範囲で使う。
- $H$ そのものは、積 $Hz$ としてしか使わない。$\alpha$ と $h_p$ は上界としてしか使わない。局所の指数は符号つきでよい（`nonneg_…` の $e$ に符号の条件は無い）。

## 3. 量の形の設計
読み方：自分の設計。Lean には無い。案は `Sizes.lean`、`ProductFormulaNamed.lean`、`TheoremCStatements.lean`（コンパイルしていない）。

### 二つの量
```lean
noncomputable def archNorm (H : ℂ) : ℝ≥0∞ := ⨆ σ : ℂ ≃+* ℂ, ‖σ H‖ₑ
noncomputable def localNorm (p : ℕ) (w : PrimePadicIso → ℂ) : ℝ≥0∞ :=
  ⨆ (ι : PrimePadicIso) (_ : (ι.prime : ℕ) = p), ‖ι.iso (w ι)‖ₑ
```
| | (a) `archNorm H` | (b) `localNorm p w` |
|---|---|---|
| 有限 | $H$ が代数的な時、その時に限る（数学。Lean では片側が未証明） | 仮定しないと分からない |
| 実現 | される（共役は有限個。house） | されるとは限らない（$\iota$ は非可算個、$w_\iota$ は $\iota$ ごとに別の数） |
| 「量 $\le$」 | $\forall\sigma$、$|\sigma H|\le e^\alpha$ と同値 | $\forall\iota\mid p$、$|\iota w_\iota|\le e^{e}$ と同値。「$p$ の上で一様」を含む |
| 積 | 劣乗法的（不等式） | 劣乗法的（不等式） |
| 冪 | 等式 | 等式 |
| $p$ と素な数の冪 | — | 変わらない（いまの `rpow_mul`） |

- 値は `ℝ≥0∞` で持つ。実数の `⨆` は、有界でない時に 0 になり、不等式が誤って真になるので使わない。対数は取らない（`log 0 = 0` が混ざる）。
- いまの述語との関係：`HeightLe c y` $\iff\exists H\ne0$、$\mathrm{heightWith}(H,y)\le c$。ここで $\mathrm{heightWith}(H,y)=\log\mathrm{archNorm}(H)+\sup_T\sum_{p\in T}\log^+\mathrm{localNorm}_p(Hy)$。
- 下限が $-\infty$ になる例（確かめ直した）：$y_\iota=p$、$H=1/N$（$N$ は平方因子なし）。$\mathrm{archNorm}=1/N$、$|\iota(p/N)|_p\le1$。$\mathrm{heightWith}=-\log N$。
- 大事な点：(a)(b) の「$\le$」は、いまの補題の仮定にもう書いてある「すべての $\sigma$ で」「すべての $\iota$ で」と同じものである。`⨆` に書き換えても、存在は一つも減らない。減らすのは $H$ の名指しである。

### 各所の新しい主張（道 N）
ひねりの関数を三つ名指しする（`TheoremCStatements.lean`）。

| いまの宣言 | 新しい定義・主張 |
|---|---|
| 6、7 | `mainPairScale`：$F_a(\vartheta)=q_\vartheta^{2z-1}n_q\,c_0\bar c_0/\|\varphi_\vartheta\|^2$。等式 $r_a(\vartheta)^{-1}=F_a(\vartheta)/F_a(1)$。無限 $|\sigma F_a(1)|\le\exp(x^{33}+8f-\sum\mathrm{jetSize}+2(fmb/k+3x^{34}))$。局所 $|\iota F_a(\vartheta)|\le\exp(\beta'+2\rho+2F(p)\log p)$（仮定：$p\nmid q_\vartheta$、`HasDenominatorsLe ι ϑ j β β'`、$|\iota\,r_{q_2}(\vartheta)^{-1}|\le e^\rho$） |
| 8、9、10 | `liftScale`：$F_j(\vartheta)=\Delta_j(\vartheta)\cdot\bigl(q_\vartheta^{-e_j}(\prod_AF_a(\vartheta)\prod_Br_b(\vartheta)^{-1})^2\bigr)^d$。等式 $F_j(\vartheta)Z_j(\vartheta)=C_j(\prod_AF_a(1))^{2d}$。無限 $\le\exp(d(3fmb\log^2b+k\alpha))$。局所 $\le\exp(d(r\beta+k\,a+10m\rho))$ |
| 4、11 | `chainScale`：$F(\vartheta)=(q_\vartheta^{e/2}\prod_{i<j}\mathrm{qR}_{ij}(\vartheta))^{-d}\prod_jF_j(\vartheta^j)$。等式 $F(\vartheta)Z(\vartheta)=K$。無限 $\le\exp(m\alpha)$。局所 $\le\exp(d\binom m2t\rho+m\,a)$ |
| 1、2、3、5 | 消える。`HasSmallRatios.norm_inv_ratio_le` が、もう局所の主張。$q^{e/2}$ が $\iota$ で単元であることは、補題一つに残す |

- 「比 $Z(1)/Z(\xi_\iota)$ の高さ」は、二つの主張になる：「ひねらない数 $F(1)=K/Z(1)$ は、無限素点でこれだけ」「ひねった数 $F(\xi_\iota)=K/Z(\xi_\iota)$ は、$\iota$ でこれだけ」。比そのものは主張に出ない。
- 等式は、`exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant`（$Z(1)$ で割らない形）と `comparisonDet_spec` からそのまま出る。$Z(1)$ で割った `exists_div_chainDeterminant_one_eq`、`exists_chainDeterminant_one_div_eq` は要らなくなる。
- 定数は、いまと同じ値になる（上の式を足して、`liftDeterminantRatioLogError` と照らした）。丸めも同じ所だけ（$\sum\rho_p\le x_1$）。

### 合成
- 積・冪は、名指しした数の積・冪についての `norm_mul`、`norm_pow` になる。「高さの足し算」の補題は要らない。
- 単調性（`mono`）は、不等式の推移になる。
- $H$ の積を明示すると、定理 C の組み立ては「$F:=$ `chainScale` と置く」の一行と、三つの補題の当てはめになる。定理 C の主張は変わらない。

### 積公式の補題
```lean
theorem covolume_add_index_nonneg_of_normalizedVolume …
    {F : T → ℂ} (hF_one : F 1 ≠ 0) (hF : ∀ ξ, F ξ * L.volume ξ = F 1 * L.volume 1)
    (hF_arch : ∀ σ, ‖σ (F 1)‖ ≤ exp α)
    (hF_loc : ∀ ι, ‖ι.iso (F (θ ι))‖ ≤ (ι.prime : ℝ) ^ h ι.prime)
    (hγ_loc : ∀ ι, ‖ι.iso ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹‖ ≤ (ι.prime : ℝ) ^ g ι.prime)
    (h_sum : ∀ U, (∀ p ∈ U, p.Prime) → S ⊆ U →
      α + ∑ p ∈ U, (2 * e p + n' * g p + h p) * log p ≤ B) :
    0 ≤ c + n' * b_short + B
```
- 証明：$W=F(1)\mathrm{Gram}(1)$。$\mathrm{Gram}(\xi)=Z(\xi)\cdot g_0$ なので、どの $\xi$ でも $W=F(\xi)\mathrm{Gram}(\xi)$。無限は `hF_arch` と共体積。局所は `hF_loc`・`hγ_loc`・指数。`nonneg_of_norm_le_of_sum_mul_log_le` に直接渡す。一段だけ `sorry`（ノルムの積の並べ替え）。
- 代数性：そのまま使える。局所の仮定が「すべての $\iota$ で」の形だからである。$\iota$ 一つずつにばらした補題（`norm_padic_…`）は、定理 C の中で $\theta\iota$ に当てて「すべての $\iota$ で」に戻す。
- 「$p$ の上のすべての $\iota$ で一様」：`hF_loc` の右辺が $\iota$.prime だけの関数であることが、それである。量 (b) の $\sup$ は、これを含む。
- 素数についての和は `h_sum` の一か所。四つの和の補題（`sum_regularRatioLogBound_le`、`sum_regularProjectionLogBound_le`、`sum_regularDenominatorBound_le`、`sum_localPrimeSumTotal_mul_log_le`）の一次結合で出す。
- $h_p\ge0$ の条件と、`of_mul_le` の正の部分の細工は要らなくなる。指数と同じ、符号つきの形にそろう。単位も $p^{h_p}$ か $e^{e_p}$ の一つにそろえられる。

### 上限の扱い
- 主張は「$\forall$ で $\le$」の形のまま書き、「量の不等式」と読む、を勧める。
- 量として書くなら `ℝ≥0∞`。それでも `archNorm_le_iff`、`localNorm_le_iff` で、すぐ $\forall$ の形に戻して使うことになる。

## 4. 証明の筋を変える案
読み方：自分の議論。

| 道 | 中身 | 判定 |
|---|---|---|
| （ア）積公式を一つの数 $W$ について最初に置く | $W=F(1)\mathrm{Gram}(1)$。3 節の補題がそれ | 成り立つ。いまの証明の $H\cdot\mathrm{Gram}(1)$ と同じ数。$H$ を名指しした、という違いだけ |
| （イ）体積そのものを運ぶ | $Z(\psi)$ は、目標の空間 $\mathcal T$（不定値の $Y_0$ の上）の内積による。超越的な周期を含みうる。どの素点でも測れない | $Z$ そのものは不可。$F(\psi)=K/Z(\psi)$ なら可。等式 $F\,Z=K$ はすべてのひねりで成り立つ。（ア）と合わせて道 N |
| （ウ1）$\iota$ ごとに一つの代数的数の、普通の高さ | ひねった数は自分の $\iota$ でしか測れない（確かめた：7、9 の局所の補題は $\iota$ 一つ分） | 不可。前の調査の F3 のとおり |
| （ウ2）族 $\theta$ を $\mathrm{Aut}\,\mathbb C$ について同変に取る | $\theta(\iota\sigma)=\sigma^{-1}\theta(\iota)$、$F(\sigma\vartheta)=\sigma F(\vartheta)$ なら、$|\iota F(\theta\iota)|_p$ は $\iota$ によらない。$p$ ごとに一つの数になり、$\sup$ が要らない | $F$ の同変性（$L$ 値の比の相互律）が Lean に無い。良いひねりの定理も $\iota$ ごと。割に合わない |
| （ウ3）射影の分母を格子の指数にする | 5 節 | できる。道 N と独立 |

- （ア）で「高さという中間の概念」は無くなる。代わりに「正規化した体積の逆数 $F$」という、名前のある対象が入る。
- $K$ の正規化は、$F(1)$ が代数的（共役が有界）であることから、代数的な因子を除いて決まる。

## 5. 良いひねりの側の述語
読み方：定義は全部読んだ。`exists_operator_ellVal_le_liftValuationBound` は主張と証明の前半。`denominatorLe_clearingBound_of_admissibleData`、`exists_mFoldTwist_hasDenominatorsLe` は証明を読んだ。セルマーの下は定義だけ。

| 述語 | 分類 | 説明 |
|---|---|---|
| `HasSmallRatios` | 量の評価 | $|\iota(r^{-1})|\le e^{\rho_p}$。存在なし |
| `IsRegularFamily` | 束 | 族 $\theta$ について、$\forall\iota,j$ をまとめたもの。道 N では定理 C の中でだけ要る |
| `HasDenominatorsLe` の `mainPair` | 量の評価（$\sup$） | $\sup_{\Xi,\Xi'}|\iota\langle\mathrm{pr}\Xi,\mathrm{pr}\Xi'\rangle|=c_\iota(\varphi)c_{\bar\iota}(\varphi)/|\iota\|\varphi\|^2|$、$c_\iota(\varphi)=\sup_\Xi|\iota\langle\Xi,\varphi\rangle|$。合同数の形。実現されるかは不明 |
| `ClearsProjection`、`DenominatorLe` | 存在を隠す（$\Lambda$） | 量にできる（下） |
| リベの出口 | 存在（$\Lambda$） | 固有値ごとの付値の評価つき。行列式の評価より細かい。$\Lambda$ はヘッケ環の元に当たる |
| `TwistedLengthLe`、`HasDivisibleSelmerLengthLe` | DVR の上の本当の長さ＋存在 | 中身は `divisibleLength`、`crystallineSelmerLength : ℕ∞`（`Module.length`）。述語が足すのは「十分大きい係数環すべてで」「モデル $\psi'$・格子 $u$ があって」 |
| `BoundsSelmer` | 本当の長さの評価 | 存在なし |
| `IsAuxTwist` | 存在（生成元 $\sigma$） | 量 $\sum_wv(\psi(\gamma_w)-1)$ は生成元によらないはず（推測）。`IsSmallTwist` の (c) は $\forall$ で書いてある |

`ClearsProjection` の量（`ProjectionDenominator.lean`）：
- $Z$ = 持ち上げの空間、$U$ = 偽の持ち上げの直交（複素部分空間）、$M=\mathrm{pr}(\Lambda_\iota\cap U)$、$N=\Lambda_\iota\cap Z$。
- $\mathrm{relIndexNorm}_\iota(M,N)=\sup\{|\iota\det\Lambda|:\Lambda M\subseteq N\}$。
- 作る側：$\Lambda$ があれば $|\iota\det\Lambda|\le\mathrm{relIndexNorm}$（自明）。
- 使う側（`norm_padic_det_liftCompression_le`）：$T N\subseteq M$ なら $|\iota\det T|\cdot\mathrm{relIndexNorm}\le1$。$N$ を保つ作用素の行列式が整、だけを使う（いまの証明は固有値と `exists_smul_mem_integralForm_maximal` で示している。自由性は使っていない）。
- だから、流れの中では上限の実現は要らない。
- 等式（自分の議論）：$U\supseteq Z$ なので $M\supseteq N$。どちらも階数 $\dim Z$ の自由な格子のはず（主張 A・B）。$M=gN$ なら $\mathrm{relIndexNorm}=|\iota\det g|^{-1}$。$-\log_p$ は $M/N$ の長さ $v(\mathrm{Fitt}_0)$ で、合同加群の大きさに当たる。
- 量にできないもの：セルマーの長さの「格子についての下限」は、実現されるか分からない。正規化した長さの値は係数環ごとに $\frac1e\mathbb N$ にあり、全体では稠密になりうる。ここは述語のままがよい。

## 6. 共体積
読み方：定義と、`TwistedLattice.lean` の Covolume の節の証明を読んだ。

- `normSqAt y σ`：実数の定義。$\mathrm{Re}(\overline{\sigma c}^{\,t}G\,\sigma c)$、$c=c(\Theta_1y)$。もう量。
- `volume ξ`：複素数の定義。$(\Theta_\xi).\mathrm{normDet}^2$。もう量。ただし、どの素点でも測らない（4 節）。
- `CovolumeLe y c`：$\forall\sigma$ の形。存在なし。量は $\mathrm{covol}(y)=\sup_\sigma|\det\mathrm{formGram}(G,\sigma\circ c\circ\Theta_1y)|$。
  - 座標 $c(\Theta_1y_i)$ が代数的なら、値は有限個で、実現される。代数的でなければ $\infty$ でありうる。
  - $\sigma$ をグラム行列式に当てたもの（$\sigma\det\mathrm{Gram}$）とは違う。共役と $\sigma$ が交換しないからである。`norm_map_det_gram_le` が、コーシー・シュワルツで結ぶ。
  - 規則は不等式（アダマール、フィッシャー）。量に書き換えて得るものは無い。
- 作る所は主不等式の中（`covolumeLe_of_normSqAt_le`）。使う所は積公式の補題の無限素点。

## 7. 比較と勧め
読み方：自分の見立て。行数は読んだ証明の長さからの見積もり。

| 道 | 消える | 残る | 新しく要る | 変わる主張 | 量 | 危ない所 |
|---|---|---|---|---|---|---|
| 0 今のまま | — | 全部 | — | 0 | — | — |
| B 局所と和を分ける（$H$ は存在のまま） | 和が各所から消える | `HeightLe`（細い形） | `LocalLe` の類 | 11＋計算 9 | 中 | 存在は減らない。見かけの変更に近い |
| **N 名指し（ア＋イ）** | `HeightLe`、計算 9、`neg_le_…`、宣言 1・2・3・5・9、$Z(1)$ で割った等式 2 つ | `nonneg_of_norm_le_of_sum_mul_log_le`、`HasSmallRatios`、`ClearsProjection` | 定義 3〜4（`testFormScale`、`mainPairScale`、`liftScale`、`chainScale`）、等式 3、無限 3、局所 3、積公式の補題 1、単元の補題 1 | 約 13 ファイル。宣言で、消す 16 前後、書き直す 7 前後、足す 14 前後。約 500 行 | 中 | (1) $F$ が選んだもの（基底、格子、$c_0$）による：引数か `Classical.choose`。(2) 定理 C の中の和の一次結合と、定数の照合。(3) `D.Twist` と `D.TameChar` の型合わせ。(4) $\mathrm{hv}_j(1)=0$ の場合分け（いまは 2 が吸収。`ratio_ne_zero` で要らなくなるはず） |
| Q N の上で `⨆` の量を主張に書く | — | — | `archNorm`、`localNorm` と規則 | N の全部 | 小〜中 | 得るものが無い。`ENNReal.ofReal (exp …)` の型強制が増える |
| R 射影の分母を量に（易しい向きだけ） | `ClearsProjection` の存在 | `DenominatorLe`（作る側の中） | `relIndexNorm` と補題 2 | 4〜5 | 小 | 定義が `⨆`。等式まで言うなら主張 A・B（中〜難） |
| S セルマーの長さを量に | — | — | 格子によらないこと、係数環の極限 | 30 以上 | 大 | 実現が言えない。やらない |

勧め：
1. 道 N。理由：存在（$H,\alpha,h$）が全部消える。途中の段が「素点ごと・ひねりごと」の主張になる。和が一度になる。選んだ試験形式に依存する族が主張から消える。比の等式が要らなくなる。前の調査の指数の量（ひねり一つ分）とも形がそろう（どちらも $\iota$ と $\xi_\iota$ についての局所の主張）。
2. 道 Q は割に合わない。文書の「解釈」で $\sup$ の記号を使えば足りる。
3. 道 R は、やるなら N の後に、易しい向きだけ。等式（合同加群の長さ）は文書に書けば足りる。
4. 道 S、（ウ2）はやらない。
5. N をやる順：積公式の補題 → 9・10（材料がもう量の形） → 6・7（`mainPairScale`） → 11 と定理 C。途中は、古い `HeightLe` の補題を新しい形から導く橋（`of_mul_le` に $H=F(1)$ を渡す）で、ビルドを保てる。

## 確かでない所
- Lean の案は、どれもコンパイルしていない。`‖·‖ₑ`、`iSup₂_le`、`LiftIndex` の型強制、`emptyRowPair` の引数（案では `sorry` で埋めた）は確かめていない。
- `mainPairScale` の式は、`heightLe_inv_ratio` の `h_four`・`h_norm`・`h_value` から手で計算した。$N(Q)$ の冪の指数、$c_0\bar c_0$ と $\rho^2$ の打ち消しは、Lean で確かめていない。
- 新しい形の定数が、いまの定数と一致することは、手で足して照らしただけである。
- 「$Z(\psi)$ は超越的でありうる」は、目標の空間が不定値の $Y_0$ の上、という前の調査の記述による推測。$Z$ が代数的かどうかは確かめていない。道 N はどちらでも通る。
- `archNorm H<\infty\iff$ 代数的` の「$\Rightarrow$」は、Lib には $p$ 進の版しか無い。同じ証明で出るはず、という推測。道 N では使わない。
- `ClearsProjection` の $M$、$N$ が自由な格子であること、$U\supseteq Z$ は、自分の議論。Lean に無い。`falseLiftsAt` の定義（`… ⊓ Z`、$Z$ に `rangeᗮ` を渡す）から読んだ。
- `IsAuxTwist` の量が生成元によらないこと、`HasWeightNormSqLe` の $\xi$ が一意か、は推測。
- `IsNearIsometry` の量の式は、自分の計算（キー・ファンの最大原理）。
- セルマーの側（`divisibleLength` より下）と、`denominatorLe_clearingBound`（固有値の評価から行列式の評価へ）は、証明を読んでいない。
- 棚卸しの数は、名前の依存の集計で、構造体の欄・自動生成の親への畳み込みは粗い。PoincareMap・BesselPoincare の述語は、定義を読んだだけで、網羅していない。
- $c_0$ を `Classical.choose` でなく式で定義する場合の手間（点 $y$ の選び方）は、見積もっていない。
- 行数・宣言数の見積もりは粗い。

## 残したファイル
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantC2/Sizes.lean`（二つの量、規則、`HeightLe` との関係）
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantC2/ProductFormulaNamed.lean`（積公式の補題、名指しの形。証明つき、`sorry` 一つ）
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantC2/TheoremCStatements.lean`（11 の宣言の新しい主張、定理 C の組み立ての手順）
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantC2/ProjectionDenominator.lean`（射影の分母の量）
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantC2/count.py`（棚卸しの数を出した一回限りの集計。引数は `decls.deps.tsv` と名前の並び）

リポジトリの中は、何も書き換えていない。ビルドもコンパイルもしていない。
