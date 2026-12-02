# 量への書き換え：定理 A・B の側（調査 2）

## 結論（30 行以内）
- **全部を量にできる。要る量は一つだけ**：座標の行列 $C$ の小行列式の大きさ。$N(C)=\max|r\text{ 次の小行列式}|_\iota$、$\nu(C)=N([1\,|\,C])$（すべての大きさの小行列式の最大）。どちらも有限の最大で、存在を含まない。
- 述語との関係（自分の議論。Lean には無い）：`SignedIndexAtLe` $\iff N\le p^a$（一次独立の時）。`IndexAtLe`（整な行列）$\iff\nu\le p^a$（仮定なし）。`ColengthDvd M N z` $\iff\sup_{\varphi\in M^n}N_{c_N}(\varphi)\le|z|^{-1}$（$M$ に仮定なし。$N$ に座標があればよい）。
- 最大は、クラメルの公式で実現される。主張 B（有限生成でねじれなし ⇒ 自由）は、どこにも要らない。座標を単射と仮定しなければ、引き戻し・部分空間への制限がそのまま座標になる。
- `IsOntoUpToColength p M n Y c` の量は $\tau(Y;p^n)=-\log_pN([Y\,|\,p^n\cdot1])=\sum_i\min(v(d_i),n)$。依頼の見立て（ウ）は正しい。自然数 $l$ は要らなくなる。
- 主不等式の道筋は一本道。述語を作る・運ぶ宣言は 18。規則の使用は `trans` 9、`map` 8、`of_le` 7、`comap` 5、`of_dvd` 3、`of_diagonal` 2、`of_det_dvd` 1（2 回）、`comp`・`prod`・`map_of_intertwines` 各 1。等式が要る所は無い（全部、上からの評価）。
- 使われていない規則：`ColengthDvd.relLength_le`、`colengthExponent`、`IsOntoUpToColength.colengthExponent_spec`、`IndexAtLe.mono`。
- **定理 A(b) は、行列を一つも書かずに 4 行で出る**：スカラー、ブロック（$N(w\sqcup w')\le N(w)N(w')$）、送る（$f(\Lambda\cap U)\subset\Lambda'\Rightarrow\nu_{\Lambda'}(fw)\le\nu_\Lambda(w)$）、余長の定義。結論は $\mathrm{ind}_{\iota,\vartheta}(y)\le\#t\cdot\mathrm{colen}_\iota(M,S_p)-n\,g_p$。
- $p=N$ の段も、対角の座標の取り替え（$N$ は $\prod|\delta_j|$ 倍以下）と「送る」だけで出る。`ColengthDvd` の規則 6 回分が消える。
- （ア）ひねりごと：前提として要る。$\mathcal T_\iota$ は有限の座標を持たない。ひねりごとにすれば `integralVectors` ごと消せる。
- （エ）グラム行列式を出口にはできない。$z$ を足した族のグラム行列式は、$y$ のグラム行列式から出ない。使う側の補題「$|\iota\det\mathrm{Gram}|\le N_\iota N_{\bar\iota}$」としては良い。
- （オ）は、今の `localSourceModule_spec` がすでにその形（余長・元についての主張）。余長を量にするだけ。読み替えは UpperBound の中（定理 A(b)）が自然。
- 規則 `map`・`comp`・`prod` を小行列式の計算だけで証明する道は見えなかった。証明は今と同じ「族を運ぶ行列を取る」筋で、行列はクラメルの補題から出す。
- **勧め**：（ア）＋（イ）＋（オ）を全部やる。（ウ）は出口の主張（$\tau$）まで。単因子の定理の中の鎖（`colengthDvd_mul_mul_of_smul_top_le` とその下 4 補題）は、述語を証明の道具として残す。そこの途中の加群（像＋余分な生成元）には自然な座標が無く、量にしても読みやすくならない。
- 消える述語：`IndexAtLe`、`SignedIndexAtLe`、`MapsIntoSubmoduleWithDetNormBound`、`integralVectors`、`IsOntoUpToColength`（主張から）。丸めた数 `localSourceColengthExponent`（$\lfloor\cdot\rfloor_+$）も要らなくなる。
- 残る存在：`exists_basis_det_dvd`（分解 $Qd$）、`exists_finset_smul_top_le_range_sup_span`（余分な生成元）。構造の主張で、量は名指しできる。
- $\mathcal T_\iota$ にも量はある：全部のひねりの座標を混ぜた小行列式の上限。述語 ⇒ 量 $\le$、量 $<$ ⇒ 述語（$\varepsilon$ の損）。使わない。
- 定理 B の側：`IsNearIsometry`、`IsSpread` は「すべての部分空間で」の不等式で、行列や乗数の存在を隠していない。量にできるが、得るものは小さい。
- Lean の案は 4 ファイル。コンパイルしていない。

## 0. 棚卸し
読み方：定義は全部読んだ。数は機械の集計（作った道具 `predicate_inventory.py`。主張の結論に名前が出る宣言＝「作る・運ぶ」、仮定にだけ出る＝「使う」。粗い）。「量にできるか」は自分の判断で、A・B の側（上の 7 行）以外は定義だけから。

| 名前 | 場所 | 定義 | 存在 | 量として | 作る/使う |
|---|---|---|---|---|---|
| `IndexAtLe ι y a` | Lattice/TwistedLatticeIndex:135 | $\exists u\in M_S(\mathcal O_\iota)$、$p^{-a}\le\lVert\iota\det u\rVert$、$uy\subset\mathcal T_\iota$ | あり | ひねり一つなら $\nu(C_\xi(y))\le p^a$ と同値（仮定なし）。$\mathcal T_\iota$ では上限、片向き | 5/1 |
| `SignedIndexAtLe ι y a` | 同 :140 | 同じ、$u\in M_S(\mathbb C)$ | あり | ひねり一つ・一次独立なら $N(C_\xi(y))\le p^a$ と同値 | 3/2 |
| `MapsIntoSubmoduleWithDetNormBound u y M a` | 同 :52 | $p^{-a}\le\lVert\iota\det u\rVert\wedge uy\subset M$ | なし（$u$ は引数） | `IndexAtLe` の中身。量にすれば不要 | 3/4 |
| `ColengthDvd M N z` | Lattice/Colength:39 | $\forall n,\Phi\in M^n\ \exists m\in M_n(O)$、$\det m\mid z$、$m\Phi\subset N$ | あり | $N=c^{-1}(\mathcal O^J)$ なら $\kappa(M,c)=\sup_{n,\varphi\in M^n}N_c(\varphi)\le\lvert z\rvert^{-1}$ と同値。$M$ が基底 $b$ を持てば $\kappa=\nu(c(b))$ | 17/2 |
| `IsOntoUpToColength p M n y c` | 同 :108 | $yM\subset M\wedge\exists l\in\mathbb N$、$l\le c$、`ColengthDvd M (yM+p^nM) (p^l)` | あり（二重） | $\tau(y;p^n)=\sum_i\min(v(d_i),n)\le c$。$M$ が自由な時 | 7/1 |
| `CovolumeLe y c` | Lattice/TwistedLattice:74 | $\forall\sigma$、$\lvert\det\mathrm{formGram}(G,\sigma c(\Theta_1y))\rvert\le e^c$ | なし | $\sup_\sigma\log\lvert\cdot\rvert$。無限個の $\sigma$ の上限 | 2/3 |
| `HeightLe c y` | Lattice/Heights:45 | $\exists H\ne0,\alpha,h$（前の報告のとおり） | あり | $H$ が自由で下限が $-\infty$ になりうる。$H$ を名指しすれば二つの量 | 19/2 |
| `GaugeLe d c φ`（Lib） | Lib/…/PAdicGauge:175 | $\forall g$、$\mathrm{weylGauge}(gd,\varphi(g))\le c$ | なし | $\sup_g$（類が有限なので最大）。ノルム $\le c$ の形 | 19/2 |
| `IntegralFormAt`・`IntegralForm`（Lib） | 同 :184、:472 | ゲージ $\le1$ の加群 | なし | 加群。数は運ばない | 5/0、25/2 |
| `IsShort B φ` | AutomorphicForm/ShortForms:26 | すべての $p$ で整 $\wedge\ \forall\sigma,g$、$\mathrm{weylNormSq}(\sigma\varphi(g))\le B$ | なし | $\sup_{\sigma,g}$ | 9/0 |
| `Kernel.raises d d' c` | ThetaLift/Chain/KernelGauge:30 | $\{\Phi:\forall g,h,\xi$、ゲージ$(\ldots)\le\max(c,0)\cdot$ゲージ$(\xi)\}$ | なし | 作用素ノルム（上限）$\le c$ | 15/3 |
| `LeastValLE C μ m n ν r` | ThetaFunction/FormalGroup/LeastValuation:336 | $\exists H,\alpha$、$\sum\alpha_c=\nu$、$p^{-r}\le\prod\lVert\mathrm{coeff}\rVert$ | あり | 名前どおり「最小の付値 $\le r$」。$H$ が無限個で、下限が実現されるかは見ていない | 15/2 |
| `IsVacuumCombination V B f` | ThetaFunction/Vacuum/VacuumCombinations:15 | $\exists r$、$\forall\sigma\ \sum\lVert\sigma r_x\rVert\le B$、$f=\sum r_x\cdot(\ldots)$ | あり | 表し方についての下限（$\sigma$ について一様）。実現は不明 | 3/2 |
| `IsAdmissibleCombination A n d p B z` | ThetaLift/AdmissibleTranslateCombinations:118 | $\exists r$（係数。整性と $\sum\lVert\sigma c\rVert\le B$）、$z=\sum$ | あり | 同上 | 28/2 |
| `DenominatorLe ι O e₀ Z β` | ThetaLift/Descent/FalseLifts:124 | $\exists\Lambda\in\mathrm{End}(Z)$、$e^{-\dim Z\cdot\#r\cdot\beta}\le\lVert\iota\det\Lambda\rVert$、$\Lambda(\mathrm{pr}\,y)$ が整（と内積の条件） | あり | 指数と同じ型（運ぶ作用素の行列式）。射影した格子の座標があれば小行列式の量になるはず（推測） | 4/3 |
| `ClearsProjection ι ϑ j β` | GoodTwists/Statement:39 | 同じ型（内積の条件なし） | あり | 同上 | 6/1 |
| `HasDenominatorsLe` | 同 :59 | `ClearsProjection` $\wedge$ 対の内積 $\le e^{b}$ | あり（前半） | 同上 | 8/4 |
| `HasSmallRatios θ b` | 同 :75 | $\forall\iota$：$p\nmid q$、$\lVert\iota(\mathrm{ratio}^{-1})\rVert\le e^{b_p}$ | なし | $\sup_{\iota\mid p}$ | 7/9 |
| `TwistedLengthLe T Q ψ b` | GoodTwists/Selmer/Line:157 | $\forall^{\mathrm{f}}O'$、$\exists\psi'$、正規化した長さ $\le b$ | あり（模型） | 長さは本当の量。大きい $O'$ で一定かは見ていない | 13/1 |
| `HasDivisibleSelmerLengthLe` | GoodTwists/LiftRepresentations/SelmerHypotheses:401 | $\forall^{\mathrm f}O$、$\exists u,\psi',\zeta'$（格子の模型）、長さ $\le\mathrm{sel}$ | あり | 格子の選び方による。下限の形 | 11/4 |
| `BoundsSelmer` | GoodTwists/Selmer/Line:190 | $\forall O',e,x$：長さ $\le\mathrm{addVal}(P(x))$ | なし | すでに量の不等式 | 2/2 |
| `HasLiftLocalDefectBound` | GoodTwists/Denominators/TraceRelations:686 | $\forall^{\mathrm f}O\ \forall$ 格子 $\exists$ フィルター… | あり | 冒頭しか読んでいない | 1/3 |
| `IsSmallTwist ε Q ψ` | GoodTwists/Selmer/GeneralTheorem:73 | 構造体（`TwistedLengthLe`、$\mathrm{ellVal}\le\beta+\varepsilon$ ほか） | 欄による | 混ざり | 9/6 |
| `KillsCokernel κ s` | GoodTwists/Lifting/CupProductBound:202 | $p^\kappa E^s\in$ イデアル | なし | 二つの指数の組。一つの数でない | 7/22 |
| `HasLogBound D u F l` | Setting/Magnitudes:50 | $\lvert F\rvert\le e^l$ または $e^l\le F$ | なし | 量は $F$ 自身。$l$ は評価 | 41/4 |
| `IsNearIsometry A ε` | LinearAlgebra/HilbertSchmidt:139 | $\forall U$、$\dim U-\varepsilon\dim S\le\lVert A\,\mathrm{pr}_U\rVert_{HS}^2$ | なし | $\mathrm{tr}((1-A^*A)_+)/\dim S$（5 節） | 5/3 |
| `IsSpread B η` | LinearAlgebra/FewTranslates:35 | $\forall F\ \exists s$、$\dim B_s^{-1}F\le((1+\alpha)/2+\eta)\dim V$ | あり（$s$。有限群） | $\max_F\min_s$。有限の値 | 1/3 |
| `HasWeightNormSqLe κ F b` | LowerBound/ComparisonGeometry/LineCoordinates:61 | $\exists\xi$、$\mathrm{toPoly}\,\xi=F$、$\mathrm{weylNormSq}\,\xi\le b$ | あり | `toPoly` が単射なら $\xi$ は一つで、ノルムそのもの（単射かは見ていない） | 3/1 |
| `IsAuxiliaryForm γ B y` | LowerBound/AuxiliaryFormSpanning:27 | $\gamma_\vartheta\Theta_\vartheta y$ が整 $\wedge$ $\mathrm{normSqAt}\le e^B$ | なし | 整性と上限 | 3/4 |
| `IsIntegralAndSmall`、`IsSmallSpecialization`、`ShortRowBases.IsShort`、`IsVacuumScale`、`IsModKernelScale`、`IsTestForm` | LowerBound、ThetaFunction、ThetaLift | 整性と、決まった数での不等式 | なし | 評価の数が定義に埋め込まれている | 4/4、4/4、1/11、5/4、3/6、8/2 |
| `IsIntegralMeasure F` | ThetaLift/HeckeValues/TameCharacterMeasures:21 | $\exists\alpha,u,c$（整な係数の測度） | あり | 整性。数は運ばない | 8/1 |
| `IsChainDatum`（`IsAdmissibleCoeffs`） | ThetaLift/ColumnLiftData:609 | 台、整性、$\sum\lVert\sigma c\rVert\le M^{3fm n_m^2}$ | なし | 評価の数が埋め込み | 3/19 |
| `IsSeesawScale t g scale` | UpperBound/Seesaw/SeesawIdentity:287 | $\forall\vartheta\ \exists\Psi$ 鎖のデータ、等式 | あり | 数は運ばない（`IsChainDatum` を通して運ぶ） | 7/1 |
| `IsLargeDegree`、`IsEdgeCondition`、`DiagramWeightBounds`、`HasBoundedIncrements` | ElementaryDivisors、UpperBound/Divisibility | 大きさの条件の束 | なし | 仮定の束 | 7/21、6/6、0/1、0/8 |
| `FloorMassLe`、`IsCommonBound`、`IsKernelBound`、`IsOpenCellBound`、`BoundsDecay`、`SchurLe` | PoincareMap | 積分・作用素の上界 | なし | 上限 | 5/9、12/5、7/4、9/4、0/5、0/0 |
| `HasSchurBound W rep B D` | PoincareMap/RealPlace/Basic/BesselBasic:681 | $\exists V$（微分の族）… | あり | 冒頭だけ読んだ | 7/1 |
| `HasDeepVector D`、`InducedLengthLe`、`GaugesDifferLe`、`LengthLeAt` | PoincareMap/LocalDensities/Places | 深さ・長さの条件（一部 $\exists$） | 一部 | 定義だけ | 9/3、5/2、3/1、— |

`HasAbsUpToNormPower`（$\exists C$、等式）は評価でないので外した。

## 1. 今の証明が実際に使っているもの
読み方：証明を読んだ（`Colength.lean`、`TwistedLatticeIndex.lean`、`ProjectedPoincareIndex.lean`、`LocalDivisibility.lean` の `localSourceModule_spec`、`LevelPrimeColength.lean`、`ColengthAtLevel.lean`、`ExceptionalSourceValuation.lean` の後半、`MarkOperator.lean`、`HeckeEdgeCoordinates.lean:283`〜、`ElementaryDivisorTheorem.lean:184`〜、`TwistedLattice.lean:150`〜、`MainInequality.lean` の `he` の前後）。使い手の数は依存のデータ。

道筋は一本で、枝分かれが無い（下の各行の使い手は、次の行の一つだけ）。

| # | 宣言（場所） | 環 | $M$ | $N$ | 使う規則 |
|---|---|---|---|---|---|
| 1 | `colengthDvd_mul_mul_of_smul_top_le`（Colength:302）と下の `of_det_dvd`、`colengthDvd_top_smul_top`、`colengthDvd_sup_span`、`colengthDvd_inf_comap_span` | 付値整域 $O$ | $\top\subset O^E$（自由） | $d'Ad\cdot O^E+z\,O^E$。途中に $A O^E+G$、$Ad\,O^E+G$（$G$ は有限個の生成元） | `of_det_dvd`×2、`trans`×4、`map`×2、`of_le` |
| 2 | `colengthDvd_range_pairingMap_mul_edgeRestriction`（ElementaryDivisorTheorem:391） | 付値整域、標数 0 | $\top\subset O^{V\times\mathrm{Exp}}$ | $A\,O+p^mO$。有限生成で $p^m\top$ を含む | 1 と `of_dvd` |
| 3 | `elementary_divisors_edgeHeckeOperator`（:476） | 同 | $\top\subset(X\to\mathrm{Exp}\times H\to O)$ | $A_{\mathrm{edge}}\top+p^m\top$ | `map`（添字の付け替え） |
| 4 | `elementary_divisors`（:530） | 同 | `f.range`（$f$ は自由加群から任意の加群へ） | $Y\cdot$`f.range`$+p^m$`f.range` | `map_of_intertwines` |
| 5 | `isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle`（HeckeEdgeCoordinates:367） | `embValRing`（$\mathcal O_\iota$。離散でない） | `IntegralSourceForm`＝`sourceFormOfValues` の像（自由、階数＝次元） | $Y_lM+p^{j_0}M$ | 無し（4 に当てはめる） |
| 6 | `IsMarked.isOntoUpToColength_scaledHeckeOperator`（MarkOperator） | 同 | 同 | 同 | 無し（定数を広げる） |
| 7 | `IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow`（ExceptionalSourceValuation） | 同 | 同 | $Y_\Lambda^mM+p^{j_p}M$ | `prod`（$m\cdot\#\Lambda$ 個）→ `comp` → `trans`、`map` |
| 8 | `colengthDvd_integralFormAt_diagPointN`（LevelPrimeColength:108） | `embValRing`、$p=N$ | $\mathcal A^\vee$（点 $\delta_0^\vee$ で整） | $\mathcal A^L$（点 $\delta_0$ で整） | `of_diagonal`、`map`、`comap` |
| 9 | `colengthDvd_comap_upOperator_pow`（:199）、`upIntegralExponent_spec` | 同 | $\mathcal A_1$（`IntegralFormAt SourceForm 1`） | $(\mathrm{Up}^i)^{-1}\mathcal A^L$。$\ker\mathrm{Up}^i$ を含み、$M$ に入らない | `comap`×2、`trans` |
| 10 | `localSourceModule_spec`（LocalDivisibility:115） | 同 | `IntegralSourceForm` | $S_p$（4 つの場合） | `of_le`×2、`of_dvd`、`comap` |
| 11 | `colengthDvd_comap_zpow_smul_projectedPoincare`（ProjectedPoincareIndex:93） | `ι.integers` | `integralRamifiedAt ι`＝$M\cap R$ | $A_s^{-1}(\mathcal T_\iota)$。無限個の共通部分の引き戻し | `comap` |
| 12 | `signedIndexAtLe_projectedPoincare`（:110） | 同 | $A_s(M\cap R)$ | $\mathcal T_\iota$ | `map`、`indexAtLe_of_colengthDvd`、`indexAtLe_card_mul`（`of_comp_equiv`×2、`sumElim`）、`signedIndexAtLe_of_zpow_smul` |
| 13 | `star_inequality` の `he` | — | — | — | `SignedIndexAtLe.mono` |
| 14 | `integral_forms_long_of_signedIndexAtLe` → `covolume_add_index_nonneg_of_signedIndexAtLe` | — | — | — | $u$、$u'$ を取り出す（$\iota$ と $\bar\iota$） |

- 格子であることを Lean が示しているのは、5 の $M$ だけ（`range_sourceFormOfValues`）。8 の $\mathcal A^\vee$ は「座標が整」の片向きだけ。
- 2 の下に、述語でない存在が二つある：`exists_basis_det_dvd`（$Qd=$ `edgeRestriction`、$RQ=1$、$\det d\mid w^{\ldots}$）、`exists_finset_smul_top_le_range_sup_span`（$p^{2Nc_0}\top\le B\top+\mathrm{span}\,s$、$\#s\le\theta\cdot$階数）。
- 確かめたこと：`of_diagonal` はスミス標準形を通らない。スミス標準形を通るのは `of_det_dvd` だけ（1 で $d$、$d'$ に 2 回）。

規則ごとの呼び出しの回数（証明の本文で数えた）。

| 規則 | 回数 | 所 |
|---|---:|---|
| `trans` | 9 | 1 で 4、`comp` 1、9 で 1、`colengthDvd_top_smul_top` 1、`of_det_dvd_of_factors` 2 |
| `map` | 8 | 1 で 2、`colengthDvd_sup_span` 1、3、`map_of_intertwines`、`comp`、8、12 |
| `of_le` | 7 | 10 で 2、`prod`（空の積）、1、`colengthDvd_top_smul_top`、`of_det_dvd_of_factors` 2 |
| `comap` | 5 | 8、9 で 2、10、11 |
| `of_dvd` | 3 | 2、10、`of_det_dvd_of_factors` |
| `of_diagonal` | 2 | 8、`colengthDvd_top_smul_top` |
| `of_det_dvd` | 1 補題で 2 回 | 1（$d$ と $d'$） |
| `comp`、`prod`、`map_of_intertwines`、`colengthDvd_mul_mul_of_smul_top_le`、`colengthDvd_sup_span`、`colengthDvd_inf_comap_span` | 各 1 | — |
| 使われていない | — | `relLength_le`、`colengthExponent`、`colengthExponent_spec`、`IndexAtLe.mono` |

## 2. 今の証明の筋のまま、途中も量にする場合
読み方：自分の数学の議論。Lean には無い。Lib・Mathlib の有無は grep と主張の行で確かめた。

**定義（存在を含まない）。** $c:W\to\mathbb C^J$ を線形（単射でなくてよい）、$\Lambda_c=c^{-1}(\mathcal O_\iota^J)$ とする。族 $w$ の座標の行列を $C$（行が族の元）と書く。
- $N_c(w)=\max_{e:r\to J}|\iota\det C_e|$、$\nu_c(w)=N([1\,|\,C])$。
- $\kappa(M,c)=\sup\{N_c(\varphi):n\ge0,\ \varphi\in M^n\}\in[1,\infty]$。

**確かめたこと（紙の上で）。**
- 易しい向き：$uw\subset\Lambda_c\Rightarrow|\det u|\,N_c(w)\le1$。$(uC)_e=u\,C_e$ と `det_mul` だけ。
- 実現：$N(C)\ne0$ なら、最大を与える $e$ で $u=C_e^{-1}$。$(uC)_{ij}=\det C_{e[i\mapsto j]}/\det C_e$ で、絶対値は 1 以下。
- 整な行列での実現：$[1\,|\,C]$ は階数が全部なので、上をそのまま当てる。$u[1|C]=[u\,|\,uC]$ が整だから $u$ も整。**仮定は要らない。**
- 同じ $\Lambda$ を切る座標なら $N$、$\nu$ は同じ（右辺が「行列式の最大」で、座標を含まないから）。
- `ColengthDvd M Λ_c z` $\iff\kappa(M,c)\le|z|^{-1}$。⇒ は易しい向き、⇐ は整な実現と「付値環では $|a|\ge|z|\iff a\mid z$」。

**規則ごとに要る補題。**

| 規則 | 量の形 | 証明に要るもの | あるか |
|---|---|---|---|
| `of_le`、`of_dvd` | $\kappa=1$、単調 | 成分が整なら小行列式も整 | 易しい。型は `norm_det_mul_det_gram_mul_det_le_one`（Lib、GramDeterminant:81）の中にある |
| `trans` | $\kappa(M,c'')\le\kappa(M,c')\,\kappa(\Lambda_{c'},c'')$ | 整な実現（$\Lambda_{c'}$ の座標） | 新しく書く |
| `comap` | $\kappa(M',c\circ f)\le\kappa(M,c)$（$fM'\subset M$） | 定義だけ（座標は合成） | 自明 |
| `map` | $\kappa(M',c')\le\kappa(M,c)$（$M'\subset fM+\Lambda_{c'}$、$f\Lambda_c\subset\Lambda_{c'}$） | 整な実現 | 新しく書く。今と同じ 6 行 |
| `comp`、`prod` | $\tau(AA';a)\le\tau(A;a)+\tau(A';a)$ | `trans` と `map` | 同上 |
| `of_diagonal`、`colengthDvd_top_smul_top` | $N(C\,\mathrm{diag}\,\delta)\le\prod|\delta_j|\cdot N(C)$（$|\delta_j|\ge1$） | 小行列式が $\prod_i\delta_{e(i)}$ 倍になること | 易しい |
| `of_det_dvd` | $\nu(B^{-1})=|\det B|^{-1}$（$B$ は整） | スミス標準形と、整な行列を掛けても $N$ が増えないこと（コーシー・ビネ） | スミス：Lib `IsValuationPair.smith_normal_form`（IntegralLattices:297）。コーシー・ビネ：Lib `det_mul_eq_sum_minors`（MinorProducts:345）。補小行列式のヤコビの等式は Mathlib・Lib に見当たらない |
| `indexAtLe_card_mul`、`sumElim` | $N(w\sqcup w')\le N(w)N(w')$ | 実現二つをブロック対角に（またはラプラス展開：Lib `det_fromCols_eq_sum_minors`、MinorProducts:388） | 新しく書く |
| `signedIndexAtLe_of_zpow_smul` | $N(\lambda w)=|\lambda|^nN(w)$ | 等式 | 自明 |
| `indexAtLe_of_colengthDvd` | $\nu_c(\varphi)\le\kappa(M,c)$（$\varphi\subset M$） | $[1|C]$ の小行列式＝部分族の小行列式 | 易しい |

- Mathlib に無いもの（この版で grep）：フィッティング・イデアル、コーシー・ビネ、ヤコビの等式。`Submodule.IsLattice` はあるが、自由性と共通部分は単項イデアル整域の仮定つき。
- Lib にある近いもの：`isLeast_length_quotient_rowLattice`（SharpMinors:267）。離散付値環で「$O^k/(A$ の行と $a\cdot1$ の行$)$ の長さ＝最大小行列式の付値の最小」。$\tau$ の離散付値環の版そのもの。`fittingIdeal`（FittingIdealsAndLengths:568）もある。主不等式の道筋では使われていない。

**途中の加群が格子であること。** この定式化では $M$ の側に何も要らない。要るのは $N$ の側の座標だけ。

| $N$ | 座標 | 示し方 |
|---|---|---|
| $A_s^{-1}\Theta_\vartheta^{-1}\Lambda_\vartheta$（11、12） | 目標の座標の引き戻し | ひねりごとにする（ア）。$\mathcal T_\iota$ のままでは有限の座標が無い |
| $S_p$、$p=N$（9、10） | $\delta\cdot\mathrm{ev}\circ\mathrm{Up}^{\varrho+1}$ | 引き戻しと対角。単射でない |
| $\mathcal A^L$（8） | $\delta\cdot\mathrm{ev}$ が切る加群は $\mathcal A^L$ に含まれる（Lean の証明の後半がこれ）。等しいかは要らない | すでにある |
| $Y M+p^jM$（5〜7、10） | $B^{-1}c_M$。$B$ は $[Y\,|\,p^j]$ の最大の小行列式の列 | クラメル：ほかの列は $B$ の列の整な結合。だから $B\,\mathcal O^d=YM+p^jM$。**主張 B は要らない** |
| 1 の中の $AO^E+G$ など 4 つ | 同じく最大の小行列式の列 | 階数が全部であること（$a\ne0$、$\det d\ne0$、$z\ne0$）を言う手間が要る |

**等式は要るか。** 要らない。どの使用も `of_dvd`・`hl.trans` で上に広げて終わる。

**作業の量（見立て）。** 一般論が 3 ファイル（小行列式 250〜350 行、座標と余長 200 行、$\tau$ 150 行）と目標の座標（100 行。前の調査の `repCoord`）。書き直す宣言は表の 18 のうち 14。消えるのは `Colength.lean` 323 行と `TwistedLatticeIndex.lean` の指数の部分 約 135 行。1 の中の 4 つの加群に座標を付ける所が、いちばん割に合わない。

## 3. 証明の筋を変える場合
読み方：自分の数学の議論。該当する Lean の証明は 1 節で読んだ。

**（ア）ひねりごとに運ぶ。**
- 変わる所：11 の $N$ を $(\Theta_\vartheta A_s)^{-1}\Lambda_{\vartheta,\iota}$ に。`zpow_smul_projectedPoincare_mem_integralVectors` は消え、ひねり一つ分の `zpow_smul_lowerChainAtLevel_projectedPoincare_mem_integralForm`（すでにある）を直接使う。12 の結論に $\vartheta$ と $p\nmid q_\vartheta$ が付く。14 の `h_int`（`mem_integralVectors` を開く段）が消える。
- `integralVectors` を使うのは、この 4 宣言と `mem_integralVectors_targetLattice` だけ（依存のデータ）。全部消える。
- 失うもの：「全部のひねりに共通の $u$」。どこも使っていない。
- これだけでは述語は減らない。ほかの道の前提。

**（イ）小行列式で運ぶ。** 定理 A(b) は次の四つだけで出る（$c=p^{-g_p}$、$A_s=c\,P_s$、$c_\vartheta$ は目標の座標と $\Theta_\vartheta$ の合成）。
1. $N_{c_\vartheta}(y)=p^{-ng_p}N_{c_\vartheta}(c\,y)$。
2. $N_{c_\vartheta}(c\,y)\le\prod_{s\in t}\nu_{c_\vartheta}(c\,y^{(s)})$（$y^{(s)}$ は $s$ から来る部分族）。
3. $\nu_{c_\vartheta}(A_s\varphi^{(s)})\le\nu_{c_S}(\varphi^{(s)})$。「送る」規則：$f(\Lambda_c\cap U)\subset\Lambda_{c'}$ なら $U$ の族で $\nu_{c'}(fw)\le\nu_c(w)$。$U$ は分岐する形式の部分空間。仮定は元についての主張 (i)。
4. $\nu_{c_S}(\varphi^{(s)})\le\kappa(M,c_S)$。
- 行列 $u$ は、主張にも、この証明にも出ない。出るのは「送る」とブロックの補題の中（クラメル）だけ。
- 「送る」は部分空間 $U$ と格子の共通部分の基底を取らない。$\nu$ の版は場合分けも要らない。
- 源の余長から目標の小行列式へ渡すのは 3 と 4。
- $p=N$：$\nu_{c_L}(\mathrm{Up}^{i+1}\varphi)\le N^l\,\nu_{\mathrm{ev}}(\mathrm{Up}^{i+1}\varphi)$（対角）、$\nu_{\mathrm{ev}}(\mathrm{Up}\,\psi)\le\nu_{c_L}(\psi)$（送る。`upOperator_mem_integralFormAt`）、$\nu_{\mathrm{ev}}(\varphi)\le1$（`integralFormAt_one_le`）。帰納で $N^{l(i+1)}$。8 と 9 の規則 6 回分（`of_diagonal`、`map`、`comap`×3、`trans`）が消える。
- ブロック対角・定数倍・部分族は、それぞれ不等式・等式・不等式になる（2 節の表）。
- 小行列式だけでは出なかったもの：`map`・`comp`・`prod`。コーシー・ビネが与えるのは $\tau(AA';a)\ge\tau(A;a)$ の向きで、要るのは逆。

**（ウ）余長を行列で運ぶ。**
- $\tau(A;a):=-\log_pN([A\,|\,a\cdot1])$。$[A|a\cdot1]$ の $d$ 次の小行列式は「$A$ の $k$ 次の小行列式 $\times a^{d-k}$」なので $\tau(A;a)=\min_{k,\Delta}\bigl(v(\Delta)+(d-k)v(a)\bigr)=\sum_i\min(v(d_i),v(a))$。
- `IsOntoUpToColength p ⊤ n A c` $\iff$ $A$ が整 $\wedge\ \exists l\in\mathbb N$、$\tau(A;p^n)\le l\le c$。量にすれば $\tau(A;p^n)\le c$。値群が $\mathbb Q$ なので、今の述語は $\lceil\tau\rceil\le c$ で少しだけ強い。下流は実数しか使わない。
- 余長の一般の形：$M$ が基底 $b$ を持てば $\kappa(M,c_N)=\nu(c_N(b))$。「$M$ の基底を $N$ の座標で書いた行列の、すべての小行列式の最大」。$N=gM\subset M$ なら $|\det g|^{-1}$。
- 単因子の定理の出口は「$\sum_i\min(v_p(d_i),m)\le(c_{\mathrm{div}}+2Nc_0+\theta m)\cdot$階数」。ファイル冒頭の言葉（少数を除く単因子の平均の指数）と合う。
- 一般の付値整域 $O$ には実数値の絶対値が無い。整除で書く：$[A|a\cdot1]$ のある $d$ 次の小行列式が $z$ を割る（有限の集合の上の存在）。
- 4 の `elementary_divisors`（任意の加群への $f$ の像）は要らなくなる。5 の `h_lift` が「$Y_l$ の、整な代表の座標での行列は辺のヘッケ作用素」を言っているので、3 に直接当てられる。
- 別の形（検討だけ）：$m$ を含まない「大きさ $\ge(1-\theta)\cdot$階数 の小行列式で付値 $\le c\cdot$階数 のものがある」。証明にラプラス展開とヤコビの型の評価が要る。積の規則は切り詰めた形の方が扱いやすい。勧めない。

**（エ）グラム行列式で運ぶ。**
- 出口にはできない。積公式の補題が要るのは $\mathrm{Gram}(\Theta_\xi(y\sqcup z))$。$\mathrm{Gram}(\Theta_\xi y)$ の評価からは出ない（$y$ と $z$ の間の内積が残る。$p$ 進ではフィッシャーの不等式が無い）。
- 使う側の補題としては良い：$|\iota\det\mathrm{Gram}(\Theta_\xi w)|\le N_{\iota,\xi}(w)\,N_{\bar\iota,\xi}(w)$。今の `norm_det_mul_det_gram_le_one` に実現を入れるだけ。$z$ の側は $N(y\sqcup\gamma z)\le N(y)\cdot1$。
- `norm_pow_mul_det_gram_le_of_complex_matrix` は要らなくなる。

**（オ）二つの主張を出口に。**
- 今の `localSourceModule_spec` が、すでにこの形（$l\le$ 評価、`ColengthDvd M S (p^l)`、元についてのゲージの主張）。変えるのは第一・第二項を $\kappa(M,c_{S_p})\le p^{\mathrm{allowedLoss}_p\cdot\dim}$ にすること。
- $\lfloor\mathrm{loss}\cdot\dim\rfloor_+$ の `localSourceColengthExponent` は要らなくなる。
- 読み替えの場所：UpperBound の中（定理 A(b)）。読み替えに要るのは $P_s$、$g_p$、$t$、分岐する形式で、全部 A の側のもの。定理 C と主不等式は、指数の数だけを受け取る。

**自分で考えた道。**
- （カ）$\mathcal T_\iota$ のままの量：座標を全部のひねりについて合併し、混ぜた小行列式の上限を取る。述語 ⇒ 上限 $\le p^a$。上限 $<p^a$ ⇒ 述語（最大でない $e$ でクラメルを使い、スカラーで直す。$\varepsilon$ の損）。前の調査の「量にならない」は、「最大が実現されるとは言えない」の意味に直すのが正確。使う理由は無い。
- （キ）読み方：$N_\Lambda(w)$ は「$w$ の張る格子の、$\Lambda$ についての $\iota$ での共体積」。`CovolumeLe`（無限素点）と同じ型になり、積公式の補題は「すべての素点での共体積の積 $\ge1$」と読める。ブロックの不等式は、アダマール・フィッシャーの $p$ 進の版。文書の「解釈」向き。
- （ク）$N_\Lambda(w)$ は外冪 $\bigwedge^nW$ の、格子 $\bigwedge^n\Lambda$ についてのノルムでの $\|w_1\wedge\cdots\wedge w_n\|$。`ColengthDvd M N z` $\iff\forall n$、$z\bigwedge^nM\subset\bigwedge^nN$。Lean では小行列式の方が軽い。

## 4. 比較と勧め
読み方：自分の見立て。行数は推測。

| 道 | 消える述語 | 残る述語 | 新しく要る補題 | 変わる主張 | 量 | 危ない所 |
|---|---|---|---|---|---|---|
| 筋のまま全部（2 節） | 全部 | 無し | 小行列式、座標と $\kappa$、$\tau$、像の加群の座標、目標の座標 | 表の 18 のうち 14 と `Colength.lean` 全体 | 新 700〜900 行 | 1 の中の 4 加群の座標。読みやすさが増えない |
| （ア）だけ | `integralVectors` | 指数・余長 | 無し | 11、12、14 と `targetLattice` の補題 | 小 | 無い |
| （ア）＋（イ）＋（オ） | `IndexAtLe`、`SignedIndexAtLe`、`MapsInto…`、`integralVectors`。8〜12 の `ColengthDvd` | 例外の素数の `IsOntoUpToColength`（5〜7、10 の一つの場合） | 小行列式（クラメル、ブロック、対角、送る）、目標の座標 | 8、9、10、11、12、13、14 | 新 450〜600 行、消える 約 250 行 | 目標の座標（Lean に無い）。`fromRows` と添字の型合わせ |
| 上＋（ウ）を出口まで | 上＋`IsOntoUpToColength`（主張から） | `ColengthDvd`（1、2 と `Colength.lean` の中だけ。証明の道具） | $\tau$、橋（述語 ⟺ 小行列式が割る）、積 | 上＋3、5、6、7。4 は消える | ＋150〜200 行 | 一般の $O$ での述べ方（整除）。コーシー・ビネの添字（Lib は行が `Fin k`） |
| （エ）を出口に | — | — | — | — | — | 成り立たない |

**勧め：「（ア）＋（イ）＋（オ）、（ウ）は出口まで」。**
- 理由 1：出口だけでなく、定理 A(b) の途中（$p=N$ の鎖、族への読み替え、ブロック、スカラー）が、数の不等式になる。行列は一般の補題 2〜3 個の中に閉じる。
- 理由 2：主張 B も、格子であることの証明も要らない。危ない所は目標の座標一つ。
- 理由 3：丸めが一つ消える（`localSourceColengthExponent`、$l\in\mathbb N$）。
- 「全部を量に」が割に合わない所：1 と 2 の中（`colengthDvd_mul_mul_of_smul_top_le` と下の 4 補題）。途中の加群は「像＋余分な生成元」で、量にするには人工の基底を選ぶことになる。出口の $\tau(d'^{\mathsf T}Bd;z)\le v(\det d')+\#E\,v(a)+v(\det d)+\#s\,v(z)$ が量なら足りる。
- 順番：（ア）→ 小行列式の一般論と目標の座標 →（イ）で 11〜14 →（イ）で 8、9 →（オ）で 10 →（ウ）で 3、5〜7。

## 5. 定理 B の側
読み方：`TheoremB.lean` は全部、`FewTranslates.lean`・`HilbertSchmidt.lean` は定義と主な主張を読んだ。`Application` は主張だけ。量の式は自分の議論。

- 同じ型（行列や乗数の存在を隠した「…以下」）の述語は無い。
- `IsNearIsometry A ε`：$\forall U$、$\dim U-\varepsilon\dim S\le\|A\,\mathrm{pr}_U\|_{HS}^2$。量は $\sup_U\mathrm{tr}\bigl(\mathrm{pr}_U(1-A^*A)\bigr)/\dim S=\mathrm{tr}\bigl((1-A^*A)_+\bigr)/\dim S$（正の固有値の和）。作る所は `isNearIsometry_of_hilbertSchmidtNorm_le` と PoincareMap の出口、使う所は `isSpread_of_second_moment`。規則は `mono`、`proj_comp`。
- `IsSpread B η`：$\forall F\ \exists s$。$s$ は有限群の元で、量は $\max_F\bigl(\min_s\dim B_s^{-1}F/\dim V-(1+\alpha_F)/2\bigr)$。`TheoremB.lean` の中で作って使うだけ（作る 1、使う 3）。
- 定理 B の結論は $\exists t$（平行移動の有限集合）。これは構成で、量ではない。
- `Application` の `poincareSpanningError` は名指しされた数。述語は無い。
- 見立て：書き換えても、固有値の分解を持ち込むだけで得るものが小さい。そのままでよい。

## Lean の案（主な定義と主張）
読み方：自分の案。**コンパイルしていない。** 全文と `sorry` の理由は下のファイル。

```lean
def minorNorm (C : Matrix r J ℂ) : ℝ≥0 :=
  (univ : Finset (r → J)).sup fun e ↦ ‖ι.iso (C.submatrix id e).det‖₊
def allMinorNorm (C : Matrix r J ℂ) : ℝ≥0 := minorNorm ι (fromCols (1 : Matrix r r ℂ) C)

lemma minorNorm_mul_left (u : Matrix r r ℂ) (C) : minorNorm ι (u * C) = ‖ι.iso u.det‖₊ * minorNorm ι C
lemma exists_mul_integral (hC : minorNorm ι C ≠ 0) :
    ∃ u, ‖ι.iso u.det‖₊ * minorNorm ι C = 1 ∧ ∀ i j, ‖ι.iso ((u * C) i j)‖ ≤ 1
lemma exists_integral_mul_integral (C) :
    ∃ u, (∀ i k, ‖ι.iso (u i k)‖ ≤ 1) ∧ (∀ i j, ‖ι.iso ((u * C) i j)‖ ≤ 1) ∧
      ‖ι.iso u.det‖₊ * allMinorNorm ι C = 1

structure Coordinates (W) where Index : Type; coord : W →ₗ[ℂ] Index → ℂ   -- 単射は仮定しない
def Coordinates.colengthNorm (M : Submodule ι.integers W) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (φ : Fin n → M), (c.indexNorm ι fun i ↦ (φ i : W) : ℝ≥0∞)
theorem colengthDvd_iff_colengthNorm_le (hz : z ≠ 0) :
    ColengthDvd M (c.lattice ι) z ↔ c.colengthNorm ι M ≤ (‖ι.iso (z : ℂ)‖₊ : ℝ≥0∞)⁻¹
lemma integralIndexNorm_map_le (f : W →ₗ[ℂ] W') (U : Submodule ℂ W)
    (hf : ∀ φ ∈ U, φ ∈ c.lattice ι → f φ ∈ c'.lattice ι) (hw : ∀ i, w i ∈ U) :
    c'.integralIndexNorm ι (f ∘ w) ≤ c.integralIndexNorm ι w

def truncNorm (A : Matrix d d ℂ) (a : ℂ) : ℝ≥0 := minorNorm ι (fromCols A (a • 1))
theorem truncNorm_mul_le (hA) (hA') : truncNorm ι A a * truncNorm ι A' a ≤ truncNorm ι (A * A') a

theorem indexNorm_projectedPoincare_le (ι) (t) (hy : ∀ i, ∃ s ∈ t, y i ∈ … '' (D.integralRamifiedAt ι))
    (ϑ : D.MFoldTwist) (hϑ : Nat.Coprime ι.prime ϑ.normQ) :
    (C.indexNorm ι ϑ y : ℝ≥0∞) ≤ (D.localSourceCoords ι).colengthNorm ι D.IntegralSourceForm ^ #t *
      (p : ℝ≥0∞) ^ (-(n * (D.gainExponent ι.prime : ℝ)))
```
- 仮定：目標の格子に座標があること（`TargetCoords`。$p$ ごとに一つで、$\iota$ と $\bar\iota$ に共通）。族に一次独立は仮定しない。
- well-defined：$N$、$\nu$ は有限の最大で、いつでも定義される。同じ加群を切る座標では同じ値。$\kappa$ は上限で、$\infty$ になりうる。対数を取った量は $N\ne0$ の時だけ意味を持つので、主張は乗法的な形で書く。
- 実際に証明まで書いたのは `minorNorm_mul_left`、`exists_mul_integral` の骨組み、`exists_integral_mul_integral`、`colengthNorm_comap_le` など短いものだけ。

## 確かでない所
- Lean の案は、どれもコンパイルしていない。`Finset.sup` と `NNReal`・`ENNReal` の補題名、`fromCols`・`fromRows` の `simp`、`ι.integers` の元と $\|\iota x\|\le1$ の読み替えは確かめていない。
- 目標の側の座標（整な代表での値）は Lean に無い。前の調査の類推に頼っている。指標つきの `range_sourceFormOfValues` が本当に同じ長さで書けるかは、試していない。
- コーシー・ビネを使う二つ（整な行列を掛けても $N$ が増えない、$\nu(B^{-1})=|\det B|^{-1}$）は紙の上の議論。Lib の補題は行が `Fin k`、内側の添字が `LinearOrder` で、当てる手間は見積もっていない。
- $N(C)\ne0\iff$ 行が一次独立、に当たる補題が Lib にあるかは見つけていない。
- 1 の中の加群が全部、階数全部であること（$\det d\ne0$ など）は、自分の議論。Lean では確かめていない。
- $\tau(A;a)=\sum_i\min(v(d_i),v(a))$ と、小行列式の式は、手で確かめただけ。
- `map`・`comp`・`prod` を小行列式の計算だけで証明する道は「私には見えなかった」で、無いことの証明ではない。
- 8 で $\mathcal A^\vee$、$\mathcal A^L$ が座標の加群に等しいか（Lean は片向きの包含だけ）は確かめていない。勧める道では要らない。
- 作業の行数は推測。
- 棚卸しの「作る/使う」は、主張の文字列で結論と仮定を分けた粗い集計。C の側と GoodTwists・PoincareMap の述語の「量にできるか」は、定義だけからの判断。`HasLiftLocalDefectBound`、`HasSchurBound` は冒頭しか読んでいない。
- 定理 B の量の式（正の固有値の和）は、自分の計算。

## 残したファイル
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantAB2/MinorNorm.lean`（小行列式の大きさ $N$、$\nu$、クラメルによる実現、ブロック、対角）
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantAB2/CoordinateLattice.lean`（座標、族の指数、余長 $\kappa$、述語との橋、送る規則）
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantAB2/TruncatedColength.lean`（$\tau(A;a)$、`IsOntoUpToColength` との橋、積、単因子の定理の述べ直し）
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantAB2/TheoremAbQuantity.lean`（(i)・(ii)、$p=N$ の鎖、定理 A(b)、主不等式と積公式の補題での使い方）
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantAB2/predicate_inventory.py`（棚卸しの集計。対象は引数で渡す。今後も使えそうなら `study/tools` の候補）
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/quantAB2/show_body.py`（定義の本体を出す。`show_decl.py --proof` で足りるなら不要）

リポジトリの中は何も書き換えていない。ビルドもコンパイルもしていない。
