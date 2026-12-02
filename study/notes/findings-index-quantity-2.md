# 指数と余長を量として定義できるか（調査 2）

## 結論（25 行以内）

- **指数は、ひねり一つ分なら量として定義できる。** 主張 B も「下限が実現されるか」の議論も要らない、行列の存在を含まない式がある：$\mathrm{ind}_{\iota,\xi}(y)=\log_p\max_I\bigl|\iota\det\bigl(c(\Theta_\xi y_i)_j\bigr)_{i,\,j\in I}\bigr|_p$。$c$ は「$p$ の上で整な代表での値」の座標、$I$ は座標の $n$ 個組（$n$ 次の小行列式の最大）。
- $y$ が一次独立で $\Theta_\xi$ が単射なら、これは $\min\{v_p(\iota\det u) : u\,\Theta_\xi y\subset\Lambda_{\xi,\iota}\}$ に等しく、最小は実現される（$u=(G_I)^{-1}$、クラメルの公式）。座標・代表・基底の取り方によらない。
- 依頼者の仮説 3 は正しい。ただし、証明は主張 B を通らない方が短い。
- 主張 A は、目標の側では Lean の材料でほぼ出る。安定化群が自明（`classAut_lastResidueLevel_eq_bot`）なので、`freeLevelEquiv` で形式 = 類の上の関数。源の側では、同じ主張がもう証明してある（`range_sourceFormOfValues`）。$p$ がレベルを割っても変わらない。
- 主張 B は正しい。Lean には行列の形である：`IsValuationPair.exists_isPrimitiveMatrix_mul`、`IsValuationPair.hermite`、`isValuationPair_valuationSubring`（Lib）。
- 仮説 4 は確かめた。積公式の補題が指数から取り出すのは $\Theta_{\xi_\iota}(u\,y)\in\Lambda_{\xi_\iota,\iota}$ と $\bar\iota$ の分だけ。量の仮定に替えると、替わるのは `h_local` の最初の二行だけ。
- **穴が一つ**：$\bar\iota$ の側も、$\iota$ に合わせたひねり $\xi_\iota$ で測る（$\xi_{\bar\iota}$ ではない）。仮定は「$\mathrm{ind}_{\iota,\xi_\iota}(y)\le e_p$ かつ $\mathrm{ind}_{\bar\iota,\xi_\iota}(y)\le e_p$」の二つ。「すべての $\iota$ で $\mathrm{ind}_{\iota,\xi_\iota}$」だけでは足りない。
- 仮説 5 は確かめた。定理 A(b) の $u$ は、全部のひねりに共通。源の側で作るからである（源の加群 $S_p$ はひねりによらない）。量の結論は、いまの定理から一行で出る（一次独立も要らない）。
- A(b) の途中の段は、一次独立でない族にも述語を使う形で述べてある（`∀ n z`）。書き換えは要らない。述語のまま運び、出口だけ量にすれば済む。
- **余長も量にできる**：$M$ が自由な格子、$M\cap N$ が同じ階数の格子の時、$\mathrm{colen}(M,N)=v(\det g)$（$M\cap N=g\,M$）。`ColengthDvd M N z` は、この時ちょうど $\mathrm{colen}(M,N)\le v(z)$ と同値。
- 源の側の使う所は、全部この範囲に入る（$M$ = `IntegralSourceForm` は自由）。入らないのは一か所：A(b) の中の $N=A^{-1}(\mathcal{T}_\iota)$（無限個の共通部分の引き戻し）。ここは、ひねりごとにすれば入る。
- $\mathcal{T}_\iota$ のままで量にする道は、見つからなかった。有限個のひねりで決まる、という主張は Lean に無い。下限としては実数になるが、実現されるとは言えない。
- 仮説 8 は、指示により調べていない（短い所見だけ）。
- Lean の案は四つのファイルに残した（コンパイルしていない）。

## 仮説 1：主張 B

読み方：自分の数学の議論。Lean は主張だけ読んだ（`hermite` の証明は読んでいない）。

- 数学として正しい。$\mathcal{O}^N/(\mathcal{O}^N\cap V)$ は $K^N/V$ に埋め込まれ、ねじれが無く有限生成。付値環の上では自由。完全列が分裂する。離散は要らない。
- Lean（Lib）にある、行列の形：
  - `New.isValuationPair_valuationSubring`（`Lib/General/LinearAlgebra/ValuationPairBasics.lean:22`）：体の付値部分環は `IsValuationPair`。$(\mathcal{O}_\iota\subset\mathbb{C})$ に使える。
  - `New.IsValuationPair.hermite`（`Lib/General/LinearAlgebra/HermiteForm.lean:134`）：体の成分の $n\times k$ 行列は $y=U_\iota D$、$U\in GL_n(R)$。
  - `New.IsValuationPair.exists_isPrimitiveMatrix_mul`（同 `:178`）：左逆を持つ $X$ に、$b\in GL_k(A)$ があって $Xb$ は成分が整で、整な左逆を持つ。これが主張 B そのもの（$Q=Xb$ の列が $V\cap\mathcal{O}^N$ の基底、$\ker R$ が補空間）。
  - `New.exists_elementary_divisors_mod_summand`、`exists_mul_inv_eq_mul_diagonal`（`New/Lattice/ValuationMatrices.lean`）は、付値整域の上の行列だけ（体の成分でない）。
- Mathlib の別の道：`Module.Flat.flat_iff_torsion_eq_bot_of_isBezout`（`RingTheory/Flat/TorsionFree.lean:93`）と `Module.free_of_flat_of_isLocalRing`（`RingTheory/LocalRing/Module.lean:299`）。
- 「有限生成でねじれのない加群は自由」を一文で述べた補題は、見つけていない（網羅はしていない）。
- 指数の定義には、主張 B は要らない（仮説 3）。要るのは、余長の側で「$M\cap N$ が格子」を言う時。

## 仮説 2：主張 A

読み方：定義と、源の側の証明（`range_sourceFormOfValues`）を読んだ。目標の側の補題は Lean に無い（案を書いた）。

- `weylGauge κ e g ξ` $=\|\rho(g_p^{-1})\,\iota(\xi)\|$（座標の $p$ 進絶対値の最大。`SmoothAlgebraicForms.lean:143`）。`IntegralForm` の台集合は $\{\varphi : \forall g,\ \mathrm{weylGauge}(g,\varphi(g))\le 1\}$（`PAdicGauge.lean:474`）。
- 類の代表への分解は、Lean にある：
  - `exists_eq_map_mul_rep_mul`（`Lib/Adelic/Hecke/Basic.lean:171`）：$g=\gamma\,r_c\,k$。
  - `levelSpace_smoothFormRep_apply`、`levelSpace_ext_doubleCosets`、`freeLevelEquiv`（`Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean:73, 81, 244`）。`freeLevelEquiv` は指標つきで、安定化群が自明なら「形式 ≅ 類の上の関数」。
  - `exists_reps_integralAbove`（`PAdicGauge.lean:263`）：$p$ の上で整な代表系。
  - `weylGauge_embFin`（`:120`）、`weylGauge_mul_of_mem_integralAbove`（`:140`）、`weylGauge_le_one_iff`（`:160`）。
- 源の側では、主張 A は証明済み：`range_sourceFormOfValues`（`New/AutomorphicForm/HeckeEdgeCoordinates.lean` の 325 行あたり）。`IntegralSourceForm` $=$ $\mathcal{O}^{\text{類}\times\mathrm{WeylIndex}}$ の同型な像。`classAut_levelX_zero_eq_bot` を使う。
- 目標の側は、同じ証明の指標つきの版で出る（推測。書いて確かめてはいない）。違いは $\varphi(gk)=\chi(k)\varphi(g)$ の $\chi(k)$ だけで、1 の冪根なので $|\iota\chi(k)|=1$。安定化群は自明（`classAut_lastResidueLevel_eq_bot`、`TargetLattice.lean:39`）。
- だから、依頼者の道筋のうち「有限の安定化群の不変部分」と「主張 B」は、ここでは要らない。
- 注意：`valueCoord`（`PAdicGauge.lean:506`）の代表は `c.out` で、$p$ の上で整とは限らない。`IntegralForm` $=$ `valueCoord`$^{-1}(\mathcal{O}^J)$ とは言えない。$p$ ごとに代表を取り直す。
- $p$ がレベルを割る場合：レベルは `stdLevel` に含まれ、$p$ の上で整（`stdLevel_le_localLevel`）。ゲージの不変性は変わらない。主張 A は変わらない。変わるのは源の側の $p=N$ だけ（ずらした点 $\delta_0$ でのゲージ。`LevelPrimeColength.lean` が、合わせた代表で扱う）。
- 定値であること：`LevelForm` は `stdSpace E n`（$n$ 個のノルムの和）の上でだけ定義してある。有限次元は `finite_levelSpace_algFormRep`（`HeckeEigenforms.lean:352`）。類の有限性の `HasFiniteType` の出どころは、確かめていない。

## 仮説 3：ひねり一つなら、指数は量

読み方：自分の数学の議論。Lean には無い。

- 依頼者の議論は正しい。$\Theta_\xi(y)=g\,b$ なら、$u\,y$ が整 $\iff u\,g\in M_n(\mathcal{O}_\iota)$。$v(\det u)\ge -v(\det g)$、$u=g^{-1}$ で等号。基底を替えると $g$ は $GL_n(\mathcal{O})$ 倍で、$v(\det g)$ は変わらない。
- もっと直接の式がある。$G$ を、$\Theta_\xi(y_i)$ の座標を行に並べた $n\times J$ 行列とする。
  - $(uG)$ の列 $I$ の部分 $=u\cdot G_I$（どちらも正方）。$uG$ が整なら $|\det u|\cdot|\det G_I|\le 1$。コーシー・ビネは要らない。
  - $|\det G_I|$ が最大の $I$ で $u=G_I^{-1}$ と置くと、$uG$ の成分は（別の小行列式）$/\det G_I$ で、整。
  - だから $\min v(\det u)=-\min_I v(\det G_I)$。$\mathrm{ind}=\log_p\max_I|\iota\det G_I|$。
- 要るのは「$\Lambda=c^{-1}(\mathcal{O}^J)$、$c$ は単射」だけ。$\Lambda$ の自由性も、$c$ の全射性も要らない。
- 一次独立でない時：小行列式が全部 $0$。乗法的な量 $N_{\iota,\xi}(y)=\max_I|\iota\det G_I|\in\mathbb{R}_{\ge 0}$ なら、$0$ として定義される。対数は取れない。指示のとおり、$\mathrm{ind}$ は一次独立な族に限る。$N$ はどの族にも定義され、「述語 $\Rightarrow N\le p^a$」は一次独立を仮定しない。
- 値は有理数（値群が $\mathbb{Q}$）。Lean では実数で持てば足りる。

## 仮説 4：積公式の補題は、ひねり一つ分しか使わない

読み方：証明を読んだ（`TwistedLattice.lean:231-286`）。

- 確かめた。`he ι` と `he ι.conj` から $u$、$u'$ を取り、`h_int` で `mem_integralVectors` を $\xi=\theta\,\iota$ に当てるだけ。ほかのひねりは使わない。
- 渡す先 `norm_pow_mul_det_gram_le_of_complex_matrix`（`:179`）は、はじめから「$\Theta_\xi(u\,y)\in$ `L.lattice ξ ι`」の形の仮定を取る。
- 量の仮定に替えると：`h_indep` と `h_inj` から $\Theta_{\theta\iota}\circ y$ は一次独立。「実現される」補題で $u$、$u'$ を取り出す。そこから先は変わらない。
- **穴**：`he ι.conj` は $\bar\iota$ での指数だが、使うひねりは $\theta\,\iota$（`h_int ι.conj u' (hθ ι) hu'_mem`）。新しい仮定は $\mathrm{ind}_{\iota,\theta\iota}\le e_p$ と $\mathrm{ind}_{\bar\iota,\theta\iota}\le e_p$ の両方。A(b) は「すべての許されるひねりで」を出すので、両方出る。
- グラム行列式の不等式は正しい。$\Theta y=g\,b=g'\,b'$（$b$、$b'$ は $\iota$、$\bar\iota$ の格子の基底）なら $\det\mathrm{Gram}=\overline{\det g'}\cdot\det\langle b',b\rangle\cdot\det g$。真ん中は `norm_inner_le_one` で整。$v_\iota(\overline{\det g'})=v_{\bar\iota}(\det g')$。
- $z$ のブロック：$\mathrm{ind}(y\sqcup\gamma z)\le\mathrm{ind}(y)+\mathrm{ind}(\gamma z)\le\mathrm{ind}(y)$（$\gamma\Theta z$ は整なので $\mathrm{ind}(\gamma z)\le 0$）。劣加法性は、ブロック対角の行列から出る。いまの証明（`extend`）と同じ中身。

## 仮説 5：定理 A(b) の側

読み方：証明を読んだ（`ProjectedPoincareIndex.lean` 全体、`LocalDivisibility.lean` の `localSourceModule_spec`）。その下（`gaugeLe_…`）は読んでいない。

- 確かめた。$u$ は全部のひねりに共通。理由：行列は、源の側の `ColengthDvd IntegralSourceForm S (p^l)` から来る。$S$ = `localSourceModule p` はひねりによらない。ひねりが入るのは「$S$ の元の持ち上げは、どの $\vartheta$ でも $p^{g_p}$ で割れる」（`h_gauge`）だけ。
- 量の結論は、いまの定理から一行で出る：`SignedIndexAtLe ι y a` と $p\nmid q_\xi$ から $N_{\iota,\xi}(y)\le p^a$。一次独立は要らない。
- **途中の段と、一次独立でない族**（追加の問い）：
  - `signedIndexAtLe_projectedPoincare` は $y$ に一次独立を仮定しない。
  - `indexAtLe_card_mul` の仮定 `hA` は `∀ n z`（集合 $A_s$ の中のすべての有限の族）。`indexAtLe_of_colengthDvd` も、`ColengthDvd` も、すべての族について述べる。空の族にも使う。
  - 中で実際に使う族は、$y$ を $s$ ごとに分けた部分族と、その源の側の持ち上げ。$y$ が一次独立なら、これらも一次独立（部分族。$y_i=P_s(\varphi_i)$ なので $\varphi$ も）。
  - 結論：途中は述語のまま運び、出口で量に直せば済む。書き換えは要らない。途中も量にするなら、`hA` を一次独立な族に限れば通る（中身は劣加法性と $\mathrm{ind}(c\,y)=\mathrm{ind}(y)-n\,v(c)$）。
- 主不等式（`MainInequality.lean:155-190`）：`he` を、$\iota$ と $\bar\iota$、ひねり $\theta\,\iota$ についての二つの $N\le p^{e_p}$ に替える。`.mono` と `he_sum` は変わらない。定理 C（`TheoremC.lean:58`）は仮定をそのまま渡すだけ。
- 見えたこと：A(b) の本当の中身は、ひねりによらない量 $[\,M : M\cap S_p\,]\le l_p$（$M$ = `IntegralSourceForm`）と、元についての主張（i）。文書の「定理 A(b) に寄せた形」は、余長を量にすれば、そのまま量の主張になる。

## 仮説 6：余長も量にできるか

読み方：`Colength.lean` は証明を読んだ。使う所は主張と、`localSourceModule_spec`・`LevelPrimeColength`・`isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle`・`elementary_divisors` の証明を読んだ。量の議論は自分のもので、Lean に無い。

**定義。** $M$ が階数 $d$ の自由加群、$M\cap N$ も階数 $d$ の自由加群の時、$M\cap N=g\,M$ として $\mathrm{colen}(M,N):=v(\det g)\ge 0$。基底によらない（$g$ は $GL_d(\mathcal{O})$ 倍）。

**述語との関係。** この時 `ColengthDvd M N z` $\iff\mathrm{colen}(M,N)\le v(z)$。（$\Rightarrow$：$M$ の基底に述語を当てる。$\Leftarrow$：`ColengthDvd.of_det_dvd` と `.map`。）いまの述語は、量の不等式そのもの。

**使う所。**

| 場所 | $M$ | $N$ | 量になるか |
|---|---|---|---|
| `Colength.lean` の一般の補題（`of_det_dvd`、`of_diagonal`、`colengthDvd_top_smul_top`、`colengthDvd_mul_mul_of_smul_top_le`） | $\mathcal{O}^E$ | 行列の像、$+z\,\mathcal{O}^E$ | なる（$\det\ne 0$ の時）。`colengthDvd_sup_span` は一般の $V$ で、ならない |
| `ElementaryDivisorTheorem.lean:403, 438, 481`（作る） | $\mathcal{O}^{(H\times X)\times\mathrm{Exp}}$ | $A$ の像 $+\,p^m\cdot\top$ | なる。$N$ は有限生成、$p^mM\le N\le M$ |
| `elementary_divisors`（`:537`、運ぶ） | `f.range`（一般の加群への像） | $Y M+p^mM$ | $f$ が単射なら、なる。主張は一般の $f$ |
| `HeckeEdgeCoordinates.lean:378`、`MarkOperator.lean:101, 160`、`ExceptionalSourceValuation.lean:70-79`（運ぶ、積） | `IntegralSourceForm`（自由、階数 = 次元） | $YM+p^{j_0}M$ | なる |
| `LevelPrimeColength.lean:109`（作る、$p=N$） | $\mathcal{A}^\vee$（点 $\delta_0^\vee$ で整） | $\mathcal{A}^L$（点 $\delta_0$ で整） | なる。どちらも合わせた代表で座標つきの格子（証明の中の `ev`） |
| 同 `:200`、`ColengthAtLevel.lean:25`（運ぶ） | `IntegralFormAt SourceForm 1` | $(\mathrm{Up}^{i})^{-1}(\mathcal{A}^L)$ | $N$ は格子でない（$\ker\mathrm{Up}^i$ を含みうる、$N\not\le M$）。$M\cap N$ は格子。なる |
| `LocalDivisibility.lean:120`（まとめ） | `IntegralSourceForm` | `localSourceModule p` | 上の三つの場合。なる |
| `ProjectedPoincareIndex.lean:97`（運ぶ） | `integralRamifiedAt ι` | $A^{-1}(\mathcal{T}_\iota)$ | **ならない**。$\mathcal{T}_\iota$ が無限個の共通部分。ひねりごとの $N_\xi=(\Theta_\xi A)^{-1}(\Lambda_\xi)$ にすれば、なる |
| `TwistedLatticeIndex.lean:212`（使う） | 任意の $M\subset V$ | $\mathcal{T}_\iota$ | 同上 |

- 「$M\cap f^{-1}(\Lambda)$ は格子」の理由（自分の議論）：$M/(M\cap f^{-1}\Lambda)\cong(f(M)+\Lambda)/\Lambda$。$f(M)+\Lambda$ は有限生成でねじれが無く、自由。商は有限表示。有限生成な $M$ から有限表示な加群への全射の核は有限生成。よって自由（主張 B の型の補題）。
- `integralRamifiedAt ι` $=$ `IntegralSourceForm` $\cap$ 部分空間。自由であることに、主張 B が本当に要るのはここ。
- **`relLength_le` との関係**：離散付値環では `relLength M N` $=$ 長さ$(M/(M\cap N))=\mathrm{colen}(M,N)$。$\mathcal{O}_\iota$ では $\mathcal{O}/p$ の長さが無限なので、長さでは測れない。$v(\det)$（0 次のフィッティング・イデアルの付値）が、その代わり。GRH の道筋で `relLength_le` を使うのは GoodTwists の側で、主不等式の A(b) の道ではない（grep で見ただけ）。
- **`IsOntoUpToColength p M n y c`**：$yM\le M$ かつ、自然数 $l$ があって $\mathrm{colen}(M,yM+p^nM)\le l\le c$。量は $\sum_i\min(v(d_i),\,n)$（$d_i$ は $y$ の単因子）。自然数 $l$ は $p^l\in\mathcal{O}$ と書くためだけ。量にすれば要らない。
- **単因子の定理**（`elementary_divisors`、仮定は標数 0 の付値整域）の結論は、この切り詰めた量の上界。
- **規則**（両辺が定義される時）：
  - `of_le`：$M\le N\Rightarrow\mathrm{colen}=0$。
  - `trans`：$\mathrm{colen}(M,P)\le\mathrm{colen}(M,N)+\mathrm{colen}(N,P)$。$P\le N\le M$ なら等号。
  - `comap`、`map`：不等式（部分商）。等号にはならない。
  - `comp`：$\mathrm{colen}(M,fN+aM)\le\mathrm{colen}(M,fM+aM)+\mathrm{colen}(M,N+aM)$。
  - `prod`：切り詰めた量の劣加法性。
  - `of_det_dvd`：$\mathrm{colen}(\mathcal{O}^d,A\mathcal{O}^d)=v(\det A)$（等号）。
  - `indexAtLe_of_colengthDvd`：$\mathrm{ind}_\Lambda(y)\le\mathrm{colen}(M,\Lambda)+\mathrm{ind}_M(y)\le\mathrm{colen}(M,\Lambda)$。
  - `indexAtLe_card_mul`：$\mathrm{ind}(y\sqcup y')\le\mathrm{ind}(y)+\mathrm{ind}(y')$。
  - `signedIndexAtLe_of_zpow_smul`：$\mathrm{ind}(c\,y)=\mathrm{ind}(y)-n\,v(c)$（等式）。
- 量にできない所：(1) $N$ が $\mathcal{T}_\iota$ を含む所。(2) 一般の加群への像（`elementary_divisors` の $f$、`colengthDvd_sup_span` の $V$）。ねじれがありうる。主張の一般性の問題で、使う所では $f$ は単射。
- `trans`・`comap`・`map` の不等式には、有限表示のねじれ加群の「長さ」$v(\mathrm{Fitt}_0)$ の加法性が要る。Lean に無い。

## 仮説 7：$\mathcal{T}_\iota$ のままで量にする道

読み方：自分の数学の議論。Lean は `integralVectors` を使う所を grep しただけ。

- 見つからなかった。「$\mathcal{T}_\iota$ が有限個のひねりで決まる」という主張は、Lean に無い（`integralVectors` を使うのは `TwistedLattice*.lean`、`TargetLattice.lean`、`ProjectedPoincareIndex.lean` だけ）。
- $\mathcal{T}_\iota$ は、一つの格子 $\Theta_{\xi_0}^{-1}(\Lambda_{\xi_0})$ に含まれる。A(b) から、下からも押さえられそうである（像が張れば）。挟まれていても、有限生成とは限らない。例：階数 1 で $\bigcap_k a_k\mathcal{O}$、$v(a_k)\uparrow\sqrt2$ は $\{v>\sqrt2\}$ で、単項でない。下限 $\sqrt2$ は実現されない。
- 挟まれていれば、下限 $\inf v(\det u)$ は実数として定義できる。実現されないので、述語とは「$\le a+\varepsilon$」の形でしか結べない。
- 使う所は、ひねり一つ分しか要らない。$\mathcal{T}_\iota$ を量にする必要は無い。

## 仮説 8：数体の上の話

読み方：調べていない（優先しない、との指示）。見えた範囲だけ。

- Lean にあるのは、自明なひねりの空間の座標 `valueCoord` と、有理数の行列 `valueMetric`、$\mathrm{Aut}\,\mathbb{C}$ を座標に作用させる `conjCoord`。
- $\Theta_\xi(y)$ の有理性の主張は、見ていない。あるとも無いとも言えない。
- 小行列式の式なら、数体の模型は要らない。小行列式が代数的数なら、$\mathrm{ind}$ はその素点での付値。

## 定義と署名の案

読み方：自分の案。**コンパイルしていない。** 全文はファイルに。

```lean
/-- n × J の行列の、n 次の小行列式の、ι での絶対値の最大 -/
def minorNorm (ι : PrimePadicIso) (G : Matrix (Fin n) J ℂ) : ℝ≥0 :=
  (univ : Finset (Fin n ↪ J)).sup fun e ↦ ‖ι.iso (G.submatrix id e).det‖₊

structure LatticeCoord (ι) (Λ : Submodule ι.integers W) where
  Index : Type
  coord : W →ₗ[ℂ] Index → ℂ
  injective : Function.Injective coord
  mem_iff (φ : W) : φ ∈ Λ ↔ ∀ j, ‖ι.iso (coord φ j)‖ ≤ 1

def LatticeCoord.indexNorm (c : LatticeCoord ι Λ) (w : Fin n → W) : ℝ≥0 :=
  minorNorm ι (of fun i j ↦ c.coord (w i) j)

-- 補題 1（一次独立は要らない）
lemma LatticeCoord.norm_det_mul_indexNorm_le_one (hu : ∀ i, ∑ k, u i k • w k ∈ Λ) :
    ‖ι.iso u.det‖₊ * c.indexNorm w ≤ 1
-- 補題 2（実現される）
lemma LatticeCoord.exists_matrix (hw : LinearIndependent ℂ w) :
    ∃ u, ‖ι.iso u.det‖₊ * c.indexNorm w = 1 ∧ ∀ i, ∑ k, u i k • w k ∈ Λ

def Coords.ind (ι) (ξ) (y : Fin n → V) : ℝ := Real.logb ι.prime (C.indexNorm ι ξ y)
```

- well-defined：`indexNorm` $\ne 0$ の時 $(\texttt{indexNorm})^{-1}=\max\{|\iota\det u| : u\,w\subset\Lambda\}$。右辺は座標を含まない。
- 定理 A(b) の出口：`(D.signedIndexAtLe_projectedPoincare h_scale ι t hy).indexNorm_le D.targetCoords hϑ`。結論は $N_{\iota,\vartheta}(y)\le p^{\#t\cdot l_p-n\,g_p}$、$p\nmid q_\vartheta$ のすべての $\vartheta$ で。
- 積公式の補題の仮定：`he : ∀ ι, C.indexNorm ι (θ ι) y ≤ p ^ e p ∧ C.indexNorm ι.conj (θ ι) y ≤ p ^ e p`。
- 余長：`latticeIndexElt M N' e f h`（$\det g$、単数倍を除いて）と `colengthDvd_iff_latticeIndexElt_dvd`。

## 作業の見積もり

読み方：推測。易しい順。

1. `SignedIndexAtLe.indexNorm_le` と補題 1。行列の計算だけ。
2. `mem_integralForm_iff_repCoord`（目標の側の座標）。手本（`range_sourceFormOfValues`）の指標つきの版。
3. 補題 2（クラメルの公式と、最大性）。小行列式の添字の扱いが手間。
4. 積公式の補題の量の版。3 があれば、二行の差し替え。
5. `targetCoords` を作る（$\vartheta$ と $p$ ごとに代表を選ぶ）。選択が入る。
6. 余長と述語の同値。`of_det_dvd` があるので $\Leftarrow$ は軽い。
7. 余長の規則を量の不等式として証明する（$v(\mathrm{Fitt}_0)$ の加法性、$M\cap f^{-1}\Lambda$ が格子）。一番重い。新しい理論が要る。

指数だけなら 1〜5 で足りる。余長は、6 までにして述語を「$\mathrm{colen}\le v(z)$ の言い換え」と位置づけるのが軽い。

## 確かでない所

- Lean の案は、どれもコンパイルしていない。名前・型の細部は確かめていない。
- 目標の側の `mem_integralForm_iff_repCoord` は、手本からの類推。$|\iota\chi(k)|=1$ の補題の場所は確かめていない。
- `minorNorm_ne_zero_iff`（階数と小行列式）に当たる補題が Lib にあるかは、見ていない。`det_mul_eq_sum_minors`（`Lib/General/MatrixMinors/MinorProducts.lean:345`）はある。
- $\mathrm{Up}$ が単射かどうかは見ていない。単射なら、$p=N$ の所の $N$ も格子。
- 余長の規則の不等式は、紙の上の議論。とくに `comap`・`map`・`comp`・`prod`。
- 「$\mathcal{T}_\iota$ は有限生成とは限らない」は一般論。実際の $\mathcal{T}_\iota$ がどうかは、分からない。
- `MainInequality.lean:137` の一次独立は、指示の文を信じた（その行は読んでいない）。
- `HasFiniteType` の出どころ、仮説 8 は、調べていない。

## 残したファイル

- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/index2/ClaimB.lean`
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/index2/IntegralFormCoordinates.lean`
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/index2/IndexQuantity.lean`
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/index2/ColengthQuantity.lean`

リポジトリの中は、何も書き換えていない。ビルドもしていない。
