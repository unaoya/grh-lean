# 指数と余長を量として定義できるか（調査 1）

## 結論（25 行以内）
- 指数は、ひねり一つ・素点一つなら、存在を含まない量として定義できる。$\Theta_\xi(y)$ の、整な格子の基底での座標の行列 $C$（$n\times N$）について $\mathrm{ind}_{\iota,\xi}(y)=\log_p\max_J\|\iota\det C_J\|$（$n$ 次の小行列式の最大）。
- これは依頼者の $-v_p(\iota\det g)$ と同じ数である。基底によらない。一次独立なら値は $\mathbb Q$ に入り、最小は $u=g^{-1}$ で実現される。
- 主張 B は正しい。Lib に行列の形でそのままある（`IsValuationPair.exists_isPrimitiveMatrix_mul`）。Mathlib の 3 つの補題でも出る。
- 主張 A は正しい。しかも主張 B は要らない。源でも目標でも、類の安定化群は自明と Lean で示してある。整な形式は「整な代表での値の座標が全部 $\mathcal O_\iota$」で、$\mathcal O_\iota^{\text{類}\times\text{WeylIndex}}$ と同型になる。
- 源の側は、この同型が補題としてすでにある（`range_sourceFormOfValues`）。目標の側は同じ形の補題が無い。材料は全部ある。
- $p$ がレベルを割っても変わらない。レベルは `stdLevel` に入り、指標は有限位数だからである。
- 積公式の補題は、ひねり $\theta\iota$ 一つ分しか使わない（確かめた）。仮定を量に替えても、残りの証明はそのまま通る。
- 注意が一つある。$\bar\iota$ で要るのは「$\bar\iota$ での、$\iota$ のひねり $\theta\iota$ についての量」である。$\theta\bar\iota$ ではない。
- 定理 A(b) は、全部のひねりに共通の $u$ を作っている（確かめた）。量の形の結論は、いまの定理と易しい向きの補題から、数行の系として出る。
- 易しい向き（$u$ があれば小行列式が抑えられる）は、一次独立を使わない。だから定理 A(b) の途中の段は述語のままでよい。書き換えるのは出口だけで済む。
- ひねり $\theta$ は定理 C の中で選ばれる（`TheoremC.lean:70`）。定理 C の入口は「$p\nmid q_\xi$ のすべての $\xi$ とすべての $\iota$ で量 $\le e_p$」の形になる。
- 余長は、$M$ が自由な格子で $M\cap N$ が有限生成なら、本当の量 $v(\det)$ になる。$N\le M$ は要らない（$N$ を $M\cap N$ に替えてよい）。
- 主不等式の道筋で、量にならないのは一か所だけ。`colengthDvd_comap_zpow_smul_projectedPoincare` の $N$ が、$\mathcal T_\iota$ の引き戻し（無限個の共通部分）である。ここは述語のまま運べばよい。
- $M\cap N$ が有限生成でないと、下限は実現されないことがある（$M=\mathcal O$、$N=\mathfrak m$）。その時は「述語 $\Rightarrow$ 量 $\le$」「量 $<$ $\Rightarrow$ 述語」の二つの片向きになる。
- $\mathcal T_\iota$ のままで量にする道は、見つからなかった。有限個のひねりで決まるという材料は Lean に無い。
- 仮定 8（数体）は優先しない指示なので、短く見ただけである。
- Lean の案は 4 ファイルに残した。コンパイルしていない。

## 仮説 1：主張 B
読み方：数学は自分の議論。Lib の補題は主張を読んだ。Mathlib は主張の行だけ見た。

- 正しい。$\mathcal O^N/(\mathcal O^N\cap V)$ は $K^N/V$ に入るので、ねじれが無く有限生成。だから自由で、完全列が分裂する。$\mathcal O^N\cap V$ は $\mathcal O^N$ の商なので有限生成、ねじれが無いので自由。階数は $\dim V$。
- Lib にある形：
  - `New.IsValuationPair.exists_isPrimitiveMatrix_mul`（`Lib/General/LinearAlgebra/HermiteForm.lean:178`）。$X$（$n\times k$、左逆あり）について、$b\in GL_k(A)$ があって、$Xb$ は $R$ に成分を持ち、$R$ に成分を持つ左逆を持つ。主張 B の行列の形そのものである。
  - `New.isValuationPair_valuationSubring`（`Lib/General/LinearAlgebra/ValuationPairBasics.lean:22`）。体の `ValuationSubring` に上を当てられる。$(\mathbb C,\mathcal O_\iota)$ に使える。
  - `IsValuationPair.hermite`（`HermiteForm.lean:134`）、`smith_normal_form`（`IntegralLattices.lean:297`）。
  - New の側：`exists_mul_inv_eq_mul_diagonal`、`exists_elementary_divisors_mod_summand`（`New/Lattice/ValuationMatrices.lean:28`、`:114`）。
- Mathlib の道：`ValuationRing → IsBezout`（`RingTheory/Valuation/ValuationRing.lean:381`）、`flat_iff_torsion_eq_bot_of_isBezout`（`RingTheory/Flat/TorsionFree.lean:93`）、`Module.free_of_flat_of_isLocalRing`（`RingTheory/LocalRing/Module.lean:299`、仮定は `Module.Finite` と `Flat`）。
- 「有限生成でねじれなし $\Rightarrow$ 自由」を一つにまとめた補題は、Lib・New には見当たらなかった。

## 仮説 2：主張 A
読み方：定義と、源の側の補題の証明を読んだ。目標の側の同型は Lean に無く、自分の議論。

- 定義（確かめた）：
  - `LevelForm` は `levelSpace (algFormRep κ e) (levelOf …) (χ ∘ reduction)`（`LevelForms.lean:160`）。
  - `IntegralForm j` $=\{\varphi:\forall g,\ \mathrm{weylGauge}(g,\varphi(g))\le1\}$（`PAdicGauge.lean:474`）。
  - `weylGauge g ξ` $=\|\rho(g^{-1})\,\iota(\xi)\|$（座標の最大。`SmoothAlgebraicForms.lean:143`）。
- 類の代表での値への分解は、Lean にある：
  - `freeLevelEquiv`（`Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean:248`）。安定化群が自明なら、`levelSpace ≃ₗ[ℂ] (類 → W)`。逆は `deltaForm` の和。
  - `levelSpace_ext_doubleCosets`、`evalClassReps_injective`（同 `:85` 付近）。
  - `finrank_levelSpace_formTranslation`（同 `:355`）。次元は $\#\text{類}\cdot\dim W$。
  - `exists_reps_integralAbove`（`PAdicGauge.lean:263`）。$p$ の上で整な代表が取れる。
  - `weylGauge_le_one_iff`（同 `:160`）。整な点では、ゲージ $\le1$ は座標が全部整なことと同値。
- 安定化群は、両側で自明と示してある。だから「不変部分と主張 B」の段は要らない。
  - 目標：`classAut_lastResidueLevel_eq_bot`（`New/ThetaLift/TargetLattice.lean:39`、すべての $\vartheta$ で）。
  - 源：`classAut_levelX_zero_eq_bot`（`New/AutomorphicForm/Levels/SourceLevel.lean:62`）。
- 源の側は、主張 A が実質 Lean にある：`range_sourceFormOfValues`（`New/AutomorphicForm/HeckeEdgeCoordinates.lean:327`）。`IntegralSourceForm` は $\mathcal O^{\text{類}\times\text{WeylIndex}}$ からの写像の像である。写像は `freeLevelEquiv` の逆の制限なので単射。「自由」という形の補題は無い。
- 目標の側は、同じ形の補題が無い。証明の型は `exists_smul_mem_integralForm_maximal` の前半（`New/LowerBound/ComparisonOperators/OperatorHeight.lean:96`）にある。
- $p$ がレベルを割る場合：変わらない。使うのは二つ。レベルが `stdLevel` に入ること（`instIsLevelLevelOf`、`CongruenceLevels.lean:320`）と、指標が有限位数なこと（`isOfFinOrder_level_char`）。`range_sourceFormOfValues` は $p$ に条件を付けていない。
- 定値であること：形式の空間が `stdSpace E n`（符号が全部 1）の上で定義されている。類の有限性は `HasFiniteType stdRatPoints K`。
- 穴になりうる点：代表を整に取らないと、類ごとの格子は $\rho(g)\mathcal O^N$ の形になる。一般の `PadicPlace`（$\iota$ の像が $\mathbb Q_p$ を含むとは限らない）では、自由かどうかが自明でない。整な代表を使えば、どの `PadicPlace` でも通る。`valueCoord` は `c.out` を使うので、枠には使えない。

## 仮説 3：ひねり一つなら、指数は量
読み方：自分の数学の議論。Lean には無い。

- 正しい。$b$ は直和因子 $\Lambda\cap V_y$ の基底なので、$u\,g\,b\subset\Lambda$ は $u\,g\in M_n(\mathcal O_\iota)$ と同値。$\det(ug)\in\mathcal O_\iota$ から $v(\det u)\ge-v(\det g)$、$u=g^{-1}$ で等号。
- 要るのは「$\Theta_\xi(y)$ が一次独立」だけである。
- 存在を含まない形：$\Lambda$ の基底での座標の行列 $C$ について $\|\iota\det g\|=\max_J\|\iota\det C_J\|$。理由：$C=gB$ で、$B$ は直和因子の基底の行列なので、小行列式のどれかが単元。
- 基底によらないこと：すべての $r>0$ で「$\max_J\|\iota\det C_J\|\le r$ $\iff$ $\exists u$、$\|\iota\det u\|\ge r^{-1}$、$u\,w\subset\Lambda$」。右辺は基底を含まない。
- 易しい向き（$\Leftarrow$）は $(uC)_J=u\,C_J$ だけで、一次独立も主張 B も要らない。実現の向き（$\Rightarrow$）に主張 B が要る。
- 一次独立でない時：小行列式は全部 $0$。述語はどの $e$ でも成り立つ（$y$ を消す行を大きく伸ばせる）。量は $-\infty$ に当たる。指示のとおり、量は一次独立な族にだけ定義し、不等式は $\max_J\|\cdot\|\le p^e$ の形で述べれば、どちらの場合も意味を持つ。

## 仮説 4：積公式の補題は、ひねり一つ分しか使わない
読み方：証明を読んだ（`New/Lattice/TwistedLattice.lean:231`〜`286`）。

- 確かめた。`he ι` と `he ι.conj` から $u$、$u'$ を取り、`h_int` で `mem_integralVectors` を $\xi=\theta\iota$ にだけ当てる。ほかのひねりは使わない。
- $\bar\iota$ の分は「$\bar\iota$ での、ひねり $\theta\iota$」である（`h_int ι.conj u' (hθ ι) hu'_mem`）。量の仮定は $\mathrm{ind}_{\iota,\theta\iota}(y)\le e_p$ と $\mathrm{ind}_{\bar\iota,\theta\iota}(y)\le e_p$。依頼の書き方と合っている。
- 残りは通る。量から $u$、$u'$ を実現の補題で取り直し、`norm_pow_mul_det_gram_le_of_complex_matrix`（`:179`）に渡せば `h_local` が出る。ほかの段は指数に触れない。
- 実現に要る一次独立は、仮定から出る。`h_indep` から $y$ の一次独立、`h_inj` から $\Theta_\xi y$ の一次独立。
- グラム行列式の不等式は正しい。$\|\bar\iota\det u'\|\cdot\|\iota\,\mathrm{Gram}\|\cdot\|\iota\det u\|\le1$（`norm_det_mul_det_gram_le_one`、`:168`）に $u=g^{-1}$、$u'=g'^{-1}$ を入れる。
- $z$ の側：ブロック対角 $\mathrm{diag}(u,\gamma\cdot1)$ で $\|\iota(|\gamma|^{2n'}\mathrm{Gram}(\Theta_\xi(y\sqcup z)))\|\le p^{\mathrm{ind}_\iota+\mathrm{ind}_{\bar\iota}}$。いまの証明と同じ計算である。
- 気づいたこと：`targetLattice` の `norm_inner_le_one` は、`IsAllowed` の仮定を使っていない（`TargetLattice.lean:59` で捨てている）。`IsAllowed` が効くのは `integralVectors` の定義だけである。

## 仮説 5：定理 A(b) の側
読み方：証明を読んだ（`New/UpperBound/ProjectedPoincareIndex.lean` 全部、`LocalDivisibility.lean` の `localSourceModule_spec`、`New/MainInequality.lean:105`〜`215`）。

- 確かめた。$u=p^{-g_p}\cdot\mathrm{blockdiag}_{s\in t}(u_s)$ で、$u_s$ は局所の源の加群（ひねりによらない）の余長から出る。全部のひねりに共通である。
- 量の結論は、そのまま出る。いまの定理と易しい向きから、$p\nmid q_\vartheta$ のすべての $\vartheta$ で $\max_J\|\iota\det C_J\|\le p^{\#t\cdot\mathrm{colen}_p-n g_p}$。一次独立は要らない。案は `pluckerNorm_projectedPoincare_le`。
- 途中の段で、一次独立でない族に述語を使っているか：使っている。
  - `signedIndexAtLe_projectedPoincare` は、$y$ の一次独立を仮定していない。
  - `indexAtLe_card_mul` の仮定 `hA` は「$A_s$ の中のすべての有限の族」。
  - `indexAtLe_of_colengthDvd` は `ColengthDvd`（すべての有限の族）から出る。
  - `signedIndexAtLe_of_zpow_smul` も仮定しない。
- それでも途中の補題の書き換えは要らない。述語のまま運び、出口で系を一つ足せば済む。
- 主不等式での使い方：
  - `MainInequality.lean:137` で `LinearIndependent ℂ y` を取っている。
  - `he`（`:155`）を、すべての許される $\vartheta$ についての量の形に替える。`.mono` の所は不等式の推移になる。
  - `he_sum` は変わらない。
  - 定理 C（`integral_forms_long_of_signedIndexAtLe`、`TheoremC.lean:61`）の仮定を、同じ形に替える。$\theta$ は中で選ぶ（`:70`）ので、入口は「すべての $\vartheta$」の形が要る。

## 仮説 6：余長も量にできるか
読み方：`Colength.lean` は証明を読んだ。使う所は主張と証明の冒頭。量の規則は自分の議論。

使う所の一覧（$M$、$N$、環）。
| 所 | $M$ | $N$ | 環 | $M\cap N$ |
|---|---|---|---|---|
| `Colength.lean` の作る補題（`of_det_dvd`、`of_diagonal`、`colengthDvd_top_smul_top`、`colengthDvd_sup_span`、`colengthDvd_mul_mul_of_smul_top_le`） | $\mathcal O^E$ か一般 | 行列の像、$a\cdot\top$ など | 付値整域 | 有限生成 |
| `colengthDvd_range_pairingMap_mul_edgeRestriction`、`elementary_divisors_edgeHeckeOperator`（`ElementaryDivisorTheorem.lean:391`、`:476`） | $\top\subset\mathcal O^{V\times\mathrm{Exp}}$ | $\mathrm{range}\,A+p^m\cdot\top$ | 付値整域、標数 0 | 自由、階数は全部 |
| `elementary_divisors`（同 `:530`） | $f.\mathrm{range}$（$f$ は自由加群から。単射は仮定しない） | $Y M+p^mM$ | 同上 | 有限生成。$M$ にねじれがありうる |
| `isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle`（`HeckeEdgeCoordinates.lean:367`）、`MarkOperator.lean:98`、`ExceptionalSourceValuation.lean:69` | `IntegralSourceForm` | $YM+p^{j}M$ | `embValRing` | 自由な格子 |
| `colengthDvd_integralFormAt_diagPointN`、`colengthDvd_comap_upOperator_pow`（`LevelPrimeColength.lean:108`、`:199`）、`upIntegralExponent_spec` | `IntegralFormAt SourceForm (点)` | 別の点での整な形式、$\mathrm{Up}^i$ の逆像 | `embValRing`、$p=N$ | 有限生成のはず（下） |
| `localSourceModule_spec`（`LocalDivisibility.lean:115`） | `IntegralSourceForm` | `localSourceModule` | `embValRing` | 上の二つの場合 |
| `colengthDvd_comap_zpow_smul_projectedPoincare`（`ProjectedPoincareIndex.lean:93`） | `integralRamifiedAt ι` | $A^{-1}(\mathcal T_\iota)$ | `ι.integers` | **無限個の共通部分。有限生成か不明** |
| 使う所：`indexAtLe_of_colengthDvd`（`TwistedLatticeIndex.lean:210`） | $A_s$ の像 | $\mathcal T_\iota$ | 同上 | 同上 |

- $N\le M$ でない所は妨げにならない。`ColengthDvd M N z` は `ColengthDvd M (M ⊓ N) z` と同値である（$M$ の元の結合は $M$ に入る）。
- 源の側：$M$ は自由な格子（仮説 2）。$YM+p^jM$ は有限生成でねじれが無いので自由、$p^jM$ を含むので階数は全部。余長は $v(\det)$、つまり $M/N\cong\bigoplus\mathcal O/(d_i)$ の $\sum v(d_i)$ である。
- 行列 $A$ の時は等式になる：$\ell(\mathcal O^r/(A\mathcal O^r+p^m\mathcal O^r))=\sum_i\min(v(d_i),m)$。単因子の定理の結論は、この和の上界である。
- $p=N$ の所：有限個の格子の共通部分と、格子の線形写像による逆像は、付値環の上で有限生成になる（主張 B と、$L_1\cap L_2$ が $L_1\oplus L_2$ の直和因子であることから）。だから量になるはず。Lean でも紙でも細部は詰めていない。
- 述語と量の関係（$M$ は自由、基底 $b$）：$\mathrm{colen}:=\inf\{v(\det m):m\,b\subset N\}$。
  - 述語 $\Rightarrow$ $\mathrm{colen}\le v(z)$（$\Phi=b$ に当てる）。
  - $\mathrm{colen}<v(z)$ $\Rightarrow$ 述語（$m$ を取り、`ColengthDvd.of_det_dvd` と `.map`）。
  - $M\cap N$ が有限生成なら、実現されて $\iff$ になる。
- 量にできない例：$M=\mathcal O$、$N=\mathfrak m$（値群 $\mathbb Q$）。$\mathrm{colen}=0$ だが `ColengthDvd O 𝔪 1` は偽。主不等式の道筋で起こりうるのは、表の太字の所だけである。
- `relLength_le`、`colengthExponent_spec`：離散付値環で、述語が本当の長さを抑える。量の定義と整合する。`embValRing` は離散でないので、主不等式の道筋では使えない。使われていない（findings の 7 節）。
- 規則（量の形。同じ階数の自由な格子で）：
  - `trans`：$P\le N\le M$ なら等式 $\ell(M/P)=\ell(M/N)+\ell(N/P)$。包含が無ければ不等式。
  - `map`：$\ell(M'/N')\le\ell(M/N)$（商への全射）。
  - `comap`：$\ell(M'/N')\le\ell(M/N)$（部分加群）。
  - `comp`・`prod`：$\ell(M/(fN+aM))\le\ell(M/(fM+aM))+\ell(M/(N+aM))$。
  - `indexAtLe_of_colengthDvd`：族の指数 $\le\ell(M/(M\cap\mathcal T_\iota))$。ここは述語のまま。
  - `indexAtLe_card_mul`・`sumElim`：小行列式の最大について、$(y\sqcup y')$ の値 $\le$ $y$ の値 $\times$ $y'$ の値。不等式。
- 見立て：余長を量に替えて得るのは、源の側の「$M/N$ の単因子の付値の和」という読み方である。規則の多くは不等式のままで、証明は結局、行列でやることになる。

## 仮説 7：全部のひねりの共通部分 $\mathcal T_\iota$
読み方：自分の議論。Lean には材料が無い。

- 無い。$\mathcal T_\iota$ のままで量にする道は、見つからなかった。
- ひねり $\vartheta$ ごとに行き先の空間（レベル）が違い、ひねりは無限個ある。有限個で決まるという補題は、`TargetLattice.lean` にも定理 A(b) の下にも無い。
- 無限個の格子の共通部分は、値群が $\mathbb Q$ だと、階数 1 でも有限生成でないことがある（$\{x:v(x)\ge c\}$、$c$ が無理数）。
- $\mathcal T_\iota$ が階数全部を持つか（各 $y$ のスカラー倍を含むか）も、Lean では示されていない。
- 下限としての量は定義できるが、実現が言えないので、行列の存在の形に戻る。
- 積公式の補題が使うのはひねり一つ分なので、$\mathcal T_\iota$ の量は要らない。

## 仮説 8：数体の上の話にできるか
読み方：定義と grep だけ（優先しない指示）。

- 言えること：ひねらない行き先には、有理的な座標とグラム行列がある（`valueCoord`、`valueMetric : Matrix _ _ ℚ`、`PAdicGauge.lean:506`、`:511`）。`CovolumeLe` は、座標に $\sigma\in\mathrm{Aut}\,\mathbb C$ を作用させる形で、これを使っている。
- 言えないこと：行き先の形式の空間の、数体の上の部分空間や、$\Theta_\xi(y)$ がそれについて有理的という定義・補題は、見当たらなかった。目標の空間は不定値の $Y_0$ の上の形式である（`Forms.lean:42`〜`58`）。
- ひねりの指標の値の体は、ひねりごとに変わる。一つの離散付値環に収まるかは分からない。

## 定義と署名の案
読み方：自分の案。**コンパイルしていない。**全文は下のファイルにある。

```lean
/-- 格子の枠：座標で、格子が「全部の座標が O_ι に入るベクトル」になる。 -/
structure Frame (ξ : T) (ι : PrimePadicIso) where
  J : Type
  [fintype : Fintype J]
  coord : L.Space ξ ≃ₗ[ℂ] (J → ℂ)
  mem_lattice_iff (φ : L.Space ξ) : φ ∈ L.lattice ξ ι ↔ ∀ j, ‖ι.iso (coord φ j)‖ ≤ 1

noncomputable def pluckerNorm (F : Frame L ξ ι) {n : ℕ} (w : Fin n → L.Space ξ) : ℝ :=
  ⨆ s : Fin n → F.J, ‖ι.iso (Matrix.of fun i k ↦ F.coord (w i) (s k)).det‖

noncomputable def index (F : Frame L ξ ι) {n : ℕ} (y : Fin n → V) : ℝ :=
  Real.logb (ι.prime : ℕ) (pluckerNorm F (L.lift ξ ∘ y))   -- 一次独立な y にだけ使う

theorem le_of_matrix (F : Frame L ξ ι) {w} {u : Matrix (Fin n) (Fin n) ℂ}
    (hu : ∀ i, ∑ k, u i k • w k ∈ L.lattice ξ ι) : ‖ι.iso u.det‖ * pluckerNorm F w ≤ 1

theorem exists_matrix (F : Frame L ξ ι) {w} (hw : LinearIndependent ℂ w) :
    ∃ u, (∀ i, ∑ k, u i k • w k ∈ L.lattice ξ ι) ∧ ‖ι.iso u.det‖ * pluckerNorm F w = 1
```
- 仮定：格子が枠を持つこと（目標の格子では仮説 2 から）。量は $\Theta_\xi y$ が一次独立の時だけ。
- well-defined：枠によらない（仮説 3）。一次独立でなければ `pluckerNorm = 0` で、不等式 `pluckerNorm ≤ p ^ e` は意味を持つ。量 `index` は使わない。有限生成でない場合は、ここには出ない。
- 定理 A(b) の出口：`pluckerNorm (targetFrame D ϑ ι) (D.Θ ϑ ∘ y) ≤ p ^ (#t * colen_p - n * g_p)`（$p\nmid q_\vartheta$ のすべての $\vartheta$）。いまの定理の系。
- 積公式の補題の仮定：`he`、`he'` を、`pluckerNorm (F ι ι) (L.lift (θ ι) ∘ y) ≤ p ^ e p` と、同じ式の `F ι ι.conj` の版に替える。
- 余長：`indexNorm b N := sSup {‖det m‖ : m • b ⊂ N}`、`colength = -logb p indexNorm`。$M\cap N$ が基底 $A\,b$ を持てば $\|\det A\|$ に等しい。

## 作業の見積もり
読み方：自分の見立て。易しい順。

1. `le_of_matrix` と、定理 A(b) の量の形の系。易しい（数十行）。
2. 目標の側の「整な形式 $\iff$ 整な代表での座標が整」と `targetFrame`。源の側の証明の写し。易しい〜中。
3. `exists_matrix`（実現）。Lib の主張 B の行列の形を $C^{\mathsf T}$ に当てる。添字と転置の型合わせが主。中。
4. 積公式の補題と定理 C・主不等式の仮定の差し替え。証明は `h_local` の一か所。中。$\iota$ と $\bar\iota$ の両方の枠を渡す配線が要る。
5. 余長の量と、述語との行き来の補題。中。規則を量で証明し直すのは、得るものが少ない。
6. $p=N$ の所の加群が有限生成であること。中〜難。使うなら要る。

## 確かでない所
- Lean の案は、どれもコンパイルしていない。`⨆` の有界性、`Frame` の宇宙、`PadicPlace.ιₚ` の書き方などは確かめていない。
- 目標のレベル `levelOf (D.levelPlaces ϑ).placeAt (lastResidueLevel ϑ)` で、添字の有限性（`instIsLevelLevelOf` の `[Finite ι]`）が満たされることは、instance の解決を見ていない。`norm_nsmul_inner_le_one` などが通っているので、満たされていると推測する。
- `freeLevelEquiv` を `LevelForm`（`deriving` で作った型）に当てる時の型合わせは、見ていない。
- $p=N$ の加群（`UpIntegralForm` との共通部分）が有限生成であることは、筋だけ考えた。
- 「有限表示のねじれ加群の部分加群で量が減る」は、一般の主張として確かめていない。行列の証明に頼るのがよい。
- 仮説 7 の「無い」は、「Lean に材料が無く、私には道が見えない」の意味で、不可能の証明ではない。
- 仮説 8 は、grep と定義だけである。
- Mathlib の 3 つの補題は、主張の行だけ見た。型クラスの仮定の細部は見ていない。

残したファイル（コンパイルしていない。冒頭の注釈に、依存する宣言と `sorry` の理由）：
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/index1/ClaimB.lean`
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/index1/IntegralFormFree.lean`
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/index1/IndexQuantity.lean`
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/index1/ColengthQuantity.lean`
