# レベル M の素数が二つ要る理由と、特別な素数の役目

## 1. 結論

- **一番確かな理由は「どの素数 $p$ についても、$p$ と違うレベルの素数が一つある」ことである。**証明は、どの素数 $p$ についても、$p$ の上にない「選んだ素点」を要る。素数が一つ（$M = p_0$）だと、$p = p_0$ のときにこれが無い。
  - ガロアの側：Lean は $i(p)$ を $p_{i(p)} \ne p$ だけで選ぶ。$i(p) = $ `offPrimeLevelIndex D p` $= (\text{if } p_0 = p \text{ then } 1 \text{ else } 0)$。その上の選んだ素点 $w_0$ を、次の三つが使う。
    - ひねりの定理：$w_0$ での馴分岐の惰性の生成元 $g_0$ で、セルマーのデータとスティッケルベルガーの系を作る。そこから $r_p = 4v_p(p_{i(p)}-1)+2^{-p}$ が出る。
    - 主成分の条件：$p_l \ne p$ となる $l$ を `exists_ne p` で取る。その上で原始的なラベルを持つ素点での惰性を使い、大きな像と、位数の大きいスカラーを得る。
  - 保型の側：$g \in \bar{\mathsf G}_i\setminus\{1\}$ の跡が $0$ になること。証明には、もう一方の素数 $p_j$（$j \ne i$）のレベルが要る。$p_j$ のレベルで、類の固定群が自明になるからである（`classAut_eq_bot_of_le_levelOf_chosenPlace j`）。これを二か所が使う。
    - 目標の空間の次元が正であること（`GoodLevelDimension`）。
    - ポアンカレ写像の跡の評価（`trace_besselTranslate_eq_mul_reducedChar`。仮定は $s_j = 1$）。そこから、ほぼ等長が出る。
- **二つは互いに補い合う。**どちらが「$p$ から離れた方」になるかは、$p$ による。だから良い型の冪等元は、両方の素数で要る（良い組の定義：各 $p_i$ の上に、原始的なラベルが一つある）。素数 $p_i$ の冪等元の評価には、もう一方の $p_j$ の固定群が自明であることを使う。
- **D の存在の証明でも、二つが要る（ただし作り方の都合）。**$\pi_M \in \mathcal O_K$ で $\pi_M\bar\pi_M = p_0p_1$ となるものを、類数 $h$ についての鳩の巣論法で作る。窓から取った $h+1$ 個の素数のうち、同じイデアル類の二つを選ぶ（`exists_prime_pair_norm`）。素数一つで作るには、単項な素イデアルの上の素数が要る。それには $K$ のヒルベルト類体でのチェボタレフの定理が要るが、Lean は使っていない。$\pi_N$ は $E \ni i$ の中で二平方和から作るので、一つで済む。
- **ほかの使い方は、ほとんどが $M = p_0p_1$ をまとめて、対称に使うだけである。**素数が一つでも、同じ議論が通りそうである（推測）。$\chi_M$、$q_2$、$s_\infty$ の $\log M$、局所の損の $b\,v_p(M)$、上界の側、テータの尺度などがそうである。
- **二つにすることの費用。**$p_0$ と $p_1$ は大きさが揃っていなければならない（$p_i^2 \ge M/b$。残りの項の評価で使う）。また、ほぼ等長の誤差と、次元の損は、素数ごとの分の二倍になる。

## 2. 二つの素数を使う所の一覧

区分は次の三つ。「対称」は $M = p_0p_1$ として、または $i$ ごとに同じことをするだけ。「区別」は片方を選ぶ、片方ずつ役目を変える、二つの関係を使う。「費用」は二つにしたために要る条件。

| 段 | 宣言（場所） | 使い方 | 区分 |
|---|---|---|---|
| D の欄 | `levelPrime : Fin 2 → ℕ`、`levelPrime_injective`、`levelPrime_modEq_one_q₂_sq`、`levelPrime_mem`、`piMBar_mul_star`（`New/Setting/Data.lean`） | $p_0 \ne p_1$、$p_i \equiv 1 \bmod q_2^2$、$p_i\in[b^{10},b^{11}]$、$\pi_M\bar\pi_M = p_0p_1$ | $p_0 \ne p_1$ だけ区別 |
| D の存在 | `exists_prime_pair_norm`、`exists_indexPair_norm_of_splitPrimes`（`DataExistence/PrimeWindowNorms.lean`） | 類が等しい二つの素数の組 | **区別（二つが本質）** |
| 選んだ素点 | `IsChosen`、`ChosenPlace i`、`piM_mul_star_eq_levelPrime_mul_coprime`、`isChosen_star_iff`、`card_chosenPlace`（`Levels/LevelM/ChosenPlaces.lean`、`ChosenResidueGroupOrders.lean`） | 各 $p_i$ の上で、共役の組の一方だけが選ばれる。$\#=f$。そのために補因子 $p_{1-i}$ が $p_i$ と素であることを使う | 対称（$p_0\ne p_1$ を使う） |
| 選んだ群 | `chosenGL`、`chosenGroupOrder` $=N_{\mathrm{GL}}$、`levelPrime_pow_sub_one_dvd_chosenGroupOrder` | $\prod_{i}\lvert GL_{rt}(\mathbb F_{p_i})\rvert^f$ | 対称 |
| 固定群が自明 | `classAut_eq_bot_of_sq_lt_levelPrime i`、`classAut_eq_bot_of_le_levelOf_chosenPlace i`（`Levels/ChosenLevel.lean`） | $(2\#n)^{2f} < p_i^f$ なら、$p_i$ の上だけのレベルで固定群が自明 | 一つの素数で足りる（`classAut_eq_bot_of_le_chosenLevel` は $i=0$ だけを使う） |
| 目標の空間の次元が正 | `trace_principalRep_spaceW_eq_zero_of_eq_one_at_levelPrime`（`PrincipalLevelTrace.lean`）、`finrank_goodForm_spaceW_pos`（`GoodLevelDimension.lean`） | $g\in\bar{\mathsf G}_i$ の跡を、$p_j$（$j\ne i$）の固定群で消す | **区別（本質）** |
| ポアンカレ写像の跡 | `mem_besselU_of_reduction_eq_one`（$j$ で約して $1$）、`trace_besselTranslate_eq_mul_reducedChar`（$s_j=1$）、`re_sum_coeff_mul_trace_besselTranslate_le`（`AmplitudeBlocks/BesselTrace.lean`） | 同じ形 | **区別（本質）** |
| ほぼ等長 | `hilbertSchmidtNorm_asAlgebraHom_comp_sq_le`（素数一つ）、`hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le`（二つ）、`isNearIsometry_piTensorElem_comp`（`PoincareMap/NearIsometry.lean`） | $e_0=g_0\otimes g_1$、$\lVert(1-pq)A\rVert^2\le\lVert(1-p)A\rVert^2+\lVert(1-q)A\rVert^2$ | 素数ごとに同じ議論。二回足す |
| 残りの項 | `secondMoment_compl_besselS_le i`、`M_div_b_le_levelPrime_sq`、`avoidsScalarCosets_setOf_exists_apply_eq i`（`RemainingTerms/SquareExpansion.lean`） | $\Omega_i=\{s:\exists t\in\bar R_0,\ s_i=t_i\}$。利得 $p_i^{2f}$ と損 $M^f$ を比べる。$p_j\le p_i b$ | **費用（大きさの関係）** |
| 二次モーメント | `sum_hilbertSchmidtNorm_sq_le`（`PoincareMap/SecondMoment.lean`） | $\bar{\mathsf G}$ 全体、$M^f$ | 対称 |
| 良い冪等元 | `goodIdempotentAbove i`、`re_coeff_one_sub_goodIdempotentAbove_le`（$\le b^{-8}/2$）（`BesselPoincare/GoodTypes.lean`） | 素数ごとに同じ評価 | 対称。ただし両方要る理由は区別の行にある |
| 良い組とラベル | `isLiftSetting_descentPair`（`LowerBound/RegularFamily/LiftSettings.lean`）、`primeIndex_spec` | 各 $p_i$ の上に、原始的なラベルが一つある | 両方要る（下の主成分の行のため） |
| 主成分の条件 | `IsRepOfType.isMainSummandLike`（`GoodTwists/LiftRepresentations/RowsAndColumnsFromLabels.lean`） | `exists_ne p` で $p_l\ne p$ を取る | **区別（本質）** |
| $p=p_i$ での馴分岐の型 | `isTameType_atLevelPrime`、`levelPrimeIndex`（`GoodTwists/Denominators/TraceRelations.lean`）、`two_mul_tame_exponent_le_defectBound n`（`CrystallineDefectData.lean`） | $p$ が $p_i$ のどちらかを見分けるだけ | 対称 |
| ひねりの定理 | `exists_mFoldTwist_hasDivisibleSelmerLengthLe`（`Twisting/TwistingTheorem.lean`）、`exists_selmerData_isTorsionLevel`、`exists_stickelbergerSystem_ellVal_ratio_le`（`LValueSystems.lean`） | `offPrimeChosenPlace D p` | **区別（本質）** |
| 円分の生成元 | `exists_cyclotomicGenerator_pow_sub_one_dvd`（`RibetBounds.lean`） | `offPrime` を使う。ただし $p\le(\Delta/2)^2\ll b^{10}\le p_i$ の場合だけ | 区別の形。本質ではない |
| 和 | `sum_regularRatioLogBound_le`（`LocalExponents.lean`） | $v_p(p_{i(p)}-1)\le v_p(p_0-1)+v_p(p_1-1)$ と粗く抑える | 対称 |
| 素点の数 | `card_le_of_subset_placesAboveM` | $\#T\le 4f$ | 対称 |
| 上界（定理 A(b)） | `gaugeLe_restrictedChain_collisionSum`（`RestrictedChainValuation.lean`） | 利得のある素数 $p<x_1$ は分解しない素数なので $p\nmid M$ | 対称（$M$ だけ） |
| 定理 A(a)・テータ | `CharacterLiftNorm`、`PairLiftConjugateNorm`、`AlgebraicPartIntegrality`（`ThetaLift/PairLifts/`） | 尺度 $\bar\pi_M\cdot$`jetScale`、$\lvert\bar\pi_M\rvert^2=M$ | 対称（$\pi_M\in K$ を使う） |
| jet と鋭さ | `jetSize`（$\log(M/\Omega)$）、`isSharpnessLevel`、`not_dvd_q₁_mul_M`（`JetEstimates/Sharpness/AdmissibleData.lean`） | $M$、$\pi_M$ | 対称 |
| $p_N$ の範囲 | `log_N_mem`（$N_-$ が $M$ を含む） | $M$ | 対称 |

## 3. 二つであることが効いている所

### (a) 良いひねり：`offPrimeLevelIndex`（定義・主張・証明を読んだ）

- **定義。**$i(p) = \text{if } p_0 = p \text{ then } 1 \text{ else } 0$。
  - 条件は $p_{i(p)} \ne p$ だけである。$p\nmid p_i-1$ も、付値の大小も見ない。
  - `offPrimeChosenPlace D p` は、`chosenEquiv (i(p)) 1` で選ぶ素点 $w_0$。
  - `offPrimeChosenPlace_spec` の主張：$w_0$ は選んだ素点、$w_0 \in \text{placesAboveM}\setminus\text{placesDividing}(p)$、$\mathrm N w_0 = p_{i(p)}$。
- **$w_0$ の行き先**（`exists_mFoldTwist_hasDivisibleSelmerLengthLe` の証明）。
  - $g_0 =$ $w_0$ での馴分岐の惰性の生成元。これを `exists_selmerData_isTorsionLevel` に渡す。仮定は `hwℓ : w ∈ placesAboveM \ placesDividing p`。$\beta$ の中に $v(\det(\rho g_0 - 1))$ が入る。
  - 同じ $w_0$ を `exists_stickelbergerSystem_ellVal_ratio_le` に渡す（補題 `lem:C-bridge-Lineq`）。仮定は `hℓ : w ∉ placesDividing p`。結論は $v(\iota\varrho)\le 4v(\mathrm Nw_0-1)+c$。
  - これを $\mathrm Nw_0 = p_{i(p)}$ で書き直すと、`inverseRatioValuationBound` $= 4v_p(p_{i(p)}-1)+2^{-p}$ になる。
- **主成分の条件。**`IsRepOfType.isMainSummandLike` の証明の最初の段は次のとおり。
  - `∃ l, level.levelPrime l ≠ p`（`levelPrime_injective.exists_ne p`）。
  - $p_l$ の上で、ラベルが原始的か $X-1$ の素点 $w$ を取る（`primeIndex_spec l`）。
  - $w\notin$ placesDividing $p$ なので、$w$ での惰性が馴分岐の形で使える。$R(s)$ とフロベニウスが行列全体を生成し、$s$ の冪がスカラーで働く。
- **素数が一つだと何が困るか**（推測。Lean で試していない）。
  - $p = p_0$ のとき、$p$ の上にない「選んだ素点」が無い。
  - レベル $p_N$ の素点では代わりにならない：セルマーのデータは「$p\,p_0p_1$ の外で不分岐」である（`exists_selmerData_isTorsionLevel` の docstring）。
  - $p=p_i$ は実際に起こる場合である：$p_i \mid N_{\mathrm{GL}}$（$\lvert GL(\mathbb F_{p_i})\rvert$ は $p_i$ の冪を含む）。定理 C は、すべての素数 $p$ についてひねりを取る（`TheoremC.lean:128`「take a twist for each prime」）。
  - $p\mid p_0-1$ の場合は、困らない。$r_p$ が大きくなるだけである。
- **和 $\sum_p r_p\log p\le 4(\log(p_0-1)+\log(p_1-1))+2$**（`sum_regularRatioLogBound_le`。証明を読んだ）。
  - $v_p(p_{i(p)}-1)\le v_p(p_0-1)+v_p(p_1-1)$ と、二つを足して粗く抑える。
  - そのうえで $\sum_p v_p(a)\log p\le\log a$ を、$a = p_0-1$、$a = p_1-1$ に使う。
  - 二つを区別するのは、$i(p)$ の選び方だけである。和の評価は対称である。

### (b) ほぼ等長と二次モーメント（主張・証明を読んだ。tex の第 3 部の記述とも合う）

- **素数ごとの評価。**
  - $\mathrm{Re}\,(1-g_i)(1)\le\tfrac12b^{-8}$（`re_coeff_one_sub_goodIdempotentAbove_le`）。素数一つぶんの数である。
  - 一つの素数で削る分は $2b^{-4}D_X$。二つで $4b^{-4}D_X$。誤差は $b^{-6}+4b^{-4}$。
  - つまり、二つにすると誤差は増える。誤差の側には、二つにする理由が無い。
- **二つを区別して使う所は、跡の評価である。**
  - `trace_besselTranslate_eq_mul_reducedChar`：$s_j = 1$ なら $\mathrm{Tr}\,r_\psi(s) = D_X\bar\psi_U(s)$。
  - 証明の鍵は `mem_besselU_of_reduction_eq_one` である。$p_j$ の上で約して $1$ になる整な元は、冪単な部分群に入る。その中で `eq_one_of_reduceAt_eq_one … j`（固定群が自明であること）を使う。
  - 定理 `thm:PM-one-prime` では、この形を $\iota_i(t)$、$t\in\bar{\mathsf G}_i$ に使う。もう一方の成分が $1$ だからである。
  - 素数が一つだと、$\bar{\mathsf G}$ の元は「別の素数で $1$」にならない。この計算の道が無い（推測。Lean で試していない）。
- **二次モーメント**（`sum_secondMoment_le`）は、$\bar{\mathsf G}$ 全体の和で、対称である。
- **残りの項**（`secondMoment_compl_besselS_le i`）は、$\Omega_i$ ごとに評価する。
  - 利得は $p_i^{2f}$、損は $\mathcal D_{\mathrm{main}}\le(M/b^6)^{kf}\mathcal D_{\mathrm{id}}$。
  - そのため $M/b\le p_i^2$（`M_div_b_le_levelPrime_sq`。$p_j\le b^{11}\le p_ib$ から）を要る。
  - これは二つにしたための費用で、理由ではない。

### (c) 目標の空間の次元が正（証明を読んだ）

- 構成は次のとおり。
  - $\bar{\mathsf G} = \bar{\mathsf G}_0\times\bar{\mathsf G}_1$。$\mathrm{proj}_i = \rho_i(\text{good}_i)$。二つは可換で、冪等。
  - $\mathrm{Tr}(1-\mathrm{proj}_i) = (1-\text{good}_i)(1)\cdot\dim W$（`h_trace_bad`）。
  - その鍵は `h_trace_ne`：$g\in\bar{\mathsf G}_i$、$g\ne1$ なら $\mathrm{Tr}\,\rho(g)=0$。
  - 証明は $j\ne i$ を取り、`trace_principalRep_spaceW_eq_zero_of_eq_one_at_levelPrime j` を使う。
  - その中で `classAut_eq_bot_of_le_levelOf_chosenPlace i`（$p_i$ の上だけのレベル）を使う。持ち上げは、すべての類を動かす。
  - 最後に $\tfrac12b^{-8}+\tfrac12b^{-8}<1$ から次元が正になる。
- **素数が一つだと、`h_trace_ne` の証明が通らない。**
  - $g\in\bar{\mathsf G}_0$ を持ち上げた $a$ が類を固定するとき、$x^{-1}\gamma x = ak^{-1}$ となる。$\gamma$ は極大コンパクトの中の有限の固定群に入る。
  - その約は $g\ne1$ なので、「約して $1$ なら $\gamma = 1$」が使えない。
  - 例えば、ノルム $1$ の 1 の冪根（スカラー）は、どの類も固定し、自明でない約を持つと思われる（推測）。
  - 跡が $0$ でなくなり、$(1-g)(1)$ の小ささから次元の損を抑える議論が通らない。

### (d) $p$ が $p_0$ か $p_1$ に等しいとき

- **上界（定理 A(b)）。**利得のある素数は、分解しない素数 $p<x_1$ である。$p_i$ は分解するので、$p\nmid M$（`not_dvd_M_mul_N`）。ここで $p=p_i$ の場合は出てこない。
- **下界の局所の損。**$\lambda_p$ は $b\,v_p(M)$ を含む。$p=p_n$ のときは、馴分岐の型の場合になる（`two_mul_tame_exponent_le_defectBound n`、`isTameType_atLevelPrime`）。各 $p_n$ で同じ議論をするので、対称である。
- **「$p$ がレベルを割るとき、もう一方の素数の側で議論する」形は、実際にある。**(a) の `offPrimeLevelIndex` と `isMainSummandLike` の `exists_ne p` である。(b)(c) の「$i$ の跡を、$j$ の側の固定群で消す」も、同じ形である。

### (e) D の条件と存在の証明（主張・証明を読んだ）

- **D の条件。**
  - $p_i$ は素数。
  - $p_i\equiv1\bmod q_2^2$。
  - $p_0\ne p_1$（`levelPrime_injective`）。
  - $p_i\in[b^{10},b^{11}]$。
  - $\pi_M\in\mathcal O_K$ で $\pi_M\bar\pi_M = p_0p_1$。
  - $p_i\ne N$ は D の欄に無い。大きさから従うと思われる（推測）。
  - $(2\#n)^2<p_i$ は欄でなく、大きさの比較（`nat_lt_of_hasLogBound`）から出る。
- **存在の証明**（`exists_prime_pair_norm`）。
  1. 窓 $[10L+2iW,\ 10L+2iW+W]$（$i=0,\dots,h$、$h = h_K$）ごとに、$p\equiv1\bmod q_2^2$ の素数 $p_i$ を一つ取る。仮定 `h_window` は、算術級数の中の素数の存在である。
  2. $p_i\equiv1\bmod q_1d$ なので $\chi_K(p_i)=1$。つまり $p_i = I_iJ_i$ と分解する。
  3. 鳩の巣論法で、$i\ne j$ を $[I_i]=[I_j]$ となるように取る。すると $I_iJ_j$ は単項になる（`firstRepeatedPrimeClass_spec`）。生成元 $\alpha$ は $\alpha\bar\alpha = p_ip_j$ を満たす。
- **「一つの素数では、類数のために $\pi\bar\pi=p$ が取れない」という理由は、この構成の理由として確かである。**ただし、数学的に避けられないかどうかは別である（推測）。$p$ がヒルベルト類体で完全分解すれば、一つで取れる。Lean はチェボタレフを避けて、鳩の巣論法にしている。
- **対比：$\pi_N$ は $E$ の中で作る。**`primeNormElement`：$N = a^2+b^2$（フェルマー）として、$a+b\,i$ を取る。$i$ は $E$ の 1 の 4 乗根である。だから一つの素数で済む。
- **$\pi_M$ が $K$ に要る理由**（推測）。テータの持ち上げの尺度 $\bar\pi_M\cdot$`jetScale`（`NormalizedPairLiftExpansion`、`CharacterLiftNorm`）が、$K$ の整数を要るからと思われる。選んだ素点（$K$ の素イデアルの上の、$E$ の素点）を作るのにも使う。

### (f) $\chi_M$ と $q_2$（定義を読んだ）

- $\chi_M$ は、重さ $0$ で、馴分岐の部分が `chiMLocal`。選んだ素点で位数 $q_2$（位数 $q_2^2$ の指標の $q_2$ 乗）、ほかでは自明。
- $q_2 = (q_0d)^{s+6}$。$q_2^2\mid p_i-1$ がその存在の条件である。
- 分岐した組 $(\nu,z)$ は、「すべての選んだ素点で自明でない」という条件である。
- 二つの素数は、まとめて入るだけである（対称）。

## 4. 特別な素数の役目の表

### 設定で固定する素数

| 素数 | D の欄と条件 | 大きさ | 使う所 | 互いの関係 |
|---|---|---|---|---|
| $p_0,p_1$ | `levelPrime i`。素数、$p_i\equiv1\bmod q_2^2$、$p_0\ne p_1$、$p_i\in[b^{10},b^{11}]$。$\pi_M\in\mathcal O_K$ で $\pi_M\bar\pi_M=p_0p_1$。選んだ素点は $w\mid\bar\pi_M$（各 $p_i$ の上に $f$ 個、$\mathrm Nw=p_i$） | $b^{10}$〜$b^{11}$。$M\in[b^{20},b^{22}]$ | 選んだレベルと固定群が自明であること（$(2\#n)^2<p_i$）、$\bar{\mathsf G}$、良い冪等元 $e_0=g_0\otimes g_1$、次元が正、ほぼ等長、二次モーメント、$\chi_M$、定理 C の $p$ から離れた素点 $w_0$（$r_p$）、主成分の大きな像、$\lambda_p$ の $b\,v_p(M)$、$s_\infty$ の $\log M$、テータの尺度 $\bar\pi_M$ | 互いに違う。大きさは揃う（$p_j\le p_ib$）。互いに、もう一方の固定群の自明さと「$p$ から離れた素点」を与える |
| $p_N$（$N$） | `N`。素数、$N\equiv1\bmod q_2^2$、$\log N\in[\log N_-,\log N_-+\sqrt{\log b}]$、$N_-=\bar\kappa^m(M\,\mathrm{rd}_E/2\pi)^{m-1}b^{-15/2}$。$\pi_N\in\mathcal O_E$ で $\pi_N\bar\pi_N=N$ | ほぼ $b^{22m}$（$M^{m-1}$ の程度） | 源の形式のレベル。分岐した源の形式（$\pi_N$ の上で巡回的な平均が $0$）。$m$ 本の持ち上げの、無限素点での超過を打ち消す。$f/(p_N-1)\le b^{-8}$ | $M$ で範囲が決まる。下界の側の表現は $N$ で不分岐 |
| $d$ | `Parameters`：$d$ は素数、$d\equiv7\bmod8$（`PrimeSevenModEight`）、$d\equiv q_0/2-1\bmod q_0$ | 固定 | $K=\mathbb Q(\sqrt{-d})$ を決める。類数 $h_K$ は鳩の巣論法で効く。チョウラ・セルバーグの定数 | — |
| $q_0$ の素因数 $2,3,5,7$ | $1680\mid q_0$ | 固定 | $E$ が 1 の原始 $5040$ 乗根を持つこと（`HasPrimitiveRoot5040`）。$i\in E$ は $\pi_N$ の二平方和に使う。$q_1=q_0\cdot3l_0\cdot2^s$、$q_2=(q_0d)^{s+6}$ の材料 | — |

### 素数 $p$・埋め込み $\iota$ ごとに後から選ぶもの

| もの | 選び方 | 役目 |
|---|---|---|
| $i(p)$、$w_0$ | $p_{i(p)}\ne p$。$w_0$ は $p_{i(p)}$ の上の選んだ素点 | ひねりの定理の $g_0$、$r_p=4v_p(p_{i(p)}-1)+2^{-p}$ |
| $l$（主成分） | $p_l\ne p$ となる $l$、その上の原始的なラベルの素点 | 大きな像、位数の大きいスカラー |
| 補助の素点の集合 $Q$ | ひねり $\tau$ の導手。$p\,p_0p_1N$ とその共役を避ける。ノルムは素数 | 良いひねり（$\mathrm{ram}_p=2^{-p}$） |
| 印の集合 $\Lambda$ | 例外の素数 $p<x_1$ ごとに、$a$ 素点から一つずつ選ぶ素点 | 上界の割り切れ方 |

## 5. 確かでない所と、読み方

- **§1 結論。**根拠の宣言は、主張と証明を読んだ。定理 C で $p=p_i$ が実際に要るかどうかは、主張が「すべての $p$」であることから判断した。$U$ にどの素数が入るかは追っていない。
- **§2 一覧。**機械の集計（grep で `levelPrime`・`Fin 2`・`offPrime`・`exists_ne p`・`mulSingle`・`s j = 1` を拾った）と、主な宣言の主張・証明の読みを合わせた。拾い漏れがありうる。特に、$M$ だけを使う多くの宣言（下界の比べる作用素など）は、ファイル名を見ただけで、中身は見ていない。
- **§3(a)。**定義・主張・証明を読んだ。「素数一つだと $p=p_0$ で困る」こと、「$N$ の素点では代わりにならない」ことは推測である（後者の根拠は docstring の「$p\,p_0p_1$ の外で不分岐」）。Lean で試していない。
- **§3(b)(c)。**証明を読んだ。「一つの素数だと、跡が $0$ にならない例がある（スカラーの 1 の冪根）」は推測である。
- **§3(d)。**主張を読んだ。上界で $p\nmid M$ となることは、`not_dvd_M_mul_N` を使う箇所を見ただけである。
- **§3(e)。**証明を読んだ。「一つの素数でもチェボタレフなら作れる」「$\pi_M$ が $K$ に要るのはテータの尺度のため」は推測である。$p_i\ne N$ を言う補題は見つからなかった。大きさから従うと思われる。
- **§3(f)。**定義を読んだ。
- **§4 表。**D の欄は定義を読んだ。$p_N$ の役目の行は、tex と docstring から写した。
- **原型（Alpöge）の注釈。**リポジトリの中に、二つの素数の理由を書いた注釈は見つからなかった（grep で "Alpöge" は `Main.lean` だけ）。上の理由は、すべて Lean の証明の構造から読んだものである。
