# 良いひねり（GoodTwists）の構造：出口から下へ

文章はすべて Claude が作成した。人間は全部は理解していない。著者：Naoya Umezaki、Claude。調査はサブエージェント（Opus）による（2026-12-02）。

対象：`grh-snapshot/`（印 snap-20261202-6）の `New/GoodTwists/`（57 ファイル、36,972 行、宣言 1,900）。依存のデータは `study/data/grh-snapshot/decls.*.tsv`（2026-12-02 12:56 の作り直し）。場所の行はソース（`grh-snapshot/src/`）を grep した行。
文字：素数は $p$ と書く（**Lean では素数が `ℓ`**。`Lifting/` だけは局所の素数を `p` と書く）。$\iota : \mathbb{C} \cong \bar{\mathbb{Q}}_p$ は素数との組（`PrimePadicIso`。`FitTwistsExist` では `κ`、`Statement` と下界では `ι`）。$\vartheta$ はひねり、$\theta = (\theta(\iota))_\iota$ はひねりの族、$\theta(\iota)^j$ は `(θ ι).powTwist j`。$\mathfrak{a} = (\nu, z)$ は組（Lean の `p : D.CriticalPair`）。$N_{\mathrm{GL}}$ は `D.chosenGroupOrder`（選んだ素点の剰余体上の $\mathrm{GL}_{rt}$ の位数の積）、$h_1$ は `Nat.card (StdClasses (n := Unit) D.chosenLevel)`（$U(1)$ の類数）。

道具：`study/tools/cluster_deps.py`（まとまりの表 `study/tools/goodtwists-clusters.json`）、`study/tools/data_dependence.py`（入力 `study/tools/data-dependence-goodtwists.json`、出力 `study/data/grh-snapshot/data-dependence-goodtwists.{md,tsv}`、`-logbound.tsv`）、新しく `study/tools/cluster_tiers.py`（data_dependence の tsv をまとまりごとに数える。`python3 -I study/tools/cluster_tiers.py <tsv> <表.json>`）。import の未使用は `study/data/grh-snapshot/import-use-unused.tsv`。

## 結論（25 行以内）

1. 外へ渡すのは `New.exists_isRegularFamily`（`FitTwistsExist.lean:564`）と `Statement.lean` の 8 宣言だけ。使い手は下界だけで、宣言は 8 個（`LongForms` 4、`LiftVolumeHeight` 2、`HeckeRatioHeightBounds` 2、`Moduli`・`ChainDeterminant`・`TwistedValueHeightBound`・`LiftHeights` の系）。
2. 出口の述語 `IsRegularFamily` は、**局所**（$\iota$ ごと：法が $p$ と素、$L$ 値の比の $p$ 進付値 $\le e_p$、射影の分母 $\le d_p$）と**大域**（$\sum_p e_p\log p \le x_1$、$\sum_p d_p \le \mathcal{B}$）を一つに束ねる。大域の部分は族 $\theta$ にも $j$ にもよらない **D だけの事実**で、しかも丸めた数 $x_1$、$\mathcal{B} = fa(\log b)^3/(mk)$ が述語に固定されている。
3. 証明は **4 段**：一つの $\iota$ でひねりを作る局所の定理（`exists_mFoldTwist_hasDenominatorsLe`、`:516`）、大域の和二つ（`sum_twistError_mul_log_le`、`sum_clearingBound_add_padicValNat_le`）、高さへの包み（`HeightLe.of_le`）。局所の定理の下は 7 段で、二本の柱に分かれる。
   - **ひねりの定理**（Mazur–Rubin 型）：主成分のセルマー群と $L$ 値の比を、同時に小さくする反円分的なひねりがある（`exists_anticyclotomic_twist`、一般形）。
   - **リベの方法**（Ribet・Wiles・DKSW 型）：セルマー群が短ければ、持ち上げへの射影の分母を払うヘッケ作用素がある（`denominatorLe_clearingBound`）。
4. 57 ファイルは依存から **11 のまとまり**（G0〜G10）に分かれる。**38 ファイル・25,615 行（宣言 1,486、全体の 78%）は D も P も取らない一般の理論**：
   - セルマー群の降下とひねりの一般形（G2）
   - 整 $p$ 進ホッジのカップ積の評価（G6、`Lifting/`）
   - リベの方法の代数（G7）
   - 補助素点のヘッケ環（G8）
   - 偶の類と Taylor–Wiles 素点（G9）
   
   D を取るのは 19 ファイル・11,357 行だけ。
5. 今の下位フォルダは主題と合っていない。`Selmer/` は一般（G2）と適用（G3）が混ざる。`FirstOrder/` は 4 主題（G7〜G10）が混ざる。`LocalLoss/Basic` は一般と D が混ざる。`FitTwistsExist.lean` は出口と 5 主題の補題が混ざる。
6. 頼まれた「読み合い」4 組は、**宣言の依存では起きていない**（宣言の上では下位フォルダは非巡回）。原因は**使われていない import 4 本**：`GaloisRepresentations/AttachedRepresentations` と `Selmer/ClassSums` が、`Statement` と `FirstOrder/ClearingBound` を読み込んでいる。
7. 配置の案（4 節）：
   - 出口：`Statement`（述語）＋ `RegularFamily`（出口の定理）＋ `TwistAtOnePrime`（局所の定理）＋ `LocalExponents`（$e_p, c_p, d_p$ の定義と、その素数の和）。
   - D を取る中身は三つのサブディレクトリ：`LiftRepresentations/`（主成分）、`Twisting/`（ひねりの定理の適用）、`Denominators/`（射影の分母）。依存は一方向。
   - 一般の理論（G1・G2・G6〜G9 と LocalLoss の一般部分）は、新しい基礎のまとまりへ移す候補。**ただし移し先の新しいフォルダを作るかは要判断**。
8. 整理の候補の上位 5（7 節）：(1) 出口の局所と大域を分け、丸める前の数で渡す。(2) 和と局所の数の丸め（$x_1$、$\mathcal{B}$、$27b\log b$、$x^{30}$、使われない $e^{180}$ の版、$e_p$ が三つの別の上界を一つに束ねること）。(3) 一般の理論の置き場所。(4) 下位フォルダの切り直しと、使われない import。(5) 使い道の名前（`IsRegularFamily`、`HasSmallRatios`、`HasDenominatorsLe`、`denominatorBudget`、`twistError`）と文字（`ℓ`、`p` が組、`κ`/`ι`/`γ` の重複）。

## 読んだ範囲

| 対象 | 読み方 |
|---|---|
| `Statement.lean`、`FitTwistsExist.lean`、`FirstOrder/ClearingBound.lean`、`Auxiliary/PrimeSets.lean`、`Selmer/AuxiliaryTwists.lean` | 全部（主張と証明） |
| `Selmer/TwistingTheorem.lean` | `exists_mFoldTwist_hasDivisibleSelmerLengthLe`（`:369`）と `exists_selmerData_isTorsionLevel`（`:303`）の主張。前者は証明も |
| `Selmer/GeneralTheorem.lean` | `IsSmallTwist`（`:73`）と `exists_anticyclotomic_twist`（`:442`）の主張、証明の冒頭 |
| `FirstOrder/DenominatorBound.lean` | `liftValuationBound`（`:194`）、`exists_operator_ellVal_le_liftValuationBound`（`:1208`）、`exists_operator_det_clearingBound`（`:1295`）、`denominatorLe_clearingBound`（`:1371`）の主張と証明 |
| `GaloisRepresentations/SelmerHypotheses.lean` | `twistError`（`:302`）、`HasDivisibleSelmerLengthLe`（`:364`）、`IsMainSummandLike`（`:445`）、`IsMainSummand`（`:685`）の定義 |
| `GaloisRepresentations/RowsFromEigensystems.lean` | `exists_isMainSummand_descentPair`（`:560`）の主張 |
| `Selmer/LValueSystems.lean` | `exists_stickelbergerSystem_ellVal_ratio_le`（`:444`）の主張 |
| `LocalLoss/Basic.lean` | `crystallineLoss`、`defectBound`（`:135`、`:142`）の定義 |
| `ThetaLift/Descent/FalseLifts.lean:135`、`ThetaLift/HeckeValues/CentralAction.lean:375` | `DenominatorLe` の定義と `norm_inner_starProjection_le` の主張と証明 |
| `Lattice/Heights.lean` | `PrimePadicIso`、`HeightLe`、`HeightLe.of_le` |
| ほかの 50 ファイル | 冒頭の注釈だけ（Relation to the literature を含む） |
| 報告 | `REPORT_A.md` 全部、`SIMPLIFY_A_REPORT.md` の「数学としての定義・主張・証明」「調べ 4」「調べ 1」の前半。`AUDIT_A_REPORT.md` は GoodTwists を扱っていない（PoincareMap など）。`INDEX.md` の GoodTwists の行 |
| 依存 | `depgraph.py` で直接の依存・使い手・閉包。`cluster_deps.py`、`data_dependence.py`、`folder_pair_refs.py` の出力 |

## 1. 出口の主張（Lean の形）

**読み方：主張と証明の本文を読んだ。**

### 1.1 述語（`Statement.lean`、名前空間 `New.Data`）

- `denominatorBudget`（`:36`）：$\mathcal{B} = \mathrm{errorUnit}/(mk)$、$\mathrm{errorUnit} = fa(\log b)^3$。**定義の中身は D の量だけで、GoodTwists に固有ではない**（下界の `LiftHeights` は、主な組一つの誤差の単位として使う）。
- `ClearsProjection ι ϑ j β`（`:47`）。記号：
  - $Z = \mathrm{range}(\texttt{D.goodLift}\ \vartheta\ j)$：$W_j$ からの持ち上げの空間。
  - $\mathrm{pr}_Z$：$Z$ への直交射影。
  
  中身：
  $$\exists \Lambda \in \mathrm{End}(Z):\quad e^{-\dim Z\cdot r\beta} \le |\iota \det\Lambda|,\qquad \forall y \text{（}\iota\text{ で整、偽の持ち上げと直交）}:\ \Lambda(\mathrm{pr}_Z y) \text{ は } \iota \text{ で整}.$$
  局所（一つの $\iota$）。$r$ は `D.r`。
- `HasDenominatorsLe ι ϑ j β`（`:63`）：次の二つの連言。局所。
  - (i) `ClearsProjection ι ϑ j β`。
  - (ii) $j$ の主な組 $\mathfrak{a}$ と試験形式 $\Xi, \Xi'$ ごとに、$|\iota\langle \mathrm{pr}_{\mathbb{C}\varphi}\Xi, \mathrm{pr}_{\mathbb{C}\varphi}\Xi'\rangle| \le e^{\beta}$。ここで $\varphi$ は $\nu\vartheta$ の $U(1)$ からの持ち上げ（`pairLift`）。
- `IsDenominatorBound θ j γ`（`:80`）：
  - `sum_le`：素数の有限集合 $T$ ごとに $\sum_{p\in T}\gamma_p \le \mathcal{B}$（大域）。
  - `hasDenominatorsLe`：$\forall\iota$、`HasDenominatorsLe ι (θ(ι)^j) j γ_{p(ι)}`（局所）。
- `HasSmallRatios θ`（`:92`）：
  - `coprime`：$\gcd(p(\iota), N(Q_{\theta(\iota)})) = 1$（局所）。
  - `height_le`：$1\le j\le m$、分岐した組 $\mathfrak{a}$、$s = \pm1$ ごとに、`HeightLe x₁ (ι ↦ R_𝔞(θ(ι)^j, s)⁻¹)`。ここで
    $$R_{\mathfrak{a}}(\vartheta, s) = \frac{|L^{S\cup Q_\vartheta}(z, (\nu\vartheta^s)^{-1})|}{|L^{S}(z,\nu^{-1})|}$$
    （`CriticalPair.ratio`。$S$ は選んだ素点とその共役）。
  
  `HeightLe` は「乗数 $H\ne0$ と $\alpha$、$h_p\ge0$ があって」の存在（`Heights.lean:46`）で、局所と大域が中で一緒になっている。証明では $H = 1$、$\alpha = 0$、$h_p = e_p\log p/\log p$ で作る（`HeightLe.of_le`、`Heights.lean:130`）。だから中身は「$\forall\iota$：$|\iota R^{-1}| \le e^{e_p\log p}$」と「$\sum_p e_p\log p \le x_1$」の二つ。**一つの数の高さではなく、$\iota$ ごとに違う数 $R(\theta(\iota)^j)$ の局所の評価を、素数について足したもの**。
- `regularDenominatorBound p`（`:102`）：$d_p = (c_p + v_p(h_1))\log p$。ここで $c_p$ は `Selmer.clearingBound D p`（`FirstOrder/ClearingBound.lean:43`）。
- `IsRegularFamily θ`（`:117`）：`HasSmallRatios θ` に、欄 `denominatorBound_spec j : IsDenominatorBound θ j d` を足したもの（$d = $ `regularDenominatorBound`）。

### 1.2 局所の数（出どころの分かる量）

- $e_p$ = `twistError`（`SelmerHypotheses.lean:302`）$= (4f+3)\,r\,v_p(N_{\mathrm{GL}}) + 2^{-p}$。
  - $2^{-p}$ は、一般形の定理に渡す $\varepsilon > 0$。和が収束するように選んだ数（$\sum n2^{-n} = 2$）。
- $c_p$ = `clearingBound` $= \lambda_p + (1+2t)e_p + \eta_p + v_p(N_{\mathrm{GL}})$。中身：
  - $\lambda_p$ = `localDefectBound` $= 4f\cdot\mathrm{defectBound}_p$。
  - $\mathrm{defectBound}_p = 10^6\,(m/k)\,\bigl(b\,v_p(M) + v_p((2b)!\,\Pi^{h^3})\bigr)$。ここで $\Pi = \prod_{b-30h^3<i\le b+30h^3} i$、$h = r^8$（`LocalLoss/Basic.lean:142`）。
  - $\eta_p$ = `denominatorError` $= t\,v_p(\mathrm{oddClassBound}) + 8ft\,v_p(N_{\mathrm{GL}}) + 2v_p(N_{\mathrm{GL}}) + ((4t+1)h^{22} + h)\,v_p(N_{\mathrm{GL}})$。docstring は「crude constants」と書く。
  - `oddClassBound` は `Nat.find`（条件を満たす最小の正の整数。$\le 2^{4(N_{\mathrm{cyc}}+t+3)^{27}}h_E$）。
- どれも $p$ と D だけで決まり、$\iota$、$\theta$、$j$ によらない。

### 1.3 出口の定理

`New.exists_isRegularFamily (D : Data P) : ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ`（`FitTwistsExist.lean:564`）。`MFoldTwist`（`NumberTheory/Fields/LiftWeightsLevelsAndTwists.lean:377`）は、法 $Q$ の各素点で、穏やかな部分の $n$ 乗（$1\le n\le m$）がどれも非自明なひねり。

### 1.4 下界での使われ方（宣言の単位）

| 下界の宣言 | 使う出口 |
|---|---|
| `exists_hasSmallRatios_heightLe_liftDeterminant_div`（`LowerBound/Twist/LongForms.lean:147`） | `exists_isRegularFamily`、`IsRegularFamily`、`denominatorBudget`。**唯一の、出口の定理の使い手** |
| `integral_forms_long_of_signedIndexAtLe`（同 `:221`）、`heightLe_chainDeterminant_one_div`（`:184`）、`HasSmallRatios.heightLe_inv_rpow_mul_prod_turnRatio`（`:114`） | `HasSmallRatios`、`.coprime` |
| `heightLe_liftDeterminant_ratio`（`ComparisonHeights/LiftVolumeHeight.lean:784`） | `IsRegularFamily.denominatorBound_spec`、`HasDenominatorsLe.clearsProjection`、`regularDenominatorBound`（名前だけ。中身は開かない） |
| `IsComparisonOperator.norm_padic_det_liftCompression_le`（同 `:687`）、`heightLe_det_liftCompression_div`（`:765`） | `ClearsProjection` |
| `heightLe_inv_ratio`（`HeckeValues/HeckeRatioHeightBounds.lean:931`） | `HasDenominatorsLe.mainPair`、`IsDenominatorBound.sum_le`・`.hasDenominatorsLe`、`HasSmallRatios.height_le` |
| `heightLe_inv_heckeValueProd_div`（同 `:1175`） | `HasSmallRatios.height_le`、`denominatorBudget` |
| `heightLe_norm_normalizedPairLift_sq`（`HeckeValues/LiftHeights.lean:91`） | `denominatorBudget` だけ |
| `HasSmallRatios.heightLe_inv_rpow_mul_prod`（`Chain/Moduli.lean:327`）、`…_quotientRatio_choose_two`（`ChainDeterminant.lean:407`） | `HasSmallRatios.height_le`、`.coprime` |
| `IsRegularFamily.heightLe_of_eq_zpow_mul`（`TwistRatios/TwistedValueHeightBound.lean:19`） | `.coprime` だけ |

下界は `regularDenominatorBound`・`clearingBound`・`twistError` の**値を一度も開かない**（grep で確かめた。`LiftVolumeHeight.lean:797` と `HeckeRatioHeightBounds.lean:994` に名前が出るだけ）。

## 2. 証明の骨組み

**読み方：第一層と第二層の主張は読んだ。証明の本文を読んだのは、第一層と、第二層の `exists_mFoldTwist_hasDivisibleSelmerLengthLe`、`denominatorLe_clearingBound` まで。第三層は主張と注釈だけ。**

### 2.1 第一層（`exists_isRegularFamily` の証明が直接使うもの）

- **S1** `Selmer.exists_mFoldTwist_hasDenominatorsLe`（`FitTwistsExist.lean:516`）。**局所**。
  - 主張：素数 $p$ と $\iota$ ごとに、$\exists\tau$ ($m$ 重のひねり) で、次の三つ。
    - $p \nmid N(Q_\tau)$。
    - $\forall j, \mathfrak{a}$（分岐）、$s$：$|\iota R_{\mathfrak{a}}(\tau^j,s)^{-1}| \le e^{e_p\log p}$。
    - $\forall j$：`HasDenominatorsLe ι (τ^j) j d_p`。
  - 定数：$e_p$、$d_p$ は 1.2 節の式（出どころの分かる量）。
  - 証明の末尾：`ClearsProjection` には $c_p\log p$ で足りるのに、$d_p = (c_p + v_p(h_1))\log p$ まで弱めて渡す（`:555`）。$v_p(h_1)$ が要るのは (ii) の主な組の方だけ。
- **S2** `sum_twistError_mul_log_le`（`:233`、private）。**大域**。
  - 主張：$\sum_{p\in T} e_p\log p \le (4f+3)\,r\log N_{\mathrm{GL}} + 2 \le x_1$。
  - 最後の $\le x_1$ は `le_of_hasLogBound` で**丸める**。
- **S3** `Selmer.sum_clearingBound_add_padicValNat_le`（`:257`）。**大域**。
  - 主張：$\sum_{p\in T} d_p \le \mathcal{B}$。
  - 丸める前の右辺：
    $$4\cdot10^6\cdot27\,f\tfrac{m}{k}\,b\log b \;+\; a'\log N_{\mathrm{GL}} \;+\; t\,(4(N_{\mathrm{cyc}}+t+3)^{27}\log2 + x^{30}) \;+\; x^{30} \;+\; 2(1+2t),$$
    ここで $a' = (1+2t)(4f+3)r + 8ft + 3 + (4t+1)h^{22} + h$。
  - これを `le_of_hasLogBound` で $\mathcal{B}$ に**丸める**（`:286`）。
- **S4** `HeightLe.of_le`（`Lattice/Heights.lean:130`）：局所の評価と和から高さを作る（$H=1$）。

S1 を $\iota$ ごとに `choose` して族 $\theta$ にし、S2・S4 で `height_le` を、S3 で `sum_le` を埋める。**S2・S3 は $\theta$ によらない。**

### 2.2 第二層（S1 の下）

S1 の証明の筋は次の通り。
1. $W_m$ の良い形式に現れるヘッケ固有系は有限個。
2. それぞれ（と主な組それぞれ）から、ひねる前の主成分のガロア表現を取る。
3. それらの全部に効くひねりを一つ取る。
4. そのひねりの冪について、射影の分母を払う。

| 段 | 宣言 | 主張（要約） | 局所／大域 | 定数 |
|---|---|---|---|---|
| S1a | `finite_setOf_inf_eigenPart_ne_bot`（AutomorphicForm） | $W_m$ の良い形式に現れる固有系は有限個 | — | — |
| S1b | `exists_isMainSummand_descentPair`（`GaloisRepresentations/RowsFromEigensystems.lean:560`） | 固有系 $\mathfrak{h}$ と $j$ ごとに、階数 $r$ の $p$ 進表現 $T$ で `IsMainSummand`。<br>`IsMainSummand`：$T$ は `IsMainSummandLike`（共役自己双対、跳びの条件、$p_0p_1$ の上の惰性、像が大きい）。かつ、ひねり $\vartheta$ の持ち上げの表現 $S$ は跡の上で $\mathrm{tr}\,S = \psi_{\vartheta^{-1}}\mathrm{tr}\,T + \sum_{e<t}\mathrm{cyc}^{-e}$ | 局所（$p$） | — |
| S1c | `mainPairSummandRep(_spec)`（`FitTwistsExist.lean:320, 334`） | 主な組には、自明な表現から作る階数 1 の主成分 | 局所 | — |
| S1d | `exists_mFoldTwist_selmerLengthLe_inv_ratio_le`（`:414`）→ `exists_mFoldTwist_hasDivisibleSelmerLengthLe`（`Selmer/TwistingTheorem.lean:369`） | **ひねりの定理**。有限個の主成分 $R_i$ に対し、$m$ 重のひねり $\tau$ があり、各 $\xi=\tau^j$ で次の三つ：<br>(1) $Q_\xi$ は補助的、分岐の付値の和 $\le e_p$（`IsAuxTwist`）<br>(2) $\psi_{\xi^{-1}}R_i$ の結晶的セルマー群（係数 $\mathrm{Frac}\,O/O$）の長さ $\le e_p$<br>(3) $v_p(\iota R_{\mathfrak{a}}(\xi,s)) \le e_p$ | 局所 | $e_p$ は三つの別の上界を一つにした数。<br>セルマー群は $\beta_T + \varepsilon$、$\beta_T \le (4f+3)rv_p(N_{\mathrm{GL}})$。<br>$L$ 比は $4v_p(q_w-1) + \varepsilon$。<br>分岐は $\varepsilon$ |
| S1e | `denominatorLe_range_goodLift`（`:452`）、`denominatorLe_span_pairLift`（`:484`）→ `denominatorLe_clearingBound`（`FirstOrder/DenominatorBound.lean:1371`） | **射影の分母**。ひねりが補助的で、持ち上げの生成元の主成分のセルマー群が $\le e_p$ なら、`DenominatorLe ι O e₀ Z (c_p log p)` | 局所 | $c_p$ |
| S1f | `DenominatorLe.clearsProjection`（`:55`）、`DenominatorLe.norm_inner_starProjection_le`（`ThetaLift/HeckeValues/CentralAction.lean:375`） | `DenominatorLe`（ThetaLift の述語。$\#r\cdot\beta$）を出口の述語（$D.r\cdot\beta$）に直す。主な組の直線では類数 $h_1$ の $p$ 部分が足される | 局所 | $+v_p(h_1)\log p$ |
| S1g | `coprime_prod_q_of_isAuxiliary`（`Selmer/ClassSums.lean:454`）、`classAut_eq_bot_of_le_chosenLevel` | 補助的な法は $p$ と素。$U(1)$ の選んだレベルの固定群が自明 | 局所 | — |

S2 の下：`sum_padicValNat_mul_log_le`（`:69`。$\sum_{p\in T}v_p(A)\log p \le \log A$）、`sum_half_pow_mul_log_le`（`:82`。$\sum 2^{-p}\log p \le 2$）、`le_of_hasLogBound`。

S3 の下：
- `sum_localDefectBound_mul_log_le_27`（`:193`）。中で `sum_defectBound_mul_log_le`（`:120`）と `log_defectProduct_le`（`:146`）を使う。後者は $b\log M + \log((2b)!(\cdots)) \le 27\,b\log b$ と**丸める**。中で $\log M\le22\log b$、$\log(2b)! \le 4b\log b$、窓の積 $\le b\log b$。
- `log_oddClassBound_le`（`:218`）：$\le 4(N_{\mathrm{cyc}}+t+3)^{27}\log2 + x^{30}$。
- `log_card_stdClasses_le`（`:244`）：$\log h_1 \le x^{30}$。
- `le_of_hasLogBound`。

### 2.3 第三層（S1d・S1e の下。主張と注釈だけ）

**ひねりの定理の下**（`TwistingTheorem.lean:369` の証明）：
- `exists_selmerData_isTorsionLevel`（`:303`、D）：主成分から、セルマー・データ $T_i$ を作る。$\beta_{T_i} \le (4f+3)rv_p(N_{\mathrm{GL}})$。
  - 下に `IsMainSummandLike.eventually_exists_selmerDatum`（`Selmer/MainSummands.lean:316`）。
- `exists_stickelbergerSystem_ellVal_ratio_le`（`Selmer/LValueSystems.lean:444`、D）：分岐した組の $L$ 値の比を、Stickelberger 系（類群の群環の元 $\Theta_Q$ と、ノルム関係）の値として表す。
  - 下に `CriticalPair.criticalTwistMeasure_spec`（`Selmer/ClassSums.lean:433`）。$z\ge2$ では $U(1)$ からの持ち上げのノルム、$z=1$ では $U(2)$ のテータ周期を使う（`New/Exchange` の `Rows.detPeriod` を使う）。
- `exists_anticyclotomic_twist`（`Selmer/GeneralTheorem.lean:442`、**一般。D を取らない**）。主張：
  - 入力：有限個のセルマー・データと Stickelberger 系。
  - 結論：補助的な $Q$ と反円分的な指標 $\psi$ があり、$\psi,\dots,\psi^m$ のどれも、セルマー群の長さ $\le\beta_T+\varepsilon$、系の値の付値 $\le \beta+\varepsilon$、分岐 $\le\varepsilon$（`IsSmallTwist`、`:73`）。
  - 下に次の三つ。
    - 降下 `exists_isTiedPrimes_length_le_with_bound`（`Descent.lean:786`）：Chebotarev の素数を足して、結んだセルマー群を短くする。Greenberg–Wiles の不等式（`TiedSelmerLengths`）と、共役素点での相互律（`Mirror`）を使う。
    - 直線への制限 `exists_twistPolynomials`（`Line.lean:692`）。
    - 1 の冪根 `exists_rootsOfUnity_ellVal_eval_le`（`GeneralTheorem.lean:373`、`RootsOfUnity`）。
  - これは仮定の数（$\beta_T$、$\beta$、$\varepsilon$）から結論の数を出す形で、7.3.1 の手本になる。

**射影の分母の下**（`DenominatorBound` の連なり）：
- `exists_operator_det_clearingBound`（`:1295`）→ `exists_operator_ellVal_le_liftValuationBound`（`:1208`）。
  - 後者は**分岐 `ram` とセルマー群 `sel` を別々の引数に取る**。固有値の付値 $\le \mathrm{sel} + 2t'\mathrm{ram} + r'\lambda_p + \eta_p$（`liftValuationBound`）。
  - 前者が $\mathrm{ram} = \mathrm{sel} = e_p$ を入れて $c_p$ に**まとめる**（`add_denominatorError_le_mul_clearingBound`、`TraceRelations.lean:105`）。
- その下は二本。
  - `exists_linearMap_eq_smul_mem_integralForm` → `exists_ellVal_le_and_diagOp_mem_ellIntegralForm`（`:558`）。Taylor–Wiles 素点の選択 `exists_taylorWilesPlaces_hasRootChain`（`:313`）を含む。
  - その中で次を使う。
    - リベの元 `exists_isCommonRibetElement_ellVal_le`（`:504`）→ `ribet_columns`（`RibetElement.lean:308`、D）→ `exists_isCommonRibetElement_addVal_le`（`RibetLemma.lean:571`、**一般**）。
    - 三角の素点 `exists_isPrimeTriangle`（`TrianglePrimes.lean:674`、一般）。
    - 補助素点のヘッケ環 `exists_diagOp_mem_ellIntegralForm`（`AuxiliaryPrimeTie.lean:645`、一般）。
    - 局所の損失 `eventually_exists_inClass_sum_dualDefect_le`（`TraceRelations.lean:773`）→ `summand_defect_le_at_place`（`LocalLoss/CrystallineDefect.lean:689`、D）→ `normLength_dualDefect_le_of_crystallineSizes`（`CrystallineCocycles.lean:575`、一般）と `hasCupExponent_*`（`Lifting/CupOrthogonalityBounds.lean:384, 410, 537`、一般）。

### 2.4 どの既知の理論の、どの形か（注釈のまま。文献の中身は確かめていない）

| 段 | 理論 | 注釈が挙げる文献 | 注釈が言う「ここで示す形」 |
|---|---|---|---|
| 出口（`FitTwistsExist`） | 射影の分母がセルマー類を与える。ひねりでセルマー階数を下げる | Prasanna 2006（Ribet 1976、Wiles の後）、Klosin 2009、Mazur–Rubin 2010 | $p$ ごとのひねりの分母の和が、高さで払える |
| ひねりの定理（`TwistingTheorem`） | 新しい素点で分岐する $p$ 冪位数のひねりが、セルマー群を殺す／$L$ 値をほとんど割らない | Mazur–Rubin 2018、Kriz–Nordentoft 2023、Hida 2004 | 有限個の主成分と $L$ 比について、一つのひねりの最初の $m$ 冪で**同時に** |
| 降下（`Descent`） | Chebotarev 素数で $\mathrm{mod}\ p^n$ のセルマー群を下げる | Fakhruddin–Khare–Patrikis 2021、Mazur–Rubin 2018、Darmon–Diamond–Taylor 1995 | — |
| 1 の冪根（`RootsOfUnity`） | 多項式がほとんど割れない冪根の点 | Kriz–Nordentoft 2023、Serban 2018、Kurihara 2014 | 次数によらない評価を、有限個の多項式で一つの組の $\zeta-1$ で |
| 類の和（`ClassSums`） | 捩れヘッケ $L$ 値を補間する整な群環の元 | Katz 1978、Bertolini–Darmon 1996、Chida–Hsieh 2018、Tamagawa 1963 | 固定した法の穏やかな反円分的ひねり。法の外の全素数で同時に整 |
| Sah の補題（`SelmerData`） | スカラーで働く元で 0 になる余輪体は交換子で検出される | （既知とだけ） | — |
| 主成分（`RowsFromEigensystems`） | テータ持ち上げの固有形式の表現は「ひねったブロック＋円分指標の列」 | Rallis 1982、Khare–Larsen–Savin 2008、Arias-de-Reyna–Dieulefait–Shin–Wiese 2015 | 不分岐テータ対応から |
| リベの方法（`RibetElement`、`DenominatorBound`） | Fitting イデアル型のリベの方法 | Dasgupta–Kakde–Silliman–Wang 2023、Bellaïche–Chenevier 2009、Urban 2001、Dotto–Thorne 2026、Martin–Wakatsuki 2024 | 任意の階数、合同な成分と結んだ素数。偶の類の位数（Vandiver）は入らない |
| 補助素点のヘッケ環（`AuxiliaryPrimeTie`） | 補助的な穏やかなレベルと、ダイヤモンド作用素での一次の微分 | Wiles 1990、Lecouturier 2019、Dotto–Thorne 2026。鎖の補題に Tadić 1986、Casselman 1980、Clozel–Harris–Taylor 2008 | — |
| 三角の素点（`TrianglePrimes`） | Taylor–Wiles 素点、単数のクンマー体での Frobenius による穏やかな分岐 | Gras–Munnier 1998、Hajir–Maire–Ramakrishna 2022、Taylor–Wiles 1995、DDT (2.19) | 偶の類の評価を使わない三角形の選び方 |
| リベの方法の代数（`RibetMethod`） | Amitsur の公式、Cayley–Hamilton | （注釈に文献なし） | — |
| 局所の損失（`TraceRelations`、`CrystallineDefect`） | 捩れの結晶的類と結晶的類の還元のずれ | Sweeting 2025、Chang–Diamond 2011、T. Liu 2007。Bloch–Kato 1990（`Lib.PadicHodge.BlochKato`） | 全成分・全素点の和を明示的に抑える |
| カップ積（`Lifting/`） | Kisin 加群、Breuil–Kisin 関手、整 Sen 理論 | Iovita–Marmora 2015、Nekovář 2018、Le–Le Hung–Levin–Morra 2023、Čoupek–Gazaki–Marmora 2026、Gao–Liu 2024、Chang–Diamond 2011、Y. Min 2026。Kisin 2006、Bhatt–Morrow–Scholze 2018（`Lib.PadicHodge.Kisin`） | 分岐指数によらない指数。窓と型の大きさだけによる |

**解釈（調査者の読み。数学的に自信は中くらい）**：$p$ ごとに、二つの「合同の少なさ」を作っている。
- 持ち上げの固有形式と偽の持ち上げの合同：射影の分母。リベの方法で、合同はセルマー類を与えるので、セルマー群が短ければ分母は小さい。
- $L$ 値の比が $p$ でほとんど割れないこと。

ひねりの定理は、この両方を一つのひねりで同時に満たす。$e_p$ は $p\nmid N_{\mathrm{GL}}$ なら $2^{-p}$ だけ。つまり、ほとんどの素数で損失はほぼ 0 で、和が収束する。

## 3. 主題の切れ目

**読み方：依存の集計（`cluster_deps.py`、`folder_pair_refs.py`、import の表）と、ファイルの冒頭の注釈。**

### 3.1 まとまり（`study/tools/goodtwists-clusters.json`）

| まとまり | ファイル | 行 | 宣言 | D を取る | 何を示す所か | 出口 |
|---|---|---:|---:|---:|---|---|
| G0 出口 | `Statement`、`FitTwistsExist` | 698 | 38 | 35 | 出口の述語と定理。今は 5 主題の補題も入っている | `exists_isRegularFamily` |
| G1 補助のひねりの条件 | `Auxiliary/PrimeSets`、`Selmer/AuxiliaryTwists` | 67 | 3 | 0 | 補助的な素点の集合（`IsAuxiliary`）、穏やかな生成元の族、補助的なひねり（`IsAuxTwist`） | 定義 |
| G2 セルマー群を短くするひねり（一般形） | `Selmer/` の 12（AuxiliaryPrimes、SelmerData、TiedSelmerLengths、Mirror、Descent、OneSystem、Untied、Line、StickelbergerSystems、StickelbergerLine、RootsOfUnity、GeneralTheorem） | 7,558 | 468 | 0 | CM 体と $p$ 進格子の任意の有限族について、反円分的なひねりでセルマー群と Stickelberger 系の値を同時に小さくする | `exists_anticyclotomic_twist` |
| G3 ひねりの定理の適用 | `Selmer/` の ClassSums、LValueSystems、MainSummands、TwistingTheorem | 1,825 | 69 | 61 | D の主成分をセルマー・データに、分岐した組の $L$ 値を Stickelberger 系にして、G2 を当てる | `exists_mFoldTwist_hasDivisibleSelmerLengthLe` |
| G4 持ち上げのガロア表現 | `GaloisRepresentations/` の 6 | 4,045 | 199 | 184 | 主成分の条件（`IsMainSummandLike`）。固有系から主成分を作る。型の表現と惰性 | `exists_isMainSummand_descentPair` |
| G5 $p$ の上の局所の損失 | `LocalLoss/` の 4 | 2,354 | 112 | 36 | 結晶的条件からのずれ（双対の欠陥）。`Basic` の 41 宣言のうち 26 は一般（リベの余輪体、結晶的関係） | `summand_defect_le_at_place`、`normLength_dualDefect_le_of_crystallineSizes` |
| G6 カップ積の直交（整 $p$ 進ホッジ） | `Lifting/` の 11 | 9,284 | 479 | 0 | Kummer の座標と Kisin 加群で、結晶的余輪体のカップ積を $p$ の冪で消す指数の評価 | `hasCupExponent_any_pattern`、`_sparse_thick`、`hasCupExponent_of_isTameType`、`dualDefect_eq_zero_and_dualDefect_le` |
| G7 リベの方法（代数） | `FirstOrder/` の FittingBlock、RibetMatrices、RibetMethod、RibetLemma | 3,074 | 147 | 0 | 離散付値環上の表現の族について、Fitting イデアルと Amitsur の公式から、全ての $\det(1-u(g))$ を殺す共通のリベの元 | `exists_isCommonRibetElement_addVal_le` |
| G8 補助素点のヘッケ環と一次の変形 | `FirstOrder/` の OnePrime、TiedTraces、AuxiliaryPrimeTie | 2,486 | 129 | 0 | 補助的なレベルの形式の上で、ノルムの一次の変形 $\prod(\mathrm{Nm}_j+\alpha_j\partial_j)$ が結んだ関係を殺す。名前空間は `New.Patching` | `exists_diagOp_mem_ellIntegralForm` |
| G9 偶の類と三角の素点 | `FirstOrder/` の EvenClasses、KummerMaps、TrianglePrimes、TateTwistCocycles | 2,194 | 132 | 0 | Tate ひねりの偶の類を、三角形に並べた Taylor–Wiles 素点で切る | `exists_isPrimeTriangle`、`hasTriangleCost_tateTwist` |
| G10 射影の分母の評価 | `FirstOrder/` の RibetElement、TraceRelations、HeckeStrings、DenominatorBound、ClearingBound | 3,387 | 124 | 98 | G7〜G9 と G5 を D の主成分に当てて、持ち上げへの射影の分母を払う | `denominatorLe_clearingBound` |

### 3.2 依存（直接の辺の数。$A\to B$ は「$A$ が $B$ を使う」）

- G0 → G4（57）、G10（32）、G5（8）、G1（6）、G3（3）。
- G3 → G4（182）、G2（103）、G5（23）、G1（17）。
- G10 → G4（381）、G5（99）、G1（31）、G7（29）、G9（27）、G8（3）、G6（2）、G2（1）。
- G4 → G5（45）、G1（6）、G6（1）。
- G5 → G6（26）。G7 → G5（10）。G9 → G5（6）、G1（6）、G7（1）。G8 → G7（4）。G2 → G1（13）。
- 葉：G1、G6。**G3 と G10 は互いに使わない**（二本の柱）。
- G7・G9 → G5 は、`LocalLoss/Basic` の一般部分（`ribetCocycles`、`SummandCoordIndex`、`summandRep`、`tateTwist_smul`）を通る。
- G10 → G2 の 1 本は `idOrConjInv_mem_inertiaAbove`（`Selmer/AuxiliaryPrimes.lean:611`）。

まとめると、G0 が二本の柱 G3（ひねり）と G10（分母）を束ねる。両方とも G4（主成分）の上に立ち、G4 は G5 → G6（局所の損失）の上に立つ。一般の理論 G2・G6〜G9 は、どれも D を取らない葉の側にある。

### 3.3 今の下位フォルダとの比べ

| 今のフォルダ | 依存から見た中身 |
|---|---|
| `Selmer/`（16） | 一般の G2（12）と、適用の G3（4）と、G1 の `AuxiliaryTwists`。G2 は D を取らず、G3 は G4 の上に立つ。一つのフォルダが、層の両側にある |
| `FirstOrder/`（16） | G7・G8・G9（一般、10 ファイル）と G10（D、5）。名前の「一次」は G8 の「ノルムの一次の変形」だけのこと |
| `LocalLoss/`（4） | `Basic` が一般（リベの余輪体、結晶的関係、成分の添字）と D（`IsMainSummandWeights`、`defectBound`、b の素点の符号）の混ざり。`CrystallineCocycles`・`TateDualBound` は一般、`CrystallineDefect` は D |
| `GaloisRepresentations/`（6） | G4 と一致。ただし `SelmerHypotheses` に `twistError`（局所の数）と `typeProjection`（形式の冪等元）も入る |
| `Lifting/`（11） | G6 と一致。名前空間 `New.Lift`、素数の文字は `p`。D も New も使わない |
| （直下）`FitTwistsExist` | 出口のほかに、ガロア表現（`isRepOfType_one`、`mainPairSummandRep`）、ひねり（`exists_mFoldTwist_selmerLengthLe_inv_ratio_le`）、分母（`denominatorLe_range_goodLift`、`denominatorLe_span_pairLift`、`range_goodLift_le_span_hasLiftHeckePolynomial`）、一般の素数の和、D の大域の和が同居する |
| `Auxiliary/PrimeSets`（1 宣言） | `IsAuxiliary` 一つだけ |

### 3.4 下位フォルダの「読み合い」の原因

**宣言の依存では、四組とも一方向**だった（`folder_pair_refs.py`）。
- FirstOrder → GaloisRepresentations：379 本。逆は 0。
- FirstOrder → Selmer：31 本。逆は 0。的は `IsTameGeneratorFamily`、`IsAuxTwist`、`idOrConjInv_mem_inertiaAbove`。
- (直下) → GaloisRepresentations・Selmer：あり。逆は 0。

読み合いは **import の上だけ**で、次の 5 本の import が原因。

| import | 宣言で使うか |
|---|---|
| `GaloisRepresentations/AttachedRepresentations` → `Statement` | 使わない（`import-use-unused.tsv`） |
| `GaloisRepresentations/AttachedRepresentations` → `FirstOrder/ClearingBound` | 使わない |
| `Selmer/ClassSums` → `Statement` | 使わない |
| `Selmer/ClassSums` → `FirstOrder/ClearingBound` | 使わない |
| `FirstOrder/ClearingBound` → `GaloisRepresentations/SelmerHypotheses` | 使う（`twistError`、`instCMFieldWithRoot5040E`） |

使わない 4 本を消せば、import の上でも読み合いは消える見込み。ただし、記法・instance・simp の集合だけを使う import は、このデータでは見えない（ビルドで確かめていない）。

もう一つの絡み：`Statement` が `FirstOrder/ClearingBound` を読む。$c_p$ が要るからで、ClearingBound は SelmerHypotheses と `LocalLoss/Basic` を読む。だから出口のファイルが、中身の深い所に import で依存している。

## 4. ゴールのファイルとサブディレクトリの案

**読み方：3 節の依存の数と、1・2 節の主張から作った案。Lean で試していない。**

### 4.1 形

```
New/GoodTwists/
  Statement.lean          出口の述語（定義だけ）
  RegularFamily.lean      出口の定理 exists_isRegularFamily（局所の定理を集め、大域の和を足す）
  TwistAtOnePrime.lean    一つの ι での定理（今の exists_mFoldTwist_hasDenominatorsLe）
  LocalExponents.lean     p ごとの数 e_p、c_p、d_p の定義と、その素数の和（大域）
  LiftRepresentations/    持ち上げのガロア表現と主成分（今の GaloisRepresentations ＋ LocalLoss の D 部分）
  Twisting/               ひねりの定理の適用（今の G3）
  Denominators/           射影の分母（今の G10）
```

依存は一方向。
- `RegularFamily` → `TwistAtOnePrime`、`LocalExponents`、`Statement`。
- `TwistAtOnePrime` → `Twisting`、`Denominators`。
- `Twisting`、`Denominators` → `LiftRepresentations` → `LocalExponents`？ ここは確かでない：`twistError` を LiftRepresentations が使うかによる。今は `SelmerHypotheses` に定義があり、G4 の中では使っていない見込み。
- `Twisting` と `Denominators` は互いに読まない（今も 0 本）。

一般の理論は、GoodTwists の外の基礎のまとまりへ移す（4.3）。

### 4.2 今の場所 → 案の場所

| 今の場所 | 案の場所 | 根拠 |
|---|---|---|
| `Statement.lean` の述語 | `Statement.lean`（そのまま。import は `LocalExponents` と Lattice・NumberTheory・ThetaLift だけにする） | 出口 |
| `Statement.lean:36` `denominatorBudget` | `New/Setting`（`errorUnit` の隣）か `NumberTheory/Size` | D の量。下界も「誤差の単位」として使う |
| `Statement.lean:102,108` `regularDenominatorBound(_eq_add)` | `LocalExponents.lean` | $d_p$ の定義 |
| `FitTwistsExist.lean:564` `exists_isRegularFamily` | `RegularFamily.lean` | 出口の定理 |
| `FitTwistsExist.lean:516` `exists_mFoldTwist_hasDenominatorsLe`、`:55` `DenominatorLe.clearsProjection` | `TwistAtOnePrime.lean` | 局所の定理。二本の柱を合わせる所 |
| `FitTwistsExist.lean:101–286`（`prod_Ioc_natB_le_pow`、`sum_defectBound_mul_log_le`、`log_defectProduct_le`、`sum_localDefectBound_mul_log_le(_27)`、`log_oddClassBound_le`、`sum_twistError_mul_log_le`、`log_card_stdClasses_le`、`sum_clearingBound_add_padicValNat_le`） | `LocalExponents.lean`（大域の和の節） | D の数の素数の和。$\theta$ によらない |
| `FitTwistsExist.lean:69,82,90`（`sum_padicValNat_mul_log_le`、`sum_half_pow_mul_log_le`、`sum_mul_log_le_of_weighted_add`） | `New/NumberTheory`（素数の和の初等評価） | D を取らない（ア）。$\sum v_p(A)\log p\le\log A$ は一般 |
| `FitTwistsExist.lean:296–350`（`isRepOfType_one`、`mainPairSummandRep(_spec)`） | `LiftRepresentations/`（今の `RowsFromEigensystems` の隣） | 主な組の主成分 |
| `FitTwistsExist.lean:414` `exists_mFoldTwist_selmerLengthLe_inv_ratio_le` | `Twisting/`（`TwistingTheorem` の系） | ひねりの定理の二族版 |
| `FitTwistsExist.lean:363,452,484`（`range_goodLift_le_span_hasLiftHeckePolynomial`、`denominatorLe_range_goodLift`、`denominatorLe_span_pairLift`） | `Denominators/` | 分母の評価を二つの空間に当てる所。前者は ThetaLift/GoodLifts の事実に近い（確かでない） |
| `FirstOrder/ClearingBound.lean`（`oddClassBound`、`localDefectBound`、`denominatorError`、`clearingBound`）、`SelmerHypotheses.lean:302` `twistError`、`LocalLoss/Basic.lean:135,142` `crystallineLoss`、`defectBound` | `LocalExponents.lean`（定義の節） | $e_p, c_p, d_p$ を一か所に。冒頭に言葉と文字の表を置ける |
| `GaloisRepresentations/` の 6 | `LiftRepresentations/` | G4。名前は「持ち上げの表現の主成分」の意 |
| `LocalLoss/Basic` の D 部分（`IsMainSummandWeights`、`mainSummandFitsWeight`、`placeClass_eq_cmSign_mul_pow`、b の素点の 2 補題など、`:94–330` のおよそ 15 宣言） | `LiftRepresentations/`（跳びの条件）と `LiftRepresentations/LocalLoss.lean` | G4 が 45 本使う。D を取る |
| `LocalLoss/CrystallineDefect` | `LiftRepresentations/LocalLoss.lean` か `Denominators/LocalLoss.lean` | D の大きさの条件を確かめる所（`crystallineSizes_data`）。使い手は G10（`TraceRelations`）だけ |
| `Selmer/` の ClassSums、LValueSystems、MainSummands、TwistingTheorem | `Twisting/` | G3 |
| `FirstOrder/` の RibetElement、TraceRelations、HeckeStrings、DenominatorBound | `Denominators/` | G10 |
| `FirstOrder/DenominatorBound` の一般の 8 宣言（`integralDetOneSub` など、`:405–474`）、`exp_le_norm_det_smul_of_ellVal_le`（`:1270`） | 基礎へ（4.3） | D を取らない |

`DenominatorBound.lean`（1,383 行）は、Taylor–Wiles 素点の選択（`:295–400`）、リベの元（`:504`）、作用素（`:1062–1383`）の三つに分けられる（推測。中の依存は数えていない）。

### 4.3 一般の理論の置き場所（案。要判断）

D も P も取らず、New のどのフォルダも使わない（Lib だけを使う）。

| まとまり | 中身 | 移し先の候補 | 確かさ |
|---|---|---|---|
| G1 `IsAuxiliary`、`IsTameGeneratorFamily`、`IsAuxTwist` | CM 体の素点の集合と、ガロア指標の条件 | G2 と同じ所（補助素点）。`IsAuxiliary` だけなら `NumberTheory/Fields` | 中 |
| G2 セルマー群の一般のひねり | 降下・相互律・Stickelberger 系・1 の冪根 | 新しい第一層 `New/GaloisCohomology/Twisting`（仮名） | 低（新フォルダを作るかの判断） |
| G9 偶の類と三角の素点 | Tate ひねりの余輪体、クンマー写像、Taylor–Wiles 素点 | 同 `New/GaloisCohomology/EvenClasses`（仮名） | 低 |
| G7 リベの方法の代数 ＋ `LocalLoss/Basic` の `ribetCocycles*`（`:373–436`） | 離散付値環上の Fitting イデアルとリベの元 | 同 `New/GaloisCohomology/RibetMethod`（仮名） | 低 |
| G8 補助素点のヘッケ環 | Lib の `Patching.BaseLevel` の上の作用素。名前空間 `New.Patching` | `New/AutomorphicForm`（補助レベル）か、G7 と同じ所 | 低 |
| G6 `Lifting/` ＋ `LocalLoss/` の CrystallineCocycles、TateDualBound、`Basic` の結晶的関係・成分（`:470–664`） | 整 $p$ 進ホッジ（Kummer 座標、Kisin 加群、カップ積） | 新しい第一層 `New/PadicHodge`（仮名） | 低 |

方針 3 は「Lib へは移さない」。New の今の基礎のフォルダ（Setting、NumberTheory、Lattice、AutomorphicForm、ThetaLift）には、ガロアコホモロジーと $p$ 進ホッジの居場所が無い。だから移すなら、新しい第一層のフォルダが要る。中身の名前空間（`New.Lift`、`New.Patching`、`New.Period`）は Lib の `PadicHodge`・`GaloisRep.Patching` と同じで、性格は Lib の続き。**新しいフォルダを作るか、GoodTwists の中に「一般」のサブディレクトリとして残すかは、利用者の判断**（1,486 宣言・25,615 行の移動になる）。

### 4.4 出口の述語の形の案（7.2・7.3.1 に沿う）

局所と大域を分けて、丸める前の数で渡す。

- **局所の定理**（`TwistAtOnePrime`）：今の S1 の形のまま。$e_p$、$c_p$、$d_p$ を名指しする。
- **大域の補題**（`LocalExponents`）：
  - $\sum_{p\in T} e_p\log p \le E_{\mathrm{tw}}$。ここで $E_{\mathrm{tw}} := (4f+3)r\log N_{\mathrm{GL}} + 2$。
  - $\sum_{p\in T} d_p \le E_{\mathrm{den}}$。$E_{\mathrm{den}}$ は 2.1 節 S3 の丸める前の和。
  - $E_{\mathrm{tw}} \le x_1$ と $E_{\mathrm{den}} \le \mathcal{B}$ は、丸めた系として別の宣言にする。
- **出口の述語**：`IsRegularFamily θ e d` のように、数の族を引数に取る。中身は局所の欄だけにし、和の条件は別の仮定にする。下界はもともと和を別に使っている（`IsDenominatorBound.sum_le`）。
  - `SIMPLIFY_A_REPORT.md` の「分母予算を構造の欄で独立させる案」と同じ向き。担当は「`sum_le` は $j$ にも $\theta$ にもよらない」と書いている。

確かでない所：
- 下界が `HeightLe x₁ …` の形を積で使っているので、`height_le` を `HeightLe E_tw …` にすると、下界の丸め（`HasSmallRatios.heightLe_inv_rpow_mul_prod` の $\#s\cdot t\cdot x_1$ など）を直す必要がある。
- `ClearsProjection` の $D.r$ と `DenominatorLe` の $\#r$ の違いを、どちらに揃えるか。

## 5. 外への出入口と、移すべきもの

**読み方：依存の集計。**

### 5.1 (a) GoodTwists が使う外の New の宣言

| まとまり | 外の New（宣言の数） | よく使うもの |
|---|---|---|
| G0 | Setting 68、NumberTheory 40、ThetaLift 37、AutomorphicForm 13、YoungDiagram 11、Lattice 5 | `Data.Twist`、`MFoldTwist`、`LiftIndex`、`CriticalPair`、`DescentPair.*`、`Data.GoodForm`、`PrimePadicIso`、`HeightLe`、`HeightLe.of_le` |
| G3 | NumberTheory 44、Setting 40、ThetaLift 12、**Exchange 6**、AutomorphicForm 6、JetEstimates 2 | Exchange：`Rows.detPeriod`、`detPeriod_insert`、`detPeriod_eq_stdClassSum_sum`、`detKernel`、`detKernel_stdEmbFin_mul`、`exists_mul_stdClassSum_modKernelStdSpace_eq_one`（`ClassSums` の $z=1$、行列式の周期の測度）。JetEstimates：`Rows.modKernelScale_spec`、`CriticalPair.isIntegralMeasure_integralAlgebraicPart` |
| G4 | Setting 82、NumberTheory 56、ThetaLift 43、YoungDiagram 27、AutomorphicForm 18 | `DescentPair` とその欄、`Data.levelPlaces`、`IsPrimitivePolynomial` |
| G5 | Setting 100、NumberTheory 5 | `Data.t`、尺度の条件 |
| G10 | Setting 48、ThetaLift 28、NumberTheory 11、AutomorphicForm 1 | `DescentPair.*`、`Data.chosenGroupOrder`、`card_classAut_dvd_chosenGroupOrder` |
| G1、G2、G6〜G9 | なし（Lib だけ） | — |

ThetaFunction は 0。Lattice は G0 の 5 だけ。

逆向きの注意：GoodTwists の述語なのに ThetaLift にあるものがある（名前空間は `New.Selmer`）。
- `Selmer.DenominatorLe`（`ThetaLift/Descent/FalseLifts.lean:135`）。使い手は GoodTwists の 2 ファイルと `CentralAction`。
- `DenominatorLe.norm_inner_starProjection_le`（`ThetaLift/HeckeValues/CentralAction.lean:375`）。使い手は `FitTwistsExist` だけ。

ThetaLift の方が基礎なので、置き場所としては問題ない。ただ、`Statement` の `ClearsProjection` とほぼ同じ述語が二つある（7.4）。

### 5.2 (b) GoodTwists の中で、主題が固有でないもの

- 4.3 節の一般の理論（38 ファイル）。
- `denominatorBudget` → Setting（4.2）。
- `sum_padicValNat_mul_log_le`、`sum_half_pow_mul_log_le`、`sum_mul_log_le_of_weighted_add`（`FitTwistsExist.lean:69,82,90`）→ NumberTheory。
- `DenominatorBound` の一般の 8 宣言、`SelmerHypotheses` の `norm_natCast_le_norm_sub_of_pow_eq_one`（`:116`）・`levelInertiaExponent`（`:437`）、`CrystallineDefect` の一般の 5 宣言（`:104–395`）→ 一般の理論の置き場所へ。
- `range_goodLift_le_span_hasLiftHeckePolynomial`（`FitTwistsExist.lean:363`）：持ち上げの空間が固有形式の持ち上げで張られる、という ThetaLift の事実に近い。ただ、`IsLiftSetting`・`typeProjection`（`SelmerHypotheses`）を使うので、それらと一緒でないと動かせない。確かでない。

### 5.3 (c) 下界や交換にあるが、GoodTwists に置くのがよいもの

- `IsRegularFamily.heightLe_of_eq_zpow_mul`（`LowerBound/TwistRatios/TwistedValueHeightBound.lean:19`、ファイル 40 行）：使うのは `HasSmallRatios.coprime` だけ。「法の冪を掛けても $\iota$ での絶対値は変わらない」。出口の述語の系として `Statement` の隣へ。あるいは `HeightLe` の一般の補題（`Lattice/Heights`）にして、仮定を「$p\nmid N$」にする。
- `HasSmallRatios.heightLe_inv_rpow_mul_prod`（`LowerBound/Chain/Moduli.lean:327`）：出口の述語の直接の系。分岐した比の積の高さ $\le \#s\cdot t\cdot x_1$。
  - `IsRamifiedRatio`（`:318`）、`lRatioProd`（`:128`）と一緒に動く。
  - ただし `lRatioProd`・`quotientRatio` は $L$ 値の比の積の定義で、`NumberTheory/LValues/TwistRatio`（`CriticalPair.ratio` の置き場所）の方が合う見込み。
  - $p.z \le t$ で $t\cdot x_1$ に丸めている。
- 交換（`New/Exchange`）から GoodTwists へ移すべきものは見当たらなかった。GoodTwists は Exchange の 6 宣言を使うだけで、Exchange は GoodTwists を使わない。

### 5.4 (d) 使われていない宣言

依存のデータで使い手が無いもの。自動生成（`ctorIdx`、`match_1.splitter`）は除いた。属性（`simp`・`grind`）や記法だけで使われる宣言は、このデータでは「使い手なし」に見える。

| ファイル | 宣言 |
|---|---|
| `FitTwistsExist.lean:209` | `Selmer.sum_localDefectBound_mul_log_le`（$27 \to e^{180}$ に丸めた版。**使われているのは private の `_27` の版だけ**） |
| `FirstOrder/FittingBlock.lean:409` | `exists_relations_det_eq_pow_mul_det`（57 行） |
| `FirstOrder/KummerMaps.lean:107` | `toGalPlus_conjGal` |
| `FirstOrder/RibetMethod.lean:42` | `blockFlattenAlgEquiv_symm_apply` |
| `GaloisRepresentations/BaseLevelOfLabel.lean:336, 302` | `normalisedJumps_eq_range_add_map`。それだけが使う `normalisedJumps_eq_map_hcParameter` |
| `GaloisRepresentations/SelmerHypotheses.lean:490, 500, 323` | `IsMainSummandLike.eventually_eq_bot_or_eq_top`、`IsMainSummandLike.eventually_lattice_unique`、`IsTwistedLattice.scalar_eq` |
| `LocalLoss/CrystallineDefect.lean:426–439` | `IsSummandClass` の欄の写し 5 個（`tame_or_crystalline`、`jump_spec`、`hasJumps_none`、`hasJumps_some`、`finrank_none`） |
| `Lifting/CutExponentBounds.lean:99–114` | `Letter.IsLongGap` の欄 5 個 |
| `Lifting/ExponentLattices.lean:177, 1077, 544, 555, 570` | `IsDepthStep.frobE_dvd_smul_sub`、`depthStepOperator_apply`。使われない宣言だけが使う 3 個 |
| `Lifting/HodgeExpansion.lean:398` | `prod_frobEUnit_zpow_smul_mem_kisinLoc_and_withOrders_iff` |
| `Lifting/SidePoints.lean:206` | `PairingSide.stepBack_zero` |
| `Selmer/SelmerData.lean:325, 329, 130, 563, 278` | `IsNewAuxiliaryPrime.prime_norm`・`.star_notMem`、`SelmerDatum.apply_mul_of_mem_Z`、`SelmerDatum.cocycle_eq_zero_of_sahGroup`、`evalConjPair_apply` |
| `Selmer/StickelbergerSystems.lean:232, 205` | `StickelbergerSystem.unramified`、`eulerFactor_nil` |
| `Selmer/Mirror.lean:71`、`Selmer/OneSystem.lean:200` | `characterModule_add_apply`、`relationMatrix_apply` |

計 31（宣言の本体のあるもの）。主定理 `star_inequality` の閉包に入る GoodTwists の宣言は 1,851 / 1,900。`SIMPLIFY_A_REPORT.md` の「調べ 4」の閉包外 25 宣言とほぼ重なる。担当は `evaluationRootCutoff_spec` も閉包外に挙げているが、今のデータでは使い手がある。

## 6. D への依存

**読み方：`data_dependence.py`（`--spec study/tools/data-dependence-goodtwists.json`、根なし＝フォルダの全部）の機械の集計と、`cluster_tiers.py` の集計。段の分け方は `findings-data-dependence.md` の 1 節と同じ。**

### 6.1 数

- 宣言 1,900（定理 1,420）。証明の段：ア 1,486、ウ 294、エ 23、オ 97。イは 0。
- **D も P も取らない宣言が 1,486（78%）**。モジュールで見ると、38 / 57 ファイルが D を一つも取らない。
- まとまりごとの「D を取る / 全部」：
  - G0 35/38、G3 61/69、G4 184/199、G5 36/112、G10 98/124。
  - G1・G2・G6・G7・G8・G9 は 0。
- 主張の段 → 証明の段（定理）：主張がウで証明がエ・オのものが 85（ウ→エ 20、ウ→オ 65）。上界（主張ウ→証明オ 109）と同じ傾向。

### 6.2 主な宣言の段（主張／直接／証明）

| 宣言 | 段 |
|---|---|
| `exists_isRegularFamily` | ウ／ウ／オ |
| `exists_mFoldTwist_hasDenominatorsLe` | ウ／オ／オ |
| `sum_clearingBound_add_padicValNat_le` | ウ／エ／オ |
| `sum_twistError_mul_log_le` | エ／エ／オ |
| `exists_mFoldTwist_hasDivisibleSelmerLengthLe` | ウ／オ／オ |
| `exists_anticyclotomic_twist` | **ア／ア／ア** |
| `denominatorLe_clearingBound`、`exists_operator_ellVal_le_liftValuationBound` | ウ／ウ／オ |
| `exists_isCommonRibetElement_addVal_le` | **ア／ア／ア** |
| `exists_taylorWilesPlaces_hasRootChain` | ウ／エ／エ |
| `summand_defect_le_at_place` | オ／オ／オ |
| 出口の述語（`IsRegularFamily`、`HasSmallRatios`、`HasDenominatorsLe`） | ウ／ウ／ウ |

- オの条件の門の上位は、レベル M の事実：`instFactPrimeLevelPrime`（9）、`q_eq_levelPrime`（6）、`IsChosen.mem_placesAboveM`（5）、`places_twistModulus`（4）、`card_classAut_dvd_chosenGroupOrder`（4）。
- b の素点（`sparse`、`placeClass_of_mem_bPlaces`）は `LocalLoss/Basic` の 2 補題だけが直接使う（閉包 16〜17 定理）。
- レベル N はほぼ使わない（閉包 3 定理）。

### 6.3 「一般の定理＋ D から仮定を確かめる補題」の形

この形は、もうかなりできている。D を取る 19 ファイルは、ほぼ「確かめる」層である。

| 一般の定理（ア） | D から仮定を確かめる所 |
|---|---|
| `exists_anticyclotomic_twist`（G2） | `exists_selmerData_isTorsionLevel`、`exists_stickelbergerSystem_ellVal_ratio_le` → `exists_mFoldTwist_hasDivisibleSelmerLengthLe`（G3） |
| `exists_isCommonRibetElement_addVal_le`（G7） | `ribet_columns`（G10） |
| `normLength_dualDefect_le_of_crystallineSizes`、`hasCupExponent_*`（G5・G6） | `crystallineSizes_data`、`summand_defect_le_at_place`（`CrystallineDefect`） |
| `exists_isPrimeTriangle`（G9） | `exists_taylorWilesPlaces_hasRootChain`（G10） |
| `sum_padicValNat_mul_log_le`（ア） | `sum_clearingBound_add_padicValNat_le` |

まだ分けられそうな所：
- `exists_operator_ellVal_le_liftValuationBound`。分岐 `ram` とセルマー群 `sel` を引数に取る、よい形。主張は D を取るが、D の役目は空間の列と $\lambda_p$、$\eta_p$ だけ。一般の版にできるかは、読んでいない。
- `LocalLoss/Basic` の分割（4.2）。
- `SelmerHypotheses` の、D によらない定義（`IsConjSelfDual` など）。主張に `D.E` が出るので、今は D を取る。CM 体 $E$ を引数にすれば一般になる見込み（推測）。

## 7. 気づいた点（整理の候補）

### 7.1 上位 5

1. **出口の述語：局所と大域を分け、丸める前の数で渡す**（7.2、7.3、7.3.1、方針 6）。
   - `IsRegularFamily` の大域の部分は族によらない D の事実で、$j$ ごとに繰り返し入っている（`denominatorBound_spec j` の中の `sum_le`）。
   - 丸めた数 $x_1$、$\mathcal{B}$ が述語に固定されている。
   - `HeightLe` の存在の中に、局所の評価と和が隠れている。
   - 案は 4.4 節。担当も同じ案を報告に書いている（`SIMPLIFY_A_REPORT.md:634`）。
2. **丸め**（7.3.1）。

   | 場所 | 丸めた形 | 丸める前 |
   |---|---|---|
   | `sum_twistError_mul_log_le`（`:233`） | $x_1$ | $(4f+3)r\log N_{\mathrm{GL}} + 2$ |
   | `sum_clearingBound_add_padicValNat_le`（`:257`） | $\mathcal{B} = fa(\log b)^3/(mk)$ | 2.1 節 S3 の和 |
   | `log_defectProduct_le`（`:146`） | $27\,b\log b$ | $b\log M + \log(2b)! + \log(\text{窓の積})$（$22+4+1$） |
   | `sum_localDefectBound_mul_log_le`（`:209`、**使われない**） | $e^{180}$ | 27 |
   | `log_oddClassBound_le`、`log_card_stdClasses_le` | $x^{30}$ | $\log h_E$、$\log h_1$ |
   | `twistError` | 一つの $e_p$ | 三つの別の上界：$\beta_T \le (4f+3)rv_p(N_{\mathrm{GL}})$、$4v_p(q_w-1)$、$\varepsilon = 2^{-p}$ |
   | `exists_operator_det_clearingBound` | $c_p$ | $\mathrm{sel} + 2t'\mathrm{ram} + r'\lambda_p + \eta_p$（$r', t'$ は実際の階数） |
   | `exists_mFoldTwist_hasDenominatorsLe` | `ClearsProjection` に $d_p$ | $c_p\log p$ で足りる |
   | `defectBound`、`denominatorError` | $10^6$、$(4t+1)h^{22}$ | 「crude constants」と docstring にある。意味のある数か任意の数か、証明を読んで確かめていない |
   | `HasSmallRatios.heightLe_inv_rpow_mul_prod`（下界） | $t\cdot x_1$ | $p.z\cdot x_1$ |

   `SIMPLIFY_A_REPORT.md` の「調べ 1」は、$x^{999}$ を $x^{500}$ にしても、$e^{180}$ を $e^{179}$ にしても通った、と報告している。任意に選んだ数がある。
3. **一般の理論の置き場所**（方針 3、7.6）：38 ファイル・25,615 行が D を取らない。移し先の新しいフォルダを作るかの判断が要る（4.3）。
   - 小さい所は先にできる：`LocalLoss/Basic` を一般と D に分ける。`FitTwistsExist` の 5 主題を散らす。`denominatorBudget` を Setting へ。素数の和の一般の 3 補題を NumberTheory へ。
4. **下位フォルダの切り直しと、使われない import**（方針 2、7.6）。
   - `Selmer/` は一般と適用、`FirstOrder/` は 4 主題が混ざる。
   - 読み合いは使われない import 4 本（3.4 節）。
   - 名前空間 `New.Selmer` が 6 フォルダ（Ribet、局所の損失、ガロア表現まで）に共有されている。`FirstOrder/` の一部は `New.Patching`、`Lifting/` は `New.Lift`。
   - `Statement` が import で `FirstOrder/ClearingBound` に依存する。
   - docstring が古い所：`RibetElement` の冒頭は `clearingBound` と `denominatorError` が `TraceRelations` にあると書くが、今は `ClearingBound` にある。
5. **名前と文字**（7.4、7.5）。
   - 使い道の名前：
     - `IsRegularFamily`：何が「正則」か不明。主張は 1.1 節の連言。
     - `HasSmallRatios`：「小さい」のは比ではない。比の逆数の $p$ 進の大きさ、つまり比が $p$ でほとんど割れないこと。主張は高さ。
     - `HasDenominatorsLe`：(ii) は分母ではなく、射影の内積の上界。
     - `denominatorBudget`：$fa(\log b)^3/(mk)$。下界では誤差の単位としても使う。
     - `regularDenominatorBound`、`clearingBound`、`twistError`：$e_p$ は「誤差」ではなく、ひねりに許す損失の上界。
     - `FitTwistsExist`（ファイル名）、`mainPairSummandRep`、`IsMainSummand(Like)`（「主成分」は持ち上げの表現の、円分指標の列を除いたブロック）、`oddClassBound`。
     - `oddClassBound` は `Nat.find` の最小値で、7.3 の「最小の添字を取る」細工に当たる。ただし担当は「式に替えられない」と報告している（`SIMPLIFY_A_REPORT.md`「取り回し」）。
   - 同じ対象の二つの述語：`Selmer.DenominatorLe`（ThetaLift。$\#r\cdot\beta$。内積の整も含む）と `Data.ClearsProjection`（Statement。$D.r\cdot\beta$）。
   - 文字：
     - 素数が `ℓ`（全体では $p$ に揃えた）。`Lifting/` だけ `p`。
     - `p` が組（`p : D.CriticalPair`、`Statement.lean:70,97`、`FitTwistsExist.lean:426,485,519`）と素数（`∑ p ∈ T`、同じファイルの和の補題）の両方。
     - `κ` が `PrimePadicIso`（`FitTwistsExist.lean:566`）と系の添字型（`GeneralTheorem` の `ι κ : Type`）の両方。
     - `ι` が `PrimePadicIso`、`ℂ ≃+* PadicAlgCl ℓ`、データの添字型の三つ。
     - `γ` が数の族（`IsDenominatorBound θ j γ`）とガロア群の元の両方。

### 7.2 そのほか

- 出口の定理を使う下界の宣言は一つだけ（`exists_hasSmallRatios_heightLe_liftDeterminant_div`）。その中で `HasSmallRatios` と `IsRegularFamily` の両方を使う。`HasSmallRatios` は `IsRegularFamily` の親。
- `exists_mFoldTwist_selmerLengthLe_inv_ratio_le` は、二族を `A ⊕ B` にまとめ直す薄い包み（担当の T4。今の版でも残っている）。
- `HasDenominatorsLe` の二つの欄に同じ $\beta$ を渡すので、`ClearsProjection` に要らない $v_p(h_1)$ が入る（7.3「使う側が要る性質は、生まれる所から運ぶ」の逆）。

## 確かでない所

- 第三層より下（Ribet の方法、降下、`Lifting/`）は、冒頭の注釈と主張しか読んでいない。2.4 節の文献は注釈のままで、中身は確かめていない。2.4 節の「解釈」は調査者の読み。
- 「使われていない宣言」と「使われていない import」は、型と値の依存だけから数えた。`simp`・`grind` の属性、記法、instance だけで使うものは見えない（欄の写しや `_apply` の類は、属性で使われている可能性がある）。
- 4 節の配置の案は Lean で試していない。特に次の三つ。
  - `LiftRepresentations` が `LocalExponents` に依存するかどうか。
  - `IsMainSummandWeights` を `LocalLoss/Basic` から動かしたときの依存の向き。
  - `DenominatorBound.lean` の三分割。
- 一般の理論を新しい第一層のフォルダへ移す案は、方針 3（Lib へは移さない）と、今の New の基礎のフォルダの並び（`folder-order.md`）から出したもので、利用者の判断が要る。
- `defectBound` の $10^6$、`denominatorError` の $h^{22}$ が意味のある数か任意の数かは、確かめていない。
- 担当の報告（`SIMPLIFY_A_REPORT.md`）の基準は `b39b9e0d`・`4458a18f` で、この印より前。数（閉包外の宣言など）は印で変わりうる。
