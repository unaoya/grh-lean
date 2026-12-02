# 定理 C（下界）の側の構造：LowerBound を上から

文章はすべて Claude が作成した。人間は全部は理解していない。著者：Naoya Umezaki、Claude。調査はサブエージェント（Opus）による（2026-12-02）。

対象：`grh-snapshot/`（印 snap-20261202-6）。依存のデータは `study/data/grh-snapshot/decls.*.tsv`（2026-12-02 12:56 の作り直し）。
場所の行は、ソース（`grh-snapshot/src/`）を grep した行です。データの表の行は docstring の始まりなので、数行ずれます。
文字：素数は $p$、$\iota : \mathbb{C} \cong \bar{\mathbb{Q}}_p$（`PrimePadicIso`）、$\sigma \in \mathrm{Aut}\,\mathbb{C}$。ひねりは $\vartheta$（Lean の `ϑ`。theoremA.tex の $\psi$ に当たる）、素数ごとのひねりの族は $\xi_\iota = \theta(\iota)$。$q_\vartheta$ は `ϑ.normQ`、$\mathcal{T}$ は `D.TargetForm`、$d = \dim\mathcal{T}$（`D.targetDim`）。

道具：`study/tools/cluster_deps.py`（モジュールをまとまりに分けた JSON の表を渡すと、まとまりごとの大きさ、まとまりの間の依存の辺の数、外のフォルダの宣言の使用、外からの使い手を出す。`python3 -I study/tools/cluster_deps.py <版> <表.json> [上位の数]`）。まとまりの表は `study/tools/lowerbound-clusters.json`。

## 結論（25 行以内）

1. **定理 C の生きている形は符号つきの版** `integral_forms_long_of_signedIndexAtLe`（`New/LowerBound/Twist/LongForms.lean:225`）で、`star_inequality` が使うのはこれだけ。INDEX が「定理 C」と呼ぶ `integral_forms_long`（同 `:274`）と、それが通る `IndexLe`・`covolume_add_index_nonneg`・`heightLe_pow_mul_det_gram`・`norm_pow_mul_det_gram_le`・`eliminationMatrix` には、使い手が無い。
2. 主張：次の四つが成り立てば、$d\,(\mathrm{main} - (fa(\log b)^4 + 2b)) \le c + 2\delta$。
   - $y_1,\dots,y_n \in \mathcal{T}$ が一次独立で、$n \ge (1-4/b^2)d$。
   - $\iota$ ごとに、符号つきの指数が $e_p$ 以下。
   - $S \subseteq U$ なる素数の有限集合 $U$ で、$\sum_{p\in U}e_p\log p \le \delta$。
   - 共体積が $c$ 以下。
3. 証明は **7 段**（と、最後の一次の計算）。
   - 段：良いひねりの族／補助の形式が張る／基底に延ばす（Lib）／$|\gamma|^{-2}$ の高さ／$Z(1)/Z(\xi_\iota)$ の高さ／**積公式**（`TwistedLattice.covolume_add_index_nonneg_of_signedIndexAtLe`）／補った分の費用。
   - 大域の段は、積公式の一つと、各「高さ」の中の素数の和だけ。ほかは $\sigma$ ごと・$\iota$ ごとの主張を `HeightLe` に包んで運ぶ。
4. 積公式の補題（`New/Lattice/TwistedLattice.lean:674`）は、定数をすべて仮定に取る（7.3.1 の手本）。丸めは LongForms とその一段下にある：`heightLe_liftDeterminant_ratio`、`heightLe_inv_ratio`、`exists_span_isAuxiliaryForm_eq_top`、構造体 `IsAuxiliaryForm` の欄。
5. $\mathrm{main} = mk\cdot\mathrm{dir}$、$\mathrm{dir} = \sum_\sigma(\mathrm{jetSize}(\kappa_\sigma) - \mathrm{primeSum}(\kappa_\sigma,\sigma))$。
   - C では、主な組の $L$ 値の比の逆数の高さ $\le 6\,\mathrm{budget} - \mathrm{dir}$（`heightLe_inv_ratio`）から出る。
   - $-\sum\mathrm{jetSize}$ は jet ②（共役の**ちょうどの値**）から、$+\sum\mathrm{primeSum}$ は jet ④（割り切れ方の**上界**）から。
   - A の main と同じ式であることを言う補題は無い。両方が定義 `D.mainAmount`（`PrimeSumRemainder.lean:74`）を名指しする。
6. 定理 A との向きの対応。
   - A は上の列の合成持ち上げの、大きさの上界（①）と割り切れ方の下界（③）。
   - C は階数 1 の組の持ち上げ（$L$ 値）の、大きさの下界（②。ちょうどの値を下界として使う）と割り切れ方の上界（④）。
   - ① は C でも、補助の形式の大きさ（誤差の側）で使う。
7. 37 ファイル（26,900 行）は、依存から見て **10 のまとまり**に分かれる。定理 C の三本の入力（鎖の分解・補助の形式・一本の費用）は、互いに素なファイルの集合に届く。共有するのは道具の三まとまりだけ。
8. 今の下位フォルダと合わない所。
   - `Chain/` が三つの主題を混ぜている。
   - `ComparisonOperator/PeriodsOfFalseLifts` は偽の持ち上げの主題。
   - LongForms の中間の 4 定理は、それぞれ下のまとまりに属する。
   - `LowerBound/Exchange` は、名前が `New/Exchange` と重なる。
9. 整理の候補の上位 5 は、6 節で順位を付けたもの：(1) 使われない `integral_forms_long` 系の整理と「定理 C」の名指しの付け替え、(2) `HasAbsUpToNormPower` と `normDivExponent`（対数から指数を復元する細工）、(3) LongForms とその一段下の丸め、(4) `Chain/` を三つに分けることと中間の 4 定理の置き場所、(5) 同じものの二つの名前と、文字 `p` の二つの意味、GoodTwists の素数の文字 `ℓ`。

## 読んだ範囲

| 対象 | 読み方 |
|---|---|
| `Twist/LongForms`、`Twist/TargetLatticeVolume`、`TwistRatios/TwistedValueHeightBound`、`HeckeValues/LiftHeights` | 全部（主張と証明） |
| `New/Lattice/TwistedLattice.lean` | 全部（主張と証明） |
| `New/Lattice/Heights.lean` | `HeightLe` の定義、`mono`・`of_mul_le` の証明、`neg_le_of_norm_map_le(_mul_of_local_norm_le)` の主張 |
| `New/MainInequality.lean` | 全部 |
| `Chain/ChainDeterminant` | 主張は全部。証明は `exists_inner_chain_eq` 以下（`exists_inner_weightedChain_eq` の証明は読んでいない） |
| `Chain/Moduli` | `lRatioProd`、`HasAbsUpToNormPower`、`normDivExponent`、`IsRamifiedRatio`、`quotientRatio`、`HasSmallRatios.heightLe_inv_rpow_mul_prod` |
| `ComparisonHeights/LiftVolumeHeight` | 640 行以降の主張と証明、`IsComparisonOperator`、`comparisonOp`。`isComparisonOperator_comparisonOp` の証明は読んでいない |
| `HeckeValues/HeckeRatioHeightBounds` | `heightLe_inv_ratio`、`heckeValueRatioFactors_spec`、`heightLe_inv_heckeValueProd_div` の主張と証明。`exists_isTestForm_le_norm_inner_normalizedPairLift` は主張と証明の末尾 |
| `AuxiliaryForms/SpanningForms` | `exists_firstPathPeriodTransfer`、`span_short_lifts_eq_top`。ほかは注釈だけ |
| `AuxiliaryForms/Turns` | `turnRatio`、`isRamifiedRatio_turnRatio` だけ |
| `GoodTwists/Statement` | 全部。`FitTwistsExist` は `exists_isRegularFamily` の主張と証明 |
| `ThetaLift/TargetLattice`、`ThetaLift/Chain/RowChainLift` | 全部 |
| jet ②・④、素数の和 | `PairLiftConjugateNorm.lean:286`、`BoundAttained.lean:451`、`PrimeSumBounds.lean:106`、`PrimeSums.lean:24–30` の主張だけ |
| `New/Exchange` | `exchange_identity`（`TheoremForPartners.lean:1154`）の主張。`DefiniteExchange` は冒頭の注釈と、`exists_classSum_eq_thetaIntegral_up_to_scale` の注釈 |
| ほかの LowerBound のファイル | 冒頭の注釈だけ |
| 報告 | `REPORT_D.md` 全部、`INDEX109_D_REPORT.md` の 3–5 節と改訂 B、`AUDIT_D_REPORT.md` の New.Lattice。`SIMPLIFY_D_REPORT.md` は読んでいない |
| 依存 | `depgraph.py` で閉包・直接の依存・使い手を数えた。まとまりの表は `cluster_deps.py` の出力 |

## 1. 定理 C の主張（Lean の形）

**読み方：主張と証明の本文を読んだ。**

### 1.1 述語

$L$ を `TwistedLattice V T`（`TwistedLattice.lean:114`）とする。持っているもの：
- ひねり $\xi$ ごとの内積空間 $\mathcal{F}_\xi$ と、線形写像 $\Theta_\xi : V \to \mathcal{F}_\xi$。
- 述語 $\mathrm{Allowed}(p,\xi)$（素数 $p$ で許されるひねり）。
- $\iota$ ごとの $\mathcal{O}_\iota$ 加群 $\Lambda_{\xi,\iota}$。
- $\mathcal{F}_1$ の座標と、内積を与える有理数の正定値行列 $G$。

述語の定義：
- `integralVectors`（`:151`）：$V_\iota^{\mathrm{int}} = \{y : \forall\xi,\ \mathrm{Allowed}(p,\xi) \Rightarrow \Theta_\xi y \in \Lambda_{\xi,\iota}\}$。
- `normSqAt`（`:378`）：$\|\Theta_1 y\|_\sigma^2 = \overline{\sigma(\mathrm{coord}\,\Theta_1y)}^{\,t}\,G\,\sigma(\mathrm{coord}\,\Theta_1y)$。
- `CovolumeLe y c`（`:384`）：$\forall\sigma,\ |\det(\langle\sigma\Theta_1y_i,\sigma\Theta_1y_k\rangle_G)| \le e^c$。
- `IndexAtLe ι y a`（`:163`）：$\exists u \in M_n(\mathcal{O}_\iota)$ で、$|\iota\det u|_p \ge p^{-a}$ かつ $\forall i,\ \sum_k u_{ik}y_k \in V_\iota^{\mathrm{int}}$。
- `SignedIndexAtLe`（`:177`）：同じ形で、$u \in M_n(\mathbb{C})$。
- `IndexLe y δ`（`:169`）：$\exists e \ge 0$ で、すべての有限集合 $U$ について $\sum_U e_p\log p \le \delta$、かつ $\forall\iota$ `IndexAtLe ι y (e_{p(ι)})`。**局所と大域を一つの述語に入れている。**
- `HeightLe c (y_ι)`（`Heights.lean:46`）：$\exists H \ne 0,\ \alpha,\ h \ge 0$ で、次の三つ。**乗数 $H$ は $\iota$ によらない。**
  - $\forall\sigma$：$|\sigma H| \le e^\alpha$。
  - $\forall\iota$：$|\iota(Hy_\iota)|_p \le p^{h_p}$。
  - すべての $U$ について：$\alpha + \sum_U h_p\log p \le c$。
- `volume`（`:462`）：$Z(\xi) = \det(\Theta_\xi^*\Theta_\xi)$。

### 1.2 `targetLattice`（`ThetaLift/TargetLattice.lean:53`）

- $V = \mathcal{T}$、$T = \mathrm{Tw}^{(m)}$。
- $\Theta_\vartheta$ = `D.Θ ϑ`（`RowChainLift.lean:33`、`lowerChainAtLevel ϑ` を $\mathcal{T}$ に制限したもの）。
- $\mathrm{Allowed}(p,\vartheta) \iff \gcd(p,q_\vartheta) = 1$。$\Lambda_{\vartheta,\iota}$ は、$\iota$ で整な形式。
- 座標は類の代表での値。$G$ は `valueMetric`。
- $Z(\vartheta)$ = `chainDeterminant ϑ`（`volume_targetLattice`、`rfl`）。

### 1.3 定理 C（符号つき、`LongForms.lean:225`）

仮定：
- (hy) $y$ は一次独立。
- (hn) $(1-4/b^2)d \le n$。
- (he) $\forall\iota$：`SignedIndexAtLe ι y (e_{p(ι)})`。
- (he_sum) $S \subseteq U$ なるすべての $U$ で、$\sum_U e_p\log p \le \delta$。
- (hc) `CovolumeLe y c`。

結論：$d(\mathrm{main} - (fa(\log b)^4 + 2b)) \le c + 2\delta$。

量の出どころ：
- $c$、$e_p$、$\delta$、$S$ は仮定。`star_inequality` では A(a)・A(b) から作り、$S = \mathrm{smallNonsplitPrimes}\cup\{N\}$。
- $\mathrm{main}$ は定義。証明では、$m$ 個の $k\,\mathrm{dir}$ の和（C5）。
- $fa(\log b)^4$ は、一本ごとの $fa(\log b)^4/m$ の $m$ 倍（C1、丸めた数）。
- $2b$ の一つは鎖のスカラーの高さ（C5、丸めた数）、もう一つは補った分の費用（C7、丸めた数）。
- 左辺が $n$ でなく $d$ なのは、基底に延ばすから（C3）。

`integral_forms_long`（`:274`）は `IndexLe` を取る版で、$S = \emptyset$ として符号つきの版に帰着する。**使い手は無い。**

### 1.4 積公式の補題（`TwistedLattice.lean:674`）

仮定：
- すべての $\Theta_\xi$ が単射。$(y,z)$ は基底（$\dim V = n + n'$）。
- $\xi_\iota$ は $p(\iota)$ で許される。
- `CovolumeLe y c`。符号つきの指数 $e$ と、$S \subseteq U$ での和 $\le \delta$。
- $\gamma \ne 0$。許される $\xi$ について、$\gamma(\xi)\Theta_\xi z_i$ は $\Lambda_{\xi,\iota}$ に入る。
- $\|\Theta_1 z_i\|_\sigma^2 \le e^{b_{\mathrm{short}}}$。
- `HeightLe b_denom` $(|\gamma(\xi_\iota)|^{-2})$、`HeightLe b_volume` $(Z(1)/Z(\xi_\iota))$。

結論：$0 \le c + 2\delta + n'(b_{\mathrm{short}} + b_{\mathrm{denom}}) + b_{\mathrm{volume}}$。

証明：$\mathrm{Gram}(1) = X_\iota Y_\iota$ と分ける。ここで $X_\iota = |\gamma(\xi_\iota)|^{2n'}\mathrm{Gram}(\xi_\iota)$、$Y_\iota = |\gamma(\xi_\iota)|^{-2n'}Z(1)/Z(\xi_\iota)$（Lib の `det_gram_comp` による）。
- 局所（$\iota$）：$|\iota X_\iota|_p \le p^{2e_p}$。$\iota$ と $\bar\iota$ の行列にブロック $\gamma I_{n'}$ を足す（`norm_pow_mul_det_gram_le_of_complex_matrix`、`:518`）。
- 局所（$\sigma$）：$|\sigma\,\mathrm{Gram}(1)| \le e^{c + n'b_{\mathrm{short}}}$（`CovolumeLe.sumElim`、`:439`、`norm_map_det_gram_le`、`:403`）。
- 大域：積公式 `HeightLe.neg_le_of_norm_map_le_mul_of_local_norm_le`（`Heights.lean:249`）。

**定数はすべて仮定の数。**

## 2. 証明の骨組み

**読み方：第一層は本文を読んだ。**
記号：$\mathrm{budget} = fa(\log b)^3/(mk)$（`GoodTwists/Statement.lean:36`）、$A = fmb(\log b)^2$。

### 2.1 第一層

**C1**　`exists_hasSmallRatios_heightLe_liftDeterminant_div`（`:150`）
- 主張：$\exists\theta$ で、`HasSmallRatios θ` かつ、$\forall j$：`HeightLe` $(d(fa(\log b)^4/m - k\,\mathrm{dir}))$ $(Z_j(1)/Z_j(\xi_\iota^j))$。
- 局所／大域：$\theta$ は $\iota$ ごとに選ぶ（局所）。高さは大域。
- 定数：丸めた数。丸めは下の `heightLe_liftDeterminant_ratio` にある。

**C2**　`exists_span_isAuxiliaryForm_eq_top`（`:70`）
- 主張：$\exists e,\gamma$ で、$\gamma(1) = 1$、$|\gamma(\vartheta)| = q_\vartheta^{e/2}\prod_{i,j<m}\mathrm{turnRatio}_{ij}(\vartheta)$、かつ `IsAuxiliaryForm γ` を満たす形式が $\mathcal{T}$ を張る。
- `IsAuxiliaryForm`（`:54`）の中身：$p\nmid q_\vartheta$ なら $\gamma(\vartheta)\Theta_\vartheta y$ が $\iota$ で整、かつ $\forall\sigma$：$\|\Theta_1y\|_\sigma^2 \le \exp(2x_1^2b^2)$。
- 局所／大域：局所の条件の連言。
- 定数：丸めた数が構造体の欄に入っている。$e$ は `normDivExponent` で作る。

**C3**　Lib の `exists_extend_basis_of_span_eq_top`
- 主張：$y$ を $z_1,\dots,z_{n'}$ で基底に延ばす。

**C4**　`HasSmallRatios.heightLe_inv_rpow_mul_prod_turnRatio`（`:119`）
- 主張：`HeightLe` $(m^2tx_1)$ $((q^{e/2}\prod\mathrm{turnRatio})^{-1})$。これを二乗する。
- 局所／大域：大域。
- 定数：$2m^2tx_1 \le b$ と丸める。

**C5**　`heightLe_chainDeterminant_one_div`（`:190`）
- 主張：`HeightLe` $(d(b + fa(\log b)^4 - \mathrm{main}))$ $(Z(1)/Z(\xi_\iota))$。
- 中で使う等式 `exists_chainDeterminant_one_div_eq`（`:173`）：
  $$\frac{Z(1)}{Z(\vartheta)} = \Bigl(q_\vartheta^{e/2}\prod_{0<i<j\le m}\mathrm{quotientRatio}_{ij}\Bigr)^{-d}\prod_j\frac{Z_j(1)}{Z_j(\vartheta^j)} .$$
- 局所／大域：等式（ラリスの内積公式）と、高さの積。
- 定数：$\binom m2 tx_1 \le m^2tx_1 \le b$ と丸める。

**C6**　`covolume_add_index_nonneg_of_signedIndexAtLe`
- 入れる数：$b_{\mathrm{short}} = 2x_1^2b^2$、$b_{\mathrm{denom}} = b$、$b_{\mathrm{volume}} = d(b + fa(\log b)^4 - \mathrm{main})$。
- 局所／大域：**大域（唯一の積公式）**。
- 定数：仮定の数のまま。

**C7**　`mul_completion_cost_le`（`:131`）
- 主張：$n'(2x_1^2b^2 + b) \le db$。
- 局所／大域：数の計算。
- 定数：$4(2x_1^2 + b^{-1}) \le b$ と丸める。

最後に linarith。単射性 `injective_lift_targetLattice` は、もとは `lowerChainAtLevel_injective`（`Chain/ChainNorms.lean:872`）。

### 2.2 第二層

**C1 の下**
- `New.exists_isRegularFamily`（`GoodTwists/FitTwistsExist.lean:564`）：$\iota$ ごとにひねりを選び（局所）、素数について足す（大域）。主張と証明を読んだ。
- `heightLe_liftDeterminant_ratio`（`LiftVolumeHeight.lean:791`）。主張と証明を読んだ。
  - 主張：`HeightLe` $(dk(\log b\cdot\mathrm{budget} - \mathrm{dir}))$。
  - 証明：$\iota$ ごとの分母と $\sigma$ ごとの大きさを、`heightLe_det_liftCompression_div`（`:767`）で包む。ヘッケ値の比は `heightLe_inv_heckeValueProd_div` による。
  - 丸める前：$d(3A + r\,\mathrm{budget} + 10mx_1 + k(6\,\mathrm{budget} - \mathrm{dir}))$。

**C2 の下**
- `exists_firstPathPeriodTransfer`（`SpanningForms.lean:454`）：周期の比例の等式。$c$、$\beta$ は存在に隠れている。主張と証明を読んだ。
- `span_short_lifts_eq_top`（`:846`）：局所の条件。$\exp(x^{202}b^2)$ は丸めた数。主張と証明を読んだ。
- `HasAbsUpToNormPower.normDivExponent_spec`（`Moduli.lean:253`）：$e = \lfloor\sup 2\log(|c(\vartheta)/c(1)|/f(\vartheta))/\log q_\vartheta\rfloor$。指数を対数から復元する。
- `goodProjTranslate_mem_integralForm`、`normSqAt_goodProjTranslate_le`（`GoodProjectionLifts.lean:46、219`）：A と共有。

**C4 の下**
- `HasSmallRatios.heightLe_inv_rpow_mul_prod`（`Moduli.lean:327`）：高さ $\#s\cdot tx_1$。丸めは無い。

**C5 の下**
- `exists_div_chainDeterminant_one_eq`（`ChainDeterminant.lean:393`）。その下の連なり：`exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant`（`:347`）→ `exists_adjoint_chain_comp_eq_smul_rallisProduct`（`:295`）→ `exists_inner_chain_eq`（`:196`）、`normDet_goodLift_sq_eq`（`:82`）。
- `heightLe_inv_rpow_mul_prod_quotientRatio_choose_two`（`:413`）：高さ $\binom m2 tx_1$。

**C6 の下**
- 1.4 節の補題たち。

### 2.3 第三層（main が出る所）

- `heightLe_inv_heckeValueProd_div`（`HeckeRatioHeightBounds.lean:1185`）：`HeightLe` $(10mx_1 + k(6\,\mathrm{budget} - \mathrm{dir}))$。
  - 分解は `heckeValueRatioFactors_spec`（`:1140`）。$2\#A = k$（主な組）、$\#B = 5m$（分岐した組）。
- `heightLe_inv_ratio`（`:940`）：主な組の比の逆数の高さ $\le 6\,\mathrm{budget} - \mathrm{dir}$。
  - $\iota$ ごとに試験形式を取る（`:776`）。
  - 素数の和は $\sum_p 2F(p)\log p \le \sum_\sigma\mathrm{primeSum}$（`PrimeSumBounds.lean:106`）。
- `heightLe_norm_normalizedPairLift_sq`（`LiftHeights.lean:99`）：$\|\varphi_1\|^2$ の高さ $\le \mathrm{budget} - \sum_\sigma\mathrm{jetSize}(\kappa_\sigma)$。
- jet ②（`PairLiftConjugateNorm.lean:286`）：$\log|\sigma\|\varphi\|^2| = c + r + \sum_\tau\mathrm{jetSize}(c_\tau - z)$、$|r| \le 4f$ の類。**ちょうどの値**。
- jet ④（`BoundAttained.lean:451`）：$p^{-F(p)} \le |\iota(\cdots\mathrm{coeff}_\gamma)|$。**割り切れ方の上界**。

## 3. 主題の切れ目

**読み方：依存の集計と、ファイルの冒頭の注釈。**

### 3.1 三本の入力の閉包

- 「一本の費用」（16 ファイル）は、ほかの二本と交わらない。
- 「鎖の分解」と「補助の形式」は、Chain の三角の持ち上げ（ChainNorms、TriangleLifts、TriangleNorms）と、Exchange の正方形を共有する。
- 「補助の形式」が比較作用素の側に触れるのは、`GluedLattices` の 2 宣言と、`ComparisonData` の instance 一つだけ。

### 3.2 まとまり

| まとまり | ファイル | 行 | 何を示す所か | 出口 |
|---|---|---:|---|---|
| K1 組み立て | Twist の 2 | 322 | 定理 C の組み立て（中間の 4 定理もここ） | `integral_forms_long_of_signedIndexAtLe` |
| K2 鎖の行列式 | ChainDeterminant、ChainNorms、TriangleLifts、TriangleNorms、Multiplicities | 2,836 | $\Theta_\vartheta$ の単射性と、$\Theta^*\Theta$ を一本ずつに分解すること（ラリス） | `exists_div_chainDeterminant_one_eq`、`lowerChainAtLevel_injective` |
| K3 交換の正方形 | LowerBound/Exchange の 2 | 1,729 | 正方形の二つの道の持ち上げが一致する | `exists_sum_pairLift_comp_pairTransposedLift_eq_smul` ほか |
| K4 格子の道 | GridPaths、PathData | 1,333 | 二つの格子の空間・法・指標・道・周期 | 定義 |
| K5 ひねりの関数 | Moduli | 509 | `lRatioProd`、`HasAbsUpToNormPower`、分岐した比の高さ | `HasSmallRatios.heightLe_inv_rpow_mul_prod` |
| K6 補助の保型形式 | AuxiliaryForms の 8 | 6,720 | 周期を移し、最後の道の和 $\Xi$ を抑えて、形式を張る | `span_short_lifts_eq_top`、`exists_firstPathPeriodTransfer` |
| K7 一本の費用 | LiftVolumeHeight | 833 | $Z_j(\vartheta)\det(\mathrm{pr}U_\vartheta) = C(\Gamma_j(\vartheta)/\Gamma_j(1))^d$ と、高さ | `heightLe_liftDeterminant_ratio` |
| K8 比較作用素 | ComparisonData、ComparisonOperator の 9 | 8,428 | 糊付けの写像と $U_\vartheta$、積が張ること | `isComparisonOperator_comparisonOp`、`heckeValueProd` |
| K9 偽の持ち上げ | FalseLifts の 2、PeriodsOfFalseLifts | 2,776 | 降下の塔、偽の持ち上げの周期が消えること | — |
| K10 ヘッケ値の比 | HeckeValues の 2、TwistRatios | 1,414 | 主な組の比の高さ（②・④ の入口） | `heightLe_inv_heckeValueProd_div` |

### 3.3 依存（直接の辺の数。$A \to B$ は「$A$ が $B$ を使う」）

- K1 → K2（10）、K5（8）、K6（8）、K7（1）。
- K2 → K4（146）、K5（57）、K3（29）。
- K4 → K3（2）。
- K6 → K4（1,311）、K3（52）、K2（27）、K5（21）、K8（12）。
- K7 → K8（198）、K2（1）、K10（1）。
- K9 → K8（28）。K8 → K9（1）。ファイルで見ると輪にはならない：`GluedLattices` ← `PeriodsOfFalseLifts` ← `GluingMaps`。
- K10 → K8（19）、K9（2）。
- K3 と K5 は葉。

文でまとめると：K1 が K2・K6・K7 と K5 を束ねる。K2 と K6 は道具の K3・K4・K5 の上に立ち、K6 は K2 の三角の持ち上げも使う。K7 は K8 の上に立つ。

### 3.4 今の下位フォルダとの比べ

- `Chain/` が三つの主題を混ぜている：K2、K4（補助の形式の道具）、K5。
- `PeriodsOfFalseLifts` は偽の持ち上げの主題。
- LongForms の中間の定理の主題：`exists_span_isAuxiliaryForm_eq_top` は K6、`exists_hasSmallRatios_heightLe_liftDeterminant_div` は K7、`exists_chainDeterminant_one_div_eq`・`heightLe_chainDeterminant_one_div` は K2。
- 一ファイルのフォルダが四つ：ComparisonHeights、Multiplicities、TwistRatios（40 行）、Twist/TargetLatticeVolume（37 行）。
- データに `ThetaLift.RowChain` → `TriangleNorms` の非公開の辺が出る。自動生成の宣言のモジュールの付け方による見かけと推測（確かめていない）。

## 4. 外への出入口

### 4.1 外のフォルダの宣言の数

| まとまり | 主な外のフォルダ（宣言の数） |
|---|---|
| K1 | Setting 38、Lattice 22、NumberTheory 12、AutomorphicForm 10、ThetaLift 9、GoodTwists 6 |
| K2 | ThetaLift 39、NumberTheory 36、YoungDiagram 34、AutomorphicForm 25 |
| K3 | Exchange 7（ほかは Lib） |
| K6 | Setting 98、NumberTheory 50、YoungDiagram 48、ThetaLift 26、JetEstimates 5、ThetaFunction 5 |
| K7+K8 | Setting 109、ThetaLift 78、NumberTheory 60、Exchange 19、GoodTwists 10 |
| K9 | ThetaLift 50 |
| K10 | Setting 72、ThetaLift 64、NumberTheory 61、GoodTwists 11、JetEstimates 9、ThetaFunction 8 |

### 4.2 (a) GoodTwists から受け取るもの

使う宣言は 16。すべて `Statement` の宣言と、`exists_isRegularFamily`（K1 だけが使う）。

- `HasSmallRatios θ`（`:92`）の中身：
  - $\gcd(p(\iota), q_{\theta(\iota)}) = 1$。
  - $\forall j$、分岐した組、$s = \pm1$ について、`HeightLe` $x_1$ $(\mathrm{ratio}(\theta(\iota)^j, s)^{-1})$。ここで $\mathrm{ratio} = |L^{MQ}(z,(\nu\vartheta^s)^{-1})|/|L^M(z,\nu^{-1})|$。
  - **「小さい比」という名前だが、主張は大域の高さ。**
- `IsRegularFamily θ`（`:117`）は、それに加えて：
  - 素数の和 $\sum\beta_p \le \mathrm{budget}$（大域）。$\beta_p = (\mathrm{clearingBound}_p + v_p(h_1))\log p$。
  - $\iota$ ごとの `HasDenominatorsLe`（局所）：`ClearsProjection` と、主な組の射影の内積が $e^{\beta}$ 以下であること。
- 使う所：K1、K2（1）、K5、K7、K10。

### 4.3 (b) Exchange から受け取るもの

使う宣言は 23。

- K3 は `exchange_identity` を使う。主張：$\exists K>0$ で、各 $(\mathfrak{m},\nu,\chi)$ に $c \ne 0$ があり、$|c|^2 = K\cdot\mathrm{lValueProd}$。対になる関数で、二つのテータ積分が $c$ 倍で一致する。**$L$ 値は、この種の交換の定数の絶対値の式から入ってくる。**
- K3 と K8 は `MatchingPartners`（ブロック行列式の関数）を使う。
- K8 は `DefiniteExchange.exists_classSum_eq_thetaIntegral_up_to_scale`、`FirstExchange`、`DeterminantProducts` を使う。

### 4.4 (c) 定理 A と共有しているもの

- `targetLattice`、`Θ`：共体積と整の場。
- `goodProjTranslate` の補題：C2 で使う。theoremA.tex の「$\tilde e_0 s$ を掛ける」と同じ宣言。
- `New.span_isShort_eq_top`：theoremA.tex の部品 4。
- jet ①（`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` ほか）：`SpanningForms` の補助の形式の大きさで使う。
- `smul_mem_raises_of_dvd`：割り切れ方の側の道具。
- `mainAmount`：A の側では `mainAmount_sub_add_two_mul_sum_gain`（`:418`）で chainSize に書き直す。
- jet ②・④ は C だけが使う。

## 5. 定理 A との対応

- **A**：上の列の合成持ち上げを測る。$\sigma$ ごとに大きさの上界（①）、$\iota$ ごとに割り切れ方の下界（③）。局所のまま主不等式に渡す。
- **C**：
  - $\sigma$ ごと：$\|\varphi_1\|^2$ のちょうどの値（②）を、下界の向きで使う。乗数 $H$ の共役は $e^{\mathrm{budget}-\sum\mathrm{jetSize}}$ 以下。
  - $\iota$ ごと：試験形式との対の付値の上界（④）。
  - 局所の評価を `HeightLe` に包み、積公式で一つにする。

main への道（$\xi_\iota$ について）：

| 量 | 高さの上界 |
|---|---|
| 主な組の比の逆数 | $6\,\mathrm{budget} - \mathrm{dir}$ |
| $(\Gamma_j(\xi^j)/\Gamma_j(1))^{-1}$（$k/2$ 個の主な組を二乗） | $10mx_1 + k(6\,\mathrm{budget} - \mathrm{dir})$ |
| $Z_j(1)/Z_j(\xi^j)$（$d$ 乗） | $dk(\log b\cdot\mathrm{budget} - \mathrm{dir})$ |
| $Z(1)/Z(\xi)$（$j = 1..m$） | $d(b + fa(\log b)^4 - mk\,\mathrm{dir})$ |

主な組一つの内訳。$\mathrm{ratio}^{-1} = q^{(\cdot)}\cdot\|\varphi_1\|^2\cdot\langle\mathrm{pr}\,\Xi,\mathrm{pr}\,\Xi'\rangle\cdot\rho^{-2}\cdot\rho^2/(\langle\Xi,\varphi\rangle\langle\varphi,\Xi'\rangle)$ と分けて：
- $\|\varphi_1\|^2$：$\mathrm{budget} - \sum\mathrm{jetSize}$（②）。
- 射影の内積：$\mathrm{budget}$。
- $\rho^{-2}$：$2x_1 \le 2\,\mathrm{budget}$。
- 残りの因子：$2\,\mathrm{budget} + \sum\mathrm{primeSum}$（④）。

合わせて $6\,\mathrm{budget} - \mathrm{dir}$。

A の main と同じ式であることを言う補題は無い。両方が `D.mainAmount` を名指しし、`star_inequality` の中で消える。

**解釈（調査者の読み）**：微分一つの「大きさ − 保証された割り切れ方」を $m\times k$ 個足した同じ数が、A では上界・下界として、C ではちょうどの値（②）と「上界がほぼ達成されること」（④、`Sharpness/BoundAttained`）として、逆の向きで出る。

## 6. 気づいた点

### 6.1 主張の形の読みにくさ

1. 「定理 C」の名指しが、使われない版を指している。二つの積公式の補題は、同じ証明を二度書いている（`TwistedLattice.lean:639–670` と `674–729`）。**候補の 1 位。**
2. `HasAbsUpToNormPower`（`Moduli.lean:195`）は、存在に隠れた $C, k$ を持つ述語。後で $k$ を `normDivExponent` で対数から復元している（7.3、7.4）。$k$ を述語の引数に出せば、$e = k$ がそのまま運べる。**候補の 2 位。**
3. 存在に隠れた量：C2 の $(e,\gamma)$。値は要らず、絶対値の式だけが使われる。
4. 局所と大域が一つの述語に入っている所：`HeightLe`、`HasSmallRatios.height_le`、`IsDenominatorBound`、`IndexLe`。符号つきの定理 C と `heightLe_det_liftCompression_div` は、局所と和を別の仮定に分けていて、この形がよい。

### 6.2 丸めた定数（7.3.1）。**候補の 3 位。**

| 場所 | 丸めた形 | 丸める前 |
|---|---|---|
| `heightLe_liftDeterminant_ratio` | $dk(\log b\cdot\mathrm{budget} - \mathrm{dir})$ | $d(3A + r\,\mathrm{budget} + 10mx_1 + k(6\,\mathrm{budget} - \mathrm{dir}))$ |
| `heightLe_inv_ratio` | $6\,\mathrm{budget}$ | $x^{33}+8f \le \mathrm{budget}$、$fmb/k + 3x^{34} \le \mathrm{budget}$、$x_1 \le \mathrm{budget}$ の丸めの和 |
| `heightLe_chainDeterminant_one_div` | $db$ | $d\binom m2 tx_1$ |
| `h_scalar` | $b$ | $2m^2tx_1$ |
| `IsAuxiliaryForm`（構造体の欄） | $\exp(2x_1^2b^2)$ | $\exp(x^{99} + x^{202}b^2)$ |
| `mul_completion_cost_le` | $db$ | $n' \le 4d/b^2$ と一つの費用 |

案：定理 C を、名前の付いた量で $d\,\mathrm{main} \le c + 2\delta + n'(b_{\mathrm{short}} + b_{\mathrm{denom}}) + \cdots$ と述べ、丸めは `star_inequality` で一度だけにする。Lean で通るかは試していない。

### 6.3 使い道から付けた名前（7.5）

- `integral_forms_long`：主張は共体積 + 2·指数の下界。「長い」は比喩。
- `IsAuxiliaryForm`、`mul_completion_cost_le`：「補助」「費用」は使い道。
- `turnRatio`：主張はヘッケ値の比の積。「曲がり角」は証明の道具。
- `IsFirstPathPeriodTransfer`：主張は二つの周期の比例。
- `HasSmallRatios`、`IsRegularFamily`：「小さい」「正則」は曖昧。
- `denominatorBudget`：主な組一つの誤差の単位としても使う。
- `directionAmount`：主張は $\sum_\sigma(\mathrm{jetSize} - \mathrm{primeSum})$。

### 6.4 名前と文字（7.4、7.5）。**候補の 5 位。**

- 同じものの二つの名前：`volume` と `chainDeterminant`、`lRatioProd` と `CriticalPair.ratio` の積。
- 文字 `p` が組を指す所：`IsRamifiedRatio`、`heightLe_norm_normalizedPairLift_sq`（docstring で、組の `p` と素数の `p` が同居する）、`heckeValueRatioFactors_spec`。
- GoodTwists では素数が `ℓ`、$\iota$ が `κ`。

### 6.5 もっと一般に述べられそうな所

- `covolume_add_index_nonneg_of_signedIndexAtLe` の `h_inj` と `hγ_ne` は、証明が使うのは $\xi_\iota$ と $1$ だけ。
- `HasSmallRatios.heightLe_inv_rpow_mul_prod` と `IsRegularFamily.heightLe_of_eq_zpow_mul` は、`HeightLe.rpow_mul` の場合で、`Data` によらない。
- `HasAbsUpToNormPower` は、ひねりの型によらない。
- 今の組の取り方に合わせた数：$2\#A = k$、$\#B = 5m$、$10mx_1$。

### 6.6 置き場所（7.6）。**候補の 4 位。**

- `Chain/` を三つ（K2、K4、K5）に分ける。
- LongForms の中間の 4 定理を、それぞれの主題へ（3.4 節）。
- `PeriodsOfFalseLifts` を `FalseLifts/` へ。
- `GluedLattices` の `Rows.block_mem_stdLevel`・`Rows.map_stdLevel_block` を、`stdLevel` の隣へ。
- `LowerBound/Exchange` は、名前が `New/Exchange` と重なる。
- `lowerChainAtLevel_injective` は ThetaLift の事実なのに、LowerBound にある。
- `TwistRatios` を、GoodTwists か `Lattice/Heights` へ。
- `HeckeRatioHeightBounds`（1,215 行、import 38）を、局所の部分と高さを組む部分に分ける。

## 確かでない所

- `exists_isRegularFamily` より下の定数は、読んでいない。
- K3・K4・K6・K8・K9 は、冒頭の注釈しか読んでいない。
- jet ②・④ は主張だけ。5 節の内訳は `heightLe_inv_ratio` の本文から拾ったが、$q^{(\cdot)}$ の指数の意味は確かめていない。
- 5 節の解釈は調査者の読み。
- 4.1 節の K7+K8 は合わせた数。
- `ThetaLift.RowChain` から `TriangleNorms` への辺は、見かけと推測。
