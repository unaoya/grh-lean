# テータ関数（ThetaFunction）の構造と配置：出口から

対象：`grh-snapshot/src/New/ThetaFunction`。21 ファイル、8,853 行、526 宣言（自動生成の補題は親に寄せた数）。依存のデータは `study/data/grh-snapshot/decls.*.tsv`。

作ったもの：
- まとまりの表：`/Users/sugakubunka/LEAN_Projects/grh-lean/study/tools/thetafunction-clusters.json`（Θ1〜Θ10。`thetalift-clusters.json` と同じ形）。
- 作業用のファイル：`/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/tf/` の中。
  - 配置の案：`layout-tf.json`、`layout-tf-exit.json`。
  - 宣言を動かす表：`split-tf.tsv`（93 行）、`split-tf-exit.tsv`（106 行）。
  - D への依存：`dd-tf2.{md,tsv}`、`dd-tf2-logbound.tsv`。spec は `dd-tf.json`。
  - 出口の一覧：`exports.tsv`。
- Lean のソース、git、`study/data`、`study/notes` には書いていない。

文字：$\theta_C$ は曲線のテータ（Lib `CMLattice.θ`）。$\theta(\varrho(y)f)$ は空間のテータ（Lib `V.θ`）。$\theta^\circ$ は `intVacuum`。$\iota_p$ は `PadicPlace p` の $\mathbb C\to\mathbb C_p$。$\mathcal O$ は `valRingCp p`。

## 結論（30 行以内）

1. **出口**：外から使われる宣言は 89。
   - JetEstimates：76 宣言・159 辺。
   - ThetaLift：16・97。LowerBound：9・25。UpperBound：10・20。PoincareMap：3・14。
   - JetEstimates 以外が使うのは、ほぼ定義だけ。`jetScale`（42 辺）、`vacuumScale`（41）、`intVacuum`（23）、`standardData`（19）、`vacuumConjugateExponent`（11）。
2. **テータ関数は二種類で合っている。**
   - 曲線のテータ $\theta_C$（一変数）。
   - 空間のテータ $f\mapsto\theta(\varrho(y)f)$（ヴェイユ表現の上）。
   - 両者をつなぐ対象が一つある。線形形式に沿った積 $\Theta_{\mu,m}=\prod_j\theta_C(\mu_jz)^{m_j}$ である。
3. **フォルダは二つの半分と、一つの橋からなる。**
   - 曲線の側（`FormalGroup/` 全部。Θ1〜Θ4）と、空間の側（Θ5〜Θ7、Θ9）の間には、直接の辺が 0 本である。
   - 両者をつなぐのは、橋 Θ8（`StandardDataProducts`、`StandardDataNormalForm`、`Scale`）だけ。
4. **主定理は「標準データの jet ＝ 曲線のテータの積の $N$ 乗 × 整な級数」（E2）である。** これから正規形（E1）が出る。
5. **D を取るのは 9 宣言で、全部 `ShortVectors` にある。** どれも `Sharpness/BoundAttained` のための、大きさの当てはめ（段エ・オ）である。
   - 一般の形（`frameCopies_spec`、`pairedOrbitLength_spec`。P だけ）は、もうある。だから外（D の当てはめの側）へ出せる。
   - 残りは、何も取らないもの 311、P だけのもの 206。
6. **上のフォルダから降ろす候補**：
   - `ThetaProductJets` の 2。`JetRing` の外の使い手は、このファイルだけである。
   - `ResolutionForms` の `thetaProd_smul`・`isIntegralAbove_of_isIntegral_mul`。
   - ThetaLift `VacuumDatumCombinations` の `vacuumScale_pow_smul_vacuumDatum`。降ろせるのは、この 1 宣言だけ。
   - NumberTheory `WeilData` の `vacuumRoot` ほか 3。
   - **ThetaLift には、ほかに降ろすべき宣言は無い**（主張の型の依存で確かめた）。
7. **ここにあるが、テータでないもの**：約 110 宣言。
   - 一般の冪級数：`NormalForm` の全部、`OneCurve`・`LeastValuation`・`ThetaProducts` の一部。
   - $K$ の数論：`FrobeniusCongruence`・`Exponent` の $\pi_p$ の補題。
   - 円分体のタイトフレーム：`ShortVectors`。
   - `AdelicRepresentatives`：外の使い手は PoincareMap だけ。
8. **配置の案**（6 節）。`layout_check.py` で確かめた結果は、逆向きの辺 0、独立の違反 0、分けた後のファイルの輪 0。
   - 曲線の側と空間の側の独立も、違反 0 である。
   - 106 宣言を動かす。Lean では試していない。
9. **丸め**（7.1 節）：
   - $\exp(\texttt{constantBound}\,(q_1n+1)^2)$。
   - $\exp((2d+6)(q_1n+1)^2)$。
   - `vacuumBoundConst` $=\lceil M\rceil+2$。
   - D の $h\le b$、$d^j\le b^{1/100}$、$\lceil6fb\rceil$。
10. **使われていない宣言** 3。**使っていない import** 2：`GaloisConjugation` が `Lattice.GradedLattices` を import するが、使っていない。候補 125 の移動の前に消す必要がある。
11. **名前**：`FormalGroup/`（形式群は Lib にある）、`ShortVectors`・`TightFrames`（中身と合わない）、`IsJetConjugation` と Lib の `IsJetConjugate`、`IsThetaProduct` と `IsResolutionProduct`（同じものの二重の定義の疑い）。**文字**：$\theta$ が二種類のテータの両方を指す。

## 読んだ範囲

| 対象 | 読み方 |
|---|---|
| `StandardDataNormalForm`（全部）、`StandardDataProducts` :440–640、`ThetaProducts` :395–485、`Exponent` :800–893 | 主張と証明 |
| `GaloisConjugation` :100–170、:245–460、`IntegralVacuum` :270–430、`LeastValuation` :591–690、`ShortVectors` :785–927、`Couplings` :630–660 | 主張と証明 |
| 出口の約 60 宣言、主な定義 15（`show_decl.py`） | 主張と docstring（定義は中身も） |
| 21 ファイル全部 | 冒頭の注釈と import、宣言の一覧 |
| `findings-thetalift-automorphicform-structure.md`、`findings-lattice-structure.md`、`code-quality.md` 7 節、`refactor-handoff.md` 候補 124〜127 | 全部または該当の節 |

## 1. 出口（Lean の形）

**読み方：主張を読んだ（表の宣言）。使い手の数は機械の集計（`folder_exports.py`）。**

### 1.1 使い手ごとの数

| 使い手 | 宣言 | 辺 | 主に使うもの |
|---|---:|---:|---|
| JetEstimates.Divisibility | 26 | 約 45 | E1・E2、`HasNormalForm`・`coupling`、`thetaProd`・`jetRing`、`standardData`、`jetScale` |
| JetEstimates.Sharpness | 約 45 | 約 95 | `LeastValLE` 一式、`IsCouplingFamily`・`powerDegree`、タイトフレーム（D の `levelFrame*` 5）、`IsResolutionProduct`、`hasNormalForm_atRoot` |
| JetEstimates.Size | 12 | 約 20 | `IsJetConjugation`・`exists_isJetConjugation`・`norm_map_intVacuum_le`、`IsVacuumCombination`、`normPreservingAut` |
| ThetaLift | 16 | 97 | `vacuumScale`、`intVacuum`、`standardData`、`integralAfter`、`jetScale`、`vacuumConjugateExponent`、`IsJetConjugation`（`PairLiftGaloisEquivariance`）、`pairWeil_mem_standardData` |
| LowerBound | 9 | 25 | `vacuumScale`、`intVacuum`、`exists_intVacuum_ne_zero`、`normPreservingAut`、`vacuumConjugateExponent` |
| UpperBound | 10 | 20 | `standardData`、`intVacuum`、`finHeisenbergOp_mem_standardData`、`isVacuumCombination_finHeisenbergOp` |
| PoincareMap | 3 | 14 | `withNumberedIntegralBasis`、`finAdeleVectorRepresentative(_spec)`。テータではない |

AutomorphicForm、Lattice、NumberTheory、GoodTwists、Exchange は使わない。

### 1.2 定義（式で）

**曲線の側**（P を取らない。$d$ は `PrimeSevenModEight`、$C$ は `CMLattice d`）：

| 定義 | 式 | 場所 |
|---|---|---|
| `C.thetaProd μ m` | $\Theta_{\mu,m}(z)=\prod_j\theta_C(\mu_jz)^{m_j}\in\mathbb C_p[[z]]$。$\mu_jz=\sum_x\mu_{jx}z_x$ | `Resolution:165` |
| `coupling pr e` | $\Gamma_e=\sum_{(\tau,i)}z_{\tau,i}^{p^e}z_{\mathrm{pr}_e\tau,i}$ | `NormalForm:39` |
| `HasNormalForm S pr ϖ λ F` | $\exists W\in\mathcal O[[z]]$ で $F(\varpi z)=W\exp\!\big(\tfrac{\varpi^{p+1}}p\sum_{e\in S}\sum_j\lambda_{ej}\Gamma_e^{p^j}\big)$ | `NormalForm:50` |
| `IsResolution u m` | $\sum_jm_j\,\Phi_x(u_j)\,\overline{\Phi_y(u_j)}=\delta_{xy}$。つまり $z=\sum_jm_j(u_j^\dagger z)u_j$ | `Resolution:59` |
| `C.LeastValLE μ m n ν r` | $\exists H_1,\dots,H_n\in\mathcal O[[y(\mu z)]]$、$\exists\alpha_c$ で、$\sum_c\alpha_c=\nu$ かつ $p^{-r}\le\prod_c\lvert\mathrm{coeff}_{\alpha_c}(H_c\Theta)\rvert$ | `LeastValuation:336` |
| `C.jetRing μ` | $\mathcal O[[y(\mu z)]]$、$\theta(\mu_iz)$、$g'(\mu_iz)$（$g=-\log\theta$）が生成する部分環 | `JetRing:46` |

**空間の側**（P と $s$ を取る。$E=K(\zeta_{q_1})$）：

| 定義 | 式 | 場所 |
|---|---|---|
| `jetScale` | $a_P=\mathrm{periodFactor}\cdot\sqrt{2\pi/\sqrt d}/\Omega_0$。$\mathrm{periodFactor}=\mathrm{vacuumRoot}/\mathrm{chowlaSelbergUnit}$ | `TightFrames:114` |
| `vacuumScale` | $c_P$ = `vacuumBoundConst_spec` の存在から `choose` したもの | `IntegralVacuum:407` |
| `intVacuum` | $\theta^\circ_V=c_P^{\,\#n}\cdot\mathrm{vac}_V$ | `:420` |
| `integralAfter δ S` | $\{x\in\mathbb A_f^n:\ \forall i,\ \forall w\in S,\ v_w(\delta x_i)\le1\}$ | `:425` |
| `standardData V δ` | $\mathrm{span}_{\mathcal O_{\iota_p}}\{\mathrm{finHeis}(x)\,\theta^\circ:\ x\in\mathrm{integralAfter}(\delta,\{w\mid p\})\}$ | `:432` |
| `IsVacuumCombination V B f` | $f=\sum_xr_x\,\mathrm{finHeis}(x)\theta^\circ$、$\forall\sigma,\ \sum\lvert\sigma r_x\rvert\le B$ | `VacuumCombinations:15` |
| `IsJetConjugation V σ t b L` | $\lvert t\rvert^2=1/\Omega$。$L$ は $\sigma$ 半線形で、平行移動を $b$ 倍し、$f$ の $a_P$ での jet の $\sigma$ 共役が $Lf$ の $t$ での jet | `GaloisConjugation:28` |
| `vacuumConjugateExponent` | $\texttt{constantBound}\cdot(q_1n+1)^2$ | `:402` |

### 1.3 主な定理

- **E1** `hasNormalForm_jetSeries_atRoot`（`StandardDataNormalForm:52`）。
  - 仮定：`V.IsStd`、$\chi_K(p)\ne1$、$f\in\mathrm{SD}_p(V,1)$、$\lVert\iota_pc\rVert\le1$、$\varpi^{q_p-1}=\pi_p\cdot(-u)^{-1}$。
  - 結論：$\lVert\varpi\rVert=p^{-\rho_p}$、かつ $\exists\lambda$ で `HasNormalForm` $(I_p^\circ,\mathrm{partner},\varpi,\lambda)$ が $\iota_p(\mathrm{jetSeries}(c\,a_P)f)$ について成り立つ。
- **E2** `exists_jetSeries_map_eq_thetaProd_pow_mul`（`StandardDataProducts:580`）。
  - 仮定：$\delta\ne0$、$\delta\bar\delta=N$、$f\in\mathrm{SD}_p(V,\delta)$。
  - 結論：$\exists$ 分解 $(u,m)$（$p$ の上で整）、$\exists H\in\mathcal O[[y(u^\dagger z)]]$ で
    $$\iota_p\,\mathrm{jetSeries}\big(\bar\delta\sqrt{2\pi/\sqrt d}/\Omega_0\big)f=\Theta_{u^\dagger,m}^{\,N}\cdot H .$$
- **E3** `hasNormalForm_atRoot`（`ThetaProducts:444`）：$p$ の上で整な分解 $u$ について、$\Theta_{u^\dagger,m}H$ は正規形を持つ。慣性的な $p$ では、奇数の $e$ の $\lambda_{e0}$ は単数。
- **E4** `leastValLE_six_of_isCouplingFamily`（`Couplings:620`）。慣性的な $p>2$、正規形、結合の族について
  $$\mathrm{val}_6(\nu)\le-\lvert j\rvert,\qquad \mathrm{val}_6(\nu)\le\gamma_p\lvert\nu\rvert-\lvert j\rvert-v(\nu'!)-v(\nu''!) .$$
- **E5** `leastValLE_of_unit_coefficients`：$\mathrm{val}_6(\nu)\le\gamma_p\lvert\nu\rvert-v(\nu!)$。
- **E6** `leastValLE_zero_of_span`：$\mathrm{val}_6(\nu)\le0$。
- **E7** `exists_isJetConjugation`：$\forall\sigma\in\mathrm{Gal}(\mathbb C/K)$、$\exists t,b,L$ で `IsJetConjugation`。
- **E8** `IsJetConjugation.norm_map_intVacuum_le`：$\lVert L\varrho(x)\omega(g)\theta^\circ\rVert\le\exp(\texttt{vacuumConjugateExponent})$。
- **E9** `exists_isResolutionProduct_of_isTightFrame`（`TightFrames:946`）：単項の切断をフレームに沿って引き戻した積は、$p$ で整な値を持つベクトルのテータ関数である。
- **E10（D）** `Data.levelFrame_spec`：長さ $M=p_0p_1$、重複度 $\ge6fb$ のタイトフレームがあり、各 $p$ で単数の線形形式を持つ。

## 2. 証明の骨組み

**読み方：E1・E2・E3・E5・E6・E7・E8 と、`vacuumBoundConst_spec` は証明を読んだ。E4・E9 と、`exists_isVacuumExpansion` の中の `resolutionProductReconstruction_spec` は主張だけ読んだ。**

| 出口 | 段 | 下の定理 | 局所／大域 |
|---|---|---|---|
| **E1** | 1 | E3（`hasNormalForm_atRoot`） | $p$ 進 |
| | 2 | E2（$N=1$） | — |
| | 3 | `isIntegralAbove_of_finiteImage_mem`（$p\nmid q_1$ のとき $\alpha$ は $p$ で単数） | 素点ごと |
| | 4 | `jetSeries_mul_eq_rescale`、`norm_iota_periodFactor_eq_one`、`HasNormalForm.rescale`（尺度 $c\cdot\mathrm{periodFactor}$ は整） | $p$ 進 |
| **E2** | 1 | `exists_isVacuumExpansion`：$\theta^\circ=\sum_ja_j\varrho(y_j)F$。$F$ はフレーム $w$（長さ $b^2$、$p\nmid b$）に沿った $\theta_C$ の分解積（主張だけ：`resolutionProductReconstruction_spec`、`intVacuum_eq_sum_of_fourierRepresentatives`） | 大域（フーリエ反転） |
| | 2 | `Submodule.span_induction`：各平行移動に、分母 $m$（$p\nmid m$）を取る（`rationalTranslationDenominator_spec`） | — |
| | 3 | `mem_thetaMultiples_of_jetSeries_eq_prod` ← `twistedTranslateThetaProdQuotient_spec`：$\delta$ 等分点での平行移動の積 $=\Theta^N\times$ 整 | 一つの曲線 |
| **E3** | 1 | `CMLattice.exponentAtRoot_spec`：$\theta_C(\varpi z)=W\exp(c_\varpi\Xi)$、$\Xi\equiv\sum\lambda_{ej}(z^{p^e}z)^{p^j}\pmod{\pi_p}$ | 一つの曲線、$p$ 進 |
| | 2 | `rescale_thetaProd_eq_mul_expSubst`（積への持ち上げ） | — |
| | 3 | `piPrimeInt_dvd_sum_linearSeries_sub_coupling`：$\sum_jm_j(u_j^\dagger z)^{p^e}(u_j^\dagger z)\equiv\Gamma_e\pmod{\pi_p}$（分解であることと、相手の置換 $\tau\mapsto-p^e\tau$） | $p$ 進 |
| | 4 | `HasNormalForm.of_dvd_sub`（$\pi_p$ を法として足りる） | — |
| E3 の段 1 の中 | — | 不分岐（慣性的）／分岐の二つに分ける：`inertExponentTsum_spec`、`ramifiedExponentTsum_spec`。その下は `negLogThetaFrobeniusQuotient_spec`（フロベニウス合同 $q_pg(z)-g(\pi_pz)\in\pi_p\mathcal O[[y]]$） | — |
| **E5** | — | `katz_divisibility_bound`：$p^{-n\gamma_p}\le\lvert n!\,\mathrm{coeff}_n(y^k)\rvert$。`sixSquareScales`（$\sum\delta_c^2=0$。$-1$ が $\mathbb Z_p$ の四平方和）で $\prod_c\Theta(\delta_cz)$ は単数。`leastValLE_of_rescale` | $p$ 進 |
| **E6** | — | `IsLowestTerm` の積：一つの複写で最低次の係数が単数。残りの五つは次数 0 | — |
| **E7** | — | `exists_isJetConjugate_translates`（`IntegralVacuum:748`。主張だけ）で $F$、$F'$、$B$ を得る。jet の写像の左逆で $L$ を作る（単射性は `eq_zero_of_jetSeries_eq_zero`）。`map_selfDualAddChar_of_isJetConjugate`（階数 1）と span induction | 大域 |
| **E8** | — | `exists_map_schrodingerOp`：$L\theta^\circ=a\cdot\omega\,\mathrm{vac}$。$\lvert a\rvert$ は `norm_dataInner_self_le` と `norm_gal_intVacuum_le` で抑える。`norm_omega_vac_le`（格子点の詰め込み `tsum_le_of_separated`） | アルキメデス |
| `vacuumBoundConst_spec` | — | 階数 1 のフーリエ展開。$\theta^\circ$ の値は、$\theta_C$ のねじれ点での値 $q_1^2$ 個の積（`norm_gal_torsion_value_le`） | — |

文献（Lean の注釈から）：
- `OneCurve`：Katz, *Divisibilities, congruences, and Cartier duality*（慣性的な $p$ での $\gamma_p$）。
- `Exponent`：Bannai–Kobayashi、Bannai–Kobayashi–Yasuda、Fujiwara。注釈は「使っていない」と書いている。
- `Scale`：Chowla–Selberg の公式（`CMLattice.chowla_selberg`）。
- `TightFrames`：Conway–Sloane 1989、Finis 2006、Mumford 1966（eutactic star、テータの同種の公式、ねじれ値での整性）。
- `Resolution`：Parseval frame。

**解釈（調査者の読み。自信は中くらい）**：
- $p$ 進の議論は全部、曲線の側にある。$\theta_C$ のフロベニウス合同 → 一変数の正規形 → 分解に沿った積の正規形、の順である。
- 空間の側は、アルキメデスの評価とガロアの作用だけを扱う。
- 橋 E2 は「標準データのテータ関数は、曲線のテータの積に分解する」というフーリエ反転の議論で、二つの側を結ぶ唯一の所である。

## 3. 主題の切れ目

**読み方：機械の集計（`cluster_deps.py`、自作の集計）と、冒頭の注釈。**

### 3.1 まとまり

| まとまり | ファイル | 行 | 宣言 | P | 主題 |
|---|---|---:|---:|---:|---|
| Θ1 曲線のテータの p 進 | `FrobeniusCongruence`、`Exponent`、`OneCurve` | 1,789 | 112 | 0 | フロベニウス合同、一変数の指数、Katz の限界 |
| Θ2 結合と正規形 | `NormalForm` | 442 | 33 | 0 | $\mathcal O$ 上の一般の冪級数。テータは出ない |
| Θ3 テータの積 | `Resolution`、`ThetaProducts`、`JetRing` | 900 | 44 | 7 | $\Theta_{\mu,m}$、分解、$p$ の上で整、積の正規形 |
| Θ4 最小付値 | `LeastValuation`、`Couplings` | 1,367 | 82 | 0 | $\mathrm{val}_6$ の評価 |
| Θ5 タイトフレーム | `ShortVectors` | 927 | 70 | 54（D 9） | 円分体 $E$ の算術。長さ $h$・$M$ のフレーム |
| Θ6 空間のテータ（尺度と分解積） | `TightFrames` | 982 | 53 | 45 | 周期の定数、線に沿った jet、`IsResolutionProduct` |
| Θ7 整な真空と標準データ | `IntegralVacuum`、`IntegralVacuumLattice`、`VacuumCombinations`、`StandardDataStability` | 1,054 | 64 | 60 | $\theta^\circ$、$\mathrm{SD}_p$、値の評価 |
| Θ8 橋 | `StandardDataProducts`、`StandardDataNormalForm`、`Scale` | 840 | 43 | 34 | E1・E2 |
| Θ9 ガロア共役 | `GaloisConjugation` | 462 | 18 | 15 | E7・E8 |
| Θ10 アデールの代表元 | `AdelicRepresentatives` | 90 | 7 | 0 | 一般。テータではない |

### 3.2 まとまりの間の辺（$A\to B$ は「$A$ が $B$ を使う」）

- 曲線の側：Θ3 → Θ1（7）、Θ2（8）。Θ4 → Θ1（8）、Θ2（11）、Θ3（24）。Θ1 → Θ3（2。`OneCurve` が一般の補題 `coeff_subst_linearSeries` を使う）。
- 空間の側：Θ5 → Θ6（10）。Θ7 → Θ6（34）、Θ10（3）。Θ9 → Θ5（2）、Θ6（10）、Θ7（7）。Θ6 → Θ10（5）。
- 橋：Θ8 → Θ3（32）、Θ6（24）、Θ7（27）、Θ5（19）、Θ1（1）、Θ2（2）、Θ10（3）。
- **曲線の側と空間の側の間は 0 本**。`FormalGroup/` → `Vacuum/` も 0 本。
- 逆向きは、`Vacuum/` → `FormalGroup/` の 38 本（`Scale` 3、`StandardDataNormalForm` 11、`StandardDataProducts` 20 ほか）。全部が橋から出る。

### 3.3 混ざったファイル、サブディレクトリとのずれ

| ファイル | 中身 |
|---|---|
| `TightFrames.lean`（53） | 周期の定数 18（`chowlaSelbergUnit`、`periodFactor`、`jetScale`、`vacuumRoot` の評価）、フレームの算術 10（`isTightFrame_pow` など）、線に沿った jet 7、分解積 `IsResolutionProduct` 約 18。名前の「タイトフレーム」は一部だけ |
| `IntegralVacuum.lean`（52） | `IsThetaProduct`（階数 1 の分解積）、真空の尺度、$\mathrm{SD}_p$ の定義、値の評価、ガロアの jet 共役 9（:568–790。使い手は `GaloisConjugation` だけ） |
| `ShortVectors.lean`（70） | P のフレーム 61 と、D の当てはめ 9 |
| `LeastValuation`・`OneCurve`・`ThetaProducts` | 一般の冪級数（21・12・5）と、テータ |
| `Exponent`・`FrobeniusCongruence` | $K$ の数論（$\pi_p$、`chiK`、`reducePiPrime`、約 20）と、$\theta_C$ |
| `Scale.lean`（4） | 一般の `jet_rescale`、空間の jet、数論 1、橋 1 |

サブディレクトリとのずれ：
- `FormalGroup/`：形式群そのものは `Lib.CM.FormalGroup` にある。中身は「$\theta_C$ とその積の $p$ 進の展開」。
- `Vacuum/`：真空のほかに、タイトフレーム、ガロア共役、アデールの代表元、曲線への橋が入っている。

## 4. 境目：上から降ろすもの、ここから出すもの

**読み方：主張の型の依存を機械で調べた（主張が ThetaFunction の対象を含み、自分のフォルダの対象を含まない宣言）。候補は主張を読んだ。**

### 4.1 上のフォルダから、ここへ降ろす

| 宣言 | 今 | 行き先の案 | 理由 |
|---|---|---|---|
| `CMLattice.norm_jet_thetaProd_pow_mul_le_one`、`norm_jet_le_one_of_pderiv_mem` | JetEstimates `Divisibility/ThetaProductJets`（58 行） | `JetRing` の隣 | 主張は $\Theta^N H$ の jet の整性だけ。`JetRing` の外の使い手は、このファイルだけ。逆に `JetRing` を JetEstimates へ上げる案もある（候補 124 の「jet そのもの」）。人の判断 |
| `CMLattice.thetaProd_smul`、`isIntegralAbove_of_isIntegral_mul` | JetEstimates `Sharpness/ResolutionForms` | `Resolution` | D なし。$\Theta$ と `IsIntegralAbove` だけの事実 |
| `Parameters.resolutionForms`（P） | 同上 | 橋 | $\mathrm{periodFactor}\cdot\overline{\tau(w_i)}$。フレームと周期の両方を使う |
| `Parameters.vacuumScale_pow_smul_vacuumDatum` | ThetaLift `VacuumDatumCombinations` | `VacuumCombinations` | $\theta^\circ$ と Lib の `vacuumDatum` だけ。**同じファイルの残り 6 は `Seesaw.IsAdmissibleCombination` を使うので降ろせない**（`isVacuumCombination_vacuumDatum` を降ろすと輪ができる。確かめた） |
| `Parameters.vacuumRoot`、`vacuumRoot_pow_numInfPlaces`、`norm_gal_vacuumRoot` | NumberTheory `Fields/WeilData` | 周期の定数（`periodFactor` の隣） | 使い手は ThetaFunction だけ（任意） |
| `torsionValueBound`、`vacuumBoundConst`、`cmCurve`、`cmPeriod` | Setting `CMConstants` | **動かせない** | `vacuumBoundConst` が `Setting.AdmissibleData` の `constantBound` に入っている。丸めを外して `constantBound` から抜けば、`torsionValueBound` は降ろせる |

境目の判断だけ残るもの（JetEstimates に置いたままでよい）：
- `Size/GaloisJetBounds.map_jet_eq_integral`（P だけ）。
- `Divisibility/VacuumJetBounds.norm_jet_jetSeries_le_one`・`_le_pow`。
- `MinorJetDivisibility.dvd_subst_coupling`（結合の一般の補題）。

ThetaLift・AutomorphicForm・Lattice・NumberTheory の主張は、ほかに ThetaFunction の対象だけでできたものを含まない。ThetaLift で ThetaFunction の対象を主張に含む宣言は、どれも `Kernel.raises`・`Seesaw.*`・`Data.*`・`DescentPair` も含む。

### 4.2 ここから外へ

| 宣言 | 数 | 行き先の案 |
|---|---:|---|
| `AdelicRepresentatives` | 7 | NumberTheory（アデール）。使い手は PoincareMap と、この中の `TightFrames`・`IntegralVacuum`・`StandardDataProducts` |
| `ShortVectors` の D の 9（`levelFrame*`、`shortPairedOrbit_spec`、`le_b_of_eq_dualResolutionFactor`、`hasLogUpper_pow_ceilLogQ₁`、`one_le_norm_phi_relDifferentGen`） | 9 | 使い手（`Sharpness/BoundAttained`）の D の当てはめの側 |
| 一般の冪級数（`NormalForm` の全部、`IsLowestTerm`・`copySubst`・`sixSquareScales`、`monomialCoeffMax`、`coeff_subst_linearSeries`） | 71 | 案では `ThetaFunction/General/`。Lib へ出す案もある |
| $K$ の数論（`ne_two_of_chiK_ne_one`、`norm_piPrime_le_*`、`chiK_eq_zero_of_ramified`、`reducePiPrime` など） | 約 20 | NumberTheory、または Lib `CM.FormalGroup.PrimeNotation` の隣（推測。動かして確かめてはいない） |
| `AutChar.HasWeight.norm_apply_detFin_eq_one`（`StandardDataStability:20`） | 1 | ヘッケ指標の事実。使い手は ThetaLift |
| 実数の算術 `exp_neg_pi_div_mul_sq_le`、`sqrt_mul_sq_add_le_of_le` | 2 | 証明の中の補題（7.2 (3)） |
| タイトフレームの P の部分（`ShortVectors` の 61 と `TightFrames` の 10） | 71 | NumberTheory へ出せる見込み。ただし `HasUnitLinearForm`・`unitLinearVector_spec` は `periodFactor` を使うので残す |

## 5. 一般性と D

**読み方：機械の集計（`data_dependence.py`。全 526 宣言を根にした）。仮定は主張を読んだ。**

| 段 | 宣言 | 内訳 |
|---|---:|---|
| ア（D も P も無い） | 311 | Θ1・Θ2・Θ4 の全部、Θ3 の大半、Θ10 |
| イ（P だけ） | 206 | 空間の側と橋 |
| ウ | 5 | `levelFrameIndex`・`Vector`・`Copies`・`levelUnitIndex`（定義）、`one_le_norm_phi_relDifferentGen`（主張はウ、証明はエ） |
| エ | 3 | `hasLogUpper_pow_ceilLogQ₁`、`le_b_of_eq_dualResolutionFactor`、`shortPairedOrbit_spec`（`logB` の大きさの条件） |
| オ | 1 | `levelFrame_spec`（`levelPrime_mem`：$M$ の大きさ） |

- **D の 9 は外へ出せる。**
  - 一般の形はもうある。`frameCopies_spec` は、$m\ge q_1h+R(q_1+h)$ から、長さ $m$・重複度 $\ge R$ のフレームを出す（P だけ）。`pairedOrbitLength_spec` も P だけ。
  - D の側で要るのは、$h\le b$、$q_1h+\lceil6fb\rceil(q_1+h)\le M$、$\sqrt d\le\lvert\tau(\delta_E)\rvert$ の三つの不等式の確認だけである。
- **仮定**：
  - 曲線の側：$d$（`PrimeSevenModEight d`）、$C$ : `CMLattice d`、素数 $p$、$\iota_p$、$\chi_K(p)\ne1$（E4 では慣性的で $p>2$）。
  - 空間の側：`Parameters`（$q_0$、$d$）、塔の指数 $s$（$E=K(\zeta_{q_1})$、$q_1=q_0\cdot\mathrm{towerDeg}\,s$）、ヴェイユのデータのイデール $\alpha$、`V.IsStd`、選んだ曲線 `cmCurve`・周期 $\Omega_0$。
- **より一般にできるか（推測）**：
  - 空間の側の定義が P から使うのは、体 $E$、ヴェイユのデータ、$\theta^\circ$ の尺度（`cmCurve` から）だけである。
  - 一般の CM 体とヴェイユのデータで述べる余地はある。ただし、7.2 の要求（D を外す）は、もう満たしている。
- 存在からの `choose`（7.3）：
  - `vacuumScale`（`vacuumBoundConst_spec` から）と `chowlaSelbergUnit`。
  - `vacuumScale` には、値の式の候補がある。使われていない `isVacuumScale_weilFourierCoefficient`（ゼロでないフーリエ係数）である。

## 6. 配置の案

**読み方：依存のデータの上で `layout_check.py --drop-shared-proofs --split` を使って確かめた。Lean では試していない。**

```
New/ThetaFunction/
  JetNormalForm.lean      出口（Divisibility）：hasNormalForm_jetSeries_atRoot、exists_jetSeries_map_eq_thetaProd_pow_mul、
                          norm_jet_thetaProd_pow_mul_le_one（JetEstimates から）
  LeastValuation.lean     出口（Sharpness）：leastValLE_six_of_isCouplingFamily、leastValLE_of_unit_coefficients、
                          leastValLE_zero_of_span
  GaloisConjugation.lean  出口（Size・ThetaLift）：exists_isJetConjugation、IsJetConjugation.norm_map_intVacuum_le
  IntegralVacuum.lean     出口：norm_ringEquiv_intVacuum_le、exists_intVacuum_ne_zero、pairWeil_mem_standardData、
                          isVacuumCombination_finHeisenbergOp、exists_isResolutionProduct_of_isTightFrame
  General/        D・P・テータなし（71）：Couplings（いまの NormalForm）、PowerSeries、Copies
  JetScale/       周期の定数（21）：chowlaSelbergUnit、areaScale、periodFactor、jetScale、vacuumRoot（NumberTheory から）
  TightFrames/    円分体のフレーム（71）：Basic（TightFrames から 10）、ShortVectors（P の部分）
  CurveTheta/     Θ1（100）：FrobeniusCongruence、Exponent、OneCurve
  ThetaProducts/  Θ3（42）：Resolution、ThetaProducts、JetRing
  LeastValuation/ Θ4（58）：LeastValuation、Couplings
  SpaceTheta/     Θ6・Θ7（76）：線に沿った jet、IsResolutionProduct、IsThetaProduct、θ°、標準データ、VacuumCombinations
  Galois/         Θ9＋IntegralVacuum のガロアの部分（25）
  Bridge/         Θ8（42）：StandardDataProducts、Scale、resolutionForms
  順：General < JetScale < TightFrames < CurveTheta < ThetaProducts < LeastValuation < SpaceTheta < Galois < Bridge < 直下
外へ：AdelicRepresentatives → NumberTheory、ShortVectors の D の 9 → JetEstimates/Sharpness（D の当てはめ）
```

確かめたこと（`layout-tf-exit.json`、`split-tf-exit.tsv`。106 宣言を動かす）：
- **逆向きの辺 0、分けた後のファイルの輪 0。**
- **独立の検査**：
  - {General, CurveTheta, ThetaProducts, LeastValuation} と {JetScale, TightFrames, SpaceTheta, Galois} の間は 0。
  - {Galois} と {Bridge} の間も 0。
- 分けない場合（ファイルの単位）の逆向きの辺は 8：`ShortVectors` → `TightFrames` が 7（`periodFactor`、`isTightFrame_pow` など）、`OneCurve` → `ThetaProducts` が 1。
- 動かした宣言の行き先：General 38、JetScale 21、TightFrames 10、Galois 9、D の当てはめ（Jet）9、出口 13、ThetaProducts 4、橋 1、SpaceTheta 1。
- 定義（`intVacuum`、`standardData`、`jetScale`、`thetaProd`、`LeastValLE`、`HasNormalForm`）は、中で使われる。だから直下の出口のファイルには置けず、サブディレクトリに残す。

## 7. 丸め、使われていない宣言、名前、文字

**読み方：丸めは証明を読んだ所（7.1 の上の 3 行）と、主張だけの所（残り）。使われていない宣言は機械の集計（`star_inequality` の閉包の外）。名前と文字は、主張と docstring を読んだ範囲。**

### 7.1 丸め（7.3.1）

| 宣言 | 丸める前 | 丸めた形 |
|---|---|---|
| `IsJetConjugation.norm_map_intVacuum_le`（`GaloisConjugation:416`） | $e^{Cq_1^2n}\cdot e^{(2d+6)(q_1n+1)^2}$ | $\exp(\texttt{constantBound}\,(q_1n+1)^2)$。$nq_1^2\le(q_1n+1)^2$ と、`constantBound` $\ge C+2d+6$＋非負の項で丸める |
| `norm_omega_vac_le`（:352） | $\lVert\theta f\rVert^2\le e^{\sqrt d(\dim+1)^2}e^{2\dim}e^{\dim}$ | $\exp((2d+6)(q_1n+1)^2)$。$\sqrt d\le d$、$\dim\le2q_1n$ を使う |
| `vacuumBounds_of_fourierExpansion`（`IntegralVacuum:288`）→ `IsVacuumScale`・`norm_gal_intVacuum_le` | $\#\Gamma\cdot e^{Mq_1^2}$、$\#\Gamma=(q_1^2)^f$、$M$ は `torsionValueBound` | $\exp((\lceil M\rceil+2)q_1^2)$。`vacuumBoundConst` $=\lceil M\rceil+2$ は Setting にある |
| `norm_phi_dualVector_le`、`ceilLogQ₁_le` | — | $\lvert\tau(e_i)\rvert\le d^jq_12^{q_0}$、$j\le q_0+3s+10$。丸めかどうかは、証明を読んでいない |
| D：`le_b_of_eq_dualResolutionFactor`、`hasLogUpper_pow_ceilLogQ₁`、`levelFrameCopies` | — | $h\le b$、$d^j\le b^{1/100}$、$\lceil6fb\rceil$（$6fb$ は Sharpness が要る数か、選んだ数か、確かめていない） |

### 7.2 使われていない宣言（使い手 0）

- `padicInt_sum_four_squares`（`LeastValuation:241`。$-1$ の版だけが使われる）。
- `Parameters.isVacuumScale_weilFourierCoefficient`（`IntegralVacuum:386`。`vacuumScale` の docstring が引いている）。
- `Parameters.isResolution_resolutionVectors_zeta_pow`（`StandardDataProducts:103`）。

使っていない import（宣言の辺で 0。推測）：`GaloisConjugation` の `New.Lattice.GradedLattices` と `New.NumberTheory.Fields.SplitLevel.SquarefreeIdeles`。前者は、候補 125 で `GradedLattices` を AutomorphicForm へ移すと、ThetaFunction → AutomorphicForm の向きの import になる。先に消す必要がある。

### 7.3 使い道・由来で付けた名前、中身と合わない名前

- フォルダ・ファイル：
  - `FormalGroup/`（形式群の理論ではない）、`Vacuum/`（橋とフレームを含む）。
  - `ShortVectors.lean`（中身はタイトフレーム）、`TightFrames.lean`（フレームは一部だけ）。
  - `OneCurve.lean`（中身は整な展開の微分と Katz の限界）、`Resolution.lean`（中心の定義 `thetaProd` が隠れる）、`StandardDataStability.lean`。
- 宣言：
  - `shortPairedOrbit_spec`、`levelFrame*`（D の $M$ から）、`dualResolutionFactor`（中身は長さ $h$）。
  - `katz_divisibility_bound`（主張はノルムの下界）、`chowlaSelbergUnit`（由来の名前）、`standardData`。
  - 自動の名前に `_new` が付いたインスタンスが 2 つ（`Exponent:613, 619`）。
- 紛らわしい組：
  - `Parameters.IsJetConjugation`（構造体）と Lib の `Space.IsJetConjugate`。
  - `IsThetaProduct`（`ζ^k/q₁` のフレーム、階数 1 の展開）と `IsResolutionProduct`（一般のフレーム）。前者は後者の特別な場合に見える（推測。7.4 の二重の定義の疑い）。

### 7.4 文字の重なり（7.5）

- $\theta$：曲線のテータ `C.θ`、空間のテータ汎関数 `V.θ`、$\theta^\circ$。`IntegralVacuum` では、三つが同じ所に出る。
- $\sigma$：$\mathrm{Gal}(\mathbb C/K)$ の元と、ワイエルシュトラスの σ 関数（`monomialSection` の $\theta^r(\sigma^2)^tG^u$）。
- $t$：2 ねじれ点 `C.t`、jet の尺度 $t$（`IsJetConjugation`）、単項式の指数 $(r,t,u)$。
- $b$：重さ `D.b`、有限アデール $b$（`IsJetConjugation`）、`squareFrameBase` $b$、尺度 $b$（`IsResolutionProduct`）。
- $M$：フレームの長さ、`torsionValueBound`、`D.M`、`norm_dataInner_self_le` の上界。
- $N$：$\delta\bar\delta$、`vacuumBounds…` の中の $q_1$、レベルの素数。
- $C$：`CMLattice`、`vacuumBoundConst`（`norm_map_intVacuum_le`）、`MvPowerSeries.C`。
- $D$：`Data`、単項式の次数 $D:X\to_0\mathbb N$、実数 $D=\dim+1$。
- $n$：階数の型、複写の数（`LeastValLE`）、微分の階数（Katz）。
- $\Phi$：CM 型の埋め込み、場所の添字の型（`NormalForm`）、`P.Φ s`。
- $c$：複写の添字、$c_\varpi$、スカラー、添字の型 $\Phi\times c$。
- $e$：$\Gamma_e$ の指数、レベル $e:\mathbb N^+$（`IsThetaProduct`）、`dualVector` $e_i$。
- $\delta$：$\mathcal O_K$ の元（レベル）と、尺度 $\delta_c$（`sixSquareScales`）。

## 確かでない所

- 証明を読んだのは 2 節の表の範囲だけ。
  - E4（結合の族）、E9（分解積）、`exists_isJetConjugate_translates`、`resolutionProductReconstruction_spec`、`intVacuum_eq_sum_of_fourierRepresentatives` は、主張だけ読んだ。
  - $\theta_C$ の定義（Lib）は読んでいない。docstring の「$t$ による σ のひねった平行移動を $\theta(0)=1$ に正規化」に従った。
- 「曲線の側と空間の側の間の辺は 0」「配置の案で逆向き 0・輪 0」は、宣言の依存のデータの上だけで確かめた。次の点は確かめていない：import の実際の変更、名前空間、`private`・インスタンス・`variable` の移動、Lean のビルド。
- 一般の冪級数 71 と $K$ の数論約 20 の切り出しは、宣言の名前と主張から選んだ。数論の補題を NumberTheory へ出す案は、layout で確かめていない（案では `General/` に入れた）。
- `IsThetaProduct` が `IsResolutionProduct` の特別な場合か、`norm_phi_dualVector_le`・`ceilLogQ₁_le` が丸めか、$6fb$ に意味があるかは、確かめていない。
- 使っていない import の判断は、宣言の辺が 0 であることだけによる。記法・インスタンスの探索で要る可能性は残る。
- 使い手の数は、移行の途中の印による。候補 124 の JetEstimates の移動は、この印ではまだ入っていない（`ThetaLift/HeckeValues/AlgebraicPartIntegrality` などは、もう ThetaLift にある）。
- `data_dependence.py` の既定の根（上界）の閉包に入る ThetaFunction の宣言は、全部ア・イだった。D の 9 は、上界の閉包の外にある（下界の Sharpness のため）。
