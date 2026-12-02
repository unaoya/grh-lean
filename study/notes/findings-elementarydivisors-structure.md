# 単因子の定理（ElementaryDivisors）の構造と配置：出口から

## 結論（25 行以内）
- 23 ファイル・482 宣言です（機械の集計で確かめました）。D を取る宣言は 0 です（`cluster_tiers.py` の集計）。このフォルダは「ヘッケ作用素を座標で書いた $A$ について、$p$ 進の余長の上界を出す」独立の定理で、数体も保型形式も出てきません。
- 出口は 20 宣言です。使い手は `AutomorphicForm.HeckeEdgeCoordinates`（20 宣言・27 辺）と `UpperBound…ExceptionalPrimes.MarkOperator`（`divisorConstant` と `IsLargeDegree` の 2 宣言・4 辺）です。主定理は `FrobeniusCycle.elementary_divisors` の 1 つで、残りは、主定理を当てはめるための設定（定義）と、橋渡しに使う小さな補題です。
- 狭い意味の「単因子の定理」（付値環の上の Hermite 形と Smith 形）は、このフォルダにはありません。`Lib`（`IsValuationPair.hermite`、`smith_normal_form`）と `New/Lattice/ValuationMatrices`、`Lattice/Colength` にあります。このフォルダは、それを一度使うだけです（`Edges.exists_originFunctions_factorization_det_dvd`）。残りは全部、ヘッケ作用素・ひねった対称冪・フロベニウスの話です。
- 上界 $c_{\rm div}+2Nc_0+\theta m$ は、三つの独立な部品から出ます。
  - $c_{\rm div}$：両端の行列の分解（`DeepForms`。深い形式の次元。重複度つきの零点定理）。
  - $2Nc_0$：真ん中の近似逆元（対の重さ $bb'=p^{Nc_0}$ と、平均の倍数 $p^{Nc_0}$。`Edges`・`AveragingMap`・シューア代数）。
  - $\theta m$：追加の生成元の数（`DefectCount`。根の補題、ピエリの錐の体積）。
- 丸めは四か所あります。
  1. 出口の定理は $c_{\rm div}+2Nc_0\le 3c_{\rm div}$ と丸めています（`elementary_divisors`）。丸めない形 `elementary_divisors_edgeHeckeOperator` はありますが、外に出ていません。
  2. $c_{\rm div}$ そのものが、証明の量 $Nn(\tfrac{1}{2P^{2r}}+\tfrac{r}{kP})$ を丸めた値です。
  3. 対の重さを、1 文字あたり指数 $k\log_pq$ から $k^2\log_pq$ に水増ししています（平均の側の指数とそろえるため）。
  4. 大きさの仮定 `IsLargeDegree` は、要る不等式をまとめて丸めた一つの条件です。
- 主題は 12 個のまとまりに分かれます。ファイルの単位で並べると、逆向きの辺が 3 か所・10 辺あります。原因は、主題の混ざった 3 ファイル（`EdgeHeckeOperator`、`LargeDegreeBounds`、`Edges`）です。
- 43 宣言を動かす配置の案を `layout_check.py` で確かめました。逆向きの辺は 0、独立の違反は 0、ファイルの間の輪も 0 です。
  - 案の形：一番上はゴールの 2 定理だけのファイルです。その下に Setting / Pairing / Pieri / DeepForms / BoundedDefect / Averaging / Factorization のサブディレクトリを置きます。三つの部品 DeepForms・BoundedDefect・Averaging は互いに独立です。
  - 一般の代数（140 宣言）は、このフォルダの何にも依存していません。基礎の側へ出せます。
- 依存の辺で見て消せる宣言はありません。辺が 0 のものは、自動生成か、`simp` で使う rfl の補題です。
- 使い道で付けた名前が多くあります（`FrobeniusCycle`、letter 系、edge 系、`Average`/`IsAverage`、`divisorConstant`、`IsLargeDegree` など）。文字の重なりもひどいです。$b$ が三通り、$D$ が五通り、$P$ が三通り、$m$ が四通りに使われています。

## 1. 出口
読み方：主張を読みました（`ElementaryDivisorTheorem`、`EdgeCoordinates`、`EdgeHeckeOperator` は証明まで読みました）。使い手の集計は機械の集計（`folder_exports.py`）です。

### 使い手ごとの出口
| 使い手 | 宣言（辺） |
|---|---|
| `AutomorphicForm.HeckeEdgeCoordinates`（27 辺） | `elementary_divisors`(1)、`EdgeCoordinates` と欄 `origin`・`originBasisChange`・`terminusBasisChange`・`transition`（各 1）、`edgeHeckeOperator`(1)・`edgeHeckeOperator_apply`(1)・`depthPower`(2)、`Exponents`(4)、`letterMatrix`(2)、`letterRep`(2)・`letterRep_apply`(1)、`deepIndicator`(2)、`diagonal_pow_depth`(1)、`finite_residueField`(1)、`IsLargeDegree`(1)・`.block_pos`(1)・`.two_mul_block_le`(1)、`divisorConstant`(1) |
| `UpperBound…ExceptionalPrimes.MarkOperator`（4 辺） | `divisorConstant`(2)、`IsLargeDegree`(2)。`IsLargeDegree` を組み立て、$3c_{\rm div}\le 12a\ell/(mp)$（`three_mul_divisorConstant_le`）と評価します |

### 設定の定義（式）
- **`FrobeniusCycle N W R`**（`NumberTheory/Fields/FrobeniusCycles.lean`。基礎の側）は、$p$ 素数、$f_0$、$\iota_s:W\to R$（$s\in\mathbb Z/N$）、偶奇 $\varepsilon_s$、$w\in R$ の組です。条件は次のとおりです。
  - $P=p^{f_0}\ge5$
  - $w^2=p$
  - $p\mid\iota_{s+1}(x)-\iota_s(x)^P$
  - $\varepsilon_{s+1}=\lnot\varepsilon_s$
  - $\#(W/\mathfrak m)=P^N=:q$

  使い手は、このフォルダのほかに `NumberTheory.Fields.MarkedPlaces` と `MarkOperator` です。
- **`letterMatrix`**：$g_s=\iota_s(g)$（偶）、$\iota_s((g^{-1})^{\mathsf T})$（奇）。
- **`Exponents N k n`** $=\mathrm{Exp}=(\mathbb Z/N\to\{\beta\in\mathbb N^k:|\beta|=n\})$。
- **`letterRep`**：$\rho_n(g)=\bigotimes_{s}\mathrm{Sym}^n(g_s)\in M_{\mathrm{Exp}}(R)$。
- **`deepIndicator`**：$\delta_r(b,s)=1$ となるのは、$\varepsilon_s$ が偶で $r\le b$ のとき、または奇で $b<r$ のときです。それ以外は $0$ です。
- **`depth`**：$\mathrm{depth}_r\beta=\sum_{(b,s)}\delta_r(b,s)\,\beta_s(b)$。
- **`diagonal_pow_depth`**：$\mathrm{diag}(t^{\mathrm{depth}_r\beta})_\beta=\bigotimes_s\mathrm{Sym}^n\bigl(\mathrm{diag}(t^{\delta_r(b,s)})_b\bigr)$。
- **`finite_residueField`**：$W/\mathfrak m$ は有限です。
- **`depthPower`** $=\mathrm{diag}(p^{\mathrm{depth}_r\beta})$。
- **`EdgeCoordinates W O k r X H`** は、写像 $o:X\times\mathrm{Cos}\to X$、$\gamma:X\times\mathrm{Cos}\to GL_k(W)$、$\eta:\mathrm{Cos}\to GL_k(W)$、$t:X\times\mathrm{Cos}\to GL_H(O)$ の組です。
  - 記号：$\mathrm{Cos}=GL_k(W)/\mathsf P_r$、$\mathsf P_r=\{g:g_{ij}\in\mathfrak m\ (i<r\le j)\}$（`parahoric W (twoBlock k r)`）。
  - 条件：$\eta(b)^{-1}\mathsf P_r=b$。また、$o(e)=o(e')$ かつ $\gamma(e)^{\mathsf T}(\gamma(e')^{\mathsf T})^{-1}\in\mathsf P_r$ なら $e=e'$。
- **`edgeHeckeOperator n J 𝓔`**（$J:I\simeq\mathrm{Exp}\times H$）：
  $(AF)(x)=\sum_{b\in\mathrm{Cos}}\bigl[(\rho_n(\gamma(x,b))\,\mathrm{diag}(p^{\mathrm{depth}_r})\,\rho_n(\eta(b)))^{\mathsf T}\otimes t(x,b)\bigr]_{J,J}\,F(o(x,b))$。
- **`IsLargeDegree k n r θ`**：$0<r$、$2r\le k$、$0<\theta\le1$、$n^4\le q$、$(Nk\log q/\theta)^5P^{3r}\le n$。
- **`divisorConstant N P k n r`** $=c_{\rm div}=Nn\bigl(P^{-2r}+r^2/(kP)\bigr)$。いまは `DeepForms.lean:743` にあります。
- **余長**（`Lattice/Colength`）：
  - `ColengthDvd M N z`：$\forall n,\ \Phi\in M^n,\ \exists m\in M_n(O),\ \det m\mid z,\ \forall i,\ \sum_k m_{ik}\Phi_k\in N$。
  - `IsOntoUpToColength p M m Y c`：$Y(M)\le M\ \wedge\ \exists l\in\mathbb N,\ l\le c\ \wedge\ \mathrm{ColengthDvd}\ M\ (Y(M)+p^mM)\ (p^l)$。

### 主定理
- **`elementary_divisors`**（`ElementaryDivisorTheorem.lean:530`）
  - 仮定：$O$ は標数 $0$ の付値整域で、$p$ は単元でない。`IsLargeDegree` が成り立つ。$f:(X\to I\to O)\to_O M$、$Y\circ f=f\circ A_J$。
  - 結論：$\mathrm{IsOntoUpToColength}\ p\ (\mathrm{range} f)\ m\ Y\ \bigl((3c_{\rm div}+\theta m)\,\#X\,\#I\bigr)$。
- **`elementary_divisors_edgeHeckeOperator`**（:476。外には出ていません）
  - 結論：$\mathrm{IsOntoUpToColength}\ p\ \top\ m\ A\ \bigl((c_{\rm div}+2Nc_0+\theta m)\,\#X\,\#(\mathrm{Exp}\times H)\bigr)$。
  - $c_0=$ `multinomialExponent k` $=k^2f_0N=k^2\log_pq$。

## 2. 主題の切れ目
読み方：機械の集計です（`cluster_deps.py`。表は新しく作った `study/tools/elementarydivisors-clusters.json`）。主題の名付けは、モジュールの説明（注釈）を読んで決めました。

| まとまり | ファイル | 行 | 宣言 |
|---|---|---:|---:|
| E0 設定（ひねった作用・深さ・欠損） | TwistingData | 449 | 40 |
| E1 大きさの仮定 | LargeDegreeBounds | 235 | 21 |
| E2 重さつきフィルター（一般） | WeightedPolynomialFiltrations | 216 | 18 |
| E3 レビのシューア代数と不変な平均（一般） | AdjointWeights, LocalPolynomialDensity, PolynomialConjugation, LeviSchurAlgebra, LargeWeightTrace, InvariantAverage, TensorProductFunctionals | 1261 | 85 |
| E4 ピエリの錐と層の体積（一般） | PieriCone, DegreeSlabEstimates | 644 | 28 |
| E5 根の補題（SL₂ の極値の項の欠損 ≤ 0） | RootSubstitutions, RootLemma | 942 | 83 |
| E6 欠損の小さい形式の次元（θ） | DefectLatticePoints, DefectCount | 865 | 33 |
| E7 深い形式の次元（$c_{\rm div}$） | DeepForms | 826 | 47 |
| E8 辺・中間の格子・対 | Edges | 593 | 30 |
| E9 平均化写像（$Nc_0$ と条件） | FrobeniusFactors, AveragingMap | 1313 | 59 |
| E10 辺の座標とヘッケ作用素 | EdgeCoordinates, EdgeHeckeOperator | 306 | 22 |
| E11 ゴール | ElementaryDivisorTheorem | 575 | 16 |

### まとまりの間の辺（使う側 → 使われる側）
| 使う側 | 使われる側（辺の数） |
|---|---|
| E1 | E0 5、**E7 1**（`divisorConstant`） |
| E5 | E0 33、E2 32 |
| E6 | E0 77、E2 17、E4 19、E5 1 |
| E7 | E0 58 |
| E8 | E0 88、E2 3、E3 4、**E5 2** |
| E9 | E0 85、E2 40、E3 45、E8 5 |
| E10 | E0 11、**E8 9** |
| E11 | E0 24、E1 19、E6 1、E7 6、E8 25、E9 2、E10 35 |

E2・E3・E4 は、フォルダの中の何も使っていません。

### 主題が混ざっているファイル（宣言ごとの辺で確かめました）
- **`Edges`** には三つの主題があります。
  - (i) 中間の格子と対：`depthScaling`、`allEdgesForms`、`IsEdgePairing`、`edgePairingWeights`
  - (ii) 両端の分解：`edgeRestriction`、`originFunctions`、`exists_originFunctions_factorization_det_dvd`
  - (iii) 「欠損が大きい項は $w^c$ で割れる」（479〜593 行）：`pow_add_dvd_of_le_defect`、`pow_dvd_letterRep_mulVec_of_mem_allEdgesForms`、`allEdgesForms_le_defectConditions`、`IsEdgeAdjointWeight.pow_dvd_pairing_letterRep`

  (iii) だけが根の補題（`RootLemma.mem_gaussFiltration_sub_defect_div_three`）を使います。
- **`EdgeCoordinates`**：一般のブロック行列（`regroup`、`edgewise`、`pairingMap`、`nearInverse` …の 9 宣言。`FrobeniusCycle` に触れません）と、構造体 `EdgeCoordinates` が同じファイルにあります。
- **`EdgeHeckeOperator`**：作用素の定義（出口）と、`Edges` を使う分解の補題（`transpose_mul_diagonal_mul`、`edgeHeckeOperator_regroup`）が同じファイルにあります。
- **`ElementaryDivisorTheorem`**：組み立ての 13 宣言、ゴールの 2 定理、`EdgeCoordinates.surjective_origin_originBasisChange`（座標の事実）が同じファイルにあります。
- **`DeepForms`**：`divisorConstant`（出口の定数）と、深い形式の数え上げが同じファイルにあります。
- **`TwistingData`**：設定の定義と、`FrobeniusCycle` だけについての事実（`one_lt_P`、`one_lt_q`、`frobenius_pow_congr`、`sqrtPrime_ne_zero`、`finite_residueField`、`p_dvd_embedding_of_mem_maximalIdeal`、`five_mul_P_pow_le_q`、`five_le_q`、`sum_P_pow_le`）が同じファイルにあります。同じ種類の事実はほかにもあります：`DeepForms.residue_eq_of_embedding_eq`・`evenLetterOffset`、`DefectLatticePoints.embedding_pow_q_pow`、`AveragingMap.average_degree_lt`（数の不等式だけ）。

## 3. 証明の骨組み
読み方：段 0〜2・4・5b は証明を読みました。段 3a は証明の一部（Smith 形を使う所）を読みました。5a・5c と、根の補題より下は、主張と注釈だけです。

| 段 | 宣言 | 主張（式） | 種類 |
|---|---|---|---|
| 0 | `elementary_divisors` | 段 1 を `IsOntoUpToColength.map_of_intertwines` で $f$ に沿って運び、$J$ で添字を付け替えます。$Nc_0\le c_{\rm div}$（`IsLargeDegree.mul_multinomialExponent_le_divisorConstant`）で $3c_{\rm div}$ に丸めます | 運ぶ・丸め |
| 1 | `elementary_divisors_edgeHeckeOperator` | $b,b'$ は `edgePairingWeights_spec` から取ります。$b$ 倍したベクトルの上で $A=\mathrm{Add}\circ\mathrm{Res}$（`edgeHeckeOperator_regroup`）。段 2 を `regroup` で運びます | ヘッケ |
| 2 | `colengthDvd_range_pairingMap_mul_edgeRestriction` | $\mathrm{Add}\cdot\mathrm{Res}=d'^{\mathsf T}(\mathrm{pairingMap}\,Q')\,Q\,d$。`colengthDvd_mul_mul_of_smul_top_le`（Lattice）で余長を足して、$l\le(c_{\rm div}+2Nc_0+\theta m)\,\#V\,\#\mathrm{Exp}$ を得ます | 組み立て |
| 3a | `exists_basis_det_dvd`（2 回）← `exists_originFunctions_factorization_det_dvd` | $Q\,d=\mathrm{Res}$、$RQ=1$、$\det d\mid w^{\#X\sum_{\delta<x}\dim\mathrm{deepForms}(\delta+1)}$。Smith 形（`exists_mul_inv_eq_mul_diagonal`）の各単因子 $t_i$ は $w^x$ を割ります。$t_j\nmid w^\delta$ となる列は、剰余体の上で $\mathrm{deepForms}(\delta+1)$ に入ります | **単因子（Smith 形）の当てはめ** |
| 3a′ | `sum_finrank_deepForms_le` ← `exists_monomialWeight_ge_of_mem_deepForms` | $\sum_{\delta<M}\dim\mathrm{deepForms}(\delta+1)\le c_{\rm div}\cdot\#\mathrm{Exp}$。零でない深い形式は、重さ $\ge\tau$ の単項式を持ちます（Lib の `le_maximumMonomialWeight_of_mem_vanishingIdeal_pow`。重複度つきの零点定理） | 対称冪・冪単根基 |
| 3b | `IsEdgeCondition.exists_finset_smul_top_le_range_sup_span` ← Lattice `exists_finset_card_le_smul_top_le_sup_span` | $p^{2Nc_0}O^{V\times\mathrm{Exp}}\le\mathrm{range}(\mathrm{pairingMap}\,Q'\cdot Q)+\mathrm{span}\,s$、$\#s\le\theta\,\#V\,\#\mathrm{Exp}$。下の補題は中山の補題と、直和因子を法とする単因子（Lattice）です | 単因子（一般）＋数え上げ |
| 3c | `IsEdgeCondition.pow_dvd_mul_sub_smul_one`、`pairingMap_mul_nearInverse_one` | $w^c\mid(\mathrm{Add}\cdot\mathrm{Inv}-p^{2Nc_0})_{ij}$、$\mathrm{Add}\cdot\mathrm{Inv}_1=p^{Nc_0}$ | 行列の計算 |
| 4 | `exists_edgeConditionData` | $C=\mathrm{defectConditions}\ (w^c)\ (3c^*)$、$S$ = 同じ条件を剰余体の上で $\bot$ にしたもの、$Av=$ `defectAverage`。精度は $c=5Nc_0$、$c^*=3kc$ | 組み立て |
| 5a | `defectAverage_spec` ← `invariantAverage_spec`（各文字） | $Av\,h\in C$。$\langle Av\,h,h'\rangle\equiv p^{Nc_0}\langle h,h'\rangle\bmod w^c$（$h'\in$ `allEdgesForms`）。各文字の平均の倍数は $p^{k^2f}$ | シューア代数・フロベニウス |
| 5b | `index_mul_finrank_defectConditions_le` ← `exists_defectSlabDegrees` | $[GL_k:\mathsf P_{a'}]\cdot\dim S\le(1+\theta)\,\#\mathrm{Exp}$（仮定 $8Nkt\,P^{2a'}\le\theta n$）。旗の数（`index_mul_relIndex_le`）、ピエリの錐の体積（`prod_mul_volume_real_inter_degreeSlab`）、層の体積を使います | ピエリ・体積 |
| 5b′ | `exists_coeff_ne_zero_weight_defectWeight_nonpos` ← `weight_defectWeight_nonpos_of_least` ← `defect_nonpos_of_extreme_term` ← `stepanov_count`（NumberTheory） | 極値の項の欠損は $\le 0$ | 根の補題 |
| 5c | `allEdgesForms_le_defectConditions` ← `pow_add_dvd_of_le_defect` ← `mem_gaussFiltration_sub_defect_div_three` | `allEdgesForms` の元で、欠損 $\ge3j$ の係数は $w^j$ で割れます | 根の補題の系 |

「単因子の定理」そのものに当たるのは、Lib の Hermite・Smith と、Lattice の `exists_mul_inv_eq_mul_diagonal`・`exists_elementary_divisors_mod_summand`・`colengthDvd_mul_mul_of_smul_top_le` です。このフォルダでは段 3a・3b がそれを使うだけです。

## 4. 一般性
読み方：機械の集計（主張の型に `FrobeniusCycle` が出るかどうか）と注釈です。

### 仮定
$W$ は局所環で剰余体は有限、$O$ は標数 $0$ の付値整域、$p$ は $O$ の単元でない、`IsLargeDegree`。離散付値は仮定しません（そのため余長は `ColengthDvd` で述べています）。

### 一般の代数（`FrobeniusCycle` に触れない 140 宣言）
- E2：フィルター
- E3：シューア代数・不変な平均。名前空間 `Average`
- E4：ピエリの錐・層
- `EdgeCoordinates` のブロック行列 9 宣言
- `DefectLatticePoints` の `residueExponent`・`powerPacking` ほか 8 宣言
- `FrobeniusFactors.rootVector`・`mul_adjugate_conj_mul`
- `RootLemma.shiftCoeff`
- `TwistingData.Exponents`・`defectThreshold`・`mul_sum_exponentOf`

名前空間 `FrobeniusCycle` にあるのに `T` を使わない宣言もあります：`entryRow`、`entryCol`、`shallowTranslation`（DeepForms）、`X_mem_gaussFiltration`（FrobeniusFactors）、`one_add_val_sub_one_sub`（TwistingData）、Lattice の `FrobeniusCycle.dvd_of_forall_dvd_mul_inv_apply`。

### 外から使うもの
- `New/Lattice`（89 辺）：`twoBlock`(39)、`ParahoricCosets`(18)、`Colength` の 6 宣言（`ColengthDvd`、`IsOntoUpToColength`、`colengthDvd_mul_mul_of_smul_top_le` など。ゴールだけが使います）、`ValuationMatrices`(8)、`rootSL`(8)、`FlagCount`(2)、`CoordinateRestriction`(1)。
- `New/NumberTheory`（831 辺）：ほぼ全部が `FrobeniusCycle` の欄と補題です（`FrobeniusCycle` 311、`.p` 86、`.P` 85 …）。ほかは `stepanov_count`、`det_X_pow_ne_zero`、`totalDegree_apply_le_of_isHomogeneous_X` の各 1 です。
- このフォルダだけが使う基礎の側のファイル：`Lattice.ValuationMatrices`、`Lattice.RootSubgroups`、`Lattice.CoordinateRestriction`、`NumberTheory.Polynomials.{MultiplicityCount, MonomialDeterminants, LinearSubstitutionDegree}`。基礎の側に置く方針なので、このままでよいです。

### 基礎の側へ移す候補
- `FrobeniusCycle` だけについての事実（2 節の一覧）→ `NumberTheory/Fields/FrobeniusCycles.lean`。`FrobeniusCycle` は `MarkedPlaces` が使うので、構造体をこのフォルダへ上げることはできません。
- 一般の代数 140 宣言 → 基礎の側（行き先の案は 6 節）。

## 5. 不等式
読み方：段 0〜2・3a′・5b は証明を読みました。`edgePairingWeights_spec` も証明を読みました。

| 項 | どこから | 実際の量 | 丸め |
|---|---|---|---|
| $c_{\rm div}$ | 3a を 2 回（$\det d,\det d'\mid w^{\#V\lfloor c_{\rm div}\#\mathrm{Exp}\rfloor}$。$w^2=p$ なので、合わせて $p^{\#V\lfloor\cdot\rfloor}$） | $\sum_\delta\dim\mathrm{deepForms}(\delta+1)\le\#\mathrm{Exp}\cdot\tfrac nk\sum_x\mathrm{cost}(x)$、$\sum_x\mathrm{cost}\le N(\tfrac{k}{2P^{2r}}+\tfrac rP)$ | `sum_deepIndicator_div_le` で $\tfrac12$ を捨て、$r\le r^2$ にしています。値は $Nn(P^{-2r}+r^2/(kP))$ |
| $2Nc_0$ の前半 $Nc_0$ | 対の重さ $b_\beta b'_\beta=p^{Nc_0}$（`edgePairingWeights_spec`） | 1 文字あたり、多項係数が $p^{k\log_pq}$ を割れば足ります（`adjointWeight_spec`） | $u=p^{(k-1)k f}$ を掛けて $k^2\log_pq$ に水増ししています。注釈によると、平均の指数とそろえるためです |
| $2Nc_0$ の後半 $Nc_0$ | 平均 $Av\equiv p^{Nc_0}$（各文字 $p^{k^2f}$。$k^2$ 個の行列成分の多項係数） | — | なし |
| $\theta m$ | 3b：$\#s\le\theta\,\#V\#\mathrm{Exp}$、生成元 1 個あたり $p^m$ | $\#E+\#s\le\#(H\times Ed)\dim S$ と $[GL:\mathsf P]\dim S\le(1+\theta)\#\mathrm{Exp}$ | $(1+\theta)$ は $e^x\le1+2x$ と $2NkE\le\theta n$ から出ます |
| $3c_{\rm div}$ | 段 0 | $c_{\rm div}+2Nc_0$ | $Nc_0\le c_{\rm div}$（$c_0P^{2r}\le n$ を使い、$r^2/(kP)$ の項を捨てます）。使い手 `MarkOperator` は、さらに $3c_{\rm div}\le12a\ell/(mp)$ と丸めます |

精度 $c=5Nc_0$ は $2\cdot(2Nc_0)+1\le c-1$ のために選んだ値で、結論の数には出ません。入るのは大きさの仮定（$c^*=3kc$）だけです。`IsLargeDegree` の $(\cdot)^5P^{3r}$ と $n^4\le q$ は、次の要る不等式をまとめた丸めた仮定です。
- `mul_degree_add_lt_P_pow`：$Nk(\ell+2)n+n+k<P^\ell$
- `degree_lt_q`
- `mul_defectThreshold_le_mul_degree`：$8Nkc^*P^{2r}\le\theta n$
- `multinomialExponent_mul_le_degree`

## 6. 配置の案
読み方：機械の集計です。`layout_check.py --split --drop-shared-proofs --decls` で確かめました。案は作業用のフォルダ `…/scratchpad/ed/plan.json` と `split.tsv`（43 宣言）にあります。

ファイルの単位のままだと、逆向きの辺は 10 です。
- Setting→Pairing 7（`EdgeHeckeOperator` の分解の補題）
- Setting→DeepForms 1（`divisorConstant`）
- Pairing→Pieri 2（`Edges.pow_add_dvd_of_le_defect`）

43 宣言を動かすと、**逆向き 0・独立の違反 0（DeepForms・BoundedDefect・Averaging）・ファイルの輪 0** になります。

| 下から | 置き場所 | 中身 |
|---|---|---|
| General（140） | 基礎の側へ。または `ElementaryDivisors/General/` | E2・E3・E4、ブロック行列 9 宣言（`EdgeCoordinates` から新しいファイル `BlockMatrices` へ） |
| Setting（75） | `Setting/` | TwistingData、LargeDegreeBounds（＋`divisorConstant`・`_nonneg` を DeepForms から）、`EdgeCoordinates`（構造体＋`surjective_origin_originBasisChange` を EDT から）、`EdgeHeckeOperator`（`depthPower`・`edgeHeckeOperator`・`_apply` だけ） |
| Pairing（28） | `Pairing/` | Edges の (i)(ii)、`OperatorFactorization`（`transpose_mul_diagonal_mul`、`edgeHeckeOperator_regroup`） |
| Pieri（87） | `Pieri/` | RootSubstitutions、RootLemma、`LargeDefectDivisibility`（Edges の (iii) の 4 宣言） |
| DeepForms（45）／BoundedDefect（33）／Averaging（59） | 互いに独立な三つのサブディレクトリ | DeepForms／DefectLatticePoints・DefectCount／FrobeniusFactors・AveragingMap |
| Factorization（13） | `Factorization/` | EDT の組み立て（`IsEdgeCondition` 一式、`exists_edgeConditionData`、`exists_basis_det_dvd`、近似逆元、`colengthDvd_range_…`） |
| Goal（2） | `ElementaryDivisorTheorem.lean`（一番上） | `elementary_divisors_edgeHeckeOperator`、`elementary_divisors` |

General の行き先は推測です。ブロック行列とフィルターは `New/LinearAlgebra` か `NumberTheory/Polynomials`、シューア代数は同じく基礎の側、ピエリの錐の体積はヤング図形に近い所（`YoungDiagram`？）が候補です。どれも Lib へは上げません。

依頼に足すとよいこと：
- ゴールで外に出す定理を、丸めない形 $c_{\rm div}+2Nc_0+\theta m$ にすること（$3c_{\rm div}$ は系にします）。主張が変わるので、`MarkOperator.three_mul_divisorConstant_le` に響きます。
- `IsEdgeCondition.pow_dvd_mul_sub_smul_one` が `hC` 全体を取っている所を、使う一つの性質だけに絞ること。

## 7. 使われていない宣言、使い道の名前、文字の重なり
読み方：機械の集計と、grep です。

**使われていない宣言**：依存の辺が 0 なのは 6 つです。
- 自動生成：`EdgeCoordinates.ctorIdx`、`RootAt.ctorIdx`、`rootVar_fst`（`@[simps]`）。
- `simp`/`simpa` で名前を挙げて使う rfl の補題：`regroup_apply`（`EdgeHeckeOperator:152,162`）、`tensorOrbit_apply`（`LeviSchurAlgebra:345`）。
- `RootAt.varX_snd`（`RootSubstitutions:89`）：`@[simp]` の rfl で、どこにも名前が出てきません。消せる候補はこれ 1 つだけですが、`simp` が暗に使っているかもしれません（ビルドで確かめる要あり）。

**使い道・由来で付けた名前**（直す候補）

| 今の名前 | 主張の数学 |
|---|---|
| `FrobeniusCycle` | 隣どうしが法 $p$ で $P$ 乗の関係にある環準同型の族（＋偶奇・$\sqrt p$） |
| `letterMatrix`、`letterRep`、`letterConj`、`substitutionLetterMatrix`、`RootAt.letter`、`evenLetterOffset`、`depthScalingLetter_dvd` | letter はテンソル因子の添字。$\rho_n=\bigotimes_s\mathrm{Sym}^n(g_s)$ |
| `IsEdgePairing`、`IsEdgeAdjointWeight`、`edgePairingWeights`、`IsEdgeCondition`、`exists_edgeConditionData`、`edgeRestriction`、`allEdgesForms`、`edgeHeckeOperator`、`EdgeCoordinates` | 反変な対角の対、すべての隣の中間の格子の共通部分、ヘッケ作用素の座標表示 |
| `Average.*`、`IsAverage`、`invariantAverage`、`defectAverage`、`partialAverage` | レビの共役で不変な、打ち切ったトレースの一次形式（群の平均ではない） |
| `divisorConstant` | $Nn(P^{-2r}+r^2/(kP))$（深い形式の次元の平均の上界） |
| `IsLargeDegree` | 大きさの条件の組 |
| `multinomialExponent` | $k^2f_0N$ |
| `congruencePrecision`、`defectThreshold` | $5Nc_0$、$3kc$ |
| `copyWeight`、`frobContraction`、`frobGenericMatrix`、`parityCofactor`、`exceptionalExponents`、`specializeShallow` | 注釈にある数学で言い直す |
| `elementary_divisors` | 結論は `IsOntoUpToColength` |
| `stepanov_count`（NumberTheory） | 重複度つきの根の数え上げ |

**文字の重なり**

| 文字 | 使われ方 |
|---|---|
| $b$ | 対の重さ $b,b'$（Edges ほか）／変数の添字 $b$ : Fin $k$（TwistingData ほか）／剰余類 $b\in\mathrm{Cos}$（`edgeHeckeOperator` の和）。同じ式の中で三つが出ます |
| $D$ | 次数の上界（`AveragingMap` の証明）、層の次数 $D:\mathbb Z/N\to\mathbb R$（DefectCount）、`depthScaling` の略（`EdgeHeckeOperator` の証明）、`D : RootAt`、床の値（EDT の証明）、外の `D : Data P` |
| $P$ | `T.P`、`pieriCone v P` の実数 $P$、`ValuationMatrices` の $P:GL_I(O)$、外の `Parameters P`（`HeckeEdgeCoordinates` では `{P : Parameters} … T.P`） |
| $m$ | 精度 $m$、$k=2r+m$（DeepForms）、$m=q^j$（DefectLatticePoints）、`allEdgesForms` の冪 $m$、外の `D.m` |
| $r$ | ブロックの大きさ $r:\mathbb N$、`defectAverage` の $r$ : Fin $k$（$=a+1$） |
| $q$ | 剰余体の元の数、`edgeHeckeOperator_regroup` の剰余類 $q$ |
| $n$ | 次数、`ColengthDvd` の族の数 $n$ |
| $J$ | $I\simeq\mathrm{Exp}\times H$、コピーの集合 $J$（AveragingMap）、イデアル $J$ |
| $I$ | 添字の集合、イデアル（`translatesIn`）、平均の形式（InvariantAverage） |
| $\rho$ | ひねった表現、重さ $\rho\in\mathbb Z^k$（InvariantAverage） |
| $E$ | 辺の型、$E=4tP^{2a'}$（DefectCount）、外の数体 `D.E` |
| $h$ | 形式、$h\in GL_k(W)$（FrobeniusFactors の注釈にも断り書き） |

ほかに `depthPower`（$p^{\mathrm{depth}}$）と `depthScaling`（$w^{\mathrm{depth}}$）は同じ対角行列の族で、`diagonal_pow_depth` の $t$ を変えたものです。

## 確かでない所
- 証明を読んでいないもの：RootLemma・RootSubstitutions・FrobeniusFactors・PieriCone・シューア代数の 7 ファイル・`DefectLatticePoints` の大部分。3 節・5 節のこれらの段は、主張と注釈によります。
- General の 140 宣言を基礎の側のどのフォルダへ出すかは、推測です。依存の向きの上では、どこへ出しても輪はできません。
- `RootAt.varX_snd` が本当に使われていないかは、ビルドで確かめていません。
- 対の重さの水増し（$k\to k^2$）を外せるかは、確かめていません。外すと、後半の $Nc_0$ と指数がずれます。`pairing_mul_eq_pow_mul_dotProduct` と近似逆元の式が、二つの指数が等しいことを使っているかもしれません。
- `layout_check.py` が確かめたのは宣言の依存だけです。新しいファイル（`BlockMatrices`、`OperatorFactorization`、`LargeDefectDivisibility`、`NearInverse`）の import と、`variable`・`section` の切り方は確かめていません。
- 文書 `study/notes/mainInequality.tex` の単因子の章に、古い所を見つけました（直していません）。
  - `\leanhead` の行番号が古い：`elementary_divisors` は 530 行（文書は 473 行）、`divisorConstant` は `DeepForms.lean:743`（文書は 780 行）。
  - 定義の $\#(W/\mathfrak m)=P^p_N$ は、$P^N$ の誤記と思われます。
  - 「どの補題にも出てくる任意の引数を一つ持つ」は、候補 108 で消えた `ops` のことと思われます。いまの主張にはありません。
  - `ElementaryDivisorTheorem` のモジュールの注釈が、古い名前 `New.FrobeniusCycle.IsLargeDegree.exists_basis_det_dvd` を引いています（いまは `FrobeniusCycle.exists_basis_det_dvd`）。

作ったファイル：
- `/Users/sugakubunka/LEAN_Projects/grh-lean/study/tools/elementarydivisors-clusters.json`
- 作業用：`/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/ed/plan.json`、`/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/ed/split.tsv`、ほか一回限りの集計スクリプト。
