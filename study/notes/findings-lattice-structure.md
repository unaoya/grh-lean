# 格子（Lattice）の構造と配置、高さと指数の使われ方：出口から

## 結論（30 行以内）
- `New/Lattice`（20 ファイル、309 宣言）は、互いに依存しない主題 6 つの寄せ集めである。主題の間の辺は 2 種類しかない。ひねった格子 → 高さ（74 本）と、ひねった格子 → 余長（1 本）である。
- 主題は次の 6 つ。
  1. 高さと積公式（L1）
  2. ひねった格子の指数と余体積（L2）
  3. 余長と付値環上の行列（L3）
  4. 放物的部分群の剰余類（L4）
  5. 次数付きエルミート格子（シーソー用、L5）
  6. 数体上の部分格子の数え上げ（ジーゲルの補題、L6）
- 主不等式と定理 C に効くのは L1 と L2 だけである。L3 は UpperBound、ElementaryDivisors、AutomorphicForm が使う。L4 は ElementaryDivisors と AutomorphicForm、L5 は ThetaLift、UpperBound、AutomorphicForm、BesselPoincare、L6 は PoincareMap だけが使う。
- 乗数 $H$ が $\ne1$ になる所は、`HeightLe.of_mul_le` の 3 か所だけである。
  - $\det(\mathrm{pr}\,U_1)$：持ち上げ一本の比較の行列式で、ひねらない側。
  - $c_0\bar c_0$：試験形式の定数。
  - $\mathrm{integralAlgebraicPart}/\|\varphi\|^2$：一つの数の分母を払うもの。族は定数。
- ほかの作り方はすべて $H=1$ である（`of_le` を使う所と、空の積）。
- 持ち上げ一本の費用（`heightLe_liftDeterminant_ratio`）の乗数は $H_j=\det(\mathrm{pr}\,U^{(j)}_1)\cdot\bigl(\prod_{a\in A}\mathrm{mult}_a\,c_{0,a}\bar c_{0,a}\bigr)^{2d}$ である。どの因子も $\iota$ にも、ひねりの族 $\theta$ にもよらない。
  - ひねりに依存する因子（$\det \mathrm{pr}\,U_{\xi_\iota^j}$、$\rho_\iota$、試験形式との対）には、自分の $\iota$ での $p$ 進の評価しか無い。無限素点の評価は、共通の $H$ にだけ付く。
  - これが「族の高さ」と「共通の $H$」を本当に要る理由である。
- 積公式の補題は、$H$ を一つの数 $H\cdot\mathrm{Gram}(1)$ の積公式にだけ使う。素数 $p$ ごとの評価は、$p$ の上のすべての $\iota$ で一様である必要がある（ノルムを、$\bar{\mathbb Q}_p$ へのすべての埋め込みで抑えるため）。
- `HeightLe` を分解するのは `Heights.lean` の中だけである。外の 12 ファイルは API（`of_le`、`of_mul_le`、`mono`、`mul`、`prod`、`pow`、…）だけを使う。定義を変えても、主張の形を保てば `Heights.lean` で閉じる。
- 指数は 1 本道である。
  - 作るのは定理 A(b) だけ：`indexAtLe_of_colengthDvd` → `indexAtLe_card_mul` → `signedIndexAtLe_of_zpow_smul`。
  - 使うのは積公式の補題だけで、$\iota$ と $\bar\iota$ の両方で使う。
  - 行列は $u=p^{-g_p}\cdot\mathrm{blockdiag}_{s\in t}(u_s)$ で、$u_s$ は余長の述語 `ColengthDvd` から出る。
- 配置の案（ゴールは `TwistedLattice.lean`。下位は `TwistedLattice/`、`Heights/`、`Colength`、`Parahoric/`、`Graded/`、`AdelicMatrices/`、`Sublattices/`）を `layout_check.py` で確かめた。逆向きの辺 0、独立の違反 0、輪 0。
- 外へ移す候補：
  - `ValuationMatrices`、`CoordinateRestriction` → `New/LinearAlgebra`。
  - 高さと `PrimePadicIso` → `New/NumberTheory`（任意）。
  - `StandardLines` にある `Seesaw.IsSplitSquarefree.*` の補題 2 つ → NumberTheory。
- 使われていない宣言は、実質 8 つある（6 つ＋それだけが使う 2 つ）。丸めた数は、このフォルダには実質無い。

---

## 1. 出口
読み方：使い手は機械の集計（`folder_exports.py`、`depgraph`）。式は主張を読んだ。

### 使い手ごと（宣言の辺、使う宣言の数）
| 使い手 | 辺 | 宣言 | 主に使うもの |
|---|---:|---:|---|
| PoincareMap | 283 | 49 | L6：`finAdeleMatrix`（94）、`discriminant`、`saturatedLattice`、`IsLatticeOfRank`、`sublatticeBasis`、`siegel` 系。L5 の一部：`isIntMatrix_scaleAt_*` |
| ElementaryDivisors | 89 | 21 | L4：`twoBlock`、`ParahoricCosets`、`rootSL`。L3：`ColengthDvd`、`IsOntoUpToColength`、ValuationMatrices の補題 |
| LowerBound | 88 | 22 | L1：`HeightLe` とその計算、`PrimePadicIso`。L2：`volume`、`CovolumeLe`、`SignedIndexAtLe`、積公式の補題 |
| ThetaLift | 66 | 19 | L5：`zeroTermFinAt`、`isotropicBasisFin`、`SpansLattice`。L2：`TwistedLattice`、`integralVectors`、`PrimePadicIso.place/integers/conj` |
| UpperBound | 64 | 29 | L3：`ColengthDvd`。L2：`IndexAtLe`、`SignedIndexAtLe` の作り方。L5：Sandwich 系 |
| AutomorphicForm | 55 | 19 | L5：`gradedLatticeBasis`、`gradedGramFrame`。L4。L3：`ColengthDvd` |
| GoodTwists | 23 | 5 | `PrimePadicIso`、`HeightLe.of_le` |
| MainInequality | 8 | 8 | `CovolumeLe`、`covolumeLe_of_normSqAt_le`、`SignedIndexAtLe(.mono)`、`normSqAt`、`PrimePadicIso.integers` |
| BesselPoincare | 4 | 3 | `gradedLatticeBasis`、`gradedGramFrame(_spec)`（背景の一覧に無かった使い手） |

外から使われる宣言は 132 ある。$D$ を取る宣言は 0（grep で `Data` を取る宣言が無いことを確かめた）。

### 主な定義（Lean の形）
- `PrimePadicIso`：構造体。欄は `prime : Nat.Primes` と `iso : ℂ ≃+* PadicAlgCl prime`。
  - `ι.place := ⟨complexToCp ι.iso⟩`
  - `ι.integers` $=\{x:\|\iota x\|\le1\}$（付値の部分環）
  - `ι.conj := ⟨ι.prime, starRingAut.trans ι.iso⟩`、つまり $\bar\iota(z)=\iota(\bar z)$
- `HeightLe c y`（$y:\mathrm{PrimePadicIso}\to\mathbb C$）：
  $\exists H\ne0,\ \alpha,\ h:\mathbb N\to\mathbb R,\ (\forall p,\ h_p\ge0)\ \wedge\ \forall\sigma,\ |\sigma H|\le e^\alpha\ \wedge\ \forall\iota,\ \|\iota(H y_\iota)\|\le p^{h_p}\ \wedge\ \forall T\ (\text{素数の有限集合}),\ \alpha+\sum_{p\in T}h_p\log p\le c$
- `TwistedLattice V T`（`[One T]`）の欄：
  - `Space : T → Type`、`[NormedAddCommGroup]`、`[InnerProductSpace ℂ]`
  - `lift ξ : V →ₗ[ℂ] Space ξ`（$\Theta_\xi$）
  - `IsAllowed : ℕ → T → Prop`
  - `lattice ξ ι : Submodule ι.integers (Space ξ)`
  - `norm_inner_le_one`：`IsAllowed ι.prime ξ` → $\forall\varphi\in\mathrm{lattice}\,\xi\,\bar\iota,\ \forall\varphi'\in\mathrm{lattice}\,\xi\,\iota,\ \|\iota\langle\varphi,\varphi'\rangle\|\le1$
  - `Coord : Type`、`[Fintype Coord]`、`coord : Space 1 →ₗ (Coord → ℂ)`
  - `gramMatrix : Matrix Coord Coord ℚ`、`posDef_gramMatrix`
  - `inner_eq`：$\langle\varphi,\varphi'\rangle=\overline{c(\varphi)}^{\,t}G\,c(\varphi')$
- `integralVectors L ι` $=\bigcap_{\xi:\ \mathrm{IsAllowed}\ p\ \xi}\Theta_\xi^{-1}(\mathrm{lattice}\,\xi\,\iota)$（$\mathcal O_\iota$ 加群）。
- `normSqAt y σ` $=\mathrm{Re}\bigl(\overline{\sigma c(\Theta_1y)}^{\,t}G\,\sigma c(\Theta_1 y)\bigr)$。
- `CovolumeLe y c`：$\forall\sigma,\ |\det \mathrm{formGram}(G,\ \sigma c(\Theta_1 y_i))|\le e^c$。
- `volume ξ` $=(\Theta_\xi).\mathrm{normDet}^2$。$Z(\xi)=\det(\Theta_\xi^*\Theta_\xi)$ に当たる。
- `IndexAtLe ι y a`：$\exists u\in M_S(\mathcal O_\iota),\ p^{-a}\le\|\iota\det u\|\ \wedge\ \forall i,\ \sum_k u_{ik}y_k\in\mathcal T_\iota$。構造体 `MapsIntoSubmoduleWithDetNormBound` を経由する。
- `SignedIndexAtLe ι y a`：同じ形で $u\in M_S(\mathbb C)$。$a<0$ も許す。
- `ColengthDvd M N z`：$\forall n,\ \forall\Phi:\mathrm{Fin}\,n\to M,\ \exists m\in M_n(O),\ \det m\mid z\ \wedge\ \forall i,\ \sum_k m_{ik}\Phi_k\in N$。
- `ParahoricCosets W k r` $=GL_k(W)/\mathrm{parahoric}(\mathrm{twoBlock}\,k\,r)$。
- L6 の定義：
  - `finAdeleMatrix M = M.map (↑)`
  - `IsLatticeOfRank r L`：$\exists x\in M_{\kappa\times r}(E),\ a\in GL_r(\mathbb A_f)$ で、$x$ に左逆があり、$\mathrm{colLattice}(x a)=L$
  - `discriminant r L` $=\inf\sqrt{\mathrm{genIndex}\det((xa)^*(xa))}$
  - `sublatticeDiscriminant hLH V` $=\sqrt{\mathrm{genIndex}\det(m^*m)}$（$m$ = `sublatticeBasis`）

### 主な定理（Lean の形）
- **積公式の補題** `TwistedLattice.covolume_add_index_nonneg_of_signedIndexAtLe`。
  - 仮定：
    - $\Theta_\xi$ は単射で、$y\sqcup z$ は一次独立、$\dim V=n+n'$。
    - $\theta:\mathrm{PrimePadicIso}\to T$ は `IsAllowed`。
    - `CovolumeLe y c`。
    - $\forall\iota$、`SignedIndexAtLe ι y (e p)`。$S\subseteq U$ である素数の有限集合 $U$ について $\sum_{p\in U}e_p\log p\le\delta$。
    - $\gamma_\xi\ne0$ で $\gamma_\xi\Theta_\xi z_i\in\mathrm{lattice}\,\xi\,\iota$。
    - `normSqAt (z i) σ ≤ exp b_short`。
    - `HeightLe b_denom (|γ(θι)|²)⁻¹` と `HeightLe b_volume (Z(1)/Z(θι))`。
  - 結論：$0\le c+2\delta+n'(b_{short}+b_{denom})+b_{volume}$。
- **アダマールの評価** `covolumeLe_of_normSqAt_le`：$(\forall i\,\sigma,\ \mathrm{normSqAt}(z_i,\sigma)\le e^h)\Rightarrow$ `CovolumeLe z (n h)`。
  - フィッシャーと合わせた形が `CovolumeLe.sumElim`（内部だけで使う）。結論は `CovolumeLe (y ⊔ z) (c + n h)`。
- **ジーゲルの補題** `Filling.siegel_lemma`：余次元 $s$ の $T\subseteq E^\kappa$ について、$\exists X\in M_{s\times\kappa}(E)$ で次が成り立つ。
  - (a) $\ker \bar X^{t}=T$
  - (b) $X_i\in$ 格子、$X_i\ne0$
  - (c) $(\prod_i\|X_i\|)^{2f}\le(8fs\,\mathrm{rd})^{fs}\,d(T)$
- **判別式の和** `tsum_sublatticeDiscriminant_inv_le`：$\sum_T d(T)^{-(\#\kappa+1)}\le(200 f\#\kappa\,\mathrm{rd})^{f(\#\kappa+1)s}$。ここで $200=5^2\cdot8$ は等式で合わせたもの。
- `IsLatticeOfRank.tsum_submoduleIndex_inv_pow_le`：$\sum_{M\le L}[L:M]^{-(r+\mu)}\le\zeta_{\hat O}(\mu)^r$。
- `sublatticeDiscriminant_mul_index_sq_le`：$(\delta\,i)^2\le[\det x^*x]\,[\det w]^2$、$\delta>0$、$i\ge1$。
- `one_le_sublatticeDiscriminant`。

## 2. 主題の切れ目
読み方：機械の集計（`cluster_deps.py`。表は新しく作った `study/tools/lattice-clusters.json`）と、ファイル冒頭の注釈。

| まとまり | ファイル | 行 | 宣言 | 数学の主題 |
|---|---|---:|---:|---|
| L1 高さと積公式 | Heights、Heights/ModulusPowers | 294 | 18 | 素点ごとの族の高さ、$\mathbb Q$ の積公式 |
| L2 ひねった格子 | TwistedLatticeIndex、TwistedLattice | 548 | 50 | 指数・余体積・$Z(\xi)$・積公式の補題 |
| L3 余長と付値の行列 | Colength、ValuationMatrices、CoordinateRestriction | 638 | 32 | 余長の述語、エルミート標準形・スミス標準形 |
| L4 放物的剰余類 | ParahoricCosets、RootSubgroups、FlagCount | 156 | 7 | 2 ブロックのパラホリック、旗の数 |
| L5 次数付き格子 | GradedLattices、StandardLines、Sandwich、GluedLevel、FiniteZeroTermLattice、Frequency、IntegralMatrixScaling | 2081 | 94 | シーソー用の格子の点と定数項 |
| L6 部分格子の数え上げ | Sublattices/（AdelicMatrices、SiegelLemma、Discriminants） | 1736 | 108 | ジーゲルの補題、判別式、ゼータ型の和 |

### まとまりの間の辺
- L2 → L1：74 本。
- L2 → L3：1 本（`indexAtLe_of_colengthDvd` → `ColengthDvd`）。
- ほかは 0。

### ファイルの間の辺（宣言の単位）
- Heights.ModulusPowers → Heights：12
- TwistedLattice → TwistedLatticeIndex：95、→ Heights：13
- TwistedLatticeIndex → Heights：61、→ Colength：1
- StandardLines → GradedLattices：17
- Sandwich → GradedLattices：2、→ StandardLines：2
- GluedLevel → GradedLattices：5、→ IntegralMatrixScaling：1
- Frequency → FiniteZeroTermLattice：8
- FlagCount → ParahoricCosets：1
- Sublattices：Discriminants → SiegelLemma：31、→ AdelicMatrices：20。SiegelLemma → AdelicMatrices：16。

### いまの配置とのずれ（事実）
- L5 は、中で二つに切れている。
  - {GradedLattices、StandardLines、Sandwich、GluedLevel} と {FiniteZeroTermLattice、Frequency} の間に辺が無い。
- 使っていない import がある。
  - Frequency は約 35 のモジュールを import するが、宣言を使うのは FiniteZeroTermLattice だけである。GradedLattices、IntegralMatrixScaling、New.NumberTheory の宣言は使っていない。
  - ValuationMatrices は Colength を import するが、宣言は使っていない。
- 構造体 `TwistedLattice` は `TwistedLatticeIndex.lean` にある。ファイル名と中身が合わない。
- `PrimePadicIso` の数論の補助（`place`、`integers`、`conj`、`norm_place`、`inv_pow_le_norm_of_dvd`）も `TwistedLatticeIndex.lean` にある。AutomorphicForm、UpperBound、ThetaLift が直接使っている。
- 積公式の部分（`log_product_formula`、`nonneg_of_norm_le_of_sum_mul_log_le`、`neg_le_of_norm_map_le_mul_of_local_norm_le`）は Heights にあり、使うのは TwistedLattice だけである。
- `IntegralMatrixScaling`（名前空間 `Filling`、有限アデールの行列の整性）は直下にある。主題は `Sublattices/AdelicMatrices` と同じである。
- `Sublattices/AdelicMatrices` の `finAdeleMatrix` は、PoincareMap が直接 94 本使う。部分格子の主題より下の、共通の部品である。

## 3. 高さの使われ方（論点の材料）
読み方：証明を読んだ。対象は Heights.lean、ModulusPowers、TwistedLattice の積公式の補題、LowerBound の LiftDeterminantHeight、ChainDeterminantHeight、HeckeValues/InverseRatioHeight、HeckeValues/UntwistedLiftNormHeight、Chain/Moduli（該当部）、RallisProductDeterminant（該当部）、AuxiliaryFormSpanning（該当部）、TheoremC、TwistRatios/TwistedValueHeightBound、GoodTwists/RegularFamily。OperatorHeight は主張だけ読んだ。

### 高さの計算の補題（Heights.lean）
| 補題 | $H$ の扱い | 外の使用 |
|---|---|---:|
| `of_mul_le` | $H$ を渡す。局所は $\|\iota(Hy_\iota)\|\le e^{e_p}$（$e_p$ は対数の尺度で、符号は任意）。$h_p=(e_p)^+/\log p$ に直す | 3 |
| `of_le` | $H=1$、$\alpha=0$ | 2 |
| `mono` | $H$ はそのまま。$\|\iota y'_\iota\|\le\|\iota y_\iota\|$ と $c\le c'$ | 7 |
| `mul` | $H H'$、$\alpha+\alpha'$、$h+h'$ | 4 |
| `prod` | $\prod H_i$（空の積は `of_le` で $H=1$） | 3 |
| `pow` | $H^n$ | 5 |
| `rpow_mul` | $H$ はそのまま。$N_\iota^{e_\iota}$（$p$ と素）を掛ける | 内部 |
| `of_eq_zpow_mul_of_coprime`（ModulusPowers） | $H$ はそのまま（`mono`） | 1 |
| `inv_rpow_mul_prod`（ModulusPowers） | `prod` と `rpow_mul` を合わせたもの | 1 |
| `neg_le_of_norm_map_le_mul_of_local_norm_le` | 使う側：$H\cdot z$ に積公式をかける | TwistedLattice だけ |

### 作る所ごとの乗数 $H$
| 作る所（ファイル） | 族 $y_\iota$ | $H$ | 無限素点 $\alpha$ | 有限素点 |
|---|---|---|---|---|
| `HasSmallRatios.height_le`（GoodTwists/RegularFamily） | 分岐する対の $L$ 値の比の逆数（$(\theta\iota)^j$ で） | **1**（`of_le`） | 0 | $e_p$ = `regularRatioLogBound p` |
| `heightLe_inv_ratio` の中の `h_proj`（InverseRatioHeight） | $\langle\mathrm{pr}\,\Xi_\iota,\mathrm{pr}\,\Xi'_\iota\rangle$ | **1**（`of_le`） | 0 | `regularDenominatorBound p` |
| `heightLe_norm_normalizedPairLift_sq`（UntwistedLiftNormHeight） | 定数の族 $\|\varphi\|^2$（ひねらない持ち上げ） | **$\mathrm{mult}=\mathrm{integralAlgebraicPart}(q)/\|\varphi\|^2$**（$q$ は空の行の対） | $x^{33}+8f-\sum_\tau\mathrm{jetSize}$ | $e=0$（$H y=$ `integralAlgebraicPart` は、どの素点でも整） |
| `heightLe_inv_ratio` の中の `h_pair` | $\rho_\iota^2/(\langle\Xi_\iota,\varphi_\iota\rangle\langle\varphi_\iota,\Xi'_\iota\rangle)$ | **$c_0\bar c_0$**（試験形式の定数。主な対 $a$ と $q_2$ で決まり、$\iota$ によらない） | $2(fmb/k+3x^{34})$ | $2\,\mathrm{localPrimeSumTotal}(p)\log p$ |
| `heightLe_det_liftCompression_div`（LiftDeterminantHeight、private） | $\det\mathrm{pr}\,U_{\xi_\iota^j}/\det\mathrm{pr}\,U_1$ | **$\det(\mathrm{pr}\,U_1)$**（ひねらない側の比較の行列式） | $d\cdot3fmb\log^2b$（`norm_map_det_liftCompression_le`） | $d\,r\,\beta_p$（`norm_padic_det_liftCompression_le`。射影の分母の条件 `ClearsProjection` を使う） |
| `HasSmallRatios.heightLe_inv_rpow_mul_prod`（Chain/Moduli）とその使い手（turnRatio、quotientRatio） | $(N_\iota^{e/2}\prod F_a(\theta\iota))^{-1}$ | **1**（`of_le` の積と `rpow_mul`） | 0 | 和 |

### 合成で $H$ がどうなるか
- `heightLe_inv_ratio`（主な対 $a$ 一つ）：`((normSq.mul h_proj).mul (ram.pow 2)).mul h_pair`。$H_a=\mathrm{mult}_a\cdot c_{0,a}\bar c_{0,a}$。
- `heightLe_inv_heckeValueProd_div`：$H=(\prod_{a\in A}H_a)^2$。最後の `of_eq_zpow_mul` で $H$ は変わらない。
- **持ち上げ一本の費用** `heightLe_liftDeterminant_ratio j`：`h_height.mul (hecke.pow d)`。
  $H_j=\det(\mathrm{pr}\,U^{(j)}_1)\cdot\bigl(\prod_{a\in A}\mathrm{mult}_a c_{0,a}\bar c_{0,a}\bigr)^{2d}$。$d$ は良い形式の次元。
- **鎖の行列式** `heightLe_chainDeterminant_one_div`：`(h_scalar.pow d).mul h_lifts`。$H=1\cdot\prod_{j=1}^m H_j$。
- 定理 C の `h_scalar`（$|\gamma|^{-2}$）：$H=1$。
- 積公式の補題：`(hγ.pow n').mul hZ` で $H_Y=\prod_j H_j$。これを $H_Y\cdot\mathrm{Gram}(1)$ の積公式に使う。

### 読み取れる事実
- 三つの $H\ne1$ は、どれも、ひねりの族 $\theta$ にも $\iota$ にもよらない。$\det\mathrm{pr}\,U_1$ と $\mathrm{mult}$ は「ひねらない側」である。$c_0\bar c_0$ は、試験形式の存在定理が出す一様な定数で、ひねらない側の量そのものではない。
- 族が本当に変わる二か所（$\det\mathrm{pr}\,U_{\xi_\iota^j}$ と、$\rho_\iota$ と対の比）では、ひねった数について、自分の $\iota$ での評価しか使っていない。無限素点の評価は、共通の $H$ にだけ付いている。
- 素数 $p$ の評価 $h_p$ は、$p$ の上のすべての $\iota$ に共通である。
  - `nonneg_of_norm_le_of_sum_mul_log_le` は、$\mathbb Q(Hz)\to\mathbb Q$ のノルムを、$\bar{\mathbb Q}_p$ へのすべての埋め込みで抑える。各埋め込みは、ある `ι.iso` に延びる（`exists_ringEquiv_extend`）。
  - 無限素点も、すべての $\sigma\in\mathrm{Aut}(\mathbb C)$ で抑える。

## 4. 指数の使われ方
読み方：証明を読んだ。対象は TwistedLatticeIndex、TwistedLattice、UpperBound/ProjectedPoincareIndex（〜130 行）、MainInequality（120〜200 行）。

- **作る所**（すべて `UpperBound.ProjectedPoincareIndex.signedIndexAtLe_projectedPoincare` の中）
  1. `indexAtLe_of_colengthDvd`：`ColengthDvd M 𝒯_ι (p^j)` と $y_i\in M$ から、$u\in M_n(\mathcal O_\iota)$、$\det u\mid p^j$ を出す。$M$ は、局所の源の加群の、$p^{-g_p}\cdot(\text{射影した平行移動 } s)$ による像である。
  2. `indexAtLe_card_mul`：$s\in t$ ごとの $u_s$ を、並べ替え（`of_comp_equiv`）とブロック対角（`sumElim`）でまとめる。指数は $\#t\cdot a$。
  3. `IndexAtLe.signedIndexAtLe_of_zpow_smul`：$u\mapsto p^{-g}u$。指数は $a-n g$。
  - 行列は $u=p^{-g_p}\cdot\mathrm{blockdiag}_{s\in t}(u_s)$、$\det u_s\mid p^{\mathrm{colen}_p}$ である。
- **主不等式**：`SignedIndexAtLe.mono` で $e_p=\#t\cdot(\dim\cdot\mathrm{allowedLoss}_p)-n\,g_p$ に広げ、和を $\delta$ で抑える。
- **使う所**：積公式の補題だけ（定理 C は仮定をそのまま渡す）。
  - `he ι` と `he ι.conj` の二つの行列 $u,u'$ を、$z$ の側の $\gamma\cdot 1$ のブロックで延ばす（`norm_pow_mul_det_gram_le_of_complex_matrix`）。
  - そこから $\|\iota(|\gamma|^{2n'}\mathrm{Gram}(\theta\iota))\|\le p^{2e_p}$ を出す。
  - $\bar\iota$ での指数も要るが、同じ $p$ なので同じ $e_p$ で足りる。
- `IndexAtLe` は、ProjectedPoincareIndex の中の途中の段でしか使わない。`IndexAtLe.mono` は使われていない。

## 5. 定義の選択肢の材料
読み方：事実は、上で証明を読んだ所から取った。影響の範囲は機械の集計と grep。結論は出さない。

### 事実
| # | 事実 |
|---|---|
| F1 | `HeightLe` を分解（`obtain ⟨H, …⟩`）するのは `Heights.lean` だけである。外は API だけを使う：作る所 12 ファイル、使う所は積公式の補題一つ。 |
| F2 | $H\ne1$ で作るのは 3 か所だけ（§3 の表）。ほかの作り方はすべて $H=1$ である。 |
| F3 | 族が本当に変わるのは、$H=\det\mathrm{pr}\,U_1$ の所と $H=c_0\bar c_0$ の所である。ひねった数については、自分の $\iota$ でしか評価が無い。$\iota$ ごとに「一つの数の高さ」を立てることは、いまの入力ではできない。 |
| F4 | 有限素点の評価は「素数ごと、上の $\iota$ すべてで一様」でなければならない（積公式の証明がノルムを使うため）。$\iota$ ごとの量の和にはならない。 |
| F5 | 定数の族（$\|\varphi\|^2$）は、一つの代数的数の普通の高さで足りる。$H$ は分母を払う数である。 |
| F6 | 族の高さの下限は $-\infty$ になりうる。例：$y_\iota=\iota.\mathrm{prime}$ の族で、$H=1/N$（$N$ は平方因子を持たない）を取ると、$c=-\log N$ がいくらでも小さく取れる（私の計算。Lean で確かめてはいない）。実数の「量」にするには EReal か制限が要る。使う側は、どれも上からの評価しか要らない。 |
| F7 | 定義は「素数のすべての有限集合 $T$ について」の形で、無限和（収束）を避けている。素点ごとの量の和にすると、無限和の扱いが要る。 |
| F8 | 単位が二つある。`of_mul_le`、`of_le` は $e^{e_p}$（対数の尺度）、`HeightLe` 本体は $p^{h_p}$ と $\sum h_p\log p$。`nonneg_…`、`neg_le_…`、`SignedIndexAtLe` は $p^{e_p}$ と $\sum e_p\log p$ である。 |
| F9 | 高さは $h_p\ge0$ を要求し、`of_mul_le` が正の部分に直す。「すべての $T$」の形なので損は無い。指数は符号つきである（非対称）。 |
| F10 | 三つの $H\ne1$ の局所の評価が、ひねりの条件を使う所：$\det\mathrm{pr}\,U$ は `hasDenominatorsLe`（射影の分母）と `coprime`、$c_0$ は素数の和 `localPrimeSumTotal`、$\mathrm{mult}$ は使わない。 |

### 選択肢と影響の範囲（`HeightLe` の形を変える依頼ではない）
| 選択肢 | 何が変わるか | 影響 |
|---|---|---|
| A 今のまま | — | — |
| B 局所の部分を述語に切り出す（$\exists H$、`ArchLe α H`、`LocalLe e (H • y)`、和 $\le c$） | $H=1$ の作り方（RegularFamily、`h_proj`、turnRatio、quotientRatio）は `LocalLe` と和だけで書ける。指数（$\iota$ ごとの述語と和）と同じ形になる | API を保てば `Heights.lean` だけ。`LocalLe` を外に出すなら GoodTwists/RegularFamily、Chain/Moduli、InverseRatioHeight |
| C $H$ を名指しする（`HeightLe c H y`） | 無限素点で何を測るかが見える。合成では $H$ の積を主張に書く。定理 C では $\prod_j H_j$ を名指しする | 12 ファイルすべての主張 |
| D 量にする（下限、EReal） | F6 と F7 の扱いが要る。下限が実現されないので、使う側で $H$ を取り直す | Heights.lean ＋全使用箇所 |
| E $\iota$ ごとの一つの数の高さ | F3 により、いまの証明では成り立たない | — |
| F 二つの使い方を分ける（$H=1$ の局所の族と、$H\ne1$ の体積の比） | $H\ne1$ は LiftDeterminantHeight、InverseRatioHeight、UntwistedLiftNormHeight の 3 ファイルに閉じる | B と同じ範囲 |

## 6. 配置の案
読み方：`layout_check.py` で確かめた。案は `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/lat/layout-lattice.json`、分ける表は同じフォルダの `split-lattice.tsv`。

並び（下から）：Base < AdelicMatrices < Heights < Colength < LinAlg < Parahoric < ZeroTerm < Graded < Sublattices < TwistedLattice < 使い手。独立の組は {Heights、TwistedLattice、Colength}、{Parahoric}、{Graded、ZeroTerm}、{Sublattices}、{LinAlg}。`PrimePadicIso` の補助 6 宣言は Heights へ移した。

**結果**：逆向きの辺 0、独立の違反 0、分けた後のファイルの輪 0。宣言の数は、AdelicMatrices 6、Heights 24、Colength 20、LinAlg 12、Parahoric 7、ZeroTerm 20、Graded 72、Sublattices 104、TwistedLattice 44。

```
New/Lattice/
  TwistedLattice.lean        ゴール：積公式の補題、volume、Gram の付値（norm_det_mul_det_gram_le_one ほか）
  TwistedLattice/Basic.lean  構造体、integralVectors、conjAut
  TwistedLattice/Index.lean  MapsIntoSubmoduleWithDetNormBound、IndexAtLe、SignedIndexAtLe と作る補題
  TwistedLattice/Covolume.lean  conjCoord、normSqAt、CovolumeLe、アダマール、フィッシャー
  Heights/PrimePadicIso.lean   PrimePadicIso と place/integers/conj/norm_place/inv_pow_le_norm_of_dvd
  Heights/Basic.lean           HeightLe と計算
  Heights/ProductFormula.lean  log_product_formula、norm_algebraMap_norm_gen_le、nonneg_…、neg_le_…
  Heights/ModulusPowers.lean
  Colength.lean
  Parahoric/  ParahoricCosets、RootSubgroups、FlagCount
  Graded/     GradedLattices、StandardLines、Sandwich、GluedLevel
  Graded/ConstantTerms/  FiniteZeroTermLattice、Frequency
  AdelicMatrices/  AdelicMatrices、IntegralMatrixScaling
  Sublattices/     SiegelLemma、Discriminants
```

- 「一番上にゴール」は、L1・L2 にしか当てはまらない。ほかの 4 主題は、それぞれ別の使い手のための土台である。Lattice を主題ごとに別のフォルダに分ける案もある（選択肢として挙げる）。
- **外へ移す候補（基礎の側へ）**
  - `ValuationMatrices`、`CoordinateRestriction` → `New/LinearAlgebra`。使い手は ElementaryDivisors だけで、Colength の宣言は使っていない。`New/LinearAlgebra` は Lib だけを import する。
  - Heights と `PrimePadicIso` → `New/NumberTheory`（任意）。Lib だけを使い、使い手はすべて上にある。
  - `AdelicMatrices` も、同じ理由で NumberTheory に置ける。
  - `StandardLines` の `Seesaw.IsSplitSquarefree.v_algebraMap`、`algebraMap_mem_Ô` → `New/NumberTheory/Fields/SplitLevel/SquarefreeIdeles`（主語が NumberTheory の述語）。
- **ほかのフォルダから受け取るもの**：無い。
  - 隣の作業：`LowerBound/TwistRatios/TwistedValueHeightBound` は `HeightLe.of_eq_zpow_mul_of_coprime` を一行で包んでいるだけである。
- 使っていない import を消す：Frequency（約 35）、ValuationMatrices → Colength。

## 7. 使われていない宣言、名前、文字の重なり、丸めた数
読み方：使われていない宣言は機械の集計（推移的に、外から届かないもの）。ほかは主張を読んだ。

### 使われていない宣言（自動生成の `ctorIdx`、`splitter` を除く）
- `Colength`：`IsOntoUpToColength.colengthExponent_spec`、それだけが使う `colengthExponent`（$=\lfloor c\rfloor_+$）と `ColengthDvd.relLength_le`
- `StandardLines`：`Grading.SpansLattice.odd_of_notMem_latticeMinus`
- `Sublattices/Discriminants`：`Filling.exists_colLattice_eq_of_submoduleIndex_ne_zero`
- `Sublattices/SiegelLemma`：`Filling.IsKernelExtension.finrank_eq`
- `TwistedLattice`：`conjCoord_apply`（simp 補題。証明の項に現れない）
- `TwistedLatticeIndex`：`IndexAtLe.mono`

### 名前
- `PrimePadicIso.conj_snd_apply`：`snd` は、昔の対の第二成分の名残である。いまの欄は `iso`。
- `FrobeniusCycle.dvd_of_forall_dvd_mul_inv_apply`（ValuationMatrices）：主張は可逆行列の列の割り算で、名前空間が使い道から来ている。
- 名前空間 `Filling`（Sublattices、AdelicMatrices、IntegralMatrixScaling）と `Seesaw`（FiniteZeroTermLattice、GradedLattices）は、使い道から付いている。
- `instFiniteIndexGeneralLinearGroupFinParahoricOfFiniteResidueField_new`：自動の名前に `_new` が付いている。
- ファイル名：`TwistedLatticeIndex.lean` に構造体がある。`Frequency.lean` の中身は「定数項から、ずらしが格子を格子へ写す」。
- `MapsIntoSubmoduleWithDetNormBound`：注釈に旧名 `Carries` の話が残っている。
- `volume` は $\det(\Theta^*\Theta)$ で、体積の二乗に当たる（推測：名前と量がずれている）。

### 文字の重なり
- $T$：Heights では素数の有限集合、TwistedLattice ではひねりの型。積公式の補題は素数の集合を $U$ と書く。
- $S$：Covolume の節の `variable` と `norm_det_mul_det_gram_le_one` では添字の型、`neg_le_…`、`nonneg_…`、積公式の補題では素数の有限集合。
- $e$：`of_mul_le`、`of_le` では対数の評価（$e^{e_p}$）、`nonneg_…`、`neg_le_…`、`SignedIndexAtLe` の使い手では $p$ の指数（$p^{e_p}$）、`mono`、`mul` の証明では $h$ の別名、`rpow_mul` では有理数の指数。
- $h$：高さの局所の指数と、`covolumeLe_of_normSqAt_le` の対数の評価。
- $c$：高さの上界と余体積の上界（積公式の補題に両方出る）。
- $\gamma$：`T → ℂ`（積公式の補題）と `ℂ`（`norm_pow_mul_…`）。
- $H$、$L$、$P$：Sublattices では行列と型、ほかでは乗数、ひねった格子、パラメータ。
- $\iota$：`PrimePadicIso` と、CoordinateRestriction の型。
- LowerBound の注釈は、素数を $p$ と $\ell$ の両方で書いている。

### 丸めた数
このフォルダの中では、実質無い。
- `colengthExponent` $=\lfloor c\rfloor_+$ はあるが、使われていない。
- `IsOntoUpToColength` は、自然数 $l$ を実数 $c$ で抑える（$l\le c$）。
- ジーゲルの $(8fs\,\mathrm{rd})^{fs}$ は定数を選んだ形である。$200=5^2\cdot8$ は等式で合わせたもの。詰め込みの評価の $5^{2n}$ は Lib から来る。
- `of_mul_le` の正の部分は、損にならない（F9）。

## 確かでない所
- `heightLe_norm_normalizedPairLift_sq` の $\mathrm{mult}$ と、`exists_isTestForm_le_norm_inner_normalizedPairLift` の $c_0$ について、その中身（なぜ無限素点の評価が成り立つか）の証明は読んでいない。$c_0$ が主な対 $a$ と $q_2$ だけで決まり、ひねりによらないことは、証明の中で $\iota$ より前に `obtain` されていることから読んだ。
- `norm_padic_det_liftCompression_le`、`norm_map_det_liftCompression_le`（OperatorHeight）は主張と冒頭だけ読んだ。
- F6 の、下限が $-\infty$ になる例は、私の手計算で、Lean では確かめていない。
- 移す候補（LinearAlgebra、NumberTheory）は、フォルダの並びの表と import から判断した。`layout_check` で確かめたのは Lattice の中の並びだけで、フォルダをまたぐ移動はフォルダ全体の案では確かめていない。
- L5 と L6 の各ファイルは、冒頭の注釈と主な主張だけ読んだ。証明は読んでいない。L4 は全部読んだ。
- `cluster_tiers.py` は使えなかった。データ依存の tsv に Lattice が入っていないためである。$D$ を取る宣言が 0 であることは grep で確かめた。
- 宣言の行番号は、依存のデータのもので、注釈の始まりを指すことがある。

作ったファイル：
- `/Users/sugakubunka/LEAN_Projects/grh-lean/study/tools/lattice-clusters.json`（依頼で指定された場所）
- `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/lat/` の下：`layout-lattice.json`、`split-lattice.tsv`、`unused.py`、`dead.py`、`modedges.py`
