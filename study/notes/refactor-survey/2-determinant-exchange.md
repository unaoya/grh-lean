# Determinant/Exchange/（交換の恒等式）のリファクタリング候補

対象は `grh-snapshot/src/New/Determinant/Exchange/` の 12 ファイル（9,226 行、定義・構造体 66、定理・補題 243）。場所は `Determinant/` からの相対パス。

「読んだ」は定義や主張の本文を開いて確かめたもの、「推測」は名前や docstring だけに基づくものです。証明の本体は、定数の出どころを確かめるために次のものだけ読みました：`exchange_theorem`、`exchange_identity`、`exchange_of_matches`、`exists_rowColExchangeIdentity_of_even_rank`、`rowColExchangeIdentity_of_periods`、`exists_rowColExchangeIdentity_sum`、`exists_equalRankThetaRatio_add_plane`、`thetaLargeVanishes_of_equalRankThetaRatio_eq_zero`、`exists_stdClassSum_eq_mul_integral_modKernel`、`exists_mul_stdClassSum_eq_integral_modKernel`。ほかの証明は読んでいません。

依頼文にある `equivariantThetaRatio` という名前は、このスナップショットにはありません（`New/` と `Lib/` を検索して 0 件）。あるのは `equalRankThetaRatio` だけです。

---

## 1. 筋のまとめ

### 1.1 交換の恒等式は何と何が等しいと言うのか

最終形は `Exchange/TheoremForPartners.lean:1107` `exchange_identity` です。

- 空間は三つ。`W`（階数 n、符号 s）、`V`（階数 a、符号 t）、`V'`（階数 b、符号 t'）。
- 条件：
  - `σ : b ⊕ a ≃ n`（階数が n = a + b）
  - `card a = card b + 2 * e`
  - `negCount s = negCount t + negCount t'`（負の符号の数が足し合わさる）
  - `2 * negCount s + 2 ≤ card n ≤ 2 * μ τ + 2 * negCount s`
- 選ぶもの：`(V', W)` の実部のシュワルツ・ベクトル `v`（与える側）。
- 決まるもの：定数 `C > 0` と `(W, V)` の実部のシュワルツ・ベクトル `x`。どちらも `𝔪`、`ν` より前に `∃` で取られます。
- 主張：重み μ で `(𝔪, χ)` について tame な指標 `ν` ごとに数 `c` があって `‖c‖ ^ 2 = C * lValueProd 𝔪.places ν e`。さらに、`α.spaceChar (card a) * α'.spaceChar (card b) = ν.baseChange⁻¹` を満たす指標 `α`、`α'` と、`𝔪` を法とする matched な関数の組 `Φ`、`Ψ`（`AreMatched ⊤ σ χ Φ Ψ`）と、`g ∈ U(W)(𝔸)` について

  ```
  thetaIntegral W V (rankTwist ν⁻¹ n) α (modDatum W V 𝔪 Φ x) g
    = c * ∫ h, pairTheta V' W α' (rankTwist ν⁻¹ n) (modDatum V' W 𝔪 Ψ v) (h, g) ∂V'.quotMeasure
  ```

両辺は `U(W)` のアデール点の上の関数です。左辺は `Hom(W, V)` のテータ核を `[U(V)]` で積分したもの、右辺は `Hom(V', W)` のテータ核を `[U(V')]` で積分したものです。核の有限部分は、`𝔪` の素点では `Φ`（a × n 行列の関数）と `Ψ`（n × b 行列の関数）、ほかの有限素点では真空です。`Φ` と `Ψ` は、可逆な `k` の「`k⁻¹` の後ろ a 行」と「`k` の前 b 列」の上にだけ値を持ち、そこで `Φ = χ(det k) Ψ` という関係にあります。

途中の形は `RowColExchangeIdentity`（`Exchange/LargeTriple.lean:450`）です。こちらは完備化の上の「標準データ」だけで述べます。`thetaLarge X V 𝔠 v (stdRowDatum σ χ z) = c • thetaSmall X V' 𝔠 y (stdColDatum χ z)` が整な `z` すべてで成り立ち、定数は `C * ‖c‖ ^ 2 = lValueProdInt 𝔠 (card a - card m / 2) * ℓ 𝔠` を満たす、という内容です。

### 1.2 定数の絶対値が L 値の積になる仕組み

読み取れた流れは次のとおりです（「読んだ」範囲は冒頭に書いた証明）。

1. **塔の頂上では、定数の大きさは「階数の等しい二つの空間のテータ積分」の値そのもの。** `X = W₁ ⊕ H^b`、`V = V' ⊕ W₁` と `V'` を比べます（`LargeTriple.lean`、`RealVectors.lean`）。`X` を `W₁` の上で展開すると、`(1; 0)` の項は「`(W₁, V')` のテータ汎関数」と「`(W₁, W₁)` のテータ核」の積に割れます（`thetaOnRealData_boxProd_eq_mul`、`LargeTriple.lean:341`）。後者を `[U(W₁)]` で積分すると周期 `I₀ = thetaLarge W₁ W₁ 𝔠 v₁ (stdColDatum χ 1) 1` が出ます。これは `g` によらない定数です（`thetaLarge_eq_apply_one_of_even_rank`、`:391`）。結果は `‖C‖ = K * ‖I₀‖`（`exists_thetaLarge_eq_smul_of_isPeriodIdentity`、`:1108`）で、`K > 0` は指標によりません。
2. **頂上の L 値は、掛けて割って入れてある。** `rowColExchangeIdentity_of_periods`（`:1171`）は `ℓ 𝔠 = ‖period 𝔠‖ ^ 2 / lValueProdInt 𝔠 (card n / 2)` と置き、`C = K⁻¹ ^ 2` とします。頂上の添字は `rk(V' ⊕ W₁) − rk X / 2 = rk W₁ / 2` なので、`L_*(rk W₁/2) * ℓ = ‖I₀‖²` です。つまりこの段では L 値は実質的に現れていません。`ℓ` に入るのが `equalRankThetaRatio W₁ 𝔠 v₁ = ‖I₀‖² / L_*(rk W₁ / 2)`（`:436`）です。
3. **双曲平面を一枚外すごとに、添字が 1 下がり、L 値が一つ出る。** `RemovingPlanes.lean` は `(W ⊕ H, V ⊕ H, U)` の恒等式から `(W, V, U)` の恒等式を作ります。新しい等方直線に沿って定数項を取ると、
   - 小さい側（`U`）は零ベクトルの項だけが残り、指標によらない定数 `vacuumFactor` が掛かる（`integral_thetaSmall_lineRadical_eq_mul_thetaSmall`、`:422`）。
   - 大きい側は、錐の上の積分（`cone`）のテータ積分に `γ` が掛かる。`|γ| = C * L♯(z + 1)`、`z = rk V − rk W / 2`（Lib の `exists_planeConstantTerm_eq_thetaLarge_cone`。有限素点での Tate の積分の値）。
   - `L_*(z + 1) = L♯(z + 1)² * L_*(z)`（Lib の `lValueProdInt_succ`）なので、仮定 `‖γ‖ ^ 2 * L_*(e) = C * L_*(e + 1)`（`RowColExchangeIdentity.of_planeConstantTerm_eq`、`:517`）の形になり、`ℓ` は変わらず添字だけが `e + 1` から `e` に下がります。
4. **なぜ z = 1, …, e の続いた点か。** `exists_rowColExchangeIdentity_of_even_rank`（`TheoremForPartners.lean:308`）の証明は、塔を `W`、`W₀ = H ⊕ W`、`W₀ ⊕ H^b` と取り、頂上から `b + 1` 枚外します。頂上の添字は `rk W₀ / 2 = n/2 + 1`、底の添字は `n/2 − b = e` です。一枚ごとに Tate の積分が `s = (添字)` の点で一回評価され、`L^S(n/2+1, ν), …, L^S(e+1, ν)` が順に割られます。残るのが `L_*(e) / L_*(n/2 + 1) * ‖I₀‖²`、つまり `L_*(e) * equalRankThetaRatio (H ⊕ W) 𝔠 z` です。`L_*(e) = ∏_{z ≤ e} |L(z, ν)|² × (ノルムの冪)` の「1 から e まで」は、頂上の `L_*(n/2+1)` のうち外した枚数で消えなかった残りです。`e < 0` の側は `dualCone`（Poisson の公式の反対側）で、`L_*(−e) = L_*(e)⁻¹` になります。
5. **`equalRankThetaRatio` が指標によらない零でない定数になること**（`TheoremForPartners.lean:394–870`）。`rk W = 2k + 2q`（q は負の符号の数）、`k ≤ μ` のとき、あるシュワルツ・ベクトルで比が `C₀ ≠ 0` に等しい（`exists_equalRankThetaRatio_eq_const`、`:838`）。段取りは：
   - 零でないこと（`:568`）：比が全部 0 なら、周期 0 の `IsPeriodIdentity` からテータ積分が消え、それが平面を外しても消えたままになり（`ThetaLargeVanishes.of_add_planes`、`VanishingDescends.lean:157`。`ConeImage.lean` と L の関数等式を使う）、`(J, 0)` の体積が 0 になって矛盾。
   - 「恒等式を二度使う」（`:712`）：`(J, J, 0)` と `(J, 0, J)` に恒等式を使い、フビニで `ξ = c₁ c₂`、よって比の二乗が指標によらない。
   - 平面を足す（`:771`）：比は `C²` 倍（`|κ| = C L♯(d+1)` と `L_*(d+1) = L♯(d+1)² L_*(d)` が打ち消す）。
   - 符号だけで決まる（`:818`）。
6. **最後の式。** `exchange_theorem`（`:1031`）の証明で `C * ‖c‖ ^ 2 = lValueProd 𝔪.places ν e * C₀` となり、定数は `C₀ / C` として返されます。ここで `C₀` は 5 の比の値、`C` は 1 の `K` と 3 の定数の積です。

### 1.3 各ファイルの担当

| ファイル | 担当する段 |
|---|---|
| `MatchingPartners.lean` | 局所。matched な関数、剰余類の和 `localSection`、`sameSectionPairs`。大きい側が `Ψ` だけの線型関数になること。 |
| `EquivariantDifference.lean` | `thetaSmall` の定義。差 `thetaLarge Φ − c • thetaSmall Ψ` が同変な持ち上げ（`IsEquivariantLift`）になること。 |
| `StableSpacesStandardData.lean` | 標準データで消えれば matched な関数すべてで消える（ガウス和、shear、自己双対格子での消滅）。 |
| `NegativeIndices.lean` | フーリエ係数が負定値でない添字で消える（コンパクト群の回転で不変な汎関数が 0）。 |
| `LargeTriple.lean` | 頂上。放物型部分群の点でのテータ核の項、周期の恒等式 `IsPeriodIdentity` から `RowColExchangeIdentity` へ。`equalRankThetaRatio` の定義。 |
| `RealVectors.lean` | 頂上の実部のベクトルを作る（滑らかな Witt の定理、bump 関数、`exchangeSection`）。`exists_rowColExchangeIdentity_sum`。 |
| `RemovingPlanes.lean` | 双曲平面を外して恒等式を降ろす。空間や点の取り替え。 |
| `ConeImage.lean` | 錐の積分の像：`v` に対し、錐の積分が `v` と同じテータ積分を持つ `v'` を作る。 |
| `VanishingDescends.lean` | テータ積分の消滅が平面を外しても保たれる。 |
| `TheoremForPartners.lean` | 組み立て。随伴への移行、matched な関数への拡張、`equalRankThetaRatio` の値、`𝔪` を法とするデータへの移行、`exchange_theorem`、`exchange_identity`。 |
| `OneSquare.lean` | `W = U₁ ⊕ U₂` に恒等式を使い、「持ち上げてから転置持ち上げ」と「転置持ち上げてから持ち上げ」の比較（`SquareLaw`）に直す。 |
| `ExplicitMatching.lean` | `V` が正定値の標準空間のとき、実部を行列式の積の多項式で明示する。類の和との等式。 |

### 1.4 読んで気づいた、主張の非対称

`exchange_identity` では小さい側の `v` を与え、大きい側の `x` は `∃` で返されます。`x` は「頂上の bump から作ったベクトルを錐の積分で `b + 1` 回降ろしたもの」で、具体形は主張に出ません。`OneSquare.lean` と `ExplicitMatching.lean` に「零かもしれない定数」`κ`、`c'` が現れるのはこのためです。欲しいのは多項式ベクトルでの等式ですが、得られた `x` は多項式ベクトルではないので、「多項式ベクトルで比例なら、シュワルツ・ベクトルでも比例」（`exists_eq_mul_of_forall_polyVector`、`OneSquare.lean:221`）や円周平均（`exists_mul_eq_circle_mean`、`ExplicitMatching.lean:279`）で比例定数を一つ取り出しており、それが零でないことはここでは分かりません。

---

## 2. 候補（重要と思う順、37 個）

**1. 交換の定数が、ほぼ同じ形で 10 か所に別々に `∃` されている**
- 型：F2、F5
- 場所：
  - `Exchange/RealVectors.lean:934` `exists_rowColExchangeIdentity_sum`
  - `Exchange/TheoremForPartners.lean:308` `exists_rowColExchangeIdentity_of_even_rank`
  - `:346` `exchange_of_matches`
  - `:1031` `exchange_theorem`
  - `:1107` `exchange_identity`
  - `Exchange/OneSquare.lean:768` `exists_sum_pairLift_comp_pairTransposedLift_eq_smul`
  - `:918` `equivariant_and_exists_sum_eq_of_areMatched`
  - `:994` `one_square_identity_of_isEdgeFamily`
  - `Exchange/ExplicitMatching.lean:769` `exists_stdClassSum_eq_mul_integral_modKernel`
  - `:861` `exists_mul_stdClassSum_eq_integral_modKernel`
- 何が起きているか：どれも `∃ C, … ∀ 指標, ∃ c, (c の大きさ) ∧ (二つの積分が c 倍)` の形です。大きさの書き方が 5 通りあります。
  - `C * ‖c‖ ^ 2 = lValueProdInt 𝔠 (…) * ℓ 𝔠`（`RowColExchangeIdentity`、`exchange_of_matches`）
  - `∃ c ≠ 0, ‖c‖ ^ 2 = C * lValueProd …`（`exchange_theorem`、C の符号なし）
  - `0 < C ∧ … ‖c‖ ^ 2 = C * lValueProd … ∧ C * lValueProd … ≠ 0`（`exchange_identity`、OneSquare の 2 本、ExplicitMatching の 1 本）
  - `c ≠ 0 ∧ ‖c‖ ^ 2 = C * lValueProd …`（`one_square_identity_of_isEdgeFamily`、C は符号なしに戻る）
  - `‖c‖ ^ 2 = C / lValueProd …`（`exists_mul_stdClassSum_eq_integral_modKernel`、C は 0 かもしれない）

  同じ数であることは主張からは分かりません。
- 直し方：`c` を指標の関数として引数か定義にし、「大きさ」を述語一つ（たとえば `HasExchangeSize c C S ν e : ‖c‖ ^ 2 = C * lValueProd S ν e` と `0 < C`）にまとめる。零でないことはその系にする。
- 確かさ：読んだ。

**2. 頂上の恒等式では、L 値は「掛けて割って」入れてあり、定数の実体 `‖c‖ = K * ‖I₀‖` が主張から消える**
- 型：F2、F7
- 場所：`Exchange/LargeTriple.lean:1171` `rowColExchangeIdentity_of_periods`、`:1108` `exists_thetaLarge_eq_smul_of_isPeriodIdentity`、`:450` `RowColExchangeIdentity`
- 何が起きているか：`:1108` は `∃ K, 0 < K ∧ ∀ 𝔠 I₀, IsPeriodIdentity … → ∃ C : ℂ, ‖C‖ = K * ‖I₀‖ ∧ …` と、読める形で述べています。次の `:1171` はこれを `RowColExchangeIdentity … fun 𝔠 ↦ ‖period 𝔠‖ ^ 2 / lValueProdInt 𝔠 (card n / 2)` に包み直します。証明は `K⁻¹ ^ 2` を取り、`card (b ⊕ n) - card m / 2 = card n / 2` を使って L 値を約分するだけです。
- 直し方：途中の形を「`‖c 𝔠‖ = K * ‖I₀ 𝔠‖`」のまま運び、平面を外す段を「仮定の定数が `c'` なら結論の定数は `c' / γ`、`‖γ‖ = C * lSharp 𝔠 (e + 1)`」と述べる。L 値の積は最後に `lSharp` の積として組み立てる。
- 確かさ：読んだ。

**3. `RowColExchangeIdentity` が、シュワルツ性・名無しの定数・符号の決まらない `C`・任意の関数 `ℓ` を一つの `Prop` に束ねている**
- 型：F4、F2
- 場所：`Exchange/LargeTriple.lean:450`
- 何が起きているか：
  ```
  IsSchwartzVector v ∧ IsSchwartzVector y ∧
  ∃ C : ℝ, ∀ 𝔠, ∃ c : ℂ, C * ‖c‖ ^ 2 = lValueProdInt 𝔠 (card a - card m / 2) * ℓ 𝔠 ∧ ∀ z, …
  ```
  docstring は「No sign is asked of `C`; by (a) it is positive as soon as `ℓ 𝔠 > 0` for one `𝔠`」と書いています。`C = 0` なら `ℓ = 0` が強制されるだけで、`c` は何でもよくなります。`ℓ` は任意の関数で、使われる値は二つだけです（`equalRankThetaRatio …` と `‖period‖² / L_*`）。添字 `card a - card m / 2` には名前がありません。
- 直し方：シュワルツ性は別の仮定に出す。`c : SplitTameChar E μ → ℂ` を引数にした述語（比例）と、大きさの等式を分ける。添字に `exchangeIndex`（= rk V − rk X / 2）のような名前を付ける。
- 確かさ：読んだ。

**4. `exchange_identity` の `0 < C` は場合分けで作られ、`C * lValueProd … ≠ 0` が結論に重ねて入っている**
- 型：F2
- 場所：`Exchange/TheoremForPartners.lean:1107`（証明 `:1128–1136`）、`:1031` `exchange_theorem`
- 何が起きているか：`exchange_theorem` は `∃ C : ℝ` と `∃ c ≠ 0` を返します。`exchange_identity` の証明は `C ≤ 0` のとき「そのような `(𝔪, ν)` は無い」として `C` を 1 に取り替え、`0 < C` を作ります。結論には `‖c‖ ^ 2 = C * lValueProd …` と `C * lValueProd … ≠ 0` の両方があります。`C` の実体は `C₀ / C'`（`C₀` は `equalRankThetaRatio` の値、`C'` は降下の定数）ですが、どちらの符号も主張では決まっていません（`C₀ ≠ 0`、`C'` は実数）。
- 直し方：`equalRankThetaRatio` は定義から 0 以上なので「正の定数」と述べる。降下の定数は `K⁻¹ ^ 2` や `C ^ 2` の積なので正と述べる。そうすれば場合分けも重複した結論も要らない。
- 確かさ：読んだ。

**5. 零かもしれない定数 `κ`、`c'` が、出どころの見えないまま主張に出る**
- 型：F2
- 場所：`Exchange/OneSquare.lean:785`、`:944`、`:1020`（`∃ κ : ℂ`、結論は `(κ / c) • …`）、`Exchange/ExplicitMatching.lean:774`（`∃ c' : ℂ`）、`:865`（`∃ C : ℝ`、証明では `‖c'‖ ^ 2 / C`）、`:692` `standardMatchedPolynomial_classSum`（`∀ v, ∃ c'`）
- 何が起きているか：docstring には「possibly zero」とあります。`κ` は「多項式ベクトルで成り立つ比例を、恒等式が返したシュワルツ・ベクトル `x` に移す」ときの比例定数、`c'` は円周平均の比例定数です（1.4 節）。零でないことは別の場所で示す必要があり、どの量が零でなければよいのかは主張からは読めません。
- 直し方：`κ` を「`x` を多項式ベクトルの方向に射影した係数」として定義する（`matchingScalar v` など）。主張は「`matchingScalar v ≠ 0` なら…」の形にする。
- 確かさ：主張と docstring は読んだ。`κ` の出どころは `exists_eq_mul_of_forall_polyVector` の主張と `ExplicitMatching.lean:794` の証明の注釈からの判断です。

**6. 「階数の差の半分」が e、t、d、z、添字式の 5 通りで書かれる**
- 型：F6、F1
- 場所：`Exchange/TheoremForPartners.lean:1031`（`card a = card b + 2 * e`）、`Exchange/OneSquare.lean:716`（`card n' = card n + 2 * t`）、`Exchange/ExplicitMatching.lean:771`（`card a = card b + 2 * d`）、`Exchange/RemovingPlanes.lean:574`（`(card r - card n / 2 : ℤ) = z`）、`Exchange/LargeTriple.lean:455`（`card a - card m / 2`）
- 何が起きているか：同じ量です（`a − n/2 = e`、`exchange_theorem` の証明の `omega`）。`t` は符号ベクトルの名前でもあり、`z` はシュワルツ・ベクトル、整な行列、錐の指数にも使われ、`e`、`d` は同値や Bool にも使われます。
- 直し方：一つの名前と定義にそろえる。
- 確かさ：読んだ。

**7. 「負の符号は半分より少ない・重みは十分大きい」という同じ条件が、3 通りの数式で書かれる**
- 型：F1、F5
- 場所：
  - `Exchange/TheoremForPartners.lean:1032–1034`（`2 * negCount s + 2 ≤ card n`、`card n ≤ 2 * μ τ + 2 * negCount s`）
  - `Exchange/OneSquare.lean:718–720`（`IsSquare` の欄 `negCount_lt_half`、`card_le_weight`）と `:1006–1008`
  - `Exchange/TheoremForPartners.lean:839`（`card n = 2 * k + 2 * negCount s`、`k ≤ μ w`）
  - `Exchange/ExplicitMatching.lean:772`（`card n = 2 * card l + 2 * s₀`、`1 ≤ s₀`）と `:863`（`2 * card l + 2 ≤ card n`）
  - `Exchange/VanishingDescends.lean:90`（`-(k : ℤ) ≤ card r - card n / 2`、`k ≤ μ w`）
- 何が起きているか：数の出どころは `W ≅ (階数 2k の正定値) ⊕ H^q`、`k ≥ 1`、`k ≤ μ` です。`k = n/2 − q` で、`+ 2` は `k ≥ 1`、`2μ + 2q ≥ n` は `k ≤ μ` です。`ExplicitMatching` の `s₀` は同じ `k` です。
- 直し方：`definiteHalfRank W := card n / 2 - negCount s` を定義し、条件を `1 ≤ k ∧ ∀ w, k ≤ μ w` と書く。
- 確かさ：読んだ（対応は `exchange_theorem` と `exists_stdClassSum_…` の証明の `omega` の行から）。

**8. 錐の指数 `z + 1` と、符号で分かれる `cone`／`dualCone`**
- 型：F1、F3、F7
- 場所：`Exchange/RemovingPlanes.lean:571` `RowColExchangeIdentity.cone`、`:599` `.dualCone`、`:626` `removePlaneVector`、`:517` `.of_planeConstantTerm_eq`（`{β : Bool}`）、`Exchange/ConeImage.lean:355`（`coneIntegrand A X μ true z v'`）
- 何が起きているか：
  ```
  match (card r - card n / 2 : ℤ) with
  | .ofNat z => Exchange.cone A X μ (z + 1) x
  | .negSucc z => Exchange.dualCone A X μ (z + 1) x
  ```
  `z + 1` は Tate の積分を評価する点（`e + 1` と `|e|`）です。`Bool` は Poisson の公式のどちら側かで、Lib の `coneIntegrand (β : Bool)` から来ます。`of_planeConstantTerm_eq` の仮定 `‖γ‖ ^ 2 * L_*(e) = C * L_*(e + 1)` は `‖γ‖ = C' * lSharp (e+1)` を二乗して L_* で書き直したものです。
- 直し方：`inductive PoissonSide | direct | dual`。指数は `tatePoint e`（e ≥ 0 なら e + 1、e < 0 なら −e）と名付け、「一枚外すと定数は `lSharp (tatePoint e)` 倍」と述べる。
- 確かさ：読んだ。

**9. テータ核の項の公式が 4 回書かれ、前の因子に名前がない**
- 型：F5、F3
- 場所：`Exchange/LargeTriple.lean:198` `thetaTerm_localDatum_of_eq_stdDatum`、`:297` `thetaTerm_eq_and_centreCoeff_eq_zero`（(b)）、`:660` `thetaTerm_stdRowDatum_eq`、`:714` `thetaTerm_stdColDatum_eq`
- 何が起きているか：四つとも
  ```
  stdAddChar E (toAdele 2⁻¹ * (z * …).trace) *
    (((γ.spaceChar (card a)).val q.det)⁻¹ * √(ideleAbs q.det) ^ card a *
      ((if IsIntMatrix (Ô E) y then (vacuumFactor …).val else 0) * thetaOnRealData …))
  ```
  の形です。`:297` は前の三つの補題（`:153`、`:198`、`:236`）の連言で、証明は 4 行です。`if … then vacuumFactor else 0` は `Exchange/RemovingPlanes.lean:337` にも出ます。
- 直し方：`leviFactor γ a z q T`（指標と絶対値と加法指標の積）と `integralVacuumFactor y` を定義し、公式は 1 本にして、行データ・列データの場合は系にする。`:297` の連言は消す。
- 確かさ：読んだ。

**10. `IsSquare`：欄 13、引数 21。全部が条件で、指標 8 個のうち自由なのは実質 2 族**
- 型：F4
- 場所：`Exchange/OneSquare.lean:711`
- 何が起きているか：引数は、型 4（`e e' e₁ e₂`）、指標の族 8（`a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂'`）、多項式 4、それに `t μ 𝔪 ν χ`。欄の内訳は
  - 階数と符号の条件 4（`negCount_eq`、`card_eq`、`negCount_lt_half`、`card_le_weight`）
  - tame であること 1
  - 辺であること 4（`edge₁`、`edge₂`、`edge₁'`、`edge₂'`）
  - 指標の関係 4（`spaceChar_mul_up`、`_down`、`_first`、`_second`）

  選ぶものは無く、決まるものも無く、すべて条件です。指標の関係 4 本は `spaceChar_mul_spaceChar_eq_iff`（`TheoremForPartners.lean:888`）で「積が `rankTwist ν⁻¹ N`」と同値です。唯一の利用（`one_square_identity_of_isEdgeFamily`、`:994`）では 8 個は二つの族 `a`、`b` から来ます。
- 直し方：正方形を「`ν` と二つの族」で決まる構造体にし、4 本の関係は補題にする。階数と符号の条件は候補 7 の述語に置く。
- 確かさ：読んだ。

**11. `IsWittBump`：欄 10。`γ`、`k`、`σ` を選び、結論の式と、ほかから決まる欄が入っている**
- 型：F4、F7
- 場所：`Exchange/RealVectors.lean:283`、`:264` `wittSpanCoefficient`
- 何が起きているか：欄の内訳は
  - 滑らかさ 3（`contDiff_inv`、`contDiff_unitary`、`contDiff_bump`）
  - `σ` の性質 3（`hasCompactSupport_bump`、`bump_nonneg`、`bump_base`）
  - 台の上で成り立つ結論 3（`span_mul_eq`、`inv_gram`、`det_gram_ne_zero`）
  - `inv_gram_base`（`γ` が基点のグラム行列を反転する）

  `inv_gram_base` は `inv_gram` と `bump_base`（`σ` が基点で 1、よって 0 でない）から出ます。`span_mul_eq` は欄の中に仮定 `(_ : (x₀ᴴ * J * x₀).det ≠ 0)` を持ち、「張る」ことを `wittSpanCoefficient`（グラム行列の逆を掛ける式）で書いています。数学の内容は「`y` は `k y * x₀` の列の張る空間にある」です。名前は bump だけを指しますが、三つ組の述語です。
- 直し方：欄は `∃ c, k y * x₀ * c = y` に戻し、係数の明示は補題にする。`inv_gram_base` は消す。名前を `IsSmoothWittData` などにする。
- 確かさ：読んだ（`inv_gram_base` が導けることは欄の型からの判断で、Lean では確かめていません）。

**12. `IsPeriodIdentity` は証明の途中の式をそのまま述語にしている**
- 型：F4、F7
- 場所：`Exchange/LargeTriple.lean:778`
- 何が起きているか：`∀ h, ∃ p, ∀ B β f x g y, ∫ u, thetaOnRealData … (realPairWeil (fun w ↦ card n / 2 - μ w) 0 (1, (G.sum p).1 * h) (realSlice D … (G.adeleMatrix ((G.sum p).1 * h, 1)⁻¹ * fromRows B.val 0) v)) = ρ h * I₀ / (… * √(ideleAbs …) ^ card n) * thetaOnRealData … (realSlice D V' B v')`。束縛変数が 8 個、`p` は中で `∃`。`ρ` と `I₀` は引数です。`TheoremForPartners.lean:546` では `ρ = 1`、`I₀ = 0` で使われ、「周期が 0 なら積分が消える」ことを運ぶ道具にもなっています。
- 直し方：「`[U(W₁)]` での積分は、周期 `I₀` と重み `ρ` と無限素点の因子を掛けたもの」を、左辺と右辺に名前を付けて等式 1 本にする（`movedSlicePeriod`、`infinityFactor B`）。周期 0 の場合は別の短い補題にする。
- 確かさ：読んだ。

**13. `_spec` で束ねた連言が 21 本あり、定義の docstring が元の存在定理の文のままのものがある**
- 型：F7、そのほか（docstring と中身）
- 場所：
  - `Exchange/RealVectors.lean:72`、`:144`、`:269`、`:377`、`:448`、`:509`、`:634`、`:662`、`:782`
  - `Exchange/StableSpacesStandardData.lean:73`
  - `Exchange/TheoremForPartners.lean:225`、`:936`
  - `Exchange/MatchingPartners.lean:327`
  - `Exchange/OneSquare.lean:159`
  - `Exchange/ConeImage.lean:301`
  - `Exchange/RemovingPlanes.lean:635`
  - `Exchange/ExplicitMatching.lean:371`、`:459`、`:609`、`:688`
  - `Exchange/NegativeIndices.lean:119`
- 何が起きているか：`let x := 定義; A ∧ B ∧ C` の形です。docstring が定義の中身でなく元の定理を述べている所：
  - `IntegralFrame.orderedBasisMatrix`（`StableSpacesStandardData.lean:57–65`）：中身は `(A.L.fromCols (A.K.fromCols A.I)).submatrix id σ.symm` で、docstring は行データが標準データの定数倍になるという補題の文。
  - `standardMatchedPolynomial`（`ExplicitMatching.lean:444–456`）：中身は `matchedPoly f j (fun _ _ ↦ standardFrame e)` で、docstring は「There is a polynomial `Q₀` such that every vector `v` has a number `κ` …」。
  - `lineRotationMatrix`（`NegativeIndices.lean:110–116`）：中身は `1 + (conj η - 1) • vecMulVec (star r) r` で、docstring は最大コンパクト部分群に入るという主張。
  - `modKernelIntegralForm`（`ExplicitMatching.lean:587–605`）：docstring が仮定の列挙から始まる。
- 直し方：定義の docstring は「何であるか」を一文で。`_spec` は性質ごとの補題に分ける。
- 確かさ：読んだ。

**14. 定義が証明を引数に取る、`choose` で作る**
- 型：F7
- 場所：
  - `Exchange/ExplicitMatching.lean:592` `modKernelIntegralForm`：`h_matched : AreMatched ⊤ σ χ Φ Ψ` を引数に取る。値は `∫ x, modKernelBilin S T α β 𝔪 x g Ψ Q` で、`Φ`、`χ`、`σ` は値に入らない。`h_matched` は可積分性のためだけ。
  - `Exchange/RealVectors.lean:621` `unitaryFrameFirst`、`:649` `unitaryFrameComplement`：5 行の存在の仮定 `hframe : ∀ v, ∃ c, …` を引数に取る。同じ仮定が 4 回、一字一句くり返される（`:623`、`:636`、`:651`、`:664`）。
  - `Exchange/MatchingPartners.lean:204` `commonCosetRep := (exists_isCommonCosetRep F b n).choose`、`:210` `commonCosetSum := (exists_linearMap_eq_sum …).choose ∘ₗ …`。
- 直し方：`modKernelIntegralForm` は `Ψ` の台の条件だけを引数にする。`hframe` は述語に名前を付ける（`SpansSameFrame h k`）。
- 確かさ：読んだ。

**15. 剰余類の和 `commonCosetSum` は「有限和を全関数に延ばした線型汎関数」で、意味があるのは有限のときだけ**
- 型：F7
- 場所：`Exchange/MatchingPartners.lean:140` `exists_linearMap_eq_sum`、`:210` `commonCosetSum`、`:244` `localSection`、`:263` `sameSectionPairs`
- 何が起きているか：`∃ ℓ : (ι → ℂ) →ₗ[ℂ] ℂ, ∀ t f, (台が t に入る) → ℓ f = ∑ i ∈ t, f i` の `ℓ` を `choose` で取り、`localSection χ y Ψ` を定義します。台が有限でない `Ψ` での値は選び方によります。`sameSectionPairs` は `Submodule.prod … ⊓ (LinearMap.pi fun k ↦ (… ).coprod (-(χ k.val.det • …))).ker` で、意味は `mem_sameSectionPairs_iff`（`:275`）を読まないと分かりません。
- 直し方：`localSection` をシュワルツ・ブリュア関数の部分空間の上の汎関数として定義する（そこでは和が有限）。`sameSectionPairs` は条件を直接書いた部分空間にする。
- 確かさ：読んだ。

**16. 場合を選ぶ `Bool`、`∨`、`if`**
- 型：F3
- 場所と中身：
  - `Exchange/OneSquare.lean:996–1004`：`d : Bool`、`k₁ k₂ k k' : Bool → GInf … → ℂ`、仮定は `IsEdgeFamily b k₂ k d Φ₂`、`IsEdgeFamily a k₁ k (!d) Φ₁` など。`Bool` は「型か、その共役か」。
  - `Exchange/LargeTriple.lean:1023`、`:1113`、`:1177`：仮定 `SlicesVanishOutside D (V'.sum W₁) t' v ∨ t' = -1 ∧ (∃ i, s i = 1) ∧ 2 * negCount s ≤ card n`。左は `RealVectors.lean:977` で、右は `TheoremForPartners.lean:558` で使われます。二つの別の使い道が一つの仮定の `∨` になっています。
  - `Exchange/StableSpacesStandardData.lean:534` `IsSelfDualTestPair`：`(∃ Y k, … ∧ V'.J = T) ∨ IsUnit T ∧ ¬RepresentedBy t' …`。(a) 自己双対格子、(b) 表現されない添字、の二種類。
  - `Exchange/LargeTriple.lean:865`：`if ∃ u₀, U.blockSumOne u₀ * u ∈ stdLevel … then ρ gInf else 0`。
  - `Exchange/ExplicitMatching.lean:247` `frameTorus`：`z⁻¹ ^ (if (e.symm i).isLeft then 2 else 1)`。
- 直し方：`FormSide`（型／共役）、`inductive VanishingReason`、`inductive TestPair | selfDual … | unrepresented …`。
- 確かさ：読んだ。

**17. 同じ文字が別の対象を指す。三つの空間の名前がファイルごとに違う**
- 型：F6
- 場所と中身：三つ組（共通の空間、大きい側、小さい側）の名前は
  - `(W, V, V')`：`EquivariantDifference.lean`、`TheoremForPartners.lean:898` 以降
  - `(X, V' ⊕ W₁, V')`：`LargeTriple.lean`、`RealVectors.lean`（`X` が共通の空間）
  - `(W, V, U)`：`TheoremForPartners.lean:83–391`、`RemovingPlanes.lean`
  - `(U₁ ⊕ U₂, A, A')`：`OneSquare.lean`
  - `(W, I_a, V')`：`ExplicitMatching.lean`
  - `(X, Y, Z)`：`NegativeIndices.lean:474`

  ほかに：
  - `X`：空間（LargeTriple）、`V'` の分解（ConeImage:56、RemovingPlanes:520）、行列（TheoremForPartners:140）
  - `A`：分解（ConeImage、RemovingPlanes）、空間（OneSquare）、`IntegralFrame`（StableSpaces:229）、素点の集合（LargeTriple:139）
  - `σ`：添字の同値（多数）、bump 関数（RealVectors:284 以降）
  - `γ`：`AutChar`（TheoremForPartners）、重み（ExplicitMatching:185、ConeImage:292）、グラム行列を反転する関数（RealVectors:284）、群の元（RemovingPlanes:208）、スカラー（RemovingPlanes:522）
  - `κ`：定数（RealVectors、OneSquare）、最大コンパクト部分群の点（ConeImage:98）
  - `ν`：指標（多数）、`U(X)` の元（StableSpaces:627）
  - `j`：同値（ExplicitMatching）、階数の半分（RealVectors:433）、Weil データの純虚数（LargeTriple:243）、平面の枚数（VanishingDescends:159）
  - `C`：実数の定数（多数）、複素数の交換定数（LargeTriple:1026、`∃ C : ℂ, ‖C‖ = K * ‖I₀‖`。ほかの所では `c`）
  - `M`：部分空間（StableSpaces、EquivariantDifference）、重み（RealVectors:433）
- 直し方：三つ組の名前を全ファイルでそろえる（たとえば `(W, V, V')`）。bump は `β` か `bump`、グラムの逆は `gramInv`。
- 確かさ：読んだ。

**18. 「matched」「partner」「same-section pair」、「datum」が何種類もある**
- 型：F6
- 場所：ファイル名 `MatchingPartners.lean`、`TheoremForPartners.lean`、節名 `BlockPartners`（`MatchingPartners.lean:55`）、仮定名 `h_part`（`OneSquare.lean:96`）、Lib の `PartnerAlgebra.lean`（`AreMatched` の定義）。データは `stdColDatum`、`stdRowDatum`、`IntegralFrame.stdDatum`、`blockRowDatum`、`blockColDatum`（`MatchingPartners.lean:61`、`:68`）、`localDatum`、`modDatum`、`namedVector`、`adjointDatum`。
- 何が起きているか：`AreMatched` の組を docstring は matched functions と呼び、ファイル名と一部の識別子は partner と呼びます。`sameSectionPairs` は別の（弱い）関係です。「datum」は有限素点の関数、実部のベクトル、アデールのシュワルツ・ベクトルのどれにも使われます。
- 直し方：語を一つに決める。有限素点の関数は `…Fn`、アデールのベクトルは `…Vector` など。
- 確かさ：読んだ（ファイル名と宣言名）。

**19. `thetaLarge`／`thetaSmall` は、名前は大小、定義の違いは指標と読む場所**
- 型：F6
- 場所：`Exchange/EquivariantDifference.lean:51` `thetaSmall`、Lib の `thetaLarge`（`Lib/Weil/DualPair/ThetaIntegrals.lean:400`）
- 何が起きているか：どちらも `thetaIntegral` の `abbrev` です。
  - `thetaLarge`：指標が両方 `rankTwist 𝔠.character⁻¹ n`、`Φ` を `𝔠.readsAt` で読む。
  - `thetaSmall`：指標が `rankTwist 𝔠.character n` と `upsilonU1 ^ card a`、`Ψ` の転置を `𝔠.readsAt.star`（共役の素点）で読む。

  「大小」は空間の階数ではなく、この選び方の違いです。階数の等しい `(W₁, W₁)` にも `thetaLarge` を使います（`equalRankThetaRatio`）。`thetaSmall` の引数の名前は `V` ですが、docstring は「In the exchange identity it is applied to the space `V'`」。
- 直し方：「行の側／列の側」や「S で読む／S̄ で読む」を名前に出す。
- 確かさ：読んだ。

**20. `equalRankThetaRatio` は「比」というより「L 値で正規化した二乗」。0 以上であることが使われていない**
- 型：F6、F2
- 場所：`Exchange/LargeTriple.lean:436`、`Exchange/TheoremForPartners.lean:712`、`:745`、`:771`、`:838`
- 何が起きているか：定義は `‖thetaLarge X X 𝔠 v (stdColDatum χ 1) 1‖ ^ 2 / lValueProdInt 𝔠 (card m / 2)`。`:712` は「二乗が定数 `D`」、`:745` と `:838` は「`∃ C ≠ 0`、値が `C`」、`:771` は「`∃ C > 0`、`C` 倍」。同じ種類の定数が三つの符号の約束で出ます。値は 0 以上なので、`C ≠ 0` は `C > 0` です。
- 直し方：`normalizedEqualRankPeriod` のような名前にし、定数は `> 0` にそろえる。
- 確かさ：読んだ。

**21. 絶対値 1 の数が 4 通りに書かれる**
- 型：F8
- 場所：`Exchange/RemovingPlanes.lean:138`、`:194`、`:209`（`∃ u : Circle`）、`Exchange/TheoremForPartners.lean:166`、`:228`（`‖adjointDatumPhase …‖ = 1 ∧ …`）、`Exchange/StableSpacesStandardData.lean:75`（`‖c‖ = 1 ∧ …`）、`Exchange/NegativeIndices.lean:121`、`:169`（`η * conj η = 1`）、`Exchange/ExplicitMatching.lean:246`（`z : Circle`）
- 直し方：`Circle` にそろえる。
- 確かさ：読んだ。

**22. フォック・ベクトルのモーメントが `ENNReal` で、`≠ ⊤` と `.toReal` が主張にくり返し出る**
- 型：F8、F2
- 場所：`Exchange/OneSquare.lean:167–173`、`:200–207`、`:222–224`、`:338–342`、`:376–380`
- 何が起きているか：`fockMoment N v ≠ ⊤ → ‖K v g z‖ ≤ C * (fockMoment N v).toReal * …` の形が 5 か所。定数 `N`、`D`、`C`、`B` は毎回 `∃`。`integrableKernelBound C D D' := |C| * |D| * D'`（`:153`）は、この種の定数の一つにだけ名前を付けています。
- 直し方：シュワルツ・ベクトルの部分空間の上で実数値の半ノルム `schwartzSeminorm N` を定義し、「`Λ` は半ノルム `N` について連続」と述べる。
- 確かさ：読んだ。

**23. 重み μ が ℤ と ℕ を行き来する**
- 型：F8
- 場所：`Exchange/RealVectors.lean:692`（`{μ : InfinitePlace E → ℕ} (𝔠 : SplitTameChar E fun w ↦ (μ w : ℤ))`）、`:861`、証明の `:957`（`M := Int.toNat ∘ μ`）と `:974`（`lift μ to … → ℕ`）、`Exchange/TheoremForPartners.lean:569`、`:746`、`:839`（`k ≤ μ w` で k は ℕ）
- 何が起きているか：`SplitTameChar` は ℤ の重みを取り、欄 `weight_pos` で正と決まっています。`exchangeSection` は `M : InfinitePlace E → ℕ` を取り、指数は `M w * 2`、`j + M w`、`(j : ℤ) - M w`。
- 直し方：`SplitTameChar` の重みを ℕ+ か ℕ にする。
- 確かさ：読んだ。

**24. `lValueProd`（ℕ）と `lValueProdInt`（ℤ）、切り捨ての引き算と割り算**
- 型：F8、F1
- 場所：Lib の `lValueProd`、`lValueProdInt`（`Lib/SiegelWeil/Tower/FiniteTateIntegral.lean:56`、`:61`）、使用は `Exchange/LargeTriple.lean:438`、`:455`、`Exchange/TheoremForPartners.lean:356`、`:1042`、`Exchange/ExplicitMatching.lean:143`
- 何が起きているか：途中は `lValueProdInt 𝔠 (card a - card m / 2)`（ℤ、`toNat` 二つの商で定義）、最後は `lValueProd 𝔪.places ν e`（ℕ）。`exchange_theorem` の証明に変換 `hL` があります。`matchedPoly` の指数 `card (ι τ) + card n - 2 * card l` は ℕ の切り捨ての引き算で、docstring が「The subtraction in the exponent is truncated; it is exact when `2 * card l ≤ card n`」と断っています。`|·|^(n/2)` は `√(ideleAbs …) ^ card n` と書かれます（`LargeTriple.lean:208`、`:793`、`:858`、`ConeImage.lean:186`、`:341`）。
- 直し方：`matchedPoly` は `2 * card l ≤ card n` を仮定に取るか、指数を引数にする。半整数の冪は `halfPow` のような名前にする。
- 確かさ：読んだ。

**25. 実ヴェイユ表現の重み `⌊n/2⌋ − μ` が 3 通りに書かれる**
- 型：F5、F1
- 場所：`Exchange/LargeTriple.lean:788`、`:815`（`fun w ↦ card n / 2 - μ w`）、`Exchange/RealVectors.lean:437`、`:731`（`fun w ↦ (j : ℤ) - M w`、別に `hj : card n = 2 * j`）、`Exchange/ConeImage.lean:357`、`:412`（`targetWeight n μ`。Lib に定義がある）、`Exchange/ExplicitMatching.lean:185`、`:215`、`:281`、`:461`（`hγ : γ = fun τ ↦ (card l - card (ι τ) : ℤ)` を仮定として渡す）
- 直し方：`targetWeight` にそろえる。`hγ` の形の仮定は、重みを直接書く。
- 確かさ：読んだ。

**26. 降下の主張が 5 段に重なっている**
- 型：F5、F7
- 場所：`Exchange/RemovingPlanes.lean:517`、`:571`、`:599`、`:635`、`:653`、`:674`
- 何が起きているか：`of_planeConstantTerm_eq`（一般形）→ `cone`／`dualCone`（符号ごと）→ `removePlaneVector_spec`（`match` でまとめる）→ `exists_…_removing_plane`（`∃ x₀`）→ `exists_…_removing_planes`（p 枚）。最後の二つは「ある `x₀`」としか言わず、`removePlaneVector` を忘れます。小さい側は `realSlice A U 0 y` と明示されます。
- 直し方：一枚外す写像 `removePlaneVector` とその p 回の合成を定義し、主張は等式で 1 本にする。
- 確かさ：読んだ。

**27. 仮定として渡される、いつも成り立つ等式 `h_std`**
- 型：F4
- 場所：`Exchange/LargeTriple.lean:661`、`:846`（`h_std : stdRowDatum σ' χ (adaptedFrame …).dualL = (adaptedFrame …).stdDatum fun x ↦ ε * invOnUnits χ x.det`）、`Exchange/StableSpacesStandardData.lean:73` `IntegralFrame.rowDatumScalar_spec`
- 何が起きているか：この等式は `rowDatumScalar_spec` で `ε = A.rowDatumScalar χ σ`（絶対値 1）としていつも成り立ちます。それでも補題は `ε` を自由な数として仮定に取ります。docstring も「assumed to be `ε` times the standard datum」。同じ形の仮定 `hΦ_std` が `:155`、`:200`、`:238`、`:302` にもあります（こちらは `N` も自由）。
- 直し方：`ε` を `rowDatumScalar` に固定して仮定を消すか、仮定に `IsStdDatumOf` のような名前を付ける。
- 確かさ：読んだ。

**28. `[U(0)]` の体積が、1 と分かっているのに記号のまま主張に出る**
- 型：F1、F5
- 場所：`Exchange/TheoremForPartners.lean:633`、`:677`（`(stdSpace E Empty).quotMeasure.real Set.univ`）、`Exchange/ExplicitMatching.lean:945` `integral_one_quotMeasure_of_isEmpty`（階数 0 なら `∫ 1 = 1`）
- 直し方：体積を 1 に書き換えた形で述べる。
- 確かさ：主張は読んだ。二つの式が同じ数を表すことは型からの判断です。

**29. ほぼ同じ補題の組**
- 型：F5
- 場所と中身：
  - `Exchange/RealVectors.lean:759` `gram_signMatrix_fromRows_one_zero` と `Exchange/LargeTriple.lean:617` `gram_sum_fromRows_one_zero`：枠 `(1; 0)` のグラム行列。ℂ の符号行列と E の `V'.J`。
  - `Exchange/TheoremForPartners.lean:131` `neg_mem_flipSpace_Gamma_iff` と `Exchange/RemovingPlanes.lean:65` `neg_mem_neg_Gamma_iff`：反対の空間の有理点。`flipSpace U` と `W.neg` という二つの「反対の空間」がある（定義が同じかどうかは確かめていません）。
  - `Exchange/LargeTriple.lean:823` `adeleMatrix_inv_sum_mul_mul_fromRows`、`:481` `map_snd_adeleMatrix_inv_mul`、`Exchange/RealVectors.lean:747` `atRealPlace_inv_sum_mul_fromRows`。
  - `Exchange/LargeTriple.lean:957` と `:984`（`hasIntegrableTerms_and_centreCoeff_thetaLarge_eq_zero`／`…thetaSmall…`）。
  - `Exchange/ConeImage.lean:433` `exists_thetaLarge_cone_eq_mul` と `:482` `exists_thetaLarge_cone_eq`（後者は前者を `(B z)⁻¹ • v` に使うだけ）。
  - `Exchange/ConeImage.lean:422` `coneMellin` と `:171` `HasPosMellinTransform.integral_pos` の中の同じ積分。
  - `Exchange/ExplicitMatching.lean:371` `evalStackedDetFactors_spec` と `:394` `exists_eval_stackedDet_eq`。
  - `Exchange/OneSquare.lean:159` `integrableKernelBound_spec` と `:196` `exists_integrable_kernel_bound`。
  - `Exchange/RemovingPlanes.lean:135` と `:191`（後者は 3 行の特殊化）。
  - `Exchange/OneSquare.lean` の up／down の鏡像：`modKernel_single_sum_left`／`_right`（`:256`、`:279`）、`upIntegrand`／`downIntegrand`（`:299`、`:307`）、`integral_upIntegrand`／`integral_downIntegrand`（`:414`、`:445`）、`pairTransposedLift_comp_pairLift_mul`／`pairLift_comp_pairTransposedLift_mul`（`:577`、`:616`）。up の側だけ評価の補題が 3 本ある（`:336`、`:356`、`:371`）。
- 直し方：鏡像は転置で一方から他方を出す。存在版と明示版はどちらか一方に。
- 確かさ：読んだ。

**30. 連言で束ねた主張**
- 型：F7
- 場所：`Exchange/LargeTriple.lean:297`（(a)(b)(c)）、`:957`、`:984`、`Exchange/RemovingPlanes.lean:74` `isForm_neg_iff_and_integral_neg`、`:206` `exists_thetaLarge_thetaSmall_eq_circle_mul`、`Exchange/OneSquare.lean:918` `equivariant_and_exists_sum_eq_of_areMatched`（既にある 2 補題と 1 定理の連言）
- 直し方：分けて、使う側で必要なものを引く。
- 確かさ：読んだ。

**31. 階数の関係が、型の同値と自然数の等式に散らばっている**
- 型：F6、そのほか
- 場所：`Exchange/ExplicitMatching.lean:769`（`j : m ⊕ l ≃ n`、`f : p ⊕ l ≃ b`、`σ : b ⊕ a ≃ n`、`e : p ⊕ a ≃ m`、`hd : card a = card b + 2 * d`、`hs₀ : card n = 2 * card l + 2 * s₀`）、`Exchange/TheoremForPartners.lean:781`（`emptySum Empty n` で「余分な行が 0 本」）、`Exchange/RemovingPlanes.lean:653`（`σ`、`σ'` が階数の関係を言う、と docstring）
- 何が起きているか：docstring が「Index types stand for their cardinalities」と断っています。添字の型 6 個、同値 4 個、等式 2 個の間の関係（`m = p + a`、`n = m + l = b + a`、`b = p + l` は互いに従属）を読む人が解く必要があります。
- 直し方：符号つきの分解を一つの構造体（`SignedSplit`：正の部分 p、負の部分 l、補空間 a）にまとめる。
- 確かさ：読んだ。

**32. 具体的な数：殻の `2⁻¹`、`2`、トーラスの指数 `2`、`1`**
- 型：F1
- 場所：`Exchange/ConeImage.lean:154`（`‖a w‖ ^ 2 ∈ Set.Icc 2⁻¹ 2`）、`:205–206`（`Set.Icc (2⁻¹ * ∑ …) (2 * ∑ …)`）、`Exchange/ExplicitMatching.lean:247`（`frameTorus`：p の上で `z⁻¹ ^ 2`、a の上で `z⁻¹`）、`:252`（行列式 `z⁻¹ ^ (2 * card p + card a)`）、`:284`（`z⁻¹ ^ (card a * ∑ τ, card (ι τ))`）、`Exchange/RealVectors.lean:436`（`^ (M w * 2)`）、`:444`（`‖∏ w, (x w).det ^ N w‖ ^ 2`）
- 何が起きているか：殻の `1/2` と `2` は bump の台を決めるための任意の数です。トーラスの指数 2 と 1 は、p の変数と a の変数を次数で分けるための重みと読めます。
- 直し方：殻は「`x_B` の長さの近く」という性質（`0 < c₁ < 1 < c₂`）で述べる。トーラスは「p と a を分ける重み」に名前を付ける。
- 確かさ：式は読んだ。トーラスの指数の役割は docstring（`ExplicitMatching.lean:60–68`）からの推測です。

**33. `IsTameFor.inv_rankTwist_inv` の重みが整理されていない式で出る**
- 型：F1
- 場所：`Exchange/OneSquare.lean:117`
- 何が起きているか：`IsTameFor 𝔪 (rankTwist ν⁻¹ N)⁻¹ (-(-μ + fun _ ↦ (↑(card N / 2) : ℤ))) χ`。docstring は「of some weight `μ'`」。値は `μ − ⌊N/2⌋` です。
- 直し方：`μ - fun _ ↦ card N / 2` と書くか、`rankTwistWeight` を定義する。
- 確かさ：読んだ。

**34. 名前と中身が合わない、紛らわしい名前**
- 型：F6
- 場所と中身：
  - `Exchange/RealVectors.lean:448` `frameBumpSection_spec`：`frameBumpSection` という定義は無い（あるのは `frameBumpDensity` と `normalizedRealSection`）。`:662` `unitaryFrameBlocks_spec` も同じ。
  - `Exchange/ExplicitMatching.lean:769` `exists_stdClassSum_eq_mul_integral_modKernel` と `:861` `exists_mul_stdClassSum_eq_integral_modKernel`：`mul` の位置だけが違う。前者は `c' * 類の和 = c * α(det g) * 積分`、後者は `c * 類の和 = 積分`。
  - `Exchange/LargeTriple.lean:391` `thetaLarge_eq_apply_one_of_even_rank`：内容は「定数である」。
  - `Exchange/NegativeIndices.lean:119` `lineRotationMatrix_forms`。
  - `Exchange/TheoremForPartners.lean:138`：`namespace New.Exchange` の中で `_root_.New.AreMatched.right_eq_pow_mul_apply_smul` を宣言。
  - 名前空間：`ExplicitMatching.lean` と `MatchingPartners.lean:61` は `New.Rows`、`MatchingPartners.lean:131` は `New`、ほかは `New.Exchange`、`New.Space.Splitting`。
- 確かさ：読んだ。

**35. docstring どうしの食い違い**
- 型：そのほか
- 場所と中身：
  - `Exchange/StableSpacesStandardData.lean:57–58` は枠を「column blocks L, K, I … row blocks L', K', I'」、`:225–226` と `:275–277` は「column blocks K, I, L … row blocks K', I', L'」と書く。コードは `A.L.fromCols (A.K.fromCols A.I)`（`:65`）。Lib の `IntegralFrame` の定義での並びは確かめていません。
  - `Exchange/ConeImage.lean:35–37` は `SplitTameChar` を「all `μ w > 0`」と説明し、`VanishingDescends.lean:20` は「a tame character of weight `μ`」とだけ書く。Lib の定義には `weight_pos` がある。
  - `Exchange/ExplicitMatching.lean:852` の docstring は `μ = α⁻¹ υ ^ (b + d)` と、重みの `μ` と同じ文字を指標に使う。
- 確かさ：docstring を読んだ。

**36. `HasPosMellinTransform` と、その実体の `coneDensity`**
- 型：F4（軽い）、F2
- 場所：`Exchange/ConeImage.lean:171`、`:339` `coneDensity`、`:351` `exists_coneIntegrand_eq_smul`（`∃ ρ, HasPosMellinTransform ρ ∧ …`）、`:436`（`∃ B : ℝ → ℝ, (∀ z, 0 < B z) ∧ AnalyticOnNhd …`）
- 何が起きているか：構造体は欄 2（可積分、積分が正）で、どちらも条件です。`ρ` は証明の中では `coneDensity X β`、`B` は `coneMellin ρ` ですが、主張では `∃`。`B` が「`ρ` のメリン変換」であることは主張から読めません。
- 直し方：`B := coneMellin (coneDensity X β)` を主張に出す。
- 確かさ：定義と主張は読んだ。証明の中で `ρ` と `B` がこの定義であることは、定義の docstring（「Rewritten from …」）からの推測です。

**37. `exchange_of_matches` と `exists_rowColExchangeIdentity_of_even_rank` で、符号の条件と `y` の型が微妙に違う**
- 型：F5、F6
- 場所：`Exchange/TheoremForPartners.lean:308`（`y : PairFock E s u`、`h_signs : negCount u + negCount s = card b + negCount t`）、`:346`（`y : PairFock E u s`、`h_signs : negCount s = negCount t + negCount u`）
- 何が起きているか：前者は `(W, U⁻)` の側、後者は `(U, W)` の側で述べ、`flipSpace U` と `adjointDatum` で行き来します。前者の呼び出しでは `U` に `flipSpace U` を入れるので、同じ `u` が二つの補題で別の符号を指します。
- 直し方：反対の空間を引数に取る補題は、引数の名前を `U⁻` に当たるもの（`Uneg`）にする。
- 確かさ：読んだ。

---

## 3. ファイルごとの読んだ範囲

| ファイル | 行数 | 定義・定理 | 読んだ範囲 |
|---|---|---|---|
| `ConeImage.lean` | 504 | 6・17 | 全部の主張と docstring を読んだ。証明は読んでいない。 |
| `EquivariantDifference.lean` | 355 | 1・11 | 全部の主張と docstring を読んだ。証明は読んでいない。 |
| `ExplicitMatching.lean` | 1,012 | 10・28 | 全部の主張と docstring を読んだ。証明は `exists_stdClassSum_eq_mul_integral_modKernel` と `exists_mul_stdClassSum_eq_integral_modKernel` だけ。 |
| `LargeTriple.lean` | 1,192 | 6・30 | 全部の主張と docstring を読んだ。証明は `rowColExchangeIdentity_of_periods` だけ。 |
| `MatchingPartners.lean` | 644 | 8・22 | 全部の主張と docstring を読んだ。証明は読んでいない。 |
| `NegativeIndices.lean` | 537 | 2・15 | 全部の主張と docstring を読んだ。証明は読んでいない。 |
| `OneSquare.lean` | 1,071 | 4・29 | 全部の主張と docstring を読んだ。証明は読んでいない（`exchange_identity` を呼ぶ行だけ確かめた）。 |
| `RealVectors.lean` | 978 | 17・26 | 全部の主張と docstring を読んだ。証明は `exists_rowColExchangeIdentity_sum` だけ。 |
| `RemovingPlanes.lean` | 714 | 1・20 | 全部の主張と docstring を読んだ。証明は読んでいない。 |
| `StableSpacesStandardData.lean` | 865 | 4・16 | 全部の主張と docstring を読んだ。証明は読んでいない。 |
| `TheoremForPartners.lean` | 1,165 | 6・25 | 全部の主張と docstring を読んだ。証明は冒頭に挙げた 6 本。 |
| `VanishingDescends.lean` | 189 | 1・4 | 全部の主張と docstring を読んだ。証明は読んでいない。 |

読み方について：証明を省いた写しをスクリプトで作って読みました。主張が `let …` で始まるものは、省かれた結論を元のファイルで読み直しています。

確かめていないこと：
- Lib の側の定義は、`lValueProd`、`lValueProdInt`、`lSharp`、`thetaLarge`、`cone`、`dualCone`、`coneIntegrand`、`IsEquivariantLift`、`SplitTameChar`、`SquareLaw`、`stdColDatum`、`stdRowDatum`、`rankTwist` の本文と、`exists_planeConstantTerm_eq_thetaLarge_cone`、`lValueProdInt_succ` の主張だけを見ました。`AreMatched`、`IsPairEdge`、`IsEdgeFamily`、`IntegralFrame`、`planeConstantTerm`、`flipSpace`、`Space.neg` は場所を確かめただけで本文は読んでいません。
- 1.2 節の 4（L 値が続いた点で出る理由）は、`exists_rowColExchangeIdentity_of_even_rank` の証明と `RemovingPlanes.lean` の主張、Lib の二つの主張から組み立てた読みです。`exists_rowColExchangeIdentity_removing_planes` の証明の中で添字が一枚ごとに 1 ずつ下がることは、主張の形（`ℓ` が変わらない）からの判断で、証明は読んでいません。
- 1.2 節の 5 の段取りは、`TheoremForPartners.lean:394–425` の節の説明と各補題の主張からの読みで、証明を読んだのは「平面を足す」と「消滅」の二つだけです。
