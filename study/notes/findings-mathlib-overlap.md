# Mathlib と重なる定義：使われ方と、合わせた時の主張の形

読むだけの調査です。対象の版は `grh-snapshot` と、その中の Mathlib です。Lean では何も試していません。
数は、断りがなければ `users.py` で数えた「直接の使い手」の数です。対象そのものは数に含めません。前の調査（`MATHLIB_DUP_B.md`、基準 `f4c87c55`）とは基準が違うので、数が少しずれます。
見立ての記号：(ア) Mathlib の定義を主にして述べ直す。(イ) Mathlib の定義の上に、こちらの形を一段はさむ。(ウ) 自前のまま。

## 1. 結論

| # | 対象 | 見立て | 決め手 |
|---|---|---|---|
| 1 | `gaussVal`・`ellVal` | (ウ)。橋の補題を一つ足す（(イ) の最小形） | New の使い手 14 宣言は、足し算の形（根の数え上げ、β + s₀ρ）で使う。主に使う「一般の点で等号」と「根による分解」は Mathlib に無い。Mathlib から借りられるのはガウスの補題だけで、いまは 4 行 |
| 2 | `LongExactSeq`・四/五の補題 | (イ) | 使い手は打ち切り番号 r の帰納法を要る。次数ごとの補題は `Algebra/FiveLemma` に同じ型である |
| 3 | `newtonPoly` | (ウ) | 使い手は冪の跡を代入する多項式そのものと、二つ目の添字の漸化式を使う |
| 4 | `IsSqZeroExt` | (ウ)＋同値の補題 | 任意の全射 ψ についての述語が要る。Mathlib に述語は無い |
| 5 | `haarU` | (ウ) | 定数 1 までの比較とケイリー座標の公式を使う。一意性からは出ない |
| 6 | `IsCutoff`・`orbitMeasure` | (ウ)＋離散の場合の橋 | 離散でない群と、指示関数でない重みを実際に使う |
| 7 | `ideleAbs` | 有限の因子だけ (イ)、全体は (ウ) | 有限の因子は Mathlib の `‖x.2‖` と同じ式。無限の側は 8 と一緒にしか動かせない |
| 8 | アデール環 `𝔸 E` | (イ)。有限の部分はすでに (ア) | `𝔸f E` は Mathlib の `FiniteAdeleRing` そのもの（使い手 5494）。無限の部分は CM 型 Φ で ℂ に置いた座標で、行列・ユニタリ群・共役に要る（使い手 2328） |
| 9 | `decompGroup`・`inertiaGroup`・`IsFrob`・`IsProGalois` | `decompGroup` は (ア)、`inertiaGroup`・`IsFrob` は (イ)、`IsProGalois` は (ウ) | 抽象の群 Γ は実際に使う（`ker χ`、開部分群、分解群をそのままガロア群にする）。Mathlib の `IsGaloisGroup`・`Ideal.inertia`・`IsArithFrobAt` も抽象の群で書いてあり、合う。合わないのは「付値部分環」と「素イデアル」の違い |
| 10 | 連続コホモロジー | (ウ)。将来 (イ) | 使い手の大半はコサイクルの具体式と個数を使う。Mathlib の連続版は斉次で、長完全列も制限も無い |
| 11 | `U J` | (ウ)。`J = 1` だけ (イ) | 不定符号・有理形式 `V.J`・分裂形式で、J は本当に一般に使われる |
| 12 | `BdRPlus` | (イ)。後回しでよい | Mathlib の `BDeRhamPlus` は環だけで、DVR・θ・ξ が TODO |
| 13 | `IsProfiniteRing` | (ウ)。名前は変える | 中身は「{N R} の位相でコンパクト」。一つのイデアルの冪の完備性では表せない |
| 14 | コーシー・ビネ | (ウ)。二つの形を一つに | 証明はすでに Mathlib の外積の基底から 15 行ほど。使い手 3 は一般の長方形の形を要る |
| 15 | アダマールの不等式 | (ウ) | 使い手 2 はどちらもグラム行列の形。フィッシャーの不等式は別に要るので、その系として安い |
| 16 | `det_exp` | (ウ) | 使い手 4 のうち 2 は一般の行列で要る。Mathlib に行列式の微分も無い |
| 17 | 付値の対の上のスミス形・エルミート形 | (ウ)。ただし使い手の整理が先 | スミス形そのものの使い手は 16（New は 3）。多いのはエルミート形（33）と、`Option` で運ぶだけの引数（49）と、関係の無いリストの補題（14） |
| 18 | CM の形式群の座標 | `formalParam` は (ウ)、`inverseFormalParameter`・`piPrimeFormalSeries` は定義をやめる | 二変数の群法則はどこにも出ない。逆は Mathlib の `substInv` をそのまま呼んでいる |

## 2. 対象ごとの節

深く調べたのは 1、8、9 と、3 節の 14〜17 です。2〜7、10〜13、18 は要点です（下請けの調査を、私がまとめた）。

### 1. ガウス付値 `gaussVal`、`ellVal`、`ellAddVal` ↔ `Polynomial.gaussNorm`

読み方：定義のファイル（`Lib/General/NumberTheory/GaussValuation.lean`、673 行）は証明まで全部読んだ。New の使い手 14 宣言は主張を読んだ。分類は私が主張から付けた。

#### 定義
- `ellVal x = −log_ℓ ‖x‖`（x ≠ 0）、`ellVal 0 = ⊤`。値は `ℝ≥0∞` で、負の値は 0 に切る（`ENNReal.ofReal`）。場所は `Lib/General/NumberTheory/PadicAlgebraicClosure.lean:55`。
- `ellAddVal : AddValuation ℤ̄_ℓ ℝ≥0∞` は、`ellVal` を整な元に制限したもの。切り捨ては整な元では起きないので、ここで初めて加法的な付値になる。
- `gaussVal ρ g = inf_i ( v(y_i) + ρ i )`（g = Σ y_i Yⁱ ∈ ℤ̄_ℓ[Y]、ρ ∈ ℚ≥0）。
- 証明の筋：一般の点の補題 `exists_forall_ellVal_eval_eq_gaussVal`（有限個の g_i について、v(y) ≥ ρ で v(g_i(y)) = v_ρ(g_i) となる y がある）を先に示す。剰余体が無限であることを使う。ガウスの補題 `gaussVal_mul` は、そこから 4 行で出る。

#### 使われ方
- `gaussVal` の族（14 宣言）の直接の使い手は 21。Lib は 8 で、全部同じファイルの中。New は 13 で、全部 `New.GoodTwists.Selmer`（`Line` 1、`RootsOfUnity` 6、`StickelbergerLine` 6）。New の `gaussVal_tiePolynomial_le`（`Line`）も対象の名前に入るので、New は合わせて 14。
- `ellVal` の直接の使い手は 153（`Lib.General.NumberTheory` 58、`New.GoodTwists.Selmer` 56、`New.LowerBound.RegularFamily` 16、`New.GoodTwists.Denominators` 11 ほか）。
- `ellAddVal` の使い手は 4 で、全部同じファイルの中。

New の 14 宣言を、使う性質で分けた（重なりがある）。

| 分類 | 数 | 代表（主張を一行で） | Mathlib |
|---|---:|---|---|
| (a) 単数の係数と積の加法性からの上界 | 4 | `eulerPolynomial_spec`：v_ρ(R) ≤ 2rρ。`gaussVal_tiePolynomial_le`：v_r(P¹) ≤ s₀ r | 単数の係数：`le_gaussNorm`。積：`gaussNorm_mul` |
| (b) 評価の下界 v(g(y)) ≥ v_ρ(g)（v(y) ≥ ρ） | 3 | `exists_updateCoordinate_le`、`exists_point_ellVal_universalChar_le` | 無い（短く足せる） |
| (c) 一般の点で等号 | 3 | `exists_ellVal_eval_le_gaussVal`：(1+X)^j P ≡ R mod (1+X)^{p^N} − 1、v_ρ(R) < Nρ ⇒ ∃y、v(y) ≥ ρ、v(P(y)) ≤ v_ρ(R) | 無い |
| (d) 根による分解 | 5 | `ellVal_eval_add_card_mul`：v(y) = r なら v(g(y)) + #R_r · r = v_r(g) + Σ_{α∈R_r} v(y − α)。`sum_card_rootsOfValuation_mul_le`：Σ_h #R_h ρ_h ≤ v_ρ(g) | 無い |
| (e) ρ について単調 | 1 | `exists_updateCoordinate_le` | 確認できなかった |

#### 主張の並べ書き
c = ℓ^{−ρ}、‖g‖_c = max_i |y_i| cⁱ（Mathlib の `gaussNorm ‖·‖ c g`）と置く。v_ρ(g) = −log_ℓ ‖g‖_c（g = 0 では ⊤ と 0）。

1. ガウスの補題
   - (i) v_ρ(fg) = v_ρ(f) + v_ρ(g)。
   - (ii) ‖fg‖_c = ‖f‖_c · ‖g‖_c（`gaussNorm_mul`。v が非アルキメデスの絶対値で c > 0）。
   - 同じ重さ。Mathlib の証明は「最小の添字の係数」を見る直接の証明。こちらは一般の点から出す。
2. 根による分解（`gaussVal_eq_add_sum_roots`）
   - (i) v_ρ(g) = v_0(g) + Σ_{α} min(v(α), ρ)（α は ℤ̄_ℓ の中の根、重複込み）。
   - (ii) ‖g‖_c = ‖g‖_1 · ∏_{α} max(|α|, c)。
   - (ii) も読める。ただし使い手は、これを ρ_h = 1/φ(p^h) ごとの根の個数に分け、調和級数と比べる（`exists_le_weighted_rootCount`：Σ_h 1/(h+1) と δ の比較）。和の形の方がそのまま書ける。
3. 使い手の主張（`exists_point_ellVal_universalChar_le`）
   - (i) v(P(y)) ≤ β + s₀ρ、v(y_j) ≥ ρ。
   - (ii) |P(y)| ≥ ℓ^{−β} · c^{s₀}、|y_j| ≤ c。
   - (i) の方が読みやすい。β は長さ（`length`）から来る量で、足し算で集まるから。

一般性の違い：Mathlib の `gaussNorm` は、任意の環と、任意の `v : F`（`FunLike F R ℝ`）の上にある。積の公式には `AbsoluteValue R ℝ` と非アルキメデス性が要る。こちらは ℤ̄_ℓ だけ。この証明はほかの環で使っていない。

#### Mathlib の側にあるもの・足りないもの
- ある：`Polynomial.gaussNorm`、`le_gaussNorm`、`exists_min_eq_gaussNorm`、`gaussNorm_mul`、`isNonarchimedean_gaussNorm`、`gaussNorm_C`、`gaussNorm_eq_zero_iff`（`Mathlib/RingTheory/Polynomial/GaussNorm.lean`）。内容（content）との関係は `Mathlib/RingTheory/DedekindDomain/GaussLemma.lean`。
- 無い：(b) 評価の不等式、(c) 一般の点、(d) 根による分解、ℤ̄_ℓ の上の `AbsoluteValue`（ノルムの制限で数行と推測）。
- ℚ̄_ℓ の上の加法的な付値（v(ℓ) = 1）も Mathlib に無い。乗法の `Valued.v`（値は ℝ≥0）だけ。

#### 見立て：(ウ)。橋の補題 `gaussVal ρ g = −log_ℓ ‖g‖_{ℓ^{−ρ}}` を一つ足す
- 決め手：(c) と (d) が使い手の中心で、Mathlib に無い。(c) は残るので、ガウスの補題を Mathlib から借りても証明は 4 行しか減らない。
- 足し算の形を残す理由：使い手は和で数える（根の個数 × 半径、β + s₀ρ）。
- (イ) を本気でやるなら：`gaussVal := −log_ℓ ∘ gaussNorm` と定義し直し、`gaussVal_le_coeff`・`gaussVal_mul` を Mathlib から出す。触るのは 1 ファイル、10 宣言ほど（推測）。対数、⊤、ρ ∈ ℚ≥0 の実数冪の扱いが増える。
- 別の論点：`ellVal` の 0 での切り捨て。ℤ̄_ℓ の外では加法的でない。値を `WithTop ℝ` にして切らない形にするかは、人が決める点（4 節）。

### 2. `LongExactSeq` と四・五の補題 ↔ `Algebra/FiveLemma`、`Abelian/DiagramLemmas/Four`

読み方：定義と四・五の補題は証明まで。使い手は代表 4 の主張と機械の集計。

- 定義：ℕ 添字の `A n, B n, C n : Ab` と `f n, g n, δ n`。`f 0` 単射と各所の `Function.Exact`。`Lib/Cohomology/Etale/LongExactSequences.lean`。
- 外の直接の使い手 31。New は 0。

| 分類 | 数 | 代表 |
|---|---:|---|
| 打ち切った四・五の補題（`BijectiveUpTo r`） | 6 | `ContinuousUpTo.of_cech` |
| 一つの項での完全性 | 10 | `isCohomEquiv_iff_subsingleton` |
| 列・射を作る | 6 | `truncMap.longExact` |
| `exact_of_shortComplex_exact` だけ | 4 | `abTensor_shortExact` |
| 図式追跡を直接、族の積 | 4 | `H.pi_bijective` |

- 並べ書き：(i) `BijectiveUpTo b r ∧ BijectiveUpTo c (r−1) ⇒ BijectiveUpTo a r`。(ii) 次数ごとの四項の窓に `AddMonoidHom.injective_of_surjective_of_injective_of_injective` などを当てる。使い手は r の帰納法なので (i) が要る。
- Mathlib：`Mathlib/Algebra/FiveLemma.lean` は `Function.Exact` で書いてあり、型が合う。`Abelian/DiagramLemmas/Four` は一般のアーベル圏で、この証明は使わない。ℕ 添字の長完全列は Mathlib に無い。
- 見立て (イ)：主張は残し、中身の追跡を Mathlib の補題に置く。1 ファイル 6〜8 宣言。

### 3. `newtonPoly` ↔ `MvPolynomial.psum`、`esymm`

読み方：定義、補題 3 の証明、使い手 2 の該当部分。

- 定義：N_{0,m} = 1、N_{j+1,m} = X_m N_{j,1} − j N_{j,m+1}（k[X₀, X₁, …]）。外の使い手 2（`Lib.GaloisRep`）。
- 使い方：(N1) eval_{X_m ↦ Σ_{a∈s} a^m} N_{j,1} = j!·e_j(s)。(N2) y^{m+1} = l^m y のとき、X_i ↦ τ(y^i) での値（m の漸化式に依る）。
- Mathlib の `mul_esymm_eq_sum` は根の環の中の関係式。使い手は「冪の跡 τ(yⁱ) を代入する多項式」を要るので、別の対象。
- 見立て (ウ)。書き換え 0。

### 4. `IsSqZeroExt` ↔ `TrivSqZeroExt`

読み方：定義、補題 4 の証明、使い手 3 の該当部分。

- 定義：`IsSqZeroExt ψ :⇔ ψ 全射 ∧ ∀ a b, ψa = 0 → ψb = 0 → ab = 0`。述語で、構成ではない。外の使い手 34、全部 `Lib.Shimura`。
- 使い方：「任意の平方零拡大 ψ について」と量化する定義 5（`IsEtaleChart` など）、仮定を渡すだけ 約 21、例を作る 3（`TrivSqZeroExt.fstHom` から）、性質を使う 5。
- `TrivSqZeroExt` は構成で、述語の置き換えにならない。k[ε] はすでに Mathlib の `TrivSqZeroExt k k`。
- 見立て (ウ)。`IsSqZeroExt ψ ↔ Surjective ψ ∧ (ker ψ)² = ⊥` を 1 つ足す（前の調査で Lean で示した）。

### 5. `haarU` ↔ Mathlib の Haar 測度

読み方：定義と 4 対象の証明。使い手は主張。

- 定義：haarU_J = (cayleyChart J)_*( 1_{det ≠ 0} · cayleyDensity_J / volU(n) · dy )。U(J) は不定符号も含む。外の使い手 15（New 5、全部 J = 1）。
- 使い方：ケイリー座標の積分公式 2、異なる J の間で定数 1 で運ぶ 4、J = 1 で全質量 1（極座標の公式）9。
- (i) φ_* haarU_J = haarU_{J'}。(ii) Mathlib の一意性では φ_* μ_J = c μ_{J'} まで。c = 1 は密度の正規化から出る。
- 見立て (ウ)。任意で `volume (U 1) = haarMeasure ⊤` を 1 つ。

### 6. `IsCutoff`・`orbitMeasure` ↔ `IsFundamentalDomain`

読み方：定義と主な補題の主張、使い手 8 の主張。証明は読んでいない。分類の数は概数。

- 定義：`IsCutoff ν β :⇔ β 可測 ∧ ∀x, ∫⁻_H β(h•x) dν(h) = 1`、`orbitMeasure ν μ = μ.withDensity (chosenCutoff ν)`。商の型は作らない。外の使い手 187（New 約 45）。
- 使い方：展開の恒等式（最多）、特定の作用で β を作る 約 12、β の選び方に依らない 約 6、余体積の有限性 約 6。
- 一般性：離散でない H（`besselHaar` の冪単群、`stageCutoffs_exist`）と、指示関数でない β（`isCutoff_sum_classWeight`）を実際に使う。Mathlib は可算群と基本領域だけ。
- 見立て (ウ)。離散の場合に「基本領域 ⇒ `IsCutoff`」の橋を任意で。`IsFundamentalDomain` はほとんど至る所の条件なので、そのままでは合わない。

### 7. `ideleAbs` ↔ アデール環のノルム

読み方：定義とファイル前半の証明。使い手は集計と主張の一部。

- 定義：|x| = ∏_{w∞} ‖x_w‖² · ∏ᶠ_v ‖x_v‖（`(𝔸 E)ˣ →* ℝ`）。外の使い手 158。
- 使い方：準同型として \|det g\|^s を書く 約 100、正値性 約 35、積公式 約 15、共役不変 10、連続性 6。
- 有限の因子は Mathlib の `‖x.2‖`（`FiniteAdeleRing.norm_eq_finprod_of_unit`）と同じ型の同じ式。`ideleAbs_apply` の外の使い手は 0 なので、定義の中身を差し替えても触るのは 1 ファイル 3〜5 宣言。
- Mathlib のノルムは `Norm` で、準同型ではない。使い手は `→*` に依る。
- 見立て：有限の因子は (イ)、全体は (ウ)。8 を動かす時に考え直す。

### 8. アデール環 `𝔸 E`、イデール ↔ `NumberField.AdeleRing`、`IdeleGroup`

読み方：定義と基本のファイル（`Lib/Adelic/FiniteAdeles/Basic.lean`）の宣言の一覧を読んだ。使い手は機械の集計（粗い）。代表は読んでいない。

#### 定義
- `𝔸f E := FiniteAdeleRing (𝓞 E) E`。**Mathlib の型そのもの。**
- `𝔸 E := (InfinitePlace E → ℂ) × 𝔸f E`。docstring は「E が総虚なら E のアデール環」。
- `toAdele : E →+* 𝔸 E`、x ↦ ((Φ_w x)_w, x)。Φ は `PlaceEmbedding`（各無限素点 w に、w を誘導する埋め込み E → ℂ を一つ選ぶ class）。
- `Ô`：全部の有限素点で整な元の部分環（自前）。

#### 使われ方
| 対象 | 直接の使い手 | 多いフォルダ |
|---|---:|---|
| `𝔸f`（Mathlib の型） | 5494 | `Lib.Weil.Construction` 325、`New.PoincareMap.RemainingTerms` 268 |
| `𝔸` | 2328（New 716） | `Lib.Weil.Periods` 177、`Lib.Weil.Construction` 162、`Lib.Weil.DualPair` 151、`Lib.SiegelWeil.Tower` 134 |
| `Ô` | 1406 | `New.PoincareMap.RemainingTerms` 178、`New.ThetaLift.EdgePairs` 106 |
| `toAdele`・`PlaceEmbedding` | 722 | `Lib.Weil.Periods` 71、`Lib.Adelic.Reduction` 63 |

`𝔸` の使い手 2328 を、同時に使うこちらの宣言で分けた（重なりあり。Mathlib の宣言は依存の表に無いので数えられない）。

| 分類 | 数 |
|---|---:|
| 行列群・ユニタリ群（`U`、`G`、`GInf`、`Gf`） | 1178 |
| 有理点（`toAdele`、`ratAdeles`、`ratVectors`、`ratMatrices`、`PlaceEmbedding`） | 707 |
| 加法指標（`stdAddChar`、フーリエ） | 184 |
| `ideleAbs` | 164 |
| 上のどれでもない | 701 |

`𝔸` を当てる体は、文字列で数えると、ほぼ全部 `E`（CM 体）。`𝔸 F`・`𝔸 K` は合わせて 10 か所未満。

#### 主張の並べ書き
- 対角の埋め込み
  - (i) toAdele x = ((Φ_w(x))_{w}, (x)_v) ∈ ∏_w ℂ × 𝔸f。
  - (ii) Mathlib：algebraMap x = ((x)_w ∈ K_w, (x)_v)。K_w は完備化（`v.Completion`）。ℂ との同一視 `ringEquivComplexOfIsComplex` は、w の標準の埋め込み（`InfinitePlace.embedding`）を通る。
  - 違い：標準の埋め込みは、Φ_w か、その共役か、どちらかに決まる。CM 型は Φ の選び方そのものが数学の内容。(ii) で書くと、Φ_w と標準の埋め込みの違いを、素点ごとに共役で直す必要がある。
- ユニタリ群：(i) g ∈ GL_n(ℂ) の成分に gᴴ (signMatrix s) g = signMatrix s。(ii) 成分が K_w の行列で、共役は K_w 上の自己同型として別に与える。Mathlib の `v.Completion` に `StarRing` があるかは確かめていないが、少なくとも ℂ の `star` とは定義が違う。
- 読みやすさ：(i) の方が読みやすい。無限の素点では、全部の議論（離散系列、ベッセル関数、ガウス関数）が ℂ の行列で書かれるから。

#### Mathlib の側にあるもの・足りないもの
- ある：`AdeleRing = InfiniteAdeleRing × FiniteAdeleRing`、`InfiniteAdeleRing.locallyCompactSpace`、`denseRange_algebraMap`、`ringEquiv_mixedSpace`、`IdeleGroup`、`IdeleClassGroup`、`AdeleRing.norm_def`、`norm_apply_of_isUnit`、`norm_algebraMap_eq_one_of_ne_zero`（積公式）。
- 無い：Haar 測度の正規化、加法指標・フーリエ、CM の共役（`star`）、整なアデール `Ô`、E が離散で余コンパクトであること、Φ による ℂ の座標。
- 前の調査が、全複素の E で `AdeleRing (𝓞 E) E ≃+* 𝔸 E` を Lean で作った。ただし標準の埋め込みを通す形で、Φ との整合性は別。

#### 見立て：(イ)。有限の部分はすでに (ア)
- 決め手：
  - 有限の部分 `𝔸f` は Mathlib の型で、使い手 5494 はすでに Mathlib の上にある。
  - 無限の部分は「Φ で ℂ に置いた座標」で、行列・ユニタリ群・共役（使い手の半分）がこの形を要る。
- (イ) の形：`𝔸 E` を「Φ による座標を付けたアデール環」と読み、環同型 `AdeleRing (𝓞 E) E ≃+* 𝔸 E`（Φ に合わせて素点ごとに共役を入れたもの）を一つ置く。Mathlib のノルム・積公式・イデール群はこれを通して使う。
- (ア)（`𝔸 E` を捨てる）は 2328 宣言、259 ファイル以上で、現実的でない。
- 確かでない所：`Ô` を Mathlib の言葉（制限積の整部分）にできるか。Mathlib の `FiniteAdeleRing` に整な部分環の名前は見つけられなかった。

### 9. `decompGroup`、`inertiaGroup`、`IsFrob`、`IsProGalois` ↔ Mathlib

読み方：定義のファイル（`Lib/ClassField/GaloisActions/GaloisDefs.lean`）の冒頭と定義を読んだ。Mathlib の `Frobenius.lean`、`IsGaloisGroup`、`Ideal.inertia` の定義を読んだ。使い手は機械の集計と名前。証明は読んでいない。

#### 定義
- 群 Γ は抽象の群で、体 Ω に `MulSemiringAction` で作用する。素点は付値部分環 A ⊆ Ω。
- `decompGroup Γ A := stabilizer Γ A`（**Mathlib の `MulAction.stabilizer` の別名**）。
- `IsFrob A q σ :⇔ σ ∈ stab(A) ∧ ∀x ∈ A, σx − x^q ∈ 𝔪_A`。q は引数。
- `inertiaGroup Γ A := {σ | IsFrob A 1 σ}`。
- `IsProGalois Γ K Ω`：Mathlib の `IsGaloisGroup Γ K Ω`、`IsGalois K Ω`、位相群、コンパクト、完全不連結、点の安定化群が開、を束ねた class。

#### 使われ方
| 対象 | 直接の使い手 | 多いフォルダ |
|---|---:|---|
| `decompGroup` | 359 | `Lib.GaloisRep.Main` 48、`Lib.ClassField.Places` 35、`New.GoodTwists.Selmer` 25 |
| `inertiaGroup` | 389 | `New.GoodTwists.Selmer` 51、`Lib.ClassField.Places` 42 |
| `IsFrob` | 209 | `Lib.ClassField.Places` 29、`Lib.Cyclotomic.Kolyvagin` 21、`New.GoodTwists.Selmer` 18 |
| `IsProGalois` | 274 | `Lib.ClassField.Global` 84、`Places` 75、`GreenbergWiles` 66。New は 4 |

`IsFrob` の使い手 209 を名前で分けた（概数、私の判断）。
- 存在と稠密性（チェボタレフ、`exists_isFrob`、`mostFrobenii`、`grunwald`）：約 25。
- 作用の値（σζ = ζ^q、`cyclotomicChar_eq`、`apply_eq_pow_of_isFrob`）：約 20。
- 群の中の性質（慣性の剰余類、冪、積、共役、写像に沿う `map`）：約 20。
- 適合性の定義（`IsCompatibleAt`：ρ(Frob) の特性多項式 = ヘッケ多項式、`IsWeilPair`、`IsAuxPrimeDataAt`）：約 15。
- 局所アルティン写像・相互律：約 20。
- 残りは個別の議論。

#### 抽象の群は実際に使っているか：使っている
- 引数の文字列の数（`inertiaGroup`・`decompGroup` の直後）：`Γ` 280、`Gal(Ω/E)` 245、`Gal(Ω/K)` 72、`Gal(Ω/ℚ)` 39、`Gp` 23、`G` 21、`Gal(Ω/E⁺)` 10。
- `IsProGalois` を、標準でない群に当てている：`ker χ`（12 か所）、開部分群 `U`、部分群 `V`、分解群 `D`。部分群を、その固定体のガロア群として、型を変えずに使うため。
- IsFrob の q：`w.q`・`v.q`・`residueCard`・`P.q`（基の剰余体の位数）と、`1`（慣性）と、`p`・`ℓ`（ℚ_p の剰余体の位数）がほとんど。

#### 主張の並べ書き
- フロベニウス
  - (i) IsFrob A q σ：σA = A、∀x ∈ A、σx ≡ x^q mod 𝔪_A。
  - (ii) Mathlib：`IsArithFrobAt R σ Q`：∀x ∈ S、σx ≡ x^{#(R/Q∩R)} mod Q。S は環、Q はその素イデアル、σ は S に作用する任意のモノイドの元。
  - 違い 1：素点が「体の付値部分環」か「環の素イデアル」か。局所の場合（Γ が A を保つ、`IsLocalGalois`）は S = A、Q = 𝔪_A でそのまま合う。大域の場合（Ω = ℚ̄、A は ℚ̄ の素点）は S = 𝓞_ℚ̄、Q = 𝔪_A ∩ 𝓞_ℚ̄ に置き換え、A での条件と同値であることを示す（Mathlib の `isArithFrobAt_localize` が同じ型の議論）。
  - 違い 2：Mathlib は q を引数に取らず、剰余体の位数に固定する。使い手の q はほとんどこれなので、引数が一つ減る。
- 慣性
  - (i) inertiaGroup Γ A = {σ | IsFrob A 1 σ}。
  - (ii) Mathlib：`Ideal.inertia Γ Q = {σ | ∀x ∈ S, σx − x ∈ Q}`（抽象の群）。`ValuationSubring.inertiaSubgroup K A` は分解群の部分群で、型が `L ≃ₐ[K] L` に固定。合うのは前者。
  - 「q = 1 のフロベニウスが慣性」という書き方は、(ii) では別の定義になる。読みやすさは (ii) の方が上（定義が素直）。ただし (i) の「二つのフロベニウスは慣性で違う」（`IsFrob.inv_mul_mem_inertiaGroup`）は、Mathlib にも `IsArithFrobAt.mul_inv_mem_inertia` がある。
- 分解群：(i) と Mathlib の `MulAction.stabilizer Γ A` は同じもの。

#### Mathlib の側にあるもの・足りないもの
- ある：`IsGaloisGroup`（抽象の群、`subgroup` のインスタンスで部分群を固定体のガロア群にする。主に有限群）、`MulAction.stabilizer`、`Ideal.inertia`（`AddSubgroup.inertia`）、`IsArithFrobAt`（`mem_stabilizer`、`mul_inv_mem_inertia`、`conj`、`exists_of_isInvariant`、`arithFrobAt`）、`InfiniteGalois`（`Gal(L/K)` と Krull 位相だけ）。
- 無い：付値部分環での言い方との同値、無限次の `IsGaloisGroup` に位相を付けた class（抽象の Γ から Krull 位相への同相）、チェボタレフ。

#### 見立て
- `decompGroup`：(ア)。中身はすでに `MulAction.stabilizer`。名前を残すかは好み。
- `inertiaGroup`・`IsFrob`：(イ)。Mathlib の `Ideal.inertia`・`IsArithFrobAt` を主にし、「付値部分環 A で書いた形」を同値の補題で一段はさむ。局所の場合はほぼそのまま。大域の場合は 𝓞_ℚ̄ の素イデアルとの同値が要る。
  - 量の目安：(イ) の橋だけなら新しい宣言 10〜20、1〜2 ファイル（推測）。定義を差し替えて使い手を書き換えるなら、`IsFrob` 209 と `inertiaGroup` 389 の使い手、約 80 ファイル。
- `IsProGalois`：(ウ)。Mathlib に対応する class が無い。中身は Mathlib の `IsGaloisGroup` を含むので、すでに半分は Mathlib の上。
- 確かでない所：大域の A が、いつも ℚ̄ の素点か（`ClosurePlace`）、ほかの Ω（ℚ̄_p、`PadicAlgCl`）でも IsFrob を使うか。`IsFrob.map`（Γ' → Γ、Ω → Ω' に沿って運ぶ）は両方を行き来しているので、両方あると推測。

### 10. 連続コホモロジー（`DiscreteModule`、`Z1`、`Z2`、`H2`、Hilbert 90、Shapiro）

読み方：定義と docstring、代表の主張。証明は `hilbert90_unitsRep` だけ。分類は集計と名前から。

- 定義：Z1 ρ = {f 連続 | f(gh) = f(g) + ρ(g) f(h)}、Z2 も非斉次の具体式、H2 = Z2/(B2 ∩ Z2)。係数は離散。H1 は定義せず、Z1 と余境界で扱う。
- 使い手 294（`GreenbergWiles` 113、`GaloisCohomology` 83、New 14）。
- 使い方：1-コサイクルの具体式と個数 約 150、2 次の類をコサイクルで作る（carry、カップ積） 約 60、制限・関手性・Shapiro 約 40、Hilbert 90 12。
- Γ は抽象だが、Mathlib の `continuousCohomology` も任意の位相群で書いてあり、妨げにならない。
- (i) `Finite (Z1 M.ρ)`。(ii) `Finite (ContinuousCohomology.cocycles X 1)`。Mathlib は斉次（C(Γ, C(Γ, M)) の不変元）で、f(gh) = f(g) + g f(h) が直接書けない。
- Mathlib に無い：非斉次の記述、連続の長完全列、制限・余制限、Shapiro、Hilbert 90、カップ積。
- 見立て (ウ)、将来 (イ)：外に見せる主張だけ `continuousCohomology` で言い直す橋（新しい宣言 10〜20、推測）。

### 11. ユニタリ群 `U J` ↔ `Matrix.unitaryGroup`

読み方：定義と代表 4。使い手は文字列の集計。

- 定義：U J = {g ∈ GL_n(R) | gᴴ J g = J}。直接の使い手 2689。
- 引数の数え上げ（407 モジュール）：変数・欄の `J` 490、`1` 430、`signMatrix s` 66、`stdSpace` の J 約 80、`splitGram`・`middleGram` 11。
- J は本当に一般に使う：有理形式 `Space.J`（E 上で 1 と合同とは限らない）、不定符号 `signMatrix`、分裂形式。
- J = 1 の橋はすでにある（`New.U_one_mem_unitaryGroup`）。
- 見立て (ウ)。J = 1 だけ `U 1 ≃* unitaryGroup` を置く (イ)。新しい宣言 2〜5。

### 12. `BdRPlus` ↔ `BDeRhamPlus`

読み方：定義とファイル冒頭。使い手は集計。証明は読んでいない。

- 定義：`BdRPlus := PrincipalCompletion (Amax[1/p]) (ξ)`。`Ainf`・θ は Mathlib の定義。直接の使い手 167（`New.GoodTwists.Lifting` 52）。
- 使い方：DVR と ξ 約 25、θ 約 20、ホッジのフィルトレーション t^n B_dR^+ 約 90、他の環からの写像 約 30、ガロア作用。
- Mathlib の `BDeRhamPlus` は `W(O♭)[1/p]` の ker θ 進完備化で、`CommRing` だけ。DVR・θ の延長・ker θ の単項性は Mathlib の TODO。
- 見立て (イ)、後回し：環同型を一つ作る（5〜15 宣言、推測）。いまは Mathlib から借りる補題が無い。

### 13. `IsProfiniteRing`

読み方：定義、補題 8 の主張、`isProfiniteRing_intAdeles` の証明。

- 定義：∀ x : ℕ → R、∃! L、∀ M ≠ 0、∀ᶠ N（超フィルタ）、M ∣ x_N − L。中身は「{M R} を 0 の近傍の基底とする位相でコンパクト・ハウスドルフ」。位相の profinite とは別物（例 𝔽_p[[t]]）。
- 使い手 17、全部 Lib。実例のインスタンスは `Ô E` だけ。使い方は、剰余の族の極限（ヒルベルト 90 の行列版へ）と、有限な剰余と、閉じている性質 3。
- Mathlib の `IsAdicComplete` は一つのイデアルの冪だけで、{(N!)} を表せない。
- 見立て (ウ)。名前を中身で（例：「{N R} 進でコンパクト」）。名前の変更なら 26 宣言、約 7 ファイル。

### 14〜17. 行列の補題

3 節にまとめた。

### 18. CM の形式群の座標

読み方：`Lib/CM/FormalGroup/FormalParameter.lean` の定義と主な証明。New の使い手は主張。

- 定義：`formalParam` = テイラー級数 y の、次数 ≡ 1 (mod q−1) の部分 T。`inverseFormalParameter := substInv T`（**Mathlib の `PowerSeries.substInv` を呼ぶだけ**）。`piPrimeFormalSeries` は T(π_p z) = g(T) となる整係数の g。
- 二変数の群法則はどこにも出ない。「形式群」は名前と文献だけ。
- 外の使い手 31（`New.ThetaFunction.CurveTheta` 18 など）。使う性質：T が 𝒪[[y]] の生成元、縮めた座標 Y の合同式 Y − Y^q ≡ z (mod π_p)、π_p 倍の級数。
- (i) どの形：一変数の T と Y。(ii) Mathlib から：逆はすでに `substInv`。`FormalGroup`（二変数の群法則）は合同式に使えない。(iii) 要らなくなるか：`inverseFormalParameter` と `piPrimeFormalSeries` は、存在の主張 ∃ g ∈ 𝒪[[X]]、T(π_p z) = g(T) ∧ … にすれば定義が要らない（推測、根拠は強い）。約 10 宣言、3 ファイル。
- 見立て：`formalParam` は (ウ)、名前は中身で（「y の ≡ 1 (mod q−1) 部分」「μ_{q−1} 同変な座標」など）。

## 3. (C) の対象：本当に要るか

### 14. コーシー・ビネ `det_mul_eq_sum_minors`

読み方：定義、証明、使い手 3 の証明を読んだ。

- 主張：A ∈ M_{k×I}、X ∈ M_{I×k} で、det(AX) = Σ_{S ⊆ I, |S| = k} det X_{S,·} · det A_{·,S}。S は Mathlib の `Set.powersetCard I k`。
- 直接の使い手 3。
  1. `Matrix.nnnorm_det_mul_le_maximalMinorNorm`（`New/LinearAlgebra/MinorNorm.lean`）：|det(AB)|_ι ≤ N(A) · N(Bᵀ)。N は最大の小行列式のノルム。超距離の不等式と組む。
  2. `sum_norm_det_fromCols_sq_le`（Lib）：Σ_S |det(…)|² ≤ ∏_b Σ_x |Z_{xb}|²。中で Σ_U |det Z_U|² = det(Z*Z) を使う。New の `completedColumnCoeffs_spec` が使う。
  3. `det_mul_eq_sum_increasing`（Lib、`SchurModule/TensorModel`）：同じ式を、狭義増加列の型で述べ直したもの。使い手 2（`GL.extendedTensor_dotProduct`、`det_sum_smul_X`）。
- (i) どの形：1 と 2 は一般の長方形の形を要る。k < |I| が本質（最大の小行列式、グラム行列）。
- (ii) Mathlib の部品から：**すでにそうなっている。** 証明は Mathlib の外積の基底（`Module.Basis.exteriorPower`、`exteriorPower.ιMultiDual_apply_ιMulti`）から、補題を一つ挟んで 15 行ほど。Mathlib に同じ主張は無い（`Binet` で検索）。
- (iii) 要らなくなるか：1 の超距離の評価は、外冪のノルムの関手性で言い直せるが、中身はコーシー・ビネと同じ。2 の Σ|minor|² = det(Z*Z) はコーシー・ビネそのもの。要らなくはならない。
- 見立て (ウ)。整理として、3 の増加列の形を 1 か所に寄せる（すでに系として出しているので、使い手 2 を `powersetCard` の形に直せば消せる）。Mathlib へ出す候補。

### 15. アダマールの不等式 `hadamard_det_inequality`

読み方：証明と使い手 2 の証明を読んだ。

- 主張：z ≥ 0（半正定値、複素）なら |det z| ≤ ∏_i |z_ii|。証明はフィッシャーの不等式（|det z| ≤ |det z₁₁| · |det z₂₂|）の帰納法。フィッシャーはオストロフスキー・タウスキーから（どちらも自前）。
- 使い手 2 は、どちらもグラム行列の形で使う。
  1. `norm_det_formGram_le`：|det (⟨v_i, v_j⟩_G)| ≤ ∏ ⟨v_i, v_i⟩_G ≤ e^{nh}。New の `covolumeLe_of_normSqAt_le`（`ProductFormula/TwistedLattice`）へ。
  2. `sum_norm_det_fromCols_sq_le`：det(Z*Z) ≤ ∏_b ‖Z_{·b}‖²。
- フィッシャーの不等式は、New の `CovolumeLe.sumElim` が直接使う。だから消せない。
- (ii) Mathlib から：Mathlib にあるのは成分で抑える `Matrix.det_le` と、シューア積の定理だけ。アダマール・フィッシャーは無い。グラム・シュミット（`gramSchmidt`、`gramSchmidt_triangular`）から det Gram(v) = ∏ ‖u_i‖² ≤ ∏ ‖v_i‖² を出す道はある。いまの「フィッシャーの系」より短くなる見込みは無い（推測）。
- (iii) 使い手を「グラム行列の形」だけに述べ直すのは自然（使い手 2 はどちらもそれ）。ただ証明の量は変わらない。
- 見立て (ウ)。

### 16. `det (exp M) = exp (tr M)`（`det_exp`）

読み方：証明と使い手 4 の証明を読んだ。

- 証明：t ↦ det(exp(tM)) · exp(−t tr M) の微分が 0。微分はヤコビの公式 `New.hasDerivAt_det_of_eq_one`（**これも自前**、Mathlib に行列式の微分の補題は見当たらない）。
- 使い手 4（`New.DiscreteSeries.Minors` 3、Lib 1）。
  1. `isBorelMatrix_exp_neg_lowerMask`、`det_reducedExp`：tr = 0 の行列（狭義三角の部分）で det = 1。
  2. `det_one_add_eq_exp_trace_logOneAdd`：‖X‖ ≤ 1/2 で det(1 + X) = exp tr log(1 + X)。一般の X。
  3. `logMinorRemainder_eq_zero`：Q 冪等で A_i と可換なとき、小行列式の展開の余りが 0。一般の行列。
- (i) どの形：2 と 3 は一般の形を要る。
- (ii) Mathlib から：Mathlib にあるのは `Matrix.exp` の補題（`exp_add_of_commute`、`BlockTriangular.exp`、`exp_conj`）だけ。シューアの三角化も行列式の微分も見当たらない。いまの証明（20 行ほど）より短い道は見つからない。
- (iii) 1 の 2 宣言は、`BlockTriangular.exp` と「三角行列の指数の対角は対角の指数」から det = 1 を出せる（後者は Mathlib に無いと推測）。2 と 3 は残る。
- 見立て (ウ)。Mathlib へ出す候補（ヤコビの公式と一緒に）。

### 17. 付値の対の上のスミス形・エルミート形

読み方：定義（`PairSplit.lean`）と主な主張、New の使い手 3 の証明を読んだ。分類は機械の集計（使っている対象の名前）。

#### 構成
- `IsValuationPair R`（R ⊆ A）：任意の a, b ∈ A は、ある冪等元 e ∈ R で a − e(a − b) の R 倍。例：付値環、有限アデール `𝔸f` と `Ô`、局所体の積。
- `ValuationPairOps R := (a b : A) → PairStep R a b`：上の e と係数を、関数として持ち運ぶもの（計算できる形にするため）。
- `smith_normal_form`：y = k · diag(d) · k'、k, k' ∈ GL_n(R)。d の整除関係は述べない。
- `hermite`：y = U_ι D、D は重みについてブロック三角。
- 関わるファイル：`SmithAlgorithm` 415 行、`HermiteAlgorithm` 283、`HermiteForm` 255、`PairSplit` 143、`IntegralLattices` 807（一部）、New の `ValuationMatrices` 282。

#### 使い手の分類（族の対象 101 宣言の、外の直接の使い手 112）
| 分類 | 数 | フォルダ |
|---|---:|---|
| S1 スミス形そのもの（`smith_normal_form`、`smithOfEquiv`、`exists_smith`、`smithFin`） | 16 | Lib 13（`Adelic` 5、`General` 5、`Weil` 2、`GaloisRep` 1）、New 3 |
| S2 エルミート形・原始的な補完（`hermite`、`primitiveMultiplier`、`clearColsOfOrder`、`exists_firstCols_iff`） | 33 | `New.PoincareMap` 9、`Lib.Weil` 5、`New.LowerBound` 5、`Lib.Adelic` 5 ほか |
| S3 `ValuationPairOps` を引数で運ぶだけ、またはインスタンス（`finAdele`、`locProd`、`ofValuationSubring`） | 49 | `New.PoincareMap` 約 40 |
| S4 `exists_fullOrder` だけ | 14 | `Lib.Weil` 5、`New.ThetaLift` 4 ほか |

- S3 の多くは `(ops : Option (ValuationPairOps P.integers) := none)` という省略できる引数（例：`IsLargeLatticeData.gauge`）。数学の内容は無い。
- S4 の `exists_fullOrder` は「有限型に、重複なく全部を並べたリストがある」という補題。スミス形と関係が無い。名前空間だけが `ValuationPairOps`。

#### New に残るスミス形の使い手 3
1. `ColengthDvd.of_det_dvd`（`New/ProductFormula/Colength.lean`）：det A ∣ z、im A ⊆ L ⇒ `ColengthDvd ⊤ L z`。スミス形で A = k diag(d) k' として、対角の場合に帰着する。使い手は `colengthDvd_mul_mul_of_smul_top_le`（2 回）。
2. `exists_mul_inv_eq_mul_diagonal`（`New/LinearAlgebra/ValuationMatrices.lean`）：J P⁻¹ = Q diag(t)、R Q = 1。使い手は `FrobeniusCycle.exists_originFunctions_factorization_det_dvd`（`New.HeckeColength`）。
3. `exists_elementary_divisors_mod_summand`（同じファイル）：Q の像 + A の像 = Q の像 + span{t_j U_j}。使い手は `exists_finset_card_le_smul_top_le_sup_span`。

#### 小行列式の議論で済むか
- 1 は置き換えられる見込み。前の調査（`study/notes/findings-quantities-AB-2.md`）によれば、`ColengthDvd` は小行列式のノルムで書くと κ(M, c) ≤ |z|^{−1} と同値で、`of_det_dvd` は ν(B^{−1}) = |det B|^{−1} にあたる。スミス形の代わりに要るのは、ヤコビの補小行列式の等式（B^{−1} の k 次の小行列式 = ±（B の補小行列式）/ det B）。これは Mathlib にも Lib にも無い。`adjugate` と `det_adjugate` はある。
- 2 と 3 は置き換えにくい。証明は、対角成分 t_i が w^δ を割らない添字 i の個数を数え、剰余体の上の次元で抑える（`card_le_mul_finrank_of_dual_rows`）。小行列式で書くと、単因子をフィッティング・イデアル（k 次の小行列式の生成するイデアル）で表すことになり、長くなる（推測）。
- 1〜3 の O は付値整域（`ValuationRing O`）。付値の対の一般形は要らない。付値整域の上のスミス形はベズー局所環の上の消去で、付値の対より易しい。Mathlib にあるのは単項イデアル整域の上の加群の基底の形（`Submodule.smithNormalForm`、`Basis.SmithNormalForm`）だけで、行列の分解 y = k diag(d) k' の形でも、付値整域の上でも無い（`ValuationRing → IsBezout` のインスタンスはある）。O が離散付値環なら Mathlib の単項イデアル整域の形で足りるが、使う所の O が離散かは確かめていない。

#### 見立て (ウ)。ただし整理が先
- 付値の対（有限アデール、局所体の積）の一般形を使うのは Lib の S1（13）と S2。Mathlib には何も無い。
- 整理の候補（数学の判断が要るものと、要らないもの）：
  - S4：`exists_fullOrder` を名前空間から出す（14 宣言、名前だけ）。
  - S3：`Option` で運ぶ引数をやめる（約 40 宣言、`New.PoincareMap`）。コードの質の問題。
  - New の 1：ヤコビの等式を足して、スミス形をやめる（新しい補題 1〜2、触る宣言 2）。
  - New の 2、3：付値整域の上のスミス形として残す。付値の対の形は使わない。

## 4. 人に聞くこと

1. **ガウス付値の値の型（1）**：
   - 選び方 A：いまのまま ℝ≥0∞ で足し算の形。帰結：使い手はそのまま。Mathlib とは橋の補題一つでつなぐ。
   - 選び方 B：Mathlib の `gaussNorm`（掛け算、最大値）を主にする。帰結：根の数え上げと β + s₀ρ の不等式が、すべて積と冪の形になる。
   - 付随する点：`ellVal` を ℤ̄_ℓ の外で 0 に切る形を残すか、`WithTop ℝ` で切らない形にするか。後者なら ℚ̄_ℓ 全体で加法的な付値になる。
2. **アデール環の無限の部分（8）**：「Φ で ℂ に置いた座標」を定義の一部とするか（いま）、Mathlib の完備化 K_w を主にして ℂ との同一視を Φ ごとに述べるか。前者は行列とユニタリ群が素直。後者は Mathlib の積公式とノルムがそのまま使える。
3. **素点の言い方（9）**：素点を「Ω の付値部分環 A」で述べるか（いま）、「整数環の素イデアル Q」で述べるか（Mathlib）。前者は局所と大域を同じ形で書ける。後者は Mathlib の `IsArithFrobAt`・`Ideal.inertia` がそのまま使える。
4. **フロベニウスの q（9）**：q を引数に取るか（いま。慣性を q = 1 として同じ定義で書ける）、剰余体の位数に固定するか（Mathlib。慣性は別の定義）。
5. **抽象の群（9、10）**：抽象の Γ のままでよいか。Mathlib の新しい部分（`IsGaloisGroup`、`IsArithFrobAt`）も抽象の群なので、合わせる妨げにはならない。
6. **スミス形（17）**：New の `ColengthDvd.of_det_dvd` を、スミス形の代わりにヤコビの補小行列式の等式で示すか。数学としては「単因子」より「小行列式」の言葉に揃う。
7. **1 次のコホモロジー（10）**：H¹ でなくコサイクルの加群 Z¹ と個数で述べる形でよいか。
8. **J（11）、B_dR^+ の定義（12）、`IsProfiniteRing` の名前と形（13）、`formalParam` の名前（18）**：それぞれ下請けの報告の論点。上の各節を参照。
9. **長完全列（2）・平方零拡大（4）・ハール測度（5）・商の測度（6）**：どれも「いまの一般性を実際に使っている」ので (ウ) が見立て。文書の「解釈」に Mathlib の言葉（四項の窓、`(ker ψ)² = 0`、確率ハール測度、基本領域）を添えるかどうか。

## 5. 確かでない所

- 全体：Lean では何も試していない。Mathlib の名前は `grh-snapshot` の中の版で検索した。依存の表には Mathlib の宣言が無いので、「Mathlib の何を同時に使うか」は数えられない。
- 1（定義と主張を読んだ、Lib は証明も）：ℤ̄_ℓ の上の `AbsoluteValue` を数行で作れるかは推測。New の使い手で `ellVal` を整でない元に当てている所があるかは見ていない（`exists_point_ellVal_universalChar_le` は ℚ̄_p の元の差に当てている）。
- 8（定義を読んだ、使い手は機械の集計）：分類の数は、同時に使うこちらの宣言だけで分けた粗い数。「どれでもない」701 の中身は見ていない。Mathlib の `v.Completion` に `StarRing` が無いことは確かめていない。Φ と標準の埋め込みの違いを直す環同型の手間は見積もっていない。
- 9（定義を読んだ、使い手は集計と名前）：IsFrob の分類は名前からの概数。大域の付値部分環 A と 𝓞_ℚ̄ の素イデアルの同値は、数学として正しいと見ているが、Lean の手間は見積もっていない。q が剰余体の位数でも 1 でもない使い方が少しある（`k`、`r`、`a` の 10 か所ほど、中身は見ていない）。
- 14〜16（証明まで読んだ）：グラム・シュミットからのアダマールの長さ、三角行列の指数の対角の補題が Mathlib に無いことは推測。
- 17（定義と New の 3 の証明を読んだ、分類は機械の集計）：S1〜S4 の境目は使っている対象の名前で機械的に付けた。New の 1〜3 で O が離散付値環かは見ていない。ヤコビの等式で `of_det_dvd` が済むというのは前の調査の見立てで、私は確かめていない。
- 2〜7、10〜13、18：下請けの調査の結果を、私がまとめた。読み方は各節に書いたとおり。分類の数の多くは概数。
- 数は `grh-snapshot` の今の版。前の調査とは基準が違う（例：`U` の使い手 2570 と 2689、`𝔸` 2299 と 2328）。
