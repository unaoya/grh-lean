# `star_inequality` から Lib に着くまで：New の中の依存の構造

生成：`study/tools/star_structure.py`。機械の集計。枝の役割の名前（A・B・C など）は GUIDE と `New/Main.lean` の冒頭のコメントによる。

## 1. 規模

- `star_inequality` から New の中だけをたどって届く New の宣言：3018
- New の葉（New の宣言を一つも使わず、Lib と Mathlib だけを使う）：309
- Lib を直接使う New の宣言：2524（84%）。Lib との境は下の端ではなく、全体に広がっている
- New の中での高さ（New の葉まで下る最長の段数）：`star_inequality` が 72

## 2. 枝

支配木で `star_inequality` の直下にある枝（New の宣言 10 以上）。枝の中の宣言は、その頂点の証明のためだけにある。

各列：**頂点**＝枝の中の New の宣言の数（頂点を含む。枝は、この頂点を頂点とする部分グラフ）。**中の辺**＝枝の中の宣言どうしの辺。**New へ**＝枝から枝の外の New の宣言（共有の土台など）への辺の本数／相手の宣言の数。**Lib へ**＝枝から Lib の宣言への辺の本数／相手の宣言の数。**深さ**＝頂点から New の辺だけを下って New の葉に着くまでの最長の段数（道は枝の外も通る）。主定理から使われる宣言の中では、枝の外から枝の中へ入る辺は、頂点へのものしか無い。

| 枝の頂点 | 役割 | 頂点 | 中の辺 | New へ（辺／相手） | Lib へ（辺／相手） | 深さ | 主な概念 | 主な Lib のフォルダ（辺） |
|---|---|---:|---:|---:|---:|---:|---|---|
| `Data.integral_forms_long` | C：整な形式は長い | 793 | 4051 | 9777／605 | 24379／2506 | 71 | p 進ホッジ理論（Kisin 格子・ジャンプ格子・カップ積） 144、セルマー群とガロアコホモロジー（コサイクル・補助素数・反円分指標） 81、ℓ 進ガロア表現（行・列・自己双対性・ジャンプ） 49 | PadicHodge 7127、Adelic 6418、General 3929、ClassField 2767 |
| `Data.ramifiedColumns_fill_rows` | filling | 309 | 1284 | 3305／506 | 7177／769 | 62 | 振幅・エネルギーと Schur の判定法 58、ポアンカレ級数の項：フレーム積 Z(γ) と項の水準 52、リンク（link）と部分格子の判別式 36 | General 4399、Adelic 2090、DiscreteSeries 617、Shimura 22 |
| `Data.exists_family_covolumeSq_le` | A＋B をまとめた定理（枝の中身はほぼ A） | 256 | 1222 | 3087／368 | 2459／460 | 71 | フロベニウスでひねったヘッケ作用素（twisted Hecke：文字・深さ・超過） 64、分裂素数 N での局所理論（GL_n・ミラボリック・ガウス和作用素） 42、素数 p ごとの整除性の勘定（ask・gain・loss・served・collision） 27 | Adelic 1100、General 827、Weil 282、ClassField 109 |
| `Data.seesaw` | シーソー恒等式 | 109 | 379 | 1364／302 | 3735／722 | 66 | シーソー（seesaw）：連続する持ち上げの対と格子状の空間 27、次数付けと格子基底（grading・旗・次数 0 の部分） 26、ポアンカレ級数 16 | Adelic 1524、Weil 1395、General 691、GLn 51 |
| `Data.exists_besselSystem` | ベッセルの系 | 59 | 225 | 376／226 | 1604／382 | 44 | 局所の水準（level）とフロアの測度 19、ベッセル関数（ホイッタカー型関数）とその切断（cut） 15、エルミート空間の形とベッセル部分群 S = H𝖴 14 | General 923、DiscreteSeries 566、Adelic 94、GLn 18 |
| `exchange_theorem` | 交換恒等式 | 42 | 94 | 1／1 | 2886／777 | 11 | 交換恒等式（テータ積分の比較） 11、Lib：Weil 7、有限環上の行列関数の平方則（局所の交換） 6 | Weil 1120、Adelic 705、General 682、ClassField 239 |
| `IsTwoFactor.laplace_method` | ラプラス法 | 20 | 27 | 27／7 | 246／103 | 4 | 離散系列表現とラプラス法 14、Lib：DiscreteSeries 5、Lib：General 1 | General 146、DiscreteSeries 95、Adelic 4、Weil 1 |

**`Data.integral_forms_long`**（New.Endgame.LongForms）：Integral forms are long: if n ≥ (1 − 4/b²)D independent rows, D = dim(rows), have index at most δ and their untwisted lifts have squared covolume ≤ e^V at all σ ∈ Aut ℂ, then D(h_main − 3fa log⁴ b) ≤ V + 2δ.

**`Data.ramifiedColumns_fill_rows`**（New.Filling.FillingTheorem）：Filling theorem: for c ≠ 0 and each space F of rows, with φ = dim F / dim(rows), some s in the finite level group 𝖦 = `Data.G` (e₀ = `Data.e₀` projects to rows) has dim (｜𝖦｜e₀s𝒫cE)⁻¹F ≤ ((1 + φ)/2 + b⁻²) dim Col. Here 𝒫 is the Poincaré series and E = `Data.ramifyingOp` univ maps columns onto ramified columns. Translates of the columns fill the rows.

**`Data.exists_family_covolumeSq_le`**（New.Endgame.LongForms）：There are n ≥ (1 − 4/b²)D independent rows, D = dim(rows), of index at most 5D log(1 + b²) fa log³ b, whose untwisted lifts have squared covolume at most exp(n(h_main − m·rem + fa log⁴ b)) at all σ ∈ Aut ℂ.

**`Data.seesaw`**（New.Seesaw.SeesawTheorem）：The seesaw identity: there is a non-zero complex number c such that for every twist ϑ some good datum Ψ (`Data.IsGoodDatum`) has ι(𝒫(cφ)) = B^Ψ φ for all ramified columns φ; 𝒫 is the Poincaré series, ι = `Data.ι` the chain of m theta lifts through the spaces Y_j, and B^Ψ = `Data.Bμ` the chain through the definite spaces X_j with finite datum Ψ, restricted to Y_m. Seesaw identity for a chain of theta lifts.

**`Data.exists_besselSystem`**（New.Filling.FillingData）：For every infinite place v there is a Bessel system on G₁ with the formal degree and the reproducing property of the parameter ς(v) (doubled: `Data.paramW` v) and the U(X₀)-type with column numbers `Data.κ` v, in the sense of `Filling.IsBessel`. Real-place Bessel integrals: band limits, energy and open-cell bound.

**`exchange_theorem`**（New.Exchange.ExchangeTheorem）：Exchange theorem: let rk W = n = rk V + rk V′, rk V = rk V′ + 2e, q_W = q_V + q_{V′} negative signs, n ≥ 2q_W + 2, μ ≥ n/2 − q_W, v rapid. Some C and rapid x give ∫_{[U(V)]}θ(x⊗Φ) = c∫_{[U(V′)]}θ(v⊗Ψ) for partners, c ≠ 0, ｜c｜² = C·`lValueProd`, for each tame ν. Exchange theorem for theta integrals of complementary rank.

**`IsTwoFactor.laplace_method`**（New.DiscreteSeries.RestrictionLemma）：Laplace's method. Assume `IsTwoFactor`, large gaps h and the stated bounds on B, L, β, h; let j = (j₁, j₂) have j₁ proper, j₂ continuous, ‖j₂(s)‖ ≤ β+1 if ‖j₁(s)−1‖ ≤ 1, and ν be right invariant, finite on compacts. Then ν{‖j₁(s)−1‖ ≤ 1} ≤ β^{20(n+m)²}｜∫ θ dν｜, θ = `HCParam.laplaceIntegrand`. Discrete series coefficients near 1 and explicitly large Bessel functions.

## 3. 共有の部分

どの枝にも支配されない New の宣言 1429（小さい枝を含む）。二つ以上の枝から使われる。どの枝の組から届くかで分ける。

| 届く枝の組 | 宣言 | 主な概念 | 主な Lib のフォルダ |
|---|---:|---|---|
| C：整な形式は長い・filling・A＋B をまとめた定理（枝の中身はほぼ A）・シーソー恒等式・ベッセルの系 | 516 | 許容データとスケール（x・x₁・b・m・r・k・t・a） 71、大きさ（size）とゲージ（gauge） 68、固定パラメータと体 E（N₀・d・K・E=K(ζ)・差積） 66 | General 3794、DiscreteSeries 982、Adelic 246 |
| C：整な形式は長い・filling・A＋B をまとめた定理（枝の中身はほぼ A）・シーソー恒等式 | 486 | ユニタリ群の有理点・アデール点、格子と合同部分群 88、有限素点・レベル・合同部分群（g・N・π・選ばれた素点・法） 67、充填データ（Filling）と実の場所の尺度 57 | General 2958、Adelic 2745、DiscreteSeries 265 |
| C：整な形式は長い・filling・A＋B をまとめた定理（枝の中身はほぼ A） | 255 | U(1) の保型指標とひねり（tame 指標・twist ϑ・m 重ひねり） 45、補助対（auxiliary pair）とその上の代数的保型形式 34、U(1) からのリフトと L 値 27 | Adelic 2229、Weil 799、General 710 |
| C：整な形式は長い・A＋B をまとめた定理（枝の中身はほぼ A） | 86 | ヴェイユ表現と有限データ（真空・平行移動・零項・名付け） 17、CM 楕円曲線とテータ関数のジェット（周期・Chowla–Selberg） 9、有限素点・レベル・合同部分群（g・N・π・選ばれた素点・法） 8 | Adelic 611、General 410、Weil 342 |
| C：整な形式は長い・A＋B をまとめた定理（枝の中身はほぼ A）・シーソー恒等式 | 71 | 分裂素数 N での局所理論（GL_n・ミラボリック・ガウス和作用素） 16、高さと整性（積公式・ℂ ≅ ℚ̄_l） 13、ヴェイユ表現と有限データ（真空・平行移動・零項・名付け） 13 | Adelic 342、Weil 175、General 136 |
| C：整な形式は長い・filling・A＋B をまとめた定理（枝の中身はほぼ A）・シーソー恒等式・ベッセルの系・ラプラス法 | 7 | 離散系列表現とラプラス法 7 | DiscreteSeries 11、General 10 |
| C：整な形式は長い・filling・A＋B をまとめた定理（枝の中身はほぼ A）・交換恒等式 | 3 | Lib：Adelic 3 | Adelic 41、DiscreteSeries 17、General 13 |
| A＋B をまとめた定理（枝の中身はほぼ A） | 2 | 高さの主項と誤差予算（h_main・余り・budget） 2 | General 2 |
| （どの枝からも届かない：star_inequality が直接使う） | 2 | ディリクレ L 関数と素数の誤差項（GRH の主張・R_M） 1、高さの主項と誤差予算（h_main・余り・budget） 1 | Weil 14、General 7、Adelic 4 |
| C：整な形式は長い | 1 | E の無限素点とガロア群（Φ・CM 型・tops・thick） 1 |  |

## 4. 枝と共有の部分の間の辺

支配木の性質から、外から枝の中へ入る辺は、枝の頂点へのものしか無い。枝から共有の部分へ出る辺の本数：

| 枝 | 共有の部分への辺 | 他の枝の頂点への辺 |
|---|---:|---:|
| C：整な形式は長い | 9775 | 2 |
| filling | 3304 | 1 |
| A＋B をまとめた定理（枝の中身はほぼ A） | 3084 | 3 |
| シーソー恒等式 | 1363 | 1 |
| ベッセルの系 | 375 | 1 |
| 交換恒等式 | 1 | 0 |
| ラプラス法 | 27 | 0 |

## 5. 枝の頂点どうしの関係

`star_inequality` が直接使う枝：C：整な形式は長い（`Data.integral_forms_long`）、A＋B をまとめた定理（枝の中身はほぼ A）（`Data.exists_family_covolumeSq_le`）。
ほかの枝は、二つ以上の枝から使われるので、支配木では `star_inequality` の直下に出る（道具の枝）。

| 枝の頂点 | この頂点を直接使う宣言 | その枝から届く他の枝の頂点（推移的に簡約） |
|---|---|---|
| C：整な形式は長い | `star_inequality` | シーソー恒等式、filling |
| filling | `Data.enough_forms`、`Data.finrank_rows_ne_zero` | 交換恒等式、ベッセルの系 |
| A＋B をまとめた定理（枝の中身はほぼ A） | `star_inequality` | シーソー恒等式、filling |
| シーソー恒等式 | `Data.enough_forms`、`Data.scaledInclusion`、`Data.short_forms` | ベッセルの系 |
| ベッセルの系 | `Data.filling`、`Data.filling_fits`、`Data.instIsAdmissibleEFilling`、`Data.isGeneric_unfoldStage`、`Data.ramifiedColumns_fill_rows` | ラプラス法 |
| 交換恒等式 | `explicit_matching`、`one_square` |  |
| ラプラス法 | `Data.eq_zero_of_orthogonal_gridLevelForms`、`Data.exists_besselSystem` |  |

## 6. 大きい枝の中（支配木で二段下まで）

各行は、その枝の中で支配する宣言が 10 以上のもの。数は支配する New の宣言の数（自身を含む）。主張は docstring の先頭。

### C：整な形式は長い：`Data.integral_forms_long`（793）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `exists_isFitFamily` | 394 | Selmer.FitTwistsExist | All data D have m-fold twists ϑ_ι, one for each prime ℓ and isomorphism ι: ℂ ≅ ℚ̄_ℓ, such that the family (ϑ_ι^n) is fit (`Data.IsFitFamily`) for 1 ≤ n ≤ m. A twist with few congruences for each prime. |
| 2 | `denominatorLe_rowBudget` | 236 | Selmer.DenominatorBound | Let Q be auxiliary, the avatar ψ of ϑ⁻¹ anticyclotomic, Σ_Q v(ψ(γ) − 1) ≤ cr for tame generators γ, β = `rowBudget`. A cut spanned by lifts whose rows T have Sel_M(Tψ) of length ≤ (10fr + 1)cr, M = ⌊D.r·β⌋ + 1, has denom… |
| 2 | `exists_mFoldTwist_selmerLengthLe` | 66 | Selmer.TwistForRows | For finitely many rows R_i and M, some m-fold twist has, for its first m powers ϑ, ψ the avatar of ϑ⁻¹: Q auxiliary, ψ anticyclotomic, Σ v(ψ(γ) − 1) ≤ cr_ℓ over tame generators γ at Q, Selmer length of ψR_i mod ℓ^M ≤ (10… |
| 1 | `Data.heightLe_volume_ratio_sq` | 208 | Endgame.LongForms | If the twists θ_ι satisfy `Data.IsFitFamily`, the family 𝔷(1)²/𝔷(θ_ι)² of squared ratios of volumes (`Data.𝔷`) has height (`HeightLe`) at most 2D(2fa log⁴ b − h_main), where D is the dimension of the rows and h_main = `D… |
| 2 | `Data.heightLe_liftVolume_ratio` | 207 | Rows.LiftVolumeHeight | For m-fold twists θ(ι) satisfying `Data.IsFitFamily` and 1 ≤ j ≤ m, the volume ratios λ_j(1)/λ_j(θ(ι)^j) (`Data.liftVolume`) have height (`HeightLe`) at most d·k·(B₀·log b − 𝖴), with d the dimension of `Data.rows` and 𝖴 … |
| 1 | `Data.heightLe_volume_rows` | 110 | Endgame.LongForms | Let y be n ≥ (1 − 4/b²)·dim(rows) independent rows of index ≤ δ whose untwisted lifts have squared covolume ≤ e^V at every σ. For twists θ satisfying `Data.IsFitFamily`, the ratios 𝔷(θ_ι)/𝔷(1) have height (`HeightLe`) at… |
| 2 | `Data.crude_rows` | 107 | Exchange.CrudeRows | Some nowhere zero c(ϑ) costs 2m² squares (`Data.CostsSquares`), and the forms of level K(g) on Y₀ are spanned by the y with c(ϑ)/c(1)·ι_ϑ y integral above every l prime to the norms in Q(ϑ) and all conjugates of values o… |

頂点の直下のうち、支配する宣言が 10 未満のもの：73 個（計 80 宣言）。

### filling：`Data.ramifiedColumns_fill_rows`（309）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `Filling.Fits.exists_translate_finrank_comap_le` | 299 | Filling.Moments | Filling: let ρ be unitary, ⟨ρ(s)Qe_y, Qe_x⟩ = c·(amplitude sums), c > 0, R = ρ(∏g_i) for central idempotents with Re(1−g_i)(1) ≤ b⁻⁸/2, rank R ≤ ｜𝖦｜·deg·mass. Each subspace F of im R, of share φ, has an s with dim (Rρ(s)… |
| 2 | `Filling.energy_le_of_linkEnergy_le` | 148 | Filling.CrudeEnergy | Crude estimate (letters as in `Filling.energy_le_of_level_pairs`): T stable, all s ∈ Ω fixing X ≥ 1; C ≥ 𝖽₁, ≥ τ²⁰𝖽₁ if a term has `IsNormalForm` 0, ≥ τ¹²𝖽/X^｜κ｜ if R omits a link. If cut `Filling.linkEnergy` (𝗀 ≠ 0) ≤ w… |
| 2 | `Filling.sum_le_of_positive_type` | 57 | Filling.Moments | Let Θ ≥ 0 on 𝖦 have positive type, sum over each Ω at most the `Filling.energy` of all terms over Ω, and vanish unless s fixes given nonzero frame vectors modulo w or w̄ for all w ∈ A (chosen places above q₀). Then ∑Θ ≤ … |

頂点の直下のうち、支配する宣言が 10 未満のもの：9 個（計 9 宣言）。

### A＋B をまとめた定理（枝の中身はほぼ A）：`Data.exists_family_covolumeSq_le`（256）

| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |
|---:|---|---:|---|---|
| 1 | `Data.short_forms` | 252 | Endgame.ShortAndEnough | Short forms: for some rational q > 0 and B_s = q·`Data.projectedPoincare` s, (a) the φ in `Data.integralRamified` with ‖Θ₁B_sφ‖²_σ ≤ exp(h_main − m·rem + 𝓑 log b) for all s, σ span the ramified columns; (b) for t ⊆ 𝖦, ev… |
| 2 | `Data.exists_indexDvd_Bmu_divisible` | 224 | Columns.LocalStatement | For an integer β < gain(p) − err(p) + 1 (err = `Data.allowedLoss`; gain omitted unless p < x₁ is non-split), some O_ι-module S of columns has index (`IndexDvd`) dividing p^l, l ≤ err(p)·dim, in the ι-integral columns, an… |

頂点の直下のうち、支配する宣言が 10 未満のもの：2 個（計 3 宣言）。

**A＋B について**：Lean では A と B を一つの定理 `exists_family_covolumeSq_le` にまとめている（`New/Main.lean` の冒頭のコメント）。全部の辺の見方では、B の `Data.enough_forms` 自身が支配するのは 2 宣言だけで、B が使う filling とシーソー恒等式は C からも届くので枝の外に出る。存在定理を `choose` する辺と `finrank_rows_ne_zero` の辺を除くと、それらも A＋B の枝に入る（`edge-kinds.md`）。

