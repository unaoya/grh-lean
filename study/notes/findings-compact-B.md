# 短い版との比べ：定理 B、交換、組み立て、主不等式の後

Claude による調査です。読むだけで、Lean は動かしていません。版は `grh-snapshot`（データは 2026-12-03 06:10）、`grh-compact`、`grh` です。依存の集計は `study/tools/depgraph.py` で取りました。作業用の小さな道具は `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/compactB/`（`branch.py`、`excl2.py`、`cl.py`、`cl2.py`、`endgame.py`）にあります。

## 1. 結論

1. **見込みが最も大きい候補（小さい）：主不等式の後で、素数定理を compact の「窓の補題」に置き換えること。** 判断は (ii) です。
   - いまの版は、x₁ での誤差を、対数の冪の誤差付きの素数定理で抑えています。式は |R_q(e^l)| ≤ 1/l^B です。
   - compact は `IsPolar.exists_window_sub_mul_le` を使います。主張は、窓の中のある u ∈ [t, t²] で R_{N₀}(u) − X·R₁(u) ≤ e^{−t} となることです。この補題は 2 宣言、約 60 行です。
   - 減る量は、置き換える側の固有の部分の 25 宣言、約 520 行です（Tauberian と `Zeros/PrimeNumberTheorem`）。
   - 障害があります。いまの `Data` は x₁ を整数とし、q₁x₁ | b と κ = a/x₁ を整数にしています。そのため「x₁ だけを窓の中へ動かす」ことが、そのままではできません。
2. **定理 B の線形代数で、compact の短い証明を使う案（小さい）。**
   - compact の `exists_few_translates` は、ポテンシャル関数の最大元を取る一つの補題です。中身は ψ(F) = 5·dim W·log(1 + codim F/(dim W·η)) で、約 15 行です。
   - いまの版は、貪欲法の帰納で三つの補題、約 120 行です。
   - compact の定数の方がよいです。結論は (1−4η)·dim W で、いまの版は (1−16ε)·dim T₀、η = 3ε/2 です。
   - 判断は (ii) の小さいもの、または (i) です。
3. **ポアンカレ写像（二次モーメント、ほぼ等長）：簡略化の候補は無い。** 同じ議論で、違いは (i) の書き方です。
   - 「310 対 3,100」の 10 倍は、数え方によるものです。compact では、定理 A もポアンカレ級数と実素点の機構を使っています。そのため支配木では、それが filling の枝の外に出ます。
   - C の閉包を除いて公平に数えた機構の全体（§3.2 の数え方）：
     - compact：New 816 宣言・7,618 行、Lib 486 宣言・2,449 行。
     - いまの版：New 3,119 宣言・48,119 行、Lib 912 宣言・11,413 行。
   - 比は、宣言で約 3〜4 倍、行で約 6 倍です。全体の比（宣言 2 倍、行 4 倍）より少し大きいだけです。
   - 誤差の大きさも同じです。残りの項は両方 b⁻¹²·𝒟_id、跡は b⁻⁴·D_X、最後の η は compact 19/2·b⁻⁴、いまの版で約 7.5·b⁻⁴ です。
   - compact の「粗い評価」は、粗くはありません。いまの版の「残りの項」（二乗の展開、リンク、切り取り）と同じ評価です。
4. **交換の恒等式：候補は無い。** 判断は (i) です。New の閉包は compact 45 宣言（988 行）、いまの版 335 宣言（6,744 行）です。ただし補題の名前と段（`thetaOnRealData`、`thetaLarge…`、平面を外す段、等階の値）は同じです。
5. **組み立て：候補は無い。**
   - 主不等式の主張は同じで、m·rem ≤ f·a·log⁵ b です（compact は (log b)²·budget と書きます）。
   - いまの版の長さ（約 620 行）は、丸めを主不等式で一度だけする方針によります。
6. **逆向き（いまの版の方がよい所）。**
   - 定理 B を、ユニタリ表現とヒルベルト・シュミットのノルムだけの一般の定理に分けたこと。
   - 目標の次元が正であることを、二つの素数での射影の跡で示すこと。追加は約 1 宣言で済み、filling の機構が要りません。
   - compact は、この二つを filling の定理でまとめて済ませています。
7. **D の条件。** 大きさの五つの条件は、二つの版で同じです。compact の方が単純なのは、次の三つです。
   - x, x₁, b が実数で、整除の条件がありません。
   - 素数 N を欄に持たず、「どの窓にも素数がある」という性質を欄に持ちます。
   - 重みは実数 a/x₁ で、a = ⌈xb⌉ と丸めます。
   - 1 の候補は、この単純さと結び付いています。

## 2. 段ごとの対応表

数え方：
- 「閉包」は、出口から依存をたどった宣言です。
- 「固有」は、ほかの段（A、C など）の閉包を除いたものです。
- compact は、見方「定義の中の定理を除く」で、`finrank_rows_ne_zero` の辺を外して数えました。
- 行は、宣言表の行の範囲の和です。フォルダの行は `wc`（注釈を含む）です。

| 段 | compact | いまの版 | 主張 |
|---|---|---|---|
| 主不等式 | `star_inequality`（New/Main.lean:117）：m·rem ≤ (log b)²·f·a·log³ b | `star_inequality`（New/MainInequality/MainInequality.lean:107）：m·rem ≤ f·a·log⁵ b | 同じ。rem = Σ_{τ∈tops}(primeSum(a,τ) − mainAsk) と `totalRemainder` は、名前だけ違う |
| A と B をまとめた定理 | `exists_family_covolumeSq_le`：n ≥ (1−4/b²)·dim、指数 ≤ 5·dim·log(1+b²)·budget、共体積 ≤ exp(n(h_main − m·rem + L)) | 無い。`star_inequality` の中で A(a)、A(b)、B を別々に使う | compact は (iii) のまとめ方 |
| 定理 B の抽象部分 | `Filling.Fits.exists_translate_finrank_comap_le`（Filling/Moments.lean:301）＋ `exists_few_translates`（Heights/OneDeterminant.lean:97） | `exists_few_translates_finrank_map_ge`（LinearAlgebra/TheoremB.lean:31）＋ `hasSmallPreimageFinrank_of_second_moment` ＋ `exists_few_le_finrank_iSup_range` | 式は §3.1 |
| ほぼ等長 | `Fits.…` の中にある（`re_trace_besselS_le` ＋ `sum_norm_amplitudeSum_le`） | `HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp`：誤差 b⁻⁶ + 4b⁻⁴ | 同じ材料 |
| 二次モーメント | `sum_le_of_positive_type`：Σ ≤ (1+9b⁻⁴)·𝖽 | `sum_secondMoment_le`：Σ ≤ (1+4u)/(1−u)·𝒟_main、u = b⁻⁴ | 同じ強さ |
| 残りの項 | `energy_compl_besselS_le`：≤ b⁻¹²·𝖽₁、`energy_le_of_linkEnergy_le`（「Crude」） | `secondMoment_compl_besselS_le`：≤ b⁻¹²·𝒟_id、`sqrt_secondMoment_compl_besselS_le` | 同じ数 |
| 主項（開いた胞、篩、ジーゲル） | `energy_fixingSet_le`：≤ (1−b⁻⁴)(1+9b⁻⁴)·𝖽·b^{−6k\|Σ\|} | `secondMoment_frameStabilizer_openCell_le`：≤ (1+4b⁻⁴)·b^{−6k#F}·𝒟_main | 同じ型 |
| 切り取りの誤差 | `energy_sub_cut_le`：b⁻³⁰·𝖽₁ | `secondMoment_sub_cut_le`：b⁻⁴⁰·𝒟_id | いまの版が少し強い |
| 目標の次元 > 0 | `finrank_rows_ne_zero`（filling の定理で F = ⊤ とする背理法） | `finrank_targetForm_ne_zero`（GoodLevelDimension.lean:146。射影の跡） | 主張は同じで、議論は違う（§5） |
| 交換 | `exchange_theorem`（Exchange/ExchangeTheorem.lean） | `Exchange.exchange_identity`（Exchange/ExchangeIdentity.lean） | 同じ形：c ≠ 0、‖c‖² = K·L_*(e)。いまの版は指標 α, α′ を一般にしている |
| ラプラス法 | `IsTwoFactor.laplace_method`（New/DiscreteSeries/RestrictionLemma.lean:134） | `IsLaplaceDatum.laplace_method`（LaplaceMethod.lean:485） | 同じ β^{20(n+m)²} |
| 片側の評価 | `eventually_primeError_le_rpow`：R_{N₀}(x) ≤ x^{8ε−1/2} | `eventually_primeRemainder_le_rpow`：R ≤ y^{−1/2+ε} | 同じ。x₁ での誤差の処理が違う（§3.4） |
| データの存在 | `exists_data`（New/Data/DataExist.lean、108 行） | `eventually_exists_data`（NumberTheory/DataExistence、4 ファイル、1,395 行） | いまの版の方が欄が多い |

規模（宣言、行）：

| 段 | compact | いまの版 | 比 |
|---|---|---|---|
| ポアンカレ写像の機構（C を除いた閉包。§3.2） | New 816・7,618 行、Lib 486・2,449 行 | New 3,119・48,119 行、Lib 912・11,413 行 | 宣言 3.1 倍、行 5.9 倍 |
| 定理 B だけに固有（A と C を除く） | New 317・4,061 行 | 同上（A がこの機構を使わないため） | — |
| 残りの項（閉包、全部の見方） | New 468・3,448 行 | New 1,628・22,929 行 | 行 6.6 倍 |
| 主項（閉包、全部の見方） | New 790・6,434 行 | New 2,621・39,939 行 | 行 6.2 倍 |
| New/DiscreteSeries（閉包の中） | 55・575 行 | 311・4,191 行 | 行 7.3 倍 |
| Lib.DiscreteSeries（B の閉包の中） | 707・4,079 行 | 1,063・14,446 行 | 行 3.5 倍 |
| 交換（閉包、New ＋ Lib） | 45＋2,390、988＋10,823 行 | 335＋3,792、6,744＋41,746 行 | 宣言 1.7 倍、行 4.1 倍 |
| 主不等式の後（`grh` の閉包から主不等式の閉包を引いたもの） | 59 | 322 | 5.5 倍 |
| フォルダ（wc） | Filling 6,497、RealPlace 3,117、Endgame 480 | PoincareMap 59,285、BesselPoincare 1,914、MainInequality 620 | — |

## 3. 深く読んだ段

### 3.1 定理 B の抽象部分（主張と証明を全部読みました）

**compact の `Fits.exists_translate_finrank_comap_le`**

仮定：
- ρ は 𝖦 の V の上のユニタリ表現です。
- Q : ℂ^{Cl×I} → V について ⟨ρ(s)Qe_y, Qe_x⟩ = c·A(x₁, s, y₁)_{(x₂,y₂)}、c > 0。
- g_i は中心的な冪等元で、Re(1−g_i)(1) ≤ b⁻⁸/2。
- R = ρ(⊗g_i) で、rank R ≤ |𝖦|·deg·mass。

結論：IsSpread(s ↦ R∘ρ(s)∘Q, (19/2)·b⁻⁴)。つまり、im R のすべての部分空間 F について、ある s があって
dim (Rρ(s)Q)⁻¹F ≤ ((1+φ)/2 + 19/2·b⁻⁴)·D_c、φ = dim F / dim im R。

証明は、振幅の和（ベッセル部分群の項の跡と、残りの項の ℓ² の評価）と、正値型の和の評価を、一つの証明の中で直接合わせます。`finrank_sub_le_re_inner_dyadSum` を使います。

**compact の `exists_few_translates`**

仮定は η > 0、IsSpread(B, η)、V ≠ 0 です。結論：
- #t·dim V ≤ 5·dim W·log(1 + 1/η)
- (1 − 4η)·dim W ≤ dim Σ_{s∈t} im B_s

**いまの版の `exists_few_translates_finrank_map_ge`**

仮定：
- ρ はユニタリ、pr₀ は対称な射影で ρ と可換、dim im pr₀ > 0、0 < ε < 1/16。
- ほぼ等長：すべての U′ について dim U′ − ε·dim S ≤ ‖pr₀B·pr_{U′}‖²_HS。
- 二次モーメント：dim im pr₀ · Σ_s ‖B*ρ(s)B‖²_HS ≤ |Γ|·(1+ε)·(dim S)²。

結論：
- #t·dim S ≤ (5/2)(1 + log(16ε)⁻¹)·dim T₀
- (1 − 16ε)·dim T₀ − #t·(dim S − dim U) ≤ dim Σ_{s∈t} U.map(pr₀ρ(s)B)

中間の段は `hasSmallPreimageFinrank_of_second_moment` で、HasSmallPreimageFinrank(·, 3ε/2) を出します。この述語は compact の `IsSpread` と同じ定義で、名前だけ変えたものです。

**違い**
- 議論の芯は同じです（コーシー・シュワルツ → ある s で ‖pr_W ρ(s)B‖² が小さい → 逆像の次元）。
- いまの版は、振幅の和を仮定から追い出し、ヒルベルト・シュミットの線形代数だけの定理にしました。
- compact は、ramified な列の余次元の損失も η = b⁻² に丸めて中に入れています（`ramifiedColumns_fill_rows`）。いまの版は #t·(dim S − dim U) として外に出しています。
- 貪欲法の部分は、compact のポテンシャル関数の形の方が短く、定数もよいです（§4 の候補 2）。

### 3.2 ポアンカレ写像（深く読みました。出口と主な補題の主張、証明の骨組みを読みました）

**compact の骨組み**（Filling/Moments.lean、CrudeEnergy.lean）
1. ベッセル部分群の項の跡：`re_trace_besselS_le`。Re Σ_s x(s)·ν⁻¹·tr A_S ≤ b⁻⁴·D_c。
2. 残りの項：`sum_norm_amplitudeSum_le`（行の ℓ² ≤ b⁻⁴·D_c）← `energy_compl_besselS_le`（≤ b⁻¹²·𝖽₁）← `energy_le_of_linkEnergy_le`（「Crude」：≤ (1+b⁻⁴)²·w + b⁻¹²·C）。
3. その下の段：
   - `energy_le_of_level_pairs`：準位 j ごと、重み 4^{−j} の帰納。
   - 数の評価：`sum_pairWeight_le`、`sum_latticeDisc_inv_le`（BlockBound.lean、394 行、7 宣言）。
   - リンク：`exists_link_split_le_classGauge`、`pairInvariant_mul_le`（LinkPairing.lean）。
   - 切り取り：`energy_sub_cut_le`（SchurTest.lean）。
4. 主項：`energy_fixingSet_le`。開いた胞 → クルースターマン和と軌道積分 → 篩、ジーゲル（TopFloor、GlobalToLocal、GlobalSieve、RealPlace/*）。
5. 正値型：`sum_le_of_positive_type`。Finset A についての強い帰納で、Σ ≤ (1+9b⁻⁴)·𝖽·b^{−6k|A|}。

**いまの版の骨組み**（mainInequality.tex 第 3 部と、`New/PoincareMap`）
1. 展開：`petersson_poincare`。
2. 二つに分ける：`besselTranslate` と、跡 `re_sum_coeff_mul_trace_besselTranslate_le`（≤ b⁻⁴·D_X）。
3. 残りの項：
   - `secondMoment_compl_besselS_le`（≤ b⁻¹²·𝒟_id）
   - ← `sqrt_secondMoment_compl_besselS_le`：√E ≤ √C + √cut + √(𝒟_id/b^{kf})
   - ← `secondMoment_remainingTerms_le`、`linkSecondMoment_le…`、`secondMoment_sub_cut_le`
   - ← 大きさ、利得、個数（`sum_pairDiscriminant_inv_le`）
4. 主項：`secondMoment_frameStabilizer_openCell_le`（開いた胞 → 局所化 → ジーゲル → ポアソンと篩 → 定数合わせ）。
5. 正値型：`sum_secondMoment_le`。(F, d) を最大に取り、Σ ≤ (1+4b⁻⁴)(…) + b⁻⁴Σ を Σ について解きます。
6. 組み立て：`isNearIsometry_of_hilbertSchmidtNorm_le`、`IsNearIsometry.proj_comp`。

**判断：(i)。** 根拠は四つです。
- **共通の祖先がある。** compact の Filling と RealPlace のファイルの宣言のうち、約半分が同じ名前でいまの版の PoincareMap にあります（`namemap.py`）。
  - 例：Setup（136 宣言のうち 69）→ Data/FillingDataAndTerms。
  - 例：LevelGauge（77 のうち 40）→ LocalDensities/Places。
  - 例：TopFloor（46 のうち 22）→ LocalDensities/FinitePlaces。
  - 例：NearTerms（37 のうち 23）→ Terms/Cells。
- **中間の数が一致する。** b⁻¹²、b⁻⁴、b^{−6k#F}、正値型の補題の形が一致します。
- **同じ補題の長さを比べた。**
  - `energy_sub_cut_le`：compact 18 行、`secondMoment_sub_cut_le`：約 55 行。段は同じで、いまの版は明示の calc と注釈で書いています。
  - 数の評価：compact `BlockBound.lean` 394 行（7 宣言）、いまの版 `RemainingTerms/Count` 3,563 行（165 宣言）。
- **ラプラス法**：compact 約 65 行、いまの版 LaplaceMethod と Laplace/* で約 1,500 行。主張は同じです。

compact が「粗い」と呼ぶのは、主項以外の項（「Incoherent and degenerate pairs are negligible」）の評価のことです。誤差を粗くしてはいません。強さは同じです。

**10 倍の出どころ**
- 第一に、数え方です。compact の定理 A（`short_forms`）は、級数の形のポアンカレ写像 `D.poincare = filling_fits.poincareMap` と、その大きさの評価を使います。A の閉包の中に、Filling 304 宣言と RealPlace 273 宣言があります。そのため支配木では、これが filling の枝の外（共有）に出ます。
- いまの版の A は、周期の随伴として（リースの表現で）定義した写像を使います。A の閉包に PoincareMap の宣言は 0 です。だから機構の全部が B に固有に見えます。
- 公平に数えると、3〜4 倍（宣言）、6 倍（行）です。いまの版の行の多さは、補題の分け方、注釈、明示の calc によります。

### 3.3 組み立て（両方の証明を全部読みました）

**compact**
- `exists_family_covolumeSq_le`（A と B）と `integral_forms_long`（C）を使います。
- 欠ける次元 (d−n) の項は、粗い上界 |h_main| + m|rem| ≤ b²x⁹⁹（`abs_mainHeight_add_remainder_le`）と、4/b² の割合で抑えます。
- d = dim rows > 0（`finrank_rows_ne_zero`）で割ります。
- 誤差：L（A(a)）、2·5·log(1+b²)·budget（指数）、3L（C）、4x⁹⁹。

**いまの版**
- A(a)、A(b)、B、C を別々に使います。
- `mainAmount_nonneg` と n ≥ dim/2 から、n·m·rem ≤ dim·err を n で割ります。
- C の丸めていない誤差（`liftDeterminantRatioLogError`、`auxiliaryFormLogNormSqBound` など）を、ここで一度に丸めます。

**判断**
- 主張は同じです。長さの違いは、方針（丸めは主不等式で一度）と (i) によります。
- compact の粗い上界 |rem| ≤ … は、いまの版では要りません。主項の符号を使うためです。これは逆向きの小さな利点です。

### 3.4 主不等式の後（全部読みました）

**compact**
- `eventually_primeError_le_rpow` は、主不等式から次を得ます。
  R_{N₀}(x) ≤ (log b)²·budget/(m·a·#thick) + (R_{N₀}(x₁) − (#tops/#thick)·R₁(x₁))
- 第二項を、窓の補題で e^{−t} 以下にします。そのために `D' := {D with logX₁ := u}` として、x₁ だけを窓 [t, t²] の中へ動かします。
- 窓の補題は `IsPolar.eventually_moment_le` と `IsPolar.exists_window_sub_mul_le` です（OneSidedCriterion.lean、約 60 行）。中身は、ラプラス変換が Re s ≥ 1 で極を持たないことと、k ≈ t²/9 次のモーメントの比べです。
- 素数定理（誤差付き）は使いません。素数の存在は、弱い Siegel–Walfisz の形 `exists_prime_modEq_one_log_mem` だけです。

**いまの版**
- `Data.primeRemainder_le`：R_{q₀}(x) ≤ φ(q₀)·log⁶ b/m + |R_{q₀}(x₁)| + log b·|R₁(x₁)|。
- 第二項と第三項は、`eventually_abs_primeRemainder_le`（|R_q(y)| ≤ 1/log^B y）で抑えます。
- そのうえで、整数から実数への床（floor）の補題を使います。
- 素数の窓の補題 `exists_prime_modEq_one_log_mem` は、同じ名前でいまの版にもあります。

**判断：(ii)。**
- compact は、点ごとの漸近の代わりに、「どこか良い x₁ がある」を使います。
- いまの版で、これに固有の部分は 25 宣言、約 520 行です（Lib/Analytic/PrimeNumberTheorem/Tauberian の 12 宣言、Zeros の 11 宣言など）。

### 3.5 交換（出口の主張と、compact の `exists_equalRankThetaRatio_value` の証明を読みました）

二つの版で、段が対応します。
- compact `exchange_of_partners` ↔ いまの版 `exchange_of_matches`。
- compact `exists_equalRankThetaRatio_value` ↔ いまの版 `exists_normalizedEqualRankPeriod_eq_const`。
- compact `RealPair`（132 行）↔ いまの版 `TopOfTower/ArchimedeanData`（1,010 行）。
- compact `LowRankIdentity`（205 行）↔ いまの版 `ParabolicThetaPeriods` ＋ `ParabolicThetaTerms`（1,367 行）。
- compact `NonnegativeVanishing`（103 行）↔ いまの版 `FourierVanishingOutsideNegativeCone`（607 行）。

関数の名前（`thetaOnRealData`、`thetaLarge_eq_apply_one_of_even_rank`、`stdExchange_of_periods`）も共通です。判断は (i) です。Lib の側（Weil、SiegelWeil.Tower）も、同じ対象で行が約 4 倍です。

## 4. 簡略化の候補の一覧

| # | 候補 | 種類 | 減りそうな量 | 障害 | いまの書き換えとの両立 |
|---|---|---|---|---|---|
| 1 | 素数定理（誤差 1/log^B）を、窓の補題 `IsPolar.exists_window_sub_mul_le` に替える | (ii) | 固有の 25 宣言、約 520 行（Tauberian、Zeros/PrimeNumberTheorem）。床の補題も一部要らなくなる見込み（推測） | `Data` の x₁ が整数で、q₁x₁ \| b、κ = a/x₁ が整数。x₁ を動かすと b と重みも作り直しになる。`eventually_exists_data` を「x と窓の点 u を与えて D を作る」形にする必要がある。X = #aPlaces/#bPlaces が x₁ より先に決まる必要もある。`IsPolar` と `landau` は、いまの版の Lib/Analytic にすでにある | 両立する。主張を量で書く方針とも合う。ただし結論が「ある x₁ で」の形になる |
| 2 | 貪欲法を、compact の `exists_few_translates`（ポテンシャル関数の最大元）に替える | (ii) の小さいもの、または (i) | 3 宣言、約 100 行（`exists_codim_le`、`exists_codim_le_max`、本体）。定数も (1−16ε) から (1−4η) へ改善 | ほぼ無い。`HasSmallPreimageFinrank` はそのまま使える | 両立する。ただし読みやすさは、いまの帰納の方がよい。数だけを目的にしない |
| 3 | D の素数 N を欄でなく「窓の性質」（`exists_prime_window`）にする | 言い換え | ほぼ無い | — | 好みの問題。量で書く方針では、いまの版の方が明示的 |

ポアンカレ写像、交換、ラプラス法、組み立てには、候補はありません。

## 5. 逆向きと、同じ形で現れる主張

**逆向き（いまの版の方が短い、または自然な所）**
- **目標の次元 > 0。**
  - compact は、filling の定理を F = ⊤ に当てる背理法です。dim rows = 0 なら φ = 0/0 = 0 となり、dim Col ≤ (1/2 + b⁻²)·dim Col が矛盾します。そのため C の側が、ポアンカレ写像の機構の全部に依存します。
  - いまの版は、定値の空間 W で次のように示します。
    - 単位元でない元の跡は 0。
    - tr(1−proj_i) = (1−g_i)(1)·dim W ≤ b⁻⁸/2·dim W。
    - 可換な二つの射影から、dim im(p₀p₁) ≥ (1−b⁻⁸)·dim W > 0。
    - 比べ `targetDim_eq_finrank_goodForm_spaceW` で、目標の空間に移す。
  - 閉包は New 400 宣言ですが、A と C との共有を除くと固有は 1 宣言です。
- **定理 B を、一般の線形代数の定理として分けたこと。** compact は振幅の和を仮定に持つ一つの補題です。
- **主項の符号を使う組み立て。** compact の |rem| の粗い上界が要りません。
- **ポアンカレ写像を、周期の随伴（リースの表現）として定義したこと。** A がポアンカレ級数の機構に依存しなくなりました。

**同じ形で現れる主張**
注意があります。この範囲では、二つの版が共通の祖先を持ちます（名前の約半分が共通）。そのため一致は「独立した書き直しが同じになった」証拠としては弱く、「同じ原型」と読むべきです。
- 主不等式 m·rem ≤ f·a·log⁵ b と、誤差の表：L、2·5·log(1+b²)·budget、3L。
- `IsSpread` ＝ `HasSmallPreimageFinrank`。
- 残りの項 b⁻¹²·𝒟_id、跡 b⁻⁴·D_X、正値型の和の補題、b^{−6k#F} の固定群の評価。
- ラプラス法の β^{20(n+m)²}。
- 交換の ‖c‖² = K·L_*(e)。
- 素数の窓 `exists_prime_modEq_one_log_mem`、ベーレンドの集合、類群の鳩の巣。

## 6. compact にしか無い、うまい定義や言い換え

- **`IsPolar.exists_window_sub_mul_le`。** 「点ごとの評価」の代わりに「長い窓のどこかで小さい」と言います。誤差項の無い入力（極が Re s ≥ 1 に無いこと）だけで足ります。
- **`exists_few_translates` の証明の形。** ψ(F) = 5·dim W·log(1 + codim F/(dim W·η)) を減らす、最大元の議論です。
- **データの欄 `exists_prime_window`。** 「U ∈ [100·log b, 2^s] のどれにも素数 p ≡ 1 (mod Mω²)、log p ∈ [U, U+√log b] がある」という性質を欄にし、N は選択で定義します。
- **実数のスケール。** a = ⌈xb⌉（`roundUp`）と、実数の重み a/x、a/x₁ を使います。x₁ を自由に動かせるのは、このためです。
- **`finrank_rows_ne_zero` の一行の背理法。** 短いですが重いので、勧めません。

## 7. 確かでない所

| 節 | 読み方 |
|---|---|
| 1 結論 | 下の各節による |
| 2 対応表 | 出口の主張は Lean の本文を読みました。数は機械の集計です。見方（全部／定義の中の定理を除く）で、数が大きく変わります。compact の「310」は支配木の数で、私の表の数とは数え方が違います |
| 3.1 定理 B | 両方の主張と証明を全部読みました |
| 3.2 ポアンカレ写像 | 出口と主な補題の主張を読みました。compact の `Fits…`、`energy_le_of_level_pairs`、`sum_pairWeight_le` は証明の骨組みを読みました。いまの版は、`secondMoment_sub_cut_le` の証明と、mainInequality.tex 第 3 部を読みました。部分ごとの対応（Count ↔ BlockBound など）は、同じ名前の照合（`namemap.py`）と注釈によるもので、一部は推測です。「誤差の強さが同じ」は、出口の数を比べた判断です |
| 3.3 組み立て | 両方の証明を全部読みました |
| 3.4 主不等式の後 | 両方の証明を全部読みました。候補 1 の障害（x₁ の整数性）の評価は推測を含みます。いまの版の `eventually_exists_data` の証明は読んでいません |
| 3.5 交換 | 出口の主張と注釈と、compact の一つの証明を読みました。いまの版の証明は読んでいません。(i) の判断は、名前と段の対応によります |
| D の条件 | 両方の `Data` 構造を全部読みました。疎な集合の条件（compact `three_term`、いまの版 `IsSparse`）は形が違いますが、定理 A の担当の範囲で、中身は比べていません |
| 共通 | Lean では何も試していません。行の数え方（宣言表の行の範囲と wc）は、注釈を含むかどうかで違います |
