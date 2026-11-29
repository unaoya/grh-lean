# Appendix/ と Derivatives/ のリファクタリング候補（第 2 回：徹底して読む調査）

パスはすべて `/Users/sugakubunka/LEAN_Projects/grh-lean/grh-snapshot/src/New/` からの相対。ソースは一切書き換えていません（作業用の抜き書きと分担ごとの下書きはスクラッチパッドにだけ置きました）。

## 読み方についての断り（確かさに関わる）
- 対象は Appendix の 9 ファイル（5,309 行）と Derivatives の 23 ファイル（12,846 行）。32 ファイルすべてについて、**証明の本体だけを落とした抜き書き**（定義・構造体・インスタンスは全文、docstring は最後まで、定理・補題は `let` で始まるものも含めて主張の全文）を機械的に作り、端から端まで読みました。抜き書きで切れていた所（複数行の `variable` など）は元ファイルで確かめました。
- 量が多いので四つに分けて読みました：A = Appendix、B = Derivatives の Field と Vacuum、C = FormalGroup と Divisibility と `Vacuum/Divisibility.lean`、D = Sharpness。A・B・C は、この調査の文脈を引き継いだ下請け（三つ、並行）が読んで書き、D は取りまとめ役が自分で読んで書きました。取りまとめ役は A・B・C の下書きを全部読み、要になる定義（`IsSteep`、`IsLaplaceDatum`、`deductionTerm`、`mul_tsum_deductionAt` の主張と証明の冒頭）を元ファイルで照合しましたが、**A・B・C の個々の候補を全部は検算していません**。
- 証明の本体は、筋や数の出どころを確かめるのに要る所だけ開きました。開いた所は各分担の「読んだ範囲」（4 節）に書いてあります。「確かさ」の欄の「コードを読んで確かめた」は、とくに断らない限り**定義と主張を読んだ**という意味です。
- 候補の番号は分担ごと（A1〜A30、B1〜B27、C1〜C21、D1〜D19。計 97）で、分担の中では重要と思う順です。**分担をまたいだ一本の順位は付けていません**。代わりに、全体を通して特に重要と思うものを 0 節に挙げました。
- 前回の報告 `reduction-derivatives.md` にあることはくり返していません。訂正と補足は「前回 #n」と書き、3 節にまとめました。

## 0. 特に重要なもの（全体を通した順）
1. **C1** `predictedDivisibility`（`Derivatives/Divisibility/Count.lean:426`）は「γ_p·(箱の数) − v(π_p)·(合同条件の値段)」を開いた式で定義されている。正の部分 (·)⁺ は `u − min(u, u′)` から、`if p = d then 1/2 * …` は「v(π_d) × (e = 0 の控除)」から来るが、それは補題 `mul_tsum_deductionAt` の証明の中でしか読めない。
2. **A1** Appendix のスケールの仮定の束（`10^12 ≤ β`、`card n + card m + L ≤ β`、`10^30 * ((card n + card m)^2 * log β)^3 ≤ h`、二つのギャップ、成分の上界）と結論の `β^(20 N²)` が、名前なしで 9 回以上。`10^30`、`100`、`50`、`9`、`16`、`20` の関係は補題の主張の算術から読める（A1 に書いた）。
3. **D1** 12 個と 6 個の写し。6 = 1（G を載せる）＋ 4（二乗和 −1。Lagrange）＋ 1（δ = 0 の詰め物）で、数学として要るのは 5。12 = 6 + 6 は `LeastValLE.add` 一回（結合に使う 6 と、残りの次数に使う 6）。12 は `twelveSpace` の型、`M^(12 f)`、`vacuumScale^12`、OneLift の `Fin 12` にまで伝わる。
4. **A3・A4・A2** `IsLaplaceDatum`（12 フィールド）は、j から決まる φ と、存在を消すための切断 `lift` を引数に持つ。`IsSteep`（5 フィールド）は l によらない符号の条件を 2 つ含み、いつも要る `1 ≤ B` は外、区間の `3` はじか書き。相手側 k の条件は三通りに書かれている。
5. **C2・D9** 形式群の尺度 ϖ と係数 λ が、四つの段で別々に `∃` される。途中で「λ は単数」が捨てられ、Sharpness は同じ `∃` をもう一度開く。
6. **B1** ① の入口 `exists_isJetConjugate_translates`（`Derivatives/Vacuum/IntegralVacuum.lean:618`）は B・F・F′・t を名無しの `∃∀∃` で出す。手前の補題では t は式、F と F′ は `IsThetaProduct` で書けている。
7. **D2・D3** ④ の主定理の t は `M^(12f)·∏B_τ²·c₀` と式で決まっているのに `∃`。`x^42` には四つの不等式（下から一つ、上から三つ）があり、Sharpness が使うのは二つだけ。
8. **C3・B22** ③ の誤差 `card Φ * N^3 * (1 + log_p …)` が名前なしで 5 つの主張に（UpperBound にも）。N³ は新しい変数の個数の粗い上界。
9. **A5・A7・A11、C4、D8、B5・B8** 「存在を消す」ための定義と `_spec`：Appendix の余り 9 個と `positionSum`（`finsum`）、Exponent・NormalForm の約 17 個、Couplings の 5 個、ShortVectors の四段の `_spec`。数学の主張（「ある r があって ‖r‖ ≤ …」）が定義の式に置き換わっている。
10. **B2・B3・D14** `IsThetaProduct`（5 フィールド）は `IsResolutionProduct` の帰結を束ねただけ（証明で確かめた）。枠 b、w は式で定義済みなのに、`exists_isVacuumExpansion` は 9 個の `∃` で隠す。
11. **A9・C8・C9・D11・B13・B14** 記号と語の衝突：Appendix の L・M・N、三つの数の文字が三組（(t, r, B)／(a, a′, l)／(oneCols, …)）、「行」が g の行と図形の行、near が二つの意味、δ・ϖ・level が四つの意味。
12. **D16・B25・C14** フォルダの依存が名前と逆：① の主定理は UpperBound にあり、Vacuum は UpperBound/Seesaw を、Sharpness は UpperBound/Size を import する。④ の S_p（`localPrimeSumTotal`）と ③ の `predictedDivisibility` を結ぶ主張は Derivatives に無い。

## 1. 筋のまとめ

### 1.1 Appendix（分担 A）

#### 何を証明するフォルダか
二つのユニタリ群 U(ε)、U(η)（ε、η は符号 ±1 の列）の離散系列の行列係数 `c_l = l.dsCoeff`、`c_k = k.dsCoeff`（Flensted-Jensen の積分で書いた最低 K 型の係数。定義は Lib）について、**周期積分 ∫ c_l(g)·conj c_k(g')·exp(−φ) が小さくない**ことを、Laplace の方法で示します。結論の形はどれも

> 「大きい球 {‖g‖, ‖g'‖ ≤ β+1} の体積 ≤ β^(20 N²) · ‖∫ θ‖」（N = card n + card m）

です。使う側は二か所：
- `Spanning/Bessel/LargeFunction.lean:404` `IsSteep.exists_stationary_point`（依頼文の「Spanning のベッセル関数の存在」）。`IsSteep.stationaryMatrices_spec`（d = ϱ）で停留の位置を作り、`IsStationary.period_lower_bound_of_surjective` に渡しています（:434、:455 で確かめた）。
- `Determinant/AuxiliaryForms/DeepLevelVanishing.lean:716, 799`。`IsSteep.stationaryPeriodPoint` と `…_spec`（U(ε) ⊂ U(ε⊕1) への制限、d = 0 の場合）を使います。`DeepLevelPoincarePeriod.lean` は `IsSteep` という述語だけを使います。

#### 言葉の意味（定義から）
- **急（steep）**：`IsSteep l B e`（SteepParameters:81）。座標を `e : X ⊕ Fin M ≃ n` で「共通部分 X」と「残り M 個」に分け、最低 K 型の重み μ = `l.lowestKType` が X 上で 0、残りでは狭義減少で `[-3B, -B]` に入り、符号 ε は X 上 +1、残りは +, −, +, … と交代。つまり「非コンパクトな方向の重みが 0 から B 以上離れて負の側にある」こと。
- **位置（position）**：`IsPosition ε η d v i₀`（Positions:46）。U(η) を U(ε) の中に置く置き方。独立なベクトル v₁,…,v_{j₀}（j₀ = d+1。ε の形式で互いに直交し、最後の v_{j₀} だけ長さ ±1 で他は等方的）と、その直交補空間への等長写像 i₀。階数の差は 2d+1。
- **停留（stationary）**：`IsStationary l k e e' d v i₀`（Positions:80）。位置であって、μ（対角行列）が v_j を v_{j+1} に送り（`shift`）、i₀†μ i₀ = μ'（`adjoint_weight_mul_eq`）、i₀ が ℂ^X 上で恒等（`apply_inl`）。このとき、位置の群 R = `positionGroup ε v`（g − 1 が旗 ⟨v₁⟩ ⊂ ⟨v₁,v₂⟩ ⊂ … を一段下げる g ∈ U(ε)）の上で、二つの位相の差 tr μ(g−1) − tr μ'(g'−1) が σ − conj σ（σ は対角のすぐ上の係数の和 `positionSum`）になり、**加法的で純虚**です（`IsStationary.trace_eq_and_phase_eq`、Positions:500）。位相が指標になるので、打ち消し合いが起きない。これが「停留」の中身です。
- **Laplace のデータ**：`IsLaplaceDatum l k j τ B e φ lift`（SteepParameters:108）。群 S と準同型 `j : S →* U(ε) × U(η)`、関数 φ について、Laplace の方法が使う性質を束ねたもの：l が急、φ は位相の差で加法的・純虚、二つのトレースが等しい、k の重みは非負（η が両符号を取るなら 3B 以下）で X 上 0、j の像が対角の U(X) を含む。積分される関数は `laplaceIntegrand = c_l(g)·conj c_k(g')·exp(−φ)`。
- **節点（nodes）**：StationaryPosition の実数列 μ（p = ∏(t − μ_i) の根）と μ'（q = ∏(t − μ'_j) の根）。`AreOppositeNodes`（μ は減少、μ' は増加、μ がすべて μ' の下）と `AreSeparatedNodes μ μ' D`（どの二つも 1 以上離れ、D 以内）。停留の位置を、**重み μ を「多項式に t を掛ける作用」として実現**して作るための道具です：v_{a+1} = [t^a q]、i₀ の列 = 尺度つきの [q/(t − μ'_j)]、形式は p の根での留数の和。

#### ファイルごと（依存の順）
1. **MinorSecondOrder**（632 行）：直交射影 Q と小さい A₁,A₂,A₃ について `log det(1 + Q(e^{A₁}e^{A₂}e^{A₃} − 1))` の二次までの展開。主定理 `det_one_add_proj_mul_eq_exp`（:601）：`= cexp(tr Q(A₁+A₂+A₃) + crossTraceSum Q A₁ A₂ A₃ + r) ∧ ‖r‖ ≤ 10^4 δ ζ²`（δ は ‖Aᵢ‖、ζ は ‖[Q,Aᵢ]‖ の上界）。Schwarz の補題を「Q をまたぐ部分の倍率 τ」について使う。次元によらない定数。
2. **OneMinor**（648 行）：主小行列式一つの評価。大きさ `norm_principalMinor_sq_le_exp`（:106、`|det_S k|² ≤ exp(−‖[P,k]‖²/2)`）と、形 `principalMinor_conj_reducedExp_eq_cexp`（:589、`det_S(kᴴ ĝ k) = exp(tr PZ + ‖[P,Z]‖²/4 + r)`、`‖r‖ ≤ 10^5 δ(‖[P,Z]‖² + ‖[P,k]‖²)`）。ĝ = `reducedExp ε o Z` = e^{−u} e^{Z} e^{−v}。`flenstedJensen_reducedExp`：係数は ĝ と exp Z で同じ値。
3. **GaussianShape**（421 行）：小行列式の積 `weightMinors w` に掛け合わせて、**ガウス形** `gaussianAmplitude_spec`（:359）：‖g − 1‖ ≤ δ、δT ≤ 10^{-12} のとき `c_l(g) / exp(tr μ log g)` は ϱ = exp(−Q_{−λ^ρ}(log g)/4) ∈ [0,1] から `ϱ/10 + exp(−100 T)` 以内。ほかに K 型のノルムの下界 `exp_neg_le_kTypeNormSq`（Weyl の次元公式の代わり）。
4. **SteepParameters**（135 行）：定義だけ（`phase`、`IsSteep`、`subOnePair`、`laplaceIntegrand`、`IsLaplaceDatum`）と極分解 `polarFactors_spec`。
5. **Localization**（761 行）：コンパクト部分群の近くへの局所化。`norm_dsCoeff_pow_four_le`（:540、`‖c_l(g)‖⁴ ≤ (1 + ‖y‖²)^{-h}`、y は非コンパクト部分）と、`IsLaplaceDatum.polarTranslate_spec`（:699、非コンパクト部分が小さい s は、U(X) の元で左から動かして、θ の値を変えずに `‖j t − 1‖ ≤ 4r` にできる）。
6. **Periods**（551 行）：Laplace の方法の本体 `IsLaplaceDatum.laplace_method`（:496）：`Integrable θ ∧ ν{‖g‖,‖g'‖ ≤ β+1} ≤ ofReal(β^(20(card n + card m)²) · ‖∫θ‖)`。途中：θ の値は錐 `‖z‖ ≤ 2 re z + 12 exp(−100T)` に入る（近くは 3. のガウス形、遠くは 5. の減衰）、被覆（大きい球 ≤ β^(16 N)·小さい球）、小さい球では ‖θ‖ ≥ 1/4。
7. **Positions**（508 行）：`IsPosition`、`LowersFlag`、`InducesOn`、`IsStationary` の定義と、「二つのトレース」`IsStationary.trace_eq_and_phase_eq`（:500）：`Y.trace = Y'.trace ∧ l.phase k (Y, Y') = σ + conj σ'`。
8. **StationaryPosition**（784 行）：多項式と留数で停留の位置を作る。主定理 `IsSteep.stationaryMatrices_spec`（:730）：`IsStationary l k e e' d v i₀ ∧ ⟨v_{j₀},v_{j₀}⟩ = (−1)^{L'} ∧ 成分の上界 (3B + B')^L`（v、i₀、μ^a v₁ の三つ）。
9. **PositionGroup**（869 行）：位置の群 R、`inducedHom : R →* U(η)`（g ↦ i₀† g i₀）、`positionSum`。`IsStationary.isLaplaceDatum`（:406）で 7.・8. を 6. につなぎ、`IsStationary.integrable_periodIntegrand_and_measure_le`（:475）、`…period_lower_bound_of_surjective`（:528、R に固有に全射する群 S へ移す。Spanning が使う）。後半「Restriction to U(ε)」：`IsSteep.stationaryPeriodPoint_spec`（:800、Determinant が使う）。

#### なぜ Appendix か
フォルダにも各ファイルの冒頭にも、Appendix と名付けた理由の説明はありません（`Main.lean` に Appendix の語は出ません）。読み取れるのは、(a) 9 ファイルとも数論の対象（`Data`、`Parameters`、体、素点）を一切使わず、実 Lie 群 U(p,q) の解析だけで閉じていること、(b) `Periods.lean` の「Relation to the literature」が「制限周期を明示的に大きくする Laplace の方法の段」と位置づけ、ほかの 6 ファイルがそこを参照していること、の二点です。論文の付録に対応するのだろう、というのは**推測**です。

### 1.2 Derivatives の全体（①〜④ とサブフォルダの対応）

| 評価 | 主定理（場所） | 至る段 |
|---|---|---|
| ① 大きさ（共役と無限素点） | `Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（**`UpperBound/Kernels/JetConjugatesAndBounds.lean:885`**。Derivatives の中ではない） | Field（差積、Weil データ、s₀ = `vacuumRoot`）→ Vacuum/TightFrames（尺度 `jetScale`）→ Vacuum/IntegralVacuum（`exists_isJetConjugate_translates`、`vacuumBoundConst`）→ Vacuum/Scale（`‖jetScale‖² = 1/Ω`） |
| ② | OneLift にある（対象外） | — |
| ③ 整除性（非分裂の p、付値の下界） | `norm_jet_minorProd_jetSeries_le`（`Derivatives/Vacuum/Divisibility.lean:219`） | FormalGroup（Frobenius 合同 → 指数 Ξ₁ → θ の積の正規形）→ Divisibility（正規形 → 方向の取り替えと控除 → 数え上げ）→ Vacuum/StandardDataProducts（標準データ = θ の積 × 整級数）→ Vacuum/Divisibility |
| ④ 鋭さ（付値の上界） | `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`（`Derivatives/Sharpness/BoundAttained.lean:385`） | Sharpness/OneCurve（Katz の限界）→ LeastValuation（`LeastValLE`、6 個の写し）→ Couplings（惰性、結合）→ NearPairs（損の勘定）→ Cases（12 個、場合分け）→ BoundAttained。枠は Vacuum/ShortVectors（`levelFrame_spec`）と TightFrames |

以下、分担ごとの筋（Field と Vacuum、FormalGroup と Divisibility、Sharpness の順）。

### 1.3 Derivatives：Field と Vacuum（分担 B）

#### 置かれている位置
- ① の主定理 `Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` は **Derivatives の中にはなく**、`UpperBound/Kernels/JetConjugatesAndBounds.lean:885` にあります（`IsVacuumCombination` の定義も同じファイルの :675）。主張は

  `√(weylNormSq (σ ∘ (schurJet κ (jetSeries … (c * P.jetScale s) (pairWeil … ((1, g), 1, h) f)) *ᵥ ξ))) ≤ P.jetSizeBound s n n' B L (schurGrowthExponent n n' κ L (log (‖σ c‖ ^ 2 / P.bigOmega s))) * √(weylNormSq (σ ∘ ξ))`

  で、f は「積分的真空の平行移動の有限結合で、係数の共役の和が B 以下」（`IsVacuumCombination V B f`）。Field と Vacuum は、この定理が使う部品（`exists_isJetConjugate_translates`、`norm_gal_intVacuum_le`、`norm_dataInner_self_le`、`vacuumBoundConst`、`norm_jetScale_sq`。JetConjugatesAndBounds:158–161, 451–480 で使われているのを grep で確かめた）を用意します。
- ③ の主定理 `norm_jet_minorProd_jetSeries_le` と、その Schur 行列版 `norm_schurJet_jetSeries_le_of_charges` は `Derivatives/Vacuum/Divisibility.lean:219, 250` にあります。このファイルは `Derivatives/Divisibility/Count.lean` を import しており、Vacuum フォルダの最後のファイルが Divisibility フォルダの後に来ます。
- ④ の土台は `Derivatives/Vacuum/ShortVectors.lean` の `levelFrame_spec`（長さ M = p₀p₁ の枠）と `TightFrames.lean` の `exists_isResolutionProduct_of_isTightFrame` で、`Sharpness/BoundAttained.lean:189, 400–411` から使われます。

#### Field（体 E = K(ζ) の算術）
- `PrimeDecomposition.lean`：
  - 無限素点の群 `P.Φ s ≅ Gal(E/K) ≅ (ℤ/q₁)ˣ` の、ℂ の自己同型による置換 `placePerm`（:51）と、有限素点への作用 `v • w`（:463）。
  - 差積：原始 q₁ 乗根 z で `𝓞_E = 𝓞_K[z]`、E/K の差積は `P'(ζ) = relDifferentGen`（:266）で生成。位相 `differentGenPhase`（:355）をかけ √−d をかけた `deltaE`（:380）が E/ℚ の差積の**純虚の**生成元（`star_deltaE`、`differentIdeal_eq_span_deltaE`）。`∏_v |δ|_v = rd_E^f`（:399）。
  - 素数の分解：p ∤ q₁d で、Frobenius 元 `frobElem s p = (placeOfInt ((p/d)p), (p/d)) ∈ Φ × ℤ`（:477）。`v • w = w` ⇔ `(v, 1)` が Frobenius 元の冪、`v • w = w̄` ⇔ `(v, −1)` が冪（:664–691）。ノルムは `p ^ orderOf frobElem`（:695）。惰性 `(p/d) = −1` の場合は「−p の偶数乗／奇数乗」（:783, 792）、奇数 n で `y^{p^n} ≡ τ_{−pⁿ}(ȳ) mod p`（:801。③ の「相手の素点 τ' = −p^e τ」の出どころ）。p ≡ 1 mod q₁d なら Frobenius 元は自明（:906）。
- `WeilData.lean`：
  - p ≡ 1 mod q₁d のとき、`a ā = p c`（c は p と素）なる a を割る p の上の素点と無限素点が一対一（:130）。これが「選ばれた素点」の個数 f を与えます。
  - イデール `α`（:259。β_K = (1+√−d)/2 を割る素点で 1/P'(ζ)、ほかで 1）。`α ᾱ P'(ζ)` は至る所単数（:308）、`q₁ α` は整（:329）。
  - Weil データ `instWeilDataE`（:444。ȷ = −1/√−d、α、分裂指標 υ）。υ の存在は「1 の冪根はノルム 1 の単数 δ の δ/δ̄」（`zetaCorrectionUnit_spec`、:393）による。
  - 数 s₀ = `vacuumRoot`（:494。`(chiFin α)⁻¹` の f 乗根の主値）。`‖σ s₀‖² = rd_E / √d`（:542、`norm_gal_vacuumRoot`）。これが ① の `bigOmega` に入る rd_E の出どころです。
- `ChosenPlaces.lean`（データ D が要る部分）：
  - 選ばれた素点 `IsChosen w := D.piM ∈ w.asIdeal`（:72。`piM` は `D.piMBar` の複素共役）。
  - 剰余指標 `chiMLocal`（:171。位数 q₂）と、U(1)(𝔸) の指標 `chiZero`（重み −w₀）、`chiM`（重み 0、tame 部分 ω）。
  - `CriticalPair`（:287）とその有限性（:322）。
  - 差積の生成元の無限素点での大きさ `x^10 ≤ |δ|_v ≤ x^12`（:419）と `rootDisc_mem_Icc`（:431）。

#### Vacuum（テータ関数の Taylor 級数の尺度・整性・大きさ）
- `TightFrames.lean`：
  - 尺度を固定する定数：CM 曲線 `cmCurve`（格子 Ω₀𝓞_K）、`cmPeriod = Ω₀`、`chowlaSelbergUnit`、`areaScale = √(2π/√d)`、`periodFactor = s₀ / u`、`jetScale = periodFactor · areaScale / Ω₀`（:87–130）。
  - `periodFactor` の p 進絶対値は α の成分の逆数（:334）。よって y ∈ 𝔞₀ なら係数 `periodFactor · conj(τ y)` は p 進整（:342）。p ∤ q₁ なら単数（:351）。
  - 1 の冪根の冪は長さ q₁ の枠（:398）。
  - jet 級数 = 直線に沿った Taylor 級数（:490）。積の公式 `jetSeries_eq_prod_of_entireTheta_smul`（:583）。
  - `IsResolutionProduct`（:693）と存在定理 `exists_isResolutionProduct_of_isTightFrame`（:856）：長さ M の枠 w と K の整数 δ（δδ̄ = N）と面積の条件から、単項式の切断 `θ^r (σ²)^t G^u` の積を枠に沿って引き戻したものが、あるベクトル F のテータ関数になり、値は全ての p で整、`δ̄ 𝔞₀ⁿ` に対するテータ関数になる。
- `IntegralVacuum.lean`：
  - `IsThetaProduct`（:139）＝ ζ の冪の枠（各 q₁ 回）に沿った θ の積。Fourier 反転 `exists_smul_vac_eq_sum`（:89）で、真空の 0 でない定数倍が `N^{fn}` 個の平行移動の和。
  - 階数 1 で尺度 `vacuumScale`（:320）を選び、`intVacuum V := vacuumScale ^ card n • V.vacElem`（:333）。
  - `integralAfter δ S`（:338）、`standardData V δ`（:348）。
  - 値の整性（:380）、共役の上界 `exp(C q₁²)^n`（:387, 422）、`dataInner` の上界（:431）、非零（:451）。
  - ① の心臓部 `exists_isJetConjugate_translates`（:618）：ℂ/K の自己同型 σ は、F の平行移動の jet を、別のベクトル F' の（アデール B σ をかけた点での）平行移動の jet に、尺度 t（`‖t‖² = bigOmega⁻¹`）で移す。
- `Scale.lean`：斉次多項式に沿った jet は尺度の l 乗（:45, 66）、`norm_jetScale_sq : ‖jetScale‖² = bigOmega⁻¹`（:144）。
- `JetIntegrality.lean`：環 `jetRing`（:108）は偏微分で閉じ（一次形式が「d 倍の整形式」のとき。:165）、定数項が整（:148）。よって `(∏θ(μ_i z)^{m_i})^N · H` の jet は整（:206）。標準データは Heisenberg 作用素と Weil 作用素で安定（:260, 311）。
- `ShortVectors.lean`：q₁ と素な長さ h ≤ b の枠（`pairedOrbit*`、:531–587, 854）、ζ の冪の枠と合わせて任意の長さ m ≥ q₁h + R(q₁+h) の枠（`frameCopies_spec`、:667）、長さ M = p₀p₁、重複度 ≥ 6fb の枠（`levelFrame_spec`、:897）。各 p で「一次形式が単数になるベクトル」（`HasUnitLinearForm`、:610）。
- `StandardDataProducts.lean`：枠を割って単位の分解にする（:79）。`IsVacuumExpansion`（:325）＝積分的真空を、枠に沿った θ の積 F の平行移動の p 整結合に展開。結論 `exists_jetSeries_map_eq_thetaProd_pow_mul`（:524）：レベル δ の標準データの Taylor 級数（`δ̄ (areaScale/Ω₀) z` で取る）は `(∏θ(u_j† z)^{m_j})^N × 整級数`。
- `Divisibility.lean`：
  - 全ての素数での整性 `norm_jet_jetSeries_le_pow`（:104）：`‖ιₚ(jet Q (jetSeries (c·jetScale) f))‖ ≤ ‖ιₚ(c / (δ̄ d))‖^l`。
  - 非分裂素数での正規形 `exists_hasNormalForm_jetSeries`（:174）と、③ の主定理（:219）、Schur 版（:250）。③ の主定理の結論は `≤ p ^ (-(predictedDivisibility P.d p (P.partner s p) κ N - card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max (boxes κ N) 1 : ℕ))))`（`let N := card n'`）。
- ① へのつながり（定義と主張から読んだもの。JetConjugatesAndBounds の証明は冒頭しか見ていない）：jet の共役 σ(jet) を、`exists_isJetConjugate_translates` で「別のベクトルの jet（尺度の絶対値² = 1/Ω）」に直し、積分表示で押さえる。Ω = `bigOmega` = `exp(γ − Re L'/L(1,χ_K)) · 2π / rd_E` は、`norm_gal_vacuumRoot`（rd_E/√d）、Chowla–Selberg（`area_mul_norm_chowlaSelbergUnit_sq`、TightFrames:113）、`areaScale² = 2π/√d` の三つの積です（`norm_gal_periodFactor_div_mul_areaScale_sq`、IntegralVacuum:495）。真空の大きさは `vacuumBoundConst`。

### 1.4 Derivatives：FormalGroup と Divisibility。③ `norm_jet_minorProd_jetSeries_le` に至る段（分担 C）

#### 全体の形
③ の主定理（`Derivatives/Vacuum/Divisibility.lean:219`）の証明は二行で、
1. `exists_hasNormalForm_jetSeries`（同 :174）：非分裂の p で、レベル 1 の標準データのテイラー級数 F は「正規形」を持つ。
2. `norm_jet_minorProd_le_of_hasNormalForm`（`Divisibility/Count.lean:711`）：正規形を持つ級数の、小行列式の積に沿った jet は「予測される整除性」を持つ（誤差つき）。

を続けるだけ。1 の中身が FormalGroup（一つの曲線での θ の形）と Vacuum（標準データ＝θ の積）、2 の中身が Divisibility（数え上げ）。

#### FormalGroup/FrobeniusCongruence.lean（一つの曲線、Frobenius 合同）
- 記号：π_p = `piPrime d p`（p = d なら √−d、ほかは p）、q_p = `primeNorm d p`（惰性なら p²、ほかは p）。q_p = ±π_p²（`norm_primeNorm`）。
- `exists_rescale_theta_eq_pow_mul_aeval`（:149）：θ(π_p z) = θ(z)^{q_p}·R(x(z))、R は次数 < q_p/2 の多項式。
- `exists_rescale_theta_eq_pow_mul_one_add_smul`（:228）：θ(π_p z) = θ(z)^{q_p}(1 + π_p H)、H ∈ 𝒪[[y]]。
- `exists_negLogTheta_frobenius_congruence`（:261）：g = −log θ について q_p g(z) − g(π_p z) = π_p H。これが「合同」のもと。
- 後半（:286–431）は別の話で、惰性の p で x の z^{p−1} の係数が単数（`norm_coeff_taylorVia_translatedX_eq_one`）。三項漸化式 (4n+6)h_{n+2} + (n+1)a₁²h_{n+1} + (4n+2)h_n ≡ 0 から。λ が単数であること（Sharpness 用）にだけ使う。

#### FormalGroup/Exponent.lean（指数 Ξ₁ の形）
主定理 `CMLattice.exists_exponent_tsum`（:775）：ある ϖ（‖ϖ‖ = p^{−ρ_p}、ρ_p = v(π_p)/(q_p−1)）と整級数 Ξ、W と λ_{e j} ∈ 𝒪 があって
`θ(ϖ z) = W · exp(c_ϖ Ξ)`、`Ξ ≡ ∑_{e ∈ I_p°} ∑_j λ_{e j} (z^{p^e} z)^{p^j} (mod π_p)`、c_ϖ = ϖ^{p+1}/p。惰性なら λ_{e 0}（e 奇数）は単数。
- 段 1（平均）：g^♭ = `negLogThetaPart` = g の「次数 ≡ p+1 mod q_p−1」の部分。`expSubst_negLogThetaPart_sub_mem`：exp(g^♭ − g) ∈ 𝒪[[y]]。`exponentSeries ϖ` = Ξ₁ = −g^♭(ϖ z)/c_ϖ。`integralThetaFactor_spec`：θ(ϖ z) = W·exp(c_ϖ Ξ₁)。
- 段 2（関数等式）：`exists_smul_negLogThetaPart_sub_rescale_eq` → `exists_smul_rescale_negLogThetaPart_sub_rescale_eq` → `exists_functional_equation_exponentSeries`（:421）：`(1 − π_p^n/q_p)[z^n]Ξ₁ ≡ λ [z^n] Y^{i₀} (mod π_p)`。ここで Y = T(ϖ z)/ϖ（T は形式パラメータ、Lib の `exists_scaled_formalParam` が Y ≡ ∑_j z^{q_p^j} を与える）、i₀ = `leastFlatDegree d p`（p = d なら 2、惰性なら p+1）は「p+1 と合同な最小の正の次数」。
- 段 3（解く）：n > 2 なら π_p^n/q_p ≡ 0（`norm_piPrime_pow_div_le`）なので Ξ₁ ≡ λ Y^{i₀}。
  - 惰性（`…_of_inert` :491、`exists_eq_exponentSeries_dvd_sub_tsum_of_inert` :697）：Y^{p+1} = Y^p·Y ≡ (∑_{i 奇} z^{p^i})(∑_{i 偶} z^{p^i})（`C_dvd_pow_sub_primePowerSeries_odd_mul_even`）。積を開くと (z^{p^e} z)^{p^j}、e は奇数だけ。**I_p° が「奇数」になるのはここ。**
  - 分岐（`…_of_ramified` :518、`exists_exponentSeries_tsum_of_ramified` :736）：次数 2 だけ因子 (1 − π²/q) = 2 が残り、Ξ ≡ λ(Y² − z²/2)。Y² ≡ (∑_i z^{p^i})² を開くと e は全部（e = 0 も）。係数は λ_{0 0} = λ/2、λ_{0 j} = λ（j ≥ 1）、λ_{e j} = 2λ（e ≥ 1）。**I_p° が「全部」で e = 0 が入るのはここ。**
- 段 4（単数）：惰性で [z^{p+1}]Ξ₁ が単数（`norm_coeff_exponentSeries_eq_one`）、したがって λ も。
- 「一つの合同条件あたりの p 進の得」に関わる数：`norm_piPrime_mul_pow_leastFlatDegree_div`（:164）は π_p ϖ^{i₀}/(q_p c_ϖ) のノルムが 1、つまり c_ϖ = ϖ^{p+1}/p は「Ξ₁ がちょうど整で先頭が単数になる」ように決めた尺度。`ThetaProducts.lean:118` `norm_pow_succ_div_mul_piPrimeInt`：**‖c_ϖ π_p‖ = p^{−1/(p−1)}**、つまり指数 c_ϖ Ξ の中で Ξ が π_p で割れれば、exp がちょうど収束半径の縁（整）に入る。

#### FormalGroup/Resolution.lean と ThetaProducts.lean（一つの曲線 → 多変数、相手の素点）
- `dagger`、`IsResolution u m`（∑ m_j (u_j† z) u_j = z）、`IsIntegralAbove p y`、`thetaProd μ m = ∏ θ(μ_j z)^{m_j}`。
- `Parameters.partner P s p e τ := P.placeOfInt s (-p ^ e) * τ`（ThetaProducts:111）。**相手の素点 τ′ = −p^e τ。**
- `norm_pow_sub_conj_partner_le`（:142）：e ∈ I_p° のとき τ(α)^{p^e} ≡ conj(τ′(α)) (mod π_p)。p^e 乗（Frobenius の e 乗）が、相手の素点での複素共役になる。−1 は共役、p^e は Frobenius。**相手の素点が出てくるのはこの合同から。**
- `dvd_pow_sub_sum_partner`（:218）：(y† z)^{p^e} ≡ ∑ τ′(y_c) z_{(τ,c)}^{p^e}。
- `piPrimeInt_dvd_sum_linearSeries_sub_coupling`（:248）：単位の分解を使うと `∑ m_j (u_j† z)^{p^e}(u_j† z) ≡ Γ_e`、ここで `coupling pr e = ∑_{(τ,c)} z_{(τ,c)}^{p^e} · z_{(τ′,c)}`（`Divisibility/NormalForm.lean:41`）。
- `dvd_sum_subst_sub_couplingSum`（:305）：一変数の Ξ ≡ ∑ λ_{e j}(z^{p^e}z)^{p^j} に一次形式を入れて足すと `couplingSum S pr l = ∑_{e∈S}∑_j λ_{e j} Γ_e^{p^j}`（p 乗は mod π で加法的）。
- `exists_hasNormalForm`（:447）：∃ ϖ、λ。任意の（p の上で整な）単位の分解 u、m と H ∈ `multiSeriesRing` について、`thetaProd (daggerForms u) m * H` が `HasNormalForm (partnerExponents P.d p) (P.partner s p) ϖ l` を持つ。

#### Divisibility/NormalForm.lean（正規形という述語）
- `HasNormalForm S pr ϖ l F := ∃ W 整, F(ϖ z) = W · exp(c_ϖ · couplingSum S pr l)`。
- `HasNormalForm.norm_coeff_subst_le_one`（:278）：**これが数え上げの入口。** ‖c_ϖ π‖ ≤ p^{−1/(p−1)} で、整な代入 Z について π が Γ_e(Z) を割る（e ∈ S、e ≤ log_p B）なら、F(ϖ Z) の次数 ≤ B の係数は整。次数 B までしか見ないので、Γ_e の次数 p^e+1 > B の e は効かない（`dvd_coeff_subst_couplingSum`）。これが `e ≤ p.log B` の出どころ。
- `HasNormalForm.rescale`、`of_dvd_sub`。後半（:300–431）の `partnerPowerSum`、`dvd_pderiv_couplingSum_sub`、`residue_coeff_pderiv_couplingSum…` は Sharpness 用（ファイル冒頭にそう書いてある）。

#### Divisibility/NullFrames.lean（方向の取り替えと、その値段）
- `exists_det_dvd_prod_and_dvd_mulVec`（:81）：有限個の一次の合同条件（法 α_i）は、行列式が ∏α_i を割る正方行列 g で満たせる。**合同条件一つの値段＝その法の付値。**
- `dvd_sum_pow_mul_of_root_dvd`（:103）：π の p^e 乗根 root π が一次形式 ∑ root(y′_a) β_a を割れば、π が組 ∑ β_a^{p^e} y′_a を割る。したがって **「元の側（source、p^e 乗される側）にかける合同は法 π^{1/p^e}（値段 v(π)/p^e）、相手の側（partner）にかける合同は法 π（値段 v(π)）」**（`PairingSide.rootExponent`：source は e、partner は 0）。
- `CongruenceChoice`：高さ h ごとに四種類の合同（source の各成分／source の組／partner の各成分／partner の組）を課すかどうか。`cost` はその個数（source は 1/p^e の重み）。`Covers h h'`：高さの組 (h, h′) がどれかで覆われる。「組」の合同（相手側の 0 番の方向との組が π で割れる）は相手の高さが 1 のときだけ効く。
- `coveringCongruenceChoice`（:238）と `coveringCongruenceChoice_spec`（:251、結論は `c.cost p e N (κ σ) (κ σ') = deductionTerm p κ N marked σ σ' e ∧ ∀ h h', ¬IsExemptPair marked σ σ' h h' → c.Covers h h'`）：値段がちょうど `deductionTerm` の選び方がある。
- `deductionTerm`（:129）の三つの項と四種類の合同の対応（定義の式から読んだ）：
  - `min (t σ / p^e) (r σ' + t σ')`：source の高さ 1 の列（t 本）の始末。source の高さ 1 の行の成分に合同を課す（t/p^e）か、partner の全列に「組」の合同を課す（r′ + t′）かの安い方。
  - `r σ / p^e`：source の高さ ≠ 1 の列（r 本）にはいつも「組」の合同を課す（`sourcePairing h := decide (h ≠ 1)`）。partner の高さ 1 の列との組を消すため。
  - `min (B σ / p^e) (B σ')`：高さ ≠ 1 どうしの組。source の成分全部（箱の数 B、重み 1/p^e）か、partner の成分全部（B′）かの安い方。
- `IsExemptPair ev σ σ' h h' := h = 1 ∧ (σ ∈ ev ∨ h' = 1 ∧ σ' ∈ ev)`：印の付いた素点の高さ 1 の列が関わる組は、合同を課さずに免除する（代わりにチャージで払う）。
- `exists_newDirection_dvd`（:391）：行列 g τ h があって、(i) 免除でない組の `∑_a β_a^{p^e} β′_a` が π で割れ、(ii) `‖π‖^{∑_{e∈S}∑_τ deductionTerm} ≤ ∏ ‖det g τ h‖^{κ τ h}`。

#### Divisibility/Count.lean（数え上げ）
- `norm_jet_le_of_isHomogeneous`（:101）：次数 l の係数が整なら、次数 l の斉次整多項式に沿った jet の付値 ≥ l/(p−1) − card σ·(1 + ⌊log_p l⌋)（Legendre）。**箱一つあたり 1/(p−1)。**
- `minorProd i' y`（:123）：P_y(z) = ∏_τ ∏_{h<N} ∏_{列 j} （z_τ y_τ の、列 j に入った行と最初の h 列の小行列式）。`columnDetProd`：新しい変数 s での同じ形。`directionSubst c β`：z_{τ b a} = ∑_{h,k} c_{τ h b} β_{τ h k a} s_{τ h k b}。
- `jet_columnDetProd_subst`／`norm_jet_columnDetProd_subst`（:213、:373）：連鎖律。`‖jet P_* (F(ϖ z(s)))‖ = ‖ϖ‖^B · p^{−fillingCharge} · ∏‖det g‖^κ · ‖jet P_y F‖`。**箱一つあたり ϖ（付値 ρ_p）を払う。**
- `norm_jet_minorProd_le_of_isChargeExponent`（:589）：証明は三段。(1) `exists_newDirection_dvd` で g を取る（π = `piPrimeInt P.d`、S = {e ≤ log_p B, e ∈ I_p°}）。(2) `HasNormalForm.norm_coeff_subst_le_one` と `dvd_subst_coupling_directionSubst_of_charges` で G = F(ϖ z(s)) が次数 B で整。(3) Legendre。合わせて
  `v(jet P_y F) + fillingCharge ≥ B/(p−1) − ρ_p B − v(π_p)·∑ deductionTerm − f N³(1+⌊log_p B⌋) = γ_p B − v(π_p) D − 誤差`、γ_p = `gammaPrime` = 1/(p−1) − ρ_p。
- `predictedDivisibility`（:426）。全文：
  ```lean
  noncomputable def predictedDivisibility [Fact d.Prime] : ℝ :=
    let a (τ : Φ) : ℝ := heightOneColumns κ N τ
    let a' (τ : Φ) : ℝ := lowColumnCount κ N τ
    let l (τ : Φ) : ℝ := lowBoxCount κ N τ
    piPrimeValuation d p * (∑' e : ℕ, if e ∈ positivePartnerExponents d p then
        ∑ τ : Φ,
          ((a τ / p ^ e - a (pr e τ) - a' (pr e τ))⁺ + (l τ / p ^ e - l (pr e τ))⁺ - a' τ / p ^ e)
      else 0) -
    if p = d then
      1 / 2 * ∑ τ : Φ, (min (a τ) (a (pr 0 τ) + a' (pr 0 τ)) + a' τ + min (l τ) (l (pr 0 τ)))
    else 0
  ```
- **この式がどこから出るか**：`mul_tsum_deductionAt`（:509）が `piPrimeValuation d p * ∑' e, deductionAt d p pr κ N e = gammaPrime d p * boxes κ N - predictedDivisibility d p pr κ N` を示す。つまり **予測される整除性 ＝ γ_p·B − v(π_p)·∑_{e∈I_p°}∑_τ deductionTerm（印なし）** を開いた形。証明の中身（読んだ）：
  - γ_p·B = v(π_p)·∑_{e ∈ I_p} B/p^e（`hasSum_div_pow_positivePartnerExponents`。惰性：∑_{e 奇} p^{−e} = p/(p²−1)、分岐：½∑_{e≥1} p^{−e} = 1/(2(p−1))）と、B = ∑_τ (a_τ + l_τ)（`boxes_eq_sum`）。
  - 各 e ≥ 1 で (a_τ + l_τ)/p^e − deductionTerm を項ごとに引くと、**u − min(u, u′) = (u − u′)₊**（証明中の `h_posPart`）で
    a/p^e − min(a/p^e, a_{τ′}+a′_{τ′}) = (a/p^e − a_{τ′} − a′_{τ′})₊、l/p^e − min(l/p^e, l_{τ′}) = (l/p^e − l_{τ′})₊、残りが −a′/p^e。**正の部分は、deductionTerm の二つの min（＝合同を source に課すか partner に課すかの安い方）から来る。**
  - e = 0 は I_p に入らず B/p^0 の得が無いので、deductionTerm（e = 0）がそのまま引かれる。e = 0 ∈ I_p° になるのは p = d のときだけで、v(π_d) = 1/2 なので **`1 / 2 * ∑ τ (min … + a' + min …)` は「v(π_d) × e = 0 の deductionTerm」**。式の `1 / 2` は `piPrimeValuation d d` の値。
- 惰性と分岐の違い（まとめ）：

  | | π_p | v(π_p) | q_p | ρ_p | i₀ | I_p° | γ_p | e = 0 の項 |
  |---|---|---|---|---|---|---|---|---|
  | 惰性 | p | 1 | p² | 1/(p²−1) | p+1 | 奇数 | p/(p²−1) | なし |
  | 分岐 p = d | √−d | 1/2 | p | 1/(2p−2) | 2 | 全部 | 1/(2p−2) | ½·deductionTerm(e=0) を引く |

- `mul_sum_deductionTerm_le`（:551）：印つき・e ≤ e₀ で切った控除 ≤ γ_p B° − predictedDivisibility(κ°)、κ° = `eraseHeightOne κ marked`（`deductionTerm_eraseHeightOne`：印を付ける＝高さ 1 の列を消す）。
- `norm_jet_minorProd_le_of_charges`（:666）：上を代入した形。結論 `fillingCharge w i' − (predictedDivisibility(κ°) + γ_p·(B − B°) − f N³(1 + log_p max(B,1)))`。消した箱は控除なしで γ_p をまるごと得るが、その分チャージ p^w（`IsChargeExponent`：免除の組ごとに、どちらかの行の指数 w が正。p | (p^w)^{p^e}·p^{w′} なので π | 組）を払う。
- `norm_jet_minorProd_le_of_hasNormalForm`（:711）：印なし、w = 0 の場合。
- `exists_norm_schurJet_le_norm_jet_minorProd`（:804）：Schur 行列の成分に沿った jet は、ある整な y についての P_y に沿った jet で上から押さえられる（`minorProd_eq_sum`：P_y は Schur 行列の行の、剰余体上一次独立な多項式を係数とする結合）。

#### Vacuum/Divisibility.lean（標準データへ）
- `norm_jet_jetSeries_le_one`（:61）、`norm_jet_jetSeries_le_pow`（:104）：全素数での整性（④ の手前、UpperBound の `DefiniteKernelSize` と `ThetaLiftGauge` が使う）。
- `exists_hasNormalForm_jetSeries`（:174）：p ∤ q₁（非分裂なら自動）で、標準データの級数 = thetaProd × H（`exists_jetSeries_map_eq_thetaProd_pow_mul`、StandardDataProducts）に `exists_hasNormalForm` と `HasNormalForm.rescale` を当てる。
- `norm_jet_minorProd_jetSeries_le`（:219）＝ ③。使うのは `UpperBound/Kernels/ThetaLiftGauge.lean:358` の一か所。
- `norm_schurJet_jetSeries_le_of_charges`（:250）：Schur 成分・印・チャージつきの版。使うのは `UpperBound/Divisibility/ValuationAtNonSplitPrimes.lean`。**上界の本線で実際に使われるのは、③ よりこちら（チャージつき）と読める**（使用箇所の grep による）。

### 1.5 Derivatives：Sharpness。④ `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff` に至る段（分担 D）

#### 主定理（`Derivatives/Sharpness/BoundAttained.lean:385`）
```lean
theorem exists_rpow_neg_localPrimeSumTotal_le_norm_coeff {P : Parameters} (D : Data P) (l : D.Φ → ℕ)
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) :
    ∃ t : ℂ, t ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ exp (D.f * D.m / D.k * D.b)) ∧
      ∀ 𝔪 : Modulus D.E, 𝔪.ideal = .span {D.piM} → ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ∃ (γ : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
          (∀ τ : D.Φ, ∑ b : Fin 12, γ (τ, b, ()) = l τ) ∧
          p ^ (-D.localPrimeSumTotal p) ≤ ‖ιₚ
            (P.vacuumScale D.towerExp ^ 12 / t * (∏ τ : D.Φ, (l τ)!) *
            coeff γ (D.twelveTaylor (D.indicatorDatum 𝔪 y₀)))‖
```
言葉にすると：重みの近くの次数 l（κ ≤ l ≤ κ + x^42）について、共役がすべて `exp(f m b / k)` 以下の数 t ≠ 0 が一つあって、**どの素数 p でも**、レベル (π_M) の「指標データ」（12×1 行列の空間の上の、真空の π_M での成分を一つの剰余類の指標に替えたもの）のどれかの、次数 l の Taylor 係数 × l! × `vacuumScale^12` の付値が `S_p + v(t)` 以下。S_p = `localPrimeSumTotal p` = ∑_τ v(π_p) ∑_{e∈I_p} (κ(τ)/p^e − κ(−p^e τ))₊（定義は `UpperBound/Size/ShortColumns.lean:76, 82`）。使うのは `OneLift/HeckeValues/TwistedValueHeights.lean:785` の一か所で、l τ = `p.negWeight τ − p.z`（範囲は `CriticalPair.IsMainPair.negWeight_sub_z_mem_Icc`）。

証明（:395–451、読んだ）は三つを組み合わせます：(a) 枠 `levelFrame_spec`（長さ M、重複度 ≥ 6fb、各 p で単数の一次形式）、(b) 曲線の上の評価 `leastValLE_twelve`（Cases）、(c) 曲線から指標データへの引き戻し `exists_le_norm_coeff_indicatorDatum`。t は `M^(12 f) · ∏_τ B_τ² · c₀`（c₀ は積分的真空の 0 でない値）と**式で決まっています**。

#### OneCurve.lean（一つの曲線、Katz の整除性の限界）
- `maxDerivNorm n := sSup {‖n! · coeff n g‖ | g ∈ 𝒪[[y]]}`（:164）。上限は y の冪で達成（`exists_isGreatest_norm_deriv`）。
- 劣乗法性 `maxDerivNorm_add_le`（:262。群の加法公式が整であることから）と、n+1 が q_p の冪のとき `(p^{−γ_p})^n ≤ maxDerivNorm (n+1)`（:317。形式パラメータの係数 `‖coeff (n+1) formalParam‖ = (p^{ρ_p})^n` と Legendre `(p^{−1/(p−1)})^n ≤ ‖(n+1)!‖` の積）。
- Fekete 型の補題 `pow_le_of_submultiplicative`（:87）で全ての n に延ばして、`katz_divisibility_limit`（:334）：`∀ n, ∃ f ∈ 𝒪[[y]], (p^{−γ_p})^n ≤ ‖n! · coeff n f‖`。**「一変数では、n 階微分の付値は γ_p n より良くはならない」**。
- `exists_monomial_max_norm_coeff`（:49）：整係数の G(f) の係数の最大は単項式で達成（あとで H を単項式に取り替えるため）。

#### LeastValuation.lean（`LeastValLE` と、6 個の写し）
- 定義（:263）：
  `LeastValLE C μ m n ν r := ∃ H : Fin n → MvPowerSeries X ℂ_[p], (∀ c, H c ∈ C.multiSeriesRing μ) ∧ ∃ α : Fin n → X →₀ ℕ, ∑ c, α c = ν ∧ (p : ℝ) ^ (-r) ≤ ∏ c, ‖coeff (α c) (H c * C.thetaProd μ m)‖`。
  「n 個の写しの変数についての積 ∏(H_c Θ)(z_c)（Θ = ∏θ(μ_j z)^{m_j}、H_c は y(μ_j z) の整級数）の、次数の和が ν の係数で、付値が r 以下のものがある」。docstring はこれを `val_n(ν) ≤ r` と書きますが、`val_n` という量は定義されていません。
- 規則：`mono`、`leastValLE_zero`（ν = 0、r = 0）、**`LeastValLE.add`（n + n'、ν + ν'、r + r'）**、`leastValLE_of_copySubst`（整な一次の代入）、`leastValLE_of_rescale`（z_c = δ_c z）、`LeastValLE.exists_monomial`（H_c を次数 ≤ |ν| の単項式に）。
- **6 個の写しが何のためか**（:395–522、証明も読んだ）：θ そのものは 𝒪[[y]] に入りません（ガウス因子がある）。`prod_rescale_theta_mem`：`∑ δ_c² = 0`（ℤ_p の中）なら `∏_c θ(δ_c z) ∈ 𝒪[[y]]`（二次の因子が打ち消し合う）。そこで δ = `![1, a 0, a 1, a 2, a 3, 0]`、a は `padicInt_sum_four_squares`（Lagrange）で取った「二乗和が −1 の 4 個」。すると `∏_c Θ(δ_c z)` は `multiSeriesRing μ` の単数 U（逆 V = `scaledThetaProdInverse` も環の中）。H₀ = G·V、ほかの H_c = 1 と取れば `∏ (H_c Θ)(δ_c z) = G`。つまり **「6 個の写しを使えば Θ を消せて、環の任意の元 G の係数がそのまま実現できる」**。
  - 6 の内訳は 1（δ₀ = 1。G を載せる写し）＋ 4（二乗和 −1）＋ **1（δ₅ = 0。Θ(0·z) = 1 で、何もしていない詰め物）**。数学として要るのは 5 個です。
- 帰結：`leastValLE_of_unit_coefficients`（:530。一つの形式 μ_{i₀} の係数が全部単数なら `val₆(ν) ≤ γ_p|ν| − v(ν!)`。G = g(μ_{i₀} z)、g は `katz_divisibility_limit` のもの）、`leastValLE_zero_of_span`（:571。座標が形式の整結合なら `val₆(ν) ≤ 0`）。

#### Couplings.lean（惰性の p：結合に沿うと付値がもっと下がる）
- 設定：正規形 Θ(ϖ z) = W·exp(κ Ξ)、κ = c_ϖ = ϖ^{p+1}/p。**惰性では ‖κ‖ = p^{1−1/(p−1)} > 1**（`norm_pow_div_of_inert`、p > 2 で `one_lt_norm_pow_div_of_inert`）。Ξ = ∑ λ_{a b} Γ_a^{p^b}（a 奇数）。
- `IsCouplingFamily pr Φ₀ e`（:56）：選んだ素点 τ ∈ Φ₀ ごとの指数 e τ が奇数で、結合 z_τ^{p^{e τ}} z_{τ⁺}（τ⁺ = pr (e τ) τ）が、同じ相手 τ⁺ を持つ Φ₀ の中の結合のうち狭義に最低次。
- 段：(i) `logDerivative_spec`：∂(W exp(κΞ)) = (κ ∂Ξ + ∂W/W)·(…)。(ii) `integralDerivStep_spec`／`iteratedDeriv_spec`：一回微分するごとに κ が一つ出て、整な係数は mod 𝔪 で ∂Ξ の積。(iii) 代入 `couplingSubst δ`：z₀ = δ₀ z′ + z″、z_c = δ_c z′（c ≠ 0）。z″ は最初の写しにだけ入るので、z″ で微分すると κ が出る（`copyDeriv_spec`）。(iv) `IsCouplingFamily.norm_coeff_powerDegree`：残った g·U の z′^{ν′} の係数は単数（最低次の項が λ_{e 0} z_τ^{p^e}、λ_{e 0} は単数）。
- `IsCouplingFamily.norm_coeff_pairExponent`（:397）：`‖ν″!‖ · ‖coeff (z′^{ν′} z″^{ν″}) (∏ copySubst …)‖ = ‖κ‖^{|j|}`。ν′ = `powerDegree`（∑ p^{e τ} j τ を τ に）、ν″ = `partnerDegree`（j τ を τ⁺ に）、|j| = ∑ j τ。
- `leastValLE_six_of_isCouplingFamily`（:623）：惰性、p > 2 で、`val₆(ν′+ν″) ≤ −|j|` **かつ** `val₆(ν′+ν″) ≤ γ_p|ν| − |j| − v(ν′!) − v(ν″!)`。結合を一回使うごとに付値が 1 下がる（「−|j|」）。これが S_p の正の部分に当たる分を取り返します。
  - ここの「6」も、同じ δ（`exists_prod_rescale_rescale_thetaProd_eq`、:513）で Θ(ϖ δ_c z) の積を整な U にするためです。

#### NearPairs.lean（p ≤ k で、どの結合を使うか。損の勘定）
- `IsNearPair D p τ e`（:117）：e ∈ I_p、2e < l₀、τ と相手 −p^e τ がどちらも b の素点（重み b の素点）。
- 疎であること `notMem_bPlaces_of_two_partners`（:96。非分裂の p ≤ k、0 < i < j < l₀ で σ、(−p)^i σ、(−p)^j σ が全部 b の素点にはならない）から、近い組は始点ごとに指数が一意（`exponent_unique`）、終点が同じなら同じ組（`eq_and_eq_of_partner_eq`）、終点は別の組の始点にならない（`end_ne_start`）。p = d には近い組がない（`ne_d`）。→ 近い組の集まりは `IsCouplingFamily`（Cases:447）。
- 損：`lossFactorCount = n♯ = ⌈6 b / k⌉`、`lossProduct l = B = (l⁻+1)⋯(l⁻+n♯)`、l⁻ = (l − n♯)₊。`v(n♯!) ≤ v(B)`、`v(l!) ≤ v(l⁻!) + v(B)`。
- 恒等式 `mul_sum_weight_sub_localPrimeSumTotal`（:338）：**`γ_p·|κ| − S_p = v(π_p)·∑_τ R_τ`**、R_τ = `partnerMinSum` = ∑_{e∈I_p} min(κ(τ)/p^e, κ(−p^e τ))。③ の `mul_tsum_deductionAt`（γ_p B − predictedDivisibility = v(π_p)·∑ 控除）と同じ形で、「正の部分 ↔ min」の入れ替えです。
- `partnerMinSum_le`（:425）と `error_le_padicValNat_lossProduct`（:453）：R_τ のうち近い組でない項は a/x₁（e < l₀/2、l₀ 個以下）と 2b/(kp)（残りの幾何級数）で押さえられ、全部まとめて v(B) 以下。

#### Cases.lean（12 個の写し：場合分け）
- 枠の側：`resolutionForms`（μ_{iτ} = ιₚ(periodFactor·conj τ(w_i))）、`taylorScale` 𝔰 = periodFactor·π_M は非分裂の p で単数（`norm_taylorScale`）、`exists_hasNormalForm_resolutionForms`（惰性で正規形、λ_{e 0} 単数）、`leastValLE_six_zero_of_inert`（惰性で val₆ ≤ 0）。
- 結論 `leastValLE_twelve`（:683）：`LeastValLE … 12 l (S_p + 2·∑_τ v(B_τ) − ∑_τ v(l_τ!))`、つまり `v(l!) + val₁₂(l) ≤ S_p + 2∑v(B_τ)`。
- **12 = 6 + 6 の内訳**（証明 :530–697 を読んだ）。どの場合も `LeastValLE.add` で二つの「6」を足します：

  | 場合 | 前の 6 個 | 後の 6 個 | 損 |
  |---|---|---|---|
  | 分解（χ_K(p) = 1。`_of_split`） | `leastValLE_zero`（次数 0、何もしない） | `leastValLE_of_unit_coefficients`（次数 l 全部、γ_p = 0） | 0（S_p = 0） |
  | 惰性で p > k（`_of_lt`） | 結合：**全部の素点**を e = 1 で、j_τ = min(⌊(l_τ − n♯)/p⌋, l_{−pτ}) 回。第一の結論 `≤ −|j|` | 残りの次数 η を `leastValLE_six_zero_of_inert`（≤ 0） | 2∑v(B_τ) |
  | 非分裂で p ≤ k（`…_localPrimeSumTotal_of_le`） | 結合：**近い組の始点だけ**、j_τ = ⌊l_τ/p^{e τ}⌋ 回。第二の結論（γ_p の形） | 残りの次数 η を `leastValLE_of_unit_coefficients`（率 γ_p） | ∑v(B_τ)（＋ Legendre の誤差 3f(log b + 2) を吸収） |

  場合が尽くされるのは、d ≤ k（`nat_le_of_hasLogBound`）なので p > k の非分裂は惰性、だからです。非分裂なら 13 ≤ p（`thirteen_le_of_chiK_ne_one`）で、p > 2・p ≥ 3 の仮定が満たされます。
- p > k の場合の勘定 `padicValNat_factorial_sub_min_le`（:350）：`v(l_τ!) − j_τ ≤ localPrimeSum p κ(τ) τ + 2 v(B_τ)`。S_p の e = 1 の項 `(κ(τ)/p − κ(−pτ))₊`（`posPart_le_localPrimeSum`）と、`⌊l/p⌋ − min(⌊l/p⌋, l′) = (⌊l/p⌋ − l′)₊` の比較です。
- p ≤ k の場合の勘定 `gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add`（:407）：`γ_p|l| − |j| + 3f(log b + 2) ≤ S_p + ∑v(B_τ)`。

#### BoundAttained.lean（曲線から指標データへ）
- `twelveSpace := Hom(E, E¹²)`（12×1 行列。:135）。**12 個の写しの変数が、Heisenberg 模型の 12 個の行になります**。`twelveTaylor`（尺度 `conj π̄_M · jetScale`）、`indicatorDatum 𝔪 y₀`。
- `exists_integral_isThetaFunction_twelveTaylor_eq`（:173）：`e b i * 3 ≤ c i` なら、12 個の写しの `∏_i y(μ_i z)^{e b i} · Θ` の積を Taylor 級数に持つベクトル F がある（値は p 整、`π_M 𝔞₀¹²` についてテータ関数）。**3 は G = yθ³ の次数**：証明の注釈（:184）に `y ^ e θ ^ c = (y θ ^ 3) ^ e θ ^ (c - 3 e)` とあり、単項式の指数は `(c − 3e, 0, e)`。
- `exists_norm_le_norm_indicatorDatum`（:228）：Fourier 反転で `M^(12 f)·F` を真空の平行移動の p 整結合に書き、各平行移動を「指標データ × 1 の冪根」の和に書く。`M^(12 f)` は `M ^ card (Φ × Fin 12 × Unit)`（証明 :261）。
- `exists_le_norm_coeff_indicatorDatum`（:292）：`val₁₂(l) ≤ r`、`c i ≥ 3|l|` なら、ある γ、y₀ で `p^{−r}·‖M^(12f) c₀‖ ≤ ‖vacuumScale^12 · coeff γ (twelveTaylor (indicatorDatum 𝔪 y₀))‖`。
- `norm_map_mul_intVacuum_le`（:336）：t = `M^(12f) ∏B_τ² · c₀` の共役 ≤ `exp(f m b / k)`。証明（:341–371）の勘定は `12 f log M + 2 f n♯ log(2b + n♯) + 12 C q₁² ≤ f m b / k`（最後は `le_of_hasLogBound`）。

#### ③ と ④ の関係について（読めたこと・読めなかったこと）
- ④ の S_p（`localPrimeSumTotal`、重み κ で書く）と ③ の `predictedDivisibility`（列の数 a、a′、l で書く）は別の定義で、置き場所も別（UpperBound/Size と Derivatives/Divisibility）です。**Derivatives の中には、この二つを結ぶ主張はありません**（grep：`predictedDivisibility` と `localPrimeSum` の両方が出るのは `UpperBound/Divisibility/JetExponent.lean` だけ。そこは読んでいません）。形の上では、列が全部高さ 1（a_τ = κ(τ)、a′ = l = 0）のとき `predictedDivisibility` の主項は `v(π_p)∑_e∑_τ (κ(τ)/p^e − κ(τ′))₊` = S_p になります（p = d の e = 0 の項を除く。これは式の読み比べで、Lean では確かめていません）。
- 「④ は ③ の上界に見合う下界」ということは、Sharpness の中では、二つの恒等式が同じ形であること（`mul_sum_weight_sub_localPrimeSumTotal` と `mul_tsum_deductionAt`）と、モジュールの docstring（BoundAttained 冒頭の「forced divisibility S_p」）から読めるだけです。

## 2. 候補（全 97 個。組ごとに重要と思う順。全体を通した順は 0 節）

### 2.1 Appendix（A1〜A30、重要と思う順）

#### A1. 同じ仮定の束（スケール β、L、h）が、名前なしで少なくとも 9 回くり返される
- 型：F1、F2（その他：名前のない仮定の束）
- 場所：`Appendix/DiscreteSeries/Periods.lean:496` `laplace_method`、`:392`、`:426`、`:327`、`:274`、`:239`；`PositionGroup.lean:475`、`:528`、`:800`；利用側 `Spanning/Bessel/LargeFunction.lean:404`
- 何が起きているか：どの定理も
  `(hl : l.HasLargeGap h) (hk : k.HasLargeGap h) (hl_le : ∀ a, |l a| ≤ L) (hk_le : ∀ a, |k a| ≤ L) (hβ : 10 ^ 12 ≤ β) (hβ_le : card n + card m + L ≤ β) (hh : 10 ^ 30 * ((card n + card m) ^ 2 * β.log) ^ 3 ≤ h)`
  をそのまま並べ、結論も `β ^ (20 * (card n + card m) ^ 2)` をじかに書きます。途中の補題では β の条件が `1 ≤ β.log`（:277、:395）、`3 ≤ β`（:429）、`10^12 ≤ β`（:500）と段ごとに違い、T = N² log β を仮定 `hT : T = …` で渡す版（:278、:331）と式をじか書きする版（:396）があります。
- 数の出どころ（主張の算術から読める分）：
  - `10^30 T³`：`inv_one_add_sq_pow_le_exp_pow_four`（:91）`T ρ = 1e-13 → 10^30 T³ ≤ h → (1+ρ²)^{-h} ≤ exp(−100T)^4`。ρ² h ≥ 10^{-26}T^{-2}·10^{30}T³ = 10⁴T ≥ 400T。指数 4 は `norm_dsCoeff_pow_four_le` の四乗。
  - `1e-13` と `1e-12`：ガウス形の仮定 `δ T ≤ 1e-12`（GaussianShape:362）と、局所化 `‖j t − 1‖ ≤ 4r`（Localization:705）。4·ρ ≤ δ にするための一桁、と読めます（推測）。
  - `exp(−100T)` と `β^(−50N)`：T = N log β（ここでの N は (card n + card m)²）なら exp(−100T) = β^(−100N)。`norm_le_two_mul_re_add_mul`（:377）が `12E²` と `G²` の相乗平均を取るので E = β^(−50N)、係数 6。
  - `9N`：減衰 `norm_laplaceIntegrand_le_pow`（:361）を c = 18N で使い（`eighteen_mul_le_of_mul_pow_three_le`、:142）、G² = (2/‖·‖)^{18N} の平方根。
  - `β^(16N)`、`β^(20N)`：`measure_large_ball_le_pow_mul_small_ball`（:473、`β^(16 card ι²)`）と `le_pow_mul_of_le`（:111、`V ≤ β^(16N) W`、`W/4 ≤ 2I + 6β^(−50N)·16^(9N)·V` ⟹ `V ≤ β^(20N) I`）。
  - `(200 β⁵)⁻¹`：小さい球の半径。そこで各係数が 1/2 以上、積が 1/4 以上（:246）。200 と 5 の由来は主張からは読めません。
  - `0.21`、`12`：`norm_mul_sub_mul_le`（:70）の (1 + 1/10)² − 1 = 0.21、`4t`；`norm_le_two_mul_re_add`（:83）で 12t。
- どう直せそうか：`structure LaplaceScale (l k) (β : ℝ) (L h : ℕ)`（フィールド：二つのギャップ、|l|,|k| ≤ L、β の下界、N + L ≤ β、h の下界）を置き、`T := N² log β`、結論の指数 `20 N²` を名前のある定義にする。段の補題は「近くでの誤差 E、遠くでの減衰 G が与えられたら錐に入る」の形にして、`100`、`50`、`9`、`16`、`20` の関係（100 = 2·50、18 = 2·9、16 + 余裕 = 20）が一か所で読めるようにする。
- 確かさ：主張はコードを読んで確かめた。数の関係は主張どうしの算術（証明は見ていない）。

#### A2. 「相手側 k の条件」が三通りに書かれ、`IsLaplaceDatum` のフィールドと定理の仮定で束ね方が違う
- 型：F4、F5
- 場所：`SteepParameters.lean:119, 122`（フィールド `sign_weight_right`、`weight_nonneg_and_le`）；`PositionGroup.lean:409–412, 479–482, 532–535`（三定理の仮定 4 本）；`StationaryPosition.lean:732–736`（`hX_sign`、`hX_zero`、`h_alt`、`h_mono`、`h_mem`）；`PositionGroup.lean:751–752`（`IsSteep (-l') B e'`）
- 何が起きているか：
  - フィールドは連言二つ：`sign_weight_right (x) : η (τ x) = 1 ∧ k.lowestKType (τ x) = 0`、`weight_nonneg_and_le (i i') : 0 ≤ k.lowestKType i ∧ (η i ≠ η i' → k.lowestKType i ≤ 3 * B)`（前半は i' を使わない）。
  - 定理の仮定は同じ内容を 4 本にばらして `h_sign_inl`、`h_weight_inl`、`h_weight_nonneg`、`h_weight_le` と三度書きます。
  - `stationaryMatrices_spec` は「X 上 +1・重み 0、残りは符号が交代、重みは狭義増加で [0, B']」と、**`IsSteep` の鏡像**を 5 本の仮定で書きます。
  - `stationaryMatrices_even`／`stationaryPeriodPoint_spec` は同じ鏡像を `IsSteep (-l') B e'` と書き、`IsSteep.lowestKType_neg_mem`（:717）で [0, 3B] に直します。
- どう直せそうか：l の側の `IsSteep` に対して、k の側の述語を一つ（例：`IsCoSteep k B' e'`＝「X 上 0、残りは増加で [0,B']、符号は交代」）置き、`IsLaplaceDatum` が要る弱い形（非負、両符号なら 3B 以下）はそこから導く補題にする。`IsLaplaceDatum` の二つの連言フィールドは一本ずつに分ける。
- 確かさ：コードを読んで確かめた。

#### A3. `IsLaplaceDatum`（12 フィールド）：選ぶもの・決まるもの・証明用のデータが混ざっている
- 型：F4、F7
- 場所：`SteepParameters.lean:108` `IsLaplaceDatum (lift : Matrix X X ℂ → S) : Prop extends IsSteep l B e`
- 内訳（引数 8 個：`l k j τ B e φ lift`）：
  - `IsSteep` から 5（下の A4）。
  - **φ を決める式**：`phase_eq (s) : l.phase k (subOnePair j s) = φ s`。φ は j、l、k から決まるので、引数ではなく定義にできます。
  - **j への条件**（φ を上の式に置き換えれば j だけの性質）：`trace_eq`、`phase_mul`（加法的）、`re_phase_eq_zero`（純虚）。3 個。
  - **k、η、τ への条件**：`sign_weight_right`、`weight_nonneg_and_le`。2 個（A2）。
  - **証明用のデータ**：引数 `lift` とフィールド `diagonal_spec : ∀ u ∈ unitaryGroup X ℂ, subOnePair j (lift u) = (…, …)`。docstring は「The image of `j` contains a diagonal copy of `U(X)`」で、もとは存在の主張（`IsLaplaceDatum.exists_diagonal`）。存在を消すために切断 `lift` を構造体の引数に上げてあります。`lift` はユニタリでない u にも値を持つ全域関数で、作る側 `IsStationary.diagonalLift`（PositionGroup:385）は `if h : u ∈ unitaryGroup X ℂ then … else 1` です。
  - 結論の不等式は入っていません。
- どう直せそうか：(i) φ を引数から外し `φ := fun s ↦ l.phase k (subOnePair j s)` とする（`phase_eq` が消える）。(ii) `lift` は `U(X) →* S`（または `unitaryGroup X ℂ → S`）にして `if` をなくすか、「j の像が対角の U(X) を含む」という存在のフィールドに戻す。(iii) τ : X → m を、`IsStationary` と同じ `e' : X ⊕ Fin M' ≃ m` に揃える（今は呼ぶ側が `e' ∘ Sum.inl` を渡す、PositionGroup:413）。
- 確かさ：コードを読んで確かめた。

#### A4. `IsSteep`（5 フィールド）：「l が急」の中に、l によらない符号の条件が 2 つ入り、いつも一緒に要る `1 ≤ B` と `Even M` は外にある
- 型：F4、F1
- 場所：`SteepParameters.lean:81`
- 内訳（引数 `l B e`、X と M は e の型から）：全部が条件。`sign_inl`、`sign_inr`（ε と e だけの条件）、`weight_eq_zero`、`weight_strictAnti`、`weight_mem : … ∈ Set.Icc (-3 * B) (-B)`（l の条件）。選ぶもの＝分け方 e と尺度 B。決まるもの・結論なし。
- 気づいた点：
  - `3` は定義にじか書きです。利用側では B = `D.liftWeight 0 τ`（`Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean:124`）。区間の幅が「下端の 3 倍まで」である理由は主張からは読めません。この 3 が `3 * B`（k の上界）、`(6 * B) ^ (M + 1)`（3B + 3B）、`3 * B + a ≤ b ^ 2`（Spanning）に伝わります。
  - `hB : 1 ≤ B` は `IsSteep` を使う定理のほぼ全部に別の仮定として付きます（Localization:565, 700；Periods:329, 394, 428, 499；PositionGroup:478, 531, 752, 776, 803；StationaryPosition:731）。
- どう直せそうか：符号の条件を `IsAlternatingSplit ε e`（ε と e だけ）に分け、`IsSteep` は「分け方が交代的で、重みが [−cB, −B]」の二段にする。`1 ≤ B` を含めるか、`B : {x // 1 ≤ x}` 相当にする。3 に名前を付ける。
- 確かさ：コードを読んで確かめた。

#### A5. 位置の群の上の和 σ が、`finsum` を使った「存在を消す」定義になっている
- 型：F7
- 場所：`PositionGroup.lean:126` `positionSum`、`:132` `lowersFlag_positionSum`；`Positions.lean:66` `LowersFlag`
- 何が起きているか：
  `def positionSum (g : positionGroup ε v) : ℂ := ∑ᶠ z ∈ {z : ℂ | LowersFlag d v (g - 1) z ∧ ¬ LowersFlag d v (g - 1) 0}, z`
  docstring も「Rewritten to use zero whenever it is attainable, and the sum over the singleton of attainable values otherwise」。数学では「(g − 1)v_{j+1} の v_j の係数の和」で、独立なら一意（`IsPosition.lowersFlag_unique`）。一方、係数行列そのものは `loweringCoordinates`（:162、`initFlagCoordinates * ((g − 1) * v)`）として明示的に定義済みです。
  もとの `LowersFlag d v Y σ` も `∃ N, (下三角の条件) ∧ Y * v = initCols v * N ∧ ∑ a, N a a.succ = σ` で、Y から決まる σ を引数に持つ述語です。
- どう直せそうか：`positionSum g := ∑ a, loweringCoordinates … g a a.succ`（位置 `hP` の下で）と定義する。`LowersFlag` は「旗を下げる」（σ なし）と「その係数の和」に分ける。
- 確かさ：定義はコードを読んで確かめた。`loweringCoordinates` で書き直せるかは `loweringCoordinates_spec` の主張からの判断（証明は見ていない）。

#### A6. 同じ結論の定理が三段（`laplace_method`／`integrable_periodIntegrand_and_measure_le`／`period_lower_bound_of_surjective`）、被積分関数も二つの名前
- 型：F5
- 場所：`Periods.lean:496`、`PositionGroup.lean:475`、`:528`；`SteepParameters.lean:101` `laplaceIntegrand`、`PositionGroup.lean:322` `periodIntegrand`
- 何が起きているか：`periodIntegrand hP l k g = c_l(g) * conj c_k(inducedHom g) * exp(conj σ − σ)` は、`laplaceIntegrand l k (R.subtype.prod inducedHom) (σ − conj σ)` と同じ式です（`isLaplaceDatum` の主張 :413–414 がちょうどこの j と φ）。二つ目の定理は一つ目を R に当てたもの、三つ目はそれを全射で引き戻したもので、仮定 15 本ほどと結論の形 `ν {…≤ β + 1 ∧ …≤ β + 1} ≤ ENNReal.ofReal (β ^ (20 * …) * ‖∫ …‖)` が三度書かれます。
- どう直せそうか：`periodIntegrand` を `laplaceIntegrand` の `abbrev` にし、結論を「`HasLaplaceBound j φ ν β`」のような述語にして三つの定理を「データ → 述語」「位置 → データ」「全射で引き戻し」と読めるようにする。
- 確かさ：式の一致は定義の読み比べ（橋渡しの補題の有無は見ていない）。

#### A7. 余り（remainder）が 9 個、明示的な式で定義されている。数学では「ある r があって ‖r‖ ≤ …」
- 型：F7、F2
- 場所：`MinorSecondOrder.lean:43, 47`（`matrixExponentialTailTerm`、`matrixExponentialTail`）、`:198, 202, 207`（`traceLogTail`、`traceSquareCorrection`、`determinantLogRemainder`）、`:270` `logMinorRemainder`、`:282` `expMinorError`；`OneMinor.lean:570` `principalMinorRemainder`；`GaussianShape.lean:150` `weightMinorRemainder`、`:235` `denominatorRemainder`
- 何が起きているか：どれも docstring が「Rewritten from `exists_…`」で、`_spec` が `let r := …; 等式 ∧ ‖r‖ ≤ …` の連言です。例：`principalMinorRemainder` は 4 つの `let` と「一次の項のずれ＋二次の項のずれ＋`logMinorRemainder`」の和で、証明の段取りそのものです。`weightMinorRemainder` の和の範囲 `Ioc (-M) M`（M = ∑|w j|）も証明の都合。数学として読むのは「誤差 r の大きさ」だけです。
- どう直せそうか：数学の主張を「`∃ r, 等式 ∧ ‖r‖ ≤ …`」または「`‖log(左辺) − 主項‖ ≤ …`」（`logMinorRemainder` 型の、左辺から決まる余り一つ）に統一する。存在を避けたいなら、余りは「左辺を主項で割った対数」という**一種類の定義**（`logMinorRemainder` がすでにその形）に揃え、分解した式は証明の中に置く。
- 確かさ：定義と主張はコードを読んで確かめた。

#### A8. 三つの指数関数の小行列式の展開が、余りの違う二通りで述べられている
- 型：F5
- 場所：`MinorSecondOrder.lean:290` `expMinorError_spec`、`:319` `expMinor_eq_cexp_logMinorQuadratic_add_logMinorRemainder`、`:332` `norm_logMinorRemainder_le_of_norm_le`
- 何が起きているか：`expMinorError_spec`：`expMinor Q A₁ A₂ A₃ = cexp (logMinorQuadratic … + r) ∧ ‖r‖ ≤ 216 * ρ ^ 3`（r = `expMinorError`）。次の二つの補題は、同じ等式と同じ上界 `216 ρ³` を r = `logMinorRemainder` で述べます。また `minorLinearPart A₁ A₂ A₃ := A₁ + A₂ + A₃`（:274）は、`logMinorQuadratic`（:264）や主定理（:606）ではじか書きの `A₁ + A₂ + A₃`。`expMinor`（:259）の定義も主定理（:605）では展開して書かれています。
- 数の出どころ：216 = 8·3³（`determinantLogRemainder_spec` の `8 ρ³` を、三つの積の展開の大きさ 3ρ に当てる。`IsExpansion.mul` が ρ + ρ'）。`10^4 δ ζ²` は `216 (2δ)³ (ζ/δ)²` = 1728 δ ζ² の丸め。`18` は `crossTraceSum` の 6 項（対角 3 つは半分）に `norm_crossTrace_sub_le` の 4 を掛けた 3·4/2 + 3·4。
- どう直せそうか：`logMinorRemainder` の版だけを残す。主定理は `expMinor`、`logMinorQuadratic` で述べる。
- 確かさ：主張はコードを読んで確かめた。216、18 の内訳は主張の算術。

#### A9. 記号の衝突：L、M、N、k、τ、σ、ρ、S、Q、h がファイルごと（ときに同じファイルの中）で別の意味
- 型：F6
- 場所と中身（すべて主張と `variable` から確かめた）：
  - **X の外の座標の数**：`IsSteep` では `M`（SteepParameters:66–68、PositionGroup）、StationaryPosition では `L`、`L'`（:47、:730）。StationaryPosition 冒頭の `IsSteep` の説明も「on `Fin L`」。
  - **L**：パラメータの成分の上界（Periods、PositionGroup:476、GaussianShape:51）／座標の数（StationaryPosition）／一次の項の行列（MinorSecondOrder:37、`IsExpansion Q Y L S ρ`）。PositionGroup:476 の `{M M' L h : ℕ}` と StationaryPosition:730 の `{L L' d : ℕ}` が、`stationaryMatrices_even` で出会います。
  - **M**：座標の数／行列（Positions:224 `M : Matrix n p ℂ`、MinorSecondOrder）。
  - **N**：card n + card m（PositionGroup の docstring）／(card n + card m)²（Periods:431 `hN : N = (card n + card m) ^ 2`）／係数行列（Positions:67）／実数（GaussianShape:325）。同じ指数が `20 N²` とも `20 N` とも書かれます。
  - **k**：相手のパラメータ `k : HCParam η`／K の元 `k : maxCompactU ε`（GaussianShape）／ユニタリ行列（OneMinor）／添字。**l** と **o**：OneMinor は順序を `o`、GaussianShape は同じ役を `l`。
  - **τ**：`X → m`（IsLaplaceDatum）／倍率の複素数（MinorSecondOrder `scaleCross Q A τ`）／`X ⊕ Unit ≃ 𝔰.κ`（Spanning 側）／無限素点（Determinant 側）。
  - **σ**：係数の和（LowersFlag）／添字の写像（Localization:404 `σ : X → n`）。**ρ**：展開の大きさ（MinorSecondOrder）／非コンパクト部分の半径（Periods:168）／根の半和（docstring）。別に `ϱ`（振幅、GaussianShape）と `𝔰.ϱ`（Spanning）。
  - **S**：群（SteepParameters、Periods）／添字の集合（OneMinor の docstring）／二次の項（MinorSecondOrder）。**Q**：射影／二次形式 Q_w（docstring）。**h**：ギャップ／仮定の名前（StationaryPosition `h : AreOppositeNodes`）。**μ**：整数の重み／対角行列／実数の節点／一般の行列（Positions:311）。
  - **d と j₀**：コードは `d`、docstring は `j₀ = d + 1`。
- どう直せそうか：X の外の座標の数を一つの文字に（例：`M`、`M'`）、成分の上界を別の文字に、(card n + card m) を `N`、その二乗を別の名前に固定する。
- 確かさ：コードを読んで確かめた。

#### A10. `IsStationary`（9 フィールド）と `IsPosition`（6 フィールド）：内訳と、`±1` の持ち方
- 型：F4、F3
- 場所：`Positions.lean:46`、`:80`
- 内訳：
  - `IsPosition ε η d v i₀`：選ぶもの＝v、i₀（d は v の型）。フィールドは全部条件：`card_eq`（型 n、m だけの条件）、`independent`、`gram_eq_zero`、`gram_last_eq_sign`、`isometry`、`orthogonal`。決まるもの・結論なし。
  - `IsStationary l k e e' d v i₀`：上の 6 ＋ `shift`、`adjoint_weight_mul_eq`、`apply_inl`。e、e' は `apply_inl` にしか現れません。e の `L`、e' の `L'` は暗黙の引数で、`L = L' + 2d + 1`（`card_eq` と同じ内容）は構造体の中では結び付いていません。
- 気づいた点：`gram_last_eq_sign : (…) (Fin.last d) (Fin.last d) = 1 ∨ … = -1`。符号は選言で、実際の値 `(-1)^{L'}` は `stationaryMatrices_spec` の結論の一つ（:740）として別に出ます。使う側（PositionGroup:594、:756）は「= 1」を追加の仮定・結論として持ち回ります。`gram_eq_zero` も `a ≠ last ∨ b ≠ last → … = 0` で、あとの補題（Positions:429、StationaryPosition:528）では `if a + b = 2 * d then … else 0` という別の形に書き直されます。
- どう直せそうか：グラム行列を一つの等式 `vᴴ * signMatrix ε * v = s • (last, last の単位行列)`、`s : ℤˣ` にする（s を引数か、決まる量として取り出す関数に）。`card_eq` は L、L'、d の関係として `IsStationary` 側で述べる。
- 確かさ：コードを読んで確かめた。

#### A11. `stationaryPeriodPoint` は証明を引数に取る定義で、`extendPositionUnitary` は定義の中に証明が入っている
- 型：F7
- 場所：`PositionGroup.lean:773` `IsSteep.stationaryPeriodPoint`、`:333` `IsPosition.extendPositionUnitary`、`:385` `IsStationary.diagonalLift`；`Localization.lean:267` `extendPositiveUnitary`
- 何が起きているか：
  - `stationaryPeriodPoint (hM : Even M) (h_steep) (h_steep') (hB : 1 ≤ B) (hl : l.HasLargeGap h) : USign (ε ⊕ 1)` の中身は `(U.of … (fromCols i₀ (v.col 0)) (証明))⁻¹`。行列 `(i₀, v₁)` 自体は仮定によらず決まるのに、「ユニタリ群の元である」証明を作るために仮定 5 本が引数になっています。docstring は「Rewritten from `IsSteep.exists_volume_le_mul_norm_integral_dsCoeff`」。
  - `extendPositionUnitary` は `def` の本体に `have h_cancel … have h_sub … have h_adj … have h_unitary … have h_lowers …` と 18 行の証明が入っています。docstring は定義の説明ではなく、もとの存在定理の主張（「Every `y` in U(η) is the image … of an element g …」）です。
  - `extendPositiveUnitary`（Localization）と `extendPositionUnitary`（PositionGroup）は名前が一字違いで、どちらも「1 + Q (u − 1) Q†」（Q = `inclMatrix` か i₀）という同じ作り方です（F5、F6）。
- どう直せそうか：行列の式（`1 + i₀ (y − 1) i₀†`、`fromCols i₀ v₁`）を証明なしの定義にし、「U(ε) に入る」「旗を下げる」は補題にする。二つの「延長」は、等長な埋め込み Q を引数にした一つの定義にする。数学の主張（`inducedHom` は全射、`∃ y, ‖y‖² ≤ β ∧ …`）は存在の形で一度述べる。
- 確かさ：コードを読んで確かめた。

#### A12. 節点が実数で、整数の重みから毎回 `(… : ℝ) = μ i` で渡される。`AreSeparatedNodes` の「1 以上離れる」は整数なら自動
- 型：F8、F4
- 場所：`StationaryPosition.lean:51` `AreOppositeNodes`（3 フィールド）、`:275` `AreSeparatedNodes`（6 フィールド）、`:708` `stationaryNodes`、`:613, 631, 662–663`（仮定 `hμ : ∀ i, (l.lowestKType (e (Sum.inr i)) : ℝ) = μ i`）
- 内訳：
  - `AreOppositeNodes μ μ'`：`strictAnti`、`strictMono`、`lt`。全部条件。
  - `AreSeparatedNodes μ μ' D`：`one_le : 1 ≤ D`（引数 D への条件）、`pairwise_left`、`pairwise_right`、`one_le_abs_sub`（離れている：3 つ）、`abs_sub_le`、`abs_le`（D で押さえる：2 つ）。D は評価のための数で、使われるのは D = 3B + B' だけです（:741–744 の結論から）。
- 何が起きているか：重みは `ℤ` 値（`HCParam`）なのに、節点は `Fin L → ℝ`。`polyVec`、`isometryScale` は `√|…|` を含む実数で、行列にするとき ℂ に上げます（`positionVec`、:396）。整数で相異なれば差は 1 以上なので、`AreSeparatedNodes` の前半 3 フィールドは「単調＋整数」から出ます。
- どう直せそうか：節点を `Fin L → ℤ` にして `AreSeparatedNodes` を「`AreOppositeNodes` ＋ 大きさ D」に縮めるか、少なくとも `stationaryNodes` を通す形に統一して `hμ` 型の仮定を消す。
- 確かさ：定義と主張はコードを読んで確かめた。「前半 3 つが自動」は数学的な判断（Lean では確かめていない）。

#### A13. 評価の定数がじか書きで段ごとに積み上がる（小行列式 → ガウス形）
- 型：F1
- 場所：`MinorSecondOrder.lean:607`（`10 ^ 4 * δ * ζ ^ 2`）、`OneMinor.lean:561, 596`（`10 ^ 5 * δ * (…)`）、`GaussianShape.lean:169`（`10 ^ 5`）、`:257`（`5 * 10 ^ 5`）、`:327`（`10 ^ 6`、`1e-12`、`5100`）、`:52`（`2000 * (card n + L + 1) ^ 6) ^ (2 * card n ^ 2)`）、`:74`（`5000`）、`:366`（`ϱ / 10 + exp (-100 * T)`）
- 何が起きているか：10⁴ → 10⁵ → 5·10⁵ → 10⁶ と一段ごとに定数が大きくなり、最後に `δT ≤ 10^{-12}` と合わせて `1/10` になります。
  - 10⁴ → 10⁵：`mul_sq_add_add_le_mul_sq_add_sq`（OneMinor:559、private）`δκ² + 18δκζ + 10⁴δζ² ≤ 10⁵δ(x² + κ²)`、ζ ≤ x + κ。三つの項は `principalMinorRemainder` の三つの部分に対応します（一次のずれ `δ‖[P,k]‖²`、:325；二次のずれ `18δ‖Q−P‖ζ`、:423；高次 `10⁴δζ²`）。
  - 5·10⁵、10⁶：`denominatorRemainder` は `weightMinorRemainder` に `n²‖Z‖` の項を足したもの（:236）。10⁵ から 5·10⁵ になる内訳、10⁶ にする理由は主張からは読めません。
  - `5000`、`5100`、`100`：K 型のノルムの下界 `exp(−5000T)`（:74）で割ると `exp(−5100T)/exp(−5000T) = exp(−100T)`。`mul_norm_exp_sub_one_le`（:325）の `exp(−5100 T)` はそのための数と読めます。
  - `(2000 (n+L+1)⁶)^(2n²)`：由来は主張からは読めません。
  - `δ ≤ 1/20`：OneMinor・MinorSecondOrder の全定理の仮定。`ρ ≤ 1/10`（三つの積、2δ）、`ρ ≤ 1/3`（`IsExpansion.mul`）、`‖M‖ ≤ 1/2`（対数）の順に遡れます。
- どう直せそうか：`C_minor`（= 10⁵）のように名前を付け、「一つの小行列式の余りが C δ(…) なら、積の余りは C' δ(…)」の形で述べる。最後のガウス形は「余りが ≤ c δ(q + Q + N) で cδT が小さければ」という仮定つきの補題（`mul_norm_exp_sub_one_le` がすでにその形）を前面に出す。
- 確かさ：数が現れる場所はコードを読んで確かめた。内訳は主張の算術で読める分だけ。

#### A14. `offBlockIndicator` は 0/1 の整数ベクトルで射影を表す。射影 `coordProj` は別にある
- 型：F3、F5
- 場所：`Localization.lean:182` `offBlockIndicator (e) (i : n) : ℤ := (e.symm i).elim 0 1`、利用 `:198, 216, 566, 600`
- 何が起きているか：「X の外の行（列）だけ残す」を `intDiagonal (offBlockIndicator e) * A`（`A * intDiagonal …`）と書きます。同じフォルダの OneMinor・GaussianShape は、添字の述語による射影 `coordProj p` を使っています。
- どう直せそうか：`coordProj (fun i ↦ (e.symm i).isRight)` にする。
- 確かさ：`offBlockIndicator` の定義と利用はコードを読んで確かめた。`coordProj` の定義は Lib 側で見ていない（OneMinor 冒頭の説明による）。

#### A15. `0 ^ i * φ s` で場合分けを表している
- 型：F3
- 場所：`Localization.lean:308` `IsLaplaceDatum.phase_pow_mul`：`l.phase k (subOnePair j s ^ i * subOnePair j s) = 0 ^ i * φ s`
- 何が起きているか：docstring は「`φ s` for `i = 0` and `0` for `i > 0`」。`0 ^ 0 = 1` に頼った書き方です。
- どう直せそうか：`if i = 0 then φ s else 0`、または二つの補題（i = 0、i ≥ 1）。
- 確かさ：コードを読んで確かめた。

#### A16. `HasLargeGap` が、仮定としてもインスタンスとしても渡される。ギャップの定数 `500 n³` は Lib に埋まっている
- 型：F6、F1
- 場所：`Localization.lean:540` `norm_dsCoeff_pow_four_le {h : ℕ} [hg : l.HasLargeGap h]`；ほかはすべて `(hl : l.HasLargeGap h)`；`OneMinor.lean:227`、`GaussianShape.lean:251` は `(hl : l.HasGap h)`；定義は `Lib/DiscreteSeries/FlenstedJensen/Defs.lean:146, 155, 90`
- 何が起きているか：`HasGap` は `class`（h は `outParam`）で、`HasLargeGap A := l.HasGap (gapThreshold n A)`、`gapThreshold n A = 500 * card n ^ 3 + A`。Appendix の docstring は「gap `500 n ^ 3 + A`」と毎回書き下します。GaussianShape の補題（:51、:71、:359）では A が結論に現れず（任意の A でよい）、Localization では A = h が減衰の指数、Periods では h ≥ 10³⁰T³ と、同じ引数の役が違います。`500 n³` がどこで要るかは Appendix の主張からは読めません（Lib の二乗可積分性の側と推測）。
- どう直せそうか：Appendix の入口で「ギャップ g ≥ g₀(n) + h」の g₀ と h の役（g₀：係数が定義できるため、h：減衰の指数）を一度説明し、渡し方（仮定かインスタンスか）を揃える。
- 確かさ：Appendix 側と Lib の定義 3 つはコードを読んで確かめた。500n³ の用途は推測。

#### A17. `IsPosition` の直交の補題が、転置違いで 4 つ＋座標写像が 4 つ
- 型：F5
- 場所：`Positions.lean:155, 158, 162, 168, 174`（`formAdjoint_mul_vec`、`vec_orthogonal`、`initCols_orthogonal`、`orthogonal_initCols`、`initCols_isotropic`）；`:179, 197, 209`（`flagCoordinates`、`initFlagCoordinates`、`positionCoordinates`）、`PositionGroup.lean:162` `loweringCoordinates`
- 何が起きているか：`orthogonal_initCols : vᴴ * signMatrix ε * initCols v = 0` と `initCols_isotropic : (initCols v)ᴴ * signMatrix ε * v = 0` は互いに随伴で、docstring も「A は B に直交」「B は A に直交」と対になっています。`flagCoordinates = ((vᴴ v)⁻¹ vᴴ)(1 − i₀ i₀†)` は docstring どおり「存在を消すための明示的な左逆」（Rewritten using the ordinary positive Hermitian Gram matrix）で、ε の形式ではなく通常の内積のグラム行列を使っています。
- どう直せそうか：直交は「`[i₀ | v]` のグラム行列」の一つの等式にまとめる。座標は `positionCoordinates`（`[i₀ | v]` の左逆）一つを定義し、ほかはその行の取り出しにする。
- 確かさ：主張と定義はコードを読んで確かめた。

#### A18. 「二つのトレース」が、個別二つと連言一つで三度
- 型：F5
- 場所：`Positions.lean:456` `IsPosition.trace_eq`、`:478` `IsStationary.phase_eq`、`:500` `IsStationary.trace_eq_and_phase_eq`
- 何が起きているか：三つ目は前の二つの連言（`Y.trace = Y'.trace ∧ l.phase k (Y, Y') = σ + conj σ'`）で、docstring は三つとも設定を初めから説明し直します（各 6〜8 行）。`trace_eq` の仮定 `σ σ'` は結論に現れません。
- どう直せそうか：連言の定理をやめるか、二つを `private` にして「二つのトレース」を一つだけ見せる。
- 確かさ：コードを読んで確かめた。

#### A19. 停留の位置の定理が二つ（一般の d と、d = 0 で相手が −l）、行列の定義も二層
- 型：F5、F1
- 場所：`StationaryPosition.lean:730` `IsSteep.stationaryMatrices_spec`、`PositionGroup.lean:749` `IsSteep.stationaryMatrices_even`；`StationaryPosition.lean:396, 404`（`positionVec`、`positionIsometry`）と `:708–719`（`stationaryNodes`、`stationaryVectors`、`stationaryIsometry`）
- 何が起きているか：`stationaryMatrices_even` は前者の d = 0、(l, k) := (−l', −l)、B' = 3B の場合で、上界が `(3B + B')^L` → `(6 * B) ^ (M + 1)`、符号が `(−1)^{L'}` → `= 1`（M が偶数だから）に変わります。`Even M` はここで初めて要り、理由（v₁ の長さを +1 にするため）は主張の比較から読めますが、docstring には書いてありません。`stationary*` は `position*` に `stationaryNodes` を入れただけの三つの定義です。
- どう直せそうか：`stationaryMatrices_even` を「系」と明示し、`Even M` の役を書く。`position*`／`stationary*` はどちらか一層に。
- 確かさ：主張はコードを読んで確かめた。「特別な場合である」は主張の読み比べ（証明は見ていない）。

#### A20. 結論の体積が `ENNReal.ofReal (…)` と `volume.real`、ノルムが作用素ノルムと Frobenius ノルムを行き来する
- 型：F8、F6
- 場所：`Periods.lean:503–505`（`ν {…} ≤ ENNReal.ofReal (β ^ … * ‖∫ …‖)`）、`:448`（`ν.real A / 4 ≤ …`）、`PositionGroup.lean:811`（`volume.real {g | ‖g − 1‖ ≤ 1} ≤ β ^ … * ‖∫…‖`）、`Spanning/Bessel/LargeFunction.lean`（`besselGraphMeasure.real {… ≤ 1}`）
- 何が起きているか：
  - 主定理は ENNReal、応用の二つは実数（`.real`）で、球も `{‖g‖ ≤ β + 1 ∧ ‖g'‖ ≤ β + 1}` から `{‖g − 1‖ ≤ 1}` に変わります（橋は `norm_le_add_one_of_norm_sub_one_le`、Periods:464）。
  - ノルムは `open Norms.Frobenius`（Localization、GaussianShape の大半、OneMinor、MinorSecondOrder、Periods の Cone 節）と `open Norms.L2Operator`（GaussianShape の Dimension 節、Periods の後半、PositionGroup）で切り替わり、同じ `‖g − 1‖` という記法の意味が節ごとに違います。GaussianShape 冒頭は「Except in the first section, the norm of a matrix is the Frobenius norm」と断っています。Periods の `…_of_near`（:279）は Frobenius で δ、`one_div_four_le…`（:246）は作用素ノルムで (200β⁵)⁻¹。
  - ギャップ `h : ℕ`、上界 `L : ℕ` を実数の不等式 `10 ^ 30 * T ^ 3 ≤ h` で比べます（キャスト）。
- どう直せそうか：主定理も `.real` で述べる（可積分性があるので有限）。ノルムは、主張の中では `frobeniusNorm`／`opNorm` のように名前で書き分ける。
- 確かさ：コードを読んで確かめた。

#### A21. docstring が、定義ではなく「もとの定理」を説明している
- 型：その他（docstring と中身）
- 場所：`GaussianShape.lean:348–356` `gaussianAmplitude`；`StationaryPosition.lean:645–655` `positionWeightCorrection`；`PositionGroup.lean:327–333` `extendPositionUnitary`；`SteepParameters.lean:123–125` `diagonal_spec`
- 何が起きているか：
  - `gaussianAmplitude` の docstring は「**Gaussian shape.** Let the parameter … is within `ϱ / 10 + exp (-100 T)` of a number `ϱ ∈ [0, 1]`」という定理の主張で、定義 `exp (−Q_{−λ^ρ}(log g)/4)` の説明がありません。肝心の定理 `gaussianAmplitude_spec` の docstring は一行「The interval and approximation bounds from `exists_norm_dsCoeff_div_cexp_sub_le`」で、消えた名前を指します。
  - `positionWeightCorrection` も同じ（定理「μ i₀ = i₀ μ' modulo the span of the v_a」の説明が定義に付いている）。
  - `diagonal_spec` の docstring は「The image of `j` contains …」と存在の言い方のまま。Periods 冒頭（:45–46）も「For each unitary `u` … there is an `s`」。
- どう直せそうか：定理の説明を `_spec` 側に移し、定義には式の説明を付ける。
- 確かさ：コードを読んで確かめた。

#### A22. `polarFactors_spec` と `polarTranslate`：極分解が、置き場所も使い方もずれている
- 型：F7、F5
- 場所：`SteepParameters.lean:48` `polarFactors_spec`；`Localization.lean:684` `polarTranslate`、`:621` `blockTranslate`
- 何が起きているか：`polarFactors_spec` は「急なパラメータ」のファイルにある一般の線形代数の補題で、`let z := CFC.abs a; let k := a * z⁻¹; k ∈ unitaryGroup ∧ z.PosSemidef ∧ a = k * z`。`polarTranslate` は `k` を名前で使わず `star (a * (CFC.abs a)⁻¹)` とじかに書きます。`blockTranslate lift u s := lift u * s` は一行の定義で、docstring は「Rewritten from `…exists_laplaceIntegrand_eq_and_onBlock_eq`」。局所化の主張 `polarTranslate_spec` は「ある t があって」を「t := polarTranslate … s」に置き換えたものです。
- どう直せそうか：`polarUnitary a := a * (CFC.abs a)⁻¹` を定義して Lib の線形代数へ移す。局所化は「`∃ t, θ t = θ s ∧ ‖j t − 1‖ ≤ 4r`」という存在の形で読めるようにする（t の式は証明に置く）。
- 確かさ：コードを読んで確かめた。

#### A23. Periods の錐の補題が、同じ結論で四段
- 型：F5
- 場所：`Periods.lean:274` `…le_mul_re_add_of_near`、`:327` `…le_mul_re_add`、`:392` `…le_two_mul_re_add_mul_pow`、`:426` `…le_two_mul_re_add`
- 何が起きているか：1 つ目と 2 つ目は結論が同じ `‖θ s‖ ≤ 2 re θ s + 12 exp(−100T)`（近くだけ／全部）。4 つ目は「`norm_laplaceIntegrand_le_pow`（c = 9N）∧ 3 つ目」を N = (card n + card m)² の文字で言い直した連言です。名前（`le_mul_re_add`、`le_two_mul_re_add_mul_pow`、`le_two_mul_re_add`）からは違いが読めません。
- どう直せそうか：「錐（誤差 E）」「減衰（G）」「錐＋減衰」を、E と G を引数にした一般の形で一度ずつ述べ、名前を `mem_cone_of_near`、`mem_cone`、`mem_cone_decay` のように内容で付ける。
- 確かさ：主張はコードを読んで確かめた。

#### A24. `subOnePair` と、じか書きの `(g : Matrix) − 1` が混在
- 型：F5、F6
- 場所：`SteepParameters.lean:94` `subOnePair`；`Periods.lean:279–280`（`‖((j s).1 : Matrix n n ℂ) - 1‖ ≤ δ`）と `Localization.lean:336, 705`（`‖(subOnePair j s).1‖ ≤ …`）
- 何が起きているか：同じ量 g − 1 が、Localization では `(subOnePair j s).1`、Periods・PositionGroup では型注釈つきのじか書き、Spanning 側では `(subOnePair (besselPairHom x) s).fst`。`IsLaplaceDatum.diagonal_spec` の右辺の対も同じ形の式を二度書きます。
- どう直せそうか：どちらかに統一（`subOnePair` を使うなら、`.1`／`.2` に名前を付ける）。
- 確かさ：コードを読んで確かめた。

#### A25. `(−1)^(i : ℕ)` の符号と、`(-1) ^ L'`、`(-1) ^ (L' + 1)`：符号が自然数の冪で持ち回られる
- 型：F3
- 場所：`SteepParameters.lean:85`（`sign_inr`）、`StationaryPosition.lean:71` `alternatingSignForm`、`:99, 129, 175, 221, 248`、`:734`（`h_alt`）、`:740`
- 何が起きているか：交代する符号は `ε (e (Sum.inr i)) = (-1) ^ (i : ℕ)`（ℤˣ の中）、`alternatingSignForm` では実数の `(-1) ^ (i : ℕ)`、留数の計算では `(-1) ^ L'`（q(μ_i) の符号）。`isometryScale` が `√|p(μ'_j)/q'(μ'_j)|` と絶対値を取るので、符号の情報は `(-1)^{L'+1}`、`(-1)^j` として別の補題に出ます。
- どう直せそうか：`altSign : Fin M → ℤˣ` を一つ定義し、`IsSteep`、`alternatingSignForm`、`h_alt` で共有する。
- 確かさ：コードを読んで確かめた。

#### A26. `IsExpansion`（3 フィールド）：全部が不等式で、引数 5 つのうち L、S は「展開の項」
- 型：F4
- 場所：`MinorSecondOrder.lean:129` `IsExpansion (Q Y L S : Matrix n n ℂ) (ρ : ℝ)`
- 内訳：`norm_linear_le : ‖L‖ ≤ ρ`、`norm_sub_linear_le : ‖Y - L‖ ≤ ρ ^ 2`、`norm_trace_rest_le : ‖(Q * (Y - L - S)).trace‖ ≤ ρ ^ 3`。選ぶもの＝L、S（Y の一次・二次の項として人が与える）と大きさ ρ。Q は三つ目にだけ現れます。使われるのは `isExpansion_exp`、`IsExpansion.mul`、`determinantLogRemainder_spec` の三か所だけで、このファイルの中の道具です。
- どう直せそうか：このままでも読めます。直すなら「Q に対する ρ の三次までの展開」と docstring に明示し、`ρ ≤ 1/3` を含めるか検討（`mul`、`norm_le`、`determinantLogRemainder_spec` の全部が要求）。
- 確かさ：コードを読んで確かめた。

#### A27. `positionGroup`、`InducesOn`、`LowersFlag` が `∃` を含む述語で、あとから明示的な証人が別に定義される
- 型：F7、F2
- 場所：`Positions.lean:66, 73`；`PositionGroup.lean:116–119`（carrier `{g | ∃ σ, LowersFlag d v (g − 1) σ}`）、`:224` `inducesOn`、`:652` `positionWeightCorrection`
- 何が起きているか：`InducesOn d v i₀ Y Y' := ∃ C, Y * i₀ = i₀ * Y' + initCols v * C`。一方で `IsPosition.formAdjoint_mul_mul_eq`（StationaryPosition:696）は同じ形の仮定 `hC : M * i₀ = i₀ * M' + v * C` を C を引数にして取り（こちらは `v`、あちらは `initCols v`）、`positionWeightCorrection` は C の明示的な式です。`Positions.lean:276, 314` の定理も `N`、`N'` を引数に取る版（`hN : Y * v = initCols v * N`）と `LowersFlag`（∃ N）の版が並びます。
- どう直せそうか：「A を法として」を部分空間の言葉（`Y i₀ − i₀ Y'` の列が span(initCols v) に入る）で一つ定義する。
- 確かさ：コードを読んで確かめた。

#### A28. ファイル名・節の名前と中身のずれ
- 型：F6
- 場所：`SteepParameters.lean:38`（`section Localization`。Localization.lean も同じ節名）、`:48`（極分解）；`PositionGroup.lean:580`「Restriction to `U(ε)`」（`n ⊕ Unit` の話で、位置の群の一般論とは別の応用）；`Spanning/Bessel/LargeFunction.lean:404` `IsSteep.exists_stationary_point`（名前空間は `New.DiscreteSeries.IsSteep` だが、置き場所は Spanning）
- 何が起きているか：「停留点」という語は Appendix の中には無く（`stationary position`、`stationaryPeriodPoint`）、Spanning 側の定理名 `exists_stationary_point` にだけ現れます。Appendix の「位置 (v, i₀)」と Spanning の「点 x ∈ G₁」が同じものの二つの見え方であること（x は (i₀, v) から作る行列）は、Appendix の主張だけでは読めません。Determinant が使う方は `stationaryPeriodPoint`（y = (i₀, v₁)⁻¹）。
- どう直せそうか：「位置」と「点」の対応（点 = 列を並べた行列 `fromCols i₀ v`）を Positions の冒頭に書き、Restriction の節は別ファイルに分ける。
- 確かさ：名前と節はコードを読んで確かめた。「x は (i₀, v) から作る」は LargeFunction:430–432 の `let v`、`let i₀` と PositionGroup:779–783 からの推測（Spanning の証明の続きは読んでいない）。

#### A29. `gaussianAmplitude_spec`／`one_le_pow_mul_kTypeNormSq`：T の三つの下界が毎回ばらで並ぶ
- 型：F2（名前のない仮定）
- 場所：`GaussianShape.lean:72–73, 361–362`（`(hT : 1 ≤ T) (hT_card : card n ^ 2 ≤ T) (hT_log : card n ^ 2 * Real.log (card n + L + 1) ≤ T)`）、Periods では `T = (card n + card m)² log β`
- 何が起きているか：GaussianShape は T を「三つの量以上の任意の実数」として仮定で受け、Periods は T を式で決めます。二つをつなぐ計算（N² log β が三つを満たす）は Periods:274 の証明の中で、主張には出ません。
- どう直せそうか：`laplaceT n L := max 1 (n² · max 1 (log (n + L + 1)))` のような定義にするか、A1 の `LaplaceScale` に含める。
- 確かさ：コードを読んで確かめた。

#### A30. `Localization` の `6`、`4 r`、`r ≤ 1/6`
- 型：F1
- 場所：`Localization.lean:567, 601`（`6 * (‖y‖² + ‖y'‖²)`）、`:701, 705–706`（`r ≤ 6⁻¹`、`4 * r`）、`:99–102`（`2 * C * ‖y‖²`）
- 何が起きているか：行・列の評価が `6(‖y‖² + ‖y'‖²)`。`norm_sq_add_re_trace_le`（:98）は一般の `a`、`C` で述べてあり（`a‖v(g−1)‖² + 2 re tr(w(g−1)) ≤ 2C‖y‖²`）、C = 3B を入れて B で割ると 6 が出る、と読めます（μ ∈ [−3B, −B]、μ' ≤ 3B から）。`4r` と `1/6` の関係は主張からは読めません。
- どう直せそうか：`IsSteep` の 3 に名前が付けば（A4）、6 = 2·3 と書ける。
- 確かさ：数の場所はコードを読んで確かめた。6 = 2·3 は主張の形からの推測。

### 2.2 Derivatives：FormalGroup・Divisibility・Vacuum/Divisibility.lean（C1〜C21、重要と思う順）

#### C1. `predictedDivisibility` は「γ_p·B − v(π_p)·控除」を開いた式で定義され、もとの形は補題の側にある
- 型：F7、F1、F4
- 場所：`Derivatives/Divisibility/Count.lean:426` `predictedDivisibility`、`:440` `deductionAt`、`:509` `mul_tsum_deductionAt`、`:551` `mul_sum_deductionTerm_le`
- 何が起きているか：定義は上に引用した式。読む人は (·)⁺ と `if p = d then 1 / 2 * …` の由来を定義から読めない。由来は `mul_tsum_deductionAt` の証明の中（`h_posPart : (u - u')⁺ = u - min u u'` と `zerothTerm`）にしかない。式の `1 / 2` は `piPrimeValuation d d` の値がじかに書かれたもの、`if p = d` の中身は `deductionTerm p κ N ∅ τ (pr 0 τ) 0` を開いたもの。e の範囲も、得（I_p = `positivePartnerExponents`）と控除（I_p° = `partnerExponents`）で一つずれていて、そのずれを `if p = d` で埋めている。
- どう直せそうか：`predictedDivisibility := gammaPrime d p * boxes κ N - piPrimeValuation d p * ∑' e, deductionAt d p pr κ N e` を定義にし（「箱ごとの得 − 合同条件の値段」）、(·)⁺ の式は `predictedDivisibility_eq` という補題にする。あるいは少なくとも `1 / 2` を `piPrimeValuation d p` に、中身を `deductionTerm … 0` に書く。
- 確かさ：コードを読んで確かめた（証明も読んだ）。

#### C2. ϖ と λ が、段ごとに別々に `∃` されている。単数であることは途中で捨てられ、Sharpness は別の `∃` から取り直す
- 型：F2
- 場所：`Lib/CM/FormalGroup/FormalParameter.lean:229` `exists_scaled_formalParam`（∃ ϖ Y）、`Derivatives/FormalGroup/Exponent.lean:775` `exists_exponent_tsum`（∃ ϖ Ξ W l）、`Derivatives/FormalGroup/ThetaProducts.lean:447` `exists_hasNormalForm`（∃ ϖ l）、`Derivatives/Vacuum/Divisibility.lean:174` `exists_hasNormalForm_jetSeries`（∃ ϖ l）、`Derivatives/Divisibility/NormalForm.lean:53` `HasNormalForm`（∃ W）
- 何が起きているか：ϖ は「‖ϖ‖ = p^{−ρ_p} で T(ϖ z)/ϖ が整」という一つの数だが、四つの主張でそれぞれ `∃` され、Count の定理は `(hϖ : ‖ϖ‖ = p ^ (-varpiValuation P.d p))` と `hF : HasNormalForm … ϖ l F` を仮定に取る。`exists_hasNormalForm_jetSeries` の証明は `obtain ⟨ϖ, l, hϖ, -, h_normalForm_thetaProd⟩` と、λ が単数であること（惰性）を捨てる。`exists_hasNormalForm` を呼ぶ所は Vacuum/Divisibility と Sharpness/Cases の二か所で、後者は同じ `∃` をもう一度開く。Exponent の中でも λ は `exists_functional_equation_exponentSeries`（∃ l）→ `exists_seriesToCp_eq_exponentSeries_of_inert`（∃ Ξ l）→ `exists_eq_exponentSeries_dvd_sub_tsum_of_inert`（∃ Ξ l、`IsUnit l`）と三度 `∃` される。
- どう直せそうか：`CMLattice.varpi`（選んで固定）と、`structure IsNormalFormDatum (ϖ) (l)`（‖ϖ‖、Y の合同、惰性なら λ_{e 0} 単数）を置き、「一つの曲線」「θ の積」「標準データ」の三段はその同じ (ϖ, l) についての主張にする。λ は、惰性なら [z^{p+1}]Ξ₁ の剰余、分岐なら 2·[z²]Ξ₁ の剰余と読めるので、定義にできそうに見える。
- 確かさ：`∃` の並びと `-` で捨てている所はコードを読んで確かめた。λ を係数で定義できるという点は、段 3・4 の主張の形からの推測。

#### C3. 誤差 `card (P.Φ s) * N ^ 3 * (1 + log_p …)` が名前なしで 5 つの主張にあり、形が二通り
- 型：F1、F8
- 場所：`Count.lean:601`（`card (P.Φ s) * N ^ 3 * (p.log B + 1)`）、`:680`、`:718`、`Vacuum/Divisibility.lean:228`、`:265`（`card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max B 1 : ℕ))`）。ほかに UpperBound の `JetExponent.lean`、`ThetaLiftGauge.lean` にも同じ式（grep で見ただけ）。
- 数の出どころ：Legendre の `card σ * (p.log l + 1)`（`norm_jet_le_of_isHomogeneous` :104）の σ が新しい変数の型 `DirectionVar Φ n' N = (Σ h : Fin N, Fin h) × Φ × n'` で、`card_directionVar_le : card … ≤ card Φ * card n' ^ 3`（:139）。つまり **N³ は「(高さ, 方向) の組が N² 個以下 × 行が N 個」の粗い上界**、f = card Φ。log は自然数の `p.log B` から `Real.logb p (max B 1)` に `_of_charges` の証明で緩めている（`h_error`）。
- どう直せそうか：`legendreLoss p (card Φ) N B` のような定義にするか、「変数の個数 V についての損 V·(1+⌊log_p B⌋)」を仮定に取る形にして、V ≤ f N³ は最後に入れる。log は一方に揃える。
- 確かさ：コードを読んで確かめた。

#### C4. 「存在」を消すための定義と `_spec` が Exponent と NormalForm に並び、主張が証明の都合の形になっている
- 型：F7
- 場所：`FormalGroup/Exponent.lean:63` `congruenceTail`、`:98` `integralCoeffSeries`、`:111` `integralCoeffSeries_congruent`、`:259` `integralCoefficients`、`:263` `integralCoefficients_spec`、`:270` `integralThetaFactor`、`:278` `integralThetaFactor_spec`、`:295` `inverseParameter`、`:308` `inParameter`、`:313` `classLeadingCoeff`、`:318` `classRemainder`、`:326` `classRemainder_spec`；`Divisibility/NormalForm.lean:171` `normalPrefactor`、`:175` `HasNormalForm.prefactor_eq`、`:186` `prefactor_integral`、`:194` `HasNormalForm.substFactor`、`:202` `substFactor_spec`
- 何が起きているか（`let`／`_spec` の結論は全部読んだ）：
  - `integralCoeffSeries_congruent`：`let Ξ := integralCoeffSeries F (norm_coeff_le_one_of_congruent h); seriesToCp Ξ = F ∧ C π ∣ Ξ - G`。
  - `integralThetaFactor (hϖ : ‖ϖ‖ ≤ …)` は証明を引数に取る定義で、`_spec` が「θ(ϖ z) = W exp(c_ϖ Ξ₁)」。
  - `classRemainder_spec`：`C.classRemainder hH i ∈ C.integralSeriesRing ∧ congruencePart (q−1) i H = l • T ^ i + T ^ (i + (q−1)) * C.classRemainder hH i`。
  - `HasNormalForm.substFactor` は、`HasNormalForm` が `∃ W` なのにその W を使わず、`normalPrefactor`（F(ϖz)·exp(−…)）の係数が整という証明から `fun n ↦ ⟨_, hF.prefactor_integral n⟩` で W を作り直す。
  - docstring は「Rewritten from `exists_…`」「Integrality bound used in …」「The equality and divisibility in … for the explicit series」で、数学の中身は消えた元の補題の名前を指す。`classLeadingCoeff`、`classRemainder` は `exists_smul_negLogThetaPart_sub_rescale_eq` の証明の中だけで使う道具に見える。
- どう直せそうか：「ℂ_p 上の級数で係数が整なもの ↔ 𝒪 上の級数」を Lib に一度だけ置き（`integralCoeffSeries`、`integralCoefficients`、`substFactor` の中の作り直しは三つとも同じ操作。前回 22 の補足）、W は `HasNormalForm` を構造体にしてフィールドにする。数学の主張は「∃ l ∈ 𝒪, ∃ H' ∈ 𝒪[[T]], …」の形で一度述べる。
- 確かさ：定義と主張はコードを読んで確かめた。「証明の中だけで使う」は名前と docstring からの推測（使用箇所は `integralCoeffSeries`、`integralCoefficients` だけ grep で確かめ、どちらも Exponent.lean の中だけ）。

#### C5. `exists_exponent_tsum` は分岐の場合の係数の形（λ/2、λ、2λ）を捨てている。分岐の補題は 2 の逆元と余分な仮定を引数に取る
- 型：F7、F2
- 場所：`FormalGroup/Exponent.lean:518` `exists_seriesToCp_eq_exponentSeries_of_ramified`、`:736` `exists_exponentSeries_tsum_of_ramified`、`:775` `exists_exponent_tsum`
- 何が起きているか：分岐の二補題は `{half : valRingCp p} (h_half : 2 * half = 1)` を引数に取り、結論は `l • (Y ^ 2 - half • X ^ 2)`、`(if (x.1 : ℕ) = 0 then if x.2 = 0 then l * half else l else 2 * l) • …`。前者はさらに `(hY_two : piPrimeInt d ∣ 1 - coeff 2 (Y ^ 2))` を取るが、これは `hY`（Y ≡ ∑ z^{q^j}）から出るはずの条件。主定理では係数は任意の `l : ℕ → ℕ → valRingCp p` になり、分岐については何も言わない（証明で `coef` に入れて終わり）。ファイル冒頭の「The coefficients of the terms are λ in the first case, and λ/2, λ or 2λ in the second」は主定理の主張には現れない。
- どう直せそうか：係数の形を `inductive`（惰性：定数 λ、分岐：三つの値）か、`exponentCoeff (kind) (λ) e j` という関数にして主定理に残す。`half` は `(2 : 𝒪)` が単数であることから定義の中で作る。
- 確かさ：コードを読んで確かめた（`exists_exponent_tsum` の証明も読んだ）。`hY_two` が `hY` から出るというのは式からの推測。

#### C6. 数え上げの定理が三つあり、名前が違いを表していない。κ に現れる高さに限った版は、その一般さを使われていない
- 型：F5、F6（前回 10 の補足）
- 場所：`Count.lean:589` `norm_jet_minorProd_le_of_isChargeExponent`、`:666` `norm_jet_minorProd_le_of_charges`、`:711` `norm_jet_minorProd_le_of_hasNormalForm`、`Vacuum/Divisibility.lean:250` `norm_schurJet_jetSeries_le_of_charges`
- 何が起きているか：
  - `_of_isChargeExponent`：結論は「γ_p B − v(π)·(e ≤ log_p B で切った deductionTerm の和) − 誤差」。`_of_charges`：結論は「predictedDivisibility(κ°) + γ_p(B − B°) − 誤差」。違いは「控除のままか、予測の式か」であって、チャージの仮定の違いではない。
  - `_of_charges` の仮定は `κ τ 1 ≠ 0 → κ (partner τ) h ≠ 0 → …` を足した弱い条件（証明で `w' := if κ τ h = 0 then 1 else w τ h b` と取り替える）。ところが唯一の外の使用者 `norm_schurJet_jetSeries_le_of_charges` は `IsChargeExponent` を仮定に取り、`fun e he τ h b _ _ ↦ h_charge e he τ h b` と二つの前提を捨てて渡す。もう一つの使用者は `∅`、`0` の場合。
  - `IsChargeExponent (partner : Φ → Φ)` は e を固定した写像、ほかは `pr : ℕ → Φ → Φ`。仮定は毎回 `∀ e ∈ partnerExponents P.d p, IsChargeExponent (P.partner s p e) …`。
- どう直せそうか：名前を `…_ge_gamma_sub_deduction`／`…_ge_predicted` のように結論で分ける。κ に限った条件が UpperBound で要るのでなければ `_of_charges` も `IsChargeExponent` を取る（要るなら述語に κ を入れる）。
- 確かさ：コードを読んで確かめた。UpperBound 側が κ に限った形を必要とするかは見ていない（`ValuationAtNonSplitPrimes` は `norm_schurJet_jetSeries_le_of_charges` を通るので、少なくともこの経路では使われない）。

#### C7. c_ϖ = ϖ^{p+1}/p と収束半径 p^{−1/(p−1)} が、「相手の決め方は任意」という一般の述語にじかに入っている
- 型：F1（前回 17 の補足）
- 場所：`Divisibility/NormalForm.lean:57`（`HasNormalForm` の定義）、`:135, 148, 279`（`‖a * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)`）、`:173, 206`；`FormalGroup/Exponent.lean:166, 218, 254, 281, 779`；`FormalGroup/ThetaProducts.lean:120`；`FormalGroup/FrobeniusCongruence.lean:89`；`Count.lean:590, 667, 712`
- 何が起きているか：`HasNormalForm S pr ϖ l F` は S、pr を一般にしているのに、尺度は `ϖ ^ (p + 1) / p` に固定。使う側が要るのは「‖c π‖ ≤ p^{−1/(p−1)}」だけ（`norm_coeff_expSubst_smul_le_one` は一般の `a`、`rescale_thetaProd_eq_mul_expSubst` は一般の `κ` で述べてある）。p+1 の由来（i₀ と q_p から：`norm_piPrime_mul_pow_leastFlatDegree_div` の「π_p ϖ^{i₀}/(q_p c_ϖ) が単数」）は Exponent の補題一つにしか現れない。p^{−1/(p−1)} は exp の収束半径で、`norm_piPrime_le_rpow`（‖π_p‖ ≤ p^{−1/(p−1)}）にも同じ数。
- どう直せそうか：`HasNormalForm` の尺度を引数 `a` にし、`expRadius p := p ^ (-(1/(p-1)))` と `cVarpi ϖ` に名前を付ける。「c_ϖ π_p がちょうど半径の上」（`norm_pow_succ_div_mul_piPrimeInt`）を「正規形の尺度の条件」として一か所で述べる。
- 確かさ：コードを読んで確かめた。

#### C8. 同じ三つの数に、文字が三組ある。`l`、`n'`、`N` も別の意味で重なる
- 型：F6（前回 11 の補足）
- 場所：`Divisibility/NullFrames.lean:131–133`（t、r、B）、`:240–242`（oneCols、neOneCols、neOneBoxes）、`Count.lean:36–40`（冒頭の説明は t、r、B）、`:404–412, 427–429`（a、a′、l）
- 何が起きているか：
  - 高さ 1 の列の数／ほかの列の数／その箱の数が、(t, r, B)、(oneCols, neOneCols, neOneBoxes)、(a, a′, l) と呼ばれる。Count の冒頭は t、r、B で説明し、同じファイルの定義は a、a′、l。
  - `l` は、箱の数 l_τ（`predictedDivisibility`）、係数 λ_{e j} の `l : ℕ → ℕ → valRingCp p`（同じ定理の暗黙の引数）、次数 `l`（`norm_jet_le_of_isHomogeneous`、`norm_jet_jetSeries_le_pow`）、Exponent の `l : valRingCp p`。
  - `B` は、低い列の箱の数（`deductionTerm`）、全部の箱の数（`let B : ℕ := boxes κ N`）、次数の上限（`norm_coeff_subst_le_one` の `{B : ℕ}`）。
  - `deductionTerm … (n' : ℕ) …` の `n'` は高さの上限（自然数）、Count では `n'` は行の添字の型で `N = card n'`。
  - `c` は、座標の型（NormalForm の `Φ × c`）、行の因子（`directionSubst c β`）、`CongruenceChoice` の値、スカラー（Vacuum/Divisibility の `c : ℂ`）、証明中の連鎖律の因子。
- どう直せそうか：三つの数は NullFrames に定義を一度置き（前回 11）、文字は (a, a′, l) か (t, r, B) の一方に。係数は `lam`、高さの上限は `N` に揃える。
- 確かさ：コードを読んで確かめた。

#### C9. 「列」「行」「高さ」が、図形と行列の両方に使われる
- 型：F6
- 場所：`Count.lean:119–126` `minorProd`、`NullFrames.lean:141–151` `CongruenceChoice`、`:196–198` `cost`、`:303–313` `congruenceModulus`
- 何が起きているか：`minorProd` の docstring は「columns j of height h of the diagram」と「the first h columns」（y_τ の列）を一文に置く。`CongruenceChoice` は「Congruences on all h entries of each **row** at the source」「imposed on the **rows of height h**」と書くが、この row は行列 g τ h の行（＝新しい方向）で、`cost` は「once for each of the κ h **columns**」（図形の列）で数える。Count の `fillingCharge` や `IsChargeExponent` の「row b」は n′ の元（図形の箱に入る行番号）。つまり「行」が、g の行（方向 k < h）と z_τ の行（b ∈ n′）の二つ。
- どう直せそうか：g の行は「方向」（direction）で統一し（`newDirection` という名前はすでにある）、「row」は n′ の元だけに使う。y の列は「direction k of y」。
- 確かさ：docstring と定義を読んで確かめた。

#### C10. π_p と「π_p を法とする合同」の書き方が、それぞれ三通り以上
- 型：F8、F6
- 場所：`FormalGroup/FrobeniusCongruence.lean`（全体）、`FormalGroup/Exponent.lean:425, 479, 496, 572, 588, 596`、`FormalGroup/ThetaProducts.lean:100, 144, 188, 223`、`Divisibility/NormalForm.lean:136, 260, 393`、`Count.lean:258`
- 何が起きているか：
  - π_p：`piPrime d p : ℂ`、`ιₚ (piPrime d p) : ℂ_[p]`、`piPrimeInt d : valRingCp p`、それに一般の `π` と `(hπ : π ∣ p)`。
  - 合同：`‖a - b‖ ≤ ‖ιₚ (piPrime d p)‖`、`piPrimeInt d ∣ a - b`、`C (piPrimeInt d) ∣ F - G`（級数）、`F.map (reducePiPrime d) = G.map (reducePiPrime d)`、`residue (valRingCp p) … = residue …`（こちらは極大イデアルを法）、`‖…‖ < 1`。橋渡しは `piPrimeInt_dvd_iff`、`reducePiPrime_eq_iff`、`map_reducePiPrime_eq_iff`。
  - 付値は docstring では「valuation at least」、主張では `‖·‖ ≤ p ^ (-(…) : ℝ)`。`v(π_p)` は `piPrimeValuation`（ℝ）、`‖piPrimeInt‖ = p ^ (-piPrimeValuation)`。
  - `deductionTerm`、`cost`、`predictedDivisibility` は ℕ の数を ℝ に写して割り算する。log は `p.log B`（ℕ）と `Real.logb p (max B 1)`（ℝ）。
- どう直せそうか：Derivatives の中では「𝒪 の中で `piPrimeInt d ∣`」に統一し、ノルムの形は入口（FrobeniusCongruence）だけにする。付値 `v : ℂ_[p] → ℝ` を使えば主張が docstring と同じ形になる。
- 確かさ：コードを読んで確かめた。

#### C11. 「e ∈ I についての和」の書き方が三通り。`deductionAt` は `if … else 0`
- 型：F7、F6
- 場所：`Divisibility/NormalForm.lean:48`（`∑' x : S × ℕ`、部分型）、`Count.lean:430, 441`（`∑' e : ℕ, if e ∈ … then … else 0`）、`Count.lean:553, 599`（`∑ e ≤ e₀ with e ∈ partnerExponents d p`）、`FormalGroup/Exponent.lean:704, 743, 780`（`{e : ℕ | Odd e} × ℕ`、`↥(Set.univ : Set ℕ) × ℕ`、`partnerExponents d p × ℕ`）
- 何が起きているか：同じ「I_p° の上の和」が、部分型の `tsum`、`if` つきの `tsum`、`Finset` の filter で書かれる。I_p°（0 を含みうる）と I_p（正のものだけ）の二つの集合があり、後者は `predictedDivisibility` と `hasSum_div_pow_positivePartnerExponents` のためだけに見える。`partnerExponents d p := {e | p = d ∨ chiK d p = -1 ∧ Odd e}` は分裂のとき空。
- どう直せそうか：C1 の定義にすれば I_p は補題の中だけになる。和は `∑' e : I` に揃える。
- 確かさ：コードを読んで確かめた。I_p の使い道は Derivatives の中を見た範囲での判断。

#### C12. 整な持ち上げと「それが持ち上げである」という等式を、仮定で渡している
- 型：その他（名前のない仮定のくり返し。前回 16 の続き）、F7
- 場所：`FormalGroup/Resolution.lean:124` `IsResolution.sum_smul_linearSeries`（`hν`、`hμ`）、`FormalGroup/ThetaProducts.lean:218` `dvd_pow_sub_sum_partner`（`hμ`、`hν`）、`:248` `piPrimeInt_dvd_sum_linearSeries_sub_coupling`（`hμ`）、`:383` `rescale_mem_range_of_mem_multiSeriesRing`（`fun i x ↦ (μ i x : ℂ_[p])`）
- 何が起きているか：`{μ : J → P.Φ s × n → valRingCp p} (hμ : ∀ j x, (μ j x : ℂ_[p]) = daggerForms u j x)` のように、𝒪 の元 μ と「μ は daggerForms の整な版」という等式の組が仮定に並ぶ。使う側（`exists_hasNormalForm` の証明）は `let μ j x := ⟨daggerForms u j x, P.norm_daggerForms_le_one s hu j x⟩` と局所的に作り、`fun _ _ ↦ rfl` を渡す。
- どう直せそうか：`daggerFormsInt (hu : ∀ j i, IsIntegralAbove p (u j i)) : J → Φ × n → valRingCp p` を定義して、主張をそれで述べる。
- 確かさ：コードを読んで確かめた。

#### C13. `coveringCongruenceChoice` は定義なのに docstring が存在定理の文。`_spec` の docstring は中身を言わない
- 型：F7、docstring（前回 11 の補足）
- 場所：`Divisibility/NullFrames.lean:230–248` `coveringCongruenceChoice`、`:250–255` `coveringCongruenceChoice_spec`
- 何が起きているか：定義の docstring が「For a place σ, a partner σ′ and an exponent e there is a choice of congruences … Its cost … equals deductionTerm. Each pair of heights … that is not exempt is covered」と定理の文になっていて、末尾に「Rewritten from `exists_congruenceChoice_cost_eq_and_covers` to give the value explicitly」。`_spec` の docstring は「Specification of the expression from `exists_congruenceChoice_cost_eq_and_covers`」だけ。定義の中身（四つの `decide`）がどういう戦略か（筋のまとめに書いた三つの項との対応）は、どこにも書かれていない。`Covers` は NullFrames の中でしか使われない。
- どう直せそうか：定理の文は `_spec` に移し、定義には「高さ 1 の列は source の成分か partner の組の安い方、…」という選び方を書く。`deductionTerm` を `cost (coveringCongruenceChoice …)` で定義して、min の式を補題にする手もある（C1 と同じ向き）。
- 確かさ：コードを読んで確かめた。三つの項との対応は定義の式を読んだ私の読み（`_spec` の証明は読んでいない）。

#### C14. ファイル・フォルダの名前と中身のずれ、依存の向き
- 型：F6、その他
- 場所と中身：
  - `Divisibility/NullFrames.lean`：題は「The change of directions」。null frame という語は本文に一度も出ない。
  - `Divisibility/NormalForm.lean:300–431`：`partnerPowerSum` と Ξ の導関数。冒頭に「They are not needed for the divisibility bound, only for its sharpness」とある。
  - `FormalGroup/ThetaProducts.lean`：題は「The normal form of theta products at non-split primes」。`Parameters.partner`（相手の素点の定義、:111）と `exists_hasNormalForm` がここにあり、`Divisibility/NormalForm` と `Vacuum/TightFrames` を import する。FormalGroup が Divisibility と Vacuum に依存している。
  - `FormalGroup/Resolution.lean`：`IsResolution`、`IsIntegralAbove`、`thetaProd`、`Space.jetSeries_mul_eq_rescale`。形式群の話ではない。
  - `FormalGroup/FrobeniusCongruence.lean` の後半（x の z^{p−1} の係数）は Sharpness 用で、冒頭に「Independently of this congruence」とある。
  - `Vacuum/Divisibility.lean` と `Divisibility/` フォルダが同じ語。前者は「標準データへの適用」で、`norm_jet_jetSeries_le_one`／`_le_pow`（全素数での整性、③ とは別の評価）も入っている。
  - `Count.lean:725–829`：「From entries of the Schur matrix to products of minors」は数え上げと独立。
  - `NullFrames.lean:3` は `Lib.Cohomology.Etale.Basic` を import する（中身は 𝒪 上の行列の消去）。
- どう直せそうか：「一つの曲線（Frobenius 合同、指数）」「相手の素点と結合 Γ_e、正規形」「方向の取り替えと控除」「数え上げ」「標準データへの適用」に分け、Sharpness 専用の補題は Sharpness へ。`partner` は `coupling` の近くへ。
- 確かさ：題・冒頭の説明・import 行は読んで確かめた。`Etale.Basic` の import が要るかどうかは確かめていない。

#### C15. `Vacuum/Divisibility.lean` の節の説明と補題の尺度が合っていない。尺度の `P.d` がじか書き
- 型：docstring の食い違い、F1
- 場所：`Vacuum/Divisibility.lean:39–41`（節の説明）、`:61–66` `norm_jet_jetSeries_le_one`、`:104–109` `norm_jet_jetSeries_le_pow`
- 何が起きているか：節の説明は「The theta function of standard data of level δ, taken at `conj δ * (areaScale / cmPeriod) * z`, is a power of the product …」。補題の主張は `V.jetSeries (star (δ : ℂ) * P.d * P.jetScale s) f`（`jetScale = periodFactor * areaScale / cmPeriod`）で、因子 `P.d` と `periodFactor` が説明にない。`_le_pow` は `‖ιₚ (c / (star (δ : ℂ) * P.d))‖ ^ l`。`P.d` がなぜ要るか（√−d の差積か、双対格子か）は主張からも docstring からも読めない。
- どう直せそうか：「レベル δ の標準データの整性の尺度」`standardDataScale δ := conj δ * d` に名前を付け、節の説明をそれに合わせる。
- 確かさ：文面の食い違いはコードを読んで確かめた。節の説明が別の（証明の中の）事実を指している可能性はあり、どちらが意図かは分からない。

#### C16. `y`、`g`、`κ` の添字が「全部の自然数」で、使う範囲は主張の外で決まる
- 型：F4、F7
- 場所：`Count.lean:123` `minorProd (i' : WeylIndex n' κ) (y : Φ → n → ℕ → R)`、`:776` `minorProd_eq_sum (y : (Σ _ : Φ, n) × ℕ → R)`、`NullFrames.lean:378` `newDirection (g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) R)`、`:129` `deductionTerm (κ : Φ → ℕ → ℕ) (n' : ℕ)`、`Count.lean:316` `IsChargeExponent (w : Φ → ℕ → n' → ℕ)`
- 何が起きているか：y_τ は「n 行、列は ℕ 全部」の行列で、高さ h の列では最初の h 列を使う。同じ y が `Φ → n → ℕ → R` と `(Σ _ : Φ, n) × ℕ → R` の二つの形で現れる。κ は `Φ → ℕ → ℕ` で、「高さ < N だけ数える」は各定義の `range N`／`Fin (card n')` に入っている。高さ N（= card n′）ちょうどの列は `boxes κ N`、`minorProd` から外れる（`minorProd_eq_sum` の `detPow`／`schurDetExp` が引き受ける）ことは、主定理の docstring の「columns of height below N」からしか分からない。`κ τ 0` は `lowColumnCount` に数えられる（前回の指摘）。チャージ w は使わない高さにも値を持ち、`_of_charges` の証明はそれを 1 に取り替える。
- どう直せそうか：y_τ を `Matrix n (Fin N) R`、κ を `Φ → Fin N → ℕ`（または「低い列だけの図形」という型）にする。高さ N の列の扱いを `minorProd` の docstring に書く。
- 確かさ：型はコードを読んで確かめた。高さ N の列が `detPow` に行くというのは `minorProd_eq_sum` の docstring からの読み。

#### C17. 非分裂の場合分けが、補題ごとに違う仮定の形で渡される
- 型：F3（前回 14 の補足）
- 場所：`FormalGroup/Exponent.lean:56, 131, 492, 519, 610, 624, 641, 698, 737`、`FormalGroup/FrobeniusCongruence.lean:57–131`、`Lib/CM/FormalGroup/PrimeNotation.lean:55, 60, 92, 181`
- 何が起きているか：仮定の形が `(hp : chiK d p ≠ 1)`、`(h_inert : chiK d p = -1)`、`(hd : p = d)`、`(hq : primeNorm d p = p ^ 2)`／`(hq : primeNorm d p = p)` の四通り。定義の側も、`piPrime`・`piPrimeValuation`・`leastFlatDegree`・`predictedDivisibility` は `if p = d`、`primeNormExponent` は `if chiK d p = -1`、`partnerExponents` は `p = d ∨ chiK d p = -1 ∧ Odd e` と、判定の軸が二つある。`leastFlatDegree d p := if p = d then 2 else p + 1` は分裂の p にも値（p+1）を返すが、docstring は「at a non-split prime」。
- どう直せそうか：前回 14 の `NonsplitKind`。筋のまとめの表（π_p、v(π_p)、q_p、ρ_p、i₀、I_p°、γ_p）をその型の関数として一か所に置く。
- 確かさ：コードを読んで確かめた。

#### C18. Frobenius 合同が五つの形で順に述べ直される
- 型：F5、F2
- 場所：`FormalGroup/FrobeniusCongruence.lean:228` `exists_rescale_theta_eq_pow_mul_one_add_smul`（θ）、`:261` `exists_negLogTheta_frobenius_congruence`（g）、`FormalGroup/Exponent.lean:352` `exists_smul_negLogThetaPart_sub_rescale_eq`（g^♭、T の冪で）、`:386` `exists_smul_rescale_negLogThetaPart_sub_rescale_eq`（g^♭(ϖz)、Y の冪で）、`:421` `exists_functional_equation_exponentSeries`（Ξ₁ の係数ごと）
- 何が起きているか：どれも「q_p·f(z) − f(π_p z) ∈ π_p·(整)」の形で、f と右辺の書き方が段ごとに変わり、そのたびに `∃ H`、`∃ l H`、`∃ l R`、`∃ l` が新しく出る。docstring は毎回 π_p、q_p、i₀、ρ_p の値の表（「√-d, p, 2, 1/(2p−2) if p = d, and p, p², p+1, 1/(p²−1) if p is inert」）をくり返す（Exponent で 5 回）。同じ組の `norm_pow_sub_conj_partner_le`（𝓞 E の元、τ(α)^{p^e} ≡ conj τ′(α)）と `norm_conj_pow_sub_partner_le`（p の上で整な元、conj τ(y)^{p^e} ≡ τ′(y)）も鏡像。
- どう直せそうか：演算子 `frobDefect f := q_p • f − rescale π_p f` に名前を付け、「frobDefect g ∈ π_p 𝒪[[T]]」を一度述べて、あとは「rescale ϖ と可換」「congruencePart と可換」の補題で運ぶ。値の表は C17 の表を指す。
- 確かさ：主張はコードを読んで確かめた。演算子で運べるかは証明を読んでいないので推測。

#### C19. 数 2 と「n > 2」がじか書き
- 型：F1
- 場所：`FormalGroup/Exponent.lean:189` `norm_piPrime_pow_div_le (hn : 2 < n)`、`:478` `norm_coeff_exponentSeries_sub_le (hn : n < leastFlatDegree d p ∨ 2 < n)`、`:521`（`coeff 2 (Y ^ 2)`、`half • X ^ 2`）、`FormalGroup/FrobeniusCongruence.lean:151`（`2 * R.natDegree < primeNorm d p`）
- 数の出どころ：q_p = ±π_p²（`norm_primeNorm`、`piPrime_sq_of_ramified`）なので、π_p^n/q_p が π_p で割れるのは n > 2。分岐で n = 2 = i₀ だけ因子 1 − π²/q = 2 が残り、それが λ/2 と `half` を生む。惰性では i₀ = p+1 > 2 なので例外が出ない。`2 * R.natDegree < q_p` は「θ(π z)/θ(z)^q は x の多項式で、x は z の 2 次」から。
- どう直せそうか：`hn` を `(hn : ‖ιₚ (piPrime d p) ^ n / primeNorm d p‖ ≤ ‖ιₚ (piPrime d p)‖)` の形の仮定にするか、「例外の次数は 2 だけ」という補題を一つ立てて docstring に上の理由を書く。
- 確かさ：主張はコードを読んで確かめた。理由は docstring（「the number π_p^n/q_p is p^{n−2} if p is inert, and −π_p^{n−2} if p = d」）による。

#### C20. 「チャージ」と「印」の語
- 型：F6（前回 10 の補足）
- 場所：`Count.lean:316` `IsChargeExponent`、`:322` `fillingCharge`、`:25–27`（冒頭）、`:683`
- 何が起きているか：チャージは p^w、`w` は指数。`fillingCharge` は指数の和（チャージの積の付値）。`IsChargeExponent` は「w がチャージの指数である」ではなく「免除の組を w が覆う」という条件。冒頭の「with all charges equal to one」は w = 0 のこと、証明中の `if κ τ h = 0 then 1 else w τ h b` の 1 は指数 1（チャージ p）。印の付いた素点の集合は `ev`、`marked`、`erasedPlaces`（前回の指摘）、`IsExemptPair` の「exempt」は「合同を免除」。
- どう直せそうか：`CoversExemptPairs partner marked w`、`chargeValuation w i'` のような名前に。
- 確かさ：コードを読んで確かめた。

#### C21. 細かい点（docstring、仮定）
- 型：その他
- 中身：
  - `NullFrames.lean:42–45` `exists_det_dvd_and_dvd_mulVec` の docstring の末尾「Rewritten using division in the ambient field, including the case where the pivot is zero」は証明の経過。`Exponent.lean:66–69` `congruencePart_eq_smul_X_pow_add` の「Rewritten using the initial coefficient and shifted tail」、`:321–325` も同じ。
  - `Exponent.lean:58, 180, 220, 263, 298, 572, 588, 663`、`NormalForm.lean:175, 186`、`NullFrames.lean:180, 216, 222`、`Count.lean:139, 326, 443, 482` は docstring なしの補題。
  - `Resolution.lean:136–141` `thetaProd` の docstring は「stable under the ring of integers of ℚ(√-d) if d ≠ 0」。`CMLattice d` の d が 0 でもよいという作りが、ここで初めて顔を出す。
  - `ThetaProducts.lean:106–110` `partner` の docstring は「the identity if this class is not a unit」。p | q₁ のとき `placeOfInt s (-p ^ e)` は単位元で、partner τ = τ になる。非分裂の p は q₁ と素（`Vacuum/Divisibility.lean:126` の節の説明）なので使う範囲では起きないが、定義からは読めない。
  - `Count.lean:419–425` `predictedDivisibility` の docstring と `Vacuum/Divisibility.lean:213–218`、`Count.lean:706–710` に、同じ式の説明が三度（記号は `₊` と `⁺` が混じる）。
  - `Count.lean:731` `exists_norm_le_norm_sum_mul_eval` は剰余体上の一次独立から整な点を取る一般の補題で、Lib 向き。
- 確かさ：読んで確かめた。

### 2.3 Derivatives：Sharpness（D1〜D19、重要と思う順）

#### D1. 12 と 6 が数のまま型・主張に入っている。6 のうち 1 個は詰め物、12 は 6 + 6 で、OneLift の型にまで伝わる（前回 #9 の訂正と補足）
- 型：F1
- 場所：`Derivatives/Sharpness/LeastValuation.lean:509`（`∃ δ : Fin 6 → ℤ_[p]`）、`:530, 571`（`LeastValLE μ m 6 …`）、`Derivatives/Sharpness/Couplings.lean:513, 548, 623`、`Derivatives/Sharpness/Cases.lean:224, 530, 548, 598, 624, 683`、`Derivatives/Sharpness/BoundAttained.lean:135–155`（`twelveSpace`、`twelveTaylor`、`indicatorDatum`）、`:173, 228, 292, 336, 385`（`Fin 12`、`D.M ^ (D.f * 12)`、`vacuumScale ^ 12`）、`OneLift/HeckeValues/TwistedValueHeights.lean:320–566`（`Matrix (Fin 12) Unit …`、`Fin 12 ⊕ Fin 4 ⊕ Fin 4`、`Fin (2 * p.z - 20)`）
- 何が起きているか：
  - 6 の出どころ（証明 LeastValuation:514–516 で確かめた）：`-- the squares of 1, four numbers with square sum -1, and 0 add up to zero`、`let δ : Fin 6 → ℤ_[p] := ![1, a 0, a 1, a 2, a 3, 0]`。前回の報告は「δ₀ = 1 と、二乗の和が 0 になる 5 個」と推測しましたが、正しくは **1 ＋（二乗和 −1 の 4 個）＋ 0**。最後の 0 は Θ(0) = 1 を掛けるだけなので、数学としては 5 個で足ります。
  - 12 = 6 + 6 は `LeastValLE.add`（n + n′）を一度使うこと（筋のまとめの表）。`LeastValLE` 自体は n を引数に持ち、規則も一般の n で述べてあるのに、使う定理はすべて 6 と 12 に固定です。
  - 12 は `twelveSpace`（型）、`M^(12 f)`（`card (Φ × Fin 12 × Unit)`）、`vacuumScale^12`、`exp(12·C q₁²)` に形を変えて現れ、OneLift では階数 `2z − 20`（20 = 12 + 4 + 4 と読める。OneLift は担当外で、型の行を grep で見ただけ）にまで伝わります。
- どう直せそうか：`unitCopies : ℕ`（Θ を単数にするのに要る写しの数。5 でも 6 でもよい）に名前を付け、「`∃ δ : Fin n → ℤ_[p], δ 0 = 1 ∧ ∑ δ c ^ 2 = 0`」を仮定にした一般の n の版を述べる。`sharpCopies := 2 * unitCopies` として `twelveSpace` を `copySpace D sharpCopies` にする。
- 確かさ：6 の内訳と 12 = 6 + 6 は証明を読んで確かめた。OneLift の 20 = 12 + 4 + 4 は型の行からの推測。

#### D2. 主定理 ④ の t は式で決まっているのに `∃`。上界 `exp(f m b / k)` と `B_τ ^ 2` の出どころは証明の中
- 型：F2、F1
- 場所：`Derivatives/Sharpness/BoundAttained.lean:385`（主定理）、`:336` `norm_map_mul_intVacuum_le`、`:403`（`let intFactor : ℕ := D.M ^ (D.f * 12) * ∏ τ, D.lossProduct (l τ) ^ 2`）
- 何が起きているか：
  - `∃ t : ℂ, t ≠ 0 ∧ (∀ σ, ‖σ t‖ ≤ exp (D.f * D.m / D.k * D.b)) ∧ …`。証明では t = `intFactor * c₀`、c₀ = `intVacuum D.twelveSpace (finVec y)`（y は `exists_intVacuum_ne_zero` で取った点）。t は l に依ります（B_τ = `lossProduct (l τ)`）が、p には依りません。「p によらない一つの t」が要点なのに、主張からは t の中身（M の冪 × 損の積の二乗 × 真空の値）が読めません。
  - `B_τ ^ 2` の 2 は `leastValLE_twelve` の `2 * ∑ v(B_τ)` の 2 で、惰性・p > k の場合（`padicValNat_factorial_sub_min_le` の `2 * padicValNat p (lossProduct …)`）から来ます。p ≤ k の場合は 1、分解の場合は 0 で足り、`leastValLE_twelve` が `.mono (by linarith)` で 2 に揃えています。
  - `exp(f m b / k)`：`12 * D.f * log D.M + 2 * D.f * D.lossFactorCount * log lossBase + 12 * (P.constantBound * D.q₁ ^ 2) ≤ D.f * D.m / D.k * D.b`（:367–370、`le_of_hasLogBound`）。主な項は真ん中の `2 f n♯ log(2b + n♯)`、n♯ = ⌈6b/k⌉ で、「f·(b/k)·log b ≪ f·m·b/k」という比較です（m ≥ √x と log b の比較、と読めますが、自動の比較なので内訳は見えません）。
  - 使う側（TwistedValueHeights:797–800）は `exp(f m b / k) * exp(x^34) * exp(x^34)^2 = exp(f m b / k + 3 x^34)` と、さらに数を積みます。
- どう直せそうか：`sharpnessDenominator D l y := M^(copies·f) · ∏ B_τ² · intVacuum …` を定義し、「非零」「共役の上界」「各 p での不等式」を三つの定理にする。上界は「`log t ≤ copies·f·log M + 2 f n♯ log(2b+n♯) + copies·C q₁²`」の形で一度述べ、`≤ f m b / k` への丸めを別の一行にする。
- 確かさ：証明を読んで確かめた。

#### D3. `x ^ 42`：同じ数についての不等式が四つ、別々の場所で `le_of_hasLogBound` から出る（前回 #8 の補足）
- 型：F1
- 場所：`Reduction/Data/LevelAndTwists.lean:78`（`D.x ^ 42 ≤ D.b`）、`:94`（`(4 * D.m + 1) * D.halfGap ≤ D.x ^ 42`）、`:104`（`D.x ^ 42 ≤ D.weight σ * D.x⁻¹`）、`Derivatives/Sharpness/NearPairs.lean:261` `x_pow_le_lossFactorCount`（`D.x ^ 42 ≤ ⌈6 * D.b / D.k⌉₊`）、`:455`（`3 * (D.logB + 2) + D.x ^ 42 + 1 + … ≤ v(B)`）、`Derivatives/Sharpness/Cases.lean:304` `IsNearWeights`、`Derivatives/Sharpness/BoundAttained.lean:337, 386`、`OneLift/HeckeValues/AlgebraicPartSize.lean:481`
- 何が起きているか：x^42 は「重みのずれの上限」で、**下から**は `(4m+1)·halfGap ≤ x^42`（ずらした重み `shiftedWeight i`、i ≤ 4m が全部入る。前回は推測だった出どころを :94 で確かめた）、**上から**は `x^42 ≤ b`、`x^42 ≤ κ/x`、`x^42 ≤ n♯` の三つ。Sharpness が実際に使うのは「l ≤ 2b」（`le_two_mul_b`）と「l − κ ≤ n♯」（`x_pow_le_lossFactorCount`。⌊(l − n♯)/p^e⌋ ≤ ⌊κ/p^e⌋ にするため、と読める）の二つです。42 という数そのものは、どの主張でも「ある冪」であればよい使われ方です。
- どう直せそうか：`D.weightSlack`（= x^42）を定義し、四つの不等式を `weightSlack` の補題として一か所に並べる。Sharpness の定理は「`∀ τ, κ τ ≤ l τ ≤ κ τ + s`、`s ≤ n♯`、`κ + s ≤ 2b`」を仮定にした形で述べられます（42 が消える）。
- 確かさ：不等式の場所はコードを読んで確かめた。「l − κ ≤ n♯ が要る理由」は補題の並びからの推測（`gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add` の証明は読んでいない）。

#### D4. `LeastValLE`：「最小の付値」は定義されず、`∃` の述語。OneCurve の同じ種類の量は `sSup` で定義されている。主張は項を移した形
- 型：F4、F7、F5
- 場所：`Derivatives/Sharpness/LeastValuation.lean:263` `LeastValLE`、`Derivatives/Sharpness/OneCurve.lean:164` `maxDerivNorm`、`Derivatives/Sharpness/Cases.lean:683`
- 何が起きているか：
  - docstring はどこでも `val_n(ν) ≤ r`、`val₆`、`val₁₂` と書きますが、`val_n(ν)` という実数は無く、あるのは述語 `LeastValLE C μ m n ν r`（引数 6：曲線、形式、重複度、写しの数、次数、上界。中身は H と α の `∃`）。
  - 一変数の同じ種類の量は `maxDerivNorm n := sSup (…)`（ノルムの上限）と**量として**定義されていて、二つのファイルで流儀が違います。
  - 主定理の形：docstring は `v(l!) + val₁₂(l) ≤ S_p + 2 ∑ v(B_τ)`、主張は `LeastValLE … 12 l (D.localPrimeSumTotal p + 2 * ∑ … - ∑ x, (padicValNat p (l x)! : ℝ))`。v(l!) が右辺に移り、r は 3〜4 行の式になります（`leastValLE_six_of_isCouplingFamily` では 4 行）。
  - `LeastValLE` は Sharpness の外では使われません（grep）。
- どう直せそうか：`leastVal C μ m n ν : EReal`（または `WithTop ℝ`）を「係数の付値の下限」として定義し、`leastVal … ≤ r` と書く。あるいは `maxCoeffNorm`（ノルムの上限）にして OneCurve と揃える。v(l!) を左に置けるよう「l! を掛けた係数」（微分）で述べる手もあります（OneCurve は `n ! * coeff n g` で述べている）。
- 確かさ：コードを読んで確かめた。

#### D5. 六つの δ が三か所で別々に `∃` され、結論のうち二つは全ての δ で成り立つ。docstring は存在しない名前と自分自身を指す
- 型：F2、F5、docstring（前回 #22 の補足）
- 場所：`Derivatives/Sharpness/LeastValuation.lean:472` `scaledThetaProdInverse`、`:478`、`:483`、`:509` `exists_scaledThetaProd_mem_mul_eq_one`、`Derivatives/Sharpness/Couplings.lean:513` `exists_prod_rescale_rescale_thetaProd_eq`
- 何が起きているか：
  - `exists_scaledThetaProd_mem_mul_eq_one : ∃ δ : Fin 6 → ℤ_[p], δ 0 = 1 ∧ scaledThetaProd μ m δ ∈ multiSeriesRing μ ∧ scaledThetaProdInverse μ m δ ∈ multiSeriesRing μ ∧ constantCoeff (scaledThetaProd μ m δ) = 1`。四つ目は全ての δ で成り立ち（`constantCoeff_scaledThetaProd`）、二つ目と三つ目は「∑δ² = 0」から出ます（`scaledThetaProd_mem`、`scaledThetaProdInverse_mem`）。使う側（:537）は `obtain ⟨δ, hδ₀, -, hV, -⟩` と二つを捨てます。数学の中身は「δ₀ = 1 で ∑δ² = 0 の δ がある」だけです。
  - Couplings:513 は同じ δ を `Fin 6 → ℂ_[p]` として、U と一緒にもう一度 `∃` します。δ は p だけで決まる（μ、m、ϖ によらない）のに、主張ではそれが見えません。
  - docstring：`scaledThetaProdInverse`、`scaledThetaProd_mul_inverse`、`scaledThetaProdInverse_mem` は `exists_scaledThetaProd_mul_eq_one` を指しますが、その名前の宣言はありません（今は `…_mem_mul_eq_one`）。`exists_scaledThetaProd_mem_mul_eq_one` の docstring は「Rewritten in `exists_scaledThetaProd_mem_mul_eq_one` to specify the inverse」と自分を指します。
- どう直せそうか：`lemma exists_scales_sum_sq_eq_zero : ∃ δ : Fin n → ℤ_[p], δ 0 = 1 ∧ ∑ c, δ c ^ 2 = 0`（n = 5 か 6）を一つ置き（または選んで `unitScales p` と定義）、あとは `∑δ² = 0` を仮定にした既存の補題をじかに使う。
- 確かさ：コードを読んで確かめた。

#### D6. Legendre の誤差と損の勘定が、数のまま主張に並ぶ（`3 f (log b + 2)`、`⌈6 b / k⌉`、`2 b / (k p)`、`l₀ · a / x₁`）
- 型：F1
- 場所：`Derivatives/Sharpness/NearPairs.lean:234` `lossFactorCount := ⌈6 * D.b / D.k⌉₊`、`:267`（`n / (p - 1) - (D.logB + 2)`）、`:287`（`+ 3 * (D.logB + 2)`）、`:370`（`2 * D.b / p ^ n / 2 / 2 ^ e`）、`:387`（`≤ 2 * D.b / (D.k * p)`）、`:425`（`c + 1 + l₀ D.towerExp * (D.a / D.x₁) + 2 * D.b / (D.k * p)`）、`:453`（`3 * (D.logB + 2) + D.x ^ 42 + 1 + l₀ D.towerExp * (D.a / D.x₁) + 2 * D.b / (D.k * p) ≤ v(B)`）、`Derivatives/Sharpness/Cases.lean:381, 407`（`3 * D.f * (D.logB + 2)`）
- 数の出どころ（主張と docstring から読める分）：
  - `log b + 2`：n ≤ 2b での Legendre の公式の誤差（`padicValNat_factorial_mem_Icc_of_le`）。`3 (log b + 2)` の 3 は、次数を ν′ + ν″ + η の**三つ**に分けること（多項係数の付値）。`3 f (…)` は f 個の素点の和。
  - `2 b / (k p)`：e ≥ l₀/2 の項の幾何級数（`tsum_partnerMinTerm_add_le`。p^{l₀/2} ≥ k を使うと読める）。`2 * D.b / p ^ n / 2 / 2 ^ e` という式の形（2 を掛けて 2 で割る）は、和が `2b/p^n` になる幾何級数の一般項、という証明の都合です。
  - `l₀ · a / x₁`：e < l₀/2 で近い組でない項は、どちらかが b の素点でないので a/x₁ 以下（`partnerMinTerm_le_of_not_isNearPair`）。それが l₀ 個以下。
  - `⌈6 b / k⌉` の 6：`error_le_padicValNat_lossProduct` の docstring は「the errors at one place add up to at most `3 b / (k p) ≤ n♯ / p - 1 ≤ v(B)`」。3b/(kp) ≤ n♯/p − 1 にするには n♯ ≥ 3b/k + p で、p ≤ k ≤ … から 6b/k で足りる、と読めます（推測）。p > k の側では `⌊(l − n♯)/p⌋ ≤ n♯`（`div_le_lossFactorCount`。l ≤ 2b、p > k から 2b/k ≤ n♯）に使います。
  - **「6」は三つの別の数**です：写しの数 6、n♯ = ⌈6b/k⌉、枠の重複度 6fb = 3·f·2b（分担 B の B7）。
- どう直せそうか：`partnerMinSum_le` はすでに「近い組の項が c + 1 以下なら R_τ ≤ c + 1 + (二つの誤差)」という「仮定→結論」の形です。同じように、三つの誤差に名前（`legendreError D := log b + 2`、`farTermBound`、`tailBound`）を付け、「誤差の和 ≤ v(B)」は n♯ についての一つの条件として述べる。
- 確かさ：数の場所はコードを読んで確かめた。6 の内訳は推測。

#### D7. 三つの場合の定理：名前・仮定・損がそろっていない。場合分けが主張から読めない
- 型：F3、F5、F6
- 場所：`Derivatives/Sharpness/Cases.lean:530` `leastValLE_twelve_of_split`、`:548` `leastValLE_twelve_of_lt`、`:624` `leastValLE_twelve_localPrimeSumTotal_of_le`、`:683` `leastValLE_twelve`
- 何が起きているか：
  - 名前：`_of_split`（分解）、`_of_lt`（D.k < p。惰性でもある）、`_localPrimeSumTotal_of_le`（p ≤ D.k。非分裂でもある）。三つ目だけ `localPrimeSumTotal` が入ります。
  - 仮定：分解は `h_unit` だけ（枠でなくてよい、`IsNearWeights` も不要）。p > k は `hw`（枠）と `hl` だけ（`h_unit` 不要）。p ≤ k は三つとも。まとめの定理は三つとも取ります。
  - 損：0、`2 * ∑ v(B)`、`∑ v(B)`。
  - 場合分けの根拠（「p > k の非分裂は惰性」＝ d ≤ k、「非分裂なら p ≥ 13」）は証明の中の `nat_le_of_hasLogBound`、`thirteen_le_of_chiK_ne_one` で、節の説明（:285–291）に一行あるだけです。
  - `leastValLE_twelve_localPrimeSumTotal_of_le` の証明の中では、近い指数を `let e τ := if h : (candidates τ).Nonempty then (candidates τ).min' h else 0`（「最小の添字、無ければ 0」）と作り、`j τ := if τ ∈ Φ₀ then … else 0` と作ります。手前の補題 `gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add` は、それを受けるために `(h_exponent : ∀ τ e', D.IsNearPair p τ e' → e' = e τ) (h_floor : ∀ τ e', D.IsNearPair p τ e' → j τ = l (τ, ()) / p ^ e')` という「関数 e、j が近い組と合っている」形の仮定を取ります。
- どう直せそうか：素数の種類（分解／惰性で大／非分裂で小）を `inductive` か三つの述語にして、節の頭に「尽くされる」補題を置く。近い指数は `D.nearExponent p τ : Option ℕ`（一意性は `exponent_unique`）にして、j を `nearCount l τ` のような定義にする。損は三つとも `∑ v(B)` の定数倍として同じ形に書く。
- 確かさ：コードを読んで確かめた（証明も読んだ）。

#### D8. Couplings の「存在を消す」定義 5 個と `_spec`（`let` 始まりの結論）
- 型：F7
- 場所：`Derivatives/Sharpness/Couplings.lean:110` `constantUnit`、`:119` `logDerivative`、`:143` `integralDerivStep`、`:171` `iteratedDeriv`、`:356` `copyDeriv`、`:126, 152, 179, 366` の `_spec`
- 何が起きているか（結論を書きます）：
  - `iteratedDeriv_spec`：`let g := iteratedDeriv hκ t A B L; g.map (residue _) = (L.map fun i ↦ (A i).map (residue _)).prod ∧ ∀ f : MvPolynomial Y ℂ_[p], jet ℂ_[p] (f * (L.map fun i ↦ .X (t i)).prod) G = κ ^ L.length * jet ℂ_[p] f (seriesToCp g * G)`。
  - `copyDeriv_spec`：`let g := copyDeriv hκ hW Ξ t L; (killCompl (sectL X 0) g).map (residue _) = ∏ i ∈ L.toFinset, (pderiv (t i) Ξ).map (residue _) ∧ ∀ f, jet ℂ_[p] (f * ∏ i ∈ L.toFinset, .X (t i, 1)) G = κ ^ L.toFinset.card * jet ℂ_[p] f (seriesToCp g * G)`。
  - 定義は証明 `hκ : 1 < ‖κ‖`、`hW : IsUnit W` を引数に取ります（κ⁻¹ や W⁻¹ を整数環の元にするため）。`iteratedDeriv` は**リスト** L についての `foldr` で、`copyDeriv_spec` は `L : List ι`、`hL : L.Nodup` を取って結論では `L.toFinset` に直します。docstring は「`(∏_(i ∈ T) ∂_(t i)) G = κ ^ #T g G`」と有限集合 T で書いてあり、リストは微分の順序を決めるためだけの道具です。
  - docstring は「Rewritten from `exists_pderiv_mul_expSubst`」「Rewritten from `exists_jet_mul_prod_X`」「Rewritten from `exists_jet_prod_copySubst_couplingSubst`」「Extracted from the product rule」。
- どう直せそうか：数学の主張は「∃ g 整, g ≡ ∏ A_i (mod 𝔪) ∧ ∂^T G = κ^{#T} g G」の一つ。定義を残すなら、多重指数（`Finsupp`）についての帰納で述べ、リストをやめる。5 個とも Couplings の中だけの道具なので `private` にできます（使用箇所の網羅は grep していません）。
- 確かさ：定義と主張はコードを読んで確かめた。

#### D9. 仮定の束（惰性の正規形）が 2 定理で 7 行ずつ、docstring が 15 行ずつくり返される
- 型：その他（名前のない仮定の束）、F5
- 場所：`Derivatives/Sharpness/Couplings.lean:548` `leastValLE_partnerDegree_of_isCouplingFamily`、`:623` `leastValLE_six_of_isCouplingFamily`、`:397` `norm_coeff_pairExponent`、`Derivatives/Sharpness/Cases.lean:249` `exists_hasNormalForm_resolutionForms`
- 何が起きているか：`(h_inert : chiK d p = -1) (hp : 2 < p) (hμ : ∀ i x, ‖μ i x‖ ≤ 1) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p)) (hl : ∀ a, Odd a → IsUnit (l a 0)) (hΘ : HasNormalForm (partnerExponents d p) pr ϖ l (C.thetaProd μ m)) (he : IsCouplingFamily pr Φ₀ e)` が二度。作る側 `exists_hasNormalForm_resolutionForms` は `∃ ϖ lam, ‖ϖ‖ = … ∧ (∀ e, Odd e → IsUnit (lam e 0)) ∧ HasNormalForm …` と同じ三つ組を `∃` で出し、Cases の中で二度 `obtain` されます（:564、:613）。一つ目の定理（ρ_p で書いた中間の形）は二つ目（γ_p の形）の証明のためだけに見えます。
- どう直せそうか：分担 C の C2 と同じ：`structure IsUnitNormalForm (ϖ) (l) (Θ)`（ノルム、λ_{e 0} 単数、正規形）を置く。中間の定理は `private` に。
- 確かさ：主張はコードを読んで確かめた。「証明のためだけ」は名前と並びからの推測。

#### D10. `IsNearPair`（4 フィールド）：定義は p = d を許すが、実際は惰性だけ。補題の `h_nonsplit` は `h.inert` から出る
- 型：F4
- 場所：`Derivatives/Sharpness/NearPairs.lean:117` `IsNearPair`、`:129` `ne_d`、`:136` `inert_and_odd`、`:162, 174, 193`、`Derivatives/Sharpness/Cases.lean:447`
- 内訳：フィールド 4、全部が条件：`exponent_mem : e ∈ positivePartnerExponents P.d p`、`two_mul_lt : 2 * e < l₀ D.towerExp`、`start_mem`、`end_mem`。選ぶもの＝(p, τ, e)。決まるもの・結論なし。
- 何が起きているか：`positivePartnerExponents` は p = d なら全ての e ≥ 1 を許しますが、`IsNearPair.ne_d` で p ≠ d、`inert_and_odd` で「惰性かつ e 奇数」が出ます（b の素点は q₀ を法として同じ類、という理由）。それなのに `exponent_unique`、`eq_and_eq_of_partner_eq`、`end_ne_start`、`isCouplingFamily_of_isNearPair` は `(h_nonsplit : chiK P.d p ≠ 1)` を別の仮定に取ります（`h.inert : chiK P.d p = -1` は仮定なしで出るので、主張の上では余分）。`2 * e < l₀` は docstring では「e < l₀ / 2」。
- どう直せそうか：`exponent_mem` を `inert : chiK P.d p = -1` と `odd : Odd e` にする（p = d を初めから除く）。余分な `h_nonsplit` を外す。
- 確かさ：主張はコードを読んで確かめた。`h_nonsplit` が証明で本当に不要かは確かめていない（`inert` の主張に素数の仮定がないことからの判断）。

#### D11. 同じ文字・同じ語が別の意味（Sharpness の中）
- 型：F6
- 場所と中身（すべて主張から確かめた）：
  - **near**：`IsNearPair`（相手が指数 < l₀/2 で b の素点）と `IsNearWeights`（次数が重みから x^42 以内）。別の「近さ」です。
  - **b**：重み `D.b`／写しの番号 `b : Fin 12`（`e b i * 3 ≤ c i` の b は写しの番号。BoundAttained:176）／`b`-places。**k**：`D.k`／写しの添字の型 `K`、`k : K`（LeastValuation）。**c**：重複度 `c : J → ℕ`／写しの番号 `c : Fin n`／`c₀`（真空の値）／`c : ℝ`（`partnerMinSum_le`）。
  - **e**：結合の指数 `e : Φ → ℕ`／単項式の指数 `e : Fin 12 → J → ℕ`／`e : Fin n → J →₀ ℕ`。**j**：結合を使う回数 `j : Φ → ℕ`／λ_{e j} の第二添字／添字の型 `J`。
  - **l**：次数 `l : D.Φ × Unit →₀ ℕ`／`l : D.Φ → ℕ`／正規形の係数 `l : ℕ → ℕ → valRingCp p`（Couplings。Cases では同じものが `lam`）／`l₀`／`lossProduct (l : ℕ)`。
  - **γ**：率 γ_p（`gammaPrime`）／指数 `γ : X × K →₀ ℕ`／`γ : D.Φ × Fin 12 × Unit →₀ ℕ`／docstring の Euler 定数。**ν**：次数／`D.placeOfInt ν` の整数。**δ**：写しの尺度／レベル（Vacuum）。**κ**：重み κ(τ)（docstring）／正規形の尺度 `κ : ℂ_[p]`（= c_ϖ。Couplings）。
  - **相手の素点**：Couplings は τ⁺、`pr`；Cases・NearPairs は「partner」「end」、`P.partner D.towerExp p e τ`、`D.placeOfInt (-p ^ e) * σ`、`D.placeOfInt (-p) ^ e * τ`（前回の指摘）；③ の側は τ′。
  - **loss**：`lossProduct`／`lossFactorCount`（Sharpness）と `D.loss p`（`UpperBound/Size/ShortColumns.lean:100`。別の量）。
  - **scale**：`taylorScale`（𝔰 = periodFactor·π_M）、`twelveTaylor` の尺度（conj π̄_M·jetScale）、`vacuumScale`、写しの尺度 δ_c、「scales x, b」（データの大きさ）。
- どう直せそうか：写しの番号は `c`、重複度は `m`（LeastValuation はすでに m）、正規形の係数は `lam`、正規形の尺度は `cVarpi` に統一。near は一方を別の語に（たとえば `IsWithinSlack`）。
- 確かさ：コードを読んで確かめた。

#### D12. 型の行き来：`× Unit`、ℕ→ℝ、ノルムと付値
- 型：F8
- 場所：`Derivatives/Sharpness/Cases.lean:304`（`l : D.Φ × Unit →₀ ℕ`、`l (τ, ())`）、`Derivatives/Sharpness/BoundAttained.lean:385`（`l : D.Φ → ℕ`）、`:409–410`、`Derivatives/Sharpness/Couplings.lean:65, 69`（`Φ × Unit →₀ ℕ`）、`Derivatives/Sharpness/NearPairs.lean:234, 308`
- 何が起きているか：
  - 階数 1 の変数の型が `Φ × Unit` なので、次数は `D.Φ × Unit →₀ ℕ`、値は `l (τ, ())`、和は `∑ x : D.Φ × Unit`。主定理だけ `l : D.Φ → ℕ` で、証明の最初に `obtain ⟨ν, rfl⟩ : ∃ ν : D.Φ × Unit →₀ ℕ, (fun τ ↦ ν (τ, ())) = l` と直します（前回 #8 の「添字の型が違うので `IsNearWeights` が使えない」の中身）。12 個の写しでは `D.Φ × Fin 12 × Unit`、`Fin 12 × Unit → 𝔸f D.E`、`Matrix (Fin 12) Unit …`。
  - 重み（ℕ）、次数（ℕ）、`padicValNat`（ℕ）を ℝ に写して `x ^ 42`、`logB`、`gammaPrime` と比べます。`lossFactorCount` は実数 6b/k の天井、`(l - lossFactorCount) / p` は自然数の引き算と割り算（切り捨て二回）。`partnerMinTerm` は実数。
  - docstring は付値（`v(l!) + val₁₂(l) ≤ …`）、主張はノルム（`(p : ℝ) ^ (-r) ≤ ∏ ‖…‖`、`((p : ℝ) ^ (-gammaPrime d p)) ^ n ≤ …`）。`norm_coeff_formalParam_of_eq_primeNorm_pow` は「valuation −nρ_p」を `= ((p : ℝ) ^ varpiValuation d p) ^ n` と書きます。
- どう直せそうか：`Φ × Unit` を隠す `abbrev`（階数 1 の次数 `Φ →₀ ℕ` との同型）を置く。付値 `v : ℂ_[p] → ℝ`（または `padicValRat` の拡張）を使って主張を docstring と同じ向きにする。
- 確かさ：コードを読んで確かめた。

#### D13. ④ の主定理の仮定は `IsNearWeights` と同じ内容のじか書き。補助の定理は上半分だけ（前回 #8 の補足）
- 型：F5、F4
- 場所：`Derivatives/Sharpness/Cases.lean:304` `IsNearWeights`（2 フィールド：`weight_le`、`le_weight_add`。どちらも条件）、`Derivatives/Sharpness/BoundAttained.lean:337`（`hl : ∀ τ, (l τ : ℝ) ≤ D.weight τ + D.x ^ 42`）、`:386`、`:424`（`⟨fun τ ↦ (hl τ).1, fun τ ↦ (hl τ).2⟩`）
- 何が起きているか：主定理は連言のじか書き、`norm_map_mul_intVacuum_le` は上界だけ、Cases は構造体。`IsNearWeights` の下界 `weight_le` が要るのは勘定の補題（`padicValNat_factorial_sub_min_le` など）で、`le_two_mul_b`、`div_le_lossFactorCount`、`sum_padicValNat_factorial_le_add` は上界だけで足りるはずです（主張の形からの判断）。
- どう直せそうか：D3 の `weightSlack` と合わせて、「κ ≤ l」と「l ≤ κ + s」を別々の仮定にするか、`IsNearWeights` を `Φ → ℕ` について定義して主定理でも使う。
- 確かさ：主張はコードを読んで確かめた。「上界だけで足りる」は推測。

#### D14. `exists_integral_isThetaFunction_twelveTaylor_eq` と `exists_norm_le_norm_indicatorDatum`：F と、それについての三つの性質が名無しの束で受け渡される
- 型：F2
- 場所：`Derivatives/Sharpness/BoundAttained.lean:173`、`:228`、`:292`
- 何が起きているか：一つ目は `∃ F : 𝒮 D.twelveSpace, (Taylor 級数の式) ∧ (値が p 整) ∧ IsThetaFunction (star (algebraMap P.K D.E D.piMBar) • idealLattice D.E (Fin 12 × Unit)) (Space.entireTheta F)`。二つ目はその後ろ二つを仮定 `hF_int`、`h_periods` として取ります。F は `IsResolutionProduct`（分担 B の B2）を満たすベクトルで、証明（:189）は `exists_isResolutionProduct_of_isTightFrame` を呼んで、`IsResolutionProduct` の情報を「Taylor 級数の式」一つに潰しています。`star (algebraMap P.K D.E D.piMBar)` は `D.piM` と同じ元ですが（`ChosenPlaces.lean:68` の定義）、ここでは書き下してあります。
- どう直せそうか：一つ目の結論を「`IsResolutionProduct D.twelveSpace P.cmCurve … F`」のままにし、二つ目は `IsResolutionProduct` の帰結（整性、テータ関数）を仮定に取る。`π_M 𝔞₀¹²` に名前を付ける。
- 確かさ：主張と証明の該当行はコードを読んで確かめた。

#### D15. 束ねと射影、ほぼ同じ補題（Sharpness の中）
- 型：F5
- 場所と中身：
  - `NearPairs.lean:136` `IsNearPair.inert_and_odd`（連言）と `:141` `inert`、`:144` `odd`（射影）。`:151` `partner_eq` と `:156` `pow_mul_mem`（`end_mem` を書き直しただけ）。
  - `LeastValuation.lean:275` `isLowestTerm_thetaProd`（重み `fun _ ↦ 1`）と `Couplings.lean:258` `isLowestTerm_zero_one`（重み `1`。「定数項 1 なら最低次の項は 1」）：前者は後者と `constantCoeff_thetaProd` から出る形です。
  - `Cases.lean:201` `norm_taylorScale_eq_one_of_not_dvd` と `:217` `norm_taylorScale`（一行の系）。
  - `NearPairs.lean:245` `padicValNat_factorial_lossFactorCount_le` と `:302` `lossFactorCount_div_sub_one_le`。
  - `Cases.lean:598` `leastValLE_six_of_isNearPair` は `Couplings.lean:623` の第二の結論を `Data` の言葉で言い直したもの（Φ₀ が空の場合を足す）。
  - `Cases.lean:465` と `:507`（`powerDegree_add_partnerDegree_le_of_isNearPair`／`…_of_k_lt`）：二つの場合の「結合の次数の和は l 以下」。
  - `LeastValuation.lean:122` `copySubst_apply`、`:118` `hasSubst_sum_smul_X`：定義の展開。`copySubst`、`IsLowestTerm`、`padicInt_sum_four_squares`、`pow_le_of_submultiplicative`、`padicValNat_factorial_eq_div_add` などは `New` の直下にある一般の補題で、Lib 向きです。
- どう直せそうか：連言の版をやめ、系は隣に置く。一般の補題は Lib へ。
- 確かさ：主張はコードを読んで確かめた。

#### D16. ④ の目標 S_p は UpperBound で定義され、③ の予測とは別の式。二つを結ぶ主張は Derivatives に無い
- 型：その他（構造）、F5
- 場所：`UpperBound/Size/ShortColumns.lean:76, 82`（`localPrimeSum`、`localPrimeSumTotal`）、`Derivatives/Sharpness/NearPairs.lean:4`（`public import New.UpperBound.Size.ShortColumns`）、`Derivatives/Divisibility/Count.lean:426`（`predictedDivisibility`）、`Derivatives/Sharpness/NearPairs.lean:338`、`Derivatives/Divisibility/Count.lean:509`
- 何が起きているか：筋のまとめの最後に書いた通り。Sharpness は UpperBound/Size を import します（分担 B の B25 と同じ「逆向き」）。`mul_sum_weight_sub_localPrimeSumTotal`（γ_p|κ| − S_p = v(π_p)∑R_τ）と `mul_tsum_deductionAt`（γ_p B − 予測 = v(π_p)∑控除）は同じ形の恒等式ですが、別々に証明されています。`partnerMinTerm`（min(κ/p^e, κ′)）は `deductionTerm` の第一項（min(t/p^e, r′ + t′)、r′ = 0 の場合）と同じ形です。
- どう直せそうか：`localPrimeSum` を Derivatives（Count の近く）に移し、「列が高さ 1 だけのとき `predictedDivisibility = localPrimeSumTotal`（＋ p = d の補正）」を補題として置くと、「④ は ③ の階数 1 の場合の逆向き」が主張で読めます。
- 確かさ：import と定義の場所は確かめた。「同じ形」「高さ 1 のとき一致」は式の読み比べ（Lean では確かめていない。`UpperBound/Divisibility/JetExponent.lean` は読んでいない）。

#### D17. `indicatorDatum` と `𝔪`：法 𝔪 は「イデアルが (π_M) であるもの全部」について量化される
- 型：F2、F7
- 場所：`Derivatives/Sharpness/BoundAttained.lean:154` `indicatorDatum`、`:233, 296, 389`（`{𝔪 : Modulus D.E} (h𝔪 : 𝔪.ideal = .span {D.piM})`）
- 何が起きているか：主定理は `∀ 𝔪 : Modulus D.E, 𝔪.ideal = .span {D.piM} → …`。`Modulus` はイデアル以外のデータも持つ構造体のようで（定義は見ていない）、「イデアルが (π_M)」という条件つきの全称になっています。使う側（OneLift）は `(lValueData …).levelModulus 1 false` を入れます（`false` という真偽値の引数もある。OneLift は担当外）。
- どう直せそうか：`D.levelModulus : Modulus D.E`（イデアル (π_M)）を Derivatives で定義して主定理をそれで述べるか、`Modulus` のうちイデアルだけに依ることを補題にする。
- 確かさ：主張はコードを読んで確かめた。`Modulus` の定義は見ていない。

#### D18. docstring と中身の食い違い・書き方（「Rewritten from …」は除く）
- 型：docstring
- 場所と中身：
  - `LeastValuation.lean:470–482`：存在しない `exists_scaledThetaProd_mul_eq_one` を指す 3 か所と、自分を指す 1 か所（D5）。
  - `LeastValuation.lean:43–48`：冒頭の説明のすぐ後に、同じ題「## Least valuations of coefficients of theta products」の節の説明がもう一つあります。
  - `Couplings.lean:175–178` `iteratedDeriv_spec`：docstring は集合 T、主張はリスト L（D8）。
  - `NearPairs.lean:367–369` `partnerMinTerm_add_le`：docstring は「at most `b / (p ^ n 2 ^ e)`」、主張は `2 * D.b / p ^ n / 2 / 2 ^ e`（同じ値を別の形で）。
  - `NearPairs.lean:453` `error_le_padicValNat_lossProduct (l : ℕ)`：docstring は「for a prime p ≤ k and any l」。左辺は l に依らず、l は `lossProduct l` にだけ入ります。docstring の「three errors」の一つ目 `3 (log b + 2) + x ^ 42 + 1` は「which is at most the weight a / x₁ off the b-places」と書かれますが、その比較は主張に出ません。
  - `Cases.lean:441–442`：「`k = D.k = r + 1 - m` (the rank of the source, for the ranks `m`, `r` of the data)」。m を rank と呼んでいます（前回の指摘と同じ。ほかでは m は持ち上げの回数）。BoundAttained:330, 383 も「`m`, `r` ranks of `D`」。
  - `Cases.lean:622–623` `leastValLE_twelve_localPrimeSumTotal_of_le`：docstring の末尾「Rewritten using the least near exponent in its finite range」は証明の経過。
  - `NearPairs.lean:18`：「`l₀` … the least power of `3` above `27 s`, where `2 ^ s = m ^ 22`」。s と m の関係（前回 #4 の towerExp = 22·e_m）が、ここでは一行で書かれています（ほかの場所の説明と突き合わせる価値あり）。
  - `OneCurve.lean:197, 217`、`Couplings.lean:73–89`、`Cases.lean:103, 106, 122`、`NearPairs.lean:141, 144, 147, 241, 317, 331, 364`：docstring なし。
- 確かさ：読んで確かめた。

#### D19. ファイルの中身と置き場所
- 型：F6、その他
- 場所と中身：
  - `Sharpness/NearPairs.lean` は `FormalGroup/ThetaProducts` と `UpperBound/Size/ShortColumns` だけを import し、曲線も級数も出てきません（素点の組合せと Legendre の勘定）。Cases が Couplings と NearPairs を合わせます。
  - `Sharpness/Cases.lean` の前半（:44–283「Least valuations along a tight frame at non-split primes」）は枠と尺度の話（`resolutionForms`、`resolutionVectors`、`taylorScale`。前回 #1、#3）で、場合分けは後半だけです。
  - `Sharpness/LeastValuation.lean` の前半（:58–248）は `IsLowestTerm`、`copySubst`、四平方和で、一般の級数の補題です。
  - `Vacuum/Scale.lean` の冒頭が挙げる補題が Cases にある（分担 B の B24）。
- どう直せそうか：Cases の前半を「枠に沿った形式（resolutionForms）」として Vacuum か別ファイルに。NearPairs は「素点の組合せ」として Divisibility の近くに（`deductionTerm` と同じ種類の話）。
- 確かさ：import と節はコードを読んで確かめた。

### 2.4 Derivatives：Field・Vacuum（B1〜B27、重要と思う順）

#### B1. ① の入口 `exists_isJetConjugate_translates` は、五つの対象を名無しのまま `∃∀∃` で出す
- 型：F2、F7
- 場所：`Derivatives/Vacuum/IntegralVacuum.lean:618` `exists_isJetConjugate_translates`、`:587` `IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq`、`:559` `exists_rational_translate_eq`
- 何が起きているか：主張は
  `∃ B : Gal(ℂ/K P) → 𝔸f (P.E s), ∀ {n} … (V) [V.IsStd], ∃ F ∈ V.finitePart, V.θ F = 1 ∧ V.finitePart ≤ span ℂ (range fun x ↦ V.ϱ (finVec x) F) ∧ ∀ σ, ∃ t : ℂ, ∃ F' ∈ V.finitePart, ‖t‖ ^ 2 = (P.bigOmega s)⁻¹ ∧ ∀ x, IsJetConjugate σ (placePerm s σ) (P.jetScale s) t (V.ϱ (finVec x) F) (V.ϱ (finVec (B σ • x)) F')`。
  名無しは B（σ がねじれ点に作用するアデール）、F（`cmCurve` の theta product）、F'（共役な曲線の theta product）、t、それに証明の中の Ω（共役な曲線の周期）。手前の補題 :587 では t は `σ (P.periodFactor s) / Ω * P.areaScale` と式で書かれ、F と F' は `IsThetaProduct V P.cmCurve P.cmPeriod e F`、`IsThetaProduct V (P.cmCurve.galConjugate σ) Ω e' F'` と性質で書かれています。まとめの定理でそれが全部 `∃` に戻り、「絶対値² が 1/Ω」だけが残ります。
- どう直せそうか：「共役な曲線の周期 Ω_σ」と「σ に対応するアデール B σ」を、性質を束ねた構造体（または選んで固定した定義）にして名前を付け、定理は「F が `cmCurve` の theta product、F' が共役曲線の theta product なら …」の形のまま表に出す。
- 確かさ：主張はコードを読んで確かめた。F が theta product であることは :587 の仮定と docstring から（:618 の証明は読んでいない）。

#### B2. `IsThetaProduct` の 5 フィールドは、存在定理の結論を束ねたもの。前回 #2 の推測は確かめられた
- 型：F4（前回 #2 の補足）
- 場所：`Derivatives/Vacuum/IntegralVacuum.lean:139` `IsThetaProduct`、`:169` `exists_isThetaProduct`、`Derivatives/Vacuum/TightFrames.lean:693` `IsResolutionProduct`、`Derivatives/Vacuum/StandardDataProducts.lean:325` `IsVacuumExpansion`
- 何が起きているか：
  - `IsResolutionProduct`：引数 7（V、C、b、w、m、f、F）、フィールド 3。内訳は条件 2（`mem_finitePart`、`differentiable`）、定義となる式 1（`entireTheta_translate`）。テータ値と jet 級数の式は補題（`theta_translate`、`jetSeries_translate`）。
  - `IsThetaProduct`：引数 5（V、C、Ω、e、F）、フィールド 5。内訳は条件 1（`mem_finitePart`）、ほかから決まるもの 2（`theta_translate`、`jetSeries_translate`。`IsResolutionProduct` では補題）、作り方の結論 2（`norm_le_one`、`isThetaFunction`）。`exists_isThetaProduct` の証明（:169–190 を開いて確かめた）は `exists_isResolutionProduct_of_isTightFrame` を `δ = q₁ e`、枠 `(isTightFrame_zeta_pow s q₁).repeat_vectors` に適用し、`hF.theta_translate`、`hF.jetSeries_translate` を書き直しているだけです。`IsThetaProduct` を使うのは IntegralVacuum.lean の中だけ（grep）。
  - `IsVacuumExpansion`：明示の引数 7（p、V、b、w、F、y、a）、フィールド 6。内訳は b の条件 1（`coprime`）、w の条件 1（`isTightFrame`、長さ b²）、F の条件 1（`mem_finitePart`）、F の性質 1（`jetSeries_eq_prod`：`IsResolutionProduct.jetSeries_translate` の、θ・`cmCurve`・尺度 Ω₀/b の場合）、y の条件 1（`nsmul_mem_stdLattice`）、展開の式 1（`intVacuum_eq_sum`）。作るのは `exists_isVacuumExpansion`（:403）だけ、使うのは :535 の一か所だけ（grep）。
- どう直せそうか：`IsThetaProduct V C Ω e F` を「`IsResolutionProduct V C (Ω/…) (ζ の冪) … F` ＋ 整性 ＋ `IsThetaFunction`」の略記にする。`IsVacuumExpansion` は「F が `IsResolutionProduct`」と「真空の展開（y、a）」の二つに分ける。
- 確かさ：コードを読んで確かめた（`IsVacuumExpansion.jetSeries_eq_prod` が `IsResolutionProduct` から出るという点は式の読み比べ。`exists_isVacuumExpansion` の証明は読んでいない）。

#### B3. 枠は式で書けているのに、上の定理では `∃` で隠れる。存在の列が 9 個並ぶ
- 型：F2
- 場所：`Derivatives/Vacuum/StandardDataProducts.lean:403` `exists_isVacuumExpansion`、`:356` `exists_intVacuum_eq_sum_of_isThetaFunction`、`:524` `exists_jetSeries_map_eq_thetaProd_pow_mul`、`Derivatives/Vacuum/IntegralVacuum.lean:89, 206`
- 何が起きているか：
  - `exists_isVacuumExpansion : ∃ (b : ℕ) (I : Type) (_ : Fintype I) (w : I → P.E s) (F : 𝒮 V) (J : Type) (_ : Fintype J) (y : J → n → 𝔸f (P.E s)) (a : J → embValRing), IsVacuumExpansion p V b w F y a`。このうち b と w は、すぐ上で `squareFrameBase P s (decide (p ∣ q₁))`、`squareFrameVector …` と**式で定義済み**です（B4）。
  - `exists_jetSeries_map_eq_thetaProd_pow_mul : ∃ (J) (_) (u : J → n → P.E s) (m : J → ℕ), IsResolution u m ∧ (∀ j, finiteImage (u j) ∈ integralAfter 1 …) ∧ ∃ H ∈ multiSeriesRing (daggerForms u), … = thetaProd (daggerForms u) m ^ N * H`。u は `resolutionVectors w (b * k)`、m は `k * k` です（:496–498 の補題から読める）。
  - `exists_smul_vac_eq_sum : ∃ c ≠ 0, ∃ (Γ : Type) (_ : Fintype Γ) (a : Γ → …) (b : …), card Γ = N ^ card (InfinitePlace E × n) ∧ c • V.vacElem = ∑ j : Γ, …`。添字の型 Γ まで `∃` で、個数だけを等式で言います。Γ は docstring からは `𝔞₀ⁿ / δ̄𝔞₀ⁿ` の類と読めます。
- どう直せそうか：枠（b、w）は引数か定義にして、`∃` は F・y・a だけにする。Γ は商の型（または `Fin (N ^ …)`）にする。③ へ渡す結論（:524）は「枠 w、b と k を与えると、u = w/(bk)、m = k² で …」の形にすると、Sharpness 側の `resolutionVectors`／`resolutionForms` とのつながりが読めます。
- 確かさ：主張はコードを読んで確かめた。u と m の正体は :490–498 の補題の主張から（:524 の証明は読んでいない）。

#### B4. `squareFrameVector_spec` の結論（前回 #12 の補足）
- 型：F3、F7
- 場所：`Derivatives/Vacuum/StandardDataProducts.lean:240`
- 何が起きているか：結論は
  `let b := decide (p ∣ P.q₁ s); p.Coprime (squareFrameBase P s b) ∧ IsTightFrame (squareFrameVector P s b) 1 (squareFrameBase P s b * squareFrameBase P s b)`。
  つまり「p ∣ q₁ なら組にした軌道の枠（長さ h、q₁ と素）を h 回くり返して長さ h²、p ∤ q₁ なら ζ の冪を q₁ 回くり返して長さ q₁²。どちらも基の長さは p と素」。長さを平方にするのは `IsTightFrame.isResolution`（:79）が `IsTightFrame w 1 (b * b)` を要るからです。添字の `Fin (… * 1)` は `IsTightFrame.mul_left` の `k * m i`（m = 1）の形が残ったものと読めます。
- どう直せそうか：「p と素な長さ b の枠があれば、b 回くり返して長さ b² の枠」を一般の補題にし、二つの場合を「p と素な長さの枠が存在する」の二つの例として述べる。
- 確かさ：主張はコードを読んで確かめた。`* 1` の由来は推測。

#### B5. 組にした軌道の枠は、`_spec` が四段重なり、同じ主張が三度出る。最上段の連言 5 個のうち 2 個は使われない
- 型：F7、F5
- 場所：`Derivatives/Vacuum/ShortVectors.lean:100` `IsTightFrame.pairedFrameLength_spec`、`:531` `pairedOrbitVector_spec`、`:569` `pairedOrbitLength_spec`、`:854` `shortPairedOrbit_spec`、`:897` `levelFrame_spec`
- 何が起きているか（`let` で始まる結論を全部書きます）：
  - `pairedFrameLength_spec`：`let L := pairedFrameLength M t; (L : ℤ) = M + t ∧ IsTightFrame (Sum.elim (組にしない元) (組の和)) 1 L`。
  - `pairedOrbitVector_spec`（ν、t を仮定 `hν`、`ht` つきで取る）：`let h := pairedFrameLength (q₁ * (1 + ∑ ν i)) t; IsTightFrame (pairedOrbitVector s) 1 h ∧ (h : ℤ) = q₁ * (1 + ∑ ν i) + t ∧ pairedOrbitVector s (lastPairedOrbitIndex s) = ζ * dualVector s (φ(q₁) - 1)`。
  - `pairedOrbitLength_spec`：`let h := pairedOrbitLength s; IsTightFrame (pairedOrbitVector s) 1 h ∧ (h : ℂ) = dualResolutionFactor s ∧ h.Coprime (q₁ s) ∧ pairedOrbitVector s (lastPairedOrbitIndex s) = ζ * dualVector …`。
  - `shortPairedOrbit_spec`：`let h := …; let v := …; h.Coprime D.q₁ ∧ 1 ≤ h ∧ (h : ℝ) ≤ D.b ∧ IsTightFrame v 1 h ∧ ∀ p …, let y := unitLinearVector …; (1 = y ∨ v (last) = y) ∧ HasUnitLinearForm … y`。
  - `IsTightFrame (pairedOrbitVector s) 1 h` が三度、「最後の添字のベクトルは ζ e_{f−1}」が二度、互いに素が二度出ます。
  - `shortPairedOrbit_spec` を使うのは `levelFrame_spec` の証明だけで（grep）、そこでは `obtain ⟨h_coprime, -, h_short, hv, h_unit⟩` と取り、`1 ≤ h` は捨てられます。`h_unit`（∀ p の部分）もその後の行に現れず、代わりに `unitLinearVector_spec` と `pairedOrbitLength_spec` をじかに使っています（:903–918 を開いて確かめた）。
  - 選言の向きも二通りです：`unitLinearVector_spec` は `y = 1 ∨ y = ζ * dualVector …`、`shortPairedOrbit_spec` は `1 = y ∨ v (last) = y`。
- どう直せそうか：`pairedOrbitVector` について「枠である」「長さは h」「h は q₁ と素」「h ≤ b」「最後の元は ζ e_{f−1}」を別々の補題に一度ずつ述べ、`shortPairedOrbit_spec` はやめる。ν と t は定義（`orbitSquaredLength`、`generatorPowerTrace`）をじかに使い、`hν`／`ht` つきの中間段（:531、:478、:262）を一つ減らす。
- 確かさ：コードを読んで確かめた。

#### B6. 「p での単位ベクトルを選ぶ」条件が、ノルムの不等式の `if` で二度書かれている
- 型：F3、F5
- 場所：`Derivatives/Vacuum/ShortVectors.lean:615` `unitLinearVector`、`:887` `levelUnitIndex`、`:610` `HasUnitLinearForm`
- 何が起きているか：
  - `unitLinearVector := if 1 ≤ ‖(ιₚ (conj (quadGen P.d)) : ℂ_[p])‖ then 1 else P.ζ s * P.dualVector s ((P.q₁ s).totient - 1)`
  - `levelUnitIndex := if 1 ≤ ‖(ιₚ (conj (quadGen P.d)) : ℂ_[p])‖ then .inl 0 else .inr (P.lastPairedOrbitIndex D.towerExp)`
  - 条件は「ιₚ の定める素点で β̄ が単数か」（単数なら α の成分が 1 で y = 1 でよく、そうでなければ 1/P'(ζ) の大きさを持つ ζ e_{f−1} を使う）と読めますが、式は「ノルムが 1 以上」です。同じ `if` が二つの定義にあり、`levelFrame_spec` の証明は `by_cases hβ : 1 ≤ ‖…‖` で両方を展開して合わせています。
- どう直せそうか：述語 `BetaBarIsUnitAt p`（または「素点が β̄ を割らない」）に名前を付け、`levelUnitIndex` を「`unitLinearVector` の枠の中での添字」として、`levelFrameVector (levelUnitIndex p) = unitLinearVector p` を補題にする。
- 確かさ：定義はコードを読んで確かめた。条件の意味は docstring（:589–593、TightFrames:259–260）からの読み。

#### B7. `6 * D.f * D.b`（枠の重複度の下限）の出どころ
- 型：F1、F8
- 場所：`Derivatives/Vacuum/ShortVectors.lean:883` `levelFrameCopies`、`:897` `levelFrame_spec`
- 何が起きているか：`levelFrameCopies := frameCopies D.q₁ (P.pairedOrbitLength D.towerExp) D.M ⌈6 * D.f * D.b⌉₊`、結論は `∀ i, 6 * D.f * D.b ≤ D.levelFrameCopies i`。出どころは Sharpness/BoundAttained.lean:176, 409–411：`he : e b i * 3 ≤ c i`（単項式 `y^e θ^c = (yθ³)^e θ^{c−3e}` が次数 c の切断になる条件。3 は G = Yθ³ の次数）と `ν.degree ≤ D.f * (2 * D.b)`（重み ≤ κ + x^42 ≤ 2b を f 個足す）。つまり 6fb = 3 × f × 2b です。実数 6fb を `⌈·⌉₊` で自然数にし、結論でまた実数に写して比べています。
- どう直せそうか：`levelFrame_spec` を「任意の R について、`q₁ h + R(q₁ + h) ≤ M` なら重複度 ≥ R の長さ M の枠」（＝ `frameCopies_spec` そのもの）のまま使い、R = 3 × (次数の上限) の代入を使う側（BoundAttained）に置く。
- 確かさ：BoundAttained の該当行を開いて確かめた。

#### B8. `frameCopies`：二元一次不定方程式の解を「最大の a を探す」で定義
- 型：F7（前回 #19 に `cyclotomicBlockCount` だけあり。結論と数学の補足）
- 場所：`Derivatives/Vacuum/ShortVectors.lean:650–661` `frameRemainder`、`cyclotomicBlockCount`、`orbitBlockCount`、`frameCopies`、`:667` `frameCopies_spec`
- 何が起きているか：`frameRemainder q h m R = m - R * (q + h)`（自然数の引き算）、`cyclotomicBlockCount q h k = ((range (k + 1)).filter fun a ↦ a * q ≤ k ∧ h ∣ k - a * q).sup id`、`orbitBlockCount = (k - a * q) / h`。数学は「gcd(q, h) = 1 で k ≥ qh なら k = a q + b h（a, b ≥ 0）と書ける」です。`frameCopies_spec` の結論は
  `let c := frameCopies q₁ h m R; IsTightFrame (Sum.elim (ζ の冪) v) c m ∧ ∀ j, R ≤ c j`（仮定 `q₁ * h + R * (q₁ + h) ≤ m`）。
  `frameCopies {I : Type} (q h m R)` の I は型を合わせるためだけの引数です。
- どう直せそうか：「長さ M の枠と長さ M' の枠を a 回、b 回取ると長さ aM + bM' の枠」（`IsTightFrame.sumElim` と `mul_left` で既にある）と、「互いに素な q、h と k ≥ qh に対し k = aq + bh となる a, b が存在する」を別の補題にする。
- 確かさ：コードを読んで確かめた。

#### B9. `vacuumBoundConst = ⌈sup⌉₊ + 2` と上界 `exp(C q₁²)` の出どころ
- 型：F1、F2、F8（前回 #19 の補足）
- 場所：`Derivatives/Vacuum/IntegralVacuum.lean:65` `exists_norm_gal_torsion_value_le`、`:231` `torsionValueBound`、`:236` `vacuumBoundConst`、`:218` `sq_q₁_pow_card_infinitePlace_le`、`:240` `vacuumBoundConst_spec`
- 何が起きているか：
  - `∃ M : ℝ, ∀ σ x, ‖σ (… twistedTranslate 1 (x * cmPeriod) θ 0)‖ ≤ M`（名無しの定数）を、同じ式の上限 `torsionValueBound := ⨆ σ x, ‖…‖` に置き換え、さらに `⌈·⌉₊ + 2` で自然数にしています。
  - 証明（:246–289 を開いて確かめた）によると、F の値は q₁² 個のねじれ値の積なので `exp(M)^{q₁²}`、真空はその `card Γ = (q₁²)^f` 個の和で、`(q₁²)^f ≤ exp(q₁)^{2q₁} = exp(2q₁²)`。合わせて `exp((⌈M⌉ + 2) q₁²)`。つまり **q₁² は「枠のベクトル q₁ 個 × 各 q₁ 回」の因子の数、+2 は平行移動の個数 (q₁²)^f の分**です。
  - `sq_q₁_pow_card_infinitePlace_le` は `(q₁²)^{card (Φ × Unit)} ≤ exp(q₁)^{2q₁}` という、この一歩のためだけの粗い比較です。
- どう直せそうか：「F の値の共役は `B_tors ^ (因子の数)` 以下」「真空の値は `(平行移動の個数) × (F の値の上界)` 以下」の二つを主張にし、`exp(C q₁²)` への丸めは最後の一行に分ける。定数は実数のままでよい。
- 確かさ：証明を開いて確かめた。

#### B10. `norm_jet_jetSeries_le_pow` の `P.d`：一回微分するごとに d を一つ失う、が主張から読めない
- 型：F1
- 場所：`Derivatives/Vacuum/Divisibility.lean:61, 104`、`Derivatives/Vacuum/JetIntegrality.lean:82, 165, 206`
- 何が起きているか：結論は `‖ιₚ (jet … (V.jetSeries (c * P.jetScale s) f))‖ ≤ ‖ιₚ (c / (star (δ : ℂ) * P.d))‖ ^ l`。`δ̄` は標準データのレベル、`P.d` は「`d · (−log θ)''` が整級数の環に入る」（`smul_derivative_derivative_negLogTheta_mem`）ために、一次形式を `μ_i = d ν_i` と取る（`pderiv_mem_jetRing`）ことから来ます。JetIntegrality では d は CM 格子の判別式の素数として暗黙の変数、Divisibility では `P.d` で、同じ数が「体を決める素数」と「微分の分母」の二役です。
- どう直せそうか：`norm_jet_thetaProd_pow_mul_le_one` を「`a · (−log θ)''` が整になる a」について述べ、a = d の代入を一か所にする。あるいは docstring に「d は (−log θ)'' の分母」と書く。
- 確かさ：主張はコードを読んで確かめた。つながりは補題の並びと docstring から（:61–94 の証明は読んでいない）。

#### B11. `CriticalPair`：9 フィールド。選ぶもの 4 のうち 2 は指標から決まる
- 型：F4、F8、F1
- 場所：`Derivatives/Field/ChosenPlaces.lean:287`
- 何が起きているか：フィールドは 9。データ 4（`character`、`negWeight : D.Φ → ℕ`、`tamePart`、`z : ℕ`）、条件 5（`hasWeight`、`tamePart_eq_one`、`z_mem : z ∈ Icc 1 D.t`、`le_negWeight`、`negWeight_le : negWeight v ≤ 4 * D.b`）。docstring は「A pair: an integer z and a character ν」で、重み c と tame 部分 ψ は ν から決まるものとして書かれていますが、構造体ではデータです（`HasWeight` が重みと tame 部分を一意に決めるかは Lib 側で、確かめていない）。重みは ℕ で持ち、`hasWeight` では `-negWeight v`（ℤ）、上界は実数 `4 * D.b` と比べます。`4b` の説明はありません（前回 #20 でも指摘）。
- どう直せそうか：`(z, ν)` と「ν は重み −c、tame 部分 ψ を持つ」を分け、c と ψ を ν の関数にできるならそうする。名前は「z と指標の組」が分かるものに。
- 確かさ：構造体はコードを読んで確かめた。一意性は未確認。

#### B12. `x ^ 10`、`x ^ 12`（差積の大きさ）の出どころ
- 型：F1、F7
- 場所：`Derivatives/Field/ChosenPlaces.lean:366` `differentCyclotomicFactor`、`:375` `differentCyclotomicFactor_spec`、`:419` `hasLogBound_deltaE`、`:431` `rootDisc_mem_Icc`
- 何が起きているか：
  - `differentCyclotomicFactor_spec` の結論：`let A := differentCyclotomicFactor v; 0 < A ∧ |log A| ≤ P.constantBound ∧ v (P.deltaE s).val = A * towerDeg s * √P.d`。A は `‖P_{q₀}'(v(ζ)^{towerDeg s})‖`（q₀ 次の円分多項式の微分の値）。docstring は「for some A > 0」と存在の形のままです。
  - `|δ|_v ∈ [x^10, x^12]`、`rd_E ∈ [x^10, x^12]`。`towerDeg s = 3^{⌊log₃ s⌋+5} · 2^s` で、前回 #4 の通り `towerExp = 22 · e_m`、`m = 2^{e_m}` は √x 以上の最小の 2 の冪なので 2^s = m^22 ≈ x^11。10 と 12 は「11 ± 1」と読めます。
  - `PrimeDecomposition.lean:421` `infinitePlace_apply_deltaE : v δ = v (relDifferentGen) * √d` があるので、この `_spec` の中身は `v(P'_{q₁}(ζ)) = A · towerDeg s` です。
- どう直せそうか：`_spec` を三つの補題に分ける（`0 < A`、`|log A| ≤ …`、`|P'_{q₁}(ζ)|_v = |P'_{q₀}(ζ^{towerDeg})|_v · towerDeg`）。`x^10`、`x^12` は「`towerDeg ∈ [x^{11−ε}, x^{11+ε}]`」の形の補題から出す。
- 確かさ：主張はコードを読んで確かめた。「11 ± 1」は前回の報告の `towerExp` の式との読み合わせによる推測（:419–428 の証明は読んでいない）。

#### B13. `deltaE` が ϖ とも δ とも呼ばれ、δ・ϖ はほかの意味でも使われる
- 型：F6
- 場所：`Derivatives/Field/PrimeDecomposition.lean:377–380`（「the comments write `ϖ` for it」）、`Derivatives/Field/ChosenPlaces.lean:369, 414`（「the generator `δ = P.deltaE s`」）、`Derivatives/Vacuum/IntegralVacuum.lean:338, 348`（`δ : 𝓞 P.K`、標準データのレベル）、`Derivatives/Field/WeilData.lean:394`（`let δ := P.zetaCorrectionUnit s y`）、`Derivatives/Vacuum/Divisibility.lean:177`（`ϖ : ℂ_[p]`、`‖ϖ‖ = p ^ (-varpiValuation P.d p)`）
- 何が起きているか：差積の生成元が ϖ と δ、標準データのレベルが δ、単数が δ、形式群の尺度が ϖ。さらに TightFrames の docstring では δ は「K の整数、δδ̄ = N」、IntegralVacuum:89 では `δ : E` で `↑δ ∈ Ô E`。
- どう直せそうか：差積の生成元は 𝔡 か `δ_E`、レベルは別の文字（たとえば 𝔫 や λ）に決め、表を一か所に置く。
- 確かさ：コードと docstring を読んで確かめた。

#### B14. 「level」「exponent」「index」：s と δ と e と M が同じ語で呼ばれる
- 型：F6
- 場所：`Derivatives/Vacuum/Scale.lean:110, 139`（「the field `E = P.E s` at the index `s`」）、`Derivatives/Vacuum/StandardDataProducts.lean:96`（「of level `s`」）、`Derivatives/Vacuum/ShortVectors.lean:29, 890`（「the exponent `s = D.towerExp`」）、`Derivatives/Field/WeilData.lean:389`（「a level `s`」）、`Derivatives/Vacuum/IntegralVacuum.lean:136, 192`（「the level `e`」「theta product of level one」）、`Derivatives/Vacuum/Divisibility.lean:54`（「Standard data of level `δ`」）、`ShortVectors.lean:892`（「The principal level `M`」）、`levelPrime`、`levelFrame*`
- 何が起きているか：s は index／level／exponent の三通り。level は s、e（theta product）、δ（標準データ）、M（主レベル）の四つの意味。
- どう直せそうか：s は「塔の指数」、δ は「標準データの分母」、e は「周期の倍率」のように語を分ける。
- 確かさ：docstring を読んで確かめた。

#### B15. 重複度の表し方が二通り（関数 m と、添字のくり返し）
- 型：F5、F6
- 場所：`Derivatives/Vacuum/TightFrames.lean:416` `isTightFrame_zeta_pow`（重複度 `fun _ ↦ k`）、`Derivatives/Vacuum/StandardDataProducts.lean:99` `isResolution_resolutionVectors_zeta_pow`（添字 `Σ _ : Fin q₁, Fin q₁`、重複度 1）、`:223` `squareFrameIndex`（`Σ _, Fin (… * 1)`）、`Derivatives/Vacuum/ShortVectors.lean:84` `IsTightFrame.join_family`、`Lib/General/LinearAlgebra/PolarDecomposition.lean:112` `IsTightFrame.repeat_vectors`
- 何が起きているか：`IsTightFrame w m M` は重複度 m を持つのに、「各 q₁ 回」は添字を `Σ` でふくらませて重複度 1 にする形でも書かれます。`IsTightFrame.isResolution`（:79）と `pairedFrameLength_spec`、`frameCopies_spec` の仮定は「重複度 1」に限られ、`IsResolution u m` と `IsResolutionProduct … m …` は重複度つきです。
- どう直せそうか：重複度つきに統一し、「重複度 1」を要る補題は一般化するか、`repeat_vectors` で移る所を一か所にする。
- 確かさ：主張はコードを読んで確かめた。

#### B16. ほぼ同じ補題（前回 #22 への追加）
- 型：F5
- 場所と中身：
  - `Derivatives/Vacuum/TightFrames.lean:342` `norm_periodFactor_mul_conj_le_one`（`finiteImage id y ∈ Ô` なら `‖ιₚ (periodFactor * conj (Φ τ y))‖ ≤ 1`）と `Derivatives/Vacuum/Scale.lean:117` `norm_periodFactor_mul_daggerForms_le_one`（`finiteImage (u j) ∈ integralAfter 1 (p の上)` なら `‖ιₚ periodFactor * daggerForms u j x‖ ≤ 1`）。後者は「p の上でだけ整」に弱めた、成分ごとの版です。
  - `TightFrames.lean:334` `norm_iota_periodFactor` と `:275` `norm_iota_vacuumRoot`：右辺が同じ。前者は後者と `norm_iota_chowlaSelbergUnit` の一行の系（docstring にそう書いてある）。
  - `IntegralVacuum.lean:89` `exists_smul_vac_eq_sum` と `:206` `IsThetaProduct.exists_smul_vacElem_eq_sum`：後者は前者の δ = q₁、N = q₁² の場合。
  - `PrimeDecomposition.lean:664` `smul_eq_iff_exists_frobElem_pow` と、その (c, e) = (1, 1)、(star, −1) の場合 `:681`、`:688`、さらに惰性の場合 `:783`、`:792`。
  - `WeilData.lean:504` `exists_chiFin_alpha_pow_mem`（`∃ k > 0, chiFin α ^ k ∈ K`）と `:512` `exists_vacuumRoot_pow_mem`（`∃ n > 0, s₀ ^ n ∈ K`）：n = f·k と読めます。指数は名無しです（F2）。
- どう直せそうか：それぞれ一般の方を残し、他方を系として隣に置く。
- 確かさ：主張はコードを読んで確かめた。「系である」は証明の行数（1〜3 行）と docstring から。

#### B17. 「面積が |Ω|²√d/2」という仮定が名前なしで 5 回
- 型：その他（名無しの仮定）
- 場所：`Derivatives/Vacuum/TightFrames.lean:792`（`C.area = ‖b‖ ^ 2 * M * √P.d / 2`）、`:860`（`C.area = ‖a‖ ^ 2 / N * M * √P.d / 2`）、`Derivatives/Vacuum/IntegralVacuum.lean:170, 496`（`… = ‖Ω.val‖ ^ 2 * √P.d / 2`）、`Derivatives/Sharpness/BoundAttained.lean`（`h_area : P.cmCurve.area = ‖cmPeriod‖ ^ 2 / D.M * D.M * √P.d / 2`）
- 何が起きているか：どれも「C の格子は Ω𝓞_K と同じ面積」（`|Ω|²√d/2` は Ω𝓞_K の基本領域の面積）に、枠の長さ M と δ のノルム N の比をかけたものです。見た二つの使用箇所では、IntegralVacuum:169 の証明が N = (q₁e)²、M = q₁²（ζ の冪を q₁ 回）、BoundAttained が N = M = D.M です。
- どう直せそうか：`C.HasPeriod Ω`（面積が Ω𝓞_K のそれ）という述語にし、枠の長さと δ のノルムの比 M/N は尺度 b の側に入れて述べる。
- 確かさ：仮定の式はコードを読んで確かめた。使用箇所は二つだけ見た（網羅は確かめていない）。

#### B18. 単位（`ℂˣ`）と数（`ℂ`）の行き来、実数を複素の単位で持つ
- 型：F8
- 場所：`Derivatives/Vacuum/TightFrames.lean:92` `cmPeriod : ℂˣ`、`:119` `areaScale : ℂˣ`、`:126` `periodFactor : ℂ`、`:130` `jetScale : ℂ`、`Derivatives/Vacuum/IntegralVacuum.lean:139`（`Ω : ℂˣ`、`e : ℕ+`）、`TightFrames.lean:693`（`b : ℂ`）、`IntegralVacuum.lean:479` `jetScale_ne_zero`
- 何が起きているか：`areaScale = √(2π/√d)` は正の実数ですが `ℂˣ` です。`IsThetaProduct` は `Ω : ℂˣ`、`e : ℕ+`、`IsResolutionProduct` は `b : ℂ`、`δ : 𝓞 P.K` と `N : ℕ`（`hN : δ * conj (δ : ℂ) = N`）。同じ「周期・尺度」が `ℂˣ`／`ℂ`／`ℝ`、同じ「レベル」が `ℕ+`／`𝓞 K`＋`ℕ`／`E`（IntegralVacuum:90 の `δ : E`、`hN : δ * star δ = N`）です。
- どう直せそうか：尺度は `ℂ` と「≠ 0」の補題に統一するか、すべて `ℂˣ` にする。`areaScale` は実数で定義して写す。δ のノルム N は `Algebra.norm` で書けば別の引数にしなくてよい。
- 確かさ：コードを読んで確かめた。

#### B19. `zetaFactorPhase`・`zetaCorrectionBase`：ζ^{q₁/4} は虚数単位 i。数学が定義から読めない
- 型：F7、F1（前回 #19 の補足）
- 場所：`Derivatives/Field/PrimeDecomposition.lean:308` `zetaFactorPhase`、`:316` `zetaFactorPhase_spec`、`:355` `differentGenPhase`、`Derivatives/Field/WeilData.lean:372` `zetaCorrectionBase`、`:383` `zetaCorrectionUnit`、`:393` `zetaCorrectionUnit_spec`
- 何が起きているか：
  - `zetaFactorPhase a` は、`ζ^(2e+1) = a` となる最小の e < q₁（無ければ 0）を探して `ζ^(q₁/4) * star ζ^(e+1)` を返します。数学は「a = ζ^{2e+1} のとき i ζ^{−(e+1)} (ζ − a) = i(ζ^{−e} − ζ^{e}) は実」で、`ζ^(q₁/4)` は i です。`_spec` の結論は `star φ * φ = 1 ∧ star (φ * (ζ - a)) = φ * (ζ - a)`。docstring は書き換えの経過だけです。
  - `zetaCorrectionBase := ζ^(q₁/4) * (ζ - 1)`（= i(ζ − 1)）。η/η̄ = ζ となる、K 上のノルム 1 の元です。`zetaCorrectionUnit s y := (η の単数) ^ zetaExponent s y`、`_spec` の結論は `let δ := …; ∏ w, Φ w δ = 1 ∧ y * star δ = δ`。ノルム 1 を、手前の補題は `Algebra.norm P.K … = 1`、`_spec` は埋め込みの積で書きます。
  - `twelve_dvd_q₁`（WeilData:345）はこの q₁/4 と「q₁ は素数冪でない」（`norm_zeta_sub_one_eq_one`）のための補題と読めます。
- どう直せそうか：`P.imagUnit s := ζ^(q₁/4)` と `sq = -1` の補題を置く。位相は「奇数の指数 k（(ℤ/q₁)ˣ の元）」を引数にして探索をやめる。`zetaCorrection*` は「η := i(ζ−1) は N_{E/K} η = 1 かつ η/η̄ = ζ」を補題にし、一般の冪根は系にする。
- 確かさ：定義と主張はコードを読んで確かめた。「i(ζ^{−e} − ζ^{e})」「η/η̄ = ζ」は式の手計算で、Lean の証明は読んでいない。

#### B20. `omega_finHeisenbergOp_intVacuum`：主張の中に代表元の選択 `y.out` がある
- 型：F7
- 場所：`Derivatives/Vacuum/JetIntegrality.lean:297`
- 何が起きているか：結論は
  `let L := stdLattice (P.E s) n; let M : Matrix … := g; V.ω (1, g) (V.finHeisenbergOp x (intVacuum V)) = (finMultiplier g⁻¹)⁻¹ • V.finHeisenbergOp (M *ᵥ x) (∑ᶠ y : L ⧸ (L.comap M.mulVecLin).addSubgroupOf L, V.finHeisenbergOp (M *ᵥ y.out.val) (intVacuum V))`。
  商 `L / (L ∩ g⁻¹L)` の上の和で、被加数は代表元 `y.out` で書かれます（代表元によらないことは主張に現れません）。和は `∑ᶠ`（有限和でなければ 0）です。
- どう直せそうか：「被加数は剰余類だけで決まる」を補題にして `Quotient.lift` で書くか、商が有限であることを示して `∑` にする。
- 確かさ：主張はコードを読んで確かめた。

#### B21. 非分裂が `chiK P.d p ≠ 1`、ϖ と l が名無しの `∃`
- 型：F3、F2（前回 #14、#17 の補足）
- 場所：`Derivatives/Vacuum/Divisibility.lean:174` `exists_hasNormalForm_jetSeries`、`:219`、`:250`
- 何が起きているか：`hp_nonsplit : chiK P.d p ≠ 1` で惰性（−1）と分岐（0、p = d）をまとめます。Field 側は `chiK P.d p = -1`（`h_inert`）、`¬p ∣ q₁ * d`、`p ≡ 1 [MOD q₁ * d]` の三通りで素数を分けます。正規形は `∃ (ϖ : ℂ_[p]) (l : ℕ → ℕ → valRingCp p), ‖ϖ‖ = p ^ (-varpiValuation P.d p) ∧ HasNormalForm (partnerExponents P.d p) (P.partner s p) ϖ l (…)`。ϖ はノルムだけで指定され、l（結合の係数）は名無しです。レベルは 1（`standardData V 1`）、c は p 整に限られます。
- どう直せそうか：前回 #14 の「素数の種類」の型を Field から使う。ϖ は定義にする（FormalGroup 側の担当と合わせる）。
- 確かさ：主張はコードを読んで確かめた。

#### B22. ③ の主定理の損失 `card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max (boxes κ N) 1 : ℕ))`
- 型：F1、F8
- 場所：`Derivatives/Vacuum/Divisibility.lean:219–228`、`:258–265`
- 何が起きているか：同じ損失の式が二つの定理にじかに書かれます（二つ目は `let B := boxes κ N` を使う）。`N ^ 3`、`max … 1`（log の引数を 1 以上にする番兵）、ℕ の `max` を ℝ に写して `logb`。docstring の D の式（`v ∑_e ∑_τ ((a_τ/p^e − a_τ' − a'_τ')⁺ + (l_τ/p^e − l_τ')⁺ − a'_τ/p^e)`、p = d のときの引き算）は `predictedDivisibility` の定義を言葉で写したもので、二か所（ここと Count）に同じ説明があることになります。
- どう直せそうか：損失に名前（`minorJetLoss p f N B`）を付けて Count 側で定義し、N³ と log の出どころ（Count の担当）をそこに書く。docstring は定義を指すだけにする。
- 確かさ：主張と docstring はコードを読んで確かめた。docstring の式が Count の定義と合っているかは、分担の外なので確かめていない。

#### B23. 「a ā = p c、c は p と素」という仮定の組が名前なしで 3 補題に。`piM` と `piMBar` の名前が逆向き
- 型：その他（名無しの仮定）、F6
- 場所：`Derivatives/Field/WeilData.lean:80, 97, 130`、`Derivatives/Field/ChosenPlaces.lean:68` `piM`、`:99` `piM_mul_star_eq_levelPrime_mul_coprime`
- 何が起きているか：
  - `(h_norm : a * star a = p * c) (h_coprime : p.Coprime c)` が `star_mem_iff_notMem`、`intValuation_eq_of_mul_star`、`nonempty_infinitePlace_equiv_finPlace` にあり、ChosenPlaces の `piM_mul_star_eq_levelPrime_mul_coprime`（`let c := D.levelPrime i.rev; D.piM * star D.piM = D.levelPrime i * c ∧ (D.levelPrime i).Coprime c`）はこの二つの仮定を満たすための形です。
  - `nonempty_infinitePlace_equiv_finPlace : Nonempty (P.Φ s ≃ {w // a ∈ w.asIdeal ∧ ↑p ∈ w.asIdeal})` は全単射を名無しで出します（F2）。右辺の型は `D.ChosenPlace i` を書き出した形です。
  - `D.piMBar` が K の整数（データのフィールド）、`D.piM := star (algebraMap … D.piMBar)` がその共役。選ばれた素点は `piM` を割るもの。Scale の docstring は `conj piMBar` を「an integer `π_M` of `K` of norm `M`」と呼びます。つまり「Bar の付いた方が元、付かない方が共役」です。
- どう直せそうか：`a ā = p c ∧ gcd(p, c) = 1` を述語にするか、「p の上の次数 1 の素イデアルの生成元」として述べる。全単射は `v ↦ v • w₀` と式で書く。`piMBar` と `piM` はどちらを基にするか決めて名前を合わせる。
- 確かさ：コードを読んで確かめた。

#### B24. docstring と中身の食い違い（「Rewritten from …」は除く）
- 型：その他（docstring）
- 場所と中身：
  - `Derivatives/Vacuum/ShortVectors.lean:470`（`dualResolutionFactor`）と `:825`（`le_b_of_eq_dualResolutionFactor`）の docstring は「the tight frame of `exists_isTightFrame_coprime`」「`Parameters.exists_isTightFrame_coprime`」を指しますが、その名前の宣言はもうありません（grep。今は `pairedOrbitLength_spec`）。
  - `Derivatives/Vacuum/Scale.lean:14–16` の冒頭は「The statements with this factor are `New.Data.norm_conj_piMBar_mul_jetScale_sq` and `New.Data.norm_taylorScale_eq_one_of_not_dvd`」と書きますが、どちらも `Derivatives/Sharpness/Cases.lean`（:114, 201 付近）にあり、Scale.lean にはありません。
  - `ShortVectors.lean:459` `generatorPowerTrace_spec` の docstring は「Rewritten from …」だけで、主張（`β^j + β̄^j = generatorPowerTrace d j`）の説明がありません。`:490–521` の 8 個の定義（`orbitFrameIndex`〜`lastPairedOrbitIndex`）も同じです。
  - `ChosenPlaces.lean:375` `differentCyclotomicFactor_spec`、`ShortVectors.lean:569, 622, 854, 897`：docstring は「There is / for some A」と存在の形で、主張は定義済みの対象についての等式・不等式です。
  - `TightFrames.lean:820` `normalizedShift_prod_comp_of_mem_lattice`：主張にある `(conj (quadGen P.d) • 1)`（`normalizedShift` の第二引数）が docstring に出てきません。
  - `ShortVectors.lean:852`：docstring は「some `y` among the powers of `ζ` and the `v i`」、主張は `1 = y ∨ v (last) = y`（二つの決まった元のどちらか）。
  - `IntegralVacuum.lean:243`：主張の途中に `-- (b) their conjugates are bounded` という注釈があり、(a) はありません。
- 確かさ：コードと docstring を読んで確かめた。

#### B25. フォルダの依存が、名前の並びと逆向き
- 型：その他（構造）、F6
- 場所：`Derivatives/Vacuum/JetIntegrality.lean:5`（`public import New.UpperBound.Seesaw.AdmissibleCombinations`）、`Derivatives/Vacuum/Scale.lean:3` と `JetIntegrality.lean:3`（`New.Derivatives.FormalGroup.Resolution`）、`Derivatives/Vacuum/Divisibility.lean:3`（`New.Derivatives.Divisibility.Count`）、`UpperBound/Kernels/JetConjugatesAndBounds.lean:885`
- 何が起きているか：
  - ① の主定理は UpperBound にあり、逆に Derivatives/Vacuum/JetIntegrality は UpperBound/Seesaw を import します（そこで使われているのは `Parameters.norm_finMultiplier_eq_one` と読める。名前の grep による）。
  - Vacuum は FormalGroup（Resolution）と Divisibility（Count）に依存し、`Vacuum/Divisibility.lean` というファイル名は `Divisibility/` フォルダと同じ語です。
  - `Vacuum/ShortVectors.lean` は ChosenPlaces の次（TightFrames を経ずに、Lib の `IsTightFrame` をじかに使う）で、見出しは「Tight frames in 𝔞₀」。`TightFrames.lean` は尺度の定数と `IsResolutionProduct` が中心です（前回 #21）。
- どう直せそうか：① の主定理と `IsVacuumCombination` を Derivatives（たとえば `Derivatives/Size/`）に移すか、冒頭の説明に「① は UpperBound/Kernels にある」と書く。`norm_finMultiplier_eq_one` を Lib か Derivatives に下ろす。`Vacuum/Divisibility.lean` は「③ の主定理」と分かる名前にする。
- 確かさ：import と場所は確かめた。`norm_finMultiplier_eq_one` だけが使われているという点は名前の照合による推測。

#### B26. 粗い上界の数が、主張に一つずつ出る（h ≤ b への道）
- 型：F1
- 場所：`Derivatives/Vacuum/ShortVectors.lean:706`（`≤ 2 ^ P.q₀`）、`:726`（`≤ q₁ * 2 ^ q₀`）、`:746`（`‖quadGen d‖ ≤ d`）、`:760`（`≤ d ^ j * (q₁ * 2 ^ q₀)`）、`:774`（`ceilLogQ₁ s ≤ q₀ + 3 * s + 10`）、`:808`（`d ^ j ≤ exp (logB / 100)`）、`:826`（`h ≤ b`）
- 何が起きているか：h = q₁(1 + ∑ν_i) + t を `q₁(1 + q₁ f (d^j q₁ 2^{q₀})²) + 2d^j` で押さえ（:828–846 を開いて確かめた）、最後は `HasLogBound` の自動比較で `≤ b`。`3s + 10` は `log₂ q₁ = log₂ q₀ + (⌊log₃ s⌋ + 5) log₂ 3 + s` を丸めたもの、`1/100` は「b の小さい冪」ならよい数と読めます。`‖β‖ ≤ d` は実際の `√((d+1)/4)` よりずっと粗い上界です。
- どう直せそうか：数学として要るのは「h は q₁、f、d^j の多項式で、b より小さい」だけなので、`h ≤ b` 一つを表に出し、途中の数は証明の中（`private`）に入れる。
- 確かさ：主張はコードを読んで確かめた。3s+10 と 1/100 の由来は推測。

#### B27. そのほか小さいもの
- `Derivatives/Field/PrimeDecomposition.lean:143–154` `towerRoot5040`、`HasPrimitiveRoot5040`：5040（= 7! = 16·9·5·7）が型クラスと定義の名前に入っています。何のために 5040 乗根が要るかは、このフォルダからは読めません（クラスは Lib/Adelic/Adeles 側。見ていない）。F1。
- `PrimeDecomposition.lean:844` `natCast_eq_neg_one_of_star_eq`：結論は `(p : ZMod (2 ^ (s + 1))) = -1`。なぜ 2^{s+1} か（q₁ は 2^s·q₀ で 16 ∣ q₀）は主張から読めません。使うのは Reduction/Data/FieldsAndPlaces だけ（grep）。F1。
- `Derivatives/Field/ChosenPlaces.lean:245` `exists_char_hasWeight (a n : ℕ)`：一般の (a, n) で述べますが、使うのは (1, 0)（`chiZero`）と (0, 1)（`chiM`）だけです（grep）。F7。
- `ChosenPlaces.lean:113` `chosenLevelPrimeIndex`：「p₀ を含めば 0、さもなければ 1」。`_spec` と `isChosen_iff` のためだけの定義です。F7。
- `Derivatives/Vacuum/TightFrames.lean:752, 858`：単項式の指数が名無しの三つ組 `ℕ × ℕ × ℕ`（(r, t, u) = θ、σ²、G の指数。次数 r + 2t + 3u）。BoundAttained では `(c - e * 3, 0, e)`。F3（定義 `monomialDeg` は Lib 側で見ていない）。
- `Derivatives/Vacuum/IntegralVacuum.lean:404` `normPreservingAut`：`if h : (σ の K への制限) = 包含 then … else σ.trans starRingAut`。「σ か σ∘共役のどちらかは K を固定する」の場合分けを `dite` で定義にしたもの。F3、F7。
- `Derivatives/Vacuum/ShortVectors.lean:140` `QuadField.rationalPart`、`:163` `realIntegerCoord := ⌊z.re⌋`、`:232` `orbitSquaredLength := ⌊∑‖Φ τ y‖²⌋₊`、`:93` `pairedFrameLength := (M + t).toNat`：前回 #18 の通り。`_spec` の結論はそれぞれ `algebraMap ℚ _ (rationalPart a) = a`、`z = realIntegerCoord z`、`(orbitSquaredLength y : ℝ) = ∑ …`、`(L : ℤ) = M + t ∧ …` で、「切り捨てても等しい」を仮定つきで言い直す形です。F7、F8。
- `Derivatives/Field/PrimeDecomposition.lean:476` `@[simp] def frobElem`：定義に `@[simp]` が付き、補題では展開された形が出ます。`P.Φ s × ℤ` のモノイドの冪（前回 #15）。

## 3. 前回の報告（reduction-derivatives.md）への訂正・補足

### FormalGroup・Divisibility（分担 C）

- 前回 10：`IsChargeExponent` と `IsExemptPair` の関係はその通り。補足は C6（三定理の違いは結論の形。κ に限った仮定は唯一の外の使用者で捨てられている）と C20。
- 前回 11：`coveringCongruenceChoice_spec` の結論は `cost = deductionTerm ∧ (免除でない組は Covers)`（C13）。三つの数の文字は三組（C8）。
- 前回 14：仮定の形は四通り、定義の判定の軸は二つ（C17）。`predictedDivisibility` の `if p = d then 1/2 * …` は「場合分け」というより「v(π_d) × e = 0 の控除」（C1）。
- 前回 17：c_ϖ は `HasNormalForm` の定義そのものに入っている（C7）。`hY` の 5 回はその通りで、もとは Lib の `exists_scaled_formalParam` の第四成分。
- 前回 22：`integralCoeffSeries`／`integralCoefficients` に加えて `HasNormalForm.substFactor` の中にも同じ操作がある（C4）。`rescale_subst_linearSeries_eq_subst_smul`（Resolution、使うのは同じファイルの中だけ）、`rescale_subst_linearSeries`（ThetaProducts、`@[simp]`、Sharpness でも使う）、`rescale_subst_linearSeries_coe`（ThetaProducts の中だけ）という使われ方は grep で確かめた。`norm_jet_jetSeries_le_pow` は `norm_jet_jetSeries_le_one` を使って証明されている（:117）。

### Sharpness（分担 D）

- 前回 #8：x^42 の出どころは `(4 * D.m + 1) * D.halfGap ≤ D.x ^ 42`（LevelAndTwists:94）と確かめた（D3）。`halfGap` が r⁸ かどうかは見ていない。
- 前回 #9：6 は「1 + 4 + 0」（D1）。12 = 6 + 6 は `LeastValLE.add` 一回で、二つの 6 の役は場合ごとに違う（筋のまとめの表）。`e b i * 3 ≤ c i` の 3 は G = yθ³ の次数。
- 前回 #22 の最後の項（`exists_prod_rescale_rescale_thetaProd_eq` と `exists_scaledThetaProd_mem_mul_eq_one`）：D5。

### Field・Vacuum（分担 B）
まとめの段落はありません。補足は候補の中に「前回 #n」として書いてあります：前回 #2 → B2（`IsThetaProduct` が `IsResolutionProduct` の帰結を束ねただけ、という推測を証明で確かめた）、#12 → B4（`squareFrameVector_spec` の結論）、#14・#17 → B21、#18 → B27、#19 → B8・B9・B19、#20 → B11、#21 → B25、#22 → B16。

## 4. ファイルごとの読んだ範囲

### Appendix（分担 A）
すべて「証明を落とした抜き書き」で、定義・構造体・docstring・主張の全文を読みました。

| ファイル | 範囲 |
|---|---|
| `Appendix/DiscreteSeries/SteepParameters.lean` | 全部の主張を読んだ（`variable` 行 66–68 は元ファイルで確認） |
| `Appendix/DiscreteSeries/MinorSecondOrder.lean` | 全部の主張を読んだ |
| `Appendix/DiscreteSeries/OneMinor.lean` | 全部の主張を読んだ（`variable` の続きの行は抜き書きで切れている。P、k、Z、δ、ζ などの型は主張から読んだ） |
| `Appendix/DiscreteSeries/GaussianShape.lean` | 全部の主張を読んだ |
| `Appendix/DiscreteSeries/Localization.lean` | 全部の主張を読んだ |
| `Appendix/DiscreteSeries/Periods.lean` | 全部の主張を読んだ |
| `Appendix/DiscreteSeries/Positions.lean` | 全部の主張を読んだ |
| `Appendix/DiscreteSeries/StationaryPosition.lean` | 全部の主張を読んだ |
| `Appendix/DiscreteSeries/PositionGroup.lean` | 全部の主張を読んだ（`extendPositionUnitary` は定義の中の証明も含めて） |

読んでいないもの：9 ファイルの証明の本体すべて。Lib の `dsCoeff`、`flenstedJensen`、`weightMinors`、`coordProj`、`lowerMask`、`blockDiagPart`、`USign`、`inclMatrix`、`logOneAdd` の定義（Appendix 冒頭の説明に頼った）。Spanning・Determinant の利用箇所は、該当の主張と数行だけ。

### Derivatives：Field・Vacuum（分担 B）
- `Derivatives/Field/ChosenPlaces.lean`：全部の主張を読んだ（証明は読んでいない）。
- `Derivatives/Field/PrimeDecomposition.lean`：全部の主張を読んだ（証明は読んでいない）。
- `Derivatives/Field/WeilData.lean`：全部の主張を読んだ（証明は読んでいない）。
- `Derivatives/Vacuum/TightFrames.lean`：全部の主張を読んだ（証明は読んでいない）。
- `Derivatives/Vacuum/IntegralVacuum.lean`：全部の主張を読んだ。証明は :169–190（`exists_isThetaProduct`）の一部と :246–289（`vacuumBoundConst_spec`）を開いた。
- `Derivatives/Vacuum/Scale.lean`：全部の主張を読んだ。
- `Derivatives/Vacuum/JetIntegrality.lean`：全部の主張を読んだ。
- `Derivatives/Vacuum/ShortVectors.lean`：全部の主張を読んだ。証明は :828–846（`le_b_of_eq_dualResolutionFactor`）と :903–918（`levelFrame_spec`）を開いた。
- `Derivatives/Vacuum/StandardDataProducts.lean`：全部の主張を読んだ（証明は読んでいない）。
- `Derivatives/Vacuum/Divisibility.lean`：全部の主張を読んだ（証明は読んでいない）。
- フォルダの外で見たもの：`UpperBound/Kernels/JetConjugatesAndBounds.lean:665–700, 860–905`（① の主定理と `IsVacuumCombination`）、`Derivatives/Sharpness/BoundAttained.lean:170–195, 396–415`（6fb の出どころ）、`Lib/General/LinearAlgebra/PolarDecomposition.lean:102–114`（`IsTightFrame`）。Lib のほかの定義（`HasWeight`、`IsResolution`、`HasNormalForm`、`monomialDeg`、`IsJetConjugate`、`bigOmega`、`constantBound` など）は見ていません。

### Derivatives：FormalGroup・Divisibility（分担 C）
- `Derivatives/FormalGroup/FrobeniusCongruence.lean`：全部の主張を読んだ（証明は読んでいない）。
- `Derivatives/FormalGroup/Exponent.lean`：全部の主張を読んだ。証明は `exists_exponent_tsum` だけ。
- `Derivatives/FormalGroup/Resolution.lean`：全部の主張を読んだ。
- `Derivatives/FormalGroup/ThetaProducts.lean`：全部の主張を読んだ。証明は `exists_hasNormalForm` の後半だけ。
- `Derivatives/Divisibility/NormalForm.lean`：全部の主張を読んだ。
- `Derivatives/Divisibility/NullFrames.lean`：全部の主張を読んだ。`coveringCongruenceChoice_spec`、`exists_newDirection_dvd` の証明は読んでいない（三つの項と四種類の合同の対応は定義からの読み）。
- `Derivatives/Divisibility/Count.lean`：全部の主張を読んだ。証明は上に挙げた 6 個。
- `Derivatives/Vacuum/Divisibility.lean`：全部の主張を読んだ。証明は後半の三つ。
- 抜き書きで `variable` の続きの行が落ちていた所（Count:117, 132, 249, 568–569、ThetaProducts:375）は元ファイルで確かめた。
- 読めなかったもの：なし。ただし `primeNorm`、`boxes`、`WeylIndex`、`schur`、`nablaBasis`、`multiSeriesRing`、`standardData` の定義は見ておらず、docstring の説明による。

### Derivatives：Sharpness（分担 D）
- `Derivatives/Sharpness/OneCurve.lean`：全部の主張を読んだ（証明は読んでいない）。
- `Derivatives/Sharpness/LeastValuation.lean`：全部の主張を読んだ。証明は :509–564 だけ。
- `Derivatives/Sharpness/Couplings.lean`：全部の主張を読んだ（証明は読んでいない）。
- `Derivatives/Sharpness/NearPairs.lean`：全部の主張を読んだ（証明は :255–262 の一行だけ）。
- `Derivatives/Sharpness/Cases.lean`：全部の主張を読んだ。証明は :530–697。
- `Derivatives/Sharpness/BoundAttained.lean`：全部の主張を読んだ。証明は :184–451。
- 見ていないもの：`l₀`、`Modulus`、`modDatum`、`HasNormalForm`（分担 C が読んだ）、`multiSeriesRing`、`couplingSum`、`IsThetaFunction`、`Space.exists_fourier_coefficients` の定義。`UpperBound/Divisibility/JetExponent.lean`（③ と S_p の橋）。OneLift は ④ の使用箇所の 25 行だけ。
