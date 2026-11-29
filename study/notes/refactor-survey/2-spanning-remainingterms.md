# リファクタリング候補の調査 2：Spanning/RemainingTerms（残りの項 Γ* の評価）

対象：`grh-snapshot/src/New/Spanning/RemainingTerms/` の 23 ファイル（14,433 行）。
場所はすべて `Spanning/` からの相対パス。ソースは読んだだけで、書き換えていない。

読み方：全ファイルについて、モジュールの docstring、すべての `def`・`structure`・`abbrev`・`instance` の本体、
すべての `theorem`・`lemma`（`private` も含む）の docstring と主張を、証明を除いて機械的に抜き出して読んだ
（抜き出しは「`:=` で終わる行まで」。主張が `let …` で始まる 15 個は切れていたので、個別に結論まで読み直した）。
証明の本体は、数の出どころを確かめるために一部だけ読んだ（末尾の「読んだ範囲」を参照）。
「使われていない」という記述は、`New/` と `Lib/` 全体への名前の grep による。

---

## 1. 筋のまとめ

### 1.1 舞台と用語（定義から読み取ったもの）

- **空間と枠**。`S : Filling E 𝔰`。空間の基底は `e₁,…,e_ϱ`（等方）、`X₀` の基底（添字 `𝔰.κ`、`k = #κ`、正定値）、
  `z`（ノルム `-N`、`N = S.N` は素数）、`e*₁,…,e*_ϱ`。**枠** は `f = (e₁,…,e_ϱ,z)`（長さ `n = ϱ+1`）、
  `A = ⟨e₁,…,e_ϱ⟩`。`frameImage γ` が `γ f`、`S.frameProducts γ = Z` が `f` と `γ f` のエルミート積の行列、
  `D_l` がその首座小行列式（`leadingMinor`）。
- **類とブロック**。`c : S.Classes` は `U(X₀)(𝔸_f)` の二重剰余類、代表 `h_c`、格子 `Λ = h_c Λ₀`。
  **ブロック** は三つ組 `(c, s, c')`、`s ∈ S.ResidueGL`（レベル `M = p₀p₁` の上の剰余体の GL の積）。
  `S.termsOver c s c'` は「`h_c⁻¹ γ h_c'`（`translateByClassReps c c' γ`）が整で還元が `s`」となる有理元 `γ` の集合。
  `amplitudeSum side T c s c'` がブロックの振幅の和。
- **項 γ**。有理元 `γ ∈ S.G E` を二つの類 `c, c'` と一緒に見たもの（Data.lean:16）。
  **残りの項** `Γ* = S.remainingTerms`（Unfolding/TermStructure.lean:813）は
  「`𝗀(γ) ≠ 0`」または「`CharsAgree γ` かつ `𝗀(γ) = 0` かつ `A ≠ γA`」。
- **判別式（二つの意味）**。(a) `𝗀(γ) = S.termDisc γ = |D_{ϱ+1}|² − N²|D_ϱ|²`（「二つの枠の判別式」）、
  `termDiscNorm γ = ∏_v |𝗀(γ)|_v`。(b) 格子の判別式 `discriminant r L = √[det BᴴB]`（`[·] = genIndex`）。
  対の判別式 `pairDiscriminant c c' γ γ'` は (b) の意味で、共通格子 `L₁₂` の判別式。
- **胞体の階数**。`S.HasCellRank j γ`（Unfolding/Terms.lean:118、`j : Fin (ϱ+2)`）の 3 条件：
  `NormOnePairOccursFrom j γ`（添字 `≥ j` の各所で `f` と `γf` の旗がベクトルを共有し、先頭係数が `c, 1`、`c c̄ = 1`）、
  `D_j ≠ 0`、`ϱ < j ↔ 𝗀(γ) ≠ 0`。高々一つ（`HasCellRank.unique`）。`min ϱ j = rk A/(A ∩ γA)`。
  `S.cellRank γ` は「その `j`、無ければ 0」（Data.lean:87）。
- **リンク**。`link γ ⊂ (X₀ ⊕ Ez)²`：`t ⊥ A, γA` に対する（`t` の類、`γ⁻¹t` の類）の対の空間（次元 `k+1`）。
  正の空間 `X₀ ⊥ Ez⁺`（`z⁺` のノルム `N`）の等長 `Υ_γ = linkIsometry γ` のグラフ。
  `S.linkForm = diag(T, −T)` はリンクの上で 0（`gram_linkForm_eq_zero_of_le_link`）、
  `S.linkMetric` は正の形式で、リンクの上では「源」`linkSource` の `positiveGram` に等しい。
  `linkCorank γ γ' = c⁺ = k + 1 − dim(link γ ∩ link γ')`。
  `commonLink γ γ' ⊂ X₀`：両方のリンクに入る対 `(x, y)`（どちらも `z` に直交）の第一成分。
- **項の格子と共通格子**。`termLattice c c' γ = L_γ`：`v ∈ Λ ∩ X₀` で、`v + M(Λ ∩ A)` のどれかが `γ` の枠に直交するもの。
  `commonPart = sat(commonLink) ∩ L_γ`、`pairLattice = L₁₂ = sat(commonLink) ∩ L_γ ∩ L_γ'`。
  docstring には `L¹`（`Λ` の `A, γA` に直交する元のリンクでの像）と `L⁺_γ`（その中で `A` 成分が `M` で割れるもの）
  が出てくるが、**どちらも対象としての定義は無く**、述語 `HasIntegralLifts`・`HasLevelLifts` だけがある（候補 9）。
- **ゲージ**。`minorNorm j γ = |Nm D_j| / N^{2f·[j=ϱ+1]}`、
  `minorGauge = 𝗀♯ = |Nm δ_*| / (i_γ i'_γ N^f) = N^f·minorNorm / (i_γ i'_γ)`（`i_γ = isotropicRowsIndex`）、
  `maxGauge = max(𝗀♯, Nm 𝗀)`、`levelGauge = 𝗀* = M^{2·min(ϱ,j)·f} · maxGauge`。
- **近い項**。`S.IsNear γ`：ある無限点 `y` で `y` と `γ⁻¹y` が共に `boxedPoints`（reduced かつ各無限素点で
  `besselLength ≤ b^{6n+2}`）。`IsNearRepresentative` はさらに軌道 `U⁰_c γ U⁰_c'` の選ばれた代表。
- **枠の集合と動き**。「動き」は `S.classUnipotent₀ c`（レベル `M` の、枠を固定する冪単元）。
  `IsFrameSet c B`：近い項の集合で、枠が動きを法として相異なるもの。
- **格子の余階数**。`L ⊂ Λ ∩ X₀` の階数 `r` に対し `l = k − r`。`L₁₂` では `l = k − dim commonLink ≤ c⁺ + [j=ϱ+1]`
  （`le_finrank_commonLink_add`）。リンクの余階数 `c⁺` とは別物（候補 30）。
- **定数**。`b = S.b`、`τ = tailScale = b^{kf/4}`（`τ⁴ = b^{kf}`）、`ν = unipotentCovolume`、
  `𝒟_main = mainSecondMoment`、`𝒟_id = identitySecondMoment`、
  `D_j = cellRankSecondMoment j`（頂上で `𝒟_main`、それ以外 `𝒟_id/τ¹⁶`）、
  `n_p = pairCountScale = #R̄₀ · n_X / N^{kf}`、`discriminantBound = b^{n³f}`。

### 1.2 四つの主定理と渡し方

**Size**（Size.lean:749 `enorm_amplitudeSum_le_tsum_termSize`）。`T ⊆ Γ*` が両側の冪単群で安定なら

    ‖amplitudeSum .cut T c s c'‖ ≤ ∑_{γ ∈ nearRepresentativesOver T c s c'} ν · termSize c c' γ

`termSize c c' γ = orbitBound j (maxGauge j c c' γ)`（`j = cellRank γ`）`= τ² √(D_j / (n_p · (𝗀*)^k))`。
中身は二通り：`Nm 𝗀` が大きい頂上の項は開胞体の評価（`enorm_integral_besselKernel_le`、`prod_pairingBoundSq_le`、
`enorm_amplitudeSum_le_orbitBound_top`）、それ以外は Schur の判定法（`tsum_amplitudeMajorant_orbit_le`）。

**Gain**（Gain.lean:830 `pairDiscriminant_sq_le`）。`s` が agree し、`γ, γ' ∈ termsOver c s c'` が階数 `j, j'` を持ち、
`x ≤ meetNorm s` のとき

    (pairDiscriminant · x')² ≤ (2/M)^{2 c⁺ f} · 𝗀*(γ) · 𝗀*(γ')     （x' = x：j が頂上かつ c⁺ = 0 のとき。他は 1）

三段：合同（`LinkSplitting.one_le_mul_linkDiscSq`、`(M/2)^{4 i f}` の得）、切断（`nonempty_linkSplitting`）、
指数（`submoduleIndex_pairLattice_dvd_torsionIndex`）。別に `IsNear.levelGauge_le`：近い項では `𝗀* ≤ b^{n³f}`。

**Count**（Count.lean:203 `sum_pairDiscriminant_inv_le`）。`l ≤ n³` のとき

    ∑_{c,c'} ∑_{近い対、L₁₂ の余階数 l、disc ≤ b^{n³f}} (disc L₁₂)^{−k} ≤ τ^{l+2} · n_p

中身：対をラベル `t` と共通格子に送る。一つの格子・ラベルの上の項は `b^{2000 n⁶ (l+1) f}` 個以下
（FramesOverLattice.lean:607、三回の仕分け）で、対なので二乗して `≤ τ`。格子についての和は
`∑_c ∑_L (disc L)^{−k} ≤ n_X / N^{kf} · τ^{l+1}`（LatticesOfCorank.lean:778 `sum_discriminant_inv_le`）。

**Sum**（Sum.lean:252 `sum_termSize_mul_le`）。各対に `η > 0, D` があって
`(d η)² ≤ 𝗀*𝗀*'`、`D_j, D_{j'} ≤ D`、`τ^{l+6} D η^{−k} ≤ B` なら、`∑ termSize·termSize ≤ τ B`。

渡し方（指数の勘定）：
Size から `termSize·termSize' ≤ τ⁴ D / (n_p (𝗀*𝗀*')^{k/2})`、Gain から `(𝗀*𝗀*')^{k/2} ≥ (dη)^k`、
Count から `∑ d^{−k} ≤ τ^{l+2} n_p`（`n_p` が打ち消す）で `τ^{l+6} D η^{−k}`、余階数の種類が `n³+1 ≤ τ` で `τB`。
- リンクが違う対（`c⁺ = i ≥ 1`）：`η = (M/2)^{if}`、`D = 𝒟_main`、`l ≤ i+1`、`B = 𝒟_id/τ¹⁰`
  （`pow_mul_mainSecondMoment_div_le`）。
- リンクが同じで `𝗀 = 0`：`η = 1`、`D = 𝒟_id/τ¹⁶`、`l = 0`、`B = 𝒟_id/τ¹⁰`。
  以上で `sum_termSize_mul_not_inSameLinkClass_le`：`≤ 𝒟_id / b^{kf}`（`τ·τ^{−10} = τ^{−9} ≤ τ^{−4}`）。
- リンクが同じで `𝗀 ≠ 0`：`η = z`、`D = 𝒟_main`、`l ≤ 1`、`B = τ⁷𝒟_main/z^k`。
  `sum_termSize_mul_inSameLinkClass_le`：`≤ (b^{2f}/z)^k 𝒟_main`（`τ⁸ = b^{2kf}`）。

### 1.3 出口の定理

- `secondMoment_remainingTerms_le`（Sum.lean:686）：`linkSecondMoment {𝗀 ≠ 0} Ω ≤ w ν²` ならば
  `secondMoment (amplitudeSum .cut Γ*) Ω ≤ w + 𝒟_id / b^{kf}`。
  つまり「`𝗀 ≠ 0` の項をリンクごとにまとめた二乗和」だけが残り、ほかの対はすべて `b^{−kf}𝒟_id` に入る。
- `linkSecondMoment_le_of_le_meetNorm`（Sum.lean:763）：`Ω` の各 `s` で `z ≤ meetNorm s`（`z ≠ 0`）ならば
  `linkSecondMoment {𝗀 ≠ 0} Ω ≤ (b^{2f}/z)^k 𝒟_main ν²`。
  枠と `s` による像が法 `p` で交わる素点が多いほど小さい。
- 使う側：`Unfolding/SquareExpansion.lean:595, 698`、`Unfolding/MomentBounds.lean:244`。
  `linkSecondMoment` のもう一つの評価は `MainTerm/EnergyEstimate.lean:661`（`linkSecondMoment_isOpenElement_le`）。
  切る前後の差は `secondMoment_sub_cut_le`（Size.lean:188、`≤ b⁻⁴⁰ 𝒟_id`）。

### 1.4 Siegel の補題と Schur の判定法の使われ方

- **Siegel**：`siegel_lemma`（SiegelLemma.lean:524、余次元 `s` の部分空間は `s` 本の短い格子ベクトルの直交）
  → `exists_inv_sublatticeDiscriminant_pow_le_prod`（:594）→ 高さゼータ `tsum_sublatticeDiscriminant_inv_le`（:634、
  `∑_T (d T)^{−(k+1)} ≤ (200 f k rd)^{f(k+1)s}`）→ `LatticesOfCorank.lean:601 sum_tsum_discWeightIfRowVanishes_le`
  → `sum_discriminant_inv_le` → Count。使われるのはこの一本の道だけ。
  もう一つの道具は部分格子のゼータ `IsLatticeOfRank.tsum_submoduleIndex_inv_pow_le`（Discriminants.lean:772、Hey の公式の代わり）。
- **Schur**：`amplitudeMajorant_sq_le`（SchurTest.lean:110、重み `ν^{−(k+i)}` 付きの Cauchy–Schwarz）、
  `lintegral_boxCutoff_le_of_average`（:255、段階積分）、一つの実素点での核 `RealPlace.volumeRatioMajorant_spec`
  （OneRealPlace.lean:959）、軌道について `tsum_schurIntegral_le`（SchurOrbit.lean:856）→
  `sq_tsum_amplitudeMajorant_doubleCoset_le`（:931）→ `tsum_amplitudeMajorant_orbit_le`（:1018）→
  `Size.lean:592 enorm_amplitudeSum_le_of_termDiscNorm_le` → Size。
  格子への還元に `exists_isAddFundamentalDomain_columnLattice`（ColumnLattice.lean:257、余体積 `≥ 1`）を使う。

---

## 2. 候補（重要と思う順）

確かさの印：【確】＝定義や主張を読んで確かめた／【証】＝証明も読んで確かめた／【grep】＝名前の検索による／【推】＝名前や docstring からの推測。

### 1. 〔F1〕`τ = tailScale` の指数の勘定が、主張の中に数として散らばっている
- 場所：OrbitSize.lean:54 `cellRankSecondMoment`（`/ S.tailScale ^ 16`）、:62 `orbitBound`（`tailScale ^ 2`）、
  Count.lean:203（`tailScale ^ (l + 2)`）、LatticesOfCorank.lean:778（`tailScale ^ (l + 1)`）、
  Sum.lean:161（`tailScale ^ 4`）、:219・:261（`+ 6`）、:221（`+ 2`）、:341（`tailScale ^ 10`）、
  SchurOrbit.lean:977（`tailScale ^ 8 / (tailScale ^ 32) ^ min ϱ j`）、:860（`tailScale ^ 2`）。
- 何が起きているか：`τ` は「失ってよい量の単位」で、各段が何個使うかが数で書かれている。出どころは
  `6 = 4 + 2`（Size の `τ²` が二つ＝4、Count の `τ^{l+2}` の 2）、`l+2 = (l+1) + 1`（格子の和と、枠の数の二乗）、
  `16 = 6 + 10`（同じリンク・`𝗀=0` の場合に `τ⁶·𝒟_id/τ¹⁶ = 𝒟_id/τ¹⁰` とするため）、
  `10`：`τ·τ^{−10} = τ^{−9} ≤ τ^{−4} = b^{−kf}`（9 は余り）、`8`：`#BesselCoord ≤ b^{2kf} = τ⁸`、
  `32`：`(b⁴)^{ikf}` の二乗 `= τ^{32 i}`。
- どう直せそうか：`Budget` のような名前の付いた指数（`sizeLoss := 2`、`countLoss l := l + 2`、`rankLoss := 16` など）にして、
  Sum の `h_budget` を「Size の損 × 2 ＋ Count の損」の形で書く。`cellRankSecondMoment` の 16 は「下の階数の得」として名前を付ける。
- 確かさ：【証】（Sum.lean:264–311, 339–451、SchurOrbit.lean:976–1058 の証明を読んだ）。

### 2. 〔F1〕箱と切断の半径 `b^26 → b^27 → b^(6n+2) → b^(37n) → b^(7n) → b^(46n²) → b^(134n) → b^(182n²) → b^(366n⁴f) → b^(2000n⁶(l+1)f) → b^(10⁵n⁹f)` の積み上がり
- 場所と出どころ：
  - `b^26`：Unfolding/Setup.lean:417 `residueDomain`、:429 `IsResidueDomain.norm_le`、Box.lean:290。
    出どころ `M·(2f)²·|ϖ| ≤ b^23·b²·b`（Box.lean:158 のコメントと calc）。
  - `b^27`：Box.lean:309 `IsResidueDomain.mem_frameBox`。`(ϱ+1)·b^26 ≤ b·b^26`。
  - `b^(6n+2)`：Bessel/Basic.lean:875 `InCut`。このフォルダでは SchurOrbit.lean:218 `kernelBound` に
    `(S.b ^ (6 * 𝔰.n + 2))` と直書き、docstring に多数。
  - `b^(37n)`：Unfolding/Setup.lean:400 `frameBoxRadius`。`27 + (6n+2) ≤ 37n`（Box.lean:346、`lia`、余裕あり）。
  - `b^(7n)`：FrameCount.lean:201。`6n+2 ≤ 7n` に弱めたもの（FrameCount.lean:437）。同じ「切断の半径」が二つの数で出る。
  - `b^(46n²)`：FrameCount.lean:202。`1 + (2 + 7n + 37n)ϱ + 7n ≤ 46n²`（:222）。
  - `b^(23ϱ)`：FrameCount.lean:272。`|κ_v| ≤ b^23` から。
  - `b^((2+134n)ϱ)`：FrameCount.lean:317。134n は `IsNear.norm_frameProducts_le`（Unfolding 側、出どころは未確認）。
  - `b^(182n²)`：FrameCount.lean:407。`46n² + (2+134n)ϱ + (1 + 23ϱ + 37n) ≤ 182n²`（:452）。
  - `b^(366n⁴f)`：FramesOverLattice.lean:223 ほか 5 か所。`(1 + 2b^{182n²})^{2·ϱ·n·f} ≤ b^{183n²·2ϱnf}` と思われる【推】。
  - `b^(2n³f)`：FrameParts.lean:670, 704。`b^(270n²f)`（OrbitSize.lean:84）、`b^(270n³f)`（FramesOverLattice.lean:159）：出どころ未確認。
  - `b^((366n⁴ + 2n³(ϱ + ln + nϱ))f)`：FramesOverLattice.lean:512（private）→ `b^(2000n⁶(l+1)f)`：:552, :613。
  - `b^(10⁵n⁹f) ≤ τ`：Count.lean:57 `two_mul_count_exponent_le`、LatticesOfCorank.lean:675。
- 何が起きているか：「入力の半径が `ρ, θ` なら出力は式で」という形になっているのは OneRealPlace（候補 3）だけで、
  ほかは各補題が具体的な指数を持ち、次の補題がそれを足して丸めている。
- どう直せそうか：`norm_coeff_le_norm_sum_frameVector` などを「`y ∈ frameBox ρ`、`besselLength y ≤ θ` なら係数は
  `C(ρ, θ)` 倍以下」と半径を引数にして述べ、`b` の冪への代入は最後の一か所（FramesOverLattice の private 補題）に集める。
  `frameBoxRadius` と並べて `cutRadius := b^(6n+2)`、`residueRadius := b^26` を置く。
- 確かさ：【証】（Box.lean:152–348、FrameCount.lean:185–455）。366・270・134 は【推】／未確認。

### 3. 〔F1 の良い例との対比〕OneRealPlace は半径 `ρ, θ` を引数にしている。SchurOrbit の `kernelBound` で数に戻る
- 場所：OneRealPlace.lean:959 `volumeRatioMajorant_spec`（`∫φ ≤ (2ρ²)^{(i+1)i} (2^{i+1} θ^{2(j−i)})^k / |δ|^{k+i}`）、
  SchurOrbit.lean:215 `kernelBound`（`ρ := frameBoxRadius`、`θ := b^(6n+2)` を代入した式を定義にしている）、
  :713 `kernelBound_le`（`(b^13/M²)^i` が現れる）、:778, :856, :931（`(S.b ^ 13 / S.M ^ 2) ^ (min 𝔰.ϱ j * 𝔰.k * numInfPlaces E)` が 4 回）、
  :1004 `b_pow_div_M_sq_le`（`b^19 ≤ M` から `b^13/M² ≤ 1/(b⁴M)`）。
- 何が起きているか：`b^13` は `kernelBound_le` の証明の中で生まれる丸めで（出どころは証明を読んでいない）、
  その後の三つの主張に同じ式がくり返される。最後に `b⁴` と `M` に分けて使われる。
- どう直せそうか：`kernelBound` を `ρ, θ` の関数のまま持ち、`(b^13/M²)^{ikf}` に名前（「レベルによる得」）を付ける。
- 確かさ：【確】。`b^13` の出どころは未確認。

### 4. 〔F4〕`LinkSplitting`：選ぶデータ・条件・結論の不等式が一つの構造体に入っている
- 場所：Cut.lean:456（`structure LinkSplitting (c c' j x γ γ' i)`、`Type` 値、`Nonempty` で使う）。
- フィールド 13：
  - 選ぶもの 5：`CommonIndex`（型）＋ `fintypeCommonIndex`、`commonCols`、`complCols`、`complLattice`、`complShear`。
  - 条件 5：`colSpan_common`、`colSpan_compl_le`、`eq_zero_of_mulVec_mem`、`colSpan_fromCols`、`hasIntegralLifts`。
  - 結論 2：`isLatticeOfRank_commonPart`（`commonPart c c' γ γ'` が格子であること。**選んだデータに全く依らない**）、
    `discriminant_sq_mul_le`（`(t·d·x)²·D ≤ 𝗀*²`。これが定理 `nonempty_linkSplitting` の中身）。
  - 引数 `j`・`x` は最後の不等式にしか現れない。`i` はいつも `linkCorank γ γ'`。
- どう直せそうか：「リンクの分割」（データ 5＋条件 5）と、「分割の補空間の格子の判別式についての不等式」（定理）と、
  「`commonPart` は格子」（別の補題）に分ける。`eq_zero_of_mulVec_mem` と `colSpan_compl_le` は
  `IsKernelExtension` と同じく「補空間の基底」という一つの述語にできる。
- 確かさ：【確】。

### 5. 〔F4〕`IsLabelledPair`：6 フィールドのうち 4 つは定義や別の定理から決まる
- 場所：Count.lean:67。
- 内訳：条件 2（`isNearTermAt_left/right`）。決まるもの 4：`le_termLattice_left/right`（`pairLattice` の定義
  `sat ⊓ (L_γ ⊓ L_γ')` から `inf_le`）、`le_classLatticeX₀`（`termLattice ≤ classLatticeX₀` から）、
  `isLatticeOfRank`（定理 `isLatticeOfRank_pairLattice`、Gain.lean:788）。
- 何が起きているか：`residueBlockLabel_spec`（Count.lean:94）の結論を束ねるための構造体。
- どう直せそうか：構造体をやめ、「対のラベルは `residueBlockLabel s`」＋既存の補題 3 つで書く。
- 確かさ：【確】（`pairLattice` の定義 Data.lean:64 と照合）。

### 6. 〔F4〕そのほかの構造体の内訳（全部）
- `IsKernelExtension`（SiegelLemma.lean:85、6 フィールド）：条件 3（`hasLeftInv`、`colSpan_fromCols`、`mul_eq_zero`）。
  残り 3 は決まる：`finrank_eq`（`s = dim(L ⊓ ker A)`、列の数は決まる）、`colSpan_le`（`colSpan_fromCols` から）、
  `eq_zero_of_mulVec_mem`（`fromCols x y` の左逆から）。【確】（導出は読んだだけで、Lean では確かめていない）
- `IsOrthogonalLift`（OrthogonalLifts.lean:67、3 フィールド）：`u` についての条件 3（`orthogonal`、`linkMatrix_mul`、`dual`）。
  過不足なし。ただし「`u` の前半の列は `I = A ∩ γA` の基底」という一番大事な性質はフィールドでも補題名でもなく、
  docstring と `toCols₁_eq_fromRows` などから読むしかない。【確】
- `IsFrameSet`（FramesOverLattice.lean:126、3 フィールド）：条件 3（`near`、`termsOver_spec`、`separated`）。
  `termsOver_spec` は `frameTermReduction`（`if … then reduction else 1`）で書かれている（候補 14）。【確】
- `IsLift`（FrameParts.lean:359、2 フィールド）：`w` についての条件 2。過不足なし。【確】
- `RealPlace.IsNegativeBasis`（OneRealPlace.lean:371、3 フィールド）：条件 3。過不足なし。【確】
- `RealPlace.IsTriangularBasis`（OneRealPlace.lean:461、5 フィールド、引数 `(y, Z, ω, L)`）：
  `ω` と `L` は互いに決まる（`L = subframeColsᴴ J₁ ω`：:539、`ω = triangularFrameBasis y Z L`：:480）。
  条件 `J₁_mul`、`gram_eq_neg_one`、`products_eq`、`triangular`、`det_ne_zero`。
  「`L` を選ぶ（Gram–Schmidt）と `ω` が決まる」と読めるのは `exists_triangularFrameChange` を見てから。【確】
- 外で定義され、ここで使うもの：`HasCellRank`（3 条件）、`IsResidueDomain`（3、うち `add_mem_spec` は `residueShift` 経由：候補 14）。
- 述語（`def … : Prop`）：`HasIntegralLifts`、`HasLevelLifts`（候補 9）、`IsNearRepresentative`、`IsNearTermAt`、
  `IsNearRepresentativeAtCellRank`、`IsNearPairOverAgreeingBlock`、`nearRepresentativesOver`、`boundedDiscNearPairs`（候補 8）、
  `IsLatticeOfRank`、`IsLatticeTranslate`、`RowVanishesModPiN`、`InverseRowsCongruent`、`InSameLinkClass`。

### 7. 〔F3・F7〕`cellRank`：「無ければ 0」。しかも 0 は意味のある階数
- 場所：Data.lean:87（`if h : ranks.Nonempty then ranks.min' h else 0`）、使う所 Size.lean:733–793、Sum 全体。
- 何が起きているか：`HasCellRank` は高々一つ（`unique`）なので `min'` は一点集合の最小。
  既定値 0 は「すべての添字で旗がベクトルを共有する」という実在の階数で、Size ではわざわざ
  `h_not_rank_zero : ¬S.HasCellRank 0 γ` を仮定し、SchurOrbit では `hj : j ≠ 0` を仮定する。
  Size.lean:763 の証明は `cellRank` の `if` を開いて安定性を示している。
- どう直せそうか：`cellRank? : Option (Fin (ϱ+2))`、または `Γ*` の元に対する関数 `cellRank (hγ : γ ∈ remainingTerms)`
  （`hasCellRank_cellRank_of_mem` が存在を保証）。「階数 0 は `Γ*` に無い」を一つの補題として前に出す。
- 確かさ：【証】（Size.lean:752–793）。

### 8. 〔F5・F6〕「数える項」の述語が 6 通りあり、「階数を持つ」「ブロックの `s`」の書き方がそれぞれ違う
- 場所：BorderedDeterminant.lean:459 `IsNearRepresentative`、:467 `IsNearTermAt c t p`（`∃ j, HasCellRank j` と、
  `∃ s, … ∧ (groupEquivQuotientProdSubgroup s).2 = t`）、Data.lean:94 `IsNearRepresentativeAtCellRank`
  （`HasCellRank (cellRank γ) γ`）、:99 `IsNearPairOverAgreeingBlock`（`∃ s, Agrees s ∧ …`）、
  :109 `nearRepresentativesOver T c s c'`、Count.lean:124 `boundedDiscNearPairs`、FramesOverLattice.lean:126 `IsFrameSet`、
  Count.lean:67 `IsLabelledPair`。
- 何が起きているか：どれも「近い・代表・階数を持つ・ブロックの上」の組合せ。項 `γ` と `(c, c')` からブロックの `s` は
  決まる（`eq_of_mem_termsOver`、Sum.lean:61）のに、毎回 `∃ s` で書かれる。その「決まる `s`」を与える関数
  `frameTermReduction`（FramesOverLattice.lean:111）は `IsFrameSet` 専用になっている。
  ラベルも `residueBlockLabel s`（Count.lean:83）と `IsNearTermAt` の中の同じ式とで二重。
  名前 `IsNearTermAt` の「At」はラベル `t` のこと（FrameCount.lean:123 の docstring では "position t"）。
- どう直せそうか：`blockReduction c c' γ`（項の還元）と `label := residueBlockLabel ∘ blockReduction` を一つ決め、
  「数える項」を一つの構造体（near、representative、hasCellRank、over、agrees）にして、ほかはその部分集合として書く。
- 確かさ：【確】。

### 9. 〔F2・F7〕格子 `L¹`・`L⁺_γ` が対象として定義されず、「基底 `e` が存在する」でしか述べられない
- 場所：BorderedDeterminant.lean:207 `HasIntegralLifts`、LinkLattice.lean:503 `HasLevelLifts`
  （どちらも `∃ ρ : Type, ∃ (_ : Fintype ρ) (t) (w), …`：**型についての存在**）、
  LinkLattice.lean:345 `exists_lifts_linkDiscSq_le`、:799 `exists_hasLevelLifts_linkDiscSq_le`
  （`∃ e : GL τ (𝔸f E), HasLevelLifts c γ (v e) ∧ t² · linkDiscSq v e ≤ (M^{2if} 𝗀♯ / N^f)²`）。
- 何が起きているか：docstring は「`L⁺_γ` の判別式は高々…」と言うが、主張は「列が `L⁺_γ` に入る基底 `v e` があり、
  その格子の判別式が高々…」。`L⁺_γ` 自身の判別式は現れない（部分格子なら判別式は大きくなるので、主張としては弱い側）。
  二つの述語は一節（`M` で割れる）だけ違う同じ形。
- どう直せそうか：`linkLattice c γ`、`levelLinkLattice c γ : Submodule (Ô E) …` を定義し、
  `HasLevelLifts m ↔ 列が levelLinkLattice に入る` とする。主定理は「`levelLinkLattice` の中に、判別式が…以下の
  満階数の部分格子がある」と述べる。`HasLevelLifts` は `HasIntegralLifts ∧ 追加条件` の形にする。
- 確かさ：【確】。

### 10. 〔F1・F3〕`maxGauge` と「`Nm𝗀 ⊔ N^f·minorNorm`」「二つの指数で割る」が、定義と別の形で何度も書かれる
- 場所：BorderedDeterminant.lean:451 `maxGauge := max (minorGauge) (termDiscNorm)`、:784 `maxGauge_eq`
  （`= (termDiscNorm ⊔ N^f·minorNorm) / (i·i')`）、Cut.lean:217, :268（`(S.termDiscNorm γ ⊔ S.N ^ numInfPlaces E * S.minorNorm j γ) ^ 2`）、
  Gain.lean:377・:830・:871、Cut.lean:547 の docstring（同じ説明文が 4 回）。
- 何が起きているか：定義は `max(𝗀♯, Nm𝗀)` で、`𝗀♯` だけが指数で割られている。`maxGauge_eq` は両方を割った形。
  二つが一致するのは「`Nm𝗀 ≠ 0` は頂上のときだけで、頂上では指数が 1」（`isotropicRowsIndex_top`）だから。
  読む人には、定義の形と使う形のどちらが本物か分からない。
- どう直せそうか：`rawGauge j γ := termDiscNorm γ ⊔ N^f * minorNorm j γ`（類に依らない）と
  `indexProduct j c c' γ` を定義し、`maxGauge := rawGauge / indexProduct` を定義にする。
- 確かさ：【確】（一致の理由は `maxGauge_eq` の docstring と `isotropicRowsIndex_top` からの読み取り。証明は読んでいない）。

### 11. 〔F5〕`levelGauge` の因子 `M^{2·min(ϱ,j)·f}` が `orbitBound` の中にも入っている
- 場所：Data.lean:78 `levelGauge := S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) * S.maxGauge j c c' γ`、
  OrbitSize.lean:62 `orbitBound j x := τ² √(D_j / (n_p (S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) * x) ^ k))`、
  Data.lean:104 `termSize := orbitBound (cellRank γ) (maxGauge …)`、Sum.lean:161 `termSize_sq_le`（`levelGauge` で書き直す）。
  同じ因子は LinkLattice.lean:603, :755, :799 にも直書き。
- 何が起きているか：Size は `maxGauge` を渡し、Gain は `levelGauge` で述べ、Sum が両者をつなぐ。
  Data の docstring は「`termSize` はゲージ `maxGauge` での `orbitBound`」、Sum の docstring は「`G = levelGauge`」。
- どう直せそうか：`orbitBound j g := τ² √(D_j / (n_p g^k))` として `g` に `levelGauge` を渡す。
  `levelFactor j := M^{2·min(ϱ,j)·f}` に名前を付ける。
- 確かさ：【確】。

### 12. 〔F3〕頂上かどうか・`min ϱ j` を、切り捨ての引き算や `if` や `x ≠ 1 →` で選んでいる
- 場所：`S.N ^ (2 * (j - 𝔰.ϱ) * numInfPlaces E)`（BorderedDeterminant.lean:425 `minorNorm`）、
  `r ≤ 1 + (j - 𝔰.ϱ)`（Cut.lean:213, :260）、`+ (1 + (j - 𝔰.ϱ))`（Cut.lean:498）、`+ (j - 𝔰.ϱ)`（Gain.lean:79）、
  `S.N ^ (j - 𝔰.ϱ)`（SchurOrbit.lean:717）、`θ ^ (2 * (j - i))`（OneRealPlace.lean:918, :968、SchurOrbit.lean:218）、
  `if 𝔰.ϱ < j then … else …`（OrbitSize.lean:55）、`(if 𝔰.ϱ < j ∧ S.linkCorank γ γ' = 0 then x else 1 : ℕ)`
  （Gain.lean:385, :834）、`min 𝔰.ϱ j`（orbitBound、levelGauge、SchurOrbit 全体で 30 回以上、型 `Fin (min 𝔰.ϱ j)` にも）。
  さらに「場合の旗」としての `x ≠ 1 →`：Cut.lean:168 `hρ : x ≠ 1 → ρ.Bijective`、:261 `hr_eq : x ≠ 1 → r = 2`、
  :550 `h_top : x ≠ 1 → 𝔰.ϱ < j`、`h_corank : x ≠ 1 → S.linkCorank γ γ' = 0`。
- 何が起きているか：`j - ϱ`（ℕ の引き算）が「頂上なら 1、そうでなければ 0」の指示関数になっている。
  「得 `x` が使えるのは頂上でリンクが等しいときだけ」が、`x ≠ 1 → …` の仮定二つと `if … then x else 1` の二通りで書かれる。
- どう直せそうか：`CellRank` に `isTop : Prop`／`topExcess : ℕ`（0 か 1）と `isotropicRank := min ϱ j` を持たせる。
  得は `meetGain s j γ γ' : ℕ`（条件を満たさなければ 1）として定義し、`x ≤ meetGain …` 一つで述べる。
- 確かさ：【確】。

### 13. 〔F1〕`secondMoment_sub_cut_le` の `b⁻⁴⁰` と、尾の `b^(−k³f)`
- 場所：Size.lean:132（`ν · (b^(k³f))⁻¹ / 2`）、:160 `card_residueGL_mul_b_pow_le`（`#ResidueGL · b^40 ≤ (2 b^{k³f})²`）、
  :190（`(S.b ^ 40)⁻¹ * S.identitySecondMoment`）、OrbitSize.lean:121（`(b^(k³f))⁻¹ ≤ orbitBound ⊤ …`）。
  使う側 Unfolding/SquareExpansion.lean:593–607（`b⁻⁴⁰ → b⁻²⁰√𝒟_id`、さらに `b^{−kf}` を `forty_le_k_mul_numInfPlaces` で `b⁻⁴⁰` に弱める）。
- 何が起きているか：40 は `#ResidueGL · b^40 ≤ 4b^{2k³f}` が成り立つように選んだ数で、数学的な意味は無い。
  `b^{−k³f}` は切る前後の差（尾）の大きさで、3 か所に同じ式。
- どう直せそうか：`tailBound := b^(k³f)` に名前を付け、「尾が `ε` なら二次モーメントの差は `#ResidueGL · (ε/2)²` 以下」の形で述べる。
- 確かさ：【確】（主張と SquareExpansion の calc）。

### 14. 〔F7〕存在の主張を「式＋`_spec`」「最小」「`out`」に置き換えた定義（一覧）
- 定義が証明の都合で決まっているもの：
  - `cellRank`（Data.lean:87、最小、無ければ 0）：候補 7。
  - `discriminant r L := sInf {d | ∃ x a, …}`（Discriminants.lean:336）：格子でなければ 0。`r` は `L` から決まるのに引数。
    docstring も「Rewritten as the infimum of all presentation values」。
  - `frameTermReduction`（FramesOverLattice.lean:111、`if h : … then reduction … else 1`）と
    `IsFrameSet.termsOver_spec`（:131）：元は「`∃ s, p.2 ∈ termsOver c s p.1`」。
  - `residueDomain := orbitMinima …`（Setup.lean:410–418、実数への埋め込みで最小の点）と `orbitMinima_spec`（Box.lean:45）、
    `IsResidueDomain.add_mem_spec`（`residueShift` は `finsum`）。「代表系」という意味が定義から読めない。
  - `sublatticeBasis`（SiegelLemma.lean:163、`Nonempty.some` で選ぶ部分型、性質に `∃ y a` を含む）。
  - `extraColumns`（Discriminants.lean:433、`Quotient.out`）、`intSumEmbeddingRe := ⌊∑ re⌋`（ColumnLattice.lean:187、
    「整数である」ことを床関数で）、`columnCoordinates L C := L * C`（Discriminants.lean:208、ただの積に名前）、
    `columnLatticeMap`（:252）。
  - `torsionIndex`・`isotropicRowsIndex`・`sublatticeIndex`（ℕ、無限なら 0）と、それを補う `…_pos`・`…_ne_zero`
    （LinkLattice.lean:448–477）。
  - `IsNearRepresentative`（`(DoubleCoset.mk … γ).out = γ`）。
  - `tsum_ite_representative_eq_one`（Size.lean:276）：「ちょうど一組」を「指示関数の和 = 1」で述べる。
- 式が明示されて、むしろ読みやすくなっているもの（名前だけが問題）：
  `rowProductVectors y w := y (yᴴy)⁻¹ wᴴ`（FrameParts.lean:415）、`frameDifferenceColumns`（:580）、
  `latticeTranslateCoords`（SchurOrbit.lean:355）、`sharedFrameCoords`（BorderedDeterminant.lean:516）、
  `sharedAdjugateFrameCoords`（FrameCount.lean:342）、`linkLastCoordinate`（LinkVectors.lean:243）、
  `negativeFrameCoords`（OneRealPlace.lean:248）、`triangularFrameBasis`（:480）、`volumeRatioMajorant`（:940）、
  `schurLocalMajorant`（SchurOrbit.lean:546）、`schurProductMajorant`（:608）、`residueBlockLabel`（Count.lean:83）。
  これらの定理名はすべて `…_spec` で、**何を言う定理かが名前から消えている**。特に
  `RealPlace.volumeRatioMajorant_spec` は「一つの実素点」の主定理、`schurProductMajorant_spec` は「剰余類から格子へ」、
  `HasCellRank.frameDifferenceColumns_spec` は「`Mδ` を法として合同なら `MηΞ₀` だけ違う」。
- どう直せそうか：`_spec` を内容の名前に戻す（`lintegral_volumeRatioMajorant_le` と `volumeRatio_inv_pow_le_majorant` に分ける等）。
  `discriminant` は `IsLatticeOfRank` の証拠から計算する形か、`Lattice` 構造体のフィールドにする。
- 確かさ：【確】。

### 15. 〔F5・F6〕`framePartX₀`（E 上）と `RealPlace.frameX₀Part`（ℂ 上）：同じ量に、語順だけ違う二つの名前
- 場所：FrameParts.lean:233 `framePartX₀ γ := (frameMiddle γ.val.val).toRows₁`、
  OneRealPlace.lean:56 `RealPlace.frameX₀Part γ := definiteColsᴴ * γ * frameCols`。
  SchurOrbit.lean:252, :293（`frameX₀Part (S.ratToInf p v)`）、:328, :357（`(frameMiddle … − frameMiddle …).toRows₁` と直書き）。
- 何が起きているか：「`γ f` の `X₀` 成分」。有理版と実素点版で名前が違い、SchurOrbit では第三の書き方（`frameMiddle` の差の `toRows₁`）も使う。
  二つをつなぐ補題は `IsLatticeTranslate.frameX₀Part_eq` の中に埋まっている。
- どう直せそうか：名前をそろえ（`framePartX₀` と `RealPlace.framePartX₀`）、
  `frameX₀Part (ratToInf γ v) = (framePartX₀ γ を Φ v で写して尺度を掛けたもの)` を独立の補題にする。
- 確かさ：【確】（二つの定義。等しさそのものは補題としては見つけていない）。

### 16. 〔F5〕同じ対象の別名・ほぼ同じ補題（一覧）
- 積の行列：`S.frameProducts γ`（E）、`realFrameGram`（ℂ）、`(S.latticeMiddle (𝔸f E)).frameGram k`（アデール）。
  橋は `realFrameGram_ratToInf_congr`、`norm_det_submatrix_realFrameGram`（SchurOrbit.lean:141, :160）。
- 部分枠 `(e₁,…,e_j, z)`：`subframeIndices j : Finset`（BorderedDeterminant.lean:429）、
  `RealPlace.subframeIndex hi : Fin (i+1) → Fin (ϱ+1)`（OneRealPlace.lean:333）、`IndexBelow j`（BorderedDeterminant.lean:372）、
  `initialIsotropicIndex j`（SchurOrbit.lean:197）、`listPair`（OrthogonalLifts.lean:266）。
  小行列式も `subframeMinor`（E）と `subframeBlock … .det`（ℂ）、橋は `HasCellRank.norm_det_subframeBlock`。
- `z` と `γz` の二本：`lastPair k`（OrthogonalLifts.lean:54、添字 `Unit ⊕ Unit`、順 `(z, kz)`）と
  `lastFramePair k`（LinkVectors.lean:57、添字 `Fin 2`、順 `(kz, z)`）。順序を直す `zFormIndex`（LinkVectors.lean:409）まである。
  BorderedDeterminant.lean:182 は同じ `submatrix` を名前なしで書く。
- 共有ベクトル：`sharedFrameCoords`（逆行列版）、`sharedAdjugateFrameCoords`（余因子版 `= det • …`）、`sharedVectors`（余因子版の `A` 成分、`k < j` は 0）。
- 判別式：`sublatticeDiscriminant hLH V`（SiegelLemma.lean:187）、`discriminant r L`（Discriminants.lean:336）、
  `latticeDisc c`（BorderedDeterminant.lean:404、`sublatticeDiscriminant` の特殊化、使うのは `one_le_latticeDisc` だけ【grep】）、
  `linkDiscSq v e`（:172、二乗、`linkMetric` について）、`pairDiscriminant`。橋は `discriminant_saturatedLattice`。
- 指数：`sublatticeIndex`（SiegelLemma.lean:193）と `submoduleIndex … (saturatedLattice …)`、橋は `submoduleIndex_termLattice`（Cut.lean:322）。
- `Λ ∩ X₀`：`classLatticeX₀ c`（Data.lean:44、`preimageLattice`）、`integralColumns ι c`（ColumnLattice.lean:79、有理点の組）、
  そして補題の仮定に直書きの `IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix η)`（FrameCount.lean:98、FrameParts.lean:266, :431、
  SchurOrbit.lean:229、ColumnLattice.lean:109 ほか）。
- 判別式が有界な格子の型：`BoundedDiscSublattice r L₀`（LatticesOfCorank.lean:140）、`ClassBoundedDiscLattice c r`（Count.lean:116）、
  `sum_discriminant_inv_le` の主張の中の同じ部分型の直書き（LatticesOfCorank.lean:780）。
- 同じ主張：`exists_isIntMatrix_mul_eq`（Discriminants.lean:232）と `exists_isIntMatrix_mul_eq_of_col_mem`（FrameParts.lean:99）と
  `columnCoordinates_spec`（Discriminants.lean:213）。`submoduleIndex_colLattice_gram_transpose`（FrameParts.lean:157）と
  `submoduleIndex_gram_eq_discriminant_sq`（:402、結論が同じ）。`finAdeleMatrix_mul`（FrameParts.lean:48）は SiegelLemma にあるべき基本補題。
- 二つの補題とその連言：`IsLatticeOfRank.of_submoduleIndex_ne_zero`＋`discriminant_eq_mul_submoduleIndex`＝`of_le_and_discriminant_eq_mul_index`
  （Discriminants.lean:546–578）、`map_of_hasLeftInv`＋`discriminant_map_of_unitary`＝`map_of_unitary`（:608–641）、
  `linearIndependent_linkVectors`＋`prod_norm_det_gram_linkVectors`＝`linearIndependent_linkVectors_and_prod_norm_det`（LinkVectors.lean:356–402）、
  `isLatticeOfRank_and_pairDiscriminant_le` と `isLatticeOfRank_pairLattice`（Gain.lean:760, :788）、Denominators の三つ（:197, :213, :235）、
  `isotropicRowsIndex_pos`・`…_inv_pos`・`torsionIndex_pos`・`isotropicRowsIndex_mul_torsionIndex_ne_zero`（LinkLattice.lean:448–477）。
- リンクごとの項：`InSameLinkClass`（Sum.lean:314）、`piece`（:502）、`T ∩ {𝗀 ≠ 0} ∩ link ⁻¹' {Λ}`（:615）、
  `S.termsOfLink Λ`（Unfolding/Setup.lean、MainTerm で使用）。`linkSecondMoment T Ω` の `T` はいつも `{𝗀 ≠ 0}`。
- 確かさ：【確】（定義の照合）。使用箇所は【grep】。

### 17. 〔F8〕同じ種類の量の型の行き来
- 二次モーメント：`secondMoment : ℝ`（`ν²` で割る）、`linkSecondMoment : ℝ≥0∞`（`ν²` で割らない、`∑'`）（Size.lean:75, :84）。
  出口の定理は `linkSecondMoment … ≤ ENNReal.ofReal (w * ν²)` と `secondMoment … ≤ w + …` を並べる（Sum.lean:688–691）。
- 大きさ：`orbitBound`・`termSize : ℝ`、主張では `.ofReal (ν * termSize)` を `ℝ≥0∞` の `∑'` に入れる。
  `kernelBound : ℝ` と `volumeRatioMajorant : ENNReal`（中で `.ofReal`）。`volumeRatio : ℝ`、`schurWeight : ENNReal`。
- 判別式と指数：`discriminant : ℝ`、`linkDiscSq : ℝ`（二乗）、`genIndex : ℝ`、`submoduleIndex`・`torsionIndex`・`isotropicRowsIndex : ℕ`、
  `meetNorm : ℕ`、得 `x : ℕ`・`z : ℕ`、`submoduleZeta : ℝ≥0∞`。判別式は「二乗して述べる」ものが多く
  （`pairDiscriminant_sq_le` の docstring に "The inequality is stated squared"、`linkDiscSq`、`discriminant_sq_le`）、平方根と二乗が混ざる。
- 個数：`Set.encard : ℕ∞` を `ENNReal.ofReal (S.b ^ …)` と比べる（FramesOverLattice、LatticesOfCorank、Box.lean:87）。
- `tailScale` は実数冪 `b ^ (k f / 4 : ℝ)` で、`tailScale ^ 4 = b ^ (k f)` を通して自然数冪と行き来する。
- どう直せそうか：二次モーメントは両方 `ℝ≥0∞` にして `ν²` で割るかどうかをそろえる。判別式は「二乗」をそろえる
  （`discSq` で統一するか、平方根で統一する）。
- 確かさ：【確】。

### 18. 〔そのほか〕証明に使われていない定理・ファイル
- Denominators.lean（250 行）の全宣言：`linearIndependent_mkQ_frameImage_coe_and_sup_eq`、`…_one_…`、`…_and_sup_eq` ほか 7 個は、
  このファイルの外で使われていない。Sum.lean が import しているだけ。【grep】
- LinkVectors.lean の `theorem` のうち、`linkVectors_mulVec_eq_zero_iff`（:81）、`linkVectors_mulVec_perpToPositive_mem`（:159）、
  `exists_lift_mem_linkedX₀_iff_exists_orthogonal`（:195）、`linearIndependent_linkVectors_and_prod_norm_det`（:397）は、
  ファイルの外で使われていない。特に :195 は「`L⁺_γ ∩ X₀^γ` は `termLattice` の条件と同じ」という、`termLattice` の定義の
  数学的な意味を述べる定理だが、Cut は `HasLevelLifts.discriminant_sq_le` で必要な包含を直接示している。【grep】
- `columnCoordinates`・`columnLatticeMap`（Discriminants 内だけ）、`IsValuationPair.isBezout`、`exists_isIntMatrix_mul_eq` も外で未使用。【grep】
- どう直せそうか：数学の説明として残すなら「意味を述べる定理」と明記して `termLattice` の定義の直後に置く。そうでなければ外す。
- 確かさ：【grep】（名前の検索。`simp` などで暗に使われる可能性は確かめていない）。

### 19. 〔F6〕ファイル名と中身、フォルダの境目
- `BorderedDeterminant.lean`：題は "Links, lifts and gauges of a term"。中身は Liouville の不等式、`linkMetric`、`HasIntegralLifts`、
  `paddedLeading`、三つの指数、ゲージ、`IsNearTermAt`。「縁付き行列式」は最後の節だけ。
- `OrbitSize.lean`：`cellRankSecondMoment`・`orbitBound` の定義と、尾・開胞体の定数の評価。
- `Size.lean`：`secondMoment`・`linkSecondMoment` の定義（フォルダ全体の出口の言葉）がここにある。
- `Data.lean`：項と対の格子・ゲージ・`cellRank`・数える項。`Discriminants.lean`：部分加群のゼータ、列格子、格子の判別式。
  `SiegelLemma.lean`：前半は `sublatticeBasis`・`sublatticeDiscriminant`（定義）、後半が Siegel。
- `Denominators.lean`：「分母」は中身に出てこない（`A⁺/I_γ` の基底）。
- `LatticesOfCorank.lean` の節の名前が `CrudeLattices`。
- フォルダの境目：`Unfolding/Terms.lean` が `RemainingTerms.Box`・`RemainingTerms.SiegelLemma` を、`Unfolding/ReducedPoints.lean` が
  `RemainingTerms.BorderedDeterminant` を import し、RemainingTerms の他のファイルがまた Unfolding を import する（行ったり来たり）。
  `Box.lean` は `UpperBound/Size/ClassCount.lean`・`MainTerm/GlobalSieve.lean` からも使われ、「残りの項」専用ではない。
- どう直せそうか：`Box`・`SiegelLemma`（前半）・`BorderedDeterminant`（リンクの節）・`Discriminants` を `Unfolding` か共通の場所へ。
  `secondMoment` の定義を独立のファイルに。
- 確かさ：【確】（import の行）。

### 20. 〔F6〕同じ語・同じ記号が別の意味で使われる
- 「判別式」：`termDisc 𝗀`（"discriminant of the two frames"、LinkVectors.lean:22 ほか）と格子の判別式。
  `discriminantBound`（Data.lean:82）は格子の判別式だけでなくゲージ `𝗀*` の上界にも使う（Gain.lean:871）。
- 「ゲージ」：`𝗀`（termDisc）、`𝗀♯`（minorGauge）、`maxGauge`（記号なし）、`𝗀*`（levelGauge）。
  BorderedDeterminant.lean:449 は「`𝗀*` はこれに `M` の冪を掛けたもの」と先の定義を予告する。
- 「余階数」：リンクの `c⁺ = linkCorank`（Data.lean:73）と格子の余階数 `l = k − rank`。Sum の主張には両方出る。
- 「レベル」：合同レベル `M` と、OneRealPlace の "norm-one pairs occur from level j"（＝胞体の階数）。
  FrameCount.lean:43 の docstring はわざわざ「(this is not the level `M`)」と断っている。
- 「大きさ」：`termSize`、"size parameter `b`"、`besselLength` を "size"／"length"。
- 「ブロック」：`(c, s, c')`、`amplitudeSum` の値、行列のブロック（`subframeBlock`）。
- `ν`：Size・OrbitSize では `unipotentCovolume`、OneRealPlace・SchurTest では `volumeRatio`。SchurOrbit.lean:927 では余体積を `V`。
- `τ` と `α`：どちらも `tailScale`（SchurOrbit だけ `α`）。`f`：無限素点の数／枠／関数。無限素点の数は
  BorderedDeterminant で `r`、Box で `m`、FramesOverLattice.lean:218 で `f'`。
- `A` と `X`：等方空間は `A` だが、FramesOverLattice と Sum.lean:598 の docstring だけ `X`。`L_γ` と `L_γ^M` も同じもの。
- `z`：枠のベクトル／`z : ℕ`（meetNorm の下界、Sum.lean:459, :765）／せん断の行列（Cut.lean:119）／`G₁` の点（FrameCount.lean:288）。
  `x`：得 `x : ℕ`。`i`：`min ϱ j`／リンクの余階数（Gain.lean:216）／添字。`κ`：添字集合／`κ_v = realM v`／`Piece` の変数。
  `M`：レベル／部分加群／行列。`S`：`Filling`／`sublatticeBasis`（Discriminants.lean:699 の docstring）。`c`：類／ノルム 1 の係数。
- 名前が中身を表していないもの：`InSameLinkClass`（`𝗀 ≠ 0` も要求する）、`IsNearTermAt`（At = ラベル）、
  `linkSecondMoment`（規格化が違う）、`tailScale`（尾に限らず損の単位）、`pairingBoundConst`、`IsOrthogonalLift`、`RowVanishesModPiN`。
- 確かさ：【確】。

### 21. 〔F1・F2〕名前の無い定数が複数の主張にくり返される
- `(200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^ (numInfPlaces E * (𝔰.k + 1) * l)`：SiegelLemma.lean:638、
  LatticesOfCorank.lean:608, :714, :748。もとは `2 f s rd`（Minkowski、SiegelLemma.lean:505）→ `8 f s rd`（:533）→ `8 f k rd`（:602）→ `200 f k rd`。
- `S.N ^ numInfPlaces E`（`= genIndex piN`、`N` の絶対ノルム）：全体で数十回。`(S.N ^ numInfPlaces E) ^ l`。
- `S.b ^ (366 * 𝔰.n ^ 4 * numInfPlaces E)`：FramesOverLattice.lean:223, :361, :387, :465, :512。
- `2 * 𝔰.ϱ + 4 + 2`（**まとめずに** 4 回：LatticesOfCorank.lean:607, :675, :693, :747。docstring は `2ϱ+6`）。
  出どころ：`μ = 2ϱ + 4`（:578 の指数、次数の評価から）と `mul_inv_pow_le_of_mul_le` の `μ + 2`。
- `S.b ^ (𝔰.k ^ 3 * numInfPlaces E)`（候補 13）、`S.b ^ (2 * 𝔰.n ^ 3 * numInfPlaces E)`（FrameParts.lean:670, :704）。
- どう直せそうか：`siegelZetaConst l`、`normN := N^f`、`sharedVectorCount`、`sublatticeZetaExponent` などの名前を付ける。
- 確かさ：【確】。

### 22. 〔F2・F4〕決まるものを `∃` で述べている
- 格子 `L` の有理的な張る空間 `V`（`W`）：`IsLatticeOfRank.exists_eq_colLattice_sublatticeBasis_mul`（Discriminants.lean:704、`∃ W A`）、
  `exists_saturatedLattice_encard_rowVanishesModPiN_le`（LatticesOfCorank.lean:421、`∃ V`、結論が 5 つの連言）、
  `exists_sum_discWeightIfRowVanishes_le`（:520、`∃ V`）。`V` は `L` から決まる（`L` を含む飽和格子の空間）。
- ブロックの `s`：候補 8。`sum_termSize_mul_inSameLinkClass_le` の集合（Sum.lean:462）にも `∃ s, z ≤ meetNorm s ∧ q.1 ∈ termsOver c s c'`。
- `sum_termSize_mul_le` の仮定 `∃ η D : ℝ, …`（Sum.lean:256）：実際に入るのは三通りの決まった値（1.2 節）。
- どう直せそうか：`rationalSpan L`（または `IsLatticeOfRank` を構造体にして `span` をフィールドに）を定義し、
  `L ≤ saturatedLattice (rationalSpan L)`、`discriminant = sublatticeDiscriminant * index` を別々の補題にする。
  `sum_termSize_mul_le` は `η D : (c c' γ γ') → ℝ` を引数にする。
- 確かさ：【確】（「決まる」は定義からの読み取り。Lean で確かめてはいない）。

### 23. 〔F3〕`Option`・指示関数・`if` による場合分け（そのほか）
- `Piece := Option (Submodule …)`、`piece γ := if termDisc γ = 0 then none else some (link γ)`（Sum.lean:496–504）。
  `none` は「`𝗀 = 0` の項をまとめた一片」。名前の付いた帰納型（`.degenerate | .link Λ`）の方が読める。
- `sharedVectors`（FrameCount.lean:333）：`if j ≤ k then … else 0`（列 `k < j` を 0 で埋めた行列）。
- `discWeightIfRowVanishes`（LatticesOfCorank.lean:159、指示関数）、`subspaceDiscWeight`（:486、`if finrank E V + l = 𝔰.k then … else 0`）。
- `enorm_amplitudeSum_le_orbitBound_top`・`…_of_termDiscNorm_le`（Size.lean:489, :597）：`∑' γ : ↥(T ∩ termsOver …), if IsNearRepresentative … then … else 0`。
  次の `enorm_amplitudeSum_le_orbitBound`（:661）は同じ和を部分型で書く。
- `paddedLeading`（BorderedDeterminant.lean:378、`if a.1 < j then Z a b else if a = b then 1 else 0`）は行列の定義として妥当。
- 確かさ：【確】。

### 24. 〔F1〕`l ≤ n³`（余階数の上界）は数学的な上界ではなく、評価の副産物
- 場所：Count.lean:139, :203（仮定 `hl_le : l ≤ 𝔰.n ^ 3`）、Sum.lean:93 `corank_le_and_pairDiscriminant_le`、:237 `cube_add_one_le_tailScale`。
- 出どころ：`(M/2)^{if}·d ≤ b^{n³f}`、`M/2 ≥ b^18`、`d ≥ 1` から `18 i ≤ n³`、`l ≤ i + 1` で `l ≤ n³`（Sum.lean:98–141）。
  Count の側では `2·2000n⁶(l+1)f ≤ 10⁵n⁹f` に使うだけ。
- どう直せそうか：「近い対ではリンクの余階数 `c⁺` が `n³/18` 以下」を独立の補題にし、Count の仮定を「`l` は有界」と意味で書く。
- 確かさ：【証】。

### 25. 〔F1〕Gain の `2/M` と `(2^2)^(2 i f)`
- 場所：Gain.lean:129（`(2 ^ 2) ^ (2 * i * numInfPlaces E)`）、:221, :323（`((2 / S.M) ^ (2 * i * f)) ^ 2`）、:386, :835（`(2 / S.M) ^ (2 * c⁺ * f)`）。
- 出どころ：`b − b' = (1 − u) b`、`u` は等長で `|1 − u|² ≤ 4`（:122 の docstring）。`M` は `linkForm/M` が整（`HasIntegralLifts.isIntMatrix_linkForm`）から。
- どう直せそうか：`congruenceGain i := (M/2)^{i f}` と名前を付ける（Sum.lean:341, :438 にも同じ式）。
- 確かさ：【確】（docstring と主張）。

### 26. 〔F1〕出どころを確かめていない数（主張に直書き）
- OrbitSize.lean:146 `pairingBoundConst`（`frameBoxRadius ^ (9 n)`、指数 `10^5 * n^4`）、:170–173（`b^(60n²)`、`b^(46n²)`、`b^(92n³)`）、
  :207（`2^(k f)`）、:335（`(ν τ² / 2)²`）。OrbitSize.lean:84 `b^(270 n² f)`。
- FrameCount.lean:64（`5 * ∑ ‖…‖² ≤ 1`：共有ベクトルの `X₀` 成分の長さの二乗が 1/5 以下。FrameParts.lean:539 で二つの差が 1 未満）。
- OneRealPlace.lean:961（`hk : 7 ≤ 𝔰.k`：積分が収束するための条件と思われる【推】）。
- LatticesOfCorank.lean:578（`≤ 2 ^ 𝔰.k`）、:771 の docstring（`1000 ≤ b`、`5 ≤ N`、`N ≤ b^(60(ϱ+1))`）。
- 全体：`5040`（`HasPrimitiveRoot5040`）、`ϱ ≥ 10⁵`（`ten_pow_five_le_varrho`、FrameCount.lean:223 などで指数の丸めに使う）。
- 確かさ：数があることは【確】。出どころは未確認。

### 27. 〔docstring と中身〕定義に定理の文が付いている・残りかす
- `frameDifferenceQuotient`（FrameParts.lean:564–577）：docstring は定理（「`Mδ` を法として合同なら…」）の全文で、定義の説明が無い。
- `linkLastCoordinate`（LinkVectors.lean:237–244）：同じく定理の文（「`𝗀 = 0` なら `Υ_γ⁻¹z⁺` は `z⁺` の倍数」）。
- `sharedFrameCoords`・`sharedAdjugateFrameCoords`・`residueBlockLabel`・`schurLocalMajorant`・`volumeRatioMajorant`：一行の説明＋"Rewritten from …" だけ。
- `schurLocalMajorant`（SchurOrbit.lean:551）：本体に `… * of A + 0`（`+ 0` が残っている）。
- `cellRank`（Data.lean:84–86）：docstring の途中に "Rewritten to take the minimum …" が挟まり、文がつながっていない。
- `maxGauge`（BorderedDeterminant.lean:448）：docstring が次の定義 `𝗀*` を説明している。
- `termSize`：Data.lean:103 は「ゲージ `maxGauge`」、Sum.lean:39 は「ゲージ `G = levelGauge`」（候補 11）。
- FrameCount.lean:5–33 と ColumnLattice・Size の "Relation to the literature: See `…Sum` for related work." は中身が無い。
- 確かさ：【確】。

### 28. 〔F4・読みにくさ〕長い仮定の列がくり返される「仕分け」の補題
- 場所：FramesOverLattice.lean:294–466 の `IsFrameSet.encard_le_of_sharedVectors_eq` → `…_of_framePartX₀_eq` → `…_of_conjTranspose_mul_eq`
  → `…_of_le_termLattice` → `…_of_frameProducts_eq`（private）→ `IsFrameSet.encard_le`。
  どれも `hB`、`h_cellRank`、`hZ`、`{d d'} hd hd'` を引きずり、結論は `ENNReal.ofReal` の積が一段ずつ伸びる
  （`[d']^{nϱ}` → `b^{366n⁴f}·[d']^{nϱ}` → `[d]^{ln}·…` → `disc(L)^{2ϱ}·…`）。
- 何が起きているか：三回（実際は四段）の仕分けは、どれも `encard_le_of_colouring`（色の数 × 一色の個数）の適用。
  「この段で固定するもの」と「この段の色の数」が主張から読み取りにくい。
- どう直せそうか：`FrameData`（`j`、`Z`、共有ベクトル、`X₀` 成分、持ち上げ）のような「枠を決める不変量の列」を定義し、
  各段を「不変量 X の値は高々…通り」という独立の補題にして、最後に掛け合わせる。
- 確かさ：【確】。

### 29. 〔F6・読みにくさ〕`RowVanishesModPiN`・`LatticeStabilizerCoset`・`InverseRowsCongruent`：類の格子を「一行が π̄ を法として消える」で書く
- 場所：LatticesOfCorank.lean:92, :151, :159, :168。
- 何が起きているか：`Λ ∩ X₀`（`classLatticeX₀ c`）は「`g⁻¹v` が整で第 `k₀` 成分が `π̄` で割れる」格子。これを
  「ユニモジュラー格子 `uÔ^κ` の上の一次形式（`y⁻¹u⁻¹` の第 `k₀` 行）の核」と見て形式について平均する。
  この見方は節の docstring（:120–126）に三行あるだけで、定義の名前は行列の操作を表している。
- どう直せそうか：`classForm u y : uÔ^κ → Ô/π̄`（類の形式）と名前を付け、`classLatticeX₀ = ker` を補題にする。
- 確かさ：【確】（定義と docstring）。

### 30. 〔F6〕`linkCorank`（`c⁺`）と格子の余階数 `l` の関係が、主張の中の式でしか分からない
- 場所：Data.lean:73、Gain.lean:79 `le_finrank_commonLink_add`（`k ≤ dim commonLink + c⁺ + (j − ϱ)`）、Cut.lean:498, :507、
  Sum.lean:219（`𝔰.k - finrank E (commonLink γ γ')` を `l` の代わりに直書き、Sum.lean の中で 11 行）。
- どう直せそうか：`pairCorank γ γ' := k − finrank (commonLink γ γ')` を定義し、`pairCorank ≤ linkCorank + topExcess j` と述べる。
- 確かさ：【確】。

### 31. 〔読みにくさ〕`HasCellRank` の説明文が、Denominators だけで 7 回、全体で 20 回以上くり返される
- 場所：Denominators.lean:90, :106, :124, :146, :190, :206, :227、FrameParts.lean:530, :564, :623、LinkVectors.lean:237, :266 ほか。
- 何が起きているか：「at every index `l ≥ j` the flags … share a vector with leading coefficients `ζ` and `1` …, `δ_j ≠ 0`, `j = ϱ+1` exactly when …」。
  主張そのものより説明の方が長い。
- どう直せそうか：`HasCellRank` の docstring 一か所にし、ほかは「`γ` has cell rank `j`」だけにする（内容ではなく文書の整理）。
- 確かさ：【確】。

---

## 3. 読んだ範囲（ファイルごと）

「主張」＝ docstring と型。下の 23 ファイルすべてについて、定義・構造体・定理・補題（private を含む）の主張を全部読んだ。
ただし抜き出しは機械的なので、主張の途中に `:=` を含む行があれば、そこで切れたものを見落としている可能性がある
（`let` で始まる 15 個は気づいて読み直した）。証明はほとんど読んでいない。

| ファイル | 主張 | 証明を読んだ所 |
|---|---|---|
| Box.lean | 全部 | :152–197、:288–348 |
| SiegelLemma.lean | 全部 | なし |
| BorderedDeterminant.lean | 全部 | なし |
| Discriminants.lean | 全部 | なし |
| OrbitSize.lean | 全部 | なし |
| Data.lean | 全部（定義は本体も） | — |
| OrthogonalLifts.lean | 全部 | なし |
| LinkLattice.lean | 全部 | なし（冒頭のコメントだけ） |
| LinkVectors.lean | 全部 | なし |
| Cut.lean | 全部 | なし |
| Gain.lean | 全部 | なし |
| FrameCount.lean | 全部 | :185–242、:314–327、:404–455 |
| ColumnLattice.lean | 全部（instance の本体も） | なし |
| FrameParts.lean | 全部 | なし |
| FramesOverLattice.lean | 全部 | なし |
| LatticesOfCorank.lean | 全部 | なし |
| Count.lean | 全部 | :147–230 |
| OneRealPlace.lean | 全部 | なし |
| SchurTest.lean | 全部 | なし |
| SchurOrbit.lean | 全部 | :976–1058 |
| Size.lean | 全部 | :752–793 |
| Sum.lean | 全部 | :96–141、:264–311、:339–494 |
| Denominators.lean | 全部 | なし |

確かめていないこと：
- 数の出どころのうち `134n`、`270`、`366`（推測は書いた）、`2n³f`、`b^13`、`60n²`・`46n²`（OrbitSize）・`92n³`、`10⁵n⁴`、`k³f`、
  `IsNear.levelGauge_le` の `n³f`、`7 ≤ k`、`1/5`。
- 「決まる」「導ける」と書いたフィールド（候補 5・6・22）は定義からの読み取りで、Lean で導いてはいない。
- 「使われていない」（候補 18）は名前の grep だけ。
- 外のフォルダは、`HasCellRank`・`commonLink`・`remainingTerms`・`meetNorm`・`Agrees`・`residueDomain`・`IsResidueDomain`・
  `linkedX₀`・`termsOfLink`、および SquareExpansion.lean:592–607, :695–709 だけを見た。`link`・`linkIsometry`・`amplitudeSum`・
  `pairingBoundSq`・`IsQuotientBasis` の定義本体は読んでいない（docstring の説明に頼った）。
