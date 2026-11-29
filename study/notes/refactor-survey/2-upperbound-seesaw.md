# リファクタリング候補の調査（2 回目）：UpperBound/Seesaw

対象：`grh-snapshot/src/New/UpperBound/Seesaw/` の 15 ファイル（9,588 行）。
読み方：各ファイルから「証明の本体だけを落とした写し」（モジュールの説明、docstring、定義の全文、定理・補題の主張の全文）を作り、それを 15 ファイルとも最後まで読んだ。主張が `let …` で始まるものは結論まで原文で確かめた。証明の本体は、下で「証明を読んだ」と書いた所だけ読んだ。場所は `Seesaw/ファイル名:行` で、行は snapshot の原文の行番号。

---

## 1. 筋のまとめ

### 1.1 主定理と、そこに渡す定理

主定理は `seesaw_identity`（Seesaw/SeesawIdentity.lean:669）。

```
∃ c : ℂˣ, ∀ ϑ : D.Twist, ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧
  ∀ φ : D.ramifiedSourceForms,
    lowerChain ϑ (D.poincareAt g t φ) = (c : ℂ) • compositeLift ϑ Ψ φ
```

左辺は「X_0 上の形式 φ のポアンカレ級数 𝒫φ（Y_0 上の形式）を、下の鎖 Y_0 → Y_1 → … → Y_m（m = 2ϱ+2、どれも不定符号のユニタリ群のテータ持ち上げ）で運んだもの」。右辺は「φ を上の鎖 X_0 → … → X_m（定符号）で運び、Y_m に制限したもの」で、上の鎖の有限部分のデータは Ψ（平行移動した真空の有限和の係数）から作る。`IsChainDatum`（Objects/Columns.lean:995）は、Ψ の台・分母・大きさ・不変性の条件である。

証明は三本の柱からなる（`seesaw_identity` の証明 34 行を読んだ）。

1. `exists_lowerChainUpTo_poincareAt_eq`（SeesawIdentity.lean:580）：
   `lowerChainUpTo ϑ m (𝒫φ) = c₀ • res (chainOfTensor ϑ φ (seesawDatum ϑ))`。
   恒等式そのもの。データは `seesawDatum ϑ` というテンソルで、係数 Ψ はまだ出てこない。
2. `gluedVacuumScale_seesawDatum_spec`（SeesawIdentity.lean:633）：
   `seesawDatum ϑ` は「定数 C 倍の `gluedVacuum x`」の整な有限結合である（分母 B^(2m)、大きさ B^(2ϱ+2)、B = `residueMatrixCount`）。
3. `isInvariant_seesawDatum`（SeesawIdentity.lean:549）：`seesawDatum ϑ` は X_j の水準で不変。

最後に `normUnit_smul` で定数 c₀·C/B^(2m) を払い、台を M·q を割る素点に制限して Ψ を得る。

### 1.2 柱 1：一段ずつの展開

登場するもの。

- **外側の変数** `g_k = (ξ k, y k)`：U(Y_k) の点を実部分 `ξ k : GInf` と有限部分 `y k : Gf` に分けたもの。`ξ`, `y` は ℕ 全体で添字づけた組として持ち回る。
- **`D.gradingY k`**（EdgePairEvaluation.lean:1234）：Y_k を「定符号の部分 X_k（次数 0）＋ 長さ 2ϱ+1−k の列（string）」と表す。その Bessel 群を R_k と書く。
- **`unfoldStageOn k`**（UnfoldingStages.lean:634）：R_k 上の関数。k = 0 では `sourceFn t φ`（= 𝒲_φ）、k > 0 では γ ↦ 𝒲_k(γ g_k)。
- **`unfoldStage k`**（UnfoldingStages.lean:642）：U(Y_{k+1}) 上の関数 𝒲_{k+1}。`unfoldStageOn k` を、持ち上げ k+1 のデータ（`movedDatum` = `datumY ϑ k` を g_k で動かしたもの）の「列の写像 `stringMap` での定数項」に対して R_k 上で積分したもの（`Grading.unfoldStep`、Lib/Weil/Periods/ConstantTerm.lean:290）。添字が一つずれている点に注意：`unfoldStage k` が 𝒲_{k+1}。
- **`transposedLiftY ϑ j`**（SeesawIdentity.lean:177）：Y_{j+1} から Y_j への降下（持ち上げの転置）に、水準の指数 `[J° : J_ξ(Y_j)]` を掛けたもの。
- **`unfoldedPeriod`**（SeesawIdentity.lean:276）：Ξ_{k+1} = ∫_{R_{k+1}(F)\G_{k+1}(𝔸)} 𝒲_{k+1}·z。
- **`cutPoints ϑ j`**（Cut.lean:132）：Ω_j。Gf(Y_j) を水準 `levelY ϑ j` で割った剰余類の有限集合。j = 0 では `D.chosenLevel` の像。j > 0 では `IsStageCut` をみたす集合を `exists_isStageCut` から `.choose` で取ったもの。
- **`cutMultiplicity`**（Cut.lean:145）：類の重複度。j = 0 では 1、j > 0 では `coverMultiplicity`（R_j/(R_j ∩ stdLevel) の平行移動のうち、その類を含むものの数）。
- **`cutSumAt j`, `cutSum k`**（Cut.lean:252, 258）：`cutSum k S` は S を Ω_0 × … × Ω_{k−1} の上で、各項を重複度で割って足したもの（k 番目以降の座標は 1 の類）。

段の進み方（`lowerChainCutScale_spec`、SeesawIdentity.lean:449 の証明 63 行を読んだ）。k についての帰納法で、次を保つ。

> 仮定：すべての (ξ, y)（y 0 ∈ chosenLevel、y m = 1）について Ξ_{k+1}(ξ, y) = a(ξ)·S(y の類)。
> 結論：∫ z·Θ^{(k+1)}(𝒫φ) = `lowerChainCutScale β g k a` · `cutSum ϑ (k+1) S`。

つまり「実部分だけの関数 a」と「有限部分の類だけの関数 S」の積に分かれている、という形が保たれる。

- **k = 0**（`integral_mul_liftY_poincareAt`、:362）：ポアンカレ級数を展開する。∫ z·Θ_1(𝒫φ) = [J° : J_M]·Σ_{c ∈ Ω_0} Ξ_1（外側の変数は (g, c.out)、ほかは 1）。
- **k → k+1**：
  1. `integral_mul_liftY`（:205）で z を降下 z' = `transposedLiftY ϑ (k+1) z` に替え、帰納法の仮定を z' に使う。
  2. 残るのは「z' の段 k での周期 Ξ_{k+1}」。`integral_unfoldStageOn_mul_transposedLiftY`（:311）が、`unfoldStageOn (k+1)` と降下の積の R_{k+1} 上の積分を、指数 × Ξ_{k+2} に直す（中身は `integral_unfoldStageOn`、UnfoldingStages.lean:709）。
  3. `Grading.cutIntegral_spec`（IntegralAsCosetSum.lean:408）が、R_{k+1}(F)\G_{k+1}(𝔸) 上の積分を「実の積分 `cutIntegral` × Ω_{k+1} 上の重みつき和」に直す。これに要る「f ≠ 0 なら重複度 ≠ 0」は、支持の補題 `hasLatticeBounds_of_unfoldStage_ne_zero`（UnfoldingStages.lean:1125）と `IsStageCut.ne_zero_of_hasBoundedOrbit` から出る。
  4. a は a'(ξ) = `cutIntegral`(x ↦ a(ξ[k+1 ↦ x])) に、S は Ω_{k+1} 上の和に替わる。
- **頂上**（`exists_lowerChainUpTo_poincareAt_eq` の証明 38 行を読んだ）：`exists_unfoldStage_eq_algFormCoeff`（UnfoldingStages.lean:859）により、𝒲_m は U(X) 上で「上の鎖 `doubleLiftChain`（データ `evaluatedDatum ϑ y`）で φ を運んだものの、線形形式 l での係数」に等しい。`exists_integral_eq_mul_inner_restrictToFormY`（SeesawIdentity.lean:94）で、Y_m 上の積分が C·⟨x, res ψ⟩ になる。よって Ξ_m = c(l ξ)·L(`pure (evaluatedDatum ϑ y) (ϱ+1)`) と、a と S の積の形になり、`cutSum` の線形性（`map_cutSum`）で `seesawDatum` に集まる。

**`seesawDatum ϑ`**（SeesawIdentity.lean:543）は `cutSum ϑ (2ϱ+2) (evaluatedTensor ϑ)`、**`evaluatedTensor ϑ c`** は `pure (evaluatedDatum ϑ fun i ↦ (c i).out) (ϱ+1)`（:531）。すなわち「下の鎖の外側の変数の類すべてにわたって、動かしたデータを二つずつ評価してテンソルにしたものの、重みつき和」である。

### 1.3 二段をまとめる所（偶数段ごとに上の鎖に移る）

下の鎖の二つの持ち上げ Y_{2i} → Y_{2i+1} → Y_{2i+2} を、上の鎖の二つの持ち上げ X_{2i} → X_{2i+1} → X_{2i+2} に移す。

- `DoubleLiftData`（EdgePairEvaluation.lean:875）：V⁻ ⊕ V'' の次数 0 の部分を「X⁻ ⊕ X'' ＋ 双曲平面 q 枚」と同一視するデータ。実例は二つだけ：`middleDoubleLift`（:1124、平面 1 枚、s ≠ 1）と `lastDoubleLift`（:1176、平面なし、s = 1、列のベクトル z を z/p として X'' に足す）。
- `DoubleLiftData.splitting`（:934）：Hom(V', V⁻ ⊕ V'') を Hom(X', X⁻ ⊕ X'') まで切り下げる分裂。`finEval`（:943）は「`stackedStringMapFin` で平行移動 → 有限の零項 `zeroTermFin` → `arrowTensor` の左逆」。
- `DoubleLiftData.exists_integral_constTermAtStringMap_mul_eq`（UnfoldingStages.lean:480）：二つの定数項の積を R, R' 上で積分すると、U(X) 上の積分で、被積分関数が W × 定数 z × U(X') 上のテータ積分、になる。これが「展開二回＝上の鎖の持ち上げ二回」の中身。
- `integral_theta_tripleWeil_eq_lift_comp`（:132）：そのテータ積分が、合成した持ち上げの係数であること。
- `exists_unfoldStageOn_even_eq_sourceFn`（:828）：偶数段 2i では、`unfoldStageOn (2i)` は `sourceFn l (doubleLiftChain … i φ)`。つまり「𝒲_φ の形」が偶数段ごとに保たれ、φ が上の鎖の i 組ぶん進む。
- `D.doubleLiftEvalY i`（EdgePairEvaluation.lean:1257）、`evaluatedDatum ϑ y i`（:1285）：上の `finEval` を鎖 Y_k に当てはめたもの。

### 1.4 支持（どの有限点で 𝒲_j が 0 でないか）

`hasLatticeBounds_of_unfoldStage_ne_zero`（証明 56 行を読んだ）。j についての帰納法で、「𝒲_j(a, x) ≠ 0 で r'x の格子 Λ' が次数つきなら、q̄^j Λ⁻ ⊆ Λ'⁻ かつ q^j Λ'⁻ ⊆ Λ⁻」（q = `twistIdele ϑ`、Q の生成元）。一段ごとに q の指数が 1 増える。一段の中身：

1. **Frequency**（`smul_map_stringMapFin_latticePlus_le`、Frequency.lean:315）：定数項 ≠ 0 なら、(q̄/a)·sh(Λ_k'⁺) ⊆ Λ_{k+1}'⁻。
2. **StandardLines**（`map_stringMapFin_latticePlus`、StandardLines.lean:463）：標準の格子では sh Λ⁺ = a·Λ'⁻。
3. **Sandwich**（`smul_latticeMinus_le_of_map_latticePlus`、Sandwich.lean:148）：段 k の上界 ＋ 1. ＋ 2. ⟹ 段 k+1 の下界。
4. **Sandwich**（`SpansLattice.hasLatticeBounds_or_latticeSplitsAt`、:212）：下界から双対で上界も出る。ただし s が奇数で Λ' が N の上のある素点で分裂する場合を除く。
5. その例外では、φ が分岐しているので 𝒲 = 0（`unfoldStage_eq_zero_of_latticeSplitsAt`、UnfoldingStages.lean:1090。`LatticeSplitsAt.conj_scalarFin_mem` と `unfoldStage_eq_zero_of_scalingGenerator` を通る）。

この界を使って `exists_isStageCut`（Cut.lean:104、証明を読んだ）が Ω_j を作る：界をみたす軌道は有限個の剰余類 C·stdLevel で尽くされ、重複度は q のべきを割る（`exists_finset_coverMultiplicity_dvd_pow`、IntegralAsCosetSum.lean:184）。

### 1.5 柱 2：整性（隣の格子）

目標は `isAdmissibleEval_finEval`（AdmissibleEvaluation.lean:625）：`finEval` は、平行移動した真空を「定数 C × `gluedTranslate N P (t₁, t₂)`」の整な結合に送る。

- `IsAdmissibleCombination v A n d p B z`（AdmissibleCombinations.lean:505）：z = Σ r(x) v(x)、台は A、d·r(x) は n と素な素数で整、p が成り立てば Σ‖σ r(x)‖ ≤ B。`bind`（代入：分母と大きさが掛かる）、`map_bilinear`、`pure`（テンソル：d^m、|B|^m）、`normUnit_smul` が計算規則。
- NeighbourLattice：ユニタリ行列 γ = 1 + A ρ ρ*（`neighbourMatrix`）が標準格子を「N の上で隣の格子」に運ぶ。`latticeUnitary` = (γ κ) ⊗ 1、`neighbourLattice` はその像。代表系は `neighbourCosetRep (y, q)` = `neighbourTranslation y` ＋（N の外の類の代表）。
- AdmissibleEvaluation：`latticeLift` という整な行列で、分裂の `zeroTermLattice`（L ∩ I^⊥ の I^⊥/I での像）が `neighbourLattice` に等しいことを示す（`zeroTermLattice_splitting_eq`、:354）。条件 `LiftsNeighbours` と `MatchesDenominators` を、中の組と最後の組でそれぞれ確かめる。
- NeighbourVacuum：代表系にわたる真空の平行移動の和を、二つの辺に読み直すと `doubleLiftGluing`（N での剰余にわたる和）になる（`isAdmissibleCombination_finHeisenbergOp_sum_neighbourCosetRep`、:355）。
- GoodDatum：鎖 Y_k に当てはめる。`isAdmissibleCombination_pointDatumY` → `…_translatedPointDatumY` → `…_arrowProduct_…` → `evaluatedDatumScale_spec`（一組ぶん、分母 B⁴）→ `gluedVacuumScale_spec`（ϱ+1 組のテンソル、分母 B^(2m)）。
- Cut：`isAdmissibleCombination_cutSum`（Cut.lean:361）：`cutSum k` は S の値の整な結合で、Q = ∅ のとき大きさ B^k。

### 1.6 ファイルの役割（読む順）

| ファイル | 役割 |
|---|---|
| AdmissibleCombinations | `gradedLatticeBasis`、`SpansLattice`、`IsSplitSquarefree`、`integralAway`、`IsAdmissibleCombination` とその計算規則 |
| EdgePairEvaluation | `zeroTermFin`、`zeroTermLattice`、`GradeZeroPart`、`DoubleLiftData`、`finEval`、二つの実例、`gradingY`、`doubleLiftEvalY`、`evaluatedDatum` |
| StandardLines | 標準格子の Λ⁺, Λ⁻ を線ごとに記述、sh Λ⁺ = aΛ'⁻ |
| Frequency | 定数項 ≠ 0 から格子の包含 |
| Sandwich | 界の帰納法の格子の段、分裂 |
| GluedLevel | U(X ⊕ Unit) の合同条件から、貼り合わせた格子の安定化群へ |
| LevelIdeles | 選んだイデールの付値、`spansLattice_gradingY` |
| NeighbourLattice / NeighbourVacuum / AdmissibleEvaluation | 1.5 |
| IntegralAsCosetSum | `coverMultiplicity`、積分を剰余類の和に |
| UnfoldingStages | 二段の展開、`unfoldStage`、支持の補題 |
| Cut | Ω_j、`cutSum` |
| GoodDatum | 鎖への当てはめ、`gluedVacuumScale` |
| SeesawIdentity | 頂上、降下、`lowerChainCutScale`、`seesawDatum`、主定理 |

---

## 2. 候補（重要な順）

確かさの印：【確】＝コード（定義・主張、必要なら証明）を読んで確かめた。【推】＝名前や docstring からの推測、または直し方についての見込み。

### A. 主定理の読み方に直接かかわるもの

**A1.（F2・F7）主定理の `c : ℂˣ` は「0 でない」ことを証明して得たものではない** 【確】
- 場所：Seesaw/SeesawIdentity.lean:669 `seesaw_identity`（証明 :674–:681）。
- 何が起きているか：証明は `let u : ℂˣ := normUnit (c₀ * C / (D.residueMatrixCount ^ (2 * D.m) : ℕ))` として `⟨u⁻¹, …⟩` を返す。コメントに「If this number is `0`, then `u = 1` and `u • c₀ • seesawDatum ϑ = 0`」とある。つまり c₀·C = 0 の場合は c = 1、Ψ の貼り合わせテンソルは 0 で、等式は 0 = 0 になる。c₀ ≠ 0 も C ≠ 0 も、このフォルダのどこにも主張されていない。
- 元をたどると：`exists_zeroTermFin_splitting_vacElem_eq_sum`（AdmissibleEvaluation.lean:569）は `∃ c ≠ 0` を言っているが、`isAdmissibleEval_finEval` の証明は `obtain ⟨c, -, hc⟩` で「≠ 0」を捨て、定数を内積の比 `vacuumProjectionScale`（:595）として取り直している。`evaluatedDatumScale`（GoodDatum.lean:159）は範囲外で `else 0`。`lowerChainCutScale`（実の積分の積）も 0 でないとは言っていない。
- どう直せそうか：(a) 主張を正直な形にする：`∃ c₀ C d, … lowerChainUpTo … = c₀ • res(chain(seesawDatum))` と `seesawDatum = (C/d)·(整な結合)` の二つを主定理として並べ、`normUnit` の場合分けは使う側（Reduction/ShortAndEnough.lean:192 `seesawConst`）に置く。(b) あるいは C ≠ 0 を実際に示す（各 `evaluationScale` が 0 でないことは `exists_zeroTermFin_splitting_vacElem_eq_sum` から出るはず【推】）。c₀ ≠ 0 は実の積分 `cutIntegral` と頂上の定数の非消滅が要り、これは別の話【推】。

**A2.（F1）`IsChainDatum` の大きさ `D.M ^ (3 * D.f * D.m * D.n D.m ^ 2)` の出どころ** 【確】
- 場所：Objects/Columns.lean:995（定義は担当外だが、数が決まるのは Seesaw/SeesawIdentity.lean:695–:700）。
- 出どころ：B = `residueMatrixCount` = M^(f·n_m²)（EdgePairEvaluation.lean:1275）として、
  - 一組の評価の分母 B⁴（GoodDatum.lean:453 `absNorm_pow_mul_card_dvd_residueMatrixCount_pow`：三つの行列の数え上げ r·r + r·r + (r+r)·r = 4r²、r = n_m）；
  - ϱ+1 組のテンソルで (B⁴)^(ϱ+1) = B^(2m)（`gluedVacuumScale_spec`、GoodDatum.lean:581）；
  - `cutSum` の大きさ B^(2ϱ+2) = B^m（Cut.lean:361、一段につき B、`card_le_residueMatrixCount` :218）；
  - `normUnit_smul` で分母を払うと大きさは d·B' = B^(2m)·B^m = B^(3m) = M^(3 f m n_m²)。
- 直し方：`IsChainDatum` の大きさを引数にする（`IsChainDatum ϑ B Ψ`）か、`chainDatumSize := residueMatrixCount ^ (3 * m)` と名前を付け、「一組の分母 B⁴」「一段の和の大きさ B」にも名前を付ける（`pairDenominator`, `stageSumSize`）。主張は「分母 d、大きさ S の結合なら、払ったあとの大きさは d·S」の形（`normUnit_smul` がすでにその形）。

**A3.（F7・F3）`cutPoints`, `cutMultiplicity`：Ω_j は `.choose` で取った集合で、0 段だけ別扱い** 【確】
- 場所：Seesaw/Cut.lean:132, :145。
- 引用：`| 0, _ => (…image of chosenLevel…).toFinset | k + 1, hk => (exists_isStageCut ϑ (k + 1) hk).choose`、`cutMultiplicity | 0, _ => fun _ ↦ 1 | k + 1, hk => coverMultiplicity …`。
- 何が起きているか：`seesawDatum`（主定理のデータ）は、この選ばれた集合と、さらに `evaluatedTensor` の `(c i).out`（類の代表の選択、:531）に依存して定義される。和が選び方によらないことは、どこにも主張されていない（`evaluatedDatum_out`、UnfoldingStages.lean:955 は代表の選び方によらないことだけ）。0 段が別なのは、ポアンカレ級数の展開で `chosenLevel/levelY` にわたる和が直接出るから（`sum_quotient_chosenLevel_eq_sum_cutPoints`、SeesawIdentity.lean:331）。
- 直し方：`structure StageCuts ϑ`（各 j の有限集合 T_j と `IsStageCut` の証明、0 段は別のフィールド）を引数にして `cutSum`, `seesawDatum` を定義し、「どんな cut でも恒等式が成り立つ」と述べる。存在は別の補題。0 段は `IsStageCut` に入らない理由（R_0 での割り方をしない）を型で分ける。

**A4.（F4）`IsStageCut`：フィールド 4、すべて条件。うち一つは存在を具体的な指数に置き換えたもの** 【確】
- 場所：Seesaw/Cut.lean:77。
- 内訳：`mem_iff_smul_mem`（R_j ∩ stdLevel で安定）、`integral`（q の外で整）、`multiplicity_dvd_explicit_pow`（`let m := coverMultiplicity …; m ∣ ϑ.normQ ^ Seesaw.divisorPowerExponent m`）、`ne_zero_of_hasBoundedOrbit`（界をみたす軌道では重複度 ≠ 0）。
- 気になる点：(i) 三番目は「m は q のべきを割る」を、`divisorPowerExponent m := max 1 m.primeFactorsList.length`（IntegralAsCosetSum.lean:67）という証明の都合の指数で書いている（F7）。数学の内容は「m の素因数はすべて q を割る」。(ii) 四番目は `HasBoundedOrbit (twistIdele ϑ).val j x` で、**q の指数が段の番号 j そのもの**（F1。1.4 の「一段ごとに 1 増える」が、引数の同じ `j` として現れている）。
- 直し方：三番目を `∀ p prime, p ∣ m → p ∣ q`（または `m.primeFactors ⊆ q.primeFactors`）に。四番目は「段 j の界」を `stageBounds ϑ j x` と名付ける。

**A5.（F6）`unfoldStage k` は 𝒲_{k+1}、`unfoldStageOn k` は R_k 上の 𝒲_k の平行移動：名前と添字** 【確】
- 場所：Seesaw/UnfoldingStages.lean:634, :642。
- 何が起きているか：二つは相互に定義される（`unfoldStageOn (k+1) γ = unfoldStep … (unfoldStageOn k) (γ g_{k+1})`、`unfoldStage k = unfoldStep … (unfoldStageOn k)`、つなぐ補題は `unfoldStageOn_succ` :650）。「On」は「R_k の上に制限して g_k で動かした」の意味だが、名前からは読めない。`unfoldStage k` の添字が docstring の 𝒲_{k+1} と一つずれる。`unfoldedPeriod … k …` も Ξ_{k+1}。
- 直し方：`stageFn (j)`（U(Y_j) 上の 𝒲_j、j ≥ 1）と `besselInput (k)`（R_k 上、段 k+1 に入る関数）のように役割で名付け、添字を docstring に合わせる。`unfoldStage` が任意の格子づけ `Y'`（任意の X, s）を引数に取るのは、頂上で `lastGrading` を使うためだけ（F3 の C4 と同じ根）。

**A6.（F7）外側の変数を ℕ 全体の組で持ち、`update` と「m 番目は 1」で調整している** 【確】
- 場所：SeesawIdentity.lean:449 `lowerChainCutScale_spec` の仮定 `y 0 ∈ D.chosenLevel → y (2 * D.ϱ + 2) = 1 → …`、:368 `update 1 0 g`, `update 1 0 c.out`、Cut.lean:258 `cutSum | 0, _, S => S fun i ↦ 1`、UnfoldingStages.lean:658 `unfoldStageOn_update`, :669 `unfoldStage_update`。
- 何が起きているか：𝒲_{k+1} は g_0, …, g_k にしか依存しないが、型は `∀ k : ℕ, …`。依存しないことを `_update` の補題で言い直している。`cutSum k` の「k 番目以降は 1 の類」も同じ事情。
- 直し方：段 k の関数は `(∀ i : Fin (k+1), …)` か、長さつきの列を引数にする。あるいは「g_0..g_k だけに依存する」を述語にして一度だけ示す。

**A7.（F2）名無しの定数・線形形式・Fock ベクトルが段ごとに `∃` される** 【確】
- 場所と引用：
  - UnfoldingStages.lean:480 `∃ z : ℂ, ∀ a b f f' k W, …`（z の中身は `hθ : θ(arrowProduct f f') = z * (θ f * θ f')` の z の逆数など。:250, :432 では z と `hz : z ≠ 0` と `hθ` を仮定として渡している）。
  - :132 `∃ t''`、:790 `∃ l''`、:830 `∃ l`、:866 `∃ l`（線形形式。ξ と x に依存し、ϑ, φ, y によらない、という依存関係は量化の順でだけ表されている）。
  - :744 `∃ v`（Fock ベクトル）、EdgePairEvaluation.lean:170 `∃ v₀`。
  - SeesawIdentity.lean:96 `∃ C : ℂ`（頂上）、:582 `∃ c₀ : ℂ`。
  - EdgePairEvaluation.lean:647 `∃ c ≠ (0 : ℂ)`、AdmissibleEvaluation.lean:572 `∃ c ≠ (0 : ℂ)`（同じ形の定数。後者は前者から出る）。
- 何が起きているか：`exists_lowerChainUpTo_poincareAt_eq` の証明は `choose c integral_top`、`choose l h_stage` で関数に直してから `c₀ := lowerChainCutScale β g _ le_rfl (c ∘ l)` を組み立てる。定数の正体（何の積か）は証明の中にしかない。
- 直し方：`topCoeffForm ξ`（頂上の線形形式）、`topConstant l`、`pairThetaConstant`（z）に名前を付け、c₀ = `lowerChainCutScale β g m (topConstant ∘ topCoeffForm)` を定義として書く。A1 と合わせて「c は何と何の積か」が読めるようになる。

**A8.（F2・F7）`…Scale` という定数が 7 つ、うち 5 つは `∃` を定義に置き換えたもので、`_spec` が実は主定理級の主張** 【確】
- 場所：`omegaVacuumScale`（EdgePairEvaluation.lean:470）、`vacuumProjectionScale`・`evaluationScale`（AdmissibleEvaluation.lean:595, :603）、`evaluatedDatumScale`（GoodDatum.lean:159）、`edgeVacuumScale`・`gluedVacuumScale`（:564, :569）、`lowerChainCutScale`（SeesawIdentity.lean:429）、ほかに `Grading.cutIntegral`（IntegralAsCosetSum.lean:390）。
- 何が起きているか：
  - `gluedVacuumScale_spec`（GoodDatum.lean:581）の中身は「評価したデータの純テンソルは貼り合わせた真空の整な結合」、`evaluatedDatumScale_spec`（:528）は一組ぶんの同じ主張、`lowerChainCutScale_spec`（SeesawIdentity.lean:449）は「外側の積分を一段ずつ和に直す」定理、`gluedVacuumScale_seesawDatum_spec`（:633）は柱 2 そのもの。どれも名前は「定数の性質」。モジュールの説明（GoodDatum.lean:13）も主結果を `gluedVacuumScale_spec` と呼んでいる。
  - `vacuumProjectionScale` は `dataInner v (zeroTermFin … vacElem) / dataInner v v`：零項が v（`neighbourVacuumSum`）の定数倍であることを前提に、その定数を内積で取り出す式。定義だけでは意味が読めず、「≠ 0」も失われる（A1）。
  - `lowerChainCutScale` は cutoff の族 β を引数に取る（`stageCutoffs_exist` :407 で存在を出して渡す）。β によらないはずの量が β つきで定義されている【推：よらないことは主張されていない】。
- 直し方：定理に内容の名前を付ける（`evaluatedDatum_isAdmissible`, `pure_evaluatedDatum_isAdmissible`, `integral_lowerChain_eq_cutSum`, `seesawDatum_isAdmissible`）。定数は「真空の零項 = c·(隣の格子の真空の和)」という等式を先に定理として立て、c をそこから取る。

### B. 具体的な数（F1）

**B1. `residueMatrixCount` とそのべき（^4、^k、^(2ϱ+2)、^(2·m)）** 【確】
- 場所：定義 EdgePairEvaluation.lean:1275 `abbrev residueMatrixCount : ℕ := D.M ^ (D.f * D.n D.m ^ 2)`。使う所：Cut.lean:222（≤ B）、:333（B）、:366（B^k）、GoodDatum.lean:458（^4）、:538（^4）、:587（^(2 * D.m)）、SeesawIdentity.lean:638（^(2 * D.m) と ^(2 * D.ϱ + 2)）、:680, :695。
- 出どころは A2 のとおり。段ごとに積み上がる形（一段 B、一組 B⁴）なので、「仮定の分母・大きさがこれなら結論はこれ」の形に直せる。`IsAdmissibleCombination.bind`/`pure` がすでにその形で、数を入れているのは GoodDatum と Cut の当てはめの所だけ。
- 置き場所も変（F6）：「M を法とする n_m 次行列の数」が EdgePairEvaluation（辺の組の評価）の末尾にあり、使うのは Cut 以降。

**B2. 格子の尺度の指数が三通りに書かれる** 【確】
- 場所：StandardLines.lean:96, :155, :418, :438, :463 `divStar a ^ ((s + 2) / 2)`、:464 `divStar a ^ ((s - 1 + 2) / 2)`、Objects/Rows.lean:170 `latticeScale := divStar D.ideleA ^ ((D.m - j + 1) / 2)`、docstring は ⌈(2ϱ+2−k)/2⌉（LevelIdeles.lean:123）、⌈(m−j)/2⌉（GoodDatum.lean:148）、⌊(s+2)/2⌋（StandardLines）。
- 出どころ：s = 2ϱ+1−j = m−1−j なので (s+2)/2 = (m−j+1)/2。同じ値。`lineIdele_divStar_pow`（:95）の右辺の `(b - (if 2 * b.val < s then s else s - 1 : ℤ) / 2 : ℤ)` もここから。
- 直し方：`stringScale a s := divStar a ^ ((s + 2) / 2)` を定義し、`SpansLattice` を「標準の尺度で」の版（引数 u なし）にする。u が任意でよい補題（`mem_latticePlus_iff` など）と、標準の尺度が要る補題（`stringSum_mem_…`、`map_stringMapFin_latticePlus`）が、今は仮定の式の形でしか区別できない。

**B3. 列の「真ん中」「前半」が 5 通りの式で書かれる（F3 でもある）** 【確】
- 場所：`b = b.rev`（AdmissibleCombinations.lean:86、StandardLines.lean:197, :210, :336, :515 ほか）、`2 * b.val + 1 = s`（StandardLines.lean:113 `eq_rev_iff`、AdmissibleEvaluation.lean:73）、`⟨s / 2, _⟩`（AdmissibleCombinations.lean:185 `eq_rev_iff_of_odd`、EdgePairEvaluation.lean:1131, :1132, :1165）、前半 `2 * b.val < s`（AdmissibleCombinations.lean:88、StandardLines.lean:70, :97, :157, :423）、「次数 > 0」`2 * i + 1 < s`（StandardLines.lean:444）、「次数 ≥ 0」`2 * i < s`（:423）、`s ≤ 2 b`（docstring :150）。
- 何が起きているか：次数は `gradeOf = s − 1 − 2b`。`2b < s` は次数 ≥ 0、`2b+1 < s` は次数 > 0、`2b+1 = s` は次数 0。これが Λ⁻ と Λ⁺ の違い（真ん中で N⁻¹）を表す肝心の所なのに、不等式の形の違いでしか見えない。
- 直し方：`Fin s` に `IsMiddle b`、`grade b : ℤ` を置き、条件を `0 ≤ grade b`、`0 < grade b`、`grade b = 0` と書く。

**B4. `HasPrimitiveRoot5040`** 【確（使われ方）／推（理由）】
- 場所：Sandwich.lean:242 `HasBoundedOrbit.of_forall [HasPrimitiveRoot5040 E]`（docstring「The field `E` is assumed to contain a primitive root of unity of order `5040`」）。`normNegOne`（ノルム −1 の単数 η）もこの仮定に依る（Lib/Adelic/Unitary/ComponentsAndBlockSums.lean:477）。
- 何が起きているか：5040 = 7! がなぜ要るかは、このフォルダの主張からは読めない。`of_forall` では「どの軌道にも次数つきの格子がある」ことに使う【推】。
- 直し方：必要な性質（「E は ノルム −1 の単数を持つ」「次数づけの対角化に要る 1 の冪根を持つ」）を述語にして、5040 はそれをみたす十分条件として一か所に。

**B5. 段の数 `2 * D.ϱ + 1`、`2 * D.ϱ + 2`、`D.m`、`M`** 【確】
- 場所：ほぼ全ファイル。`(hj : j ≤ 2 * D.ϱ + 1)`（Cut, UnfoldingStages, SeesawIdentity）、`k ≤ 2 * D.ϱ + 2`（Cut.lean:258）、`hj : j < D.m`（SeesawIdentity.lean:190, :205, :255, :264）、橋渡し `lt_m_of_le`（Cut.lean:39）、`{M : ℕ} (hM : D.m = M)`（SeesawIdentity.lean:71 `restrictToFormY`、EdgePairEvaluation.lean:1247 `lastGrading`、Objects の `restrictToYOfEq`）、`2 * i + 1 + 1` と `2 * i + 2` の混在（UnfoldingStages.lean:893–:936, :1037–:1042 と :741–:757）、`2 * D.ϱ + 1 - (k + 1)`（:687, :713、SeesawIdentity.lean:295, :315, :453 では `hs : s = 2 * D.ϱ + 1 - (k + 1)`）。
- 何が起きているか：m = 2ϱ+2 を定義で展開できないため、「m に等しい数 M」を引数にする写像が三つ（`restrictToFormY`, `restrictToYOfEq`, `lastGrading`）でき、`subst` で定義している。同じ写像が「代数的形式版」と「保型形式版」で二つある（F5、`lowerChain_eq_of_lowerChainUpTo_eq` :80 が橋）。
- 直し方：段の添字を `Fin (D.m + 1)` か「列の長さ s から数える」に統一する。`stringLength j := D.m - 1 - j` と名付けるだけでも `2 * D.ϱ + 1 - (k + 1)` は消える。

**B6. 一組の評価の定数に入る `Nat.card (… → Ô E ⧸ Ideal.span {β})`** 【確】
- 場所：NeighbourVacuum.lean:96（`IsAdmissibleEval` の定義の中の分母）、:365、NeighbourLattice.lean:864、GoodDatum.lean:456。
- 出どころ：`card_awayLatticeQuotient_dvd`（NeighbourLattice.lean:860）：N の外の類の数は β を法とする行列の数を割る。それが分母として `IsAdmissibleEval` の定義に直に書かれている。
- 直し方：`IsAdmissibleEval` に分母 d を引数として持たせ、「d は `AwayLatticeQuotient` の位数で足りる」を別に言う。定数 C に同じ位数が掛かっている（`evaluationScale` = … * `Nat.card (AwayLatticeQuotient …)`）ので、分母と定数の両方に同じ数が現れる理由が今は読めない。

**B7. そのほかの数** 【確】
- `semichar … ^ 2`（NeighbourVacuum.lean:234, :309、GoodDatum.lean:294）：位相の 2 乗。出どころは `finHeisenbergOp_vacElem_eq_smul_arrowTensor`。
- `powerIdele a s i := a ^ (s - i) * star a ^ (-1 - i)`（StandardLines.lean:74）：𝔢^i の正規化から【推】。
- `stringSign s b := if b < (s + 1) / 2 then -1 else 1`（AdmissibleCombinations.lean:323）と `hε : negCount ε = (s + 1) / 2`（:403）。
- `card_residueRing_pi_dvd`（:833）：`absNorm (span {g}) ^ card n * q ^ (Module.finrank ℤ (𝓞 E) * card n)`。
- `s'' = s' - 1`（切り捨ての引き算で「1 短いか、両方空」を表す。EdgePairEvaluation.lean:867、docstring「`s - 1 - 1` (truncated subtraction)」）。F3 でもある：中の組と最後の組の区別が、ℕ の引き算の切り捨てに隠れている。
- 「q の外の素点」`{w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}` が約 20 か所に直書き（Cut.lean:84, :164, :221, :329, :331, :365、GoodDatum.lean:229, :256, :403, :494, :531, :584、AdmissibleCombinations.lean:445）。`placesAwayFrom q` と名付けたい（F5）。

### C. 場合分け・真偽値（F3）

**C1. `IsAdmissibleCombination v A n d p B z`：大きさの界の有無を `p : Prop` で切り替える。位置引数が 6 つ** 【確】
- 場所：AdmissibleCombinations.lean:114（`IsAdmissibleCoeffs`）、:505。使う所は `… ϑ.normQ 1 (ϑ.Q = ∅) 1 …`、`… n (Nat.card …) p 1 …`、`Set.univ ϑ.normQ 1 (ϑ.Q = ∅) D.residueMatrixCount`（Cut.lean:333）など。
- 何が起きているか：p は実際には `ϑ.Q = ∅`（ひねりなし）か任意の命題。`isAdmissibleCombination_weil_of_mem_localLevel`（GoodDatum.lean:255）は `(hp : p → q = 1)` を仮定する。「整性はいつでも、大きさは Q = ∅ のときだけ」という二つの主張が一つの述語に入っている。数 `1`, `1` がどちらが分母でどちらが大きさか、読むとき数えないと分からない。
- 直し方：`IsIntegralCombination v A n d z`（整性）と `HasSizeBound …`（大きさ）に分けるか、構造体の名前つき引数にする（`{away := q, denom := d, size? := …}`）。大きさを `Option ℝ` や `WithTop` にすると p は要らない。

**C2. 「0 か 1 の冪根」`ζ = 0 ∨ IsOfFinOrder ζ`** 【確】
- 場所：EdgePairEvaluation.lean:668、AdmissibleEvaluation.lean:525、AdmissibleCombinations.lean:638。
- 直し方：「0 でないなら … の冪根倍」という含意の形にするか、`IsZeroOrRootOfUnity` と名付ける。前者の方が「台の条件」と「位相」が分かれて読める。

**C3. `doubleLiftEvalY`、`evaluatedDatumScale`：`if i < ϱ … else if ϱ = i … else 0`** 【確】
- 場所：EdgePairEvaluation.lean:1257、GoodDatum.lean:159。
- 何が起きているか：中の組／最後の組／範囲外（0）を `if` で選ぶ。同じ三分岐と同じ証明義務（`by constructor <;> (try simp [gradingY]) <;> grind` など）が二か所にある（F5）。使う側は `(hR : D.doubleLiftEvalY i = R.finEval)` という仮定で「どちらの場合か」を渡す（UnfoldingStages.lean:743, :788, :865。頂上では `(dite_eq_right (lt_irrefl D.ϱ)).trans (dite_eq_left rfl)` で解く）。
- 直し方：`D.pairData i (hi : i ≤ D.ϱ)` を「中の組か最後の組か」の帰納型（または X'', q を束ねた Σ 型）で一度だけ定義し、`finEval` も `evaluationScale` も `LiftsNeighbours` もそこから取る。

**C4. `DoubleLiftData X'' q …`：組の種類が型引数 `q = Unit / Empty`、`X'' = X₀ / X₀ ⊕ Unit` で表される** 【確】
- 場所：EdgePairEvaluation.lean:875、実例 :1124（`DoubleLiftData X₀ Unit Y Y' Y''`）、:1176（`DoubleLiftData (X₀ ⊕ Unit) Empty Y Y' Y''`）。
- 何が起きているか：一般の q 枚の平面で書いてあるが、実例は 0 枚と 1 枚だけ。`embX : G(X₀) →* G(X'')` は恒等か「最後のベクトルを固定する埋め込み」。
- 直し方：一般形を残すなら「平面の数」と「X'' への埋め込み」を `PairKind` のような型にまとめ、二つの実例を構成子にする。

**C5. `gradedLatticeBasis`、`lineIdele`、`gluedGram`、`gluedFrameRows_spec`：`if Odd s then … else if 2 * b < s then … else …`** 【確】
- 場所：AdmissibleCombinations.lean:82–:88、:179–:182、StandardLines.lean:70, :184, :209, :284、GluedLevel.lean:66（`if Odd s then scaleAt π⁻¹ … else h - 1`）。
- 何が起きているか：奇数の s（真ん中があり、最後のベクトルを貼る）と偶数の s（前半・後半で a⁻¹, ā）は別の構成なのに、一つの式の `if` に入っている。鎖では奇偶が交互なので、補題の多くは実際には片方だけを使う（例：`mem_lattice_and_stringProj_eq_zero_iff` は `hs : Odd s`、`isIntMatrix_gradeZeroRows` は `¬Odd m'`）。
- 直し方：`oddLatticeBasis`（貼り合わせあり）と `evenLatticeBasis`（対角）を別に定義し、`gradedLatticeBasis` はその場合分け。`Grading` に奇偶を型で持たせる案もある【推】。

**C6. `selfOrConj β j := if j.isLeft then β else star β`** 【確】
- 場所：NeighbourLattice.lean:49。名前は「自分か共役か」で、意味（V⁻ の側の分母は β、V'' の側は β̄）を表さない（F6）。`Sum.elim (fun _ ↦ β) (fun _ ↦ star β)` と同じ。
- 直し方：`pairDenominator β`。

**C7. `coverMultiplicity`：無限なら 0（`ncard`）** 【確】
- 場所：IntegralAsCosetSum.lean:53、docstring「and zero if there are infinitely many」。`IsStageCut.ne_zero_of_hasBoundedOrbit` と `cutIntegral_spec` の `_hf_supp` の「≠ 0」は、「有限かつ正」を一つの数で表している。
- 直し方：有限性を先に示して `Fintype.card` にするか、`ℕ∞`。【推：有限性がいつも成り立つかは確かめていない】

**C8. `zeroTermFinLatticeComponent` などが `rows cols : List`、`hr hc hn` を引数に取る** 【確】
- 場所：EdgePairEvaluation.lean:207, :227, :356, :365。
- 何が起きているか：添字の並べ方（Hermite の算法に渡す列挙）が定義と主張の引数に出ている。数学の主張（`exists_sub_orthogonal_of_zeroTermFin_ne_zero` :284、`exists_eq_add_of_zeroTermFin_ne_zero` :400）には現れない。
- 直し方：F7 の G1 と同じ。存在の形を主にし、具体的な成分は private に。

### D. 構造体・述語（F4）

**D1. `DoubleLiftData`：データ 3、条件 4 ＋（継承 4）、中の `GradeZeroPart` がデータ 2・条件 4** 【確】
- 場所：EdgePairEvaluation.lean:860（`HasConsecutiveStrings`：`odd_length`, `length_middle`, `length_last`, `c_eq`）、:875、:716（`GradeZeroPart`）。
- 内訳：
  - 選ぶもの：型 `X''`, `q`；`zeroPart`（中に `index`, `incl`）；`embX`；`gradeOne`。
  - 条件：`even_card_add`, `det_embX`, `intertwines`, `stackedStringMap_apply`；`GradeZeroPart` の `mem_range_index`, `incl_eq_zero`, `gram_incl`, `grade_add_eq_zero`。
  - ほかから決まるもの：`GradeZeroPart.grade_add_eq_zero` は V.J と重み wt だけの性質で、部分 V'' に関係しない。`even_card_add` は ι, ι'' だけの性質。`HasConsecutiveStrings` は Y, Y', Y'' だけの性質。
- 直し方：「重みが形式と両立する」（`grade_add_eq_zero`）を別の述語に。`DoubleLiftData` は「選ぶもの（次数 0 の部分の同一視、埋め込み、次数 1 の添字）」と「それがみたす条件」を分ける。`gradeOne` と `stackedStringMap_apply` は「`stackedStringMap` の次数 0 の行の形」という一つの計算結果で、選ぶものというより決まるものに近い【推】。

**D2. `IsScalingAtM N β δ κ`：フィールド 6。β, δ だけの条件 3 と κ の条件 3 が混ざる。名前も合わない** 【確】
- 場所：NeighbourLattice.lean:132。
- 内訳：`mul_star_self_eq_one`（δ のノルム 1）、`apply_eq_one`（δ は N の上で 1）、`v_eq_one`（β は N の上で単数）— ここまで κ が出ない。`eq_one_or_eq`（κ b = 1 ∨ κ b = δ）、`star_mul_mem`（β̄ κ b 整）、`selfOrConj_mul_mem`（第一ブロックは β κ b、第二ブロックは β̄ κ b が整）。五番目は第二ブロックについて六番目と重なる。
- 名前：引数の先頭は N、条件は「N の上では何もしない」。「AtM」は β β̄ = M（docstring）から来るが、型には M が出ない（F6）。
- 実例は二つだけ：κ = 1（`isScalingAtM_one`、GoodDatum.lean:135）と `lastScaling`（:142、最後の行だけ δ）。どちらも β = piM、δ = `chosenRatio`。
- 直し方：`IsAwayFromN N β δ`（β, δ の条件）と `IsRowScaling β δ κ`（κ の条件）に分ける。κ は「δ を掛ける行の集合」で表せる（`eq_one_or_eq` が消える）。

**D3. `IsNeighbourVector π δ c x`：フィールド 5。一番目は c と δ だけ** 【確】
- 場所：NeighbourLattice.lean:115。`mul_coeff : δ * c = c`（x が出ない）、`mem_of_ne`、`star_mul_mem`、`sub_source_mem`、`sub_target_mem`。
- 何が起きているか：数学的には「(c, x) が貼り合わせの合同式をみたす」。`δ * c = c` は「c は δ ≠ 1 の素点で 0」という台の条件で、`LiftsNeighbours` の証明の都合で入っている【推】。
- 直し方：台の条件を別にする（`c ∈ vanishingAbove …` の補集合側など）。

**D4. `IsSplitSquarefree P N π` と `IsSplitLevel P N`：重なる条件、いつも組で現れる** 【確】
- 場所：AdmissibleCombinations.lean:146（3 フィールド：`algebraMap_eq_mul_star`, `v_apply`, `star_notMem`）、Objects/LiftLawsModuloN.lean:54（4 フィールド：`star_notMem`, `q_eq`, `v_natCast`, `natCast_mem_iff`）。
- 何が起きているか：`star_notMem` が両方にある。NeighbourLattice・NeighbourVacuum・AdmissibleEvaluation の 25 ほどの主張が `(hP : IsSplitLevel P N) (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)` を並べ、docstring の最初の 4 行（「Let `P` contain one place of each conjugate pair above the prime `N` (`hP`), let `N = π π̄` …」）が同じ文で繰り返される（AdmissibleEvaluation.lean:268, :343, :446, :484, :507, :554, :609）。`IsSplitSquarefree` の補題は三つのファイルに散っている（StandardLines.lean:128, :136、NeighbourLattice.lean:208–:229）。「Squarefree」は名前にあるが、条件は「π は P で素元、ほかで単数」。
- 直し方：`structure SplitPrime E`（N、P、π、条件）にまとめ、`variable (𝔑 : SplitPrime E)` とする。β, δ, κ も同様に `PairScaling`。docstring の繰り返しが消える。

**D5. `IsAdmissibleEval N P β L d C`：定義が長い ∀ の主張で、分母の数が中に直書き** 【確】
- 場所：NeighbourVacuum.lean:83。B6 のとおり。引数 `d : ι ⊕ ι'' → 𝔸f E` は使う所ではいつも `selfOrConj β`、`C` はいつも `evaluationScale`。
- 直し方：d を引数から外す（β から決まる）。

**D6. `Grading.gradingY` の `hk : k ≤ 2 * D.ϱ + 1 := by omega`** 【確】
- 場所：EdgePairEvaluation.lean:1234。証明の引数が既定値つきで、使う所により `D.gradingY k`、`D.gradingY k hk`、`D.gradingY (2 * i) hi.le` と書き方が変わる。補題の主張に `{hk : k ≤ 2 * D.ϱ + 1}` が暗黙の引数として入る（LevelIdeles.lean:90、Cut.lean:154, :162 ほか）。
- 直し方：B5 と同じ（添字の型を変える）。

### E. 同じものの二重の定義・ほぼ同じ補題（F5）

**E1. `lineIdele` は `gradedLatticeBasis` の対角成分の写し** 【確】
- 場所：AdmissibleCombinations.lean:87–:88 `(u : R) * if Odd s then 1 else if 2 * (b : ℕ) < s then (a⁻¹ : Rˣ).val else star (a : R)` と StandardLines.lean:70 `Unitary.toUnits u * if Odd s then 1 else if 2 * b.val < s then a⁻¹ else star a`。
- 直し方：`lineIdele` を先に定義し、`gradedLatticeBasis` をそれで書く。

**E2. `stringLineValue` と、同じ式の直書き** 【確】
- 場所：StandardLines.lean:505 `(lineIdele a u m)⁻¹.val * y (Y.indexEquiv (.inr m))`。同じ式が :210（`gradedBasisCoords`）、:285（`mem_lattice_iff`）、:322、:337、:156 に直書き。定義は後から足されたので前の主張では使われていない。

**E3. 「g Λ」の書き方が四通り、格子の型が二通り（F8 でもある）** 【確】
- 場所：`(stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g)`（EdgePairEvaluation.lean:480, :481, :532, :588, :597, :598, :621, :630、NeighbourLattice.lean:587）、`V.lattice g`（Submodule (Ô E)、Frequency・StandardLines・Sandwich）、`V.xFin⁻¹.val *ᵥ vec ∈ stdLattice`（AdmissibleEvaluation.lean:75, :153, :210）、`neighbourLattice`。
- 型：`stdLattice`, `zeroTermLattice`, `neighbourLattice`, `awayLattice`, `weightedTranslations`, `vanishingAbove` は `AddSubgroup`、`V.lattice`, `latticePlus`, `latticeMinus` は `Submodule (Ô E)`。
- 直し方：`Gf` の格子への作用を一つ（`g • Λ`、Submodule）に。`zeroTermLattice` も Ô 加群（定義 :306 は加法群の公理だけ示している）。

**E4. 二つの辺 ↔ 一つの空間の対応が、向きごとに別々に定義されている** 【確】
- 場所：NeighbourVacuum.lean:300 `neighbourFirstTranslation z i := η * star (z (inl i.2, i.1))`、:304 `neighbourSecondTranslation`、:308 `neighbourTranslationPhase z := semichar(…)^2`；GoodDatum.lean:286 `arrowTranslation t₁ t₂ | (.inl a, l) => -η * star (t₁ (l, a)) | (.inr b, l) => t₂ (b, l)`、:292 `arrowTranslationPhase z := (semichar(…)^2)⁻¹`；NeighbourVacuum.lean:232 `finHeisenbergOp_vacElem_eq_smul_arrowTensor`（同じ式を直書き）。
- 何が起きているか：z ↦ (t₁, t₂) と (t₁, t₂) ↦ z は互いに逆（η η̄ = −1 なので −η·conj(η z̄) = z）。位相も互いに逆数。だが逆であるという補題はなく、二つのファイルで別の名前。
- 直し方：`pairEquiv : (t₁, t₂) ≃ z` を一つ定義し、位相を一つにする。

**E5. `neighbourVacuumSum` と、同じ和の直書き** 【確】
- 場所：定義 AdmissibleEvaluation.lean:587。同じ和が :573–:575（`exists_zeroTermFin_splitting_vacElem_eq_sum` の右辺）と NeighbourVacuum.lean:367–:369（主定理の引数）に直書き。

**E6. 「N の上の部分／外の部分」** 【確】
- 場所：NeighbourVacuum.lean:166 `translationAtPlaces P y := idem conjClosure • y`、:170 `translationAway`；NeighbourLattice.lean:562 `sub_idem_smul_mem_vanishingAbove`、:1026 `awayRemainder_mem`、:1039 `awayRemainderClass`（`z - idem … • z` を直書き）。同じ分解に名前が二組。

**E7. 存在の形と `_spec` の形が両方残っている組** 【確】
- `exists_sub_orthogonal_of_zeroTermFin_ne_zero`（EdgePairEvaluation.lean:284）と `zeroTermFinLatticeComponent_spec`（:227）。
- `exists_eq_add_of_zeroTermFin_ne_zero`（:400）と `zeroTermFinVacuumComponents_spec`（:365）。
- `odd_and_exists_place_of_notMem_latticeMinus`（StandardLines.lean:632）と `stringPoles_nonempty`＋`odd_of_notMem_latticeMinus`＋`localPoleQuotient_spec`（:536, :559, :578）。
- `IsAdmissibleCombination.of_sum` と `sumCoeffs_spec`、`smul_single` と `singleCoeffs_spec`、`bind` と `bindCoeffs_spec`（AdmissibleCombinations.lean:514–:606）。
- 直し方：読む人のための主張は存在の形（または構成を意味のある名前で）一つにし、`_spec` は private に。

**E8. `gluedFrameRows`（GluedLevel.lean:48）と `gradeZeroRows`（AdmissibleEvaluation.lean:160）** 【確（定義）／推（統合できるか）】
- どちらも「枠 xFin の、X ⊕ Unit に当たる行」。前者は `(B⁻¹ * xFin).submatrix (indexEquiv ∘ inl) id`、後者は `inclMatrixᵀ * xFin`。偶数の s では B は X ⊕ Unit 上で恒等なので一致するはず【推】。

**E9. `inv_xFin_mulVec_mem_of_spansLattice`（AdmissibleEvaluation.lean:64）は `mem_lattice_iff`（StandardLines.lean:281）の特別な場合に見える** 【推】
- 前者は「x の成分と真ん中の座標 u(π⁻¹ x_e + c) を持つベクトルは格子に入る」。後者の三条件に代入すれば出るはず。証明は 33 行あり、後者を使っているかは確かめていない。

**E10. `restrictToFormY`（SeesawIdentity.lean:71）と `restrictToYOfEq`（Objects/Columns.lean）、`lowerChain` と `lowerChainUpTo`** 【確】
- docstring（:76）自身が「the same two maps with values in algebraic forms in place of automorphic forms」と言う。主定理は `lowerChain`、柱 1 は `lowerChainUpTo`。

**E11. `translations` の補題が三つのファイルに散る** 【確】
- 定義 AdmissibleCombinations.lean:130, :138；`mem_weightedTranslations`, `conjTranspose_mulVec_mem_weightedTranslations`, `star_mem_weightedTranslations`（NeighbourLattice.lean:56–:88）；`mulVec_mem_translations`, `mem_translations_of_mem_stdLattice`（GoodDatum.lean:229, :243）。

**E12. β の書き方が二通り** 【確】
- `algebraMap (𝓞 D.E) (Ô D.E) D.piM`（GoodDatum.lean:68, :112, :136, :186, :457, :500）と `(D.piM : 𝔸f D.E)`（:373, :408, :536）。同じ主張の中で混ざる（:500 と :536）。

### F. 名前・語・記号（F6）

**F1'. 同じ文字が別の意味で使われる（確かめたもの）** 【確】
- `q`：双曲平面の添字の型（`DoubleLiftData X'' q`）／自然数 `ϑ.normQ`（AdmissibleCombinations, Cut, GoodDatum）／イデール（Sandwich.lean:149 `{a q : (𝔸f E)ˣ}`、`twistIdele`）／類（NeighbourVacuum の docstring「classes `q : AwayLatticeQuotient`」）。UnfoldingStages.lean:739 では `{X q : Type}` と docstring の q = twistIdele が同じファイルにある。
- `p`：命題（`IsAdmissibleCombination … p …`）／E の元（`lastDoubleLift (hp : p * star p = N)`）／添字の型（`V.Splitting V₀ p`）／群の元（`p : Y.besselFin`）。
- `M`：主水準 `D.M`／m に等しい数（`{M : ℕ} (hM : D.m = M)`）／行列（`M M' : Matrix n n (𝔸f E)`）／加群（Cut.lean:248 `{M M' : Type*}`）／部分加群（AdmissibleCombinations.lean:678）。
- `m`：持ち上げの数 `D.m`／列の長さ（AdmissibleEvaluation.lean:123 `{N m m' m'' : ℕ}`。ほかのファイルでは `s`）／重複度（`let m := coverMultiplicity …`）／列の添字（StandardLines.lean:517）／テンソルの個数（AdmissibleCombinations.lean:724）。
- `s`：列の長さ／符号 `s : n → ℤˣ`（EdgePairEvaluation の前半、AdmissibleCombinations.lean:774）／`flipScale`（docstring「`s = flipScale E`」、AdmissibleEvaluation.lean:687）／有限集合（:514）。
- `β`：整アデール（分母、= piM）／cutoff の関数 `β : G E ε → ENNReal`（IntegralAsCosetSum.lean:313, :409、SeesawIdentity.lean:408–:455）。
- `κ`：行の尺度（NeighbourLattice 以降）／列の数 `κ : InfinitePlace E → ℕ → ℕ`（UnfoldingStages.lean:79, :132）／定数（IntegralAsCosetSum.lean:396 の docstring「there is a constant `κ`」。主張では `Y.cutIntegral A β a`）。
- `a`：イデール（`ideleA`）／指標（`a b : AutChar E`）／実部分の関数（`a : (∀ i, GInf …) → ℂ`）／無限素点の点（UnfoldingStages.lean:1039）／添字。
- `D`：`Data P`／`V.Splitting`（EdgePairEvaluation 前半）／`DoubleLiftData`／コンパクト集合（IntegralAsCosetSum.lean:186）。
- **`R`**：UnfoldingStages.lean:741, :786, :863 では `R : DoubleLiftData …`（`D` が `Data` でふさがっているため）。同じ docstring の `R_{2i}` は Bessel 群。`R.embX`, `R.finEval`, `R.splitting` と `R_k` が並ぶ。
- `ξ`：SeesawIdentity.lean:30 の説明が自分で断っている：「the subscript `ξ` of `Θ_ξ`, `J_ξ` and `φ_ξ` stands for the twist `ϑ` … A `ξ` by itself is the tuple of real parts」。
- `t`：線形形式／平行移動 (t₁, t₂)／係数の列（`stringSum t`）／剰余類（`t : H ⧸ J`）／群の点（IntegralAsCosetSum.lean:315）。
- `π` と `p`：`lastDoubleLift` は `p : E`（p p̄ = N）、`liftsNeighbours_lastDoubleLift` は加えて `hπ : π⁻¹ = algebraMap p⁻¹`（AdmissibleEvaluation.lean:772）。同じものの二つの姿。
- `X''` と `X₀`：`DoubleLiftData X'' q Y Y' Y''` で Y'' の定符号部分は `X₀`、評価先は `X''`。AdmissibleEvaluation では逆に `Y'' : Grading V'' N μ m''` と書き、`D : DoubleLiftData (X'' ⊕ Unit) q …`（:195）。
- `X`, `Y`：`D.X k`, `D.Y k` は添字の型、空間は `D.spaceY k`、格子づけも `Y`（`Y : Grading …`）、docstring の `Y_k` は空間。`D.Y j ⊆ D.Y (j+1)` と `Y Y' Y''`。
- `N`：`Grading V N X s` では `N : E`、AdmissibleEvaluation・NeighbourLattice では `N : ℕ`（`[Fact N.Prime]`、`IsSplitSquarefree P (N : E) π`）、AdmissibleCombinations.lean:172 でも `{s N : ℕ}`（F8）。

**F2'. 同じ語が別の意味** 【確】
- 「level」：`levelY`, `levelX`, `chosenLevel`, `stdLevel`, `localLevel`, `levelOf`, `IsLevel`（部分群）と `IsSplitLevel P N`（素点の集合についての述語）、「principal level M」「level of the twist」「above the level」（= N の上）。
- 「cut」：`IsStageCut`/`cutPoints`/`cutSum`（剰余類の有限集合）／`IsCutoff`/`stageCutoffs_exist`（関数 β）／`cutIntegral`, `cutHaar`（実の積分、測度）／「cut down」（零項で切り下げる）。
- 「glue」：`gluedGram`・「glued lattice」・GluedLevel（最後のベクトルを列の真ん中に貼る）／`doubleLiftGluing`・`gluedTranslate`・`gluedVacuum`・`gluedTensor`（N での剰余にわたる和）／「gluing congruences」（`IsNeighbourVector`）。数学的にはつながっているが、つながりを言う主張は `arrowTensor_doubleLiftGluing`（NeighbourVacuum.lean:261）一つ。
- 「translations」：`translations ι q d`（分母つきのベクトルの群）／`Translations`（組の型）／`admissibleTranslations`／`neighbourTranslation`（特定の行列）／`translationAway`。
- 「datum」：`datumY`, `pointDatumY`, `movedDatum`, `translatedPointDatumY`, `evaluatedDatum`（Schwartz 関数・テンソル）／`seesawDatum`（テンソル）／`IsChainDatum Ψ`（係数の関数）／`DoubleLiftData`, `Data P`。ファイル名 `GoodDatum.lean` の「GoodDatum」という宣言はない。
- 「zero term」と「constant term」：`zeroTerm`, `zeroTermFin`（分裂に沿う）／`constTerm`, `constTermAtStringMap`（次数に沿う）。docstring は「the finite constant term `zeroTermFin`」（AdmissibleEvaluation.lean:516, :561）と混ぜる。
- 「edge」「pair of edges」「double lift」「two consecutive lifts」「stage」「step」：ファイル名は EdgePairEvaluation、構造体は `DoubleLiftData`、docstring は「pair of edges」「double lift」両方。
- 「stage」：`IsStageCut j`（j 番目の外側の変数）／`unfoldStage k`（k+1 段後の関数）。
- 「vacuum」：`vacElem`／`P.intVacuum`（整な真空、`edgeVacuumScale` で比べる）／`Fock.vacVector`。

**F3'. 名前が中身を表さないもの** 【確】
- `…Scale_spec` 系（A8）。
- `IsScalingAtM`（D2）、`IsSplitSquarefree`（D4）、`selfOrConj`（C6）。
- `kroneckerOne`（NeighbourLattice.lean:573）：「g ↦ g ⊗ 1」。`latticeUnitary`：「(γκ) ⊗ 1」— 何の格子か名前にない。
- `starResidueClass`、`neighbourResidues`、`neighbourTranslationResidue`（NeighbourLattice.lean:662, :713, :951）：三段の「剰余を読む」関数で、違いは名前から読めない。
- `stackedDifference`、`stackedPositiveCoords`（UnfoldingStages.lean:305, :316）。
- `lastSource`/`lastTarget`（NeighbourLattice.lean:101, :104）：e と e''。「source/target」は辺の向きではなく X⁻ と X'' のこと。
- `Sandwich.lean`、`Frequency.lean`：証明の段の呼び名（1.4）で、主張にはその語が出ない。
- `chosenRatio`（GoodDatum.lean:48）= c/c̄、`flipScale`（AdmissibleEvaluation.lean:129）、`latticeScale`、`neighbourScale`、`lastScaling`、`scalingUnitary`、`scalingGenerator`：「scale/scaling」が別々の量に付く。

**F4'. 一つのファイルに別の主題が入っている** 【確】
- EdgePairEvaluation.lean（1,291 行）：有限の零項（:87–:690）、次数 0 の部分と辺の組（:702–:1218）、鎖 Y_k への当てはめ（:1224–）。`gradingY` という全体で使う定義が末尾にある。
- AdmissibleCombinations.lean：格子の基底・Gram 行列の符号（:78–:421）と、整な結合の計算（:423–）。前者は StandardLines の主題。
- UnfoldingStages.lean：一般の二段の展開（`New.Seesaw`、:65–:574）と、鎖の段（`New.Data`、:578–）、`twistIdele`（:964）、支持の補題。
- GoodDatum.lean：`New.Data` → `New.Seesaw`（一般の補題）→ `New.Data`。

### G. 存在を定義に置き換えた所（F7）

**G1. `_spec` で束ねた連言（数学の主張が「定義した成分の性質」になっている）** 【確】
- 一覧（主張は連言または `let … ; A ∧ B`）：`Grading.gluedFrameRows_spec`（GluedLevel.lean:63）、`zeroTermFinLatticeComponent_spec`・`zeroTermFinVacuumComponents_spec`・`finHeisenbergOp_add_vacElem_spec`・`zeroTermFin_finHeisenbergOp_add_spec`・`omegaVacuumScale_spec`（EdgePairEvaluation.lean:227, :365, :417, :430, :478）、`gradedBasisCoords_spec`・`localPoleQuotient_spec`（StandardLines.lean:253, :578）、`starResidueClass_spec`・`neighbourResidues_spec`・`neighbourTranslationResidue_spec`・`neighbourCosetRep_spec`（NeighbourLattice.lean:666, :718, :962, :1054）、`translationAway_spec`・`neighbourTranslationPhase_spec`（NeighbourVacuum.lean:184, :313）、`arrowTranslation_spec`・`evaluatedDatumScale_spec`・`gluedVacuumScale_spec`（GoodDatum.lean:297, :528, :581）、`stackedPositiveCoords_spec`（UnfoldingStages.lean:329）、`divisorPowerExponent_spec`・`Grading.cutIntegral_spec`（IntegralAsCosetSum.lean:70, :408）、`lowerChainCutScale_spec`・`gluedVacuumScale_seesawDatum_spec`（SeesawIdentity.lean:449, :633）、`sumCoeffs_spec`・`singleCoeffs_spec`・`bindCoeffs_spec`（AdmissibleCombinations.lean:514, :534, :561）。25 個。
- 特に読みにくいもの：
  - `translationAway_spec`：結論が四つの連言（ζ は冪根 ∧ y' は同じ分母 ∧ y' は N の上で 0 ∧ 等式）。
  - `neighbourTranslationPhase_spec`：同じく四つ。
  - `neighbourCosetRep_spec`：「代表系である」（∃!）が、`∀ a, z - rep a ∈ stdLattice ↔ a = (residue(-z), class z)` という形。
  - `starResidueClass_spec`, `neighbourResidues_spec`, `neighbourTranslationResidue_spec`：「ちょうど一つの y で整」が `∀ y, (… ∈ Ô) ↔ (… ∧ y₀ = y)`。
- 直し方：数学の主張（一意存在、分解、代表系）を主にし、具体的な式は「計算したいとき用」の補題に。

**G2. 定義が `.choose` に依る** 【確】
- `zeroTermFin`（EdgePairEvaluation.lean:100）：`(D.exists_isAdapted_and_frame_eq 1).choose.1`。`zeroTermFin_eq`（:107）は `(hg : g = (…).choose)` を仮定に取る。選び方によらないことは主張されていない（選び方で実の真空の動かし方が変わるので、定数倍の違いが出うる【推】）。
- `cutPoints`（A3）。`neighbourCosetRep`（NeighbourLattice.lean:1008）：`a.2.out.val`（商の代表）。`evaluatedTensor`：`(c i).out`。`stageCutoffs_exist` → `lowerChainCutScale β`。
- `seesawConst := (D.seesaw_identity …).choose`（Reduction/ShortAndEnough.lean:192、担当外）：A1 の c がさらに choose される。

**G3. `divisorPowerExponent`** 【確】（A4 に書いた。IntegralAsCosetSum.lean:67, :93, :156、Cut.lean:88, :173。）

**G4. `stringPoles`（StandardLines.lean:512）**：「極のある (添字, 素点) の有限集合」を作って `Nonempty` を言う形。元は「ある素点 w で …」という存在。`localPoleQuotient_spec` は `(hp : (m, w) ∈ stringPoles Y a u P y)` を仮定に取る。 【確】

### H. 型の行き来（F8）

**H1. 大きさ B：ℝ。値は自然数** 【確】
- `IsAdmissibleCoeffs … (B : ℝ)`。`bind` の界は `B * |B'| ≤ C`、`pure` は `|B| ^ m`、`map_bilinear` は `B * |B'|`（絶対値は B が負でありうるため）。実際の値は `1`, `D.residueMatrixCount`（ℕ → ℝ）、`D.residueMatrixCount ^ k`。`seesaw_identity` の証明は `h_size : (↑(B ^ (2 * D.m)) * B ^ (2ϱ+2) : ℝ) = D.M ^ (…)` を `push_cast; ring` で示す。
- 直し方：大きさを ℕ（または ℝ≥0）にすれば `|·|` が消える。下流（Size のフォルダ）が `Real.exp (D.x ^ 60)` と比べるので ℝ にしている【推】。

**H2. 重複度：ℕ → NNReal → ℂ、cutoff：ENNReal、ψ：NNReal** 【確】
- `coverMultiplicity : ℕ`（ncard）。`lintegral_indicator_inv_coverMultiplicity`（IntegralAsCosetSum.lean:238）で `(… : NNReal)⁻¹`、`cutSumAt` と `cutIntegral_spec` で `(… : ℂ)⁻¹`。`integral_indicator_smul_quotient`（:271）は `c : … → NNReal`, `b : … → ℂ`。`stdLevelIndex J : ℕ` → ℂ。`IsCutoff β`（ENNReal）。`integral_withDensity_mul_eq_mul`（:374）は α : ENNReal、ψ : NNReal。

**H3. 格子：AddSubgroup と Submodule (Ô E)**（E3）。

**H4. N：E の元と自然数**（F1' の末尾）。`Grading V N X s` の N は E の元、`gradingY` では `D.N`（ℕ）を E に送ったもの。AdmissibleEvaluation は `{N … : ℕ}` と宣言して `Grading V N …` に渡す（暗黙のキャスト）。`gluedGram (N : R) 0` と `gradedGram e (N : S)` も。

**H5. 付値：乗法的（`v x ≤ 1`、`WithZero.exp (-1)`）と、イデールの式（`powerIdele` の指数は ℤ）** 【確】
- 「同じ付値を持つ」が `∀ w, v (x w) = v (y w)` と書かれる（LevelIdeles.lean:53, :66, :90、StandardLines の `hc`、`MatchesDenominators`、GoodDatum.lean:73）。「x と y は同じイデアルを生成する」を一つの述語にしたい。

### I. そのほか

**I1. docstring が定義でなく定理を述べている／存在しない宣言だけを指す** 【確】
- `starResidueClass`（NeighbourLattice.lean:655–:662）：def の docstring が「If `t` is integral there, then … for exactly one family of residues `y`」という定理の文。`neighbourResidues`（:707–:713）、`neighbourFirstTranslation`（NeighbourVacuum.lean:291–:300）、`arrowTranslation`（GoodDatum.lean:279–:286）も同じ（定理の文が def に付き、`_spec` の方は一行）。
- `starResidueClass_spec`「The integrality criterion in `exists_class_star_idem_mul_mem_iff`.」、`neighbourResidues_spec`「The support identity in `exists_add_neighbourTranslation_mem_iff`.」、`neighbourSecondTranslation`「The second edge from `exists_sum_finHeisenbergOp_neighbourTranslation_eq` …」、`arrowTranslationPhase`・`arrowTranslation_spec`（`exists_arrowProduct_eq_smul_finHeisenbergOp`）、`gradedBasisCoords`・`gradedBasisCoords_eq_of_mulVec`（`SpansLattice.exists_gradedLatticeBasis_mulVec_eq`）：指している宣言は New にも Lib にも無い（grep で確かめた）。「Rewritten from」の注記とは別に、docstring の中身がその名前だけになっている。
- `neighbourTranslationPhase`（NeighbourVacuum.lean:307）：「The phase in `neighbourTranslationPhase` expressed in terms of the first summand.」— 自分を指している。
- `neighbourTranslationPhase_spec`（:312）：「The original neighbour translation identity with both shifts and the phase specified.」— 中身の説明がない。

**I2. docstring と主張のずれ（小）** 【確】
- `IsAdmissibleEval` の docstring（NeighbourVacuum.lean:76）「There is a constant `C` such that …」：C は引数で、存在は言っていない。同じ言い方が `isAdmissibleEval_doubleLiftEvalY`（GoodDatum.lean:175）、`evaluatedDatumScale_spec`（:515）、`gluedVacuumScale_spec`（:572）、`cutIntegral_spec`（IntegralAsCosetSum.lean:396「there is a constant `κ`」）、`lowerChainCutScale_spec`（SeesawIdentity.lean:440「There is a number `c`」）、`gluedVacuumScale_seesawDatum_spec`（:624「There is one number `C`」）にある。主張は具体的な定数についての等式。
- `seesaw_identity` の docstring「there is a number `c ≠ 0`」：型はそのとおりだが、A1 の事情は書かれていない。
- `cutMultiplicity_dvd_explicit_pow`（Cut.lean:169）docstring「divides some power `ϑ.normQ ^ n`」：主張は特定の指数。
- `latticeUnitary` の docstring「`(γ κ) ⊗ 1`」（NeighbourLattice.lean:577）と `coe_latticeUnitary`「`(diagonal κ * γ) ⊗ 1`」（:773）：可換なので同じだが（`commute_neighbourMatrix_diagonal`）、後者は `hP` を要る。
- `HasConsecutiveStrings` の docstring「`s - 1 - 1` (truncated subtraction)」：フィールドは `s'' = s' - 1`。同じ値。

**I3. 仮定として渡される「テータの積の定数」** 【確】
- 場所：UnfoldingStages.lean:250, :432 の `(hz : z ≠ 0) (hθ : ∀ f f', θ (arrowProduct f f') = z * (θ f * θ f'))`。
- 何が起きているか：`arrowProduct` のテータ値が積の定数倍、という事実が定理でなく仮定の形。`exists_integral_constTermAtStringMap_mul_eq` の証明の中で実際の z が供給されるはず【推：証明 79 行は読んでいない】。
- 直し方：その事実を定理にして z に名前を付ける（A7）。

**I4. 支持の補題の仮定「`y 0 ∈ D.chosenLevel`」と帰納法の形** 【確】
- 場所：UnfoldingStages.lean:1125。帰納法の仮定は `HasBoundedOrbit … k`（存在）で、結論は「すべての次数つき格子で界」（全称）。`HasBoundedOrbit.of_forall`（Sandwich.lean:242）が橋。二つの述語 `HasLatticeBounds`（点について）と `HasBoundedOrbit`（軌道について）の関係が、主張からは読みにくい。
- 直し方：「軌道のどの次数つき格子でも界が成り立つ」を一つの述語にし、帰納法をそれで回す【推】。

**I5. `IsScalingAtM`・`IsSplitSquarefree` の証明を引数に取る定義** 【確】
- `neighbourUnitary X X'' hπ`、`scalingUnitary hκ`、`latticeUnitary X' hπ hκ`、`neighbourLattice X' hπ hκ`、`awayLattice`、`AwayLatticeQuotient X' hπ hκ`（型）、`neighbourCosetRep {hπ} {hκ}`、`neighbourVacuumSum hπ hκ`、`evaluationScale hπ hκ`。和の添字の型 `(X' ⊕ Unit → P → ZMod N) × AwayLatticeQuotient (X' ⊕ Unit) hπ hκ` が証明項に依存する。D4 の束ね（`SplitPrime`, `PairScaling`）で消える。

**I6. `noncomputable def lastGrading {M : ℕ} (e : D.m = M)` の `e ▸ {…}`** 【確】
- 場所：EdgePairEvaluation.lean:1247。構造体を等式で移している。B5 と同じ根。

**I7. `Grading.SpansLattice` は `∃ k ∈ intGL …` という存在**（AdmissibleCombinations.lean:93） 【確】
- 「枠が標準の基底と同じ格子を張る」。補題はすべて `hL : Y.SpansLattice a π u` を仮定に取り、k を取り出して使う。格子の等式（`V.lattice 1 = span(columns of B)`）として述べる方が読める【推】。

---

## 3. ファイルごとの読んだ範囲

| ファイル | 行 | 定義・主張 | 証明 |
|---|---|---|---|
| AdmissibleCombinations.lean | 945 | 全部読んだ | 読んでいない |
| AdmissibleEvaluation.lean | 848 | 全部読んだ | `isAdmissibleEval_finEval`（:632–:673）だけ |
| Cut.lean | 378 | 全部読んだ | `exists_isStageCut`（:104–:128）、`cutMultiplicity_dvd_explicit_pow` |
| EdgePairEvaluation.lean | 1291 | 全部読んだ（`middleDoubleLift`, `lastDoubleLift`, `gradingY`, `lastGrading`, `doubleLiftEvalY` は定義の本体も） | 読んでいない |
| Frequency.lean | 354 | 全部読んだ | 読んでいない |
| GluedLevel.lean | 188 | 全部読んだ | 読んでいない |
| GoodDatum.lean | 624 | 全部読んだ | `absNorm_pow_mul_card_dvd_residueMatrixCount_pow`（:453–:479）だけ |
| IntegralAsCosetSum.lean | 465 | 全部読んだ | 読んでいない |
| LevelIdeles.lean | 157 | 全部読んだ | 読んでいない |
| NeighbourLattice.lean | 1098 | 全部読んだ | 読んでいない |
| NeighbourVacuum.lean | 419 | 全部読んだ | 読んでいない |
| Sandwich.lean | 271 | 全部読んだ | 読んでいない |
| SeesawIdentity.lean | 712 | 全部読んだ | `lowerChainCutScale_spec`、`exists_lowerChainUpTo_poincareAt_eq`、`seesaw_identity` |
| StandardLines.lean | 647 | 全部読んだ | 読んでいない |
| UnfoldingStages.lean | 1191 | 全部読んだ（`integral_theta_tripleWeil_eq_lift_comp` と `zeroTerm_stackedStringMap_planes` の `let` 以降は原文で確かめた） | `hasLatticeBounds_of_unfoldStage_ne_zero`（:1134–:1190）だけ |

担当外で定義を確かめたもの：Objects/Columns.lean:895–:1040（`Translations`, `gluedVacuum`, `gluedTensor`, `IsChainDatum`, `compositeLift`, `chainOfTensor`, `ChainTensor.IsInvariant`, `doubleLiftGluing`）、Objects/LiftLawsModuloN.lean:50–:75（`IsSplitLevel`, `residueOverN`）、Objects/Rows.lean:170（`latticeScale`）、Lib/Weil/Periods/PointLattice.lean:205–:230（`HasLatticeBounds`, `HasBoundedOrbit`）、Lib/Weil/Periods/ConstantTerm.lean:270–:300（`constTerm`, `unfoldStep`）、Lib/Weil/Periods/Equivariant.lean:268–:300（`IsEquivariant`, `sourceFn`）。

確かめていないこと（上で【推】と書いたもの以外）：
- `lowerChain`, `lowerChainUpTo`, `liftY`, `poincareAt`, `datumY`, `pointDatumY`, `liftKernel`, `twoKernelAction`, `arrowProduct`, `arrowTensor`, `tripleWeil`, `Grading`（構造体の本体）, `besselGroup`, `stringMap` の定義は読んでいない。筋のまとめのこれらに関する記述は、Seesaw 内の docstring と主張に基づく。
- 「同じ値である」と書いた式の同値（B2 の指数、E8、E9）は、手で確かめたか推測で、Lean で確かめてはいない。
- A1 の「c₀ ≠ 0 も C ≠ 0 も主張されていない」は、Seesaw の 15 ファイルの全主張と、`…Scale` の名前での New 全体の grep（使用箇所は Seesaw の 4 ファイルだけ）に基づく。
