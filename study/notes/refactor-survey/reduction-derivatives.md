# Reduction/ と Derivatives/ のリファクタリング候補（読むだけの調査）

パスはすべて `/Users/sugakubunka/LEAN_Projects/grh-lean/grh-snapshot/src/New/` からの相対。ファイルは一切書き換えていません（作業用の抜き書きはスクラッチパッドにだけ置きました）。

## 読み方についての断り（確かさに関わる）
- 40 ファイルすべてを、**証明の本体を落とした抜き書き**（定義の全文、定理の主張、docstring）で読みました。証明の中身は見ていません。
- Derivatives の大半（Field/ChosenPlaces と PrimeDecomposition の前半を除く）は、各 docstring を**先頭 2 行**に切って読みました。Derivatives については docstring の後半との食い違いは拾えていません。
- 主張が `let … :=` で始まる定理は抜き書きで結論が切れたので、7 件だけ個別に開いて確かめました（`norm_jet_minorProd_le_of_hasNormalForm`、`norm_jet_minorProd_le_of_isChargeExponent` の冒頭、`shortPairedOrbit_spec`、`localRamifiedSourceModule_spec`、`norm_jet_minorProd_jetSeries_le`、`behrendExponents_spec`、`toData_spec`）。ほかの `let` 始まり（`pairedOrbitLength_spec`、`frameCopies_spec` の一部、`unitLinearVector_spec`、`squareFrameVector_spec`、`iteratedDeriv_spec`、`copyDeriv_spec`、`coveringCongruenceChoice_spec`、`differentCyclotomicFactor_spec`、`zetaCorrectionUnit_spec`、`lowerPowerExponent_spec` ほか）の結論は見ていません。
- 「同じ量」と書いた所は、定義の式を読み比べた判断です。Lean で等しさを確かめたわけではありません（橋渡しの補題がある場合はその名前を書きました）。

## 候補（重要と思う順、25 個）

### 1. 枠のベクトルの一次形式が、少なくとも五つの形で定義されている
- 種類：1
- 場所：
  - `Derivatives/Vacuum/IntegralVacuum.lean:129` `zetaLinearSeries`
  - `Derivatives/Vacuum/TightFrames.lean:651, 655` `resolutionFormCoeff`、`resolutionLinearForm`
  - `Derivatives/FormalGroup/Resolution.lean:57, 115` `dagger`、`daggerForms`
  - `Derivatives/Vacuum/StandardDataProducts.lean:66` `resolutionVectors` と `:71` `dagger_resolutionVectors`
  - `Derivatives/Sharpness/Cases.lean:85` `Parameters.resolutionForms`
  - `Derivatives/Vacuum/ShortVectors.lean:610` `HasUnitLinearForm`（同じ式をじかに書く）
- 何が起きているか：どれも「座標 k で、係数が 定数 × conj(Φ_τ(w))」という形式です。
  - `resolutionFormCoeff a w i y = if y.2 = i.2 then a * conj (Φ y.1 (w i.1)) else 0`
  - `zetaLinearSeries` は `… if y.2 = j then Ω/q₁/areaScale * c * conj (Φ y.1 (ζ^k)) else 0`
  - `dagger_resolutionVectors` は `if x.2 = j.2 then conj (Φ x.1 (w j.1)) / ν else 0`
  - `resolutionForms` は `ιₚ (periodFactor * conj (Φ x.1 (w i)))`
  - 平行移動の点も三通りあります：`zetaCoord`（IntegralVacuum:108、トレースで書く）、`resolutionShift`（TightFrames:646）、`IsVacuumExpansion.jetSeries_eq_prod` の中のじか書き（StandardDataProducts:342–346）。
- どう直せそうか：「ベクトル w、座標 k、スカラー a の一次形式」を一つ定義し、ζ の冪の場合・ℂ_p に読む場合・1/ν で割る場合をその特殊化にする。
- 確かさ：定義はコードを読んで確かめた。互いにスカラー倍で一致するというのは式の読み比べ（橋渡しは `map_linearSeries_smul_dagger_resolutionVectors`、`resolutionForms_eq_smul`、`resolutionLinearForm_apply_eq_dotProduct`）。

### 2. 「テータ関数が枠に沿った積になる」という構造体が三つある
- 種類：1、9
- 場所：`Derivatives/Vacuum/IntegralVacuum.lean:139` `IsThetaProduct`、`Derivatives/Vacuum/TightFrames.lean:693` `IsResolutionProduct`、`Derivatives/Vacuum/StandardDataProducts.lean:325` `IsVacuumExpansion`
- 何が起きているか：三つとも `mem_finitePart` を持ち、「有理点 γ による平移の `jetSeries`（または `entireTheta`）が、`twistedTranslate` した関数を一次形式に代入したものの積」というフィールドを持ちます（`jetSeries_translate`、`entireTheta_translate`、`jetSeries_eq_prod`）。`IsThetaProduct` は ζ の冪の枠に固定、`IsResolutionProduct` は一般の枠と一般の因子、`IsVacuumExpansion` は枠と展開の係数を束ねています。
- どう直せそうか：`IsResolutionProduct` を基本にして、ほかの二つを「それ＋追加の性質」として書く。
- 確かさ：フィールドの主張はコードを読んで確かめた。片方が他方の特殊化として実際に導けるかは証明を見ていないので推測。

### 3. `resolutionVectors` という同じ名前が、別の定義二つに使われている
- 種類：6
- 場所：`Derivatives/Vacuum/StandardDataProducts.lean:66` `New.resolutionVectors`、`Derivatives/Sharpness/Cases.lean:95` `New.Data.resolutionVectors`
- 何が起きているか：前者は `Pi.single j.2 (w j.1 / ν)`（Eⁿ の中で、自然数 ν で割る）。後者は `w i / algebraMap P.K (P.E D.towerExp) D.piMBar`（E¹ の中で、K の整数 π̄_M で割る）。どちらも「枠を割って単位の分解にする」役ですが、添字の型も割る数も違います。
- どう直せそうか：一方を `resolutionVectorsDivNat`／`…DivPiM` のように分けるか、割る数を E の元の引数にして一本にする。
- 確かさ：コードを読んで確かめた。

### 4. データの構造体が四つあり、m と r の決め方が三通りに書かれている
- 種類：1、3
- 場所：`Reduction/Data/AdmissibleData.lean:86` `Data`、`Reduction/Data/Existence.lean:691` `Parameters.IsAdmissibleData`、`:732` `Data.HasFields`、`:878` `AdmissibleFieldBounds`、`:370` `IsPrincipalLevelPrime`
- 何が起きているか：
  - `AdmissibleFieldBounds` の 17 個のフィールドは、`Data` の不等式のフィールドを `log x` などで書き直した写しです（`exp_logX : exp (log x) = x` など）。
  - `IsAdmissibleData` は `levelPrime_prime`／`levelPrime_modEq_one`／`levelPrime_mem` を並べますが、同じ三つ組の `IsPrincipalLevelPrime` がすでにあります。
  - m は三通り：`IsLeast {n | (∃ j, n = 2 ^ j) ∧ √x ≤ n} m`（Existence:694、1124）、`reductionBinaryRank y = 2 ^ (lowerPowerExponent 2 (exp (y/2)) + 1)`（:497）、`Data` のフィールド `binaryPowerIndex_spec : m = 2 ^ (rankPowerIndex 2 m + 1) ∧ towerExp = (rankPowerIndex 2 m + 1) * 22`（AdmissibleData:127）。
  - `rankPowerIndex b r := (Nat.log b r).pred`（:77）は「存在」を消すための道具で、名前は rank なのに m（持ち上げの回数）にも使われます。
- どう直せそうか：`Data` の m、r を「2 の冪、3 の冪の指数」e_m、e_r から決め（towerExp = 22·e_m）、`IsAdmissibleData` は `IsPrincipalLevelPrime` を使い、`AdmissibleFieldBounds` は `Data` の不等式部分を切り出した構造体と共有する。
- 確かさ：コードを読んで確かめた（towerExp が決まる成分であること自体は既知とのことなので、ここは構造体の重なりと三通りの書き方の指摘）。

### 5. `logLevelTarget` と `Parameters.logLevelMin` は同じ量で、log N の範囲も三度述べられている
- 種類：1、2
- 場所：`Reduction/Data/AdmissibleData.lean:72` `logLevelMin`、`Reduction/Data/LevelAndTwists.lean:202` `logLevelTarget`、`:208` `logLevelTarget_eq_logLevelMin`
- 何が起きているか：式が同じです（`m * ((∑ log κ) / f) + (m - 1) * log (M * rd_E / (2π)) - 15/2 * logB`）。範囲も二組ずつあります：`Parameters.logLevelMin_mem_Icc`（AdmissibleData:351）と `logLevelTarget_mem_Icc`（:216）、フィールド `log_N_mem`（AdmissibleData:169）と `log_N_mem_Icc_logLevelTarget`（:232）。さらに丸めた `log_N_mem_Icc`（:238、`30 * m * logB`）があります。引数つきの版があるのは、N を作る前に使うためと docstring にあります。
- どう直せそうか：`D.logLevelTarget` を `abbrev`（定義で `P.logLevelMin …`）にして、D 版の補題を一行の系にする。
- 確かさ：コードを読んで確かめた。

### 6. `divisibilityError` は `allowedLoss` の別名で、補題も言い直し
- 種類：1、2、8
- 場所：`Reduction/ShortAndEnough.lean:45` `divisibilityError`、`:48, 54, 64` の三補題
- 何が起きているか：`def divisibilityError : ℕ → ℝ := D.allowedLoss`。`allowedLoss` は `UpperBound/Size/Estimates.lean:322` にあり、`if p ∈ smallNonsplitPrimes then 2 * D.loss p else if p = D.N then 2 * D.m * D.f * D.b else 0` です。三つの補題の docstring は「The proof now applies …」という経過の説明で終わっています。
- どう直せそうか：別名をやめて一つの名前にし、err_l の式（場合分け）が Theorem A の近くで読めるようにする。
- 確かさ：コードを読んで確かめた。

### 7. 主不等式まわりの誤差が、数のままじかに書かれている
- 種類：4
- 場所：
  - `Reduction/ShortAndEnough.lean:261`（`D.f * D.a * D.logB ^ 4`）、`:348, 380`（`2 * D.errorUnit`）、`:417–418` と `:456–457`（`5 * D.targetDim * log (1 + 2 * D.b ^ 2)`、`1 - 4 / D.b ^ 2`）
  - `Reduction/MainInequality.lean:92`（`D.f * D.a * D.logB ^ 5`）
  - `Reduction/PrimeSums.lean:240, 259, 272`（`20 * y * logB`、`25 * y * logB`）、`:293`（`x ^ 4 * f * a`）
  - `Reduction/OneSidedBound.lean:38`（`logB ^ 6 / m`）、`:132`（`(64 * φ(q₀) + 3) * x ^ (-1/2 + 6ε)`）、`:80, 100`（`x ^ (ε/12)`）
- 何が起きているか：`errorUnit = f a log³ b` という単位はあるのに、定理 A (a) は `errorUnit * logB` と書かず、じかに書いています。MainInequality の冒頭の表（size：`f a log⁴ b`、index：`20 log(1+2b²)·f a log³ b`、covolume：`3 f a log⁴ b`）が、主張には現れません。
- どう直せそうか：`star_inequality` の手前に「A の誤差 ε_A、指数の誤差 δ、C の誤差 ε_C が与えられたら `m·rem ≤ 2(ε_A + 2δ/dim + ε_C)`」という形の補題を置き、具体的な大きさの比較（`≤ f a log⁵ b`）を最後の一歩に分ける。
- 確かさ：主張の数はコードを読んで確かめた。「仮定の誤差→結論の誤差」の形に分けられるという点は、モジュールの docstring の表からの推測（`star_inequality` の証明は読んでいない）。

### 8. `x ^ 42` が三つのファイルにくり返し現れ、`IsNearWeights` があるのに同じ条件がじか書きされている
- 種類：4、1
- 場所：`Reduction/Data/LevelAndTwists.lean:77, 93, 114`、`Derivatives/Sharpness/Cases.lean:304` `IsNearWeights`、`Derivatives/Sharpness/BoundAttained.lean:337, 386`、`Derivatives/Sharpness/NearPairs.lean:261, 455`
- 何が起きているか：`shiftedWeight_mem_Icc : … ∈ Icc (weight σ) (weight σ + D.x ^ 42)`（i ≤ 4m のとき）が元で、`x^42` は (4m+1)·r⁸ を上から押さえる数と読めます。`IsNearWeights` は「κ ≤ l ≤ κ + x^42」の構造体ですが、最終定理 `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff` の仮定は `hl : ∀ τ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42` とじか書きです（添字の型が `D.Φ → ℕ` と `D.Φ × Unit →₀ ℕ` で違うため）。
- どう直せそうか：`D.weightSlack`（重みのずれの上限）のような名前を付け、`IsNearWeights` を添字の型によらない形で一つにする。
- 確かさ：現れる場所と主張はコードを読んで確かめた。「42 は (4m+1)r⁸ から来る」は補題の並びからの推測。

### 9. 12 個と 6 個の写しが、数のまま型と主張に入っている
- 種類：4
- 場所：`Derivatives/Sharpness/BoundAttained.lean:135` `twelveSpace`、`:146` `twelveTaylor`、`:176`（`e b i * 3 ≤ c i`）、`:235, 299`（`D.M ^ (D.f * 12)`、`vacuumScale ^ 12`）、`Derivatives/Sharpness/LeastValuation.lean:509`（`δ : Fin 6 → ℤ_[p]`）、`Derivatives/Sharpness/Couplings.lean:516`（`Fin 6 → ℂ_[p]`）、`Derivatives/Sharpness/Cases.lean` の `LeastValLE … 6`／`… 12`
- 何が起きているか：`LeastValLE` 自体は写しの数 n を引数に持ちますが、使う側は 6 と 12 に固定です。6 は「δ₀ = 1 と、二乗の和が 0 になる 5 個」（`padicInt_sum_four_squares`、`scaledThetaProd_mem` の仮定 `∑ δ c ^ 2 = 0`）から、12 = 6 + 6 は Cases の節の説明（「six copies carry couplings and six supply the remaining degrees」）から来ると読めます。
- どう直せそうか：「二乗和が 0 になる n 個の p 進整数がある」を仮定にした n の版を述べ、6 と 12 は最後に代入する。
- 確かさ：数が現れる場所はコードを読んで確かめた。6 と 12 の由来は docstring と補題名からの推測。

### 10. `IsChargeExponent` の条件は `IsExemptPair` の特別な場合で、定理の一つは同じ条件をもう一度じか書きしている
- 種類：1、2、6
- 場所：`Derivatives/Divisibility/Count.lean:316` `IsChargeExponent`、`Derivatives/Divisibility/NullFrames.lean:138` `IsExemptPair`、`Count.lean:589, 666, 711` の三定理、`Derivatives/Vacuum/Divisibility.lean:254`
- 何が起きているか：`IsChargeExponent` の前提 `τ ∈ ev ∨ h = 1 ∧ partner τ ∈ ev` は、`IsExemptPair ev σ σ' h h' := h = 1 ∧ (σ ∈ ev ∨ h' = 1 ∧ σ' ∈ ev)` の h := 1 の場合と同じ式です。`norm_jet_minorProd_le_of_charges` は `IsChargeExponent` を使わず、`κ τ 1 ≠ 0 → κ (partner τ) h ≠ 0 →` を足した条件をじかに書きます。同じ集合が `ev`／`marked`／`erasedPlaces`、同じ指数が `w`／`chargeExp` と呼ばれます。
- どう直せそうか：`IsChargeExponent` を `IsExemptPair` で定義し、「κ に現れる高さだけ」の版は κ を引数にした述語にして、印の付いた場所の名前を一つにする。
- 確かさ：コードを読んで確かめた（式の一致は読み比べ）。

### 11. `CongruenceChoice` は `ℕ → Bool` 四つで、`Option` で種類を選ぶ。同じ和が局所定義で三度書かれている
- 種類：7、1
- 場所：`Derivatives/Divisibility/NullFrames.lean:143` `CongruenceChoice`、`:210` `imposes`、`:238` `coveringCongruenceChoice`、`:129` `deductionTerm`、`Derivatives/Divisibility/Count.lean:404–412`
- 何が起きているか：
  - `imposes : PairingSide → Option (Fin h) → Bool` は `none` =「組にかかる合同」、`some k` =「成分 k にかかる合同」。
  - `coveringCongruenceChoice` は `decide (if h = 1 then σ ∉ marked ∧ oneAtSource else neOneAtSource)` のように命題を Bool に落としています。
  - `deductionTerm` の中の `t`、`r`、`B` と `coveringCongruenceChoice` の中の `oneCols`、`neOneCols`、`neOneBoxes` は同じ式の `let` です。Count の `heightOneColumns`／`lowColumnCount`／`lowBoxCount`（既知とのこと）とも同じ式で、違いは印の付いた場所を除くかどうかだけです（橋渡しは `deductionTerm_empty`、`deductionTerm_eraseHeightOne`）。
- どう直せそうか：合同の種類を `inductive CongruenceKind | pairing | entry (k)` にし、選択を「(側, 高さ) → 種類の集合」か `Prop` 値にする。三つの数は NullFrames に一度だけ定義して両方から使う。
- 確かさ：コードを読んで確かめた。

### 12. `squareFrame*` は `Bool` で二つの枠を選んでいる
- 種類：7、3
- 場所：`Derivatives/Vacuum/StandardDataProducts.lean:218` `squareFrameBase`、`:223` `squareFrameIndex`、`:233` `squareFrameVector`、`:240` `squareFrameVector_spec`
- 何が起きているか：`squareFrameBase : Bool → ℕ | true => pairedOrbitLength s | false => q₁ s`、添字の型も `Bool → Type` です。使う側は `let b := decide (p ∣ P.q₁ s)`。つまり「p が q₁ を割るなら組にした軌道の枠、割らないなら ζ の冪の枠」を真偽値で選んでいます。添字に `Fin (… * 1)` という `* 1` も残っています。docstring は三つとも経過の注記だけです。
- どう直せそうか：`inductive FrameKind | zetaPowers | pairedOrbit` にするか、「p と互いに素な長さの枠が存在する」という主張に戻して二つの枠を別々の補題にする。
- 確かさ：定義はコードを読んで確かめた。`squareFrameVector_spec` の結論は見ていない。

### 13. `HasLogBound` は上界と下界を `Bool` で選ぶ
- 種類：7、3
- 場所：`Reduction/Data/Magnitudes.lean:53` `HasLogBound`、`:174, 177` `HasLogUpper`／`HasLogLower`
- 何が起きているか：`out : if u then |F| ≤ exp l else exp l ≤ F`。インスタンスの指数は `(if u then 11 else 10) * D.logB`、`5 * D.logX + (if u then 3 else -2)` のような形になり、読む人は u で場合分けして二つの不等式に戻す必要があります。クラスは D を引数に取りますが、docstring の通り不等式は D によりません（既定の証明で D を使うため）。`log F` のインスタンス（:365）の指数 `max (99 + log logB) (max l (-l') - 99 * logB) + 1` は、証明の都合がそのまま主張に出ています。
- どう直せそうか：数学として読む補題（`M_mem_Icc`、`rootDisc_mem_Icc` のような `∈ Icc` の形）を表に出し、`HasLogBound` のインスタンスは「自動で比較するための仕掛け」として別の節にまとめる。
- 確かさ：コードを読んで確かめた。

### 14. 分解しない素数の「惰性か分岐か」が、その都度 `if p = d` や連言の選言で書かれている
- 種類：7
- 場所：`Derivatives/FormalGroup/Exponent.lean:56` `leastFlatDegree`、`:131` `ramified_or_inert`、`:744`、`Derivatives/Divisibility/Count.lean:426` `predictedDivisibility`、`Derivatives/Sharpness/Cases.lean:585` `chiK_eq_neg_one_of_ne`
- 何が起きているか：`ramified_or_inert : p = d ∧ primeNorm d p = p ∨ p ≠ d ∧ chiK d p = -1 ∧ primeNorm d p = p ^ 2`。分岐の場合の係数は `if (x.1 : ℕ) = 0 then if x.2 = 0 then l * half else l else 2 * l`。`predictedDivisibility` には `if p = d then 1/2 * ∑ … else 0`。π_p、q_p、ρ_p、I_p°、i₀ がすべて同じ場合分けで決まります。
- どう直せそうか：`inductive NonsplitKind | inert | ramified` と「p の種類」を返す関数を置き、q_p、π_p、ρ_p、I_p°、i₀ をその種類の関数として一か所に表にする。
- 確かさ：ここにある定義と主張はコードを読んで確かめた。`primeNorm`、`piPrime`、`varpiValuation`、`partnerExponents` の定義は Lib 側で、見ていない（docstring の説明による）。

### 15. `IsIdOrConjWithSign c e` と `frobElem` は、符号を整数 ℤ で持つ
- 種類：7、3
- 場所：`Derivatives/Field/PrimeDecomposition.lean:477` `frobElem`、`:481` `IsIdOrConjWithSign`
- 何が起きているか：`IsIdOrConjWithSign c e := c = RingEquiv.refl _ ∧ e = 1 ∨ c = starRingAut ∧ e = -1`。e は c から決まるのに別の引数です。`frobElem (s p) : P.Φ s × ℤ := (placeOfInt s (chiK d p * p), chiK d p)` も、第二成分は ±1（p ∣ d なら 0）を ℤ で持ち、`P.Φ s × ℤ` をモノイドとして冪を取ります。
- どう直せそうか：`Gal(E/ℚ)` の中の {1, 共役} を二元の型（または `ℤˣ`）にし、c をその元から決まる自己同型として、`Φ × ℤˣ` で述べる。
- 確かさ：コードを読んで確かめた。

### 16. 名前のない仮定がくり返されている（その一：格子と整性）
- 種類：9、1
- 場所：`Derivatives/Vacuum/ShortVectors.lean`、`TightFrames.lean`、`StandardDataProducts.lean`、`JetIntegrality.lean`、`Derivatives/FormalGroup/Resolution.lean:71` `IsIntegralAbove`、`Derivatives/Vacuum/IntegralVacuum.lean:338` `integralAfter`
- 何が起きているか：
  - 「y が格子 𝔞₀ に入る」は、すべて `finiteImage id y ∈ Ô (P.E s)` と書かれます（grep で 26 行）。
  - 「p の上で整」は三通り：`IsIntegralAbove p y`（E の元）、`x ∈ integralAfter δ fun w ↦ ↑p ∈ w.asIdeal`（アデールのベクトル、12 行。δ = 1 の場合が多い）、`g ∈ integralAbove n p`（群の元）。
  - 「w が p の上にある」は `(p : 𝓞 (P.E s)) ∈ w.asIdeal` のじか書きで、PrimeDecomposition と WeilData のほぼ全補題の仮定です。
- どう直せそうか：`P.a₀ s`（部分加群）か述語 `MemA₀`、`w.LiesOver p`、`IntegralAbove p δ` を定義して置き換える。
- 確かさ：コードを読んで確かめた（行数は grep の結果）。`integralAbove` の定義は UpperBound 側で、見ていない。

### 17. 名前のない仮定がくり返されている（その二：ϖ、c_ϖ、Y、素数の窓）
- 種類：9、4
- 場所：`Derivatives/FormalGroup/Exponent.lean:596, 609, 623, 700, 739`、`Derivatives/Divisibility/NormalForm.lean:53–57, 148, 279`、`Reduction/Data/Existence.lean:392, 656, 1035`
- 何が起きているか：
  - `hY : ∀ n, piPrimeInt d ∣ coeff n Y - if ∃ j, n = primeNorm d p ^ j then 1 else 0`（Y ≡ ∑ z^{q^j}）が 5 回。
  - `rescale ϖ C.formalParam = ϖ • seriesToCp Y` と `‖ϖ‖ = p ^ (-varpiValuation d p)` が多数（後者は grep で 23 行）。
  - `c_ϖ = ϖ ^ (p + 1) / p` と上界 `p ^ (-(1 / (p - 1)))` は docstring には c_ϖ と書いてあるのに、定義はありません。
  - Existence では `∃ p, p.Prime ∧ p ≡ 1 [MOD …] ∧ log p ∈ Set.Icc U (U + W)` という「窓」の仮定が三度。
- どう直せそうか：`IsUniformizerScale d p ϖ`、`cVarpi ϖ`、`IsFrobeniusSum Y`、`HasPrimeInWindows q W I` のような述語と定義を置く。
- 確かさ：コードを読んで確かめた。

### 18. 枠の長さが複素数と自然数で二度定義され、整数に戻すための切り捨てが定義に入っている
- 種類：1、3
- 場所：`Derivatives/Vacuum/ShortVectors.lean:471` `dualResolutionFactor`、`:557` `pairedOrbitLength`、`:93` `pairedFrameLength`、`:232` `orbitSquaredLength`、`:163` `realIntegerCoord`、`:455` `generatorPowerTrace`
- 何が起きているか：`dualResolutionFactor : ℂ := q₁ * (1 + ∑ᵢ ∑_τ ‖Φ τ (eᵢ)‖²) + (β^j + conj β^j)`。`pairedOrbitLength : ℕ := pairedFrameLength (q₁ * (1 + ∑ᵢ orbitSquaredLength eᵢ)) (generatorPowerTrace d j)` は同じ数を、`⌊∑‖Φ τ y‖²⌋₊`、`⌊z.re⌋`、`toNat` で自然数にしたものです。`le_b_of_eq_dualResolutionFactor` は `(h : ℂ) = P.dualResolutionFactor …` を仮定に取ります。
- どう直せそうか：ノルムの和を `Algebra.trace`（整数値）で定義し、長さ h を初めから ℕ（または ℤ）の式として一度だけ定義する。
- 確かさ：定義はコードを読んで確かめた。二つが等しいことは式の読み比べ（`shortPairedOrbit_spec` の証明が `pairedOrbitLength_spec` の結果を `le_b_of_eq_dualResolutionFactor` に渡しているのは確かめた）。

### 19. 選択（`.choose`）と「見つからなければ 0」の探索で定義された対象
- 種類：3、8
- 場所：
  - 選択：`Reduction/ShortAndEnough.lean:192` `seesawConst`、`Derivatives/Field/ChosenPlaces.lean:161, 270, 274` `chiMLocalRoot`／`chiZero`／`chiM`、`Derivatives/Vacuum/IntegralVacuum.lean:320` `vacuumScale`、`Derivatives/Vacuum/TightFrames.lean:87, 92, 104` `cmCurve`／`cmPeriod`／`chowlaSelbergUnit`
  - 探索：`Reduction/Data/FieldsAndPlaces.lean:487` `zetaExponent`、`Reduction/Data/Existence.lean:83, 98, 436` `lastIndex`／`behrendRadius`／`firstSquareCoordinate`、`Derivatives/Field/PrimeDecomposition.lean:308, 620` `zetaFactorPhase`／`residueFrobeniusExponent`、`Derivatives/Vacuum/ShortVectors.lean:653` `cyclotomicBlockCount`、`Derivatives/Field/ChosenPlaces.lean:113` `chosenLevelPrimeIndex`、`Reduction/Lattices/Colength.lean:257` `colengthExponent`
- 何が起きているか：探索の方は `((range N).filter P).sup id` や `find? … getD 0` で、条件が成り立たないときは意味のない値になります。数学的な中身は `_spec` を読まないと分かりません。`zetaFactorPhase` は `def … := by classical; let …; exact …` とタクティクで定義されています。`vacuumBoundConst := ⌈torsionValueBound⌉₊ + 2` の `+ 2`、`vacuumBoundConst_spec`（:240）が後で定義される `IsVacuumScale`（:306）の中身を書き出した `∃ c ≠ 0, … ∧ …` であること、も同じ種類です。
- どう直せそうか：数学で「一つ選んで固定する」もの（周期、指標、定数）は、性質を束ねた構造体と「存在する」の組にして選択を一か所に集める。探索の定義は `Nat.find` か「存在して一意」に戻す。`vacuumBoundConst_spec` は `∃ c, IsVacuumScale s c` と書く。
- 確かさ：定義はコードを読んで確かめた。

### 20. 「重み」の添字と文字が、ファイルごとに違う
- 種類：6、8
- 場所：`Reduction/Data/AdmissibleData.lean:256, 259` `shiftedWeight`／`liftWeight`、`Reduction/Data/LevelAndTwists.lean:35, 158–165` `targetParameter`、`Derivatives/Field/ChosenPlaces.lean` 冒頭と `:268, 283`
- 何が起きているか：
  - `shiftedWeight i σ = κ + (i + 1) * halfGap`、`liftWeight j = shiftedWeight (2 * j)`。
  - LevelAndTwists の冒頭は「`D.shiftedWeight i σ` は s = i/2 での κ_s = κ + (s + 1/2)Δ」と書き、`targetParameter` は `-D.shiftedWeight (2 * (i + 1 - D.k) + 1) v` を「−κ_{1/2}, −κ_{3/2}, …」と呼びます。補題 `targetParameter_eq` では同じものが `halfGap - liftWeight (i + 2 - k)` になります。つまり添字が、整数 i、半整数 s、整数 j の三つの数え方です。
  - ChosenPlaces では同じ重みを `w₀`、`w_j(σ)` と書き、その `w` は同じファイルで有限素点の名前でもあります（Derivatives ではさらに枠のベクトル、チャージの指数も `w`）。
  - `CriticalPair` の docstring は「A pair」で、`negWeight ≤ 4 * D.b` の 4b は説明がありません（`liftWeight_le_two_mul_b` は 2b）。
- どう直せそうか：`shiftedWeight` を「半整数の段 s」を引数にする一つの定義にするか、`liftWeight` と「中間の重み」の二つの名前に分け、文字は κ_j に揃える。
- 確かさ：コードと docstring を読んで確かめた。

### 21. 枠と尺度の呼び名が揃っていない。ファイル名と中身もずれている
- 種類：6、8
- 場所：`Derivatives/Vacuum/ShortVectors.lean`（見出しは「Tight frames in 𝔞₀」）、`Derivatives/Vacuum/TightFrames.lean`（見出しは「Scale of theta Taylor series, tight frames, jet series along lines」）、`Derivatives/FormalGroup/Resolution.lean:64` `IsResolution`、`TightFrames.lean:119–130`、`Derivatives/Sharpness/Cases.lean:100` `taylorScale`
- 何が起きているか：
  - 枠の定数 M が、docstring で「length」「frame bound」「factor」（`dualResolutionFactor`）と呼ばれます。「tight frame of length M」（`IsTightFrame`）と「resolution of the identity／Parseval frame」（`IsResolution`）は、M = 1 かどうかと E か Eⁿ かの違いです（橋渡しは `IsTightFrame.isResolution`、`Data.isResolution_resolutionVectors`）。
  - 尺度は `areaScale`、`periodFactor`、`jetScale`、`taylorScale`、`vacuumScale`、「period scale」（docstring だけ）があります。`jetScale = periodFactor * areaScale / cmPeriod`、`taylorScale = ιₚ (periodFactor * conj piMBar)` で、`twelveTaylor` の尺度は `conj piMBar * jetScale` です。
  - `vacuumRoot` は docstring で s₀ と呼ばれ、s（塔の指数）、s_∞、s_fin と紛れます。
- どう直せそうか：「長さ M の枠」に呼び名を統一して `IsResolution` を「長さ 1 の枠（Eⁿ 版）」と位置づけ、尺度は一か所に表（名前、式、絶対値、どの補題か）を置く。ファイル名は中身に合わせる。
- 確かさ：コードと docstring を読んで確かめた。`IsTightFrame` の定義は Lib 側で、見ていない（各ファイルの docstring の説明による）。

### 22. ほぼ同じ補題の組（Derivatives）
- 種類：2、1
- 場所と中身：
  - `Derivatives/FormalGroup/Exponent.lean:98` `integralCoeffSeries` と `:259` `integralCoefficients`：どちらも `PowerSeries.mk fun n ↦ ⟨coeff n F, _⟩` で、整性の証明の渡し方だけが違います。
  - `Derivatives/FormalGroup/Resolution.lean:163` `rescale_subst_linearSeries_eq_subst_smul`、`Derivatives/FormalGroup/ThetaProducts.lean:75` `rescale_subst_linearSeries`、`:359` `rescale_subst_linearSeries_coe`：「g(∑c z) の変数を a 倍する」を三通りに。
  - `ThetaProducts.lean:383` `rescale_mem_range_of_mem_multiSeriesRing` と `Derivatives/Sharpness/LeastValuation.lean:609` `rescale_mem_range_seriesToCp_of_mem_multiSeriesRing`：結論が同じで、μ が整であることの書き方だけが違います。
  - `Derivatives/Vacuum/IntegralVacuum.lean:387` `norm_gal_intVacuum_le` と `:422` `norm_ringEquiv_intVacuum_le`：同じ上界で、前者は後者の特別な場合。
  - `Derivatives/Vacuum/Divisibility.lean:61` `norm_jet_jetSeries_le_one` と `:104` `norm_jet_jetSeries_le_pow`。
  - `Derivatives/Field/WeilData.lean:423` `v_neg_inv_sqrtNegDInE_mul_alpha_mul_star` と `:471` `v_weilData_j_mul_alpha_mul_star`：`weilData_j_eq` が `rfl` なので同じ主張。
  - `Derivatives/Sharpness/Couplings.lean:513` `exists_prod_rescale_rescale_thetaProd_eq` と `LeastValuation.lean:509` `exists_scaledThetaProd_mem_mul_eq_one`：どちらも「六つの尺度をかけた写しの積が単数」。
- どう直せそうか：それぞれ一般の方を残し、他方は一行の系にする（または消す）。
- 確かさ：主張はコードを読んで確かめた。片方が他方から「すぐ出る」かは証明を見ていないので、WeilData の組と `integralCoeffSeries` の組以外は推測。

### 23. 相対差積の主張が、束ねた形とばらした形で重なっている
- 種類：2、5
- 場所：`Derivatives/Field/PrimeDecomposition.lean:160, 217, 233, 238, 254, 269, 272`
- 何が起きているか：`differentIdeal_eq_span_and_adjoin_eq_top`（A ∧ B）、その二つの射影 `differentIdeal_eq_span_derivative_cyclotomic` と `adjoin_eq_top_of_isPrimitiveRoot`、三つを束ねた `relDifferent_spec`（`… ∣ q₁ ∧ span {…} = differentIdeal … ∧ (𝓞 K)[z] = ⊤`、節の題は「Summary」）、ζ に特殊化した `relDifferentGen_dvd_q₁` と `differentIdeal_eq_span_relDifferentGen`。式 `(cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z` が主張に 8 回現れます。
- どう直せそうか：`relDifferentGen` を「原始根 z に対する P'(z)」の定義にして先に置き、束ねた補題はやめて三つの性質を別々に一度ずつ述べる。
- 確かさ：コードを読んで確かめた。

### 24. Reduction の中の言い直しと束ね
- 種類：2、5
- 場所と中身：
  - `Reduction/ShortAndEnough.lean:415` `exists_le_finrank_iSup_range_normalizedPoincare` と `:453` `enough_forms`：後者は前者に `0 < D.targetDim ∧` を足しただけ（`targetDim_pos` は :408 に別にある）。
  - 重みの値：`Data.weight_eq`（フィールド）、`Reduction/Data/Magnitudes.lean:110` `weight_eq_ite`、`:116` `cast_weight`、`Derivatives/Sharpness/NearPairs.lean:356, 361` `weight_of_notMem`／`weight_of_mem`。
  - π_M のノルム：フィールド `piMBar_mul_star`、`Derivatives/Field/ChosenPlaces.lean:83` `piM_mul_star`、`Derivatives/Sharpness/Cases.lean:103` `piMBar_mul_conj`。`piMBar_ne_zero`（ChosenPlaces:90）と `coe_piMBar_ne_zero`（Cases:106）。
  - 合同条件：`levelPrime_modEq_one_q₂_sq`（フィールド）、`Magnitudes.lean:148` `levelPrime_modEq_one`（法は `P.q₁ D.towerExp * P.d`）、`:153` `dvd_levelPrime_sub_one`。N の方の `N_modEq_one`（LevelAndTwists:226）は同じ法を `D.cyclotomicConductor` と書きます。
  - 素数和の同じ恒等式：`Reduction/Zeros/PrimeError.lean:196` `primeRemainder_eq_sum_posPart`、`:213` `primeRemainder_eq_sum`、`Reduction/PrimeSums.lean:49` `sum_lambdaKResidueClass_mul_posPart`。
  - 定数 c₁ = `(logDerivMean P.d 1 1).re` は PrimeSums の定義と主張に名前なしで 4 回現れ、`re_logDerivMean_one`（PrimeError:164）によれば `-1 - chowlaSelbergConst d` です。
  - 長い連言：`eventually_exists_data`（Existence:1119、7 個）、`reductionRanks_spec`（:510、5 個）、`scale_inequalities`（Magnitudes:81、`Data` のフィールド 5 個の写し）、`shortPairedOrbit_spec`（ShortVectors:854、5 個＋入れ子の `let`）。
- どう直せそうか：重みと π_M は「自然数の式」と「実数への写し」を一組だけ残す。c₁ に名前を付ける。`enough_forms` は一つにまとめる。
- 確かさ：主張はコードを読んで確かめた。

### 25. 「行列で族を運ぶ」概念が四つあり、「素数の有限集合ごとの和が c 以下」が名前なしで五度書かれている
- 種類：1、9、3
- 場所：`Reduction/Lattices/Colength.lean:38` `ColengthDvd`、`:108` `IsOntoUpToColength`、`Reduction/Lattices/TwistedLattice.lean:79` `PrimePadicIso.Carries`、`:163` `IndexLe`、`Reduction/Lattices/Heights.lean:45` `HeightLe`
- 何が起きているか：
  - `ColengthDvd M N z` は「M の有限族を、det ∣ z の行列で N に運べる」。`Carries u y M a` は「行列 u が族 y を M に運び、`l^(-a) ≤ ‖ι(det u)‖`」。`IndexLe` は後者を各 ι で存在させたもので、橋渡しは `indexLe_of_colengthDvd`。
  - `IsOntoUpToColength p M n y c` は実数 c を取り、中で `∃ l : ℕ, l ≤ c ∧ ColengthDvd … (p ^ l)` と自然数に戻します。`colengthExponent c := ⌊c⌋₊` はそのための定義で、`colengthExponent_spec` の docstring は「for some natural number l ≤ c」のままなのに、主張は ⌊c⌋ に固定されています。
  - `∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → α + ∑ l ∈ T, … ≤ c` という形が `HeightLe`（:52）、`of_mul_le`（:113）、`of_le`（:129）、`IndexLe`（:166）、`indexLe_of_colengthDvd`（:194）にあります。
  - `normSqAt` は `TwistedLattice.normSqAt`（:265）と `LevelForm` の `normSqAt`（`Reduction/IntegralTargetForms.lean:106` で等しいと示す）の二つが同じ名前です。
- どう直せそうか：「素数上の族の和が c 以下」を一つの述語にし、`Carries` を `ColengthDvd` の「一つの族、ノルムで測る」版として関係を docstring に書く。`IsOntoUpToColength` は c を自然数にする。
- 確かさ：コードを読んで確かめた。

## 候補に入れなかったが気づいた点（短く）
- `Reduction/ShortAndEnough.lean:196–208`：`scaledInclusion`、`projectedPoincare`、`normalizedPoincare` と、ほかのフォルダの `poincare`、`goodPoincare` で、Poincaré 写像がスカラー（c_ss⁻¹、#Ḡ·e₀、c_B）違いの五段になっています（種類 9）。定義は読みました。
- `Reduction/Data/Existence.lean:760–779` `IsLargeScale` の 5184、7776、99、2e6、`:533` の 2592、`Data` の 1e12・1e6・100・6 は、由来（l₀ ≤ 81 s、s ≤ 32 log x など）が主張から読めません（種類 4）。
- `Reduction/Data/AdmissibleData.lean:55` `constantBound` は、性質の違う定数五つの和です（種類 3）。
- `Reduction/Zeros/PrimeError.lean:53` `lambdaKSum (r : ℕ)` は「r = 0 と r = 1 にだけ使う」と docstring にあります（種類 7）。
- `Reduction/Data/FieldsAndPlaces.lean:291` `placeOfInt` は、q₁ と素でない整数に単位元の素点を返します。`primeSum` はそれに頼っています（種類 7）。
- `Derivatives/Field/ChosenPlaces.lean:79` `ChosenPlace` は `IsChosen` を使わず、中身を書き出しています（docstring に「written out」とある）。
- docstring（種類 8）：
  - m を「The rank m」と呼ぶ所があります（`Magnitudes.lean:163, 455`、Existence の `HasFields.m_eq`）。ほかでは m は持ち上げの回数です。
  - `Existence.lean:956–958` の `toData` の docstring は、空行で定義から離れています。
  - `Derivatives/Divisibility/Count.lean:406` `lowColumnCount` の docstring は「高さ 0 の列があればここに数える」と断っています。定義が意図より広いということです。
- 部分 `P.partner s p e τ = placeOfInt s (-p ^ e) * τ` があるのに、NearPairs.lean:67, 83, 99 では `D.placeOfInt (-p ^ e) * σ` や `D.placeOfInt (-p) ^ i * σ` とじかに書かれています（`localPrimeSum` の件は既知とのことなので、候補からは外しました）。

## 読んだファイル
- 読んだもの：40 ファイル（Reduction 17、Derivatives 23）。すべて上の「断り」の通り、証明を落とした抜き書きで読みました。
- 読まなかったファイル：二つのフォルダの中にはありません。
- 定義の確認のために見たもの：`UpperBound/Size/Estimates.lean:322`（`allowedLoss`）と、`lowColumns`／`lowBoxes`／`longRow`／`firstRowExcess` の定義行の grep だけです。
- Lib の定義（`IsTightFrame`、`primeNorm`、`piPrime`、`varpiValuation`、`partnerExponents`、`CMLattice` など）は見ていません。
