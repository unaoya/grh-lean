# Congruences フォルダのリファクタリング候補（調査報告）

読んだだけで、ファイルは一切変更していません。パスは `/Users/sugakubunka/LEAN_Projects/grh-lean/grh-snapshot/src/New/` からの相対です。

先に断っておくと、54 ファイルのうち定義と主張を実際に読めたのは出口側（FitTwistsExist、ClearingBound、GaloisRepresentations、Selmer の上位層、FirstOrder/DenominatorBound）が中心です。Lifting と FirstOrder の内部はほぼ定義の一覧しか見ていません（末尾に一覧）。

依頼文の述語のうち `IsRegularFamily`、`HasSmallRatios`、`IsDenominatorBound`、`HasDenominatorsLe`、`ClearsProjection`、`regularDenominatorBound` は `Determinant/Twist/FitTwists.lean` に、`IsTestForm` と `Selmer.DenominatorLe` は `OneLift/TestedForms.lean` にあり、Congruences の外です。定義を確かめるためにそこだけ読みました。

---

## 候補（重要と思う順）

### 1. 下流が使う述語に、セルマー側の具体的な数が埋め込まれている
- 種類：1、3
- 場所：`Determinant/Twist/FitTwists.lean:234`（`regularDenominatorBound`）、`:241`（`IsRegularFamily`）、`:202`（`IsDenominatorBound`）、`Congruences/FitTwistsExist.lean:493, 539`
- 何が起きているか：`IsDenominatorBound θ j γ` は上界 `γ` を引数に取るが、`IsRegularFamily` のフィールドは `denominatorBound_spec (j) : D.IsDenominatorBound θ j D.regularDenominatorBound` と一つの値に固定している。このため FitTwists.lean が `New.Congruences.ClearingBound` を import している。一方、出口の `exists_isRegularFamily` と `exists_mFoldTwist_hasDenominatorsLe` は `regularDenominatorBound` の名前を使わず、同じ式 `clearingBound D ℓ * log ℓ + padicValNat ℓ (Nat.card (StdClasses …)) * log ℓ` を直に書いている（`sum_clearingBound_add_padicValNat_le` と合わせて三か所）。
- 下流の使い方：`OneLift/LiftVolumeHeight.lean:760` と `OneLift/HeckeValues/TwistedValueHeights.lean:959` は `sum_le` と `hasDenominatorsLe` しか使っていない。
- どう直せそうか：`γ` を `IsRegularFamily` の引数にして出口の定理で `γ = regularDenominatorBound` と明示するか、少なくとも Congruences 側の三か所を `D.regularDenominatorBound ℓ` に置き換える。
- 確かさ：コードを読んで確かめた。

### 2. `twistError` が三つの別の量の上界を兼ねている
- 種類：3、6
- 場所：`Congruences/GaloisRepresentations/SelmerHypotheses.lean:312`（`twistError`）、`Congruences/FirstOrder/DenominatorBound.lean:183`（`liftValuationBound`）、`Congruences/ClearingBound.lean:43`（`clearingBound`）、`Congruences/FirstOrder/TraceRelations.lean:120`
- 何が起きているか：`twistError = (4 f + 3) r v_ℓ(N) + (1/2)^ℓ` は、ひねりの分岐の上界、セルマー群の長さの上界、L 値の比の付値の上界の三役に使われる。`liftValuationBound ℓ O ram sel = sel + 2 * O.rankDiff * ram + card r * localDefectBound + denominatorError` は `ram` と `sel` を分けているが、呼び出しは `liftValuationBound ℓ O (twistError ℓ D) (twistError ℓ D)` の一通りだけ。`clearingBound` の `(1 + 2 * D.t) * twistError` は「sel が 1 個、ram が 2t 個」の合計だが、式からは読めない。`(1/2)^ℓ` は一般定理に渡す `ε` である。
- 補足：`clearingBound` が「階数 1 あたり」であることは等式ではなく、不等式 `liftValuationBound … + v_ℓ(N) ≤ card r * clearingBound`（`add_denominatorError_le_mul_clearingBound`）で成り立っている。
- どう直せそうか：三つの役に別の名前を付け（値は同じでよい）、`clearingBound` を「sel + 2t·ram + loc + err + v_ℓ(N)」の形で定義する。
- 確かさ：コードを読んで確かめた。

### 3. 「分母を払う作用素がある」という主張が四通りに書かれている
- 種類：2、1
- 場所：`OneLift/TestedForms.lean:440`（`Selmer.DenominatorLe`）、`Determinant/Twist/FitTwists.lean:169`（`ClearsProjection`）、`Congruences/FirstOrder/DenominatorBound.lean:1287`（`exists_operator_det_clearingBound`）と `:1363`（`denominatorLe_clearingBound`）、`Congruences/FitTwistsExist.lean:55`
- 何が起きているか：`ClearsProjection ι ϑ j β` は、`DenominatorLe ι (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).range β` から内積の節を落とし、`Fintype.card r` を `D.r` に替えたもの。`PadicPlace.ofIso ι` を使わず `⟨(algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp ι.toRingHom⟩` を二度展開している。`exists_operator_det_clearingBound` は `DenominatorLe` を展開した形の同じ主張で、`denominatorLe_clearingBound` はそれを 4 行で包み直すだけ。
- どう直せそうか：`ClearsProjection` を `DenominatorLe` の第一成分として定義する（または `DenominatorLe` を「払う」「内積が整」の二つのフィールドに分ける）。展開形の定理は一本にする。
- 確かさ：コードを読んで確かめた。

### 4. `HasDenominatorsLe` は性質の違う二つを同じ `β` で束ねている
- 種類：5、3
- 場所：`Determinant/Twist/FitTwists.lean:185`、`OneLift/HeckeValues/CentralAction.lean:328`、`Congruences/FitTwistsExist.lean:528–535`
- 何が起きているか：フィールド `clearsProjection` は階数 r の持ち上げの空間について「作用素がある」という主張。フィールド `mainPair` は U(1) からの持ち上げの直線について、`DenominatorLe` から導いた結論（二つのテスト形式の射影の内積のノルム `≤ exp β`）である。U(1) の類数の項 `v_ℓ(#StdClasses)·log ℓ` は `mainPair` にしか要らない（`norm_inner_starProjection_le` で出る）。`clearsProjection` 側は `le_add_of_nonneg_right` でわざわざ弱めて同じ `β` に合わせている。
- どう直せそうか：二つの上界を別の引数にする（`β_lift = clearingBound·log ℓ`、`β_line = β_lift + 類数の項`）。`mainPair` も「直線に対する `DenominatorLe`」の形で述べ、内積の評価は下流の補題にする。
- 確かさ：コードを読んで確かめた。

### 5. 「ある添字が存在する」が「最小の添字（無ければ 0）」という定義に置き換えられている
- 種類：3、7
- 場所：
  - `SelmerHypotheses.lean:606`（`liftSettingExponent`）、`:640`（`liftSettingPrimeIndex`。無ければ `else 1`、順序は `D.cyclotomicPlaceOrder`）、`:443`（`levelInertiaGenerator`）
  - `LocalLoss/Basic.lean:94`（`mainSummandWeightIndex`）
  - `GaloisRepresentations/RowsAndColumnsFromLabels.lean:144`（`inertiaSpectrumDegree`）
  - `LocalLoss/CrystallineDefect.lean:390`（`summandJumpIndex`。`Option` を返す）
  - `Selmer/GeneralTheorem.lean:53`（`smallTwistExponent`）
  - `ClearingBound.lean:21`（`oddClassBound := Nat.find …`）
- 何が起きているか：述語のフィールドが、たとえば `tameExponent_spec : liftSettingExponent O ϑ ∈ Icc 1 D.m ∧ O.tamePart = D.chiMLocal ^ (liftSettingExponent O ϑ : ℤ) * ϑ.tamePart` になっている。数学の条件は「ある 1 ≤ j ≤ m で tamePart = ω^j ϑ」で、最小性にも `else 0` にも意味はない。`*_spec` という名のフィールドは `IsLiftSetting`、`IsMainSummandWeights`、`IsMainSummandLike`、`IsSmallTwist`、`IsLiftGenerator`、`IsInertiaSpectrum`、`IsSummandClass`、`TwistPolynomials`、`IsRegularFamily` にある。
- どう直せそうか：添字に意味がある所（`j` は持ち上げの番号）は述語の引数にする。意味のない所はフィールドを `∃ j, …` に戻す。
- 確かさ：コードを読んで確かめた（`oddClassBound` の存在定理の中身は Lib なので見ていない）。

### 6. `IsMainSummandLike` と `IsMainSummand` の名前と呼び方が揺れている
- 種類：6
- 場所：`SelmerHypotheses.lean:458, 706`、`FirstOrder/DenominatorBound.lean:163–181`、ファイル名 `RowsAndColumnsFromLabels.lean`・`RowsFromEigensystems.lean`、`RowsFromEigensystems.lean:386`（`mainSummandRep`）、`FitTwistsExist.lean:295`
- 何が起きているか：`IsMainSummandLike` の docstring は「A main summand: …」で始まる。`IsMainSummand` はそれに跡の等式を足したもの。別の所では同じものを「row」と呼ぶ（「lifts a row `R` (`IsMainSummandLike` …)」、変数名 `hrow`、節名 `RowColumnDefs`）。ファイル名は Rows / Columns だが、表題は「Main summands and …」である。
- 関連：`mainSummandRep ι O R` は「主成分の表現」ではなく、与えた `R` を指標でひねる関数。階数 1 の主成分は定義（`mainPairSummandRep`）、階数 r は存在（`exists_isMainSummand_descentPair` を `choose`）で、扱いが非対称になっている。
- どう直せそうか：`IsMainSummandLike` は局所・大域の条件であることが分かる名前に、`IsMainSummand` は「持ち上げの跡を与える」ことが分かる名前にし、「row」の語とファイル名をそろえる。
- 確かさ：コードを読んで確かめた（「row」が旧称の名残だというのは推測）。

### 7. `IsMainSummandLike` は 5 種類の条件の束で、冗長な節と素の数がある
- 種類：5、4、3
- 場所：`SelmerHypotheses.lean:458–488`、`:297`（`IsConjSelfDual`）、`:425`（`IsConjSelfDualOfLevel`）
- 何が起きているか：
  - `inertia_above_M_spec` は `let γ := levelInertiaGenerator D hA; let N := levelInertiaExponent v.q (card n); (D.IsChosen v → γ = hA.tameGenerator) ∧ A.valuation N.cast = 1 ∧ … ∧ … ∧ …` という 5 連言。最初の節は `levelInertiaGenerator` の定義（`if D.IsChosen v then hA.tameGenerator else …`）からただちに従うように見える。
  - `exists_scalar_inertia` に `Icc 1 (4 * card n + 2)`、`exists_scalar_cyclotomicChar` に `D.levelPrime i ^ card n` が直に書かれている。
  - `trace_conj` は `cyclotomicInv … ^ (t - 1)` が自然数の引き算で、docstring に「`t = 0` is read as `t = 1`」とある。
  - `local_conditions` は `∀ v ∉ S \ (placesDividing D.E ℓ ∪ placesAboveM D), … A ∧ B ∧ (v ∉ placesAboveM D → C)` で、条件の掛かる範囲が二重否定になっている。
- どう直せそうか：「p₀p₁ の上の惰性」「像が大きい」「スカラーで働く元」の三つの述語に分け、`4 * card n + 2` などは引数にする。
- 確かさ：コードを読んで確かめた（第一節が自明かどうかは定義を見ての判断で、証明は試していない）。

### 8. セルマー群とその長さの上界が、層ごとに別の名前で定義されている
- 種類：1、2
- 場所：`SelmerHypotheses.lean:318`（`selmerCocycles`）、`:365`（`crystallineSelmerLength`）、`:355`（`HasTwistedLattice`）、`:374`（`HasDivisibleSelmerLengthLe`）、`Selmer/Line.lean:118, 128, 135, 143`（`twistedSelmer`、`divisibleSelmer`、`divisibleLength`、`TwistedLengthLe`）、`Selmer/SelmerData.lean:247`（`tiedSelmer`）、`Selmer/OneSystem.lean:414`（`selmerAtPoint`）、`Selmer/Untied.lean:179`（`selmerOnLine`）、`Selmer/TwistingTheorem.lean:201`
- 何が起きているか：どれも `selmerModule ρ S L B` に場所・関係式・係数を入れたもの。「γ で消える」は `selmerCocycles` では `⊓ (LinearMap.proj γ).ker`、`crystallineSelmerLength` と `classRelations` では `∪ {Finsupp.single γ 1}` と二通りに書かれる。長さの上界も `TwistedLengthLe`（`SelmerDatum` 側）と `HasDivisibleSelmerLengthLe`（`Data` 側）の二つがあり、`TwistedLengthLe.hasDivisibleSelmerLengthLe` で橋渡ししている。`HasTwistedLattice` は `HasDivisibleSelmerLengthLe` から長さの節を除いたもの。
- どう直せそうか：`SelmerDatum` に対する定義を基本にし、`Data` 側は「`badPlaces` と結晶的条件を入れた `SelmerDatum`」として同じ述語を使う。
- 確かさ：定義はコードを読んで確かめた。一本化できるかは推測（`selmerAtPoint` と `selmerOnLine` は多項式の点での版で、別に要りそう）。

### 9. `IsSmallTwist`（一般定理の結論）と `IsAuxTwist`（分母評価の仮定）が重なっている
- 種類：2、3
- 場所：`Selmer/GeneralTheorem.lean:74`、`FirstOrder/EvenClasses.lean:134`、`Selmer/TwistingTheorem.lean:127`（`IsSmallTwist.isAuxTwist`）
- 何が起きているか：どちらも「`IsFromU1 (placesDividing E ℓ) Q ψ`」と「分岐の和が小さい」を持つ。分岐の和は、`IsSmallTwist` では `Q ∪ Q̄` 上で任意の馴分岐生成元について、`IsAuxTwist` では `Q` 上である生成元について、と形が違う。`IsAuxTwist` は `∃ σ, IsTameGeneratorFamily 0 ((↑) : Q → _) σ 1 ∧ …` と、`ν = 0`・`φ = 1` というダミーの引数で別の述語を流用している。`IsSmallTwist` は `ramificationElement : Q → Gal(Ω/E)` を引数に取り、`pow_spec : ψ ^ ℓ ^ smallTwistExponent ψ = 1`（「位数が ℓ 冪」）を持つ。変換補題の docstring 自身が「Only two clauses are used」と書いている。
- どう直せそうか：「U(1) から来る、分岐が `ε` 以下」という共通の述語を一つ作り、`IsSmallTwist` はそれを拡張する。
- 確かさ：コードを読んで確かめた。

### 10. `IsLiftGenerator` は存在を束ねた名無しのデータに条件を二つの連言で付けている
- 種類：5、3、6
- 場所：`FirstOrder/DenominatorBound.lean:750–783`（`LiftGeneratorData`、`IsLiftGenerator`、`liftGenerators`）、`:168`（`IsLiftWithTwistedLattice`）
- 何が起きているか：`LiftGeneratorData` のフィールド（`labels`、`eigenvalues`、`rep`、`pair`、`inertiaElement`、`scalar`）には docstring がない。`IsLiftGenerator` の `type_spec` は 3 連言、`hecke_spec` は 4 連言で、`liftGenerators = {y | ∃ d, IsLiftGenerator … y d}` と結局存在に戻る。`IsLiftWithTwistedLattice … x₀ x` には `(x = x₀ → HasDivisibleSelmerLengthLe …)` と、等号で場合を選ぶ節がある。群環の元の引数名が `E` で、体 `D.E` と紛らわしい（ほかの所では `e₀`）。
- どう直せそうか：「持ち上げの生成元」を「型 `c` の形式である」「固有値系 `z` を持ち上げる」「`z` の主成分のひねりのセルマー群が短い」の三つの名前付きフィールドにし、`E` は `e₀` にそろえる。
- 確かさ：コードを読んで確かめた。

### 11. 証明して捨てている結論がある
- 種類：3
- 場所：`FirstOrder/DenominatorBound.lean:1154`（`PreservesHeckeEigenspaces`）、`:1196`、`:1329`
- 何が起きているか：`exists_operator_ellVal_le_liftValuationBound` は `PreservesHeckeEigenspaces Λ ∧ …` を結論に持つ。唯一の呼び出し側は `obtain ⟨Λ, -, h_eig, h_int⟩` で捨てている。`PreservesHeckeEigenspaces` は New 全体でこのファイルにしか現れない（grep で確認）。
- どう直せそうか：数学的に言いたいことなら出口まで運び、そうでなければ結論から外す。
- 確かさ：コードを読んで確かめた。

### 12. ひねりの定理が、型を合わせるためだけに二度述べられている
- 種類：2、7
- 場所：`FitTwistsExist.lean:390`（`exists_mFoldTwist_selmerLengthLe_inv_ratio_le`）、`Selmer/TwistingTheorem.lean:375`（`exists_mFoldTwist_hasDivisibleSelmerLengthLe`）、`LocalLoss/Basic.lean:472`（`SummandCoordIndex`）
- 何が起きているか：前者は後者を階数 r の族 `R a` と階数 1 の族 `R₁ b` に分けて述べ直しただけ。証明は `let r (i : A ⊕ B) : Type := SummandCoordIndex D.RowIndex (t := 1) (i.getRight?.map 0)` で、`Option (Fin t) → Type`（`none ↦ r`、`some _ ↦ Unit`）を別の目的に流用して一つの族にまとめている。L 値の比の結論は `ellVal (ιℓ …) ≤ twistError` から `‖ι.ιℓ (…)⁻¹‖ ≤ exp (twistError * log ℓ)` に言い換えられる。
- どう直せそうか：一般の定理の結論を名前付きの述語（たとえば「ℓ と ι で良いひねり」）にし、階数ごとの版は射影の系にする。
- 確かさ：コードを読んで確かめた。

### 13. 中心の定理の結論が `let … ; A ∧ B ∧ C` と名無しの `∃ γ ζ`
- 種類：5
- 場所：`Selmer/TwistingTheorem.lean:375–388`、`FitTwistsExist.lean:493–499`、`Selmer/TwistingTheorem.lean:309`（`exists_selmerData_isTorsionLevel`。5 連言）、`FirstOrder/EvenClasses.lean:97`（`IsPrimeTriangle.exists_test_points`。`∃ s, … ∧ … ∧ … ∧ …`）
- 何が起きているか：`∃ τ, ∀ j, let ξ := τ.powTwist j; IsAuxTwist … ∧ (∀ i, ∃ γ ζ, HasDivisibleSelmerLengthLe … γ ζ …) ∧ ∀ p s, … ≤ twistError ℓ D`。`γ`（惰性の元）と `ζ`（スカラー）は `∃` で出てくるが、証明では `SelmerDatum` の `T.γ`・`T.ζ` という名前のある対象である。
- どう直せそうか：三つの節を持つ構造体にする。`γ`・`ζ` は `SelmerDatum` から来ることが分かる形にする。
- 確かさ：コードを読んで確かめた。

### 14. `Bool` で「g と g^{-c}」を選んでいる
- 種類：7
- 場所：`Selmer/SelmerData.lean:99`（`firstPrimeTerms := ∑ b : Bool, addVal O (ρ (idOrConjInv b g₀) - 1).det`）、`:160`（`ρ_eq_smul_one (b : Bool)`）、`:273`（`evalConjPair`。`Bool × n → B`）、`FirstOrder/EvenClasses.lean:77`（`withConjInv`。`J × Bool`）、`Selmer/AuxiliaryPrimes.lean:540`（`tieRelations`。`J × Bool`）。`idOrConjInv` 自体は Lib にある。
- 何が起きているか：`idOrConjInv b g = cond b g (conjGal g)⁻¹` が Congruences に 109 回現れる。`true` が元そのもの、`false` が共役の逆。使う側は `T.ρ_eq_smul_one true` のように真偽値で読む。
- どう直せそうか：「`g`」「`g^{-c}`」の二つの名前付きの主張にするか、添字の型を `Bool` ではなく意味のある二元型にする。
- 確かさ：コードを読んで確かめた（回数は grep）。

### 15. 「ℓ でない方の水準素数」を選ぶ関数が逆向きに二つある
- 種類：1、7
- 場所：`GaloisRepresentations/AttachedRepresentations.lean:271`（`offPrimeLevelIndex := if D.levelPrime 0 = ℓ then 1 else 0`）、`FirstOrder/TraceRelations.lean:635`（`levelPrimeIndex := if D.levelPrime 0 = ℓ then 0 else 1`）
- 何が起きているか：前者は「ℓ と異なる水準素数の番号」、後者は「ℓ が水準素数のときのその番号」。後者は ℓ がどちらでもないとき `1` を返すが、その値に意味はない。前者から `offPrimeChosenPlace := (D.chosenEquiv … 1).val` と、ラベル `1` の素点を決め打ちで選んでいる。
- どう直せそうか：「ℓ ≠ p_i」「ℓ = p_i」を仮定として持つ補題にし、選ぶ関数は一つにする。
- 確かさ：コードを読んで確かめた。

### 16. 誤差の項に素の数が多い
- 種類：4
- 場所：`LocalLoss/Basic.lean:147, 154`、`ClearingBound.lean:27, 34`、`FitTwistsExist.lean:141–257`
- 何が起きているか：
  - `crystallineLoss`：`30 * h ^ 3`
  - `defectBound`：`10 ^ 6 * (D.m / D.k * …)`
  - `localDefectBound`：`4 * D.f * defectBound`
  - `denominatorError`：`8 * D.f * D.t`、`2`、`(4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap`
  - 無視できることの補題：指数 `2000`、`999`、`4000`、`30`、`4 * 10 ^ 6 * exp 180`
  - `oddClassBound` の上界：`2 ^ (4 (N + t + 3) ^ 27)`
- 補足：`IsNegligible C e` はすでに指数 `C` を引数に持つ。しかしどの数も最後は `D.le_of_hasLogBound` に吸われ、出口では `denominatorBudget` だけが残る。
- どう直せそうか：`denominatorError` の四つの項に名前を付ける（docstring には四つの由来が書いてある）。補題は「ある C で無視できる」ではなく項ごとの上界の形にそろえる。
- 確かさ：コードを読んで確かめた（`le_of_hasLogBound` の中身は見ていない）。

### 17. 同じ種類の量が `ℕ`・`NNReal`・`ENNReal`・`ℝ` を行き来する
- 種類：3
- 場所：`ClearingBound.lean:34, 43`、`SelmerHypotheses.lean:312`、`FirstOrder/TraceRelations.lean:101`
- 何が起きているか：`denominatorError : ENNReal` は実際には自然数（`denominatorError_eq_natCast`）。`clearingBound : NNReal` の中では `(denominatorError D ℓ).toNNReal`、和の補題では `.toReal` になる。`twistError`・`defectBound` は `NNReal`、`regularDenominatorBound` は `ℝ`、`HasDivisibleSelmerLengthLe` の `sel` と `IsAuxTwist` の `c` は `ENNReal`、`IsSmallTwist` の `ε` は `ℝ≥0`。
- どう直せそうか：有限と分かっている量は `ℕ` か `NNReal` で定義し、`ENNReal` は長さ（`ℕ∞` から来るもの）に限る。
- 確かさ：コードを読んで確かめた。

### 18. 仮定を使わない補題が `IsLiftSetting.` の名前空間にある
- 種類：6
- 場所：`SelmerHypotheses.lean:774, 779, 792`（`IsLiftSetting.isSymmetric_typeProjection`、`IsLiftSetting.typeProjection_eq_self_of_mem_range`、`IsLiftSetting.range_typeProjection_mem_invtSubmodule`）
- 何が起きているか：三つとも `IsLiftSetting O c ϑ` を仮定しない。節の説明にも「Only … `card_le` and … `isChosen_chosenPlace` assume that the tuple is a lift setting. The other facts hold for any tuple `c`.」とある。
- 関連：`IsLiftSetting` と `IsMainSummandWeights`（`LocalLoss/Basic.lean:114`）は `structure … where` に `: Prop` の注釈がない。Type になっているかどうかは確かめていない。
- どう直せそうか：`typeProjection_isSymmetric` のように、名前空間の外に出す。
- 確かさ：補題の件はコードを読んで確かめた。`: Prop` の件は未確認。

### 19. 「新しい補助素点」の条件が `IsAuxiliary` を成分ごとに書き直している
- 種類：2
- 場所：`Selmer/SelmerData.lean:323`（`IsNewAuxiliaryPrime`）、`Selmer/AuxiliaryPrimes.lean:100`（`IsAuxiliary`）、`:75`（`IsAuxPrimeDataAt`）、`:495`（`IsTiedPrimes`）
- 何が起きているか：`IsNewAuxiliaryPrime` の `prime_norm`、`notMem`、`star_notMem`、`notMem_bad`、`star_notMem_bad` は、`IsAuxiliary S₀ (insert P J)` の `P` での条件と同じ内容。`IsAuxPrimeDataAt` にも `notMem`・`star_ne` がある。補助素点のデータは `x : FinPlace E → AuxPrimeData E q × (ι → O)` と、全素点上の関数と対で持ち、`(x v).1.frob`、`(x v).2 i` と射影で読む（使うのは `J` 上だけ）。`AuxPrimeData` のフィールドの docstring は「meant to be the tame generator」で、意味は `IsAuxPrimeDataAt` が付ける。
- どう直せそうか：`IsNewAuxiliaryPrime` に `IsAuxiliary S₀ (insert P J)` を一つのフィールドとして持たせる。傾き `(ι → O)` は別の関数に分ける。
- 確かさ：定義はコードを読んで確かめた。置き換えが証明を通るかは未確認。

### 20. 「偽の持ち上げ」の空間が二通りに指定されている
- 種類：1
- 場所：`OneLift/TestedForms.lean:419`（`IsTestForm`）、`:440`（`DenominatorLe`）
- 何が起きているか：`DenominatorLe` は `O.IsOrthogonalToFalseLifts e₀ Zᗮ y`（`Z` は持ち上げの空間）。`IsTestForm` は `O.IsOrthogonalToFalseLifts (tupleIdem r fun _ ↦ X - 1) O.normalizedDescent.ker Ξ` と、`e₀` と空間を決め打ちにしている。整性も前者は `ι` での整性、後者は `∀ j : PadicPlace l` での整性。`HasDenominatorsLe.mainPair` は後者を、`ClearsProjection` は前者を使う。
- どう直せそうか：`IsTestForm` を `e₀` と `Z` を引数に取る形にし、「降下の核 = 持ち上げの直交補空間」を一つの補題にする。
- 確かさ：定義はコードを読んで確かめた。二つの空間が一致するというのは名前と docstring からの推測。

### 21. `SelmerDatum` はデータと性質と上界用の引数が一つの構造体に入っている
- 種類：5、3
- 場所：`Selmer/SelmerData.lean:109–162`、`:181`（`β`）、`Selmer/StickelbergerSystems.lean:226, 260`（もう一つの `β`）
- 何が起きているか：`SelmerDatum ℓ S₀ g₀ O n` は 20 フィールド。データ（`ρ`、`places`、`Z`、`γ`、`ζ`）と性質が混ざる。`g₀` は docstring によれば「enters only through the local terms」で、`localTerms_ne_top` と `β` の定義にしか出ない。`SelmerDatum.β` と `StickelbergerSystem.β` は同じ文字で別の量（長さの和と付値の和）。docstring では `clearingBound` も「`β_ℓ`」と呼ぶ。
- どう直せそうか：`g₀` を構造体の引数から外し、`β` を `g₀` の関数にする。二つの `β` は `selmerDefect`、`stickelbergerDefect` のような名前にする。
- 確かさ：定義はコードを読んで確かめた。`g₀` を外せるかは推測。

### 22. Lifting と LocalLoss は、数の引数と場合分けの関数が非常に多い
- 種類：11、4、7
- 場所：`LocalLoss/CrystallineCocycles.lean:244`（`CrystallineSizes (Q m h G b δ η W : ℕ)`。`99 * …` が 4 か所）、`Lifting/CutExponentBounds.lean:159`（`CutSizes k s β W X δ κ b n J s₀ G`。`12`、`8`）、`Lifting/SidePoints.lean:267–284`（`standardDepth`、`plainDepth`、`stopOrders`、`ruleBound`）、`Lifting/CutExponentBounds.lean:187, 192`（`cutOrders`、`longGapDepth`）、`LocalLoss/CrystallineDefect.lean:55`（`farWindowStart`）
- 何が起きているか：「位数の関数」`ℕ → ℤ → ℤ` が `if a = 0 then … else …`、`if a < l then …` の組み合わせで十種類ほど定義され、述語は 8〜11 個の自然数を引数に取る。`CrystallineSizes` の docstring は「`A ≪ B` stands for `99 A ≤ B`」と説明している。
- どう直せそうか：`99` を一つの定数に名付ける。位数の関数は「水準 0 での持ち上げ」「水準 l 未満での持ち上げ」という部品の和として定義する。
- 確かさ：名前と docstring と定義の形からの判断。証明での使われ方は読んでいない。

### 23. docstring と中身のずれ（少数）
- 種類：8
- 場所と内容：
  - `Determinant/Twist/FitTwists.lean:238`：`IsRegularFamily` の docstring は「within the budget `denominatorBudget` (`IsDenominatorBound`)」で、上界が `regularDenominatorBound` に固定されていることに触れていない。
  - `FitTwistsExist.lean:481`：`exists_mFoldTwist_hasDenominatorsLe` は本文で「three properties」、末尾で「Rewritten by reading the four properties」。
  - `SelmerHypotheses.lean:455`：`IsMainSummandLike` は「four more conditions」と言うが、追加のフィールドは 4 つで、ほかに `IsMainSummandWeights` を継承しており、数え方が読み取りにくい。
  - `FirstOrder/EvenClasses.lean:129`：`IsAuxTwist` の「no place of `Q` lies above `ℓ`」は独立の節ではなく、`IsTameGeneratorFamily 0 …` の中に入っている。
- どう直せそうか：それぞれの docstring を、中身に合わせて一行ずつ直す。
- 確かさ：コードを読んで確かめた。全ファイルを照合したわけではなく、読んだ範囲で気づいたものだけ。

---

## 9. 述語の重なりの表

### 含み合い

| 述語（場所） | 何を拡張・内包するか | 主なフィールド | どこで使われるか |
|---|---|---|---|
| `IsRegularFamily θ`（Determinant/Twist/FitTwists:241） | `HasSmallRatios θ` を extends。`∀ j, IsDenominatorBound θ j regularDenominatorBound` | `coprime`、`height_le`、`denominatorBound_spec` | `coprime` は LiftVolumeHeight:774、TwistedRatio:398、TwistedValueHeights:942、LongForms:244、Chain/Moduli:285。`height_le` は TwistedValueHeights:985, 1164、Chain/Moduli:275。`denominatorBound_spec` は LiftVolumeHeight:760、TwistedValueHeights:959 |
| `HasSmallRatios θ`（:223） | 単独 | `coprime`（ℓ と `normQ` が互いに素）、`height_le`（`HeightLe D.x₁`） | LongForms:148 が `toHasSmallRatios` で取り出す |
| `IsDenominatorBound θ j γ`（:202） | `∀ ι, HasDenominatorsLe ι.2 ((θ ι).powTwist j) j (γ ι.1)` | `sum_le`、`hasDenominatorsLe` | `γ` は常に `regularDenominatorBound` |
| `HasDenominatorsLe ι ϑ j β`（:185） | `ClearsProjection ι ϑ j β` | `clearsProjection`、`mainPair`（`IsTestForm` を仮定に使う） | LiftVolumeHeight:775、TwistedValueHeights:966 |
| `ClearsProjection ι ϑ j β`（:169） | `DenominatorLe` の第一成分の特殊化（候補 3） | `∃ Λ` | 同上 |
| `Selmer.DenominatorLe ι O e₀ Z β`（OneLift/TestedForms:440） | 単独 | `∃ Λ`、行列式、整性、内積 | CentralAction:276, 328、FitTwistsExist |
| `IsTestForm l Ξ`（:419） | `IsOrthogonalToFalseLifts` | 連言二つ | `HasDenominatorsLe.mainPair`、CentralAction、TwistedValueHeights |
| `IsMainSummand O z R`（SelmerHypotheses:706） | `∃ τ, IsMainSummandLike D O.rankDiff τ R` と跡の等式（`HasLiftTrace`） | 連言二つ（構造体ではない） | FitTwistsExist、DenominatorBound（`IsLiftGenerator`）、RowsFromEigensystems |
| `IsMainSummandLike D t J R`（:458） | `IsConjSelfDualOfLevel D t J ∅ R` と `IsMainSummandWeights D (card n) t J` を extends | `inertia_above_M_spec`、`span_eq_top`、`exists_scalar_cyclotomicChar`、`exists_scalar_inertia` | Selmer/MainSummands（`SelmerDatum` を作る）、TwistingTheorem、RibetElement、DenominatorBound |
| `IsRepOfType O k J c S R`（:718） | `IsConjSelfDualOfLevel D k J S R` を extends | `labelled` | AttachedRepresentations、BaseLevelOfLabel、Rows…。`IsRepOfType.isMainSummandLike`（RowsAndColumnsFromLabels:609）で `IsMainSummandLike` に移る |
| `IsConjSelfDualOfLevel D t J S R`（:425） | `IsConjSelfDual t R` を extends | `local_conditions` | 上の二つの共通の親 |
| `IsLiftSetting O c ϑ`（:668） | 単独 | 7 フィールド | `IsLiftGenerator.type_spec`、Rows…、BaseLevelOfLabel |
| `IsLiftGenerator ϑ O E Z sel y d`（DenominatorBound:764） | `IsLiftSetting`、`IsMainSummand`、`HasDivisibleSelmerLengthLe` を連言の中に内包 | `mem`、`type_spec`、`hecke_spec` | `denominatorLe_clearingBound` の仮定 |
| `HasDivisibleSelmerLengthLe ψ R Q γ ζ sel`（SelmerHypotheses:374） | `IsTwistedLattice` を内包。`HasTwistedLattice` はその弱い形 | `∀ᶠ O, ∃ u ψ' ζ', …` | TwistingTheorem の結論、`IsLiftGenerator` |
| `IsAuxTwist S Q ψ c`（EvenClasses:134） | `IsAuxiliary S Q`、`IsFromU1`、`IsTameGeneratorFamily` | 3 連言 | TwistingTheorem の結論、DenominatorBound の仮定 |
| `IsSmallTwist T Y ε Q ψ g`（GeneralTheorem:74） | `IsFromU1`、`TwistedLengthLe` | 6 フィールド | 一般定理の結論。`isAuxTwist` で上へ |
| `IsTiedPrimes`（AuxiliaryPrimes:495） | `IsAuxiliary`、`∀ v ∈ J, IsAuxPrimeDataAt` | 8 フィールド | Selmer/Count、Mirror、Line、Untied |

### 似た条件のくり返し

| 条件 | 現れる所 |
|---|---|
| 「Q と Q̄ が交わらない」 | `TameChar.star_notMem`（Reduction/Data/LevelAndTwists:276）、`IsAuxiliary`（`star v ∉ I`）、`IsNewAuxiliaryPrime.star_notMem`、`IsAuxPrimeDataAt.star_ne` |
| 「Q が水準 M N を避ける」 | `TameChar.coprime`（`(D.M * D.N).Coprime normQ`）、`IsAuxiliary (badPlaces D ℓ) Q`（`v ∉ S`、`star v ∉ S`）、`IsNewAuxiliaryPrime.notMem_bad`・`star_notMem_bad` |
| 「Q が ℓ と互いに素」 | `HasSmallRatios.coprime`、`IsAuxiliary (badPlaces D ℓ)`（`badPlaces` が ℓ を含む）、`IsTameGeneratorFamily` の `w j ∉ placesDividing E ℓ`、`IsFromU1 (placesDividing E ℓ) …`。出口では `coprime_prod_q_of_isAuxiliary` で `IsAuxiliary` から `coprime` を取り出し、「素数ノルム」などの残りは捨てる |
| 「ひねりが Q の各素点で自明でない」 | `Twist.tamePart_ne_one`、`MFoldTwist.pow_ne_one`、`IsSmallTwist.ramification_spec` |
| 「γ がスカラー ζ で働き、ζ − 1 が単数」 | `SelmerDatum.ρ_eq_smul_one`・`isUnit_sq_sub_one`、`IsTwistedLattice.apply_eq_smul`・`isUnit_sub_one`、`IsMainSummandLike.exists_scalar_inertia`（`‖y ^ (ℓ ^ a * j) - 1‖ = 1`） |
| 「像が全行列を張る」 | `IsMainSummandLike.span_eq_top`、`SelmerDatum.span_range_eq_top` |
| 「階数 ≤ D.r、紐の長さ ≤ D.t」 | `IsMainSummandWeights.rank_mem`・`t_le`、`IsLiftSetting.rank_le` |
| 「ℓ p₀ p₁ の外で不分岐」 | `IsConjSelfDualOfLevel.local_conditions`、`SelmerDatum.unramified`、`selmerCocycles`・`crystallineSelmerLength` の中の `placesDividing D.E ℓ ∪ placesAboveM D ∪ .conjClosure Q` |

---

## 10. p 進の世界との行き来

### 出口の主張は順方向（ℂ → ℚ̄_ℓ）しか使っていない
`IsRegularFamily`、`HasSmallRatios`（`HeightLe`）、`HasDenominatorsLe`、`ClearsProjection`、`DenominatorLe`、`IsTestForm` の定義に現れるのは `‖ι x‖` と `integralForms (PadicPlace.ofIso ι)` だけです。型は `ℂ ≃+* PadicAlgCl ℓ` ですが、逆写像は定義の中に出てきません（コードを読んで確かめた）。

### 逆写像 `ιℓ.symm` が出る所
Congruences の中では 6 ファイルです（grep で確認）。

**本当に要ると思われる所（ℓ 進側で作ったものを複素数側の対象に戻す）**
- `Selmer/ClassSums.lean:488`（`exists_tameChar_invAvatar_eq`）：一般定理が与える ℓ 進のガロア指標 `ψ` から複素数値の指標 `χ := MonoidHom.comp ιℓ.symm (…)` を作り、`D.TameChar` に戻す。ひねり `θ` 自体が複素数側の対象なので、ここは逆向きが本質。ただし値は有限位数、つまり 1 の冪根のはずで、代数的数の範囲の逆で足りる（有限位数というのは推測）。
- `FirstOrder/HeckeStrings.lean:88–99`、`FirstOrder/DenominatorBound.lean:1240`（`exists_diagonal_mem_norm_ge`）：ℓ 進整数の係数 `d p` で複素数の作用素を足し合わせる（`∑ p, ιℓ.symm (d p) • G p`）。分母を払う作用素 `Λ : End ℂ Z` は ℓ 進側の数で作るので、戻す必要がある。
- `FirstOrder/TiedTraces.lean:450–719`、`FirstOrder/AuxiliaryPrimeTie.lean`、`FirstOrder/DenominatorBound.lean:1007–1125`：ℓ 進のヘッケ環の元 `t` を、複素数の形式の系 `x` に `ιℓ.symm (t.val x) •` で働かせる。Lib の `EllAdicIntegers := intQpBar ℓ` と `instance : Algebra EllAdicIntegers ℂ := (ιℓ.symm.toRingHom.domRestrict _).toAlgebra` も同じ仕組み。

**埋め込みだけで足りそうな所**
- `FirstOrder/HeckeStrings.lean:374, 410, 422`、`FirstOrder/DenominatorBound.lean:244, 333, 347`：`ιℓ.symm (normalizingAvatar O y.frob).val`。`normalizingAvatar_eq_of_isFrob_inv`（SelmerHypotheses:571）により、ℓ の外のフロベニウスでは `normalizingAvatar O s = ιℓ (O.charW.frobValue r w)⁻¹ ^ d` なので、複素数 `(O.charW.frobValue r w)⁻¹` を直に書けるはず。置き換えて通るかは試していない。
- `LocalLoss/Basic.lean:81`（`complexEmbeddingOf e g := ιℓ.symm ∘ g⁻¹ ∘ e`）：`E → ℚ̄_ℓ` から `E → ℂ` を作る。要るのは「E の埋め込みの間の全単射」で、「`σ : E →+* ℂ` で `ιℓ ∘ σ = g⁻¹ ∘ e` となるもの」と順方向で特徴づけられる。ホッジ・テイトの跳び `J : (D.E →+* ℂ) → Multiset ℤ` を複素埋め込みで添字づけているための変換。
- `FirstOrder/HeckeStrings.lean:449`（`(e.map …).map ιℓ.symm.toRingHom`）：ℓ 進整数係数の多項式を複素数係数に写す。上の `EllAdicIntegers` と同じ種類で、代数的な係数に限れば埋め込みで足りるかもしれないが、未確認。

**順方向だけの所**
- `TameChar.invAvatar`（SelmerHypotheses:141）、`normalizingAvatar`、`IsMainSummand` の中の `Attached H S`、`HasLiftTrace`、L 値の比の評価（`ellVal (ιℓ (p.ratio ξ s))`）、`norm_inv_le_exp_of_ellVal_le`。

### 読みにくさ
- `ϑ.invAvatar` は `[PadicIso ℓ]` のインスタンスに依存するが、主張の字面には `ι` が出ない。同じ定理の中に、明示の `(ι : PadicIso ℓ)`・`ι.ιℓ` とインスタンス経由の `ιℓ` が混ざる（FitTwistsExist:390–535）。
- 出口では `PrimePadicIso` の `κ.2` を `⟨κ.2⟩ : PadicIso κ.1` に包み直している（:548）。これは把握済みの「型が三つ」の件の現れです。

---

## 読んだファイルと読まなかったファイル

**定義と主張を読んだ（証明は必要な所だけ）**
- `Congruences/FitTwistsExist.lean`（全体）、`Congruences/ClearingBound.lean`（全体）
- `Congruences/GaloisRepresentations/SelmerHypotheses.lean`（ほぼ全体）
- `Congruences/FirstOrder/DenominatorBound.lean`（冒頭、140–262、738–800、1146–1375）
- `Congruences/FirstOrder/EvenClasses.lean`（50–150）
- `Congruences/Selmer/TwistingTheorem.lean`（冒頭、主な主張）、`GeneralTheorem.lean`（40–110、420–460）、`SelmerData.lean`（60–185、240–345）、`Line.lean`（110–185）、`StickelbergerSystems.lean`（220–265）、`AuxiliaryPrimes.lean`（50–120、486–545）、`ClassSums.lean`（425–492）
- `Congruences/LocalLoss/Basic.lean`（60–162、455–560）

**冒頭の説明、宣言の一覧、一部の定義だけ見た**
- `GaloisRepresentations/AttachedRepresentations.lean`、`BaseLevelOfLabel.lean`、`RowsAndColumnsFromLabels.lean`、`RowsFromEigensystems.lean`
- `FirstOrder/TraceRelations.lean`、`RibetElement.lean`、`HeckeStrings.lean`、`TiedTraces.lean`
- `LocalLoss/CrystallineCocycles.lean`、`CrystallineDefect.lean`
- `Lifting/CutExponentBounds.lean`、`SidePoints.lean`
- `Selmer/MainSummands.lean`、`LValueSystems.lean`、`OneSystem.lean`、`Untied.lean`（定義数個）

**定義の行の一覧（grep）でしか見ていない。中身は読んでいない**
- `FirstOrder/`：`AuxiliaryPrimeTie`、`FittingBlock`、`KummerMaps`、`OnePrime`、`RibetLemma`、`RibetMatrices`、`RibetMethod`、`TateTwistCocycles`、`TrianglePrimes`
- `Lifting/`：`CupOrthogonalityBounds`、`CupProductBound`、`DeepPoints`、`ExponentLattices`、`FewLowJumps`、`HodgeExpansion`、`LongGap`、`SafeMoves`、`TameCharts`
- `LocalLoss/`：`LocalLattices`、`TateDualBound`
- `Selmer/`：`Count`、`Descent`、`Mirror`、`RootsOfUnity`、`StickelbergerLine`

**フォルダの外で、定義を確かめるために見たもの**
- `Determinant/Twist/FitTwists.lean`（120–250）、`OneLift/TestedForms.lean`（395–450）、`OneLift/HeckeValues/CentralAction.lean`（306–341）、`Reduction/Lattices/Heights.lean`（25–55）、`Reduction/Data/LevelAndTwists.lean`（264–395）
- Lib：`General/Algebra/AdicCompletion.lean`（90–125）、`GaloisRep/Main/AllRanks.lean`（550–575）

`grh-par-*`、`grh-edit`、`grh-export` は読んでいません。

読んでいない部分、とくに Lifting と FirstOrder の内部には、同種の候補（数の引数、`Bool`、存在を定義に置き換えた跡）がまだあるはずです。「Rewritten from」の件数は、`OneSystem` 11、`Descent` 9、`KummerMaps` 8 など、読んでいないファイルにも多く残っています。
