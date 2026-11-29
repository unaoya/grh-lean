# 下界の側（Determinant/、OneLift/）のリファクタリング候補

場所は `grh-snapshot/src/New/` からの相対パス。「読んだ」は定義や主張の本文を開いて確かめたもの、「推測」は冒頭の説明や docstring だけに基づくものです。証明の中身はほぼ読んでいません。

## 候補（重要と思う順、25 個）

**1. 鎖の行列式の分解が、名無しの指数 `e` を持つほぼ同じ主張で 4 本ある**
- 種類：2、5、4
- 場所：`Determinant/Chain/NormOfChain.lean:375` `exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant`、`:420` `exists_div_chainDeterminant_one_eq`、`:443` `exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq`、`Determinant/Twist/LongForms.lean:165` `exists_chainDeterminant_one_div_eq`
- 何が起きているか：どれも `∃ e : ℤ, ∀ ϑ, chainDeterminant ϑ / chainDeterminant 1 = ((normQ ^ (e/2) * ∏ quotientRatio i j ϑ))^targetDim * ∏ liftDeterminant …` の形で、違いは 1 で割るか、逆数か、正値性を束ねるかだけです。`e` は毎回 `∃` で、同じ数だと主張からは分かりません。括弧の中のスカラーにも名前がありません。
- 直し方：指数を `chainNormExponent`、スカラーを `chainRatioScalar ϑ` と定義し、等式 1 本と正値性の補題に分ける。
- 確かさ：読んだ。

**2. `HasAbsUpToNormPower` が定数 C と指数 k を存在の中に隠し、指数は後から対数で復元している**
- 種類：5、3、9
- 場所：`Determinant/Chain/Moduli.lean:128` `HasAbsUpToNormPower`、`:173` `normDivLogExponent`、`:180` `normDivExponent`、`:189` `normDivExponent_spec`
- 何が起きているか：`∃ (C : ℝ) (k : ℤ), ∀ ϑ, ‖c ϑ‖^2 = C * normQ^k * f ϑ^2` で、`C = 0` も許します。指数は `Int.floor (sSup (2 * log(‖c ϑ / c 1‖ / f ϑ) / log normQ '' …))` として作り直され、docstring は「The value of the formula is immaterial when there is no such twist」と書いています。指数が何から来るか（c_Q の r·t、`lValueProd` の z² など）は読めません。
- 直し方：`C` と `k` を引数に持つ `HasAbsUpToNormPower c f C k` にして、積で指数が足されることを主張に出す。
- 確かさ：読んだ。

**3. 一本の持ち上げのグラム形式が 4 つの形で述べられ、定数はどれも `∃`**
- 種類：2、5
- 場所：`Determinant/Norms/AdjointThetaLift.lean:930` `exists_hasSum_rallisTerm_inner_singleLift`（`∃ A ≠ 0`、`gramFactor` と `rallisTerm`）、`:1014` `exists_hasSum_inner_singleLift`（`∃ c ≠ 0`、`twistFactor` と `cosetTerm`）、`:1029` `exists_adjoint_singleLift_comp_eq`（`Θ*Θ = (c * c_Q) • R`）、`Determinant/Chain/NormOfChain.lean:126` `exists_normDet_goodLift_sq_eq`（`(A * c_Q)^targetDim * det`）
- 何が起きているか：定数の実体は `singleLiftGramFactor j (singleLiftRallisFactor j C)`（`:919`、`:974`）で、次元と `chosenFactor` を掛けたものです。ただし `C` は Lib の Rallis の公式から `obtain` で取られ、主張には出ません。`singleLiftGramFactor_spec`（`:979`）は「定数 A と仮定を受け取り、別の定数で言い直す」形で、証明の段取りがそのまま補題になっています。
- 直し方：`liftNormConstant j` を一つ定義し、`Θ_j* Θ_j = c_j · c_Q · R_j` を等式で 1 本にする。項ごとの形はその系にする。
- 確かさ：読んだ。

**4. `c_Q` が「j = 1 の組の `twistFactor`」として書かれている**
- 種類：6、3
- 場所：`Determinant/Chain/NormOfChain.lean:239`、`:328`（`(D.descentPair ϑ 1).twistFactor ^ D.m`）と `:129`（`(D.descentPair ϑ j).twistFactor`）。定義は `Determinant/Norms/AdjointThetaLift.lean:629`
- 何が起きているか：定義は `(∏_{w∈Q} q_w)^(r·t) * ∏_{w∈Q} ∏_{i=t+1}^{t+r} (1 − q_w^(−i))` で、Q、r、t だけの関数です。鎖の主張では j = 1 の組で代表させて m 乗しています。j 番目の持ち上げのひねりは ϑ^j ですが、`TameChar.pow` は Q を変えない（`Reduction/Data/LevelAndTwists.lean:365` で `Q := ϑ.Q`）ので値は同じです。この事情は主張からは読めません。
- 直し方：`D.twistNormFactor ϑ`（Q だけに依る）を定義し、`descentPair` を経由しない。
- 確かさ：式は読んだ。`rankDiff` の定義は見ていないので、「j に依らない」は式の形からの判断です。

**5. 旗 `z : Bool` が「二つの格子」を選び、その意味が何か所にも散らばっている**
- 種類：7
- 場所：`Determinant/AuxiliaryForms/PathData.lean:80` `triangleTwist`、`:87` `triangleExponent`、`:98` `triangleModulus`、`:152` `gridSpace`、`:167` `GridForm`、`Determinant/Chain/TriangleLifts.lean:264`、`Determinant/Chain/ChainNorms.lean:172`、`:660`
- 何が起きているか：`z = false` は Y の格子、`true` は Ỹ の格子です。この一つの旗から次が決まります。
  - ひねり：ϑ か 1
  - 選んだ素点での指数：1 か `natB`
  - 塊の長さ：`D.t - z.toNat`
  - 始まりの階数：`D.r + z.toNat`
  - 始まりの水準：`chosenLevel` か `principalLevel … gridLevelGen`
  - `GridForm` が形式か共役形式か
  - 節点 `(true, i, j)` は Ỹ^j_i で、添字が入れ替わる

  `exists_isTriangle` は `z = false → HasSquareModuli …` と旗で結論を分けています。
- 直し方：`inductive Grid | Y | Ytilde` にするか、`twist`、`exponent`、`blockLength`、`baseLevel` を欄に持つ構造体を二つ作り、`z.toNat` の算術をなくす。
- 確かさ：読んだ。

**6. 別の旗がさらに二つあり、`!z` で互いに変換されている**
- 種類：7
- 場所：`Determinant/AuxiliaryForms/PathData.lean:174` `gridChar`（`c : Bool`）、`:162` `gridKernel`（`Bool → …`）、使用は `Determinant/Chain/ChainNorms.lean:134`、`Determinant/AuxiliaryForms/FirstPath.lean:66`
- 何が起きているか：`gridChar ϑ c l n` の `c` は「縦の辺（ひねり ϑ^(l+1) が乗る）か横の辺か」で、υ の指数も `(card n + (!c).toNat) / 2` と旗で変わります。三角形の中では `D.gridChar ϑ (!z) …` と、格子の旗の否定を渡しています。`gridKernel z i j : Bool → …` の Bool は「パラメータか、その符号反転か」で、`GridForm` は `true` を取ります。
- 直し方：`EdgeKind | twisted | untwisted` と `FormSide | form | conjugate` に分け、`!z` の所は「三角形の辺の種類」という関数にする。
- 確かさ：読んだ。

**7. 三回の交換を `Option ℤˣ` で番号づけている**
- 種類：7
- 場所：`OneLift/ComparisonOperator/ThreeExchanges.lean:146` `exchangePair`、`:185` `heckeValueProd`、`:91` `signPoint`、`OneLift/HeckeValues/TwistedValueHeights.lean:1085`、`:1097`
- 何が起きているか：`none` は三回目の交換（指標 μ_j⁰ υ^n、点 `mainPairPoint = 7(m/2) + k/2`、ひねり ϑ）です。`some (-1)` は一回目（点 m/2、ひねり ϑ⁻¹）、`some 1` は二回目（点 m、ひねり ϑ）です。ひねりの符号は `i.getD 1`、点は `if s = 1 then D.m else D.m / 2`、範囲は `i.elim (7 * (D.m / 2)) D.signPoint` で取り出しています。
- 直し方：`inductive ExchangeStep | first | second | third` に `point`、`twistSign`、`character` を持たせる。
- 確かさ：読んだ。

**8. ヘッケ値の高さの評価に `10 * m * x₁` と `6 * denominatorBudget` が直に出る**
- 種類：4
- 場所：`OneLift/HeckeValues/TwistedValueHeights.lean:1148` `heightLe_inv_heckeValueProd_div`、`:911` `heightLe_inv_ratio`、`OneLift/LiftVolumeHeight.lean:755` `heightLe_liftDeterminant_ratio`
- 何が起きているか：結論は `HeightLe (10 * D.m * D.x₁ + D.k * (6 * D.denominatorBudget - D.directionAmount))` です。`heckeValueRatioFactors_spec`（`:1101`）を読むと、10m は「分岐する組 5m 個 × 2 乗 × 各 x₁」、k は「主な組 k/2 個 × 2 乗」と分かります。主張からは分かりません。
- 直し方：「主な組の比の高さ ≤ h_main、分岐する組の比の高さ ≤ h_ram なら、全体 ≤ 2·#B·h_ram + 2·#A·h_main」という形にし、数の代入は最後に 1 か所で行う。
- 確かさ：読んだ。6 の出所は見ていません。

**9. 比較の作用素の定義に、具体的な大きさが欄として入っている**
- 種類：4
- 場所：`OneLift/LiftVolumeHeight.lean:182` `IsComparisonOperator`（欄 `normSqAt_le`、`:205`）、`:500`、`:723`、`OneLift/ComparisonOperator/GluingMaps.lean:334`、`:712`、`:752`、`OneLift/ComparisonOperator/FirstFactors.lean:171`
- 何が起きているか：`(U 1 φ).normSqAt σ ≤ exp (3 * (f m b logB²)) ^ 2 * φ.normSqAt σ` が構造体の中にあります。同じ `exp (D.f * D.m * D.b * D.logB ^ 2)` が、第一因子（1 倍）、貼り合わせ（2 倍）、枠（2 倍）、作用素（3 倍）と積み上がります。
- 直し方：`IsComparisonOperator j U B` と上界を引数にし、「第一因子 ≤ B₁ なら glue ≤ … なら U_1 ≤ …」と仮定つきで述べる。
- 確かさ：読んだ。

**10. 補助の形式の側の `x ^ 99`、`x ^ 200`、`x ^ 201`、`x ^ 202`、L 値の側の `x ^ 33`、`x ^ 34`、`x ^ 42`**
- 種類：4
- 場所：`Determinant/AuxiliaryForms/SpanningForms.lean:308`、`:328`、`:363`、`:490`、`:790`、`:826`、`Determinant/Twist/LongForms.lean:47` `IsAuxiliaryForm`、`OneLift/HeckeValues/AlgebraicPartSize.lean:128`、`:145`、`:483`、`OneLift/HeckeValues/TwistedValueHeights.lean:750`
- 何が起きているか：`exp (D.x ^ 99 * D.b ^ 2)`（類の数、短い形式）、`exp (D.x ^ 200 * D.b ^ 2)`（Ξ の共役）、その積 `≤ exp (x^201 b²)`、結論 `exp (D.x ^ 202 * D.b ^ 2)` と一つずつ上がります。`IsAuxiliaryForm` では `exp (2 x₁² b²)` に替わります。`:750` は `exp (f * m / k * b + 3 * x ^ 34)` です。
- 直し方：`IsShort B` のように上界を引数で運び、指数どうしの関係（99 + 200 ≤ 201 など）は補題 1 本にまとめる。
- 確かさ：読んだ。`IsAuxiliaryForm` の本体は docstring と欄の説明だけです。

**11. L 値の比の積が二つの名前であり、同じ分解の補題が 3 本、同じ補題が 2 本ある**
- 種類：1、2
- 場所：`Determinant/Chain/Moduli.lean:61` `lRatioProd`、`Determinant/Twist/FitTwists.lean:83` `CriticalPair.ratio`、橋は `Moduli.lean:87`。分解は `Moduli.lean:98` `lValueProd_mul_inv_eq`、`:420` `lValueProd_mul_zpow_eq`、`OneLift/HeckeValues/TwistedRatio.lean:434` `lValueProd_eq_mul_prod_ratio_sq`。`Moduli.lean:75` `CriticalPair.L_mul_inv` と `TwistedRatio.lean:136` `L_inv_mul` は主張が一字一句同じです。
- 何が起きているか：`lRatioProd ν s ϑ`（ℝ、1..s の積、符号なし）と `p.ratio ϑ s`（ℂ、一点、符号つき）は同じ比です。「ひねった `lValueProd` = ひねらない分 × N(Q)^(z²) × 比の 2 乗」が 3 通りに書かれています。
- 直し方：`ratio` を ℝ 値の一点の定義にして `lRatioProd` をその積と定義し、分解は符号つきの 1 本にする。
- 確かさ：読んだ。

**12. `quotientRatio`、`turnRatio`、`IsRamifiedRatio` はどれも「分岐する組の `lRatioProd` を ϑ^n で」だが、別々に定義されている**
- 種類：1、3
- 場所：`Determinant/Chain/Moduli.lean:337` `quotientRatio`、`:307` `quotientPair`、`:254` `IsRamifiedRatio`、`Determinant/AuxiliaryForms/Turns.lean:621` `turnRatio`、`:628` `squarePair`
- 何が起きているか：
  - `quotientRatio i j ϑ = lRatioProd (μ_j / μ_i) t (ϑ.pow (j - i))`。自然数の切り捨て引き算で、`quotientPair` を使わず指標を直に書いています。
  - `turnRatio i j ϑ = lRatioProd (μ_{i+1} μ_{j+1}) t (ϑ.pow (j+1))`。
  - `IsRamifiedRatio F` は `∃ p n` で同じ形を言い直しています。
- 直し方：`CriticalPair.ratioProd p n ϑ` を一つ定義し、`quotientRatio i j := (quotientPair (j−i)).ratioProd (j−i)`、`turnRatio i j := (squarePair i j).ratioProd (j+1)` とする。
- 確かさ：読んだ。

**13. U(1) → U(2z) の持ち上げのノルムの定数が 3 回書かれている**
- 種類：1
- 場所：`OneLift/HeckeValues/TwistedRatio.lean:76` `trivialLiftNormFactor`（中の `let mass`）、`OneLift/HeckeValues/AlgebraicPartSize.lean:304` `trivialLiftVolumeFactor`、`OneLift/HeckeValues/CharacterLiftNorm.lean:552`（`inner_trivialLift_self_eq_L` の `let C`）
- 何が起きているか：どれも `vol[U(n)] * vol[U(1)] / eulerProd placeSign (card n / 2)` です。`trivialLiftNormFactor_spec` の証明でも同じ `let` が繰り返されます。
- 直し方：`trivialLiftVolumeFactor` を前に出し、ほかはそれを使う。
- 確かさ：読んだ。

**14. 「射影の分母を払う」が二つの定義である**
- 種類：1、2
- 場所：`Determinant/Twist/FitTwists.lean:169` `ClearsProjection`、`OneLift/TestedForms.lean:440` `Selmer.DenominatorLe`
- 何が起きているか：どちらも `∃ Λ, exp (-(dim Z * (r * β))) ≤ ‖ι Λ.det‖ ∧ ∀ y 整, IsOrthogonalToFalseLifts … y → Λ (pr y) 整` です。`ClearsProjection` は O = `descentPair ϑ j`、e₀ = `D.e₀`、Z = `range goodLift` への特殊化で、内積の節がありません。また、偽の持ち上げの Z は、`IsTestForm`（`TestedForms.lean:419`）では `normalizedDescent.ker`、`LiftVolumeHeight` では `(goodLift).rangeᗮ` と二通りに書かれます。
- 直し方：`ClearsProjection` を `DenominatorLe` の弱い形として導くか、節ごとに分けた述語にして共有する。Z は「持ち上げの直交補空間」に統一する。
- 確かさ：読んだ。`ker = rangeᗮ` は `normalizedDescent_eq_zero_iff` の docstring からの推測です。

**15. 随伴の補題が左右を入れ替えただけで 2 本ある**
- 種類：2
- 場所：`Determinant/Chain/ChainNorms.lean:428` `exists_inner_triangleTransposedLift_eq`、`:478` `exists_inner_triangleReversedLift_eq`
- 何が起きているか：前者は `⟪d x, y⟫ = c ϑ * ⟪x, rev …⟫`、後者は `⟪x, rev …⟫ = c ϑ * ⟪d x, y⟫` で、仮定は同じです。定数はどちらも `∃ c, HasAbsUpToNormPower c 1` です。
- 直し方：定数に名前を付けて 1 本にし、逆向きは `inv` で出す。
- 確かさ：読んだ。

**16. 性質を束ねた主張と、`let … ; A ∧ B ∧ …` の形の `_spec`**
- 種類：5
- 場所：`Determinant/Chain/Moduli.lean:438` `isTameFor_mul_and_lValueProd_eq`（直前の 3 補題の連言）、`Determinant/Twist/FitTwists.lean:74`、`OneLift/HeckeValues/TwistedRatio.lean:229`、`:316`、`OneLift/ComparisonOperator/ThreeExchanges.lean:388`、`OneLift/HeckeValues/TwistedValueHeights.lean:1101` `heckeValueRatioFactors_spec`、`TwistedRatio.lean:84`、`Determinant/Chain/ChainNorms.lean:804`、`OneLift/LiftVolumeHeight.lean:647`、`OneLift/HeckeValues/CharacterLiftNorm.lean:72` `HasEmptyRow := (…) ∧ HasLiftRank n`
- 何が起きているか：例は `heckeValueRatioFactors_spec` で、`let e … let s …; 2 * #A = D.k ∧ #B = 5 * D.m ∧ (∀ a ∈ A, 主な組) ∧ (∀ b, 分岐) ∧ ∀ ϑ, 分解` と 5 つが一つになっています。
- 直し方：連言を一つずつの補題にする。`Moduli.lean:438` と `FitTwists.lean:74` は使う側を個別の補題に替えれば消せます。
- 確かさ：`Moduli`、`FitTwists`、`TwistedRatio`、`TwistedValueHeights` は読んだ。ほかは名前と主張の頭だけです。

**17. `RankOneIndex` と `IsMainPair` が、証明用の添字型を定義に含む**
- 種類：3
- 場所：`Determinant/Twist/FitTwists.lean:105` `RankOneIndex`、`:129` `IsMainPair`（欄 `hasLiftRank`）、`OneLift/HeckeValues/CharacterLiftNorm.lean:68` `HasLiftRank`
- 何が起きているか：`RankOneIndex z := (Fin 12 ⊕ Fin 4 ⊕ Fin 4) ⊕ Fin (2 * z - 20)` は、検査の形式を作る 4 つの塊の分け方です。これが「主な組」の定義の欄に入っています。数学的な条件は m < z ≤ r、馴分岐部分 ω^j、w_j + r − t ≤ c ≤ w_j だけです。
- 直し方：`IsMainPair` から添字型を外して `Fin (2 * z)` で述べ、4 つの塊への分解は検査の形式を作る所で同値として導入する。
- 確かさ：読んだ。

**18. 全域化のための切り捨てと、証明から切り出した「定数を引数に取る定義」**
- 種類：3、8
- 場所：
  - `OneLift/HeckeValues/TwistedRatio.lean:402` `lowerPoint`（`z := 1 ⊔ z ⊓ p.z`、docstring は「Clamping makes the definition total」）
  - `Determinant/Chain/Moduli.lean:337`（`j - i`）
  - `Determinant/Norms/AdjointThetaLift.lean:260` `singleLift`（範囲外の j で 0）
  - `Determinant/Chain/NormOfChain.lean:77` `liftDeterminant (j : ℕ)`
  - `Determinant/Chain/NormOfChain.lean:364` `chainDeterminantFactor (C) (A)`
  - `Determinant/Chain/ChainNorms.lean:581` `triangleAdjointSquareFactor (descent commutation shift ascent)`
  - `Determinant/Chain/TriangleNorms.lean:476` `weightedChainStepFactor`
  - `Determinant/Chain/NormOfChain.lean:206` `chainGramIndexConstant`
- 何が起きているか：前半は範囲外の値をつぶして型を合わせています。後半は「任意の 4 つの関数を受け取って掛け合わせる」定義で、docstring は「Combine the descent, commutation, shift and ascent factors」「Rewritten from …」と証明の段取りの説明です。
- 直し方：添字を `D.LiftIndex` や `Icc 1 p.z` の元にする。後半は private にするか、具体的な因子を代入した名前つきの定数にする。
- 確かさ：`lowerPoint`、`quotientRatio`、`liftDeterminant` は読んだ。後半は docstring と型だけです。

**19. 「flat」「♭」が 4 つの別のものに使われている**
- 種類：6
- 場所：`OneLift/HeckeValues/CharacterLiftNorm.lean:72` `HasEmptyRow`、`OneLift/ComparisonOperator/ExchangeData.lean:176` `FlatIndex`、`Determinant/AuxiliaryForms/FirstPath.lean:333` `IsFlatRestriction`、`:352` `flatRestriction`、`:343` `flatChainMap`
- 何が起きているか：
  - `HasEmptyRow`：ν の重みが −z の組。`AlgebraicPartSize.lean:122`、`TwistedValueHeights.lean:1142` の docstring では「flat pair」と呼びます。
  - `FlatIndex`：W♭ = E^{6m+1}。
  - `flatRestriction`：res^♭、Ỹ^0_0 から Y₀ への制限。
  - `flatChainMap`：Θ^♭、転置の鎖。
- 直し方：組は「空の行」に統一し、res^♭ と Θ^♭ は `deepLevelRestriction`、`transposedChainAtLevel` のように中身で呼ぶ。
- 確かさ：読んだ。

**20. ひねりの冪と自明なひねりが何通りもあり、`liftDeterminant ϑ j` は実は ϑ^j での値**
- 種類：6、1
- 場所：`Reduction/Data/LevelAndTwists.lean:365` `TameChar.pow`、`:391` `MFoldTwist.powTwist`、`Determinant/Chain/NormOfChain.lean:77`、`OneLift/LiftVolumeHeight.lean:742` `mFoldTwist_one_pow`
- 何が起きているか：`ϑ.pow j : TameChar` と `ϑ.powTwist j : Twist` があります。自明なひねりは `(1 : D.MFoldTwist)`、`(1 : D.Twist)`、`TameChar.one`、`.one` の 4 通りです。`liftDeterminant ϑ j := (goodLift (ϑ.pow j) j).normDet ^ 2` は名前に冪が出ません。そのため `heightLe_liftDeterminant_ratio` の `liftDeterminant (θ ι) j` と、`heckeValueProd j ((θ ι).powTwist j)` が並びます。
- 直し方：`liftDeterminant` はひねりをそのまま引数に取り（Z_j(ϑ)）、鎖の側で ϑ^j を渡す。冪は 1 種類にして型強制で落とす。
- 確かさ：読んだ。

**21. `trivialLift` の「trivial」は定数関数 1 の持ち上げの意味で、自明なひねりではない。同じ名前が 2 つある**
- 種類：6
- 場所：`OneLift/HeckeValues/CharacterLift.lean` の `LValueData.trivialLift`（場所は冒頭の説明から）、`OneLift/HeckeValues/CharacterLiftNorm.lean:104` `CriticalPair.trivialLift`
- 何が起きているか：後者は前者に `vacuumScale ^ card n * (conj π̄_M * jetScale) ^ rowLengthSum` を掛けたもので、「ν ϑ の持ち上げ」です。そのため `trivialLift hp.hasLiftRank TameChar.one`（自明なひねりでの trivialLift）や、`trivialLift H ϑ`（ひねった trivialLift）という式が出ます。
- 直し方：`characterLift`（未正規化）と `scaledCharacterLift`（正規化済み）にする。
- 確かさ：`CriticalPair.trivialLift` は読んだ。`LValueData.trivialLift` は冒頭の説明と `trivialLift_eq_smul_thetaLift` の主張からです。

**22. 貼り合わせの `twistFactor`（c′_ϑ）が `choose` で取られ、ヘッケ値との関係の定数 C が名無し**
- 種類：5、6、9
- 場所：`OneLift/ComparisonOperator/GluingMaps.lean:294` `exists_mul_firstFactorPairing_eq`、`:308` `twistFactor`、`OneLift/ComparisonOperator/ThreeExchanges.lean:762`、`OneLift/LiftVolumeHeight.lean:218` `heckeValueProd_div_eq`
- 何が起きているか：`∃ (C : ℂ) (c : D.Twist → ℂ), ∀ ϑ, ‖c ϑ‖^2 = C / heckeValueProd j ϑ ∧ …` から `.choose_spec.choose` で `twistFactor` を取っています。`C` は 2 乗ノルムなのに ℂ 型で、docstring は「possibly 0」です。非零は後で `twistFactor_ne_zero`（`GluingMaps.lean:1079`）が示します。`DescentPair.twistFactor`（c_Q）と同じ名前なのは既に把握済みです。
- 直し方：三回の交換の定数の積に `exchangeConstant j ϑ` と名前を付け、`‖·‖² · Γ_j(ϑ) = C_j` を等式で述べる。
- 確かさ：読んだ。

**23. 交換の恒等式の定数の符号と零が、主張の中で宙に浮いている**
- 種類：3、5
- 場所：`Determinant/Exchange/TheoremForPartners.lean:1107` `exchange_identity`、`Determinant/Exchange/LargeTriple.lean:450` `RowColExchangeIdentity`、`Determinant/Chain/TriangleNorms.lean:152` `SquareCommutes`、`Determinant/Chain/ChainNorms.lean:169`、`:208`
- 何が起きているか：
  - `exchange_identity` は `∃ C, 0 < C ∧ … ‖c‖^2 = C * lValueProd … ∧ C * lValueProd … ≠ 0` で、非零の節は正値性から出るはずの重複です。証明は `C ≤ 0` の場合を別に処理しています。
  - `RowColExchangeIdentity` は `C * ‖c‖^2 = …` と C を反対側に置き、docstring は「No sign is asked of C」です。
  - 正方形の定数は `κ / c`（κ は 0 かもしれない）や `conj (β ϑ)⁻¹`（β = 0 なら 0）です。
- 直し方：`C > 0` と `c ≠ 0` を最初の主張で出し、後段は `c⁻¹` を普通に使う。
- 確かさ：主張は読んだ。零の場合が実際に起こるかは確かめていません。

**24. 同じ「二つの形式の組」が、積と `∀ z : Bool` の二通りで書かれる**
- 種類：1、7
- 場所：`Determinant/AuxiliaryForms/PathData.lean:780` `PeriodTriple`（`MFoldTwist × GridForm false 0 m × GridForm true 0 m`）、`Determinant/AuxiliaryForms/LastPath.lean:699` `lastPathPeriod`（`y : ∀ z : Bool, D.GridForm z 0 D.m`）
- 何が起きているか：最初の道の周期は三つ組、最後の道の和 Ξ は Bool で添字づけた族を取ります。`IsProportional Γ Ψ Ξ` で両者を比べるとき、詰め替えが要ります。
- 直し方：`structure PathEnds`（`onY`、`onYtilde`）に統一する。
- 確かさ：定義は読んだ。詰め替えの場所は見ていません。

**25. 抽象的な三角形 `HasSquareModuli` が、一般的な事実を欄に持つ**
- 種類：3、11
- 場所：`Determinant/Chain/TriangleNorms.lean:181` `HasSquareModuli`、`:168` `IsTriangle`、使用は `Determinant/Chain/ChainNorms.lean:664`
- 何が起きているか：「c の絶対値は f」という関係 `M` を抽象的な引数にし、`modulus_one : M 1 1` と `modulus_mul` を「三角形の正方形の性質」と同じ構造体の欄にしています。使う所では `M := D.HasAbsUpToNormPower`、`L := D.quotientRatio` を入れるだけです。`IsTriangle` の `square_commutes` は `∃ β` で、`HasSquareModuli` の `exists_modulus_commutes` が同じ β をもう一度 `∃` で取るため、二つの β が同じとは言えません。
- 直し方：`M` の乗法性は型クラスか別の仮定にする。正方形の定数 `β i n` を関数として構造体に持たせ、`IsTriangle` と共有する。
- 確かさ：読んだ。

## 9 の表：定数と正規化の因子

| 名前 | 場所 | 中身 | ϑ に依るか | 何から決まるか |
|---|---|---|---|---|
| `Exchange.lValueProd S ν e` | `Lib/SiegelWeil/Tower/FiniteTateIntegral.lean:56` | (∏_{w∈S} q_w)^(e²) · ∏_{z=1}^e \|L^S(z,ν)\|²（ℝ） | S と ν を通じて | 基本の量 |
| `lValueProdInt 𝔠 e` | 同 `:61` | 上を e ∈ ℤ に延長（L_*(−e) = L_*(e)⁻¹） | 同上 | `lValueProd` |
| `lRatioProd ν s ϑ` | `Determinant/Chain/Moduli.lean:61` | ∏_{z=1}^s \|L^{MQ}(z,(νϑ)⁻¹)\| / \|L^M(z,ν⁻¹)\|（ℝ） | 依る。自明なひねりで 1 | `lValueProd(νϑ) = lValueProd(ν) · N(Q)^(z²) · lRatioProd²`（`:98`） |
| `CriticalPair.ratio p ϑ s` | `Determinant/Twist/FitTwists.lean:83` | 一点 z での同じ比（ℂ、符号 s つき） | 依る | `lRatioProd = ∏ ratio`（`Moduli:87`）。`= algPart ϑ / algPart 1`（`TwistedRatio:241`） |
| `quotientRatio i j ϑ` | `Moduli.lean:337` | `lRatioProd (μ_j/μ_i) t (ϑ^(j−i))` | 依る | `lRatioProd`。鎖の定数の絶対値 |
| `turnRatio i j ϑ` | `Determinant/AuxiliaryForms/Turns.lean:621` | `lRatioProd (μ_{i+1} μ_{j+1}) t (ϑ^(j+1))` | 依る | `lRatioProd`。補助の形式の γ ϑ の絶対値 |
| `heckeValueProd j ϑ`（Γ_j） | `OneLift/ComparisonOperator/ThreeExchanges.lean:185` | ∏_{i∈{none,+1,−1}} `lValueProd (M∪Q) ((ν_i ϑ^{s_i})⁻¹) z_i`（ℂ に埋め込み。1 での値で割っていない） | 依る | `= N(Q)^(∑ z_i²) · (∏ ratio)² · Γ_j(1)`（`TwistedValueHeights:1057`） |
| `DescentPair.twistFactor`（c_Q） | `Determinant/Norms/AdjointThetaLift.lean:629` | N(Q)^(r·t) · ∏_{w∈Q} ∏_{i=t+1}^{t+r}(1 − q_w^(−i)) | Q だけに依る | `gramFactor / #行列 = chosenFactor · twistFactor`（`:669`） |
| `DescentPair.gramFactor` | 同 `:617` | [K₀ : 水準(V)] · #GL_r(mod Q) · N(Q)^(t·r) / #GL_r(mod 選んだ素点) | Q に依る | 水準の指数と `blockFn` の 2 乗和 |
| `DescentPair.chosenFactor` | 同 `:637` | ∏_{選んだ w} ∏_{i=t+1}^{t+r}(1 − q_w^(−i)) / #GL_r(k_w) | 依らない | 選んだ素点だけ |
| `Rows.twistFactor j ϑ`（c′_ϑ） | `OneLift/ComparisonOperator/GluingMaps.lean:308` | `c′_ϑ · Ξ_{ϑ,i} = c″ · 𝖥_i` を満たす数。`choose` で取る | 依る | \|c′_ϑ\|² = C / Γ_j(ϑ)。`Γ_j(ϑ)/Γ_j(1) = \|c′_1\|²/\|c′_ϑ\|²`（`LiftVolumeHeight:218`） |
| `firstFactorScale j`（c″） | 同 `:239` | `= leftSideSeriesScale j` | 依らない | 下の行 |
| `leftSideSeriesScale j` | `OneLift/ComparisonOperator/FirstFactors.lean:664` | n_Aut² · c₂ · H · c₀ · conj c₁ · 位相（c₀、c₁、c₂ は三つの核の `modKernelScale`、H は ζ の分母） | 依らない | `chosenGroupOrder`、`modKernelScale`、`stackedMinorDenominator`、`leftSidePhase` |
| `glueFactor j i`（c°_i） | `GluingMaps.lean:994` | M^(l₁) · weilScalar(格子 i) · #congruenceGroup · c″ | 依らない（ϑ = 1 で定義） | `firstFactorScale`、`denominatorExponent`、格子 |
| `periodLift j`（Θ°） | 同 `:1028` | c′_1 · glue_1* ∘ Θ_{j,1} | 依らない | `c′_ϑ glue_ϑ* Θ_{j,ϑ} = Θ°`（`:1043`） |
| `comparisonOp j ϑ`（U_ϑ） | `OneLift/LiftVolumeHeight.lean:211` | n_Aut · hk² · glue_ϑ glue_ϑ* | 依る | `chosenGroupOrder`、`hookNumberMinus j` |
| `chosenGroupOrder`（n_Aut） | `UpperBound/Objects/LiftChains.lean:426` | ∏_{選んだ w} #GL_{r·t}(k_w) | 依らない | 選んだ素点、r、t |
| `denomBound p`（n_ν） | `OneLift/HeckeValues/CharacterLiftNorm.lean:81` | M^(4 f z) · (M·d)^(rowLengthSum)、rowLengthSum = ∑_τ (c_τ − z) | 依らない | 組 p だけ |
| `vacuumScale P s` | `Derivatives/Vacuum/IntegralVacuum.lean:320` | 階数 1 の真空を整にし、共役を有界にする非零の数。`choose` で取る | 依らない | P と体の塔の指数 s |
| `jetScale P s` | `Derivatives/Vacuum/TightFrames.lean:130` | `periodFactor · areaScale / cmPeriod`（docstring では `periodFactor · √(2π/√d) / Ω₀`） | 依らない | P、s |
| `algPartLiftScale p rank` | `OneLift/HeckeValues/TwistedRatio.lean:187` | `vacuumScale^rank · (conj π̄_M · jetScale)^(rowLengthSum)` | 依らない | `vacuumScale`、`jetScale`、`piMBar`、p |
| `CriticalPair.trivialLift H ϑ`（φ） | `CharacterLiftNorm.lean:104` | `algPartLiftScale` と同じ式（直書き）× `(lValueData H ϑ).trivialLift` | 依る | 未正規化の持ち上げ |
| `trivialLiftNormFactor H` | `TwistedRatio.lean:76` | vol[U(n)]·vol[U(1)]/ζ_F(2z) · ∏(q_w − 1) · 鉤の数 · 次元 | 依らない | ‖未正規化の持ち上げ‖² = これ · L(z,(νϑ)⁻¹) · N(Q)^(2z−1)（`:84`） |
| `algPart H ϑ` | `CharacterLiftNorm.lean:112` | ‖φ‖² / N(Q)^(2z−1) | 依る | `= algPartMultiplier · L(z, νϑ)`（`TwistedRatio:202`） |
| `algPartMultiplier H` | `TwistedRatio.lean:191` | `‖algPartLiftScale‖² · trivialLiftNormFactor` | 依らない | 上の二つ |
| `integralAlgebraicPart H ϑ` | `CharacterLiftNorm.lean:116` | `(chosenGroupOrder · denomBound²) · algPart` | 依る | n_L = n_Aut · n_ν² |
| `integralAlgPartMultiplier H` | `TwistedRatio.lean:272` | `(chosenGroupOrder · denomBound²) · algPartMultiplier` | 依らない | 上 |
| `triangleGLCard z ϑ n` | `Determinant/AuxiliaryForms/PathData.lean:184` | #GL(GridIndex z 0 n, O_E/triangleModulus z ϑ)。法は z = false で ϖQ、z = true で ϖ^natB | z = false のときだけ | 鎖の各段の重み。`weightedChain` の因子 |
| `levelIndex ϑ z a b` | 同 `:206` | 節点の水準 `nodeLevel` の指数 | 法 ϖ^b Q を通じて | `gridModulus` |
| `liftDeterminant ϑ j`（Z_j(ϑ^j)） | `Determinant/Chain/NormOfChain.lean:77` | `(goodLift (ϑ.pow j) j).normDet²` | 依る | `= (A·c_Q)^d · det R_j`（`:126`） |
| `chainDeterminant ϑ`（Z(ϑ)） | 同 `:107` | `(Θ ϑ).normDet²` | 依る | `= (C · N(Q)^(e/2) · ∏ quotientRatio)^d · ∏_j Z_j`（`:375`） |
| `denominatorBudget` | `Determinant/Twist/FitTwists.lean:158` | `errorUnit / (m·k)`（docstring では f·a·log³b/(m·k)） | 依らない | `errorUnit`（定義は未確認） |

`equalRankThetaRatio`（`Determinant/Exchange/LargeTriple.lean:436`）は、等しい階数のテータ積分の 2 乗を `lValueProdInt 𝔠 (card m / 2)` で割ったものです。交換定理の定数の出所です。

決まり方の流れを言葉でまとめると次のとおりです。
- 鎖の側：Z(ϑ)/Z(1) は、`quotientRatio` と N(Q) の冪と、Z_j の比に分かれます。
- 一本の持ち上げの側：Z_j · det(pr U_ϑ) = C · (Γ_j(ϑ)/Γ_j(1))^d で、Γ_j の比は \|c′_1\|²/\|c′_ϑ\|² です。
- L 値の側：Γ_j の比は `ratio` の積の 2 乗と N(Q) の冪で、`ratio = algPart ϑ / algPart 1 = integralAlgebraicPart ϑ / integralAlgebraicPart 1` です。
- `vacuumScale`、`jetScale`、`denomBound`、`chosenGroupOrder` は比では消え、整性と大きさの評価にだけ効きます。

## 10：もう一本の鎖（旗 `z = true`）の使われ方

読んで確かめた範囲では、使い道は一つです。

1. `exists_isTriangle D true`（`Determinant/Chain/ChainNorms.lean:660`）を使うのは、`Determinant/AuxiliaryForms/FirstPath.lean:209` `eq_zero_of_weightedChain_triangleLift_eq_zero` だけです（証明の `:212`）。内容は、Ỹ^0_0 = Y₀ ⊕ 直線から Ỹ^m_0 への、ひねり無しで重みつきの m 本の持ち上げの鎖が、水準 𝔟 = ϖ^natB の形式の上で単射、というものです。使うのは `IsTriangle` の部分だけで、`HasSquareModuli`（L 値の比）は `z = false` でしか主張されません。
2. その単射性から、転置の鎖 Θ^♭ = `transposedChain 1 true 0` が Ỹ^m_0 の水準 𝔟 の形式を Ỹ^0_0 の水準 𝔟 の形式の上へ全射に写すことが出ます（`FirstPath.lean:235` `gridLevelForms_eq_map_transposedChain`）。
3. `Determinant/AuxiliaryForms/DeepLevelVanishing.lean` の `gridRestrictionPoint_spec` は、Ỹ^0_0 の深い水準の形式を一つの実の点で U(Y₀) に制限すると Y₀ の水準 J_M の非零の形式をすべて検出する、と述べます（冒頭の説明から）。これと合わせて、res^♭ = `flatRestriction` が Y₀ の `principalForms` の上へ全射になります（`FirstPath.lean:367` `flatRestriction_range_eq_top`）。
4. これが `Determinant/AuxiliaryForms/SpanningForms.lean:819` `exists_span_short_lifts_eq_top`（証明の `:830`）で使われます。Ỹ^m_0 は正定値で、そこの短い整な形式 φ から y = r φ を作り、Y₀ の形式の空間が「持ち上げが Q の外で整で、ひねり無しで小さい」形式で張られることを出します。これが `LongForms.lean:63` `exists_span_isAuxiliaryForm_eq_top` を経て、定理 C `integral_forms_long`（`:217`）で族を基底に補う補助の形式になります。

つまり `z = true` の鎖は、行列式の公式そのものには入りません。補助の形式を、正定値の空間 Ỹ^m_0 から Y₀ へ運ぶ道の前半として使われます。塊の長さが t − 1 で直線を足す理由は確かめていません。`gridSpace` の docstring と `GridPaths` の説明からは、Ỹ^j_j と Y^j_j の階数を 1 だけずらして対角線でシーソーにするため、と推測します。

## 11：そのほか読みにくいと感じた構造

- **節点の添字の向き**：`gridSpace o z i j` は `z = false` で Y^i_j、`z = true` で Ỹ^j_i です。三角形の位置 `(i, n)` は `gridSpace i z 0 n` で、第一引数の「ずらし o」が三角形の行 i を兼ねます（`PathData.lean:148` の docstring「the triangles are i = 0 and the grids o = 0」）。同じ関数が二つの族を兼ねています。
- **`TransfersPeriods`**（`Turns.lean:817`）：道の資料は前向きに渡し、比例は後ろ向きに戻る、という二方向の主張が一つの `∀ … ∃ … ∧ ∀ …` に入っています。`k`（1 の冪根の個数の倍率）と `c`（定数）が同じ述語に同居します。`IsProportional`（`PathData.lean:794`）は `∀ g, ∃ β` で、β が名無しです。
- **`IsPathDatum N w Ψ`** の N は「値が N 個以下の 1 の冪根の和」という個数で、`edgeMatrixCountBound ϑ ^ (2 * D.m)` が直に入ります（`GridFirstColumns.lean:724`）。
- **`Θ`**（`NormOfChain.lean:99`）は鎖 ι_ϑ の target forms への制限です。Lean では `lowerChainAtLevel`、`lowerChain`、`lowerChainUpTo`、`weightedChain … triangleLift false`、`Θ` と 5 つの形で現れ、`SpanningForms.lean:824` と `:826` は一つの主張の中で `lowerChainAtLevel ϑ y` と `lowerChain .one y` を使い分けています。
- **「Rewritten from …」で切り出された定義**（`…Factor`、`…Constant`、`…_spec`）が Chain と HeckeValues に多く、docstring が元の補題の名前を指すだけで数学の説明になっていません（`ChainNorms.lean:795`、`:799`、`NormOfChain.lean:206`、`:212`、`TwistedRatio.lean:186`、`:190`、`:271`）。

## 読んだファイルと読まなかったファイル

**冒頭の説明は 57 ファイルすべて読みました。**

**全宣言の docstring と主張を読んだもの（証明は読んでいない）**：
- `Determinant/Chain/Moduli.lean`、`NormOfChain.lean`、`ChainNorms.lean`
- `Determinant/Twist/FitTwists.lean`、`LongForms.lean`
- `Determinant/AuxiliaryForms/FirstPath.lean`
- `OneLift/LiftVolumeHeight.lean`
- `OneLift/HeckeValues/TwistedRatio.lean`、`CharacterLiftNorm.lean`

**一部の定義と主張を読んだもの**：
- `Determinant/Norms/AdjointThetaLift.lean`（宣言名の一覧、600–640、722–800、912–1040 行）
- `Determinant/AuxiliaryForms/PathData.lean`（60–215、776–803）、`Turns.lean`（605–640、805–830）、`SpanningForms.lean`（800–830 と数値の出る行）、`LastPath.lean`（690–705）
- `Determinant/Chain/TriangleNorms.lean`（140–200）
- `Determinant/Exchange/LargeTriple.lean`（425–470）、`TheoremForPartners.lean`（1050–1135）
- `OneLift/ComparisonOperator/GluingMaps.lean`（225–330、975–1060）、`ThreeExchanges.lean`（宣言名の一覧、100–200、762–775）、`FirstFactors.lean`（640–700）
- `OneLift/HeckeValues/TwistedValueHeights.lean`（後半 676 行以降の主張、1077–1135）、`AlgebraicPartSize.lean`（120–150、300–325、470–510）
- `OneLift/TestedForms.lean`（宣言名の一覧、396–452）

**冒頭の説明だけで、宣言は読まなかったもの**：
- `Determinant/AuxiliaryForms/`：`DeepLevelPoincarePeriod`、`DeepLevelVanishing`、`DiagonalTurns`、`GridFirstColumns`、`GridPaths`、`RegularParameters`（数値や旗の検索に掛かった行だけ見た）
- `Determinant/Chain/`：`SquareLaw`、`TriangleLifts`（264 行付近の検索結果だけ）
- `Determinant/Exchange/`：`ConeImage`、`EquivariantDifference`、`ExplicitMatching`、`MatchingPartners`、`NegativeIndices`、`OneSquare`、`RealVectors`、`RemovingPlanes`、`StableSpacesStandardData`、`VanishingDescends`
- `Determinant/Norms/VectorKernel`
- `OneLift/ComparisonOperator/`：`DeterminantProducts`、`ExchangeData`、`GluedForms`、`GluedLattices`、`LineCoordinates`、`OneExchange`、`ProductsSpan`、`ThetaKernelEstimates`
- `OneLift/FalseLifts/`：3 ファイルすべて
- `OneLift/HeckeValues/`：`AlgebraicPartIntegrality`、`CentralAction`、`CharacterLift`、`PeriodAtOne`

Exchange（解析の部分）、FalseLifts、ComparisonOperator の解析の評価（`ProductsSpan`、`ThetaKernelEstimates`）は、上の候補にほとんど入っていません。`b ^ 13`、`b ^ 24`、`5 * D.b`、`D.M ^ 9` などの具体的な数が多いことは検索で見えましたが、主張を一つずつは読んでいません。

**ほかのフォルダで定義を確かめるために見たもの**：`Lib/SiegelWeil/Tower/FiniteTateIntegral.lean:53–66`、`UpperBound/Objects/LiftChains.lean:422–428`、`UpperBound/Objects/AuxiliaryPair.lean:169–199`、`Derivatives/Vacuum/IntegralVacuum.lean:318–321`、`Derivatives/Vacuum/TightFrames.lean:121–130`、`Reduction/Data/LevelAndTwists.lean:363–393`、`Spanning/Multiplicities/EqualMultiplicities.lean:375–387`。

プロジェクトのファイルは書き換えていません。主張の抜き出しに使った一時ファイルは、セッションのスクラッチパッドにだけ置いています。
