# OneLift/ の徹底調査（第 2 回）：リファクタリング候補

対象は `grh-snapshot/src/New/OneLift/` のうち、前回よく読めなかった 21 ファイル（約 15,000 行）です。場所は `OneLift/` からの相対パスと元ファイルの行番号で書きます。

**読み方についての断り。** 量が多いので四つに分けて読みました。

- A 節（交換と貼り合わせ、試験形式の定義）：ExchangeData、OneExchange、ThreeExchanges、FirstFactors、GluingMaps、GluedForms、TestedForms。この報告の書き手が直接読んだ。
- B 節（評価と格子）：DeterminantProducts、LineCoordinates、ProductsSpan、ThetaKernelEstimates、GluedLattices。下請けの調査役が読んだ。
- C 節（偽の持ち上げ）：FalseLifts/ の 3 ファイル。下請けの調査役が読んだ。
- D 節（ヘッケ値）：HeckeValues/ の 6 ファイル（TwistedValueHeights は 676 行より前）。下請けの調査役が読んだ。

B・C・D 節は下請けの報告をそのまま載せています。書き手が自分で確かめたのは、A 節の内容と、B〜D 節のうち A 節と重なる所（`glueLattice` の `.choose`、`RankOneIndex` の定義、`HasLiftHeckePolynomial` と `liftHeckeRoot` の定義、`ChoiceIndex.matrix` などの場所）だけです。それ以外の B〜D 節の「確かめた」は、下請けが確かめたという意味です。

どの節も、証明の本体を省いた写し（定義は全文、定理は docstring と主張）を最初から最後まで読んでいます。証明の本体は、各候補の「確かさ」に書いた所だけ読みました。

候補の数は A 節 34、B 節 20、C 節 28、D 節 24、合わせて 106 です。候補は節ごとに重要な順に並べ、節をまたぐ順位は次の「特に重要なもの」で示します。

## 特に重要なもの（節をまたいで 12 個）

1. **A-1** ひねりの定数 c′_ϑ が三段の `∃` と `choose` で運ばれ、大きさの式 `|c′_ϑ|² = C / Γ_j(ϑ)` の C も、三回の交換それぞれの定数も名無し。0 でないことは交換からではなく、最後の単射性から逆算している。
2. **A-2** 三回の交換の三つの組 (ν, z) が `Option ℤˣ` で番号づけられ、点 `m`、`m/2`、`7(m/2) + k/2` と指数 `j + (t − 11m − 1)/2` が直書き。出どころ（どの交換の、どの階数の半分か）は private な補題三つにしか書かれていない。
3. **B-1** ProductsSpan と ThetaKernelEstimates の指数の連鎖（`5b`、`b²³`、`b¹³`、`20n_*`、`19n_*`、`6n_*`、`300n_*`）。出どころの表つき。最後の矛盾には指数 2 で足り、19 は余っている。
4. **A-3** `exp (f m b log² b)` という同じ上界が 13 か所（担当外の LiftVolumeHeight を入れると 21 か所）に直書きで、第一因子、貼り合わせの一項、分母 `M^{l₁}` の三つの別々の量を同じ予算で抑えている。
5. **C-1** 「偽の持ち上げ」の仮定の束が 7 つの主張にばらで書かれ、正式な定義 `falseLiftsAt`（e₀ の像）とは別の形（超平面和で消える）になっている。
6. **A-4** 貼り合わせの対象が ϑ に依らないのに型が ϑ に依る（`glueLattice j ϑ i`、`splittingV j ϑ`、`gluingLevel j ϑ Λ`）。格子は `.choose`、割る方向は `.some`。主張に余分なひねり `ϑ'` が出る。
7. **D-1** 共役のノルムの式で定数が三段の `∃`。半分は既に名前（`trivialLiftLogConstant`、`trivialLiftLogError`）があるのに主張は `∃` のまま。
8. **A-5** `Θ°`（`periodLift`）が「自明なひねりでの `c′_1 glue_1* Θ_{j,1}`」として定義され、中身の式（`c°_i ∫ y 𝖥_i θ°`）は補題にある。ひねりに依らないものを、ひねり 1 を選んで定義している。
9. **C-2** `2r + 2N + 3 < n` の「+3」と、`‖X‖ = (√q^r · q^{n−r−1})⁻¹`。等式で仮定しているが使うのは上からの評価だけ。
10. **D-3** 階数 2z の添字の四つの塊 `12, 4, 4, 2z − 20` が型と主張に直書きで、`z ≥ 10` が `card = 2z` の形で隠れている。
11. **A-6** 偽の持ち上げの `Z` が、定義では「持ち上げの直交補空間（または降下の核）」、すぐ下の補題と `DenominatorLe` では「持ち上げの空間」で、`Zᗮ` を渡している。`e₀` も `D.e₀` と `tupleIdem (X − 1)` の二通り。
12. **B-4 / B-3** 貼り合わせた格子の構成が最後は `∃` で、読める `∃` 版の補題三つは未使用。`HasWeightNormSqLe(If)` は一意に決まるベクトルを `∃` で包んでいる。

---

# 筋のまとめ

依頼の (a)〜(e) の順に書きます。(a)(b)(d の定義) は書き手が主張を読んでまとめました。(c)(e) と (d) の作り方は C 節・D 節の冒頭に詳しい版があり、ここには要点だけ書きます。

## (a) 貼り合わせ

**何を貼り合わせるか。** j 番目の持ち上げの行き先 V_j は階数 r + t = 6r の定符号空間（添字 `D.RowIndex ⊕ Fin D.t`）。これを基底の分割で V_j = V″ ⊕ V° に分けます（`splittingV`、GluingMaps:178）。

| 空間 | 添字 | 階数 | 値の図形 |
|---|---|---|---|
| V″ | `FirstFactorIndex j` = (W_j の r 個 ⊕ 詰め物 `PadIndex j`（j 個と 3m − j 個））⊕ W♭ の 6m + 1 個 | r + 9m + 1 | μ⁺（`colsPlus`） |
| V° | `D.SecondFactorIndex` = W_j の r 個 ⊕ `Fin (t − 9m − 1 − r)` | t − 9m − 1 | μ⁻（`colsMinus`） |

指標も分かれます：`charV = ν″ · υ^{m/2 − j}`、`ν″ = firstFactorChar ϑ j = liftChar ϑ j · υ^{j + ⌊(t+k−1)/2⌋}`（GluingMaps:382）。ひねり ϑ は ν″ の側にだけ入ります。

**選ぶもの。** 「選択」`i : ChoiceIndex j`（ExchangeData:298）は三つ組：2m+m 行の行列 Λ（ϖ² を法とする）、W♭ = E^{6m+1} の類 h♭（水準 ϖ²）、各無限素点で Δ′ 個の「6m+1 行から 2m 行を選ぶ表」。有限個です。

**決まるもの。**
- 第一因子 `φ″_{ϑ,i}(h) = conj (c″ · Υ_{ϑ,i}(h))`（`firstFactor`、GluingMaps:246）。V″ の有限点 h での値は μ⁺ の重さのベクトル。Υ（`leftSideSeries`、LineCoordinates:371）は定符号空間のテータ核三つの積と類和で、c″（`firstFactorScale` = `leftSideSeriesScale`、FirstFactors:664）は ϑ にも i にも依らない 0 でない数。
- 第一因子の性質（`IsIntegralAndSmall`、FirstFactors:517）：N(Q) を割らない素数で整、Q が空なら全ての共役の二乗ノルムが `exp (f m b log² b)` 以下。
- 格子 L_i（`glueLattice`、GluingMaps:215）とその点 𝗀。Λ から決まる（構成は B 節 0.2）。
- 水準 J_Λ（`gluingLevel`）：ϖ を法として 1、ϖ² を法として Λ を固定。

**何を作るか。** `glue j ϑ`（GluingMaps:345）は「V° 上の形式の組」`FormTuples j`（選択 i と、V° の類 c ごとに μ⁻ の重さのベクトル一つ）から V_j 上の形式への線形写像：

  glue_ϑ(ζ) = M^{l₁} · Σ_{(i,c)} Σ_{h : V″ の類（水準 J_Λ）} （類 (h, h°_c)·𝗀_i に台を持ち、値が φ″_{ϑ,i}(h) と ζ(i,c) の積（`cartanProduct`）である形式）

`l₁ = denominatorExponent`（GluedForms:454）は格子の取り替えで出る分母を払う指数です。

**`c′_ϑ glue_ϑ* Θ_{j,ϑ} = Θ°` の出方**（GluingMaps:1043。補題の主張を順に読んだもの）。

1. 持ち上げと降下は随伴：`⟨ζ, glue_ϑ* Θ_ϑ y⟩ = ∫ y(g) · conj (降下(glue_ϑ ζ)(g)) dg`（:455）。
2. 貼り合わせた格子の上の積の形式の降下は、V″ 側の核と V° 側の核の積に分かれる（GluedForms:397 `normalizedDescent_stdClassSum_productForm`）。理由は二つ：持ち上げのデータ「x ≡ (1;0) mod ϖ」が、合同群 J̄¹ の平行移動の和として積のデータに分かれること（`IsGlued.indicator_eq_sum`）と、積のベクトルの Fock 多項式が二つの多項式の積であること（`fockPoly_cartanProduct`、GluedForms:125）。結果：`conj 降下(glue_ϑ ζ)(g) = Σ_i Σ_{u ∈ J̄¹} M^{l₁} c_𝗀 · Ξ_{ϑ,i}(g u) · ⟨ζ_i, θ°(g u, ·)⟩`（:413）。ここで `Ξ_{ϑ,i} = firstFactorPairing`（V″ 側のテータ級数、φ″ を係数とする）。
3. 良い形式 y は J(ϖ) で不変なので、u の和は `#J̄¹` 倍になる（:494）。
4. `Ξ_{ϑ,i} = c″ ·`（三回目の交換の左辺）（:260）。三回目の交換（下の (b)）から `c′_ϑ Ξ_{ϑ,i} = c″ 𝖥_i`、右辺はひねりに依らない（:312）。
5. 合わせて `c′_ϑ ⟨ζ, glue_ϑ* Θ_ϑ y⟩ = Σ_i c°_i ∫ y(g) 𝖥_i(g) ⟨ζ_i, θ°(g, ·)⟩ dg`（:1007）、`c°_i = M^{l₁} c_𝗀 #J̄¹ c″`（`glueFactor`）。右辺に ϑ は無い。これを `⟨ζ, Θ° y⟩` と呼ぶ（`periodLift`、`inner_periodLift`）。
6. Θ° は単射（:1063）。「𝖥_i と θ° の積が良い形式の空間を張る」（ProductsSpan、B 節 0.6）から。そこから `c′_ϑ ≠ 0`（:1079）。
7. `glue_ϑ(Θ° y)` は偽の持ち上げに直交（:1051）。偽の持ち上げ Ξ については `glue_ϑ* Ξ` の各成分と θ° の対が 0（:949、C 節の「周期が消える」）で、5 の式から `⟨glue_ϑ* Ξ, Θ° y⟩ = 0`。
8. 大きさと整性：glue_ϑ は N(Q) の外で整性を保ち（:547）、ϑ = 1 では `‖glue_1 ζ‖²_σ ≤ exp (2 f m b log² b) ‖ζ‖²_σ`（:750）。

## (b) 三回の交換

**交換の等式**（Lib 側の `exists_mul_stdClassSum_eq_integral_modKernel`。OneExchange.lean はそれを仮定 `h_exchange` として受ける）：組になったデータ Φ、Ψ について、定数 × 「定符号空間 E^n の類の上の核の和」＝「[U(V′)] 上の核の積分」。OneExchange:272 は、W = E^b ⊕ W′ で Ψ′ が不変なら、ひねりが (V′, E^b) という等階数の核に閉じこめられることを言います。

| 回 | 場所 | 何を何に替えるか | 組 (ν, z) | 添字 |
|---|---|---|---|---|
| 一回目 | ThreeExchanges:220 | (I_m, I_m)、m = 2e。ひねった行列式の核 `θ_{α,α}[χ∘det, ∏det^k]` の類和は g に依らない定数で、γ 倍すると 1。`‖γ‖² = C / L(α⁻¹υ^e; e)` | `ν_− = υ^{−m/2} χ^{−j}`、`z_− = m/2` | `some (−1)` |
| （共役） | :268 | (I_m, I_m) から (I_m⁻, I_m) へ。絶対値 1 の数 `stdClassSumNegPhase` と `χ(η)^m` が出る | — | — |
| 二回目 | :296 | S（符号 (2m, m)）と E^{3m}。ひねった正方の核を係数 𝖺χ′（`carrierCoeff`）で類和すると、担い手 φ° の 1/γ 倍。`‖γ‖² = C / (L(c⁻¹υ^m; m) · L(cυ^{m/2}; m/2))` | `ν_+ = υ^{−m} χ^{j}`、`z_+ = m` | `some 1` |
| 三回目 | :762 | W = E^{3m} ⊕ W′ と V″ と S。V″ の類と E^{3m} の類の二重の類和（左辺）に c_ϑ を掛けると 𝖥_i。`‖c_ϑ‖² = C / Γ_j(ϑ)` | `ν_j = μ_j⁰ υ^n`、`n = j + (t − 11m − 1)/2`、`z_* = 7(m/2) + k/2` | `none` |

**三つの組がどこから来るか。** 交換のたびに `lValueProd (指標, z)` が一つ出ます。その指標を「組の指標 × ϑ^{±1} の逆」の形に書き直すのが、ThreeExchanges:542、:553、:561 の private な補題三つです（χ′ = χ^j ϑ = `twistedChiMPow`）：

- `(carrierChar j)⁻¹ / χ′ · υ^{3m + z_*} = (ν_j ϑ)⁻¹`
- `χ′⁻¹ υ^m = (ν_+ ϑ)⁻¹`
- `χ′ υ^{m/2} = (ν_− ϑ⁻¹)⁻¹`

点 z は等階数の対の階数の半分です：一回目は m/2、二回目は m。三回目の `z_* = 7(m/2) + k/2` は、書き手の計算では (rk W′ − rk S)/2 = (r + 9m + 1 − 3m)/2 = (k + 7m)/2 に当たります（r = k + m − 1 を使う。Lean の中にこの式は無い）。`Γ_j(ϑ) = heckeValueProd j ϑ`（:185）は三つの `lValueProd` の積で、素点の集合は「選んだ素点 ∪ ϑ.Q」。

**担い手（carrier）。** `φ° = carrierForm E m`（ExchangeData:124）は、定数関数 1 を負定符号の U(0, m) から U(S)（S は符号 (2m, m)）へテータで持ち上げたもの。多項式は `∏_τ det(y⁻_τ)^{2m}`。ひねりを含まない。性質：0 でない（:484、全ての m）、全ての水準で急減少、正則（重さ `0 ⊕ 3m`、:388、m が偶数で、重さ 0 の tame な指標が一つあるとき）。二回の交換で「ひねった核の類和」がこの一つの形式の定数倍になるので、ひねりは数 γ にだけ残ります。`𝖥_i = choiceFn j i`（ExchangeData:311）は φ° と、(S, W′) の核（データは加法指標 `traceChar Λ`、多項式は P·P♭）の積の [U(S)] 上の積分で、U(W_j) 上の関数。ひねりを含まない。

**左辺がテータ級数であること。** 三回目の左辺は、水準を行の固定群に下げるとデータが積になり（OneExchange:503 `stdClassSum_rowStabilizer_eq`、ThreeExchanges:900）、E^{3m} の類和を先に取ると (W_j, V″) の核一つになります（:837）。その多項式の係数ベクトルが Υ（`leftSideSeries`）で、P_V を W_j の正の変数 X と残りの変数 z に分けた座標 ζ（FirstFactors:72）から来ます。

## (c) 偽の持ち上げ（詳しくは C 節 1）

- `falseLiftsAt hw hS e₀ Z`（TestedForms:400）＝（e₀ の像）⊓ `ker H_w(X_*)` ⊓ Z。`X_* = liftHeckeRoot w = (ν q^{t−1})⁻¹`（UpperBound/Objects/AuxiliaryPair.lean:413）。
- `IsOrthogonalToFalseLifts e₀ Z y`（:407）＝ 水準の外の全ての分裂素点 w で、y がそれに直交。
- `HasLiftHeckePolynomial y z`（AuxiliaryPair.lean:419）：y のヘッケ多項式が `∏_{l<n−r}(1 − q^l ν T) · H_{z(w)}(…)`。第一因子が T = X_* を根に持つので、本当の持ち上げは `H_w(X_*)` で消える（CharacterLift:540）。
- なぜ除くか：持ち上げの空間 Z は「e₀ の像にあり `H_w(X_*)` で消える」。同じ二つをみたすのに Z に直交する形式が偽の持ち上げで、ヘッケ多項式と e₀ だけでは区別できない。偽の持ち上げに直交する y は `Z ⊔ ker e₀ ⊔ range H_w(X_*)` に入り（:608）、Z への射影はどの σ でもノルムを増やさない（:633）。
- 降下の塔：底（ブロックのデータ一つでの降下が 0 なら、水準の外で真空な全てのデータで 0）→ 双曲平面を一枚足すごとに、零項は下の段、残りは有界、ヘッケの方程式を受け継ぎ、根が小さすぎるので 0 → I_n = I_N ⊕ I_l の I_l 上の周期（共役テータ核との類和）が 0。条件は `2r + 2·card N + 3 < n`。

## (d) 試験形式

**定義**（TestedForms:419）：`IsTestForm l Ξ` ＝ 「l の上の全ての埋め込みで Ξ の値が整」かつ「`e₀ = tupleIdem (X − 1)`、`Z = ker normalizedDescent` についての偽の持ち上げに直交」。構造は連言一つで、作り方は入っていません。TestedForms.lean には試験形式の構成は無く、点形式（`classForm`、`pointForm`）、ヘッケ多項式の随伴、偽の持ち上げの定義、射影の評価があります。

**作り方**は HeckeValues/TwistedValueHeights.lean（D 節 1.7、D-3）。階数 2z の添字 `RankOneIndex z = (Fin 12 ⊕ Fin 4 ⊕ Fin 4) ⊕ Fin (2z − 20)`（Determinant/Twist/FitTwists.lean:105）を四つの塊に分けます。ソースの注釈（TwistedValueHeights:756）は「12（微分）、4（ひねり）、4、残り」。

- 12 の塊：jet（微分）を取る所。12 変数の単項式 α（各 τ で次数の和が `rowLength τ`）を選び、核 `modKernel (I_1, I_12)[χ, 1_{x₀}, α]` が残る（:602 `monomialKernelTestForm_spec` の右辺）。依頼の ④（12 変数のテイラー係数）はここに入ります。なぜ 12 かは担当範囲では読めませんでした。
- 後ろの三つの塊（4、4、2z − 20）：それぞれ行が空の対 q（`HasEmptyRow`）の持ち上げで類和を取る（`trivialLiftClassSum`）。一回ごとに `integralAlgebraicPart`（L 値の代数的部分）が一つ、`N · vacuumScale^{塊の大きさ}` が一つ出る。
- 分ける理由（主張から読めること）：ブロック対角の点での点形式と核の内積が、四つの核の積に分かれる（:353、シーソー）。それで「試験形式と持ち上げの内積 ＝ 12 変数の核の値 × 三つの L 値の代数的部分」という式になる。

## (e) 組の持ち上げ、整性、大きさ（詳しくは D 節 1）

- CharacterLift：`LValueData`（素点、行の長さ、U(1) の指標）から、核の jet を値とする形式 `kernelForm`、その類和 `trivialLift`（指標は Weil 作用の側に入れ、定数 1 を持ち上げたもの）。降下との随伴、ガロア共役（`map_trivialLift`）。ノルム公式 `‖φ‖² = C · … · L(k, ν⁻¹) · N(Q)^{n−1}` は担当外の CharacterLiftNorm にある。
- AlgebraicPartIntegrality：`algPart = ‖φ‖² / N(Q)^{n−1}`、`integralAlgebraicPart = chosenGroupOrder · denomBound² · algPart`。N(Q) の外で整。ϑ′ ↦ その値は、U(1)(𝔸) の群環の一つの元（係数は Q の外で整）での評価。
- AlgebraicPartSize：行が空の対では `‖σ(integralAlgebraicPart)‖ ≤ exp (x³⁴)`。一般には `log ‖σ‖φ‖²‖ = c + r + Σ_τ jetSize(c_τ − z)`、`jetSize j = log j! + j log (M/Ω)`。jet の大きさは等式の右辺にちょうど現れ（依頼の ② との関係）、誤差 r は `−4f ≤ r`（行が空なら `≤ 4f`）。
- CentralAction：中心の平均で「降下の核の中の偽の持ち上げに直交」を「直線 ℂφ の直交補空間の中の偽の持ち上げに直交」に移す。代償は類数の ℓ 部分。

---

# A 節：交換と貼り合わせ、試験形式の定義（書き手が直接読んだ）

対象：ComparisonOperator/ の ExchangeData、OneExchange、ThreeExchanges、FirstFactors、GluingMaps、GluedForms と、TestedForms.lean。

### A-1 〔F2・F7・F8〕ひねりの定数 c′_ϑ が三段の `∃` と `choose`。交換の定数は全部名無し

- 場所：
  - ComparisonOperator/ThreeExchanges.lean:220 `exists_mul_stdClassSum_modKernelStdSpace_eq_one`（`∃ C : ℝ, ∀ {𝔪 α χ}, IsTameFor … → ∃ γ : ℂ, ‖γ‖ ^ 2 = C / lValueProd … ∧ ∀ g, γ * stdClassSum … = 1`）
  - :296 `exists_mul_stdClassSum_eq_carrierForm`（同じ形、`C / (lValueProd … m * lValueProd … (m / 2))`）
  - :762 `exists_mul_thirdExchangeLeftSide_eq_choiceFn`（`∃ (C : ℂ) (c : D.Twist → ℂ), ∀ ϑ, ‖c ϑ‖ ^ 2 = C / heckeValueProd j ϑ ∧ …`）
  - ComparisonOperator/GluingMaps.lean:294 `exists_mul_firstFactorPairing_eq`（もう一度 `∃ (C : ℂ) (c : D.Twist → ℂ)`）
  - :308 `def twistFactor : D.Twist → ℂ := (exists_mul_firstFactorPairing_eq j).choose_spec.choose`
  - :1079 `twistFactor_ne_zero`、:1087 `norm_twistFactor_sq_eq`
  - :1004 `exists_choiceFn_eq_mul_kernelClassSum`（`∃ c : ℂ, choiceFn j i = fun g ↦ c * kernelClassSum …`）
- 何が起きているか：
  - 一回目の γ は「類和（g に依らない定数）の逆数」、二回目の γ は「φ° ÷ 類和」で、どちらも一つに決まる数なのに `∃ γ`。C は ℝ。
  - 三回目は C が ℂ になり（`heckeValueProd` が実数の積を ℂ に入れたものだから）、docstring（GluingMaps:291）は「a constant `C`, possibly `0`」と書く。つまり交換の主張だけでは c_ϑ ≠ 0 が分からない。
  - `twistFactor` は二段目の `choose`。0 でないことは、Θ° の単射性（ProductsSpan の「積が張る」）と「0 でない良い形式がある」から逆に出す（:1079）。
  - `norm_twistFactor_sq_eq` は C を消して `(‖c′_ϑ‖ : ℂ)^2 = (‖c′_1‖ : ℂ)^2 * Γ_j(1) / Γ_j(ϑ)` と述べる（docstring「Rewritten to determine the constant from its value at `1`」）。実数の等式を ℂ にキャストして書いている。
  - :1004 の c は 1/c′_1（× c″ の調整）のはずだが、また `∃ c`。
- どう直せそうか：
  - 一回目：`equalRankClassSum 𝔪 α χ k : ℂ`（類和そのもの）を定義し、「g に依らない」「`‖·‖² = L(α⁻¹υ^e; e) / C_1`」の二つの主張に。C_1 は `equalRankConstant E m k` と名付ける（m と k だけの関数だと主張から読める）。
  - 二回目・三回目も同じく、定数を「左辺 ÷ 右辺」として定義し（右辺が 0 でないことは `carrierForm_ne_zero` がある）、大きさを別の主張に。
  - `twistFactor` は `choose` をやめ、三つの定数の積として定義する。そうすると `‖c′_ϑ‖² · Γ_j(ϑ)` が ϑ に依らないことが「三つの C の積」として読める。
- 確かさ：主張と定義はコードを読んで確かめた。「γ は類和の逆数」は等式 (b) の形からの判断。:1004 の c が何かは証明を読んでいない。

### A-2 〔F3・F1〕三つの組が `Option ℤˣ` で番号づけられ、点と指数が直書き

- 場所：ComparisonOperator/ThreeExchanges.lean:91 `signPoint`、:95 `mainPairPoint`、:146 `exchangePair`、:185 `heckeValueProd`、:127、:542–563（private な補題三つ）。使う側は HeckeValues/TwistedValueHeights.lean（`Option ℤˣ` が 10 行）。
- 何が起きているか：
  ```lean
  def signPoint (s : ℤˣ) : ℕ := if s = 1 then D.m else D.m / 2
  def mainPairPoint : ℕ := 7 * (D.m / 2) + D.k / 2
  noncomputable def exchangePair : Option ℤˣ → D.CriticalPair
    | none => let n : ℕ := j + (D.t - 11 * D.m - 1) / 2 …
    | some s => { character := (upsilonU1 ^ D.signPoint s)⁻¹ * D.chiM ^ ((s : ℤ) * j) … }
  … ϑ.toAutChar ^ ((i.getD 1 : ℤˣ) : ℤ)
  ```
  - `none` が三回目、`some (−1)` が一回目、`some 1` が二回目。符号 s は「ϑ が ϑ^s で入る」「χ^{s j}」「点が m か m/2」の三つを同時に決める。`none` のときの ϑ の指数は `getD 1` で 1。
  - `7 * (m / 2) + k / 2`、`j + (t − 11m − 1)/2`、`m`、`m / 2` がどの空間の階数から来るかは定義にも docstring にも無い。筋のまとめ (b) の対応（等階数の対の階数の半分）は、交換の主張と private な補題を見比べた書き手の読み。
  - 指数 n は、書き手の計算では `firstFactorCharExp j − 2m − z_*` に当たる（`carrierChar` の定義と :542 の補題から。切り捨ての偶奇は確かめていない）。定義は `firstFactorCharExp` を使わずに式を書き直している。
- どう直せそうか：`inductive Exchange | first | second | third` にし、`Exchange.point`、`Exchange.twistSign` を関数にする。点は「対の階数の半分」として、階数（`D.m`、`2 * D.m`、`card (FirstFactorIndex j) − 3 * D.m`）から定義する。private な補題三つは「i 回目の交換で出る指標は `(ν_i ϑ^{s_i})⁻¹`」という名前の付いた補題にして、`exchangePair` の docstring から引く。
- 確かさ：定義と補題の主張はコードを読んで確かめた。階数との対応は書き手の計算。

### A-3 〔F1〕`exp (f m b log² b)` が同じ式のまま 13 か所。別々の三つの量の予算になっている

- 場所：`D.f * D.m * D.b * D.logB ^ 2` は ComparisonOperator/FirstFactors.lean に 4 行（:171、:500、:524 と docstring）、ComparisonOperator/GluingMaps.lean に 9 行（:334、:648、:712、:752 ほか）。担当外の LiftVolumeHeight.lean に 8 行（grep で数えた）。
- 何が起きているか：
  - 第一因子の値：`weylNormSq (φ ∘ y) ≤ exp (f m b log² b)`（`IsIntegralAndSmall.weylNormSq_le`）。
  - 分母と類の数：`(M ^ l₁)² · exp b · (#(選択×類) · exp b · G)² ≤ exp (f m b log² b)`（GluingMaps:646）。
  - 貼り合わせの一項：`≤ G² · exp (f m b log² b) · ‖ζ‖²_σ`（:707）。
  - 合わせて `‖glue_1 ζ‖²_σ ≤ exp (2 · f m b log² b) ‖ζ‖²_σ`（:750）。2 は上の二つの積。
  - 予算の中身は FirstFactors:161 `firstFactorSize_sq_le_exp` の左辺に全部書いてある：`‖φ(G²)‖² · (h_{3m} · (h_m · (e^{x₁} · e^{x₁} · (e^{x₁} · #GL_{3m}(O/ϖ²) · √(H² (M⁹)^{(12m+1)q})))))²`。同じ式が :494–496 の仮定 `hF` にもう一度書かれる。`q = #Φ · (natB + offWeight + gap + m · gap)`、`n ≤ (10m + 1) q`、`H ≤ (n^n)³` という仮定の束も二度（:162–164、:488–490）。
- 数の出どころ（読めたもの）：`e^{x₁}` 三つは三つの定符号の核の大きさ（`modKernelScale_spec` の評価。x₁ は UpperBound の第二の切れ目）、`M⁹`・`12m + 1`・`10m + 1`・`(n^n)³` は B-2 の表、`G = chosenGroupOrder` は類和の安定化群の位数を払う数。`exp b` は類の数の上界（:624）。
- どう直せそうか：`D.gluingBudget : ℝ := D.f * D.m * D.b * D.logB ^ 2`（仮名）を定義する。`firstFactorSize_sq_le_exp` の左辺の各因子に名前を付け（核の大きさ、類の数、座標の大きさ）、「因子の積 ≤ exp 予算」という補題一つにする。`normSqAt_glue_le` は「第一因子の上界 A、分母と類の数の上界 B なら `≤ A · B · ‖ζ‖²`」の形にして、A = B = exp 予算の代入は最後に。
- 確かさ：コードを読んで確かめた（証明は読んでいない。2 が積から来ることは主張の形から）。

### A-4 〔F4・F7・F6〕貼り合わせの対象が ϑ に依らないのに、型が ϑ に依る

- 場所：ComparisonOperator/GluingMaps.lean:178 `splittingV j ϑ`、:194 `gluingLevel j ϑ Λ`、:215 `glueLattice j ϑ i`、:222 `isGlued_splittingV_of_isGlued`、:413 `conj_normalizedDescent_glue`、:494、:994 `glueFactor`。
- 何が起きているか：
  ```lean
  def glueLattice (i : ChoiceIndex j) : DividedLattice (D.descentPair ϑ j) :=
    { ((splittingV j 1).exists_isGlued i.1).choose with }
  ```
  - 格子は自明なひねりで `choose` し、構造体の詰め替え `{ … with }` で ϑ の型に移す。docstring は「chosen once, for the trivial twist, and read as a lattice for the twist ϑ」。
  - `splittingV` の docstring は「The splitting and both embeddings … do not depend on the twist」。割る方向 `dividedEmb` は `(nonempty_carrierIndex_embedding_firstFactorIndex j).some`（任意の埋め込み）。
  - `conj_normalizedDescent_glue (ϑ' : D.Twist) …` は、主張に関係のない第二のひねり ϑ′ を取り、右辺の `splittingV j ϑ'`、`glueLattice j ϑ' i` に使う。「どのひねりで書いても同じ」を主張の量化で表している。次の :494 は ϑ′ = 1 を入れた形、`glueFactor` も `splittingV j 1`、`glueLattice j 1 i`。
  - Λ の型も `(D.descentPair ϑ j).chosenModulusSq.ResidueRing`（GluingMaps）と `(D.untwistedModulus 2).ResidueRing`（ExchangeData、ThreeExchanges）の二通り（B-9 の 3）。
- どう直せそうか：素点の族のうち「選んだ素点」だけに依る型（ひねりの素点 Q を含まない `ChosenPlaces` のようなもの）の上で `DividedSplitting`、`DividedLattice`、`IsGlued` を定義する。そうすれば `glueLattice j i`、`splittingV j` と書け、ϑ′ は消える。`dividedEmb` は B-11 の指摘（像の濃度しか使われていないらしい）が正しければ、埋め込みではなく濃度の条件にできる。
- 確かさ：コードを読んで確かめた。`DividedLattice` を Q 抜きの型に移せるかは、定義（GluedLattices:304）の中で Q を使っているかどうかに依り、確かめていない。

### A-5 〔F7〕`periodLift`（Θ°）の定義が「ひねり 1 での左辺」

- 場所：ComparisonOperator/GluingMaps.lean:1028 `periodLift`、:1033 `inner_periodLift`、:1007 `twistFactor_mul_inner_adjoint_glue`、:1043 `twistFactor_smul_adjoint_glue_comp`。
- 何が起きているか：
  ```lean
  def periodLift : D.goodForms (D.spaceW j) →ₗ[ℂ] FormTuples j :=
    twistFactor j 1 • (glue j 1).adjoint ∘ₗ D.goodLift (1 : D.Twist) j
  ```
  docstring は「copy `i` is `c°_i ∫ y (g) 𝖥_i (g) θ° (g, ·) dg` … It is defined as `c′_1 glue_1* Θ_{j,1}`」。数学の中身（ひねりを含まない式）は `inner_periodLift` の右辺にあり、定義は「ひねりを 1 にした左辺」。主定理 :1043 は「左辺(ϑ) = 左辺(1)」を言うことになる。:1007 と :1033 は右辺が一字一句同じ。
- どう直せそうか：`thetaKernelPairing` の随伴を使って、Θ° を右辺の式で定義する（`Θ° y = (i ↦ c°_i · (g ↦ y g · 𝖥_i g) を θ° で V° に持ち上げたもの)`）。そうすると主定理は「どの ϑ でも `c′_ϑ glue_ϑ* Θ_ϑ` はこの twist-free の写像に等しい」と読める。
- 確かさ：コードを読んで確かめた。右辺の式で線形写像として定義できるか（`thetaKernelPairing` の随伴が用意されているか）は見ていない。

### A-6 〔F6〕偽の持ち上げの `Z` の向きと `e₀` が場所ごとに違う

- 場所：TestedForms.lean:16（冒頭）、:400 `falseLiftsAt`、:407 `IsOrthogonalToFalseLifts`、:419 `IsTestForm`、:440 `Selmer.DenominatorLe`、:608、:633；ComparisonOperator/GluingMaps.lean:863、:1052。
- 何が起きているか：
  - `falseLiftsAt hw hS e₀ Z = range e₀ ⊓ ker H_w ⊓ Z`。docstring：「In use `Z` is the orthogonal complement of a space of lifts, or the kernel of the descent」。ここでは Z は「持ち上げでない側」。
  - 冒頭（:15–17）：「Let `Z` (in use, the space of lifts) lie in the image of … `e₀` and be killed by `H_w(X_*)`」。`DenominatorLe … Z β`、:608、:633 では Z は「持ち上げの空間」で、`O.IsOrthogonalToFalseLifts e₀ Zᗮ y` と補空間を渡す。
  - 使う側の三通り：`IsTestForm` は `Z := O.normalizedDescent.ker`、GluingMaps は `Z := (D.goodLift ϑ j).rangeᗮ`、CentralAction は直線の直交補空間（D 節 1.3）。「降下の核 ＝ 持ち上げの像の直交補空間」（随伴）と読めるが、GluingMaps:824 `normalizedDescent_eq_zero_of_mem_orthogonal` は e₀ の像にあることも仮定していて、二つが一致するとは述べていない。
  - e₀：`IsTestForm` は `tupleIdem r fun _ ↦ Polynomial.X - 1` を定義に直書き。GluingMaps は `D.e₀`（`goodTupleFamilies` にわたる `tupleIdem` の和、UpperBound/Objects/LabelsAndIndexTypes.lean:369）。階数 1 のときに両者がどう関係するかは担当範囲では読めない。
- どう直せそうか：引数を「持ち上げの空間 L」に統一し、`falseLifts e₀ L w := range e₀ ⊓ ker H_w(X_*) ⊓ Lᗮ` とする。降下の核を使う所は「`ker descent = (range lift)ᗮ`」を補題として明示する。`IsTestForm` の e₀ は引数にするか、名前（`rankOneIdem`）を付ける。
- 確かさ：コードを読んで確かめた（定義と主張）。二つの Z が実際に同じ空間になるかは確かめていない。

### A-7 〔F4〕`IsIntegralAndSmall`：結論二つを束ねた述語。「自明なひねり」が `ϑ.Q = ∅`

- 場所：ComparisonOperator/FirstFactors.lean:517。使う側 GluingMaps.lean:318、:324、:332。
- 何が起きているか：フィールド 2、どちらも結論。
  ```lean
  weylGauge_le_one (p : ℕ) [Fact p.Prime] [PadicPlace p] (hp : p.Coprime ϑ.normQ) : weylGauge … h y ≤ 1
  weylNormSq_le (hQ : ϑ.Q = ∅) (φ : ℂ ≃+* ℂ) : weylNormSq (φ ∘ y) ≤ Real.exp (D.f * D.m * D.b * D.logB ^ 2)
  ```
  「N(Q) の外で整」と「Q が空なら小さい」は別の事実で、使う側はすぐ二つの補題（:324、:332）に分けている。二つ目は「ひねりが自明」を `ϑ.Q = ∅` で言い、使う側は `(1 : D.Twist)` を入れる。上界の式は A-3。
- どう直せそうか：述語をやめ、`weylGauge_firstFactor_le_one` と `weylNormSq_firstFactor_le` を直接の主張にする（`leftSideSeriesScale_spec` も二つに分ける）。
- 確かさ：コードを読んで確かめた。

### A-8 〔F5〕同じ空間・同じ式が別々に書かれている

1. `enlargedSpace j`（ThreeExchanges:572）＝ `choiceFn` の中に書き下した式（ExchangeData:315–317）＝ `paddedSpace j ⊕ W♭`（B-9 の 2）。`choiceFn` は `enlargedSpace` より前のファイルにあるので名前を使えない。:738–745 `integral_carrierForm_mul_eq_card_mul_choiceFn` の左辺は `choiceFn` の定義の式をデータだけ替えて丸ごと書き直したもの。
2. `firstFactorScale j := leftSideSeriesScale j`（GluingMaps:239）。単なる別名で、docstring の最後は「Rewritten from `firstFactorScale`」（自分の名前）。
3. `stdClassSumNegPhase`（ThreeExchanges:255）と `leftSidePhase`（FirstFactors:579）：どちらも `thetaNegSourcePhase (空間) (空間)` の特殊化で、それぞれ `_spec` を持つ。
4. `exists_mul_firstFactorPairing_eq`（GluingMaps:294）は `exists_mul_thirdExchangeLeftSide_eq_choiceFn`（ThreeExchanges:762）の両辺に c″ を掛けただけ。
5. `twistedChiMod ϑ j`（ThreeExchanges:632）＝ `(D.twistModulus ϑ 2).charOfTamePart (D.liftTamePart ϑ j)`。同じ式が ExchangeData:697 `isTameFor_twistedChiMPow` の結論に生で出る。
6. 点形式まわり（TestedForms.lean）：`classForm O h`（:128）と `pointForm h hY e := classForm O (h * pointLift hY e)`（:205）。`inner_classForm`／`inner_pointForm`、`normalizedDescent_classForm`（:175）／`normalizedDescent_pointForm`（:281）／`normalizedDescent_classForm_mul`（GluedForms:247）が同じ形の三つ組。データも `residueBlockDatum`、`pointFormDatum`、GluedForms の中に三回書かれる無名の関数（:180–185、:188–193、:251–256、`if … then ∏ i, O.tamePart … det else 0`）の三通り。
7. `adjointHeckePolyOnForms`（TestedForms:535）と、`innerAt_heckePolyOnForms`（:365）の右辺に生で書いた同じ式 `O.heckePolyOnForms (star_injective.ne hw) hw_star_off (σ.symm (star (σ X)))`。後者は `hw_star_off` を別の仮定に取り、前者は `hw_off` から作る。
8. 重さの同じ量が三通り：`-(firstFactorCharExp j + -D.liftWeight j τ)`（ExchangeData:482）、`D.liftWeight j τ - firstFactorCharExp j`（:525、:537）、`firstFactorCharExp j + -D.liftWeight j τ`（符号が逆、ThreeExchanges:985）。`card_detIndex_add_firstFactorCharExp`（ExchangeData:334）によればこれは `card (DetIndex j τ)`（μ⁺ の最大の成分）で、ThreeExchanges:680 は `card (Fin D.m) - card (DetIndex j τ)` と書く。`kernelWeight` のずらしも `-(D.m / 2 - j)`（:422）と `j - D.m / 2`（:425）。
9. `firstFactorChar_mul_upsilonU1_pow`（ThreeExchanges:664、`ν″ υ^m = χ′ · carrierChar`）と `firstFactorChar_mul_upsilonU1_zpow`（GluingMaps:382、`ν″ υ^{m/2−j} = charV`）：名前は一字違いで、別の事実。
- どう直せそうか：1 は `paddedSpace`、`enlargedSpace`、`enlargedPoint` を ExchangeData に移して `choiceFn` をそれで書く。`choiceFn` を「データ Ψ を引数に取る積分」の特殊化にすれば :738 の左辺も一語になる。6 は「台が一つの類の形式とその降下」を一組にして、点形式・格子の形式はその特殊化として述べる。8 は `detCount j τ := card (DetIndex j τ)` を名前にして全部それで書く。
- 確かさ：コードを読んで確かめた（6 の無名の関数三つは目で見比べた）。

### A-9 〔F6〕同じ行列 Λ に名前が五つ。組の成分の取り方が三通り

- 場所：`i.1`（ExchangeData:299 の定義、GluingMaps:216、:230、:255、:634）、`i.matrix`（LineCoordinates:292 で定義、ThreeExchanges:659 ほか）、`b.1.1`（GluingMaps:348）、`u`（FirstFactors:362、:378、:599 と `addedDatum ϑ j u`）、`Λ`（ThreeExchanges:612、GluingMaps:195）、`s`（GluedForms 全体、`V.IsGlued s L`）。ThreeExchanges:902 では `u * w = i.matrix` と、u が「Λ を w の一次結合で書く係数」という別の意味。
- 何が起きているか：`ChoiceIndex j` は `abbrev … := Matrix … × D.RowChoice`（組）で、成分に名前を付けたのは二つ後のファイル（LineCoordinates:285–296 の `matrix`、`rowChoice`、`rows`、`classRep`）。それより前に書かれた定義（`choiceFn` は `i.1`、`i.2.1.out`、`i.2.2 w k`）と GluingMaps は射影のまま。
- どう直せそうか：`ChoiceIndex`、`RowChoice` を `structure`（`matrix`、`classOf`、`rows`）にして ExchangeData に置く。文字は Λ に統一。
- 確かさ：コードを読んで確かめた。

### A-10 〔F6〕`twistFactor` が二つの別の量

- 場所：ComparisonOperator/GluingMaps.lean:308 `New.Rows.twistFactor`（c′_ϑ、交換の定数）と、`DescentPair.twistFactor`（c_Q。Determinant/Norms/AdjointThetaLift.lean と Determinant/Chain/NormOfChain.lean に 11 行ずつ。前回の調査の候補 4）。
- 何が起きているか：前者は「ひねりが残した数」（大きさは L 値の比）、後者は `(∏ q_w)^{rt} ∏(1 − q_w^{−i})`（Q のノルムだけの式）。LiftVolumeHeight.lean は `Rows.twistFactor` と書いて区別している（:220）。同じ並びで `glueFactor`（c°_i）、`firstFactorScale`（c″）、`leftSidePhase`、`weilScalar`（c_𝗀）と、factor・scale・phase・scalar が混ざる。
- どう直せそうか：c′_ϑ は `exchangeConstant j ϑ`、c_Q は `twistNormFactor` など、別の語にする。
- 確かさ：grep で場所を確かめた。c_Q の中身は前回の報告による。

### A-11 〔F1〕添字集合の大きさと、パラメータの不等式が生の数

- 場所（ExchangeData.lean）：`CarrierIndex = Fin (2m) ⊕ Fin m`（:173）、`FlatIndex = Fin (6m + 1)`（:176）、`SecondFactorIndex = RowIndex ⊕ Fin (t − 9m − 1 − r)`（:179）、`PadIndex = Fin j ⊕ Fin (2m + (m − j))`（:220）、`firstFactorCharExp = j + (t + k − 1)/2`（:269）、`nStar = f · (2 t³)`（:372）、`300 * nStar D + D.t ≤ D.halfGap`（:379）、`6 * D.r ≤ D.n D.m`（:440）、`100 * D.m + 9 < D.k`（:444）、`2 * (…) ≤ 5 * D.b`（:459）、`|u| ≤ 5 * D.b`（:556）、`HasHolGap … (300 * nStar D)`（:605、:617）。ThreeExchanges：`D.k + 6 ≤ D.t`（:98）、`D.k + D.t + 1 ≤ D.liftWeight j v`（:112）、`liftWeight ≤ 4 * D.b`（:120）、`IsAdelicHol o (fun _ ↦ 0 ⊕ᵥ 3 * m)`（:394）、多項式の指数 `2 * m`（ExchangeData:130）。GluingMaps：`card ≤ 2 * D.n D.m`（:96、:102）、`D.r + 2 * card N + 3 < D.t`（:864）、`exp (D.x ^ 999)`（:594、:609）、`exp D.b`（:626）。水準の指数 2（`untwistedModulus 2`、`twistModulus ϑ 2`、`D.piM ^ 2`）は全ファイル。
- 数の出どころ（読めたもの）：
  - 階数の勘定：V″ = r + (j + 3m − j) + (6m + 1) = r + 9m + 1（:452）、V° = t − 9m − 1、合計 r + t。E^{3m−j} は `Fin (2m + (m − j))`（自然数の引き算を避けるため 2m を先に足している）。S の 3m は 2m + m。
  - `6m + 1`（W♭ の階数）：Δ′ 個の「2m 行の選び方」をここから取る。なぜ 6m + 1 かは主張からは読めない。
  - `5b`：重さの成分の上界（`liftWeight ≤ 4b` と階数の和）。`300 n_*`：重さのギャップ（B-1 の表）。
  - `+ 3`：偽の持ち上げの周期の条件（C-2）を r、N = V″ の階数、n = r + t に入れたもの。`2(r + 9m + 1) + r + 3 < t` が成り立つのは t = 5r と `100m + 9 < k` から（書き手の計算）。
  - `x ^ 999`：フック数と箱の数の粗い上界（`#Φ · t · t · gap` 個の箱）。
- どう直せそうか：階数に名前を付ける（`D.flatRank := 6 * D.m + 1`、`D.carrierRank := 3 * D.m`、`firstFactorRank j`）。パラメータの不等式（`300 n_* + t ≤ halfGap` など）は、何のために要るかを名前にして一か所に集める。`3 * m`（担い手の重さ）は `card D.CarrierIndex`。
- 確かさ：コードを読んで確かめた。出どころのうち「書き手の計算」と書いたものは Lean では確かめていない。

### A-12 〔F7〕担い手の性質の主張が、証明に使う指標を仮定に取る。順序 `o` は `∃`

- 場所：ComparisonOperator/ThreeExchanges.lean:388 `carrierForm_mem_rapidOfLevel_and_isAdelicHol`、:484 `carrierForm_ne_zero`。
- 何が起きているか：
  ```lean
  lemma carrierForm_mem_rapidOfLevel_and_isAdelicHol {m : ℕ} [NeZero m] (hm_even : Even m)
      {𝔪 : Modulus E} {c : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ} (h_tame : IsTameFor 𝔪 c 0 χ) :
      (∀ N, carrierForm E m ∈ rapidOfLevel … N) ∧
      ∃ o : Fin (2 * m) ⊕ Fin m → ℤ, IsPosFirstOrder (1 ⊕ᵥ -1) o ∧ IsAdelicHol o (fun _ ↦ 0 ⊕ᵥ 3 * m) (carrierForm E m)
  ```
  結論は φ° だけの性質で、𝔪、c、χ は結論に出ない。「重さ 0 の tame な指標が一つある」という仮定は、二回目の交換の等式で φ° を核の類和として書くために要る。偶数であることも同じ。「0 でない」は全ての m で成り立つと別の補題が言う。正則性の順序 o は名無しの `∃`（下流の ProductsSpan が同じ o を必要とするかは見ていない）。二つの結論が `_and_` で束ねてある。
- どう直せそうか：急減少と正則性を別の補題に。順序は `carrierOrder m` として定義（`orderW`（ExchangeData:407）と同じ流儀）。仮定は「E に tame な指標が存在する」（`Nonempty` の形）にして、どのデータにも依らないことを見せる。
- 確かさ：主張はコードを読んで確かめた。仮定の役割は docstring と冒頭の説明からの読み。

### A-13 〔F7〕交換の等式を「仮定」として受ける補題の形

- 場所：ComparisonOperator/OneExchange.lean:227 `integrable_and_mul_stdClassSum_eq_integral_mul`、:272 `mul_stdClassSum_eq_integral_mul_modKernel`。
- 何が起きているか：どちらも `{K : (Matrix … → ℂ) → Gf E n → ℂ} {c : ℂ} (h_exchange : ∀ Φ Ψ, AreMatched ⊤ (.refl _) χ⁻¹ Φ Ψ → c * stdClassSum … (K Φ) = ∫ …)` を仮定に取る。K は「データ Φ から E^n 上の関数を作るもの」という無名の関数で、実際には核 `thirdExchangeKernel`。交換の等式そのもの（Lib 側）が `∃ c` の形なので、その中身を仮定として受け直している。:272 はさらに `{coef} {F} {c₀} (hF : ∀ x, c₀ * stdClassSum … = F x)`（二回目の交換の結論）も仮定に取る。主張の docstring は 12 行。
- どう直せそうか：A-1 のように交換の定数を定義にすれば、`h_exchange` は仮定ではなく定理の引用になり、この二つは「W = E^b ⊕ W′ の場合の交換」という普通の系として述べられる。
- 確かさ：コードを読んで確かめた。Lib 側の主張の形は、ThreeExchanges:231–235 の使い方からの推測。

### A-14 〔F3〕`if`・真偽値・符号で場合を選ぶ所

- `signPoint`（`if s = 1`）、`exchangePair`（`Option ℤˣ`）、`i.getD 1`：A-2。
- `orderW`（ExchangeData:407）：`if D.signsW j c = 1 then -1 - numbering c else numbering c`。「正のベクトルを先に、逆順で」を ℤ の値で表す。`staircaseWeight` の二つの場合（:387、:396）も符号で分かれる。
- `negIndex`（:232）、`posRowIndex`（:238）：`if i < j then 詰め物 else W_j の番号 …`。どの塊に入るかを if で選ぶ。
- `rowIndexOfNumber`（:187）：`D.basisNumber.symm ⟨i ⊓ (D.r - 1), …⟩`。範囲外の番号を r − 1 に丸めて全域の関数にしている。使う所（`negIndex`、`posRowIndex`、`signOrder`）では範囲内のはず。
- `untwistedModulus c := D.twistModulus TameChar.one c false`（:161）：`false` が「Q の因子を除く」（B-17、D-15 と同じ）。
- `columnDatum`（OneExchange:97）、`productDatum`（ThreeExchanges:809）、`pointFormDatum`（TestedForms:226）：`if 条件 then 指標の値 else 0`。台の条件と値が一つの if に入る。
- `IsIntegralAndSmall.weylNormSq_le (hQ : ϑ.Q = ∅)`：A-7。
- `signedRowSubst`（OneExchange:381）：`if s j = 1 then c τ i k else d τ k i`。
- どう直せそうか：`rowIndexOfNumber` は `Fin D.r` を取る。`negIndex`・`posRowIndex` は `Fin j ⊕ Fin (m − j)` のような分割の上の関数にする。データは「台（集合）」と「台の上の値」に分けて名前を付ける。
- 確かさ：コードを読んで確かめた。「範囲内のはず」は式からの判断。

### A-15 〔F7〕`_spec` で束ねた連言と `choose`（A 節の一覧）

- `_spec`：`stdClassSumNegPhase_spec`（ThreeExchanges:268、`‖n‖ = 1 ∧ ∀ …`）、`leftSidePhase_spec`（FirstFactors:596、`‖c‖ = 1 ∧ ∀ c₀ c₁ c₂ H u i ϑ h, let Ψ … let b' … let k₀ … let k₁ … 等式`。主張だけで 26 行、`let` が五つ）、`leftSideSeriesScale_spec`（:680、`≠ 0 ∧ ∀ …, IsIntegralAndSmall`）、`integralWeylCoefficients_spec`（ExchangeData:786、(a) 多項式の式 ∧ (b) 不変性）、`invariantFormPairing_spec`（TestedForms:332）、`adjointHeckePolyOnForms_spec`（:543）。
- `_and_`：`integrable_and_mul_stdClassSum_eq_integral_mul`、`carrierForm_mem_rapidOfLevel_and_isAdelicHol`、`card_le_gap`（FirstFactors:389、五つの連言）。
- `choose`／`some`：`shortRows`（ExchangeData:201、短い基底）、`twistFactor`（A-1）、`glueLattice`・`dividedEmb`（A-4）、`pointLift`（TestedForms:190、`exists_isPointLift` から）。`i.1.out`（類の代表）も選択。
- `leftSidePhase_spec` は「スカラー c₀、c₁、c₂ と整数 H は任意」の恒等式で、実際に入れるのは `leftSideSeriesScale` の定義の三つの `modKernelScale` と `stackedMinorDenominator`。任意にしてあるのは証明の段取り。
- どう直せそうか：連言は性質ごとの補題に。`leftSidePhase_spec` は k₀、k₁ と Ψ、b′ を定義にして（Υ の三つの核それぞれの共役形）、主張を「conj Υ ＝ 位相 × 三つの核の積の二重類和」の一行にする。`pointLift` は存在だけが要る所（`IsPointLift` をみたす任意の k）では、k を引数にして述べる。
- 確かさ：コードを読んで確かめた。

### A-16 〔F8〕数の型の行き来（A 節）

- 定数：一回目・二回目の `C : ℝ`、三回目の `C : ℂ`。`heckeValueProd : ℂ` は `(lValueProd … : ℝ)` の積。`(‖twistFactor j ϑ‖ : ℂ) ^ 2`（GluingMaps:1088）。
- 指数：`firstFactorCharExp : ℕ`、`carrierChar` の指数は `(↑(D.m + firstFactorCharExp j) - j * D.gap : ℤ)`、`upsilonU1 ^ (D.m / 2 - j : ℤ)`、`D.chiM ^ ((s : ℤ) * j)` と `D.chiM ^ j.val`。`exchangePair` の `negWeight v := D.liftWeight j v - n` は ℕ の引き算で、注釈が「so the subtraction in `negWeight` is not truncated」。
- 濃度：`Fintype.card`、`Nat.card`（FirstFactors:604 `upsilonU1 ^ Nat.card (FirstFactorIndex j)`、GluingMaps:499 `Nat.card (…congruenceGroup)`）、`card (Fin D.m)`（＝ m、ThreeExchanges:680）。
- 順序：`numbering : ℕ`、`orderW : ℤ`、担い手の順序 `o : … → ℤ`。重さは ℤ、上界は `|(u c : ℝ)| ≤ 5 * D.b`。
- 大きさ：`exp D.b`、`exp (D.x ^ 999)`、`exp (f m b log² b)`（実数の exp）と、`‖(M : ℂ_[p])‖⁻¹ ^ denominatorExponent`（p 進）、`Real.exp (-(finrank ℂ Z * (card r * β))) ≤ ‖ι Λ.det‖`（`DenominatorLe`、p 進の大きさを実数の exp で測る）。
- 3m：`2 * D.m + D.m + D.mainPairPoint`（ThreeExchanges:544）、`Fin (2 * m) ⊕ Fin m`、`3 * m`（:394）。
- どう直せそうか：定数は実数にそろえ、`heckeValueProd : ℝ` にする。υ の指数は ℤ に統一。濃度は名前（A-11）にする。
- 確かさ：コードを読んで確かめた。

### A-17 〔F6〕ϑ の型が `TameChar` と `Twist` で行き来する

- 場所：ExchangeData・FirstFactors は `ϑ : D.TameChar`（`twistedChiMPow ϑ j`、`leftSideSeries ϑ j`、`IsIntegralAndSmall ϑ`）。ThreeExchanges・GluingMaps は `ϑ : D.Twist`。変換が主張に出る：`twistedChiMPow ϑ.toTameChar j`（ThreeExchanges:543）、`forgetTwist ϑ.toTameChar`（:616、:814）、`ϑ.1.normQ`（GluingMaps:325、:548）、`(1 : D.Twist)` と `TameChar.one`（ExchangeData:161、:246）、`ϑ.toAutChar`。
- 何が起きているか：ExchangeData 冒頭は「`ϑ` denotes a tame character; it is a twist only where this is said」と断っている。`heckeValueProd` と交換の定理は Twist（Q の全部で非自明）が要り、第一因子の整性は TameChar で述べる。自明な指標は Twist でもあり（`1 : D.Twist`）、「ひねりなし」は `TameChar.one`、`1`、`ϑ.Q = ∅` の三通り。
- どう直せそうか：どちらで述べるかをファイルごとではなく対象ごとに決め（Q だけに依るものは Q の型、D-6 と同じ）、変換は一つの記法に。
- 確かさ：コードを読んで確かめた。

### A-18 〔F6〕文字の使い回し（A 節の一覧）

- `m`：`D.m`／一回目・二回目の交換の階数（`{m : ℕ} [NeZero m] (hm_even : Even m)`、ThreeExchanges:220。使うときは `D.m`）／GluedForms の V° の添字の型／OneExchange:185 の行の添字の型。
- `c`：水準の指数（`twistModulus ϑ c`）／重さ 0 の指標（ThreeExchanges:261、:296）／交換の定数 `c ϑ`、`c`、`c₀`／類（`c : D.SecondFactorClasses`）／基底ベクトル（ExchangeData:407 `orderW (c : D.RowIndex)`）／符号（`letterPoly … (c : ℤˣ)`、GluedForms:107）。
- `γ`：交換の定数（ThreeExchanges）／重さ（ExchangeData:677、OneExchange:396）／`staircaseWeight` のずらし／格子の行列（GluedForms、GluingMaps では 𝗀）／有理点（FirstFactors:205 `γ'`、`Γ`）。
- `w`：有限素点／行の行列（`rowStabilizer φ w e`、ThreeExchanges:838）／U(E^{3m}) の点（FirstFactors:326、:458）／重さ（docstring「`w j v = D.liftWeight j v`」、ThreeExchanges:109）。
- `b`：`D.b`／OneExchange の添字の型（`E^b`）／指標（`b b' : AutChar E`、GluedForms:329）。
- `n`：階数／添字の型／ThreeExchanges:148 の指数／:269 の絶対値 1 の数。
- `χ`：`D.chiM`（docstring の χ）／法 𝔪 の指標／χ′ は `twistedChiMPow`（指標）と `twistedChiMod`（剰余環の指標、ThreeExchanges:895 の docstring）の両方。
- `Ψ`、`Φ`：データ（OneExchange の組になった Φ、Ψ）／`D.Φ`（無限素点）／`Φ τ`（埋め込み）。
- `K`：`h_exchange` の無名の関数（A-13）／水準／可逆行列。`H`：分母の整数（FirstFactors）／行の固定群。`P`：`Parameters`／多項式。
- `e₀`：`D.e₀`／`tupleIdem`（A-6）。`e`：埋め込み `r ↪ N`／一回目の交換の `m = 2e`／重さ。
- V″ と W′：どちらも `FirstFactorIndex j` を添字にする（ExchangeData:24 の表）。定符号の V″ と、符号つきの W′（`enlargedSpace`）。`CarrierIndex` は S（符号 (2m, m)）と定符号の E^{3m} の両方（B-15）。
- `h`、`h'`、`h♭`、`h°`、`h₁`：点。OneExchange では `h'` が U(E^b)、ThreeExchanges では `h'` が U(E^{3m})、`h` が U(V″)、GluedForms では `h` が V″、`h'` が V°。
- 確かさ：コードを読んで確かめた。

### A-19 〔F6〕名前が中身を表さない（A 節）

- `choiceFn`（𝖥_i）、`ChoiceIndex`、`RowChoice`：「選択」としか言わない。𝖥_i は「担い手と核の積の周期」。
- `thirdExchangeLeftSide`、`leftSideSeries`（Υ）、`leftSideSeriesScale`、`leftSidePhase`：「左辺」。何の左辺かは ThreeExchanges を読まないと分からない。
- `FlatIndex`（W♭）：flat は ♭ の読み。D 節では flat が「行が空の対」（`HasEmptyRow`）の意味で使われる。
- `firstFactor`／`SecondFactorIndex`：V_j = V″ ⊕ V° の第一・第二の因子。「First」は「一回目の交換」と紛れる（ファイル名 FirstFactors は三回目の交換の左辺の話）。
- `carrierCoeff m c h`：docstring は「𝖺(h) c(det h)」。𝖺 そのものは c = 1 の値で、名前の付いた定義は無い。
- 節の名前 `LineIdentity`（ThreeExchanges:532）、`LineLeftSide`（FirstFactors:62）、`NaturalFormHolomorphic`（ThreeExchanges:948）：Line、Natural form に当たる対象が無い（B-16 と同じ）。
- `enlargedSpace`（W′）、`paddedSpace`（W̃）、`AddedIndex`（W^add）：enlarged・padded・added が別々の空間。
- `periodLift`（Θ°）：中身は「貼り合わせの随伴 ∘ 持ち上げ」で、周期（period）でも持ち上げでもある。GluingMaps 冒頭は「Its adjoint, the period」と書き、`glue*` を period と呼ぶ。
- `IsTestForm`：ファイル名 TestedForms、冒頭の題「Point forms, Hecke adjoints and false lifts」。試験形式の構成はこのファイルに無い。`Selmer.DenominatorLe` は `_root_.New.Selmer` の名前空間でここに定義される。
- `conjHolomorphicWeight`（u）、`kernelWeight`（u°）：ExchangeData:27 の表では `u`、`u°`。B 節の `holomorphicWeight`・`antiholomorphicWeight`・`flatKernelWeight` と合わせて五つの「重さ」。
- `DescentPair.groupAlgAction`、`formAction`、`chosenGLRep`：同じ作用の三つの入口。
- 確かさ：コードを読んで確かめた。

### A-20 〔docstring と中身〕定義に定理の docstring が付いている、参照先が無い

- ComparisonOperator/ExchangeData.lean:763–773 `weylColumnExponent`：定義は `mapDomain` 二回（単項式の指数を移すだけ）。docstring は 8 行の定理（「Then there is an integer vector `v` such that …」）。
- :775–777 `integralWeylCoefficients`：docstring と `def` の間に空行があり、docstring が宣言に付いていない可能性がある。内容も「from `exists_int_weylRep_invariant_fockPoly_eq_smul_monomial`」と、今は無い補題名を引くだけ。:785 の `_spec` も同じ。
- ComparisonOperator/GluingMaps.lean:235–239 `firstFactorScale`：「Rewritten from `firstFactorScale`」。
- ComparisonOperator/FirstFactors.lean:578 `leftSidePhase`、:662 `leftSideSeriesScale`、ThreeExchanges.lean:253 `stdClassSumNegPhase`：定義の docstring は一行（「Conjugation phase of …」）で、何の数かは `_spec` の docstring にある。
- TestedForms.lean:307–310 `invariantFormPairing`：docstring は「innerAt σ は不変な対 B の制限」という定理の文。定義の中身は `(stdLevelIndex O.levelGroup : ℂ) • smoothPairing G hG`（証明 `hG` を `have` で抱える）。:331 の `_spec` は「Specification of the expression from …」だけ。
- FirstFactors.lean:18、:27 と冒頭：`leftSideSeriesScale_spec` を主結果として紹介（名前から内容が分からない）。:111 は `New.Data.stackedMinorDegreeAndDenominator`（その名の宣言は無い、B-8）。
- ThreeExchanges.lean:16–17：「The modulus of the product of the three constants is given by the product Γ_j」。主張は `‖c ϑ‖² = C / Γ_j`（逆数で、C 倍）。
- GluingMaps.lean:16：「The map `glue_ϑ` … is short for `ϑ = 1`」。主張は上界 `exp (2 f m b log² b)`（A-3）で、short の意味はそこでしか分からない。
- TestedForms.lean:419 `IsTestForm` の docstring：「for W of rank one it is the mean over ∏ GL_1(k_w)」。定義は階数を仮定しない（`r` は任意）。
- 確かさ：コードを読んで確かめた（空行の件は、Lean がこの docstring をどう扱うかは試していない）。

### A-21 〔F4〕`glue` と `FormTuples`：水準が十分小さいことが型の作り方に入っている

- 場所：ComparisonOperator/GluingMaps.lean:66 `SecondFactorFormValues`、:79 `FormTuples`、:86 `IsIntegralFormTuple`、:92 `formTupleNormSq`、:203 `classAut_gluingLevel_eq_bot`、:345 `glue`。
- 何が起きているか：`FormTuples j := PiLp 2 fun _ : ChoiceIndex j × D.SecondFactorClasses ↦ SecondFactorFormValues j`。V° 上の形式を「類の代表での値の表」として持つ。docstring：「The level `J (ϖ²)` is sufficiently small (all stabilisers of classes are trivial), so a form is the table of its values at representatives of the classes」。V_j 側は `(D.descentPair ϑ j).FormV`（形式の型）で、二つの側で形式の表し方が違う。整性（`IsIntegralFormTuple`）とノルム（`formTupleNormSq`）も、FormV 側の `integralForms`、`normSqAt` とは別に定義し直している。整性は `weylGauge (ι := ⟨φ.ιₚ.comp conj⟩) … (star (ζ b))` と、共役の埋め込みで共役ベクトルを測る形。
- どう直せそうか：V° にも（Q 抜きの）形式の型を用意し、`FormTuples j := ChoiceIndex j → FormV°` とする。表との同一視は補題に。整性とノルムは共通の定義から。
- 確かさ：定義はコードを読んで確かめた。FormV° に当たる型が既にあるかは探していない。

### A-22 〔F4〕`DenominatorLe`：存在する作用素 Λ と結論の不等式二つが一つの述語

- 場所：TestedForms.lean:440。
- 何が起きているか：
  ```lean
  ∃ Λ : Module.End ℂ Z, Real.exp (-(finrank ℂ Z * (Fintype.card r * β))) ≤ ‖ι Λ.det‖ ∧
    ∀ y ∈ integralForms (PadicPlace.ofIso ι), O.IsOrthogonalToFalseLifts e₀ Zᗮ y →
      (Λ (pr y) : O.FormV) ∈ integralForms … ∧ ∀ y', (∀ j, y' ∈ integralForms j) → ‖ι (inner ℂ y' (Λ (pr y)))‖ ≤ 1
  ```
  「射影の分母が `exp β` 以下」という名前だが、中身は「分母を払う作用素 Λ が存在し、det が小さすぎず、払った後は整で、整な形式との内積も整」。β の単位は「次元一つ・行一つあたり」（`finrank Z * card r * β`）。二つ目の結論だけ `y'` が「全ての埋め込みで整」を要求する。
- どう直せそうか：Λ を引数にした `IsDenominatorClearing ι Z Λ`（二つの結論）と、「`log |ι det Λ| ≥ −dim Z · r · β`」を分ける。β の正規化（なぜ r を掛けるか）を docstring に。
- 確かさ：定義はコードを読んで確かめた。使われ方（CentralAction、Congruences）は D 節 1.3 による。

### A-23 〔F5・F6〕GluedForms：同じ素点を二通りに書く。`dividedEmb` は濃度だけ

- 場所：ComparisonOperator/GluedForms.lean:178–193 `liftFn_datum_point_inv_mul`（左辺は `O.placeAt (inr i)`、右辺は `(O.chosenPlace ⊕ᵥ O.twistPlace) (inr i)`）、:254、:292–295。:454 `denominatorExponent`。
- 何が起きているか：
  - 一つの等式の両辺で同じ素点の書き方が違う（C-16 の指摘と同じ `placeAt = chosenPlace ⊕ᵥ twistPlace`）。
  - `denominatorExponent = Σ_τ (#(univ.map V.dividedEmb) · Σ_{h<#N} colsPlus τ h + #m · Σ_{h<#m} colsMinus τ h)`。`#(univ.map V.dividedEmb)` は `card a`（単射の像の濃度）。docstring は「`card a` times the number of columns」と言う。V″ 側は「列一本あたり card a」、V° 側は「列一本あたり card m（箱の数の上界）」と、二つの側で数え方が違う理由は docstring にある（V″ の列は長いので高さでは数えない）。
  - 仮定 `hM : (M : 𝓞 E) ∈ (O.levelModulus 1 false).ideal`（:503、:578）：`false` つき（A-14）。
- どう直せそうか：`placeAt (inr i)` を `twistPlace i` に統一。`denominatorExponent` は `card a * plusColumns + card m * minusColumns` と、列の総数に名前を付けて書く。
- 確かさ：コードを読んで確かめた。

### A-24 〔F2〕`h_kernels` の `∃ c g b φ` と、周期の定理の仮定の長さ

- 場所：ComparisonOperator/GluingMaps.lean:860 `stdClassSum_gramForm_eq_zero_of_mem_falseLiftsAt`（主張 27 行）。
- 何が起きているか：C-14 と同じ形の仮定（同変な共役線形写像 C、座標ごとに `∃ (c : ℂ) (g) (b : AutChar D.E) (φ)`）を `descentPair ϑ j` について書き直したもの。docstring の最後は「This is `stdClassSum_gramForm_eq_zero` for `descentPair ϑ j`」。違いは、仮定が `falseLiftsAt` の一語になったことと `h_rank : D.r + 2 * card N + 3 < D.t`。使うのは次の `sum_slice_eq_zero_of_mem_falseLiftsAt`（:907）だけで、そこでは N = `FirstFactorIndex j`、核は `kernelVector`。
- どう直せそうか：C-14 の述語ができれば、この定理は不要で、:907 が直接 C 節の定理を引ける。
- 確かさ：主張はコードを読んで確かめた。「使うのは :907 だけ」は同じファイルの中を見た範囲。

### A-25 〔そのほか〕ExchangeData に五つの話が同居

- 場所：ComparisonOperator/ExchangeData.lean。
- 何が起きているか：(1) ϖ のイデアル（:84）、(2) 担い手と係数（:108–140）、(3) 三回目の交換の添字・指標・多項式・𝖥_i（:147–322）、(4) W_j の順序と重さとギャップ（:367–646、ProductsSpan が使う）、(5) ひねった指標の tame 性（:662–703）、(6) 単項式の Fock 多項式を持つ整ベクトル（:728–845、TwistedValueHeights が使う。`LValueData` に依るので CharacterLift を import している）。(4) の中に `_root_.New.staircaseWeight_of_eq_one` などの一般の補題、(6) は `New`／`New.Rows` の名前空間。
- どう直せそうか：(4) を `SeparationWeights`、(6) を HeckeValues 側に分ける。そうすると ExchangeData は CharacterLift を import しなくてよくなる（依存が OneLift の中で逆向きに見える所が一つ減る）。
- 確かさ：節の区切りと import はコードを読んで確かめた。分けたときに循環が起きないかは確かめていない。

### A-26 〔F5〕`untwistedDescentPair j` と `D.descentPair ϑ j` の図形が混ざる

- 場所：`(untwistedDescentPair j).colsPlus`（第一因子の値の型、GluingMaps:247、FirstFactors 全体）、`(D.descentPair ϑ j).colsPlus`（GluingMaps:141 `hasColumnsBelow_colsPlus`、:911 の `y` の型）、`(D.descentPair ϑ j).colsMinus`（:163、:916）、`(untwistedDescentPair j).colsMinus`（:63、:67、:570）。
- 何が起きているか：図形 μ⁺、μ⁻ はひねりに依らない（そうでなければ `glue` の定義 :349 が型で合わない）が、どちらの書き方をするかは場所ごと。`letterPoly (D.signsW j) (untwistedDescentPair j).numbering 1 (untwistedDescentPair j).colsPlus`（ThreeExchanges:845）のように、`numbering` も `signs` も同じ扱い。
- どう直せそうか：`D.colsPlus j`、`D.colsMinus j`、`D.numberingW j` を D の関数として定義し、`descentPair ϑ j` はそれを使って作る。A-4 と同じ根。
- 確かさ：コードを読んで確かめた（定義的に等しいことは、型が通っていることからの判断）。

### A-27 〔F1〕`kernelWeight`・`conjHolomorphicWeight` の式に出る数

- 場所：ComparisonOperator/ExchangeData.lean:420 `kernelWeight`（ずらし `-(D.m / 2 - j)`）、:477 `conjHolomorphicWeight_eq_add_kernelWeight`、:524、:535、:545 `mul_nStar_le_sum_colsMinus`（`300 * nStar D ≤ Σ colsMinus`）。
- 何が起きているか：u = （V″ 側の階段の重さ、ずらし κ_j − `firstFactorCharExp`）＋ u°（V° 側、ずらし j − ⌊m/2⌋）という分解が :477 の主張。ずらしは二つの指標 ν″、ν° = υ^{m/2−j} の重さに対応する（GluingMaps:382 と見比べた読み）が、定義では数として書かれる。ギャップ 300 n_* は「μ⁻ の、ある高さより上の列の数」（:545）で、もとは `300 n_* + t ≤ halfGap = r⁸`（:379）。
- どう直せそうか：`kernelWeight` のずらしを `secondFactorCharExp j := (D.m / 2 : ℤ) - j` の符号違いとして名前で書き、GluingMaps:382 の `upsilonU1 ^ (D.m / 2 - j : ℤ)` も同じ名前で（B-9 の 6）。
- 確かさ：コードを読んで確かめた。「指標の重さに対応する」は書き手の読み。

### A-28 〔F7〕`IsPointLift`・`pointLift`：条件三つの述語と、その `choose`

- 場所：TestedForms.lean:78 `IsPointLift`（フィールド 3、全部条件：台、選んだ素点での列、ひねりの素点での行）、:97 `exists_isPointLift`、:190 `pointLift`、:195。
- 何が起きているか：点形式 `pointForm h hY e` は `h * pointLift hY e` の類に台を持つ形式で、`pointLift` は存在定理の `choose`。降下のデータ（`pointFormDatum`）は Y と e だけで決まり、どの k を選んでも同じ（:242 の主張から）。行の条件は `(reduceAt …).valᵀ * inclMatrix … e = inclMatrix … O.incl` と転置つきの積の等式（C-21 と同じ書き方）。
- どう直せそうか：`pointForm` を「`IsPointLift Y e k` をみたす k」を引数に取る形にするか、形式が k の選び方に依らないことを補題にする。
- 確かさ：コードを読んで確かめた。「選び方に依らない」は降下についてだけ主張から分かる（形式そのものについては確かめていない）。

### A-29 〔そのほか〕OneExchange の行の固定群：二つの安定化群の共通部分を `Subgroup.copy` で

- 場所：ComparisonOperator/OneExchange.lean:79 `FixesColsOff`、:86 `rowStabilizer`、:97 `columnDatum`、:106。
- 何が起きているか：`FixesColsOff e z := z * (1 - ι ιᵀ) = 1 - ι ιᵀ`（「e の外の列が単位行列の列」を射影との積で書く）。`rowStabilizer` は左掛けと右掛け（反対群を経由）の安定化群の共通部分。docstring が条件 (a)(b) を説明している。:106 の主張は「`columnDatum … * (if FixesColsOff … then F y else 0) = if ∃ Z ∈ rowStabilizer, Z.val = z then χ z.det * F (z⁻¹ * y) else 0`」と、両辺に if。
- どう直せそうか：`FixesColsOff` は成分の条件（`∀ i, ∀ j ∉ range e, z i j = if i = j then 1 else 0`）か、ブロックの形で。:106 は「z が固定群に入るとき」と「入らないとき（両辺 0）」の二つの補題に。
- 確かさ：コードを読んで確かめた。

### A-30 〔F5〕急減少・保型の主張が三つの語で

- 場所：`rapidOfLevel S N`（ThreeExchanges:391、:958、:1014）、`S.rapidFunctions`（GluingMaps:276、:477、OneExchange:323）、`S.IsRapid`（OneExchange:177）、`HasLevel F (stdLevel E b)`（:323）。
- 何が起きているか：「保型で急減少」が、水準つき（`rapidOfLevel`）、水準なし（`rapidFunctions`）、関数の性質（`IsRapid`）の三通り。`goodForms_mem_rapidOfLevel`、`mul_choiceFn_mem_rapidOfLevel`、`mul_firstFactorPairing_mem_rapidFunctions`、`mul_mul_thetaKernelPairing_mem_rapidFunctions` は「積分が意味を持つ」ための補題で、主張の筋には出ない。
- どう直せそうか：可積分性の補題は節を分けてまとめる。優先度は低い。
- 確かさ：主張の形はコードを読んで確かめた。三つの定義の関係は見ていない。

### A-31 〔F7〕`signOrder`、`splittingV.ε`：添字の並べ替えが `ofBijective`・`equivFinOfCardEq`

- 場所：ComparisonOperator/ThreeExchanges.lean:582 `signOrder`（`.ofBijective (…) <| by simp …; grind`）、GluingMaps.lean:182–184（`Fintype.equivFinOfCardEq (card_padIndex_sum_flatIndex_sum_secondFactorIndex j)`）。
- 何が起きているか：`signOrder` は写像を式で書き、全単射であることを濃度から証明する（逆写像は式で無い）。`splittingV.ε` は W_j の添字を残し、残りの t 個を `Fin t` に「濃度が等しいから」番号づける。B-7 の `posEquiv` と同じ種類。V_j の基底のどれが V″ のどれに当たるかは任意。
- どう直せそうか：V_j の添字を初めから `FirstFactorIndex j ⊕ SecondFactorIndex` の形（または同型を一つ名前付きで固定）にする。任意性が効かないことは「V_j の基底の置換で移り合う」補題で。
- 確かさ：コードを読んで確かめた。

### A-32 〔そのほか〕`inner_adjoint_glue` と `glue`：同じ和が三つの書き方

- 場所：ComparisonOperator/GluingMaps.lean:346–349（`∑ b : ChoiceIndex j × D.SecondFactorClasses, … b.1.1 … b.2.out … b.1`）、:367–370（`∑ i, ∑ c, … i.1 … c.out`）、:415（`∑ i, ∑ u : congruenceGroup`）。
- 何が起きているか：定義は組 b の和で射影 `b.1.1`、`b.2.out`。直後の補題は二重和。`set_option backward.isDefEq.respectTransparency false` が二か所に付く（:339、:356、:943）。
- どう直せそうか：定義も二重和で書く。A-9 の構造体化で射影は消える。
- 確かさ：コードを読んで確かめた。

### A-33 〔F5〕`card_firstFactorIndex` とその周りの小さい不等式

- 場所：ExchangeData.lean:452（`= r + 9m + 1`）、:459（`2 * (…) ≤ 5 * D.b`）、GluingMaps.lean:96（`≤ 2 * D.n D.m`）、:102、:125（`= D.t`）、:575（`card SecondFactorIndex ≤ D.t`）、FirstFactors.lean:389 `card_le_gap`（五つの階数が全部 `≤ D.gap`）。
- 何が起きているか：階数の等式一つ（r + 9m + 1）から、用途ごとに別の上界（5b、2n_m、gap、t）を出す補題が散らばる。どれも一度か二度しか使われないように見える。
- どう直せそうか：A-11 で階数に名前を付け、上界は「階数 ≤ 何」の一覧として一か所に。
- 確かさ：主張はコードを読んで確かめた。使用回数は数えていない。

### A-34 〔そのほか〕`thetaKernelPairing_adjoint_glue_eq_zero` までの段：偽の持ち上げの周期の使い方

- 場所：ComparisonOperator/GluingMaps.lean:794 `hyperplaneSum_apply_eq_zero`、:824、:860、:907、:949、:1051。
- 何が起きているか：C 節の定理は「超平面和で消える・降下で消える・ヘッケで消える」形式について述べられ、GluingMaps は `falseLiftsAt … D.e₀ (range goodLift)ᗮ` の元がその三つをみたすことを :794（e₀ の像 ⟹ 超平面和で消える）と :824（e₀ の像で持ち上げに直交 ⟹ 降下が 0）で示してから渡す。この二つは C-1 が求めている「橋渡しの補題」に当たるが、GluingMaps の「Periods of false lifts」の節の中にあり、`descentPair ϑ j` に特殊化されている（:794 の仮定は一般の `DescentPair` で述べられそうに見える）。
- どう直せそうか：:794 と :824 を一般の `DescentPair` と e₀ について述べ、TestedForms（`falseLiftsAt` の定義の隣）か FalseLifts に置く。
- 確かさ：主張はコードを読んで確かめた。一般化できるかは、証明が `D.e₀` の中身（`goodTupleFamilies`）を使うかどうかに依り、確かめていない。

---

# B 節：評価と格子（下請けの調査役の報告）


対象：`grh-snapshot/src/New/OneLift/ComparisonOperator/` の DeterminantProducts.lean、LineCoordinates.lean、ProductsSpan.lean、ThetaKernelEstimates.lean、GluedLattices.lean。
場所は `ComparisonOperator/ファイル.lean:行`（行は元ファイルのもの）。

### 0. 筋のまとめ

#### 0.1 依存の流れ（import を確かめた）

```
ExchangeData ─┬─> DeterminantProducts ─┐
              └─> ThetaKernelEstimates │
OneExchange ────> GluedLattices ───────┴─> LineCoordinates ─> FirstFactors ─> ThreeExchanges ─┐
                        │                                                                      │
                        └─> GluedForms ─────────────┐        ThetaKernelEstimates ─────────────┴─> ProductsSpan
                                                    └──────────────────────────────────────────────> GluingMaps
```

- ThetaKernelEstimates は ExchangeData だけに依存する評価の集まりで、使うのは ProductsSpan。
- GluedLattices は GluedForms・GluingMaps・LineCoordinates（`reduceToChosenModulusSq` だけ）・FalseLifts/PeriodsOfFalseLifts（`kernelVector`）から使われる。
- ProductsSpan の結論 `eq_zero_of_integral_choiceFn_thetaKernelPairing` を GluingMaps が使う。

#### 0.2 GluedLattices：貼り合わせた格子

設定。V = V″ ⊕ V°、添字は `V.ε : N ⊕ m ≃ n`。ϖ = `O.genIdele` は選んだ素点の積の生成元、剰余環は ϖ²（`O.chosenModulusSq`）。

**選ぶもの**
- 分割 `DividedSplitting N m a O z`（:139）：`ε`、`fixedEmb : r ↪ N`（V″ の中で (1;0) の 1 が立つ行）、`dividedEmb : a ↪ N`（格子を細かくする方向の数だけの添字）。`z : r ↪ m`（V° 側で 1 が立つ行）は型の引数。
- 行列 `s : Matrix a N (O/ϖ²)`（V″ 上の a 本の一次形式。下流では選択 i の行列 Λ）。

**決まるもの**（`exists_isGlued` :933 の証明から読んだ）
1. `stackOverGenScalar s`（:471）＝ s を ϖ·1 の上に積んだ (a⊕N)×N 行列 w。「w x = w x′ mod ϖ²」が「s x ≡ s x′ mod ϖ² かつ x ≡ x′ mod ϖ」を一本で表す。
2. s の整な持ち上げ t をとり、(t; ϖ·1) のエルミート標準形から整行列 B, D（B D = ϖ·1、D と w は mod ϖ² で互いに左倍）。`stackOverGenScalarFactors`（:776）。
3. `glueMatrix e D`（:653）＝ [[D, −D ι_e ι_zᵀ],[0, diag(z の所 ϖ、ほか 1)]]。これが選んだ素点での ϖγ⁻¹。
4. `gluingChangeMatrix B`（:891）＝ [[B, ι_e ι_zᵀ],[0, diag(z の所 1、ほか ϖ)]]。C·G = ϖ·1（`gluingChangeMatrix_spec` :898）。C が γ。
5. 添字の並べ替え ε′（z を `O.incl` に送る置換を一つとる）。
6. `DividedLattice.reducedInverseLattice C G`（:397）：選んだ素点で C、その共役の素点で (Cᴴ)⁻¹、ほかで 1 のユニタリ点 γ。`reducedInverse`（ϖγ⁻¹ mod ϖ²）は G の還元（`_spec` :430）。

**主張**（`IsGlued` :595、`IsGlued.indicator_eq_sum` :619）
- リフトのデータの条件 γ⁻¹x ≡ (1;0) mod ϖ（＝ (ϖγ⁻¹)x ≡ ϖ ι_{O.incl} mod ϖ²）が成り立つ ⟺ 合同群 Γ = `congruenceGroup`（GL_r(O/ϖ²) で 1 mod ϖ のもの、:505）の元 Y がただ一つあって xY が「ブロックごとに正規」（`IsBlockNormalised` :539：V° のブロックが ι_z、V″ のブロック u が w u = w ι_e）。その Y は「x の z 行の逆行列」（`isBlockNormalised_mul_iff` :754）。
- よって指示関数は Γ 上の和に分かれる（`indicator_eq_sum`）。これが「リフトのデータ ＝ 積のデータの Γ 平行移動の和」。
- もう一つ：ある可逆 K で、ϖγ⁻¹ の V″ の列に K を掛けると `dividedEmb` の外の列が ϖ で消える（`exists_cols_eq_zero`）。GluedForms.lean:598 で p 進ゲージの損を「#a × 列数」に抑えるのに使う。

**最後の組み立ては存在**：`exists_isGlued` は ∃ L で、GluingMaps.lean:216 の `glueLattice` は `.choose`。途中の部品（2,3,4,6）は式で書いてあるが、t（s の持ち上げ）、行と列の並べ方の List、置換 σ は証明の中で `obtain` している。

同じファイルにほかの二つが入っている：`kernelVector`（:259、V° 用の共役核のベクトル）と `kernelClassSum`（:280、V″ 用の類和）。格子の話ではない。

#### 0.3 DeterminantProducts：行列式の積

- 変数行列 x_τ（行 N、列 L、τ ∈ Φ）の多項式に、両側の線形代入 `twoSidedSubst c g`：x_τ ↦ c_τᵀ x_τ g_τᵀ（:111）。
- `stackedDetProd e M`（:126）＝ ∏_τ ∏_k det(M τ k ; x_τ)（定数行列 M τ k を x_τ の上に積んだ正方行列の行列式）。
- `twoSidedSubst_stackedDetProd`（:134）：M τ k·g_τᵀ についての積に代入すると、M τ k についての積の (det c_τ · det g_τ)^{#ι τ} 倍。
- `inFirstCols`（:118）：列を `Fin p ⊕ L` に分け、最初の p 列の多項式（係数は残りの列の多項式）と読む。`firstColsCoord κ F l`（:164）：それを基底 `nablaBasis` と Fock ペアリングしてフック数で割った座標。
- `twoSidedSubst_firstColsCoord`（:179）：最初の p 列を動かさない代入で F′ ↦ s·F なら、座標は Schur 行列で移る。
- 前半（:43–105）は別の話：(X | Z) の行列式が γ·det(Y X)ᵀ と書けること（`detFromColsFactors`）。New/Determinant/Exchange/ExplicitMatching.lean が使う。

#### 0.4 LineCoordinates：多項式写像 ζ の座標（「直線」は出てこない）

- ファイル名の Line は中身に対応する対象が見当たらない（節名 `LineDefs`、`LineCoordinates`、FirstFactors の `LineLeftSide`）。中身は「P_V の最初の r₊ 列についての座標 ζ」。
- 空間：W_j（`D.RowIndex`、正の符号 r₊ = `D.posRank j` = k+j−1）、V″（`FirstFactorIndex j` = W_j ⊕ (E^j)⁻ ⊕ E^{3m−j} ⊕ W♭）、W^add = E^{3m−j} ⊕ W♭ ⊕ E^{3m}（`AddedIndex j` :299）。
- **選ぶもの**：`RowChoice` i（W♭ の類 h♭ と、素点ごとに Δ′ 個の「2m 行の選び方」）、行列 Y（下流では短い基底 `D.shortRows i`）、全単射 `posEquiv j`（:310、濃度が等しいことから `equivOfCardEq` で選ぶ）。
- **決まるもの**：
  - `constantRows j i Y τ`（:321）：μ⁺ の列（`DetIndex j τ`）ごとの 2m 行の定数行列 𝖼。高さ h < r₊ の列では単位ベクトル（W_j の正の h+a 番、はみ出したら E^{3m−j} の a 番）、高さ r₊ の列では τ(Y) の選ばれた行を W♭ の列に置く。
  - P_V = `stackedDetProd (posEquiv j) (constantRows j i Y)`＝ ∏ det(𝖼; X z)。
  - ζ = `stackedDetProdCoords j i Y`（:336）＝ P_V の最初の r₊ 列 X についての座標。各成分は z（W^add の列）の多項式。
  - `addedDatum`（:354）＝ Ψ^add、`leftSideSeries`（:371）＝ Υ（三つの定符号テータ核の積と類和）。
- **主張**：
  - `toPoly_stackedDetProdCoords`（:637）：P_V = P_{ζ}(X)。
  - `weylNormSq_comp_eval_stackedDetProdCoords_le`（:621）：Y の共役と z の値が M⁴ 以下なら ‖ζ(z)‖² ≤ (M⁹)^{(12m+1)·(行列式の総数)}。
  - `stackedMinorDegreeAndDenominator_spec`（:735）：次数 d ≤ (10m+1)·(行列式の総数)、整数 0 < H ≤ (d^d)³ で H·ζ_l は d 次斉次、係数は Y の共役を含む任意の部分環に入る。
- 使う先は FirstFactors（Υ の整数性と大きさ）。

#### 0.5 ThetaKernelEstimates：テータ核の評価

三段。
1. **Fock 係数の減衰**（`norm_fockInner_realHeisenbergOp_le` :90）：d 次斉次 P の Fock ベクトル v について、A ≥ d+|ι|、任意の n で |⟨v, ϱ(y)ω(σ)v⟩| ≤ ‖σ‖^{|ι|+2n} ⟨v,v⟩ (4(A+n))^n |y|^{−2n}。
2. **疎な格子のテータ和**：
   - `firstMinimum_mul_le_hom`（:201）：λ(S)λ(T)/(C|n′||n|) ≤ λ(Hom(S,T))、C = `shortBasisConst` = 6N(f|n|)²。
   - `tsum_inv_norm_realCoord_pow_le`（:372）：格子点が m 離れているなら ∑|y|^{−2q} ≤ (5/m)^{2q}（q は座標の数より大）。
   - `averagedKernelDatum`（:505）＝ 加法指標 Ψ_t の、(g,h) での核の共役を重みにした平均。`averagedKernelDatum_spec`（:511）：この Ψ の核は (g u, h u′) で ⟨v, Ω(u,u′)v⟩ から高々 (100(d+2q)/m²)^q (‖u‖‖u′‖)^{3q} |⟨v,v⟩|。指数の出どころ：減衰で n = q、A = d+q、‖σ‖^{dim+2q} ≤ ‖σ‖^{3q}、100 = 4·5²（証明のコメントで確かめた）。
3. **正則離散系列の係数の積分と孤立**（`New.Data` 名前空間、:643 以降）：
   - 重み u, u′（符号ブロックごとに優、ブロック間のギャップ 300 n_*、u の成分は 5b 以下）について ∫|m_{u′}(h)| |h|^{6n_*} ≤ b^{n_*} ∫|m_u|²（`integral_norm_holMinorsPi_mul_pow_le` :818）。
   - `norm_apply_one_le_of_forall_isPeak`（:994）：F が重み u で正則、すべてのピーク x で、K₀ に δ|h|^{6n_*} まで近い重み u−u′ の正則 K が ∫ conj F(xh) K(h) m_{u′}(h) dh = 0 をみたすなら |K₀(1)| ≤ (4 b^{n_*}+1) δ。証明は、ピークを円周で回して平均し、再生公式で K(1) を取り出す。

#### 0.6 ProductsSpan：積が張ること

主張（`eq_zero_of_integral_choiceFn_thetaKernelPairing` :874）：W_j 上の良い形式 F が、すべての選択 i と V° 上のすべての形式 ζ について ∫ F(g) 𝖥_i(g) ⟨ζ, θ°(g,·)⟩ dg = 0 なら F = 0。つまり「𝖥_i（`choiceFn j i`、担体 φ° と (S, W′) のテータ核の積分）と θ°（(W_j, V°) の核）の積」が良い形式の空間を張る。

証明の筋（コードで確かめた）：
1. `exists_sum_choiceFn_eq_integral`（:431）：∫ φ°(g₁h) θ[Ψ,P](g₁h,(g,1)) m_{u₁}(h) dh は 𝖥_i の一次結合（P = `paddedMinorProd j`、S は符号 (2m,m)）。ThreeExchanges を使う。
2. `integral_mul_sum_choiceFn_eq_zero`（:797）：仮定から、任意の結合 ∑c_i𝖥_i について ∫ F(gh)(∑c_i𝖥_i(gh)) m_{u°}(h) dh = 0。
3. `exists_choiceFn_approx`（:615）：F₀(h) = ∫ φ°(g₁h′) c_P(h′, h) m_{u₁}(h′) dh′（g₁ は φ° のピーク）。F₀(1) = J·φ°(g₁)·c_P(1,1) ≠ 0（J = ∫|m_{u₃}|²）。λ₁(g) ≥ (5b·b²³)^{−1/2} なら、`averagedKernelDatum` の Ψ で核が c_P に近く（`averagedKernelDatum_error_le` :117）、結合 F が |F(gh) − F₀(h)| ≤ 2 b^{−19n_*}|F₀(1)||h|^{6n_*}。
4. 最後：F ≠ 0 なら conj F のピークは尖点から遠い（λ₁ ≥ (5b·b²³)^{−1/2}）。`norm_apply_one_le_of_forall_isPeak` で |F₀(1)| ≤ (4b^{n_*}+1)·2b^{−19n_*}|F₀(1)| < |F₀(1)|、矛盾。

---

### 1. 候補（重要な順）

#### B-1 〔F1〕ProductsSpan・ThetaKernelEstimates の指数の連鎖が、主張に生の数で書いてある

場所と出どころ（どれもコードを読んで確かめた）：

| 数 | 場所 | 出どころ |
|---|---|---|
| `5 * D.b` | ProductsSpan:350, 385, 536, 537, 618 / ThetaKernelEstimates:648, 717, 822, 872, 917, 998 | 重みの成分の上界 A。Lib の `IsPeak.le_firstMinimum`（PeaksAwayFromCusp.lean:560）の結論 (A·A′)^{−1/2} の A |
| `√D.b` | ProductsSpan:385, 536 | 同じ定理の A′（水準 √(−d) の虚部の上界、√d ≤ √b） |
| `D.b ^ 23` | ProductsSpan:537, 618, 898 | 同じ A′（良い形式の水準 M√(−d) の虚部の上界） |
| `(D.b ^ 13)⁻¹` | ProductsSpan:124, 538 | (5b√b)·(5b·b²³) = 25 b^{25.5} ≤ b²⁶ の平方根（`inv_pow_le_firstMinimum_mul` :534） |
| `D.b ^ 6`（証明の中） | ProductsSpan:148 | 格子点の離れ m。b^{−13}/(6·導手·(f t)²·t²) と \|Φ c\| = q₁/M から |
| `b^(−10)`（証明の中） | ProductsSpan:166 | 100(d+2q)/(b⁶)² ≤ b^{−10}。d ≤ b^{3/2} を使う |
| `20 * nStar D` | ProductsSpan:129 | q = 2n_*（座標の数 < 2n_*）で (b^{−10})^{2n_*} |
| `6 * nStar D` | ProductsSpan:129, 621 / ThetaKernelEstimates 多数 | 3q = 6n_* |
| `D.b ^ nStar D` | ThetaKernelEstimates:666, 826, 877, 925, 1006 | 2^{6n_*}·(2^{13t³} b^{14t²})^f ≤ b^{n_*}（`two_pow_mul_pow_f_le_b_pow_nStar` :665） |
| `19 * nStar D` | ProductsSpan:526, 621 | 20 − 1（`inv_pow_twenty_mul_pow_nStar` :525） |
| `4 * b^n_* + 1` | ThetaKernelEstimates:1006 | 2δ·2‖F z‖·b^{n_*} を ‖F z‖ で割って 4δb^{n_*}、＋δ |
| `300 * nStar D` | ProductsSpan:348, 350 / ThetaKernelEstimates 10 か所余り | ギャップ。HC パラメータのギャップ 500n³+8n_* にするため（:700） |
| `10 * card n ^ 3`、`8 * card n ^ 2` | ThetaKernelEstimates:690, 718, 746 | 尾の減衰の次数と可積分のしきい |
| `2 ^ (13 t³) * b ^ (14 t²)` | ThetaKernelEstimates:650, 666, 719 | Lib の `integral_tail_le` の定数を t と b で抑えたもの |

（`5 * D.b`、`6 * nStar`、`300 * nStar` の現れる行数は grep で ProductsSpan 22 行、ThetaKernelEstimates 54 行。）

起きていること：
- `(√(5 * D.b * D.b ^ 23))⁻¹`、`(√(5 * D.b * √D.b))⁻¹` は「(重みの上界 × 水準の虚部の上界)^{−1/2}」だが、二つの因子が一つの式に溶けている。
- 最後の矛盾は (4b^{n_*}+1)·2 < (b^{n_*})² ≤ (b^{n_*})^{19} で、19 は大きく余っている（ProductsSpan:917–925）。13、20、19、6 のどれも「このくらいあれば足りる」値で、主張からは必要な関係が読めない。

直し方の案：
- `averagedKernelDatum_error_le` を「離れ m と q を引数に、誤差 (100(d+2q)/m²)^q」のまま（＝`averagedKernelDatum_spec`）使い、b への代入は一か所の補題にまとめる。
- `exists_choiceFn_approx` を「誤差 ≤ ε·|F₀(1)|·|h|^{e}」の形にし、ε と e に名前をつける。最後の定理が要るのは ε·(4B+1) < 1（B = `norm_apply_one_le_of_forall_isPeak` の定数）だけ。
- 尖点からの距離のしきいに名前（たとえば担体用と良い形式用の二つ）をつけ、`inv_pow_le_firstMinimum_mul` を「二つのしきいの積 ≥ 核の評価に要る下界」と読める形にする。
- `5 * D.b`（重みの上界）、`300 * nStar D`（ギャップ）に名前。

確かさ：コードを読んで確かめた。

#### B-2 〔F1〕LineCoordinates の M⁴、M⁹、12m+1、10m+1、(d^d)³

場所：`prod_sum_norm_sq_le_M_pow`（:447）、`IsSmallSpecialization`（:471）、`hasWeightNormSqLeIf_stackedDet`（:485）、`hasWeightNormSqLeIf_stackedDetProd`（:560）、`weylNormSq_comp_eval_stackedDetProdCoords_le`（:621）、`stackedMinorDegreeAndDenominator_spec`（:735）、`card_detIndex_le`（:426）。

出どころ（確かめた）：
- `D.M ^ 4`：値 z と Y の共役の上界。UpperBound/Kernels/DefiniteKernelSize.lean の多重円板の半径と同じ値（:218–357 に同じ `D.M ^ 4`）。FirstFactors.lean:414 で `shortBasisConst ≤ M⁴`。名前はどこにも無い。
- `D.M ^ 9`：一列の二乗長さ ≤ (r+11m+1)·(M⁴)² ≤ M⁹（:458–465）。
- `12 * D.m + 1`：Z の列の数の上界（(r₊−h ≤ j) ＋ #AddedIndex）。
- `10 * D.m + 1`：N − h の上界（κ(h) ≠ 0 のとき、:751）。
- `(d ^ d) ^ 3`：Lib の `hookNumber_le`。
- `D.natB + D.offWeight + D.gap + D.m * D.gap`：μ⁺ の列の数の上界（:427）。FirstFactors.lean:689 でもう一度同じ式を書いている。

直し方の案：`prod_sum_norm_sq_le_M_pow` は「成分 ≤ R、行 n 本、列 c 本なら ∏∑ ≤ (nR²)^c」という一般の主張にして、M への代入を一か所に。半径 M⁴ に名前（DefiniteKernelSize と共有）。列の数の上界に名前。

確かさ：コードを読んで確かめた。

#### B-3 〔F7・F2〕`HasWeightNormSqLe`／`HasWeightNormSqLeIf`：一つに決まるベクトルを ∃ で包んでいる

場所：LineCoordinates:60、:97、`hasWeightNormSqLeIf_iff` :103、`.mul` :80、`.prod` :112、使う側 :485、:560、:621。

```lean
def New.HasWeightNormSqLeIf (p : Prop) (κ) (F) (b : ℝ) : Prop :=
  ∃ ξ : WeylIndex n κ → ℂ, toPoly (fun _ : Φ ↦ n) κ ξ = F ∧ (p → weylNormSq ξ ≤ b)
```

起きていること：`toPoly` は単射（:795 で `toPoly_injective` を使っている）なので ξ は F から決まる。それを ∃ で包み、さらに「条件 p のもとで」を ∃ の内側に入れるために If 版を作っている。取り出す側（:621–631）は `comp_eval_stackedDetProdCoords_eq_of_toPoly_eq`（:594）で「その ξ は実は ζ(z)」と戻している。実際の内容は Lib の `weylNormSq_le_mul_of_toPoly_eq`（積の多項式のベクトルのノルム ≤ 積）。`HasWeightNormSqLe`（If でない方）は :60–124 の中でしか使われない。

直し方の案：座標ベクトルを式で書く（一列の行列式なら `completedColumnCoeffs`、積なら ζ そのもの）。主張は「weylNormSq (積のベクトル) ≤ ∏ weylNormSq (因子のベクトル)」と「一列のとき ≤ ∏ 列の二乗長さ」（`completedColumnCoeffs_spec` :228）の二つ。条件 p は普通の仮定になる。

確かさ：コードを読んで確かめた（Lib の補題の中身は名前と使い方から）。

#### B-4 〔F7〕貼り合わせた格子が最後は `.choose`。途中の部品は List を引数にとる関数と 4 つ組

場所：GluedLattices `exists_isGlued` :933（GluingMaps.lean:216 の `glueLattice` が `.choose`）、`stackOverGenScalarFactors` :776、`clearStackOverGenScalar` :839、`reducedInverseLattice` :397、`gluingChangeMatrix` :891。DeterminantProducts `detFromColsReduction` :52、`detFromColsFactors` :59。

起きていること：
- `stackOverGenScalarFactors (rows : List a) (cols : List N) t` は 4 つ組を返し、使う側は `f.1`、`f.2.1`、`f.2.2.1`、`f.2.2.2`（:795–797）。B、D、P、Q の名前が無い。
- `rows`、`cols`、`entries`（剰余環の全元の List、:840）は掃き出しの順序のためだけの引数で、`_spec` は「全部を含む・重複なし」を仮定にとる。数学の対象ではない。
- 読める形の主張 `exists_divisor_assoc_stackOverGenScalar`（:820）、`exists_genResidue_mul_stackOverGenScalar_eq_zero`（:874）、`New.exists_det_fromCols_eq_mul_det`（DeterminantProducts:100）は残っているが、New の中でどこからも使われていない（grep で確かめた）。使われるのは List 版。
- それでも最後の `exists_isGlued` は ∃ のままで、格子は `choose`。部品を式にした効き目が定義まで届いていない。

直し方の案：(a) 格子を `def glueLatticeOf (V) (s) : DividedLattice O` として一本の定義にし、`IsGlued` をその性質として証明する。持ち上げ t・順序・置換の任意性は定義の中の一か所に閉じこめる。(b) 4 つ組は構造体（B, D と「D と w が互いに左倍」）にする。(c) 使わない ∃ 版三つは、List 版を隠す窓口として使うか、消すかのどちらかに。

確かさ：コードを読んで確かめた。

#### B-5 〔F7〕`IsGlued.blockNormalizer_spec` と `blockNormalizer`：「ただ一つの Y」を if つきの関数で言い換えてある

場所：GluedLattices `blockNormalizer` :584、`IsGlued` :595–612、`isBlockNormalised_mul_iff` :754。

```lean
noncomputable def blockNormalizer (V) (x) : V.congruenceGroup :=
  let Y := 1 - x.submatrix (V.ε ∘ inr ∘ z) id
  if h : V.genResidue • Y = 0 then V.congruenceTranslation Y h else 1
```

起きていること：数学の中身は「xY が正規 ⟺ Y⁻¹ = (x の z 行) かつ 合同」（`isBlockNormalised_mul_iff`）。構造体のフィールドは「`blockNormalizer x` が正規にし、正規にする Y はそれに等しい」で、`blockNormalizer` は条件が偽なら 1 を返す。Y が「1 + (1 − x_z)」であること（逆行列が x_z）は定義を開かないと読めない。フィールド名も `_spec`。

直し方の案：`IsGlued` の一つ目と二つ目のフィールドを一本の同値「∀ x Y, IsBlockNormalised s (x Y) ↔ x_z = Y⁻¹ ∧ (ϖγ⁻¹)x ≡ ϖ ι」にする。`∃!` と `indicator_eq_sum` はそこから出る。`blockNormalizer` は要らなくなる。

確かさ：コードを読んで確かめた。

#### B-6 〔F7〕「ϖ を法として合同」を「ϖ を掛けて ϖ² を法として等しい」で書いている

場所：GluedLattices `congruenceGroup` :505（`ϖ • 1` の安定化群として定義）、`mem_congruenceGroup_iff` :514、`stackOverGenScalar` :471、`IsBlockNormalised` :539、`IsGlued` の仮定 `L.reducedInverse * x = V.genResidue • inclMatrix _ O.incl`（:600）、`exists_cols_eq_zero` の `V.genResidue * (…) x y = 0`（:612）、`genResidue_smul_eq_inclMatrix_iff` :196、`congruenceTranslation` の仮定 `V.genResidue • Y = 0`（:568）。

起きていること：「A ≡ B mod ϖ」がすべて `genResidue • A = genResidue • B`（mod ϖ²）の形。`IsBlockNormalised` の二つ目の条件は「s u ≡ s ι_e mod ϖ² かつ u ≡ ι_e mod ϖ」を、積んだ行列 w を掛けた一本の等式にしてある（docstring :468–470 が説明している）。証明には便利だが、主張を読むたびに訳す必要がある。

直し方の案：述語「mod ϖ で等しい」（または ϖ² の剰余環から ϖ の剰余環への還元）に名前をつけ、`IsBlockNormalised` は二つの合同として書く。`stackOverGenScalar` は証明の中の道具に下げる。

確かさ：コードを読んで確かめた。

#### B-7 〔F7〕`posEquiv`：行列式の行と列の対応を、濃度が等しいことから選んでいる

場所：LineCoordinates:310。

```lean
def posEquiv : Fin (2 * D.m) ⊕ FirstFactorIndex j ≃ Fin (D.posRank j) ⊕ AddedIndex j :=
  equivOfCardEq <| by …
```

起きていること：det(𝖼; X z) の正方行列は、行が「定数 2m 行 ＋ V″ の行」、列が「r₊ ＋ W^add」。その対応が任意の全単射で、P_V は符号まで（列ごとの行列式の個数ぶん）この選び方による。`regroupEquiv`（:303）は同じ添字の集まりを具体的な並べ替えで書いているのに、こちらは選択。

直し方の案：`FirstFactorIndex j` と `AddedIndex j` の定義から具体的な全単射を書く（両辺とも W_j・E^{3m−j}・W♭ を含み、残りは 2m+ (m−…) の数合わせ）。または「全単射は何でもよい」ことを主張にする。

確かさ：定義はコードで確かめた。「符号まで依存する」は行列式の性質からの推測で、下流で符号が効くかは確かめていない。

#### B-8 〔docstring と中身〕定義に、もとの存在定理の docstring がそのまま付いている

| 場所 | 定義の中身 | docstring が言っていること |
|---|---|---|
| LineCoordinates:146 `singleColumnUnit` | 部分集合 S の単位列 | 「F が小行列式の和なら F は toPoly ξ で、ノルムは…」（定理） |
| LineCoordinates:149–151 `singleColumnCoefficients` | 係数ベクトル | docstring と def の間に空行 |
| LineCoordinates:725 `stackedMinorDegree` | 次数の式 | 「次数 d と整数 H があって…」（定理全体） |
| LineCoordinates:730 `stackedMinorDenominator` | フック数 | 「`stackedMinorDegreeAndDenominator` の分母」（その名の宣言は無い） |
| ThetaKernelEstimates:505 `averagedKernelDatum` | 一行の平均 | 17 行の定理（「ある Ψ が…」） |
| GluedLattices:397 `reducedInverseLattice` | 点 γ の構成 | 「…なら、ある divided lattice が…」 |
| GluedLattices:891 `gluingChangeMatrix` | ブロック行列 | 「…なら、ある整行列 C が…」 |
| ProductsSpan:228 `paddedMinorLocalDegree` | 一つの素点での次数 | 「paddedMinorProd は b^{3/2} 以下の次数の斉次式」 |
| DeterminantProducts:59 `detFromColsFactors` | (行列, スカラー) の組 | 短いが、何の行列と何のスカラーかは `_spec` を見ないと分からない |

さらに、ファイル冒頭の「Main results」に実在しない名前：LineCoordinates:29 `New.Data.stackedMinorDegreeAndDenominator`（あるのは `…_spec` と二つの def。FirstFactors.lean:111 も同じ名前を引く）。ThetaKernelEstimates:23 は `New.Rows.averagedKernelDatum` を「…の誤差が小さい」と定理として紹介している（定理は `averagedKernelDatum_spec`）。

直し方の案：定義の docstring は「何であるか」（式の言い換え）にし、定理の文は `_spec` 側（または名前を付け直した定理）に移す。

確かさ：コードを読んで確かめた。

#### B-9 〔F5〕同じ対象に名前が無い／二つある

1. **P_V に名前が無い**：`inFirstCols (stackedDetProd (posEquiv j) (constantRows j i Y))` を含む行が LineCoordinates に 10 行（:341、:565、:599、:613、:641、:648、:693 ほか）、FirstFactors に 4 行。docstring は P_V と呼んでいる。→ 定義にする。
2. **W̃（詰め物をした W_j）**：`paddedSpace j`（ProductsSpan:400）と同じ式が ExchangeData.lean の `choiceFn` の中に書き下してある（`(D.spaceW j).sum ((stdSpace D.E (Fin j)).neg.sum (stdSpace D.E (Fin (2 * D.m + (D.m - j)))))`）。→ `paddedSpace` を ExchangeData に移して使う。
3. **ϖ² の法**：`O.chosenModulusSq`（GluedLattices:77）＝`S.levelModulus 2 false`、`D.untwistedModulus 2`（ExchangeData:161）＝`twistModulus one 2 false`＝同じもの。ϖ²Q は `levelModulus 2` と `D.twistModulus ϑ 2`。
4. **還元 O/ϖ²Q → O/ϖ²**：`reduceToChosenModulusSq`（GluedLattices:107）と `forgetTwist ϑ`（LineCoordinates:345、中身は `reduceToChosenModulusSq`）。
5. **E^{3m−j}**：`Fin (2 * D.m + (D.m - j))` が `PadIndex`（ExchangeData:220）、`AddedIndex`（LineCoordinates:299）、`paddedSpace`（ProductsSpan:401）に生で出る。
6. **V° 側の指標** `upsilonU1 ^ (D.m / 2 - j : ℤ)`：ProductsSpan:740、:841、GluingMaps:383、:427、:958 に生で出る。V″ 側は `firstFactorChar` という名前がある。
7. **`thetaKernelPairing` の一項**（ProductsSpan:739–744）と同じ式が GluingMaps.lean:427–430 の証明の中で `θ` として書き直されている。
8. **「τ に高さ h の列が一本」の重み** `Pi.single τ (Pi.single h 1)`：LineCoordinates に 8 行（:132、:153、:155、:165、:171、:186、:233、:492）。名前が無い。
9. **DetIndex の列の高さ**：`hasWeightNormSqLeIf_stackedDet` の仮定（:488–490）に `Sum.elim (fun x ↦ x.fst) (fun _ ↦ D.posRank j) l = h` と生で書く。`DetIndex.height` のような関数が無い。

確かさ：1–6、8、9 はコードで確かめた。7 は二つの式を見比べた（項ごとの一致は目で確認、定義的に等しいかは試していない）。

#### B-10 〔F4・F5〕同じ仮定の束が何度もくり返される（名前付きの述語にできる）

- ThetaKernelEstimates の重みの組の仮定 7 本 `h_rank, ho, hu_dom, hu'_dom, hu_gap, hu'_gap, hu_le`：:818、:868、:913、:994 の 4 定理にそのまま、4–5 本の部分集合が :742、:774、:800、:897 に。ProductsSpan:346 `flatKernelWeight_antiholomorphicWeight_bounds` は、この束を (u₁, u₃) について 5 連言で出す補題。→「(u, u′) は許される重みの組」という述語（順序 o、優、ギャップ、u の上界）。
- 離れの尺度の仮定 `(c, hc_ne, m, hm_pos, hm)`：ThetaKernelEstimates:327、:351、:372、:511 の 4 か所。`hm : ∀ w, m * ‖Φ w c‖ ≤ √(2π Im Φ_w(j)) * V.firstMinimum`。→「c 倍した格子の点は m 離れている」という述語か、m を c と λ から定める定義。
- `norm_apply_one_le_of_forall_isPeak` の docstring 自身が「D のうち使うのは E、Φ、t、b、n_* だけ」と書いている（:979–981）。:643 以降の `New.Data` の補題は b・t・n_* と「b は t に比べて十分大きい」だけに依る。→ D から切り離し、要る不等式（`eight_mul_pow_mul_two_pow_le` :647、`two_pow_mul_pow_f_le_b_pow_nStar` :665）を仮定に。

確かさ：コードを読んで確かめた（「D から切り離せる」は主張の形からの判断で、証明の中の `D.le_of_hasLogBound` の使われ方までは追っていない）。

#### B-11 〔F4〕構造体の内訳

- `DividedSplitting N m a O z`（GluedLattices:139）：フィールド 5（`extends ε` を 1 と数える）。選ぶもの 3（`ε`、`fixedEmb`、`dividedEmb`）、条件 2（`equiv_inl_fixedEmb`、`hasColumnsBelow`）。`hasColumnsBelow` は図形 `colsPlus`／`colsMinus` に高さ #N ≤ h < #n の列が無いという条件で、添字の分割とは別の話（使うのは GluedForms.lean:598）。`dividedEmb` は像の濃度（＝#a）しか使われていないように見える（:611 と GluedForms:596 `#(univ.map V.dividedEmb)`）。型の引数 `z : r ↪ m` は構造体の外。
- `DividedLattice O`（:304）：フィールド 3。選ぶもの 1（`point`）、条件 2。docstring は「格子 γ𝒪ⁿ」だが、中身は点 γ（同じ格子を与える別の γ は別の項）。`weilScalar`（:321）は γ の行列式に依る。
- `IsGlued V s L`（:595）：フィールド 3、すべて条件。一つ目は B-5、三つ目は `∃ K`（名無しの可逆行列。`clearStackOverGenScalar` で式になっているのに構造体では ∃）。
- `IsSmallSpecialization j Y φ z`（LineCoordinates:471）：フィールド 2（どちらも「≤ M⁴」）。同じ二つの仮定を `weylNormSq_comp_eval_stackedDetProdCoords_le`（:624–625）は平たく書き直している。この構造体は `HasWeightNormSqLeIf` の条件 p に渡すためだけにある（B-3 を直せば要らない）。
- `IsHomogeneousOverEntries j Y d Q`（:711）：フィールド 2（斉次、係数の環）。使うのは `stackedMinorDegreeAndDenominator_spec` だけ。

確かさ：コードを読んで確かめた（`dividedEmb` の使われ方は grep で見た範囲）。

#### B-12 〔F5〕ほぼ同じ主張が複数

- `card_detIndex`（LineCoordinates:436）＝ `card_detIndex_eq_sum`（:405）∧ `card_detIndex_le`（:426）。三つとも使われている（GluingMaps、LineCoordinates、FirstFactors）。
- `integral_norm_holMinorsPi_mul_pow_le`（ThetaKernelEstimates:818）の結論の前二つは `integral_norm_holMinorsPi_sq_pos`（:800）と `integrable_norm_holMinorsPi_mul_pow`（:774）そのもの。
- `tsum_inv_norm_realCoord_pow_le`（:372）の結論の一つ目は `le_norm_realCoord`（:327）。
- LineCoordinates の `toPoly_stackedDetProdCoords`（:637）、`toPoly_comp_eval_stackedDetProdCoords`（:608）、`comp_eval_stackedDetProdCoords_eq_of_toPoly_eq`（:594）は「P_V の座標が ζ」を三通りに言ったもの。
- 斉次性の書き方が三つ：`aeval (c • X) Q = c ^ d • Q`（c ≠ 0 の複素数、LineCoordinates:659、:714）、`eval (c • x) P = c ^ d * eval x P`（c 実数、ThetaKernelEstimates:94、:522、ProductsSpan:122、:238）。Mathlib の `IsHomogeneous` は使っていない。
- 次数の式 `∑ τ, ∑ h ∈ range N, (N - h) * colsPlus τ h` が `aeval_smul_X_stackedDetProdCoords`（:661–662）と `stackedMinorDegree`（:727）に二度。前者は後者の名前で書ける。

確かさ：コードを読んで確かめた。

#### B-13 〔F7〕連言でまとめた定理・`_and_` の名前

ProductsSpan：`negIndex_posRowIndex_injective_and_padSigns`（:94、4 つ）、`polyMatrixCoeff_paddedMinorProd_ne_zero_and_bounded`（:200、≠0 と ∃ B）、`paddedMinorDegree_spec`（:236、上界と斉次性）、`flatKernelWeight_antiholomorphicWeight_bounds`（:346、5 つ）、`card_carrierIndex_le_and_card_sum_padIndex_le`（:548）。
ThetaKernelEstimates：`hasLargeGap_and_dsCoeff_eq_holMinors`（:700）、`integrable_tail_and_integral_le`（:715）、`tsum_inv_norm_realCoord_pow_le`（:372、3 つ）、`integral_norm_holMinorsPi_mul_pow_le`（:818、3 つ）。
LineCoordinates：`singleColumnCoefficients_spec`（:159）、`completedColumnCoeffs_spec`（:228）、`stackedMinorDegreeAndDenominator_spec`（:735、4 つ）。
GluedLattices：`stackOverGenScalarFactors_spec`（:790、3 つ）。

主張が `let … ` で始まり結論が `f.2.2.1` のような射影になるもの（:793–797、DeterminantProducts:70–71）は特に読みにくい。直し方：性質ごとの補題に分け、名前で何の性質かを言う。

確かさ：コードを読んで確かめた。

#### B-14 〔F2〕名無しの定数・関数が ∃ で出る

- `exists_choiceFn_approx`（ProductsSpan:615）：`∃ F₀ C`。F₀ は証明の中で式（∫ φ°(g₁h′) c_P(h′, ιh) m_{u₁}(h′) dh′）、C = 2‖φ°(g₁)‖ B b^{n_*} J。ただし g₁（担体のピーク）と B が ∃ から来るので、F₀ を定義にするには g₁ を先に選ぶ必要がある。
- `exists_isPeak_carrierForm`（:381）：`∃ g₁`。
- `polyMatrixCoeff_paddedMinorProd_ne_zero_and_bounded`（:200）：`∃ B`。
- `exists_sum_choiceFn_eq_integral`（:431）：`∃ c : ChoiceIndex j → ℂ`（Ψ のフーリエ係数のはずだが、主張からは分からない）。
- `IsGlued.exists_cols_eq_zero`（GluedLattices:610）：`∃ K`。
- `∃ c ≠ 0, ∀ ϑ, …` の形そのものは担当の 5 ファイルには無かった（FirstFactors の `leftSideSeriesScale` が既に式になっている）。

直し方の案：`exists_choiceFn_approx` は「g₁ がピークで λ₁(g₁) ≥ … なら、`F₀ g₁` について…」と g₁ を引数にすれば、F₀ が定義になり、F₀(1) = J φ°(g₁) c_P(1,1) が補題として読める。

確かさ：コードを読んで確かめた（c がフーリエ係数だというのは推測）。

#### B-15 〔F6〕同じ記号・語が別の意味

| 記号 | 意味 1 | 意味 2（以降） |
|---|---|---|
| ζ | LineCoordinates：多項式写像（`stackedDetProdCoords`） | ProductsSpan:736, 798, 875：V° 上の形式。LineCoordinates:783 では証明中のベクトル |
| Y | LineCoordinates：W♭ の短い基底の行列 | GluedLattices：合同群の元、またはその元 −1（:568 では 1+Y の Y）。DeterminantProducts:101：行列 |
| γ | GluedLattices：格子の行列 | ProductsSpan・ThetaKernelEstimates：指標の重み。DeterminantProducts:101：定数 |
| m | `D.m` | GluedLattices：V° の添字の型。ThetaKernelEstimates:328 ほか：離れの下界（実数）。m_u：基本関数 |
| N | GluedLattices・DeterminantProducts：V″（行）の添字の型 | ThetaKernelEstimates:202：different に入る自然数。ProductsSpan:382：水準 `N : 𝓞 E`。LineCoordinates:558, 726：個数 |
| M | `D.M` | DeterminantProducts：定数行列の族 `M τ k`。ThetaKernelEstimates:918：\|W\| の上界 |
| b | `D.b` | GluedLattices:253：`b : AutChar E`。LineCoordinates:60：ノルムの上界。列の添字 |
| Φ | DeterminantProducts・LineCoordinates 前半：添字の型（変数） | `D.Φ`：無限素点の集合。`Φ τ`：埋め込み |
| V | GluedLattices：`DividedSplitting` の項 | ThetaKernelEstimates・ProductsSpan:119：空間。DeterminantProducts:61：GL の元 |
| K | ThetaKernelEstimates：正則関数 K, K₀ | GluedLattices:610：可逆行列。docstring の 𝖪：核 |
| F | ProductsSpan 後半：良い形式 | ProductsSpan 冒頭の説明では良い形式は y（:13–20）、F は 𝖥_i の結合。ThetaKernelEstimates：正則関数 |
| u, u′ | ThetaKernelEstimates：重みの組 | 同ファイル :304, :457：実点。ProductsSpan では u₁, u₂, u₃, u, u° |
| L | GluedLattices：`DividedLattice` | DeterminantProducts：列の添字の型。ThetaKernelEstimates:648：自然数、:540：集合 |
| c | 定数 | LineCoordinates:377：U(E^{3m}) の点。ThetaKernelEstimates:328：E の元 |

`FirstFactorIndex j` の呼び名が三つ：V″（LineCoordinates:10、ExchangeData:222）、W′（LineCoordinates:302、ExchangeData:222）、W̃ ⊕ W♭ で階数 n″（ProductsSpan:285）。
`D.CarrierIndex`（2m ⊕ m）は符号 (2m, m) の S の添字（ProductsSpan）であり、定符号 E^{3m} の添字でもある（LineCoordinates:302、:377 `stdLevel D.E D.CarrierIndex`）。

ThetaKernelEstimates の (u, u′) は二度別の重みで使われる：`exists_choiceFn_approx` では (u₃, u₁) = (`antiholomorphicWeight j`, `flatKernelWeight D`)、最後の定理では (`conjHolomorphicWeight j`, `kernelWeight j`)。

確かさ：コードを読んで確かめた。

#### B-16 〔F6〕名前が中身を表さない

- ファイル名 `LineCoordinates`：「Line」に当たる対象が無い（0.4）。中身は ζ の定義・Ψ^add・Υ と、ζ のノルム・次数・分母。
- `leftSideSeries`（LineCoordinates:371）：docstring は「級数 Υ」。何の左辺かは名前から分からない。`addedDatum`＝Ψ^add、`stackedDetProdCoords`＝ζ、`choiceFn`＝𝖥_i も同じ。
- `flatKernelWeight`／`holomorphicWeight`／`antiholomorphicWeight`（ProductsSpan:269、:279、:286）：docstring では u₁、u₂+μ₁⁺、u₃。「holomorphic weight」という一般的な名前が、c_P(·,1) の正則因子の重みという特定のものを指す。別に `conjHolomorphicWeight`、`kernelWeight` もある。
- `DividedLattice`：中身は点 γ（B-11）。`DividedSplitting`：「divided」は `dividedEmb`（格子を細かくする方向）から来ているが、構造体の主な中身は添字の分割。
- `genResidue (_ : DividedSplitting …)`（GluedLattices:188）、`congruenceGroup V`（:505）：V を引数にとるが O（と r）にしか依らない。docstring が「記法 `V.genResidue` のため」と書いている。
- `inFirstCols`、`firstColsCoord`：最初の p 列が何か（W_j の正の基底ベクトルの変数 X）は使う側でしか分からない。
- GluedLattices に `kernelVector`、`kernelClassSum`、`rowFixingLevel`（:259–286）が入っている。格子の話ではなく、V°・V″ のテータ核の束ね方。使う先は GluedForms、GluingMaps、ThreeExchanges、FalseLifts。
- LineCoordinates の前半（:52–265）は Weyl 加群のノルムの一般論（`New` 名前空間、`SemiInvariantNorm`）。DeterminantProducts の前半（:43–105）は別の用途（ExplicitMatching）。
- 名前空間：一般の補題が `New.Rows`（`firstMinimum_mul_le_hom`、`averagedKernelDatum`）、b と t だけに依る評価が `New.Data` にある。

確かさ：コードを読んで確かめた。「Line の由来」は分からなかった。

#### B-17 〔F3〕Bool・if・Sum で場合を選んでいる

- `levelModulus c false`（Lib/General/Algebra/LevelModulus.lean:74、`(b := true)`）：ϖ^c か ϖ^c·Q かを Bool で選ぶ。GluedLattices:78、:101、:153、:157、:170 と ExchangeData:161 に `false` が生で出る。docstring が毎回「`false` は twist の素点を除く」と説明している（:167）。定義は Lib（対象外）だが、New 側に `chosenModulus c` のような名前を置けば `false` は消える（`chosenModulusSq` は c = 2 だけ）。
- `constantRows`（LineCoordinates:321）：`⊕ᵥ` で列の種類（高さ < r₊／高さ = r₊）を分け、前者の中で `if ha : h + a < posRank`。後者は `fromCols 0 (fromCols 0 (fromCols (…) 0))` で W♭ のブロックを指す。ブロックの名前が無い。
- `DetIndex`（ExchangeData）が `(Σ h : Fin r₊, Fin (colsPlus τ h)) ⊕ Fin Δ′` と、高さ r₊ の列だけ別扱い。一方 `card_detIndex_eq_sum`（:405）は `∑ h ∈ range (card V″), colsPlus τ h` で一様に数える。高さを返す関数が無い（B-9-9）。
- `glueMatrix`／`gluingChangeMatrix` の対角 `if i ∈ range z then … else …`（GluedLattices:655、:894）。
- `blockNormalizer` の `if … else 1`（B-5）。

確かさ：コードを読んで確かめた。

#### B-18 〔F8〕数の型の行き来

- `(↑(D.M ^ 9) : ℝ) ^ (12 * D.m + 1)`（LineCoordinates:453、:494、:566、:627）：ℕ で 9 乗してから ℝ へ。仮定は `‖…‖ ≤ D.M ^ 4`（ℝ へのキャストの後で 4 乗）。
- b：`D.b : ℝ`（= exp logB）と `D.natB : ℕ`（LineCoordinates:427）。`hd : d ≤ D.b * √D.b`（ProductsSpan:123、ℕ ≤ ℝ）、`paddedMinorDegree j ≤ D.b * √D.b`（:237）。docstring は b^{3/2}。
- 尖点のしきい：`(√(5 * D.b * D.b ^ 23))⁻¹`（docstring は (5b²⁴)^{−1/2}）、`(√(5 * D.b * √D.b))⁻¹`、`(D.b ^ 13)⁻¹`、`(D.b ^ (20 * nStar D))⁻¹`。逆数・平方根の書き方が docstring と違う。
- 重み：`u : D.Φ → n → ℤ`、上界は `|(u τ i : ℝ)| ≤ 5 * D.b`。`flatKernelWeight` などは ℕ（`reducedHalfGap`、`card`）から ℤ へ。`(fun w ↦ D.m - card (DetIndex j w))` は ℤ の引き算（ProductsSpan:300）。
- `H : ℤ`（`stackedMinorDenominator`）と `H ≤ (d ^ d) ^ 3`（d : ℕ）。
- `eight_mul_pow_mul_two_pow_le`（ThetaKernelEstimates:647）：`(L : ℝ) ≤ 2 * (5 * D.b) + D.t`。
- `AddedIndex` の `Fin (2 * D.m + (D.m - j))`：ℕ の引き算（j ≤ m のとき 3m − j）。
- `upsilonU1 ^ (D.m / 2 - j : ℤ)`（ProductsSpan:740）：ℤ の式の中の `/ 2`。

確かさ：コードを読んで確かめた（`D.m / 2` が ℕ の割り算か ℤ の割り算かは確かめていない）。

#### B-19 〔その他〕`IsGlued` の docstring と三つ目のフィールド

場所：GluedLattices:592–594 と :610–612。docstring は「γ⁻¹ は、V″ の適当な基底のうち `dividedEmb` の添字以外のベクトルの上で、選んだ素点で整」。フィールドは「ある可逆 K で、`genResidue * ((ϖγ⁻¹ の V″ の列) * K) x y = 0`（y ∉ `dividedEmb` の像）」。合っているが、(a) 基底の変換 K が ∃、(b)「整」が「ϖ を掛けて 0」（B-6）、(c) `y ∉ univ.map V.dividedEmb` と別の所の `y ∉ range V.dividedEmb`（:855、:876）で書き方が二通り。

確かさ：コードを読んで確かめた。

#### B-20 〔その他〕ProductsSpan の小さい補題が証明の数合わせ

`inv_pow_twenty_mul_pow_nStar`（:525、b^{−20n_*} b^{n_*} = b^{−19n_*}）、`inv_pow_le_firstMinimum_mul`（:534）、`card_carrierIndex_le_and_card_sum_padIndex_le`（:548）、ThetaKernelEstimates の `eight_mul_pow_mul_two_pow_le`（:647）、`two_pow_mul_pow_f_le_b_pow_nStar`（:665）、`two_mul_card_pow_three_le_nStar`（:684）、`eight_mul_card_sq_lt`（:690）。どれも一度しか使われない数の不等式で、名前が式の読み上げ。B-1 のように定数に名前をつければ、「誤差の大きさ × 積分の定数 < 1」の形の補題にまとまる。

確かさ：`inv_pow_twenty_mul_pow_nStar` が ProductsSpan の中で一度だけ使われることは grep で確かめた。ほかは宣言を読んだだけ。

---

### 2. 読んだ範囲

- DeterminantProducts.lean：全部の主張を読んだ（写し全文）。証明は読んでいない。
- LineCoordinates.lean：全部の主張を読んだ。証明は `prod_sum_norm_sq_le_M_pow`、`HasWeightNormSqLe.mul`、`comp_eval_…_eq_of_toPoly_eq`、`weylNormSq_comp_eval_…_le`、`stackedMinorDegreeAndDenominator_spec` を元ファイルで読んだ。
- ProductsSpan.lean：全部の主張を読んだ。証明は `averagedKernelDatum_error_le`、`exists_isPeak_carrierForm`、`exists_choiceFn_approx`、`eq_zero_of_integral_choiceFn_thetaKernelPairing` を読んだ。`exists_sum_choiceFn_eq_integral`、`integral_mul_sum_choiceFn_eq_zero` の証明は読んでいない。
- ThetaKernelEstimates.lean：全部の主張を読んだ。証明は `averagedKernelDatum_spec`、`norm_apply_one_le_of_forall_isPeak` を読んだ。
- GluedLattices.lean：全部の主張を読んだ。証明は `exists_isGlued`、`IsGlued.indicator_eq_sum` を読み、`reducedInverseLattice` は写しに本体が出ている。
- 担当外で確かめたもの：ExchangeData.lean の添字と `choiceFn`・`paddedMinorProd`・`DetIndex`、GluingMaps.lean:210–231 と :415–430、GluedForms.lean:594–598、FirstFactors.lean:405–424 と :662–700、Lib の `IsPeak.le_firstMinimum` の主張、`levelModulus` の定義行。

---

# C 節：偽の持ち上げ（下請けの調査役の報告）


対象：`New/OneLift/FalseLifts/` の `BottomOfTower.lean`（1592 行）、`HyperbolicPlaneStep.lean`（486 行）、`PeriodsOfFalseLifts.lean`（788 行）。
読み方：証明を省いた写し 3 本を最初から最後まで読んだ。証明本体は 3 か所だけ元ファイルで見た（`HyperbolicPlaneStep.lean:399-424`、`:443-485`、`PeriodsOfFalseLifts.lean:137-188`）。担当外では定義の確認だけをした（`UpperBound/Objects/AuxiliaryPair.lean:160-430, 690-720`、`OneLift/TestedForms.lean:8-50, 378-450, 596-645`、`Lib/Weil/Periods/DescentVanishing.lean:65-73`、`Lib/LocalGL/Green/TauFunctions.lean:152-157`、`OneLift/ComparisonOperator/GluingMaps.lean:843-895`、`GluedLattices.lean:136-150, 300-312`）。

---

### 1. 筋のまとめ

#### 1.1 偽の持ち上げの定義（担当外。定義を読んで確かめた）

- 降下対 `O : DescentPair E r n` は、階数 r の空間 `W = O.W`、定符号の `V = I_n = stdSpace E n`（r < n）、二組の分裂有限素点（「選んだ素点」M = `O.chosenPlace`、「ひねりの素点」Q = `O.twistPlace`、合わせて `O.places`）、各素点の剰余体の指標 `O.tamePart w` を持つ。`O.FormV` はその重さ・レベル・指標の代数的形式の空間。
- `O.heckePolyOnForms hw hS X`（`AuxiliaryPair.lean:383`）は H_w(X) = Σ (−X)^i q^{i(i−1)/2} T_{w,i}。
- `O.liftHeckeRoot w`（`AuxiliaryPair.lean:413`）は `(O.charW.frobValue r w * w.q ^ (O.rankDiff - 1))⁻¹`、絶対値 q^{1−n+r/2}。
- `O.HasLiftHeckePolynomial y z`（`AuxiliaryPair.lean:419`）：レベル外のすべての分裂素点 w で、y のヘッケ多項式が
  `∏_{l<n−r} (1 − q^l ν T) · H_{z(w)}(q^{n−r} ν T / ν')`（ν, ν' は `charW`, `charV` の `frobValue`）。
  W 上の固有値 z を持つ形式のテータ持ち上げが持つはずの形。第一因子は l = n−r−1 の所で T = (ν q^{n−r−1})⁻¹ = `liftHeckeRoot w` を根に持つ（定義の式を見比べた結論。Lean の補題としては確かめていない）。つまり「本当の持ち上げは H_w(liftHeckeRoot w) で消える」。
- `O.falseLiftsAt hw hS e₀ Z`（`TestedForms.lean:400`）＝ `(e₀ の像) ⊓ ker H_w(liftHeckeRoot w) ⊓ Z`。Z は使う所で「持ち上げの空間の直交補空間」（`(D.goodLift ϑ j).rangeᗮ`）または「降下の核」（`O.normalizedDescent.ker`）。
- `O.IsOrthogonalToFalseLifts e₀ Z y`（`TestedForms.lean:407`）＝ レベル外のすべての分裂素点 w について `y ∈ (O.falseLiftsAt hw hS e₀ Z)ᗮ`。

#### 1.2 なぜ除く必要があるか（`TestedForms.lean` の docstring と補題の主張から）

持ち上げの空間 Z は「e₀ の像にあり H_w(X_*) で消える」。同じ二条件をみたすのに Z に直交する形式が偽の持ち上げ。`mem_sup_ker_sup_range_of_isOrthogonalToFalseLifts`（`TestedForms.lean:607`）は、偽の持ち上げに直交する y が `Z ⊔ ker e₀ ⊔ range H_w(X_*)` に入ることを言い、`normSqAt_starProjection_le`（`:632`）はそこから「Z への射影がどの σ でもノルムを増やさない」を出す。つまりヘッケ多項式と e₀ だけでは持ち上げと区別できない成分が偽の持ち上げで、試験形式の側（`IsTestForm`）にそれへの直交を課す。その条件が実際の試験形式（テータ核から作る点形式・積形式）で成り立つことを示すのが担当の 3 ファイル：偽の持ち上げはテータ核との周期が 0。（「なぜ」の部分は docstring と主張からの読み取り。）

#### 1.3 降下の塔の形

`DescentsVanish W V a S Y`（`Lib/Weil/Periods/DescentVanishing.lean:71`）：
`∀ f, projOn (W.hom V) S f = f → lift (pairThetaKer W V a 1).swap f Y = 0`。
S とその共役の上で真空であるデータ f すべてについて、g ↦ ∫ θ_f(g,h) Y(h) dh が 0。

1. **塔の底**（`BottomOfTower.lean:1567` `DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate`）
   仮定：Q で χ_w ≠ 1、`O.HyperplaneSumsAnnihilate y`、すべての多項式 P について `BlockDescentVanishes u P y`（データ v_P ⊗ Ψ_bl ⊗ vac での降下が 0）。
   結論：`DescentsVanish O.W (stdSpace E n) O.charW O.places.conjClosureᶜ (star (algFormCoeff 1 u y.val))`。
   つまり「有限部分がブロックデータ一つ」から「`O.places` と共役の外で真空なすべてのデータ」へ。
   証明の筋（主張から）：各点 z の小さい類の指示関数に帰着（`IsSchwartzBruhat.mem_of_eventually_coset`）。z がすべての素点で「整なブロック比」を持つなら、指示関数のレベル群での平均が Ψ_bl(·A) の定数倍（`eq_smul_translatedBlockFn`、`eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio`）。持たない素点があれば零化する行 l が取れ（`exists_isAnnihilatingRow_of_not_hasIntegralBlockRatio`）、行のずらし `rowShear` が z の成分を固定しつつ y に `blockAction` で働き、その和が 0（`sum_blockAction_eq_zero`、`descentPairing_eq_zero_of_not_hasIntegralBlockRatio`）。
2. **双曲平面の一段**（`HyperbolicPlaneStep.lean:443` `SiegelWeil.descentsVanish_add_planes`）
   `DescentsVanish W V a A.conjClosureᶜ Y` から `DescentsVanish W' V (a * upsilonU1 ^ card p) A.conjClosureᶜ Y` へ。W' = W ⊕ ℍ^{card p}（`D : W'.Splitting W p`）。指標は平面一枚ごとに `upsilonU1` 倍。
   必要なもの：Y が保型、レベル外の分裂素点 w で球的、`heckePolyOp … X Y = 0`、`‖X‖ = (√q^r · q^{n−r−1})⁻¹`、`2r + 2·card p + 3 < n`。
   一枚ずつの帰納（証明を読んだ）：(i) 零項は下の段の降下なので 0（`DescentsVanish.integral_homSlice_eq_zero`）、(ii) 残りは有界（`exists_norm_theta_sub_zeroTerm_le` → `DescentsVanish.bddAbove_lift`）、(iii) W' への降下 F はヘッケ方程式を受け継ぐ（`lift_eq_zero_of_heckePolyOp_eq_zero` の中で `qPochhammer q k X₀ • H_w(X') F = 0`）、(iv) 有界で球的で「根が小さすぎる」ので F = 0（`eq_zero_of_heckePolyOp_eq_zero`：`q^(card m + 1) * ‖X‖ ≤ 1`）。
3. **周期**（`PeriodsOfFalseLifts.lean`）
   - `Rows.lift_polyVector_blockDatum_eq_zero`（:85）：`O.normalizedDescent Ξ = 0` から、最高ウェイトベクトルでの係数について全多項式 P で底の仮定 `BlockDescentVanishes` が出る。
   - `Rows.descentsVanish_hyperbolicSum`（:131）：底＋一段をつないで `DescentsVanish (hyperbolicSum N O.W) (stdSpace E n) (O.charW * upsilonU1 ^ card N) O.places.conjClosureᶜ (star (algFormCoeff 1 (gramForm ζ) Ξ.val))`、すべての ζ で（最高ベクトルで示し、実点の平行移動で張る）。
   - `Rows.integral_conj_pairTheta_mul_algFormCoeff_eq_zero`（:238）：I_n = I_N ⊕ I_l（`ε : N ⊕ l ≃ n`）について、U(I_l) の商の上で「(W, I_l) の共役テータ核 × Ξ の行列係数」の積分が 0。塔の高さ（双曲平面の枚数）と切り離すブロック I_N の階数が同じ `N`。
   - **最終的な主張** `Rows.stdClassSum_gramForm_eq_zero`（:341）：ϑ の各座標が共役テータ核の定数倍（`h_kernels`）、C が実点について同変な共役線形写像のとき、`f h := gramForm (C (ϑ h)) (Ξ (U.block ε (h₁, h) * x))` は有理点で左不変で、f を固定する任意のレベル K で `stdClassSum K f = 0`。
   - 派生：`stdClassSum_gramForm_kernelVector_eq_zero`（:419、ϑ = `kernelVector`）、`stdClassSum_gramForm_eq_zero_of_rank_one`（:539、W が直線。仮定が `falseLiftsAt` の形）、`stdClassSum_period_eq_zero`（:637、点形式）、`DividedSplitting.stdClassSum_inner_productForm_eq_zero`（:738、積形式）。

#### 1.4 依存の流れ（主な定理）

```
BottomOfTower
  exists_isAnnihilatingRow_of_not_hasIntegralBlockRatio ─┐
  sum_blockAction_eq_zero, singleShearLevel_spec ────────┼→ descentPairing_eq_zero_of_not_hasIntegralBlockRatio ─┐
  translatedBlockLevel_spec → eq_smul_translatedBlockFn ─┐                                                       │
  blockDatumPhase_spec → descentPairing_translatedBlockFn_eq_zero ┼→ eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio ┤
  finiteOrbitMean_spec, descentPairing_levelTranslate ───┘                                                       │
  IsSchwartzBruhat.mem_of_eventually_coset ──────────────────────────────────────────────────────────────────────┴→ descentsVanish_of_hyperplaneSumsAnnihilate

HyperbolicPlaneStep
  integral_homSlice_eq_zero ─┐
  exists_col_k_mem_latticeBall, subspaceMean_theta_sub_zeroTerm_eq_zero, theta_sub_zeroTerm_rho_ratMap
     → exists_norm_theta_sub_zeroTerm_le ─┴→ DescentsVanish.bddAbove_lift ─┐
  qPochhammer_ne_zero, norm_frobValue, eq_zero_of_heckePolyOp_eq_zero → lift_eq_zero_of_heckePolyOp_eq_zero ─┴→ descentsVanish_add_planes

PeriodsOfFalseLifts
  lift_polyVector_blockDatum_eq_zero + [底] + [一段] → descentsVanish_hyperbolicSum
     → integral_conj_pairTheta_mul_algFormCoeff_eq_zero（＋ Lib の integral_blockEmb_eq_zero_of_descentsVanish）
     → stdClassSum_gramForm_eq_zero
         ├→ stdClassSum_gramForm_kernelVector_eq_zero → stdClassSum_period_eq_zero（＋ algFormRep_conj_block_apply_eq_self）
         │                                            → DividedSplitting.stdClassSum_inner_productForm_eq_zero（＋ DividedSplitting.algFormRep_conj_block_eq_self）
         ├→ stdClassSum_gramForm_eq_zero_of_rank_one（＋ hyperplaneSum_apply_eq_zero_of_rank_one）
         └→（担当外）GluingMaps.stdClassSum_gramForm_eq_zero_of_mem_falseLiftsAt
```
（矢印のうち `descentsVanish_hyperbolicSum`、`descentsVanish_add_planes`、`lift_eq_zero_of_heckePolyOp_eq_zero` は証明を読んで確かめた。ほかは grep での呼び出し関係とファイル頭の説明から。BottomOfTower 内部の矢印は主張と docstring からの推測を含む。）

---

### 2. 候補（重要な順）

#### C-1 「偽の持ち上げ」の仮定の束が 7 つの主張に毎回ばらで書かれ、定義 `falseLiftsAt` とは別の形になっている
- 型：F5、F6、F4（束ねる述語が無い）
- 場所：`FalseLifts/PeriodsOfFalseLifts.lean:131`（`descentsVanish_hyperbolicSum`）、`:238`、`:341`、`:419`、`:637`、`:738`。同じ束の rank one 版が `:539`。
- 何が起きているか：どの主張も次の 9 個を並べる。
  `(hO_fits : O.FitsParams l₀) (h_twist : ∀ i, O.tamePart (O.twistPlace i) ≠ 1) {Ξ} (h_reflect : O.HyperplaneSumsAnnihilate Ξ) (hθ : O.normalizedDescent Ξ = 0) {w} {hw : star w ≠ w} {hw_off : w ∉ O.places.conjClosure} (h_hecke : O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w) Ξ = 0) (h_rank : 2 * card r + 2 * card N + 3 < card n)`。
  `:229` の docstring は「A false lift is here an algebraic form Ξ … with three properties」と言うが、正式な定義 `falseLiftsAt`（`TestedForms.lean:400`）は「e₀ の像 ⊓ ker H_w ⊓ Z」で、第一条件が「e₀ の像」（こちらは `HyperplaneSumsAnnihilate`）。二つをつなぐのは rank one では `hyperplaneSum_apply_eq_zero_of_rank_one`（`:511`）、一般の階数では担当外の `GluingMaps.lean:890` の `hyperplaneSum_apply_eq_zero`。つまり「偽の持ち上げ」が二つの意味で使われ、このファイルの主定理は定義より弱い仮定（超平面和で消える）で述べられている。
- どう直せそうか：`O.IsKilledByDescentAndHecke Ξ`（仮の名）のような述語か小さい構造体に「超平面和で消える／降下で消える／ある w で H_w(liftHeckeRoot w) で消える」の三つをまとめ、`falseLiftsAt … normalizedDescent.ker` の元がそれをみたす補題を一つ置く。7 つの主張は「Ξ がこの述語をみたす」の一語になる。`hw`、`hw_off` が波括弧の暗黙引数になっているのも、述語の中に存在として入れれば消える。
- 確かさ：コードを読んで確かめた（主張 7 本と `falseLiftsAt` の定義、`GluingMaps.lean:886-893` の使い方）。

#### C-2 `2 * card r + 2 * card N + 3 < card n` と `‖X‖ = (√q^r · q^(n−r−1))⁻¹` が直書き。出どころは一段の二つの大きさの条件
- 型：F1
- 場所：`FalseLifts/HyperbolicPlaneStep.lean:448, 450`（`descentsVanish_add_planes`）、`:396-397`（`lift_eq_zero_of_heckePolyOp_eq_zero` の `hX_factor`、`hX_root`）、`:70`（`eq_zero_of_heckePolyOp_eq_zero` の `hX`）、`:377`（`qPochhammer_ne_zero`）。`FalseLifts/PeriodsOfFalseLifts.lean:137, 243, 346, 424, 546（2 * card N + 5）, 642, 744`、`:155`（`h_norm`）。
- 何が起きているか：
  - `hX : ‖X‖ = (√w.q ^ card r * w.q ^ (card n - card r - 1))⁻¹` は等式で仮定されるが、証明（`:476-484`）では `h_size : j ≤ r + 2(n−r−1) → √q^j * ‖X‖ ≤ 1` を作るためにしか使われない。必要なのは上からの評価だけ。
  - 一段で要るのは `√q^(card m + 2k) * ‖X‖ ≤ 1`（q-ポッホハマー因子が 0 でない）と `√q^(2(card m + 1) + k) * ‖X‖ ≤ 1`（受け継いだ根 X' が `q^(card m + 1) * ‖X'‖ ≤ 1` をみたす）。ここで m は W' の階数 r + 2(l+1)、k = n − m。
  - `+ 3` の出どころ：二つ目の条件 `2(m+1) + k ≤ r + 2(n−r−1)` に m = r + 2p、k = n − m を入れると `2r + 2p + 4 ≤ n`、すなわち `2r + 2p + 3 < n`。（`:483-484` の `by omega` の中身を手で計算したもの。Lean の中にこの式は現れない。）一つ目の条件は自動的に成り立つ。
  - rank one の `2 * card N + 5 < card n`（`:546`）は r = 1 を入れた同じ式。
  - `PeriodsOfFalseLifts.lean:155` の `h_norm` は「`liftHeckeRoot w` の絶対値」を証明の中でその場で計算している。名前の付いた補題になっていない。
- どう直せそうか：(a) `norm_liftHeckeRoot : ‖O.liftHeckeRoot w‖ = …` を `AuxiliaryPair` 側の補題にする。(b) `descentsVanish_add_planes` の仮定を「`√q^(2(card m + 1) + k) * ‖X‖ ≤ 1`」＝「X は W' への降下にとって小さすぎる根」という名前付きの条件にし、`2r + 2p + 3 < n` は「liftHeckeRoot がその条件をみたすための階数の条件」という補題に分ける。そうすると「仮定の根の大きさがこれなら何枚まで足せるか」が主張から読める。
- 確かさ：コードを読んで確かめた（`:399-424`、`:443-485`、`PeriodsOfFalseLifts.lean:137-188`）。`+3` の導出は自分の計算。

#### C-3 根の大きさが √q の冪と q の冪を行き来し、同じ量が三通りに書かれる
- 型：F8、F1
- 場所：`FalseLifts/HyperbolicPlaneStep.lean:70`（`w.q ^ (card m + 1) * ‖X‖ ≤ 1`）、`:373`（`‖χ.frobValue m w‖ = √w.q ^ card m`）、`:377`（`q ^ k * ‖X‖ ≤ 1`）、`:396-397`（`√w.q ^ (…)`）、`:448`（`√w.q ^ card r * w.q ^ (card n - card r - 1)`）。docstring 側は `:388-389`「q^(-k - card m/2)、q^(-card m - 1 - k/2)」、`:438-439`「q^(1 - t' - r'/2)」、`PeriodsOfFalseLifts.lean:232`「q^(1 - n + r / 2)」、`AuxiliaryPair.lean:411`「q^{1−n+r/2}」。
- 何が起きているか：同じ「|X| ≤ q^{−…}」が、`q^j * ‖X‖ ≤ 1`、`√q^j * ‖X‖ ≤ 1`、`‖X‖ = (√q^a * q^b)⁻¹` の三つの書き方で現れ、証明中で `h_sqrt : q^j = √q^(2j)` で換算している（`:411`）。`q^(1 - t' - r'/2)`（r', t' 記法）と `q^(1 - n + r/2)` は同じ値だが見た目が違う。`w.q : ℕ` を ℝ に持ち上げ、`card n - card r - 1` は ℕ の引き算。
- どう直せそうか：指数を「√q の指数（自然数）」一本にそろえるか、`w.q` の実数冪で書く。少なくとも docstring の記号（r', t' と r, n）を一つにする。
- 確かさ：コードを読んで確かめた。

#### C-4 階数の文字 `N` が「切り離すブロック I_N の添字」と「塔の高さ（双曲平面の枚数）」を兼ねることが、主張からしか分からない
- 型：そのほか（数学の読みにくさ）、F6
- 場所：`FalseLifts/PeriodsOfFalseLifts.lean:131-139`（`hyperbolicSum N O.W`、`upsilonU1 ^ card N`）と `:243`（`ε : N ⊕ l ≃ n`）。
- 何が起きているか：I_n = I_N ⊕ I_l の I_l 上の周期を消すのに、W ⊕ ℍ^N（平面が card N 枚）までの降下の消滅を使う。この対応（シーソー）が証明の要だが、同じ型変数 `N` を使い回すことでしか表されていない。ファイル頭（`:11-13`）は「tower of vanishing descents to `W ⊕ ℍ^N` … `I_n = I_N ⊕ I_l`」と書くだけ。`HyperbolicPlaneStep` では同じ枚数が `p`（`card p`）、docstring では `l = card p`（`:440`）。一方 `PeriodsOfFalseLifts` の `l` は I_l の添字型、`l₀` は無限素点のパラメータ、`BottomOfTower` の `l` は行ベクトル。
- どう直せそうか：`integral_conj_pairTheta_mul_algFormCoeff_eq_zero` の docstring に「平面の枚数＝ I_N の階数」を一文で書く。平面の枚数の文字を 3 ファイルで一つにする。
- 確かさ：コードを読んで確かめた（文字の使い方）。「シーソー」という言い方は主張と `integral_blockEmb_eq_zero_of_descentsVanish` の名前からの推測。

#### C-5 データ「v_P ⊗ Ψ ⊗ vac」が名前無しで毎回展開されている。`BlockDescentVanishes` と `descentPairing` は同じものの二つの書き方
- 型：F5
- 場所：`FalseLifts/HyperbolicPlaneStep.lean:278-280, 336-338`、`FalseLifts/BottomOfTower.lean:1133-1136`（`descentPairing` の中の `datum`）、`:1147-1150`、`:1154-1157`（`BlockDescentVanishes`）、`FalseLifts/PeriodsOfFalseLifts.lean:88-91`。
- 何が起きているか：`integrated (W.hom V) (polyVector (realSigns E (homSigns t 1)) P) (schrodingerOp (W.hom V) A Ψ (vacElem (W.hom V)))` が docstring では毎回「v_P ⊗ Ψ ⊗ vac」と呼ばれるのに Lean の名前が無い（New 全体で `polyVector (realSigns` は 59 か所。担当外は数えただけ）。
  また `BlockDescentVanishes u P y`（`lift … O.blockDatum.val … = 0`、g の関数として 0）は「すべての g で `descentPairing u P g Ψ_bl y = 0`」と同じ内容（`descentPairing_apply`:1146 と `blockDatum_val`:1216 を合わせると）。`PeriodsOfFalseLifts.lean:85` の結論は `BlockDescentVanishes (gramForm (highestVector …)) P Ξ` を展開した式そのもの（`:148` でそのまま渡している）。
- どう直せそうか：`Space.fockDatum P A Ψ`（仮）を一つ定義して全部それで書く。`lift_polyVector_blockDatum_eq_zero` の結論は `BlockDescentVanishes …` と書く。`BlockDescentVanishes` を `∀ g, descentPairing u P g Ψ_bl y = 0` で定義すれば底の定理の仮定と中間補題が同じ言葉になる。
- 確かさ：コードを読んで確かめた（同値そのものは二つの補題の主張を並べての判断で、Lean で確かめてはいない）。

#### C-6 「降下」「持ち上げ」が複数の意味
- 型：F6
- 場所：`FalseLifts/BottomOfTower.lean:38-39`（ファイル頭）、`:1129-1131`（`descentPairing`）、`:1144-1145`（`descentPairing_apply`）；`FalseLifts/HyperbolicPlaneStep.lean:101-102, 386-399`；`FalseLifts/PeriodsOfFalseLifts.lean:80-91, 117-139`。
- 何が起きているか：
  - 「descent」が (a) `O.normalizedDescent`（形式 → U(W)(𝔸) 上の関数。`conjKernel` の類和）、(b) `DescentsVanish` の中の `lift (pairThetaKer W V a 1).swap f Y`（関数 Y の積分）、(c)「y の降下」＝「y の共役の lift の共役」（`BottomOfTower.lean:38`）の三つ。
  - 「lift」が (a) `Space.lift`（核による積分作用素一般。向きは U(V) → U(W) で、数学の言葉では降下）、(b)「false lift」「`HasLiftHeckePolynomial`」の lift（W → V のテータ持ち上げ）。`descentPairing` の docstring は「the descent of the matrix coefficient」、すぐ下の `descentPairing_apply` は「the theta lift from U(V) to U(W)」と同じ式を別の語で呼ぶ。
  - (a) と (b) をつなぐのが `lift_polyVector_blockDatum_eq_zero`（`normalizedDescent Ξ = 0` ⟹ 積分の降下が 0）だが、主張は長い式で、「二つの降下が同じ」という形には書かれていない。
- どう直せそうか：`Space.lift … .swap` に `descent` という名の略記を置く。`normalizedDescent` と積分の降下の関係を一つの等式（定数倍）の補題として述べる（今は「0 なら 0」だけ）。
- 確かさ：コードを読んで確かめた（語の使い分け）。等式の形にできるかは推測。

#### C-7 「選んだ素点」かどうかが `chosen : Prop` と `j.isLeft` で渡され、二つの述語で向きが逆
- 型：F3
- 場所：`FalseLifts/BottomOfTower.lean:270-278`（`HasIntegralBlockRatio (ι) (chosen : Prop) x`）、`:283-290`（`IsAnnihilatingRow ι chosen x l`）、使う所 `:1026, 1311, 1478, 1536`（`HasIntegralBlockRatio O.incl j.isLeft (matrixAt (O.placeAt j) z)`）。
- 何が起きているか：素点の種類（M か Q か）を `O.ChosenIndex ⊕ O.TwistIndex` の `Sum.isLeft : Bool` を命題に読み替えて渡す。`HasIntegralBlockRatio` は `chosen →` で条件が強くなり（x''x'⁻¹ ≡ 0）、`IsAnnihilatingRow` は `¬chosen →` で条件が付く（λ' ≡ 0）。docstring は「In the applications `chosen` says that `w` is a chosen place」。
- どう直せそうか：「M 型／Q 型」を表す二値の名前付きの型（例 `PlaceKind := chosen | twist`）にするか、条件を「x''x'⁻¹ が a 倍のイデアルに入る（a = 極大イデアル or 全体）」のように対称に書く。あるいは降下対の添字 `j` を直接引数にした `O.HasIntegralBlockRatioAt j z` を定義し、一般の `chosen` 版は補題用に隠す。
- 確かさ：コードを読んで確かめた。

#### C-8 `HyperplaneSumsAnnihilate` は指標を掛けて戻している（χ と χ⁻¹ が打ち消す）
- 型：そのほか（定義が数学の意味より構成の都合）、F7 寄り
- 場所：`FalseLifts/BottomOfTower.lean:1355-1360`（`HyperplaneSumsAnnihilate`）、`:1347-1351`（`blockAction`）、`:1376-1380`、`:1408-1411`、`:1422-1425`。
- 何が起きているか：`hyperplaneSum χ l` の係数は `χ⁻¹(det s)`（`Lib/LocalGL/Green/TauFunctions.lean:154`）、`O.formAction` は `∏ χ_w(det s_w)` 倍して平行移動（`AuxiliaryPair.lean:278-292`）。だから選んだ素点では「Σ_{s = 1+vλ} （diag(s,1) の持ち上げによる右平行移動）y = 0」という指標抜きの条件のはず。`blockAction` はさらに `∏ χ⁻¹(det s_j)` を掛け直した作用で、選んだ素点では `χ⁻¹(det s) • formAction`（`:1408`）、Q の素点では `χ⁻¹(det s) • y`（`:1422`）。主張だけ読むと χ が条件に本質的に入っているように見えるが、選んだ素点では入っていない。χ が効くのは Q だけ（`χ_w ≠ 1` と `sum_inv_det_hyperplaneGroup_eq_zero`:214）。
- どう直せそうか：`HyperplaneSumsAnnihilate` の docstring に「選んだ素点では χ は打ち消して、1 + vλ の群の上の平行移動の和が y を消すこと」と書く。または平行移動で直接定義し、`formAction` との関係を補題にする。`blockAction` は「レベル群の元 k の右平行移動を残差ブロック s で書いたもの」（`smul_chosenGLRep_eq_apply_of_triangular`:1067）という意味を定義の docstring に出す。
- 確かさ：定義三つ（`hyperplaneSum`、`chosenGLRep`、`blockAction`）を読んでの判断。打ち消しを Lean の等式として確かめてはいない。

#### C-9 `exists_norm_theta_sub_zeroTerm_le` の定数 K と γ が名無し。有界性が `∃ K` と `BddAbove` の二通り
- 型：F2、F8
- 場所：`FalseLifts/HyperbolicPlaneStep.lean:277-280`（`∃ K : ℝ, ∀ g, ∃ γ ∈ W'.Γ, ∀ h, ‖…‖ ≤ K`）、`:336`（`BddAbove (.range fun g ↦ ‖lift … Y g‖)`）、`:70`、`:398`、`:162-165`（`{B : ℝ}` を引数で受ける形）。
- 何が起きているか：K は P、Ψ、χ、D に依存する定数だが名前も式も無い。γ は g ごとに選ぶ有理点（簡約）で、これも ∃。次の `bddAbove_lift` では `BddAbove (range …)` に形を変える。`norm_theta_sub_zeroTerm_le` は `B` を引数にする第三の形。
- どう直せそうか：γ の選び方（`exists_col_k_mem_latticeBall` の γ）を関数として名付け、「簡約した g の上で有界」と述べる。有界性の書き方を `BddAbove` か `∃ K` の一方にそろえる。
- 確かさ：コードを読んで確かめた（主張の形）。K が何に依存するかは主張の量化の順からの読み取り。

#### C-10 `exists_col_k_mem_latticeBall`：存在の中に含意、数 2 と 2 / height が直書き
- 型：F7、F1
- 場所：`FalseLifts/HyperbolicPlaneStep.lean:198-200`。
- 何が起きているか：`∃ γ : U W'.J, 2 < W'.height g → ∀ j : Unit, D.k.col j ∈ (W'.move (W'.ratEmbed γ * g)).latticeBall (2 / W'.height g)`。高さが 2 以下なら γ は何でもよい、という形の存在。「高さ」は docstring によれば「第一最小の逆数を 1 で切ったもの」。2 がどこから来るかは主張からは読めない。`∀ j : Unit` は一本のベクトル k を列として持つための形。
- どう直せそうか：「高さが 2 を超える g には、k を短いベクトルに移す有理点 γ がある」（`2 < height g → ∃ γ, …`）の順にする。2 は名前付きの定数か「第一最小 < 1/2」の形に。
- 確かさ：コードを読んで確かめた（主張）。2 の出どころは読めなかった。

#### C-11 `_spec` で束ねた連言と `let` で始まる主張が 10 組。docstring が消えた補題名を指すだけのものがある
- 型：F7、そのほか（docstring と中身）
- 場所（`FalseLifts/BottomOfTower.lean`）：`maximalMinorAnnihilatingRow`/`_spec`（:298, :306）、`finiteOrbitMean`/`_spec`（:434, :442）、`assembleAtPlaces`/`_spec`（:673, :683）、`assembleStdLevel`/`_spec`（:702, :709）、`integralBoxEntries`/`_spec`（:812, :817）、`translatedBlockEntries`/`_spec`（:876, :883）、`translatedBlockLevel`/`_spec`（:910, :920）、`blockDatumPhase`/`_spec`（:1231, :1236）、`singleShearLevel`/`_spec`（:1464, :1476）。`FalseLifts/PeriodsOfFalseLifts.lean`：`realShiftedVacuum`/`_spec`（:195, :212）。
- 何が起きているか：
  - `_spec` の結論が `A ∧ B` の連言（例 `translatedBlockLevel_spec`：`h.val ∈ O.levelGroup ∧ idem O.places • x = …`、`blockDatumPhase_spec`：`c ≠ 0 ∧ pairWeil … = c • …`、`finiteOrbitMean_spec`：不変 ∧ 線形形式の値）。
  - `maximalMinorAnnihilatingRow_spec`（:305）と `blockDatumPhase_spec`（:1235）の docstring は「Specification of the expression from `exists_isAnnihilatingRow_of_max` / `exists_pairWeil_blockDatum_eq_smul`」だけ。その名前の補題は New にも Lib にも無い（grep で確かめた）。`assembleAtPlaces_spec`、`translatedBlockEntries_spec` なども「Rewritten from …」が説明の半分。
  - `maximalMinorAnnihilatingRow`（:293-298）と `blockDatumPhase`（:1223-1231）は、定義の docstring が補題の主張（「If A is 1 away from these places …, it sends Ψ_bl ⊗ vac to a nonzero multiple of …」）になっていて、定義している数や行が何かは最後の一行でしか分からない。`blockDatumPhase` の中身は `(spaceChar n (det A))⁻¹ * √|det A|^n`。
  - `integralBoxEntries_spec`（:817）は `rfl`。
- どう直せそうか：連言を `mem_levelGroup`、`idem_smul_eq` のように一つずつの補題に分ける。定義の docstring は「何であるか」（例：「μ を最大の成分で割った行」「Weil 表現が Ψ_bl を Ψ_bl(·A) に移すときのスカラー (…)」）に書き直す。消えた補題名への参照を外す。
- 確かさ：コードを読んで確かめた。

#### C-12 名前 `maximalMinorAnnihilatingRow` が中身と合わない
- 型：F6
- 場所：`FalseLifts/BottomOfTower.lean:298-302`。
- 何が起きているか：定義は `⟨μ a / μ (ι b), …⟩`、つまり行 μ を「付値が最大の成分」で割ったもの。小行列式（minor）は定義にも仮定にも出てこない。（`exists_isAnnihilatingRow_of_det_eq_zero`:326 の証明の中で μ を小行列式から作っている可能性はあるが、証明は読んでいない。）
- どう直せそうか：`normalizedRow`、`divByMaxEntry` など中身の名前に。
- 確かさ：定義は読んで確かめた。名前の由来は推測。

#### C-13 類を i! で取る `factorialIdele`／`factorialBox`：証明の都合で選んだ基本近傍系が主張に出る
- 型：F7
- 場所：`FalseLifts/BottomOfTower.lean:467`（`factorialIdele`）、`:475`（`factorialBox`）、`:536-537`（`eventually_const`）、`:559-561`（`mem_of_eventually_coset`）、`:404-408`（`mem_of_nested_cosets` の `U : ℕ → AddSubgroup X`、`i : X → ℕ`）、`:1306-1313`（結論 `∀ᶠ i : ℕ in atTop, descentPairing u P g (cosetIndicator O.places (factorialIdele E i) z) y = 0`）、`:964`。
- 何が起きているか：「十分小さい類」を「i! を法とする類、i が十分大きい」で表している。docstring（:465-466）も「like the powers of a uniformiser at one place」と、すべての素点で同時に 0 に近づく列の代用であることを言う。一方 `descentPairing_eq_zero_of_not_hasIntegralBlockRatio`（:1533）は「任意のイデール t」で述べていて、二つの場合で「小さい類」の言い方が違う。
- どう直せそうか：「0 に収束する整イデールの入れ子の列」あるいは「S での十分小さい開部分群」について述べ、i! はその一例として最後に入れる。`eventually_descentPairing_…` の結論を「ある類の大きさより細かいすべての t について」にすると、もう一方の場合と形がそろう。
- 確かさ：コードを読んで確かめた（主張の形）。一般化が証明上通るかは確かめていない。

#### C-14 同変な共役線形写像 C の条件と「テータ核の定数倍」の条件が、長い式のまま 4 回・2 回くり返される
- 型：F5、F2
- 場所：`FalseLifts/PeriodsOfFalseLifts.lean:347-350, 425-428, 547-550, 645-648`（`C` と `hC`）、`:352-356, 552-556`（`h_kernels`）。担当外の `GluingMaps.lean:866-880` にも同じ形。
- 何が起きているか：
  `hC : ∀ g y ζ, (∀ τ, (g τ : GL n ℂ) = reindexGL ε (blockGL (1, y τ))) → conjWeylRep O.columnCount O.detExp g (C ζ) = C (conjWeylRep κ 0 y ζ)`。
  `h_kernels : ∀ j, ∃ (c : ℂ) (g) (b : AutChar E) (φ), projOn … φ = φ ∧ ∀ u h, conjWeylRep κ 0 u⁻¹ (ϑ h) j = c * conj (pairTheta O.W (stdSpace E l) O.charW b φ (g, u, h))`。
  後者は座標 j ごとに定数 c、点 g、指標 b、データ φ を別々に ∃ している。
- どう直せそうか：`IsBlockEquivariant ε C`、`IsThetaKernelFamily O ϑ`（仮）のような述語にする。後者は「ϑ が `kernelVector` たちの張る空間に入る」と言えるなら、その部分空間を定義して所属で書く（`stdClassSum_gramForm_kernelVector_eq_zero` が実際の使い方）。
- 確かさ：コードを読んで確かめた（くり返し）。部分空間で書けるかは推測。

#### C-15 最終定理の結論が `let f … ; (不変性) ∧ (∀ K, … → stdClassSum K f = 0)` の連言
- 型：F7
- 場所：`FalseLifts/PeriodsOfFalseLifts.lean:358-360`、`:558-560`。
- 何が起きているか：`(∀ δ ∈ (stdSpace E l).Γ, ∀ h, f (δ.2 * h) = f h) ∧ ∀ (K) [IsLevel K], K ≤ rightStabilizer f → stdClassSum K f = 0`。前半は類和が意味を持つための事実、後半が「周期が 0」。派生の `…_kernelVector_eq_zero`（:435）、`stdClassSum_period_eq_zero`（:659）は後半だけ、しかも K の条件が `rightStabilizer` ではなく Ψ と Ξ を固定するという具体的な条件。周期（積分）が類和で表されることは `integral_conj_pairTheta_mul_algFormCoeff_eq_zero`（積分の形、:247-249）との見比べでしか分からない。
- どう直せそうか：不変性を別の補題にし、主定理は「周期 = 0」一つにする。「周期」を定義（積分、または類和）として名付け、二つの表示の等式を補題にする。
- 確かさ：コードを読んで確かめた。

#### C-16 同じ仮定の名前が 3 ファイルで違う。同じ対象の記号も違う
- 型：F6
- 場所と中身（すべて主張で確かめた）：
  - 「Q で χ_w ≠ 1」：`hQ`（`BottomOfTower.lean:1437, 1534, 1568`）、`h_ramified`（`PeriodsOfFalseLifts.lean:132`）、`h_twist`（`:239` ほか）。
  - 「超平面和で消える」：`h_sums`（`BottomOfTower.lean:1376, 1438, 1535, 1569`）、`h_hyperplane`（`PeriodsOfFalseLifts.lean:133`）、`h_reflect`（`:240` ほか。reflect という語はどこにも説明が無い）。
  - 形式：`y`（BottomOfTower）、`Ξ`（PeriodsOfFalseLifts）、関数 `Y`（HyperbolicPlaneStep）、`F`（降下した関数）。
  - 剰余指標：`χ_w`（BottomOfTower）、`χ_v`（`PeriodsOfFalseLifts.lean:119-121`）、`ψ_w`（`AuxiliaryPair.lean`）。素点の組：`Q`／`twist places`、`M`／`chosen places`。
  - 同じ素点：`O.placeAt (.inl i)`（`BottomOfTower.lean:718, 1070`、`PeriodsOfFalseLifts.lean:578`）と `O.chosenPlace i`（`BottomOfTower.lean:1357`、`PeriodsOfFalseLifts.lean:512`）。`placeAt = chosenPlace ⊕ᵥ twistPlace`（`Lib/…/PAdicGauge.lean:457`）。
  - 分裂：`hw : w.IsSplit`（HyperbolicPlaneStep）と `hw : star w ≠ w`（PeriodsOfFalseLifts、暗黙引数）。
  - 線形形式：`u`（BottomOfTower）と `gramForm ζ`（PeriodsOfFalseLifts）。
  - `S`：`DescentsVanish … S` と `projOn … S` では「真空である素点の集合」、`IsSchwartzBruhat S`・`schrodingerOp V S`・`cosetIndicator S` では「真空でない素点の集合」。`HyperbolicPlaneStep.lean:103` では `S`、`T` が空間（`(S : Space E r s) (T : Space E n s')`）。同じファイルの `:113, 127` では `S` が素点の集合、`:443` では素点の集合が `A` で `A.conjClosureᶜ` を渡す。
  - `ι`：`BottomOfTower` では埋め込み `r ↪ n`、`PeriodsOfFalseLifts`（:76, :693）では添字の型。`k`：有限体（BottomOfTower:191）、レベルの元（:634）、自然数（HyperbolicPlaneStep:395）、等方ベクトル `D.k`。`t`：符号（HyperbolicPlaneStep:61）、イデール（BottomOfTower:649, 1536）、階数の差 t'（docstring）。`v`：付値（BottomOfTower:269）と列ベクトル（:129）。`m`：W' の添字（HyperbolicPlaneStep）と行列の添字（BottomOfTower:462）。
  - 「level」：`O.places`（「the level」「off the level」）、`O.levelGroup`、`stdLevel`（maximal level）、`K` with `IsLevel`、`principalLevel`。素点の集合と部分群の両方を指す。
- どう直せそうか：仮定名を `h_twist`／`h_sums` に、形式を `Ξ` に統一。素点は `chosenPlace`／`twistPlace` で書き、`placeAt (.inl i)` は両方を一度に扱う所だけに。「真空の集合」と「台の集合」は別の文字に固定。
- 確かさ：コードを読んで確かめた。

#### C-17 `descentsVanish_hyperbolicSum` は「最高ベクトルで示して張る」の二段だが、主張は任意の ζ だけ。底の定理は任意の線形形式 u
- 型：そのほか（構造）
- 場所：`FalseLifts/PeriodsOfFalseLifts.lean:131-139` と証明 `:140-187`、`FalseLifts/BottomOfTower.lean:1567-1572`、`PeriodsOfFalseLifts.lean:85-91`。
- 何が起きているか：底の定理は `u` 任意で述べてあるが、仮定 `BlockDescentVanishes u P y` が示せるのは `u = gramForm (highestVector …)` だけ（`lift_polyVector_blockDatum_eq_zero`）。だから塔全体を最高ベクトル ζ₀ で登ってから、実点の平行移動（`DescentsVanish.comp_mul_right`）と `eq_zero_of_forall_map_translate_highestVector_eq_zero` で全 ζ に広げる。この「最高ベクトル → 全ベクトル」は独立した一歩だが補題になっておらず、49 行の証明の後半に埋まっている。ファイル頭の説明（:24-28）にも出てこない。
- どう直せそうか：「`DescentsVanish … (star (algFormCoeff 1 (gramForm ζ₀) Ξ))` ならすべての ζ で成り立つ」を補題として切り出す。
- 確かさ：コードを読んで確かめた（証明 `:140-187`）。

#### C-18 `stdClassSum_period_eq_zero` は引数が 20 個を超え、`f` を等式の仮定 `hf` で受ける。K の条件が連言と存在の入れ子
- 型：F7、そのほか
- 場所：`FalseLifts/PeriodsOfFalseLifts.lean:637-659`。
- 何が起きているか：`{f : Gf E l → ℂ} (hf : ∀ h, f h = inner ℂ (pointForm … (C (kernelVector …))) Ξ)` と、関数を等式で渡す。`hK_fix : ∀ k, k ∈ K → (∀ T, Ψ (… * T) = Ψ T) ∧ ∃ h_mem : x⁻¹ * U.block ε (1, k) * x ∈ stdLevel E n, ∀ i, (reduceAt … ⟨_, h_mem⟩).val * Y i = Y i`：所属の証明 `h_mem` を ∃ で取り出してから次の条件を書いている。`{rowInBlock : r → N} (he' : ⇑e' = ε ∘ inl ∘ rowInBlock)` は「e' が I_N のブロックに入る」を関数の等式で言う（`algFormRep_conj_block_apply_eq_self`:576-577 も同じ）。
- どう直せそうか：`f` は結論にそのまま書く。「K が (Ψ, x, Y) を固定する」を述語にする。`e'` は初めから `r ↪ N` で受けて `ε ∘ inl` と合成する（`DividedSplitting.fixedEmb` がその形）。
- 確かさ：コードを読んで確かめた。

#### C-19 `DividedSplitting` の引数 `z : r ↪ l` に条件が無い（担当の主張に現れる）
- 型：F4
- 場所：`FalseLifts/PeriodsOfFalseLifts.lean:693`、`:738`（`{z : r ↪ l} (V : DividedSplitting N l ι O z)`）。定義は担当外 `ComparisonOperator/GluedLattices.lean:139`。
- 何が起きているか：docstring（`:687`）自身が「the embedding `z` is a parameter without conditions」と書く。定義の 4 フィールド（`fixedEmb`、`equiv_inl_fixedEmb`、`dividedEmb`、`hasColumnsBelow`）に z は出てこない（`GluedLattices.lean:139-150` で確かめた。150 行より後にフィールドがあるかは `variable` 行が :160 にあることから無いと判断）。担当の二つの主張でも z は使われない。
- どう直せそうか：z を構造体の引数から外し、必要な定義（`productForm` 側）で引数にする。
- 確かさ：担当分はコードを読んで確かめた。`productForm` が z をどう使うかは見ていない。

#### C-20 `translatedBlockFn` と `residueDatum … residueBlockDatum`、`blockDatum`：Ψ_bl の三つの顔
- 型：F5
- 場所：`FalseLifts/BottomOfTower.lean:730-731`（`translatedBlockFn O A x := residueDatum O.placeAt O.residueBlockDatum (x A)`）、`:736`、`:1216-1218`（`blockDatum_val`）、担当外 `AuxiliaryPair.lean:217`（`residueBlockDatum`）、`:348`（`blockDatum`、`vacuumDatum … (O.levelModulus 2)` 経由）、`AuxiliaryPair.lean:497`（`identityBlockIndicator`）、`AdjointThetaLift.lean:445`（`blockFn`）。
- 何が起きているか：ブロックデータが (i) 剰余行列の族の関数 `residueBlockDatum`、(ii) 有限アデール行列の関数 `residueDatum O.placeAt O.residueBlockDatum`（名前無し。`translatedBlockFn 1` に当たるはず）、(iii) データ空間のベクトル `blockDatum`（M²Q を法とする関数から作る）の三通り。(ii) と (iii) を結ぶのが `blockDatum_val`。`translatedBlockFn` は A = 1 の場合に名前が無い関数の平行移動として定義されている。担当外の `blockFn`、`identityBlockIndicator` も名前から同類に見える（中身は読んでいない）。
- どう直せそうか：(ii) に `O.blockFn : (n × r → 𝔸f E) → ℂ` の名を与え、`translatedBlockFn A = blockFn (· A)`、`blockDatum = schrodingerOp … blockFn vac` を定義か最初の補題にする。
- 確かさ：担当分は読んで確かめた。`blockFn`、`identityBlockIndicator` との重なりは名前からの推測。

#### C-21 行列の補助定義が `inclMatrix` との積の等式で三角性を表す
- 型：そのほか（読みにくさ）
- 場所：`FalseLifts/BottomOfTower.lean:717-722`（`mem_levelGroup_of_reduceAt`）、`:1070-1075`（`h_upper : τ * e = e * s`、`h_lower : τᵀ * e = e * sᵀ`）、`:139-148`、`:173-183`、`PeriodsOfFalseLifts.lean:579-583`。
- 何が起きているか：「選んだ素点で (1,0)ᵀ を固定」「Q で下三角」「第一ブロックが s」が、`reduceAt … * inclMatrix … = inclMatrix … * s` と転置つきの等式、あるいは成分ごとの `∀ a b, b ∉ Set.range O.incl → … (O.incl a) b = 0` で書かれる。同じ補題の中で二つの書き方が混ざる（`:718-722`）。`descentResidueLevel`／`rangeParabolic`（担当外）という名前付きの部分群があるのに、仮定では使われていない。
- どう直せそうか：「ブロック上三角で第一ブロックが s」「ブロック下三角で第一ブロックが s」を述語（または `rangeParabolic` への所属＋ブロックの射影）にする。
- 確かさ：コードを読んで確かめた（主張の形）。`rangeParabolic` で置き換えられるかは推測。

#### C-22 `finiteOrbitMean` と `stdClassSum`／平均：軌道の平均の作り方が場当たり
- 型：F7
- 場所：`FalseLifts/BottomOfTower.lean:434-437`、`:442-445`。
- 何が起きているか：`finiteOrbitMean ρ hf := (#T)⁻¹ • ∑ u ∈ T, u`（T は軌道の有限集合 `hf.toFinset`）。有限性の証明 `hf` を引数に取る定義で、docstring は「Extracted from the proof of invariance」。使う側は `finite_range_levelTranslate`（:964）。安定化群の指数有限な部分群での平均（余剰類の和）と同じものだが、その形では書かれていない。
- どう直せそうか：`O.levelGroup` が開コンパクトであることから「安定化群による商の上の平均」として定義するか、少なくとも docstring を「f の軌道（有限と仮定）の重心」に。
- 確かさ：コードを読んで確かめた（定義）。別の定義で置き換えられるかは推測。

#### C-23 `eq_zero_of_heckePolyOp_eq_zero`（小さい根）の閾値 `q^(card m + 1)` の意味が主張に無い
- 型：F1
- 場所：`FalseLifts/HyperbolicPlaneStep.lean:68-71`。
- 何が起きているか：「有界で w で球的な F が H_w(X) で消え、`w.q ^ (card m + 1) * ‖X‖ ≤ 1` なら F = 0」。`card m + 1` がどういう評価（有界な球関数の佐武パラメータの大きさの限界、のようなもの）から来るかは主張・docstring に無い。証明（29 行）は読んでいない。
- どう直せそうか：「有界な球的関数に働く H_w(X) が単射になる X の範囲」として閾値に名前を付けるか、docstring に一行で理由を書く。
- 確かさ：主張は読んで確かめた。出どころは読めなかった。

#### C-24 `descentsVanish_add_planes` の指標の条件 `ha` と w の条件が「レベル外」の一語にまとまっていない
- 型：そのほか
- 場所：`FalseLifts/HyperbolicPlaneStep.lean:445-447`、使う側 `PeriodsOfFalseLifts.lean:167-168`。
- 何が起きているか：`(hw : w.IsSplit) (hw_off : w ∉ A.conjClosure) (ha : CharUnramifiedAt a.baseChange.finPart (star w)) (hY_sph : Y ∈ sphericalAt (finRightRep E 1) w)`。使う側ではすべて「w がレベル外」から出る（`HasWeight.charUnramifiedAt rfl rfl`、`Ξ.mem_sphericalAt hw_off`）。一般の (W, V, a, Y) で述べるための分解だが、4 つがそれぞれ何のために要るか（零項／有界性／ヘッケ方程式の移行）は主張から読めない。
- どう直せそうか：docstring に各仮定の役割を書く。または「w は (A, a, Y) について良い素点」という述語。
- 確かさ：コードを読んで確かめた。

#### C-25 `HasIntegralBlockRatio` の条件が `x * x'⁻¹` の成分の付値で書かれ、「(1, x''x'⁻¹)ᵀ」が対象として現れない
- 型：そのほか
- 場所：`FalseLifts/BottomOfTower.lean:270-278`、`:1024-1029`。
- 何が起きているか：3 フィールドとも条件（選ぶものは無い）：`isUnit_det`、`valuation_le_one : ∀ a ∉ range ι, ∀ b, v ((x * (x.submatrix ι id)⁻¹) a b) ≤ 1`、`valuation_lt_one : chosen → … < 1`。「ブロック比 x''x'⁻¹」という行列は定義されず、`x * x'⁻¹` の ι の外の行として毎回書かれる（:352-353 も）。二つ目は三つ目から出ない独立の条件だが、chosen のときは三つ目が二つ目を含む。
- どう直せそうか：`blockRatio ι x`（ι の外の行 × r の行列）を定義し、「整」「極大イデアルに入る」をその性質として書く。
- 確かさ：コードを読んで確かめた。

#### C-26 `hyperplaneGroup` と `hyperplaneSum` の台の条件が別々に書かれている
- 型：F5
- 場所：`FalseLifts/BottomOfTower.lean:194-204`（`hyperplaneGroup l` の carrier `∃ v, s.val = 1 + vecMulVec v l`）と `Lib/LocalGL/Green/TauFunctions.lean:154-156`（`if ∃ u, h.val = 1 + Matrix.vecMulVec u l then …`）。つなぐのが `coeff_hyperplaneSum_eq_ite`（:233）。
- 何が起きているか：同じ集合が Lib では if の条件、New では部分群として二度現れる。名前の「hyperplane」は、この群が l の核（超平面）を点ごとに固定する元の群であることから来ると思われるが、どちらの docstring にもその言い方は無い。
- どう直せそうか：`hyperplaneGroup` を Lib 側に置き、`hyperplaneSum` を「`hyperplaneGroup l` の上の χ⁻¹∘det の和」で定義する（Lib は対象外なので指摘だけ）。docstring に「ker l を固定する群」と書く。
- 確かさ：二つの定義は読んで確かめた。名前の由来は推測。

#### C-27 docstring と中身のずれ・不足（小）
- 型：そのほか
- (a) `FalseLifts/PeriodsOfFalseLifts.lean:24-25`（ファイル頭）：「`lift_polyVector_blockDatum_eq_zero` passes from the harmonic polynomial to all polynomials」。主張（:85-91）には調和多項式は出てこず、仮定は `O.normalizedDescent Ξ = 0`。「調和多項式」は `normalizedDescent` の定義の中の `fockPoly` のことと思われるが、主張からは読めない。確かさ：主張は確かめた。解釈は推測。
- (b) `FalseLifts/BottomOfTower.lean:1228-1229`（`blockDatumPhase`）と `:1259`：「If `A` is `1` away from these places and their conjugates」。仮定は `hA : A ∈ supportedOn r O.places`（:1236, :1264）。`supportedOn` の定義を見つけられなかったので、「共役の所でも 1 でない」ことが定義に含まれるかは確かめていない。
- (c) `FalseLifts/BottomOfTower.lean:9-15`（ファイル頭）は「Fock vector of a polynomial P」「for a fixed linear form u」と言うが、主定理（:1567）では `u` と `P`、`g` が `variable`（:1126-1127）で入り、主張の文面に現れるのは `u` と `BlockDescentVanishes u P y` だけ。`descentPairing u P g` の g がどこで量化されるかは `variable` 行まで戻らないと分からない。確かさ：読んで確かめた。
- (d) `FalseLifts/HyperbolicPlaneStep.lean:386-390` の docstring は `hX_factor`、`hX_root` を「q^(-k - card m/2) と q^(-card m - 1 - k/2) 以下」と q の冪で言い、Lean は √q の冪（C-3 と同じ）。値は一致（計算で確かめた）。
- (e) `FalseLifts/PeriodsOfFalseLifts.lean:193-194, 200-201, 210-211`：`realShiftedVacuum` 周りの docstring が「Real translation of the vacuum transported back by the adelic point」「A nonzero Weil translate has a nonvanishing real evaluation」と短く、何のための対象か（＝ `projOn` で固定され、テータ核が与えられた点で 0 でないデータを作る）は `_spec` の主張を読まないと分からない。grep では担当 3 ファイルの中でこの三つを使う箇所が主張の写しに現れない（証明の中で使われているかは見ていない）。

#### C-28 `DescentsVanish.of_isEmpty` と帰納の底
- 型：そのほか（小）
- 場所：`FalseLifts/HyperbolicPlaneStep.lean:427-428`、`:452-454`。
- 何が起きているか：平面 0 枚の場合を `[IsEmpty p]` の `Splitting` で扱う補題。帰納は `card p` についてで、途中 `Fin l`、`Unit ⊕ Fin l ≃ p`、`outerPlaneSplitting`、`removePlanes` で添字型を取り替える（:462-467）。主張の `D : W'.Splitting W p` は任意の分解だが、帰納の途中では `hyperbolicSum (Fin l) W` という標準形に置き換えている。
- どう直せそうか：「一枚足す」の補題（`W'.Splitting W Unit` 版）を独立した主張として立て、`descentsVanish_add_planes` はその反復だと読めるようにする（今は一枚の場合が `bddAbove_lift` と `lift_eq_zero_…` に分かれていて、一枚版の定理が無い）。
- 確かさ：コードを読んで確かめた（証明 `:452-485`）。

---

### 3. 型ごとの見つからなかったもの

- F4（フィールドの多い構造体）：担当 3 ファイルで定義される構造体は `HasIntegralBlockRatio`（3 フィールド、全部条件）、`IsAnnihilatingRow`（3 フィールド、全部条件）、`hyperplaneGroup`（部分群）だけ。証明用のデータや結論の不等式を含む構造体は無い。大きい構造体 `DescentPair`（`AuxiliaryPair.lean:172`、親 `LevelPlaces` ＋ 11 フィールド：選ぶもの `signs, W, incl, numbering, colsPlus, colsMinus, u1Char`、`u1Char` から決まるもの `weight, tamePart`、条件 `hasWeight, tame_eq_one, rank_lt`）は担当外。
- F2 の典型形 `∃ c ≠ 0, ∀ ϑ, …`：担当範囲には無い。近いのは C-9（`∃ K`）、C-14（`∃ c g b φ`）と、`blockDatumPhase_spec` の `c ≠ 0 ∧ …`（こちらは c に名前がある）。
- Option や符号による場合分け：担当範囲には無い（C-7 の `chosen : Prop`／`isLeft` だけ）。

---

### 4. ファイルごとの読んだ範囲

- `BottomOfTower.lean`：写しを全部読んだ（全部の定義・構造体・主張と docstring）。証明本体は読んでいない。
- `HyperbolicPlaneStep.lean`：写しを全部読んだ。証明は `lift_eq_zero_of_heckePolyOp_eq_zero`（:399-424）と `descentsVanish_add_planes`（:452-485）だけ読んだ。
- `PeriodsOfFalseLifts.lean`：写しを全部読んだ。証明は `descentsVanish_hyperbolicSum`（:140-187）だけ読んだ。

---

# D 節：ヘッケ値（下請けの調査役の報告）


場所はすべて `grh-snapshot/src/New/OneLift/` からの相対（`HeckeValues/ファイル.lean:行`）。行番号は元ファイルのもの。

### 1. 筋のまとめ

#### 1.1 対象と記号

- 体は CM 体 `E`（`D.E = P.E D.towerExp`）、`n` は階数の添字集合（`card n = 2z ≥ 4`）。`W` は標準の定符号直線（U(1)）、`V` は階数 `card n` の標準の定符号空間。
- `LValueData E n`（CharacterLift:123）＝ U(1) から U(n) への持ち上げのデータ：場所の二つの族（chosen places＝レベル、twist places＝ひねりの法 Q）、各無限素点 τ での行の長さ `rowLength τ`（＝取る微分の階数）、U(1)(𝔸) の指標 `u1Char`（重さ `-(rowLength τ + ⌊card n/2⌋)`、tame part は二族の場所の外で自明）。
- `CriticalPair`（Derivatives/Field/ChosenPlaces.lean:287）`p = (ν, z)`：`ν` の重さは `-c`、`z ≤ c(τ) ≤ 4b`、`1 ≤ z ≤ t`。`p.lValueData H ϑ`（CharacterLiftNorm:89）は「場所＝chosen ＋ ϑ の Q、行の長さ `c τ - z`、指標 `ν ϑ`」。
- `HasLiftRank n`：`card n = 2z ∧ 2 ≤ z`。`HasEmptyRow n`（docstring では「flat」）：さらに `c τ = z`（行が空＝微分なし）。`IsMainPair j`：`m < z ≤ r`、tame part が `chiMLocal^j`、`w_j + r - t ≤ c ≤ w_j`、添字は `RankOneIndex z = (Fin 12 ⊕ Fin 4 ⊕ Fin 4) ⊕ Fin (2z-20)`。

#### 1.2 CharacterLift：核、持ち上げ、降下、ガロア共役

1. `X.descentPair`（:146）：`LValueData` から「W = 直線、重さは各 τ で長さ `rowLength τ` の一行」の `DescentPair` を作る。直線を V に入れる添字 `incl` は `arbitraryIndexEmbedding`（`Nonempty.some` で選んだ任意の添字、:114）。
2. `X.kernelValue c f g h`（:167）：`ω(g,h) f` のテータ関数の、変数を `c` 倍した Taylor 級数の `schurJet`（一行の重さの微分のベクトル）。`X.kernelForm g`（:222）＝ `kernelValue 1 blockDatum g ·` を V 上の代数的形式とみたもの。
3. `X.trivialLift`（:252）＝ `stdClassSum X.chosenLevel X.kernelForm`：U(1) の類（chosen places での主合同レベル）にわたる核の類和。「定数関数 1 のテータ持ち上げの定数倍」（指標は Weil 作用の側に入っている）。
4. 降下との随伴：`normalizedDescent y (x,g) = ⟪kernelForm g, y⟫`（:437）、`⟪trivialLift, y⟫ = Σ_類 normalizedDescent y (1, g z)`（:445）。
5. ノルムの定数：`inner_eq_petersson`（:89、レベルの指数 × 重さの次元 × Petersson 積）、`hookNumber_eq_prod_factorial`（:458、`∏ τ (rowLength τ)!`）、`schurJet_jetSeries_eq_kernelForm`（:475、スケール `c` は `c^{Σ rowLength}` として外に出る）。ノルム公式そのもの（`inner_trivialLift_self_eq_L`：`⟪φ,φ⟫ = C · ∏(q_w-1) · ∏ rowLength! · dim · L(k, u1Char⁻¹) · N(Q)^{n-1}`）は担当外の CharacterLiftNorm:550 にある。
6. `heckePolyOnForms_liftHeckeRoot_eq_zero`（:540）：持ち上げのヘッケ多項式を持つ形式は、`T = liftHeckeRoot w = (ν q^{t-1})⁻¹` でヘッケ多項式作用素に殺される（偽の持ち上げ＝false lifts の定義で使う根）。
7. ガロア共役：`map_pairWeilFinite_blockDatum`（:617）→ `map_trivialLift`（:737）。ひねりなし・偶数階数で、`σ ∈ Gal(ℂ/K)` による `jetScale^D • X.trivialLift`（`D = Σ rowLength`）の座標の共役は、`t^D · l · charV(u) · multiplierRatio σ(h)` 倍の「共役指標 `μ = σ∘u1Char`、行の長さを `placePerm σ` で入れ替えたデータ `Y`」の持ち上げの座標。`‖t‖ = Ω^{-1/2}`（`Ω = P.bigOmega s`）、`l ≠ 0`。

#### 1.3 CentralAction：中心の作用

- `centralRep z`（:44）：U(1)(𝔸_f) の元 `z` を、`det z` のスカラー行列による右移動として U(n) 上の形式に作用させる。`normalizedCentralOp z`（:49）＝ `charV(det z) • centralRep z`。
- `normalizedCentralOp z⁻¹ (kernelForm g) = kernelForm (g z)`（:86）→ 類和は `z` で入れ替わるだけなので `normalizedCentralOp z trivialLift = trivialLift`（:106）。随伴は `T z⁻¹`（:70）。ヘッケ多項式作用素、群環の元 `e` の像、ℓ 上で整な形式（`z` が ℓ 上で整のとき）と両立（:135, :153, :172）。
- 帰結：`y ⊥ trivialLift` なら `Σ_c T(s c) y ∈ ker normalizedDescent`（:201）。よって「降下の核の中の false lifts に直交」な `Ξ` から `Σ_c T(s c)⁻¹ Ξ` を作ると「直線 `ℂφ` の直交補空間の中の false lifts に直交」になる（:243）。これで `DenominatorLe`（直線への射影の分母の評価、TestedForms:440）の仮定の形に合わせ、
  - `‖ι(h · ⟪Ξ, pr Ξ'⟫)‖ ≤ exp β`（:276、`h` = U(1) の類数）、
  - `‖ι⟪pr Ξ, pr Ξ'⟫‖ ≤ exp(β + v_ℓ(h) log ℓ)`（:328）。
  つまり「中心の平均をとる代償が類数の ℓ 部分」。

#### 1.4 PeriodAtOne：行列式核の周期

- `(I_n, I_n)` の対、多項式 `∏ τ det^{c τ}`、有限部分が `χ∘det mod 𝔪` のテータ核 `detKernel`（:59）と、その標準格子レベルでの類和 `detPeriod`（:68）。
- `detPeriod_eq_stdClassSum_sum`（:168）：単位行列の指示関数の核の `GL_n(O/𝔪)` 上の和の類和に等しい。
- `detPeriod_insert`（:268）：法に素点 `v` を一つ足すと周期は `qPochhammer q n X = ∏_{l<n}(1 - q^l X)` 倍（`X = (α.frobValue n v)⁻¹`）。部分空間 `U ⊂ (O/v)^n` にわたる `heckePolyCoeff X U` の和を q 二項定理で計算（:220）。
- 使っているのは `Congruences/Selmer/ClassSums.lean` だけ（grep で確認）。OneLift のほかのファイルからは使われていない。

#### 1.5 AlgebraicPartIntegrality：代数的部分の整性と「一つの群環の元」

- 正規化した持ち上げ `p.trivialLift H ϑ`（CharacterLiftNorm:104）＝ `vacuumScale^{card n} · (star piMBar · jetScale)^{J} • X.trivialLift`（`J = rowLengthSum`）。`algPart = ‖φ‖²/N(Q)^{card n - 1}`、`integralAlgebraicPart = chosenGroupOrder · denomBound² · algPart`。
- `pointDatum`（:105）＝ `vacuumScale^{card n} •`（法 `levelModulus 1` での `identityBlockIndicator` の真空データ）、`pointKernel`（:116）＝ `kernelValue (star piMBar * jetScale) pointDatum`。
- `smul_kernelForm_apply`（:133）、`trivialLift_apply`（:161）：`φ(h) = Σ_{(類 c, 単数の族 A)} pointKernel(c.out · twistResidueLift A, h)`。
- 整性の鎖：`denomBound • pointKernel` のゲージ ≤ 1（:184、`l ∤ N(Q)`）→ `denomBound • φ ∈ integralForms j`（:212）→ `integralAlgebraicPart ∈ integralAway N(Q)`（:230。`chosenGroupOrder` は類和の安定化群の位数を消す）→ ひねりなしでは全素数で整（:254）。
  - `denomBound = M^{2f·2z} · (M d)^J` の出どころ（:186–207 の証明で確認）：データの分母 `M^{2 f card n}`（`standardData`）と、jet 一箱ごとの `M·d`（`boxes = J`）。
- 一つの群環の元：`trivialLift_apply_eq_sum_smul`（:284）で `ϑ'` 依存を `ϑ'(det g_a)⁻¹` に括り出し、`norm_sq_trivialLift_eq_sum`（:314）で `‖φ_{ϑ'}‖² = Σ_{a,b} ϑ'(det(g_b/g_a)) · kernelPairing a b`。`kernelPairing` は Q だけで決まり、`chosenGroupOrder·denomBound²` 倍すると `l ∤ N(Q)` で整（:343）。結論 `isIntegralMeasure_integralAlgebraicPart`（:369）：`ϑ' ↦ integralAlgebraicPart H ϑ'` は「Q の外で整な係数の U(1)(𝔸) の群環の元での評価」。

#### 1.6 AlgebraicPartSize：大きさ（jet の評価との関係）

- flat な対（微分なし）での無限素点側：核の値の共役の Gram ノルム ≤ `(M^f)^{card n} · exp(constantBound·(q₁·card n + 1)² + f·card n·log 4)`（:53、`sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` ＝ jet の大きさの評価を重さ 0 に適用したもの）→ `normSqAt σ ≤ e^{x^30}(e^{x^30} C)²`（:89、二つの類数がそれぞれ `≤ e^{x^30}`）→ `chosenGroupOrder·denomBound² ≤ e^{x^33}`（:126）→ `‖σ(integralAlgebraicPart)‖ ≤ e^{x^34}`（:142）。
- 共役のノルムの正確な形：`‖φ‖² = ‖vacuumScale^{n}‖² · M^J · ⟪A,A⟫`、`A = jetScale^J • X.trivialLift`（:205）。`‖σ⟪A,A⟫‖ = Ω^{-J} · a · ‖⟪Y.trivialLift, Y.trivialLift⟫‖`（:233、`map_trivialLift` を `σ` と `star∘σ∘star` に使う）。`log‖⟪Y.trivialLift,·⟫‖ = (定数) + (log dim + log‖L(k)‖) + Σ log rowLength!`、`|log‖L(k)‖| ≤ 4f`（:315）。合わせて
  `log‖σ‖φ‖²‖ = c + r + Σ_τ jetSize(c τ - z)`、`-4f ≤ r`、flat なら `r ≤ 4f`（:371）。
  ここで `jetSize j = log j! + j log(M/Ω)` で、`j!` は hook 数、`M^j` は `piMBar` のスケール、`Ω^{-j}` は共役で出る `t^{2j}`。つまり jet の大きさ `jetSize` はこの等式の右辺に「ちょうど」現れる（上からの評価ではなく等式＋有界な誤差 `r`）。
- 高さ：`heightLe_norm_trivialLift_sq`（:503）。main pair `p` に対し、同じ階数の flat な対 `q = emptyRowPair`（`ν = υ^{-z}` 型、:440）を取り、乗数 `H = q.integralAlgebraicPart / ‖φ_p‖²` を使う。`H·‖φ_p‖²` は全素数で整（1.5）、`log‖σH‖ ≤ x^33 + 8f - Σ jetSize(c-z) ≤ denominatorBudget - Σ jetSize(κ τ)`（未知の定数 `c` は p と q で打ち消す。`κ ≤ c - z` は :481）。

#### 1.7 TwistedValueHeights 前半（<676）：テスト形式を作る

- 道具：`exists_norm_le_norm_twisted_classSum`（:105、指標の直交性：ある平行移動 `z` と指標 `χ` で、ひねった類和／類数の ι ノルム ≥ `‖ι(s 1)‖`）、`exists_mul_eq_norm_map_le_norm_map_mul`（:164、乗法的な鳩の巣）、`pointForm_mem_integralForms`（:183）。
- `trivialLiftClassSum hq ϑ F`（:208）：flat な対 `q` の正規化持ち上げ `Ξ` の値で重みを付けた、U(m) 上の `F` の類和（係数 `chosenGroupOrder · d/N(Q)^{m-1} · ⟨1, d•Ξ h⟩`）。整な部分加群を保ち（:220）、`L(F h) = B·A·kernelForm g h i` なら `(N·vacuumScale^m • L)(類和) = B · integralAlgebraicPart · A`（:250）。
- シーソー：`2z` 個の添字を `12, 4, 4, 2z-20` の四ブロックに分け、ブロック対角点 `diag(1,h₂,h₃,h₁)` の点形式と `X.kernelForm g` の内積が四つの核の積に分かれる（:353）。後ろ三ブロックで `trivialLiftClassSum` を三重にとったもの `monomialKernelTestForm`（:576）はテスト形式で、`⟪Ξ, kernelForm g⟫ · N³ · vacuumScale^{2z-20+8} = ∏ rowLength!/α! · (三つの integralAlgebraicPart) · modKernel(χ, 1_{x₀}, α)`（:602）。
- 依存の流れ（担当範囲）：
  `CharacterLift`（核・持ち上げ・降下・共役）→ `CharacterLiftNorm`（担当外：ノルム＝L 値）→ `AlgebraicPartIntegrality`（整性・群環の元）＋`TwistedRatio`（担当外）→ `AlgebraicPartSize`（共役の大きさ・高さ）；`CharacterLift` → `CentralAction`（分母）；両方 → `TwistedValueHeights`（テスト形式、後半で高さ `6·denominatorBudget - directionAmount`）。`PeriodAtOne` は独立（Congruences/Selmer/ClassSums へ）。

---

### 2. 候補（重要な順）

#### D-1 〔F2・F7〕共役のノルムの式で、定数が段ごとに名無しで ∃ される（しかも半分は既に名前がある）
- 場所：`HeckeValues/CharacterLift.lean:737` `LValueData.map_trivialLift`（`∃ (t l : ℂ) (u : unitary (𝔸 _)), ‖t‖ = (√Ω)⁻¹ ∧ l ≠ 0 ∧ ∀ X …`）；`HeckeValues/AlgebraicPartSize.lean:233` `exists_norm_map_inner_trivialLift_eq_mul`（`∃ a : ℝ, 0 < a ∧ ∀ p H, … ∃ Y : LValueData D.E n, Y.toLevelPlaces = … ∧ (∀ τ, Y.rowLength (placePerm σ τ) = c τ - z) ∧ ‖σ⟪A,A⟫‖ = (√Ω)⁻¹^(2J) * a * ‖⟪Y.trivialLift, Y.trivialLift⟫‖`）；`AlgebraicPartSize.lean:371` `exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize`（`∃ c : ℝ, ∀ p H, ∃ r : ℝ, -(4f) ≤ r ∧ (HasEmptyRow → r ≤ 4f) ∧ log ‖σ ‖φ‖²‖ = c + r + Σ jetSize (c τ - z)`）。
- 何が起きているか：三段の ∃ が積み上がる。最後の定理の証明（:379–419）を読むと、`c = log vacuumFactor + log a + D.trivialLiftLogConstant n (levelPlaces .one)`、`r = trivialLiftLogError Y p.z`（＝`log dim + log‖L(z, …)‖`）と、`a` 以外はすでに名前付きの定義で与えられている（docstring にも "Rewritten using `trivialLiftLogConstant`, `trivialLiftLogError`"）。それなのに主張は `∃ c … ∃ r` のまま。`a` は `map_trivialLift` の `l`（と `σ' = star∘σ∘star` 側の `l`）から来るが、その出どころは主張からは読めない。共役データ `Y` も「∃ Y、条件三つ」で、`map_trivialLift` の中では `let Y := { … }` と構造体を主張内に直書きしている。
- 使う側 `heightLe_norm_trivialLift_sq`（:503）は「`c` が p と q で同じ」ことだけを使う（打ち消す）。
- どう直せそうか：(a) 共役データを定義にする（`LValueData.conjugate X σ μ ψ …` あるいは `CriticalPair` の共役）。(b) `σ` ごとの定数を定義にする（例 `conjugateLiftConstant D n σ : ℝ`）。(c) `r` を `trivialLiftLogError (共役データ) p.z` と書いた等式にし、`-4f ≤ r ≤ 4f` は `|log‖L(k)‖| ≤ 4f` と `0 ≤ log dim`（flat なら `dim = 1`）の二つの補題に分ける。そうすると「誤差 `r` の正体は L 値の対数と Weyl 次元の対数」が主張から読める。
- 確かさ：コードを読んで確かめた（:379–419、:233–246、:737–762）。`map_trivialLift` の `t, l, u` がどこで選ばれるかは証明本体（:762–817）を読んでいない。

#### D-2 〔F1〕`x^30`, `x^33`, `x^34`, `4f`, `8f` が主張に直書きで積み上がる
- 場所：`AlgebraicPartSize.lean:89` `normSqAt_trivialLift_le`（`≤ exp (D.x ^ 30) * (exp (D.x ^ 30) * C) ^ 2`）；`:126` `chosenGroupOrder_mul_denomBound_sq_le`（`≤ exp (D.x ^ 33)`）；`:142` `norm_map_integralAlgebraicPart_le`（`≤ exp (D.x ^ 34)`）；`:315` `trivialLiftLogConstant_spec` と `:371`（`4 * D.f` が四回）；`:544`（証明内 `D.x ^ 33 + 8 * D.f ≤ D.denominatorBudget`）；`:481` `negWeight_sub_z_mem_Icc`（`κ + x^42`）。担当外だが同じ数が続く：`TwistedValueHeights.lean:721`（`exp (x^34) ^ 2`）、`:750`（`f m b / k + 3 x^34`）。
- 数の出どころ（読めたもの）：
  - `x^30`：類数の評価 `card_stdClasses_le_exp`（UpperBound/Size/Estimates.lean:309、元は `log h_E ≤ x^30`、Reduction/Data/Sizes.lean:122）。U(1) と U(n) の二回。
  - `x^33`：`log(chosenGroupOrder) + 8 f z log M ≤ x^33`（`le_of_hasLogBound` で自動、:131–134）。`8 f z` は `denomBound² = M^{2·4fz}`。
  - `x^34`：`x^33 + 3·x^30 + 2 log C ≤ x^34`（:156、同じく自動）。
  - `4f`：`eulerProd_ne_zero_and_abs_log_norm_le`（`k ≥ 2` での L 値の対数の絶対値 ≤ `2·[E:ℚ] = 4f`、:340–345）。`8f = 4f + 4f`（p と q の誤差）。
  - `x^42`：`liftWeight_le_weight_add`（Reduction/Data/LevelAndTwists.lean:113）。
- どう直せそうか：「仮定の誤差がこれなら結論はこれ」の形。`normSqAt_trivialLift_le` は既に `C` を仮定にしているので、類数の上界も仮定（または名前付きの量 `classNumberBound`）にする：`normSqAt σ ≤ h_n · (h_1 · C)²`。`norm_map_integralAlgebraicPart_le` は `≤ (chosenGroupOrder·denomBound²) · h_n · (h_1·C)²` を主張にして、`≤ exp(x^34)` は「大きさの予算」の補題一つに分ける。`4f` は `D.lValueLogBound`（仮名）のような名前に。`heightLe_norm_trivialLift_sq` の中の `x^33 + 8f ≤ denominatorBudget` は、何と何の和が予算に収まるかを一か所（パラメータの章）に集める。
- 確かさ：コードを読んで確かめた。

#### D-3 〔F1・F4・F7〕ブロックの大きさ `12, 4, 4, 2z-20` が型と主張に直書き。`z ≥ 10` という条件が `card (RankOneIndex z) = 2z` に隠れている
- 場所：`TwistedValueHeights.lean:319` `testColumn`、`:353` `inner_pointForm_kernelForm`、`:452` `isTestForm_trivialLiftClassSum_pointForm`、`:563` `monomialBlockForm`、`:576` `monomialKernelTestForm`、`:602` `monomialKernelTestForm_spec`。定義は `Determinant/Twist/FitTwists.lean:105` `RankOneIndex z := (Fin 12 ⊕ Fin 4 ⊕ Fin 4) ⊕ Fin (2 * z - 20)`。
- 何が起きているか：`Fin 12`, `Fin 4`, `Fin (2 * p.z - 20)` が全主張にくり返され、結論にも `P.vacuumScale D.towerExp ^ (2 * p.z - 20 + 8)`、`stdClassSum X.chosenLevel 1 ^ 3` と出る。後者二つの出どころは読めた：`smul_apply_trivialLiftClassSum`（:250）が一回ごとに `N · vacuumScale^m` を出し、それを `m = 4, 4, 2z-20` で三回使う（`8 = 4+4`、`3` = 三ブロック）。`2 * z - 20` は自然数の引き算で、`IsMainPair.hasLiftRank : card (RankOneIndex z) = 2 z ∧ 2 ≤ z` が成り立つのは `z ≥ 10` のときだけ。つまり「`z ≥ 10`」が等式 `card = 2z` の形で述語に入っている。さらに `q.HasEmptyRow (Fin (2z-20))` は `q.z = z - 10 ≥ 2`、`q₂.HasEmptyRow (Fin 4)` は `q₂.z = 2` を意味するが、主張には書かれていない。なぜ第一ブロックが 12 なのかは担当範囲では読めなかった。
- どう直せそうか：ブロック分解を名前付きにする（例：構造体 `BlockSizes` か、`mainBlock := 12`、`auxBlock := 4` と `restBlock z := 2z - 20` の定義、`RankOneIndex` の四つの入射に名前：`monomialBlock`, `twistBlock`, `auxBlock`, `restBlock`）。`twistRow`（:312）は既にその一つ。`IsMainPair` には `10 ≤ z`（または `12 ≤ z`）を明示。`vacuumScale ^ (2z-20+8)` は `vacuumScale ^ (card n - 12)`（三ブロックの大きさの和）と書ける。
- 確かさ：コードを読んで確かめた（定義と主張）。「z ≥ 10 が隠れている」は `RankOneIndex` の定義からの計算。

#### D-4 〔F6・F5〕`trivialLift` が二つあり、「trivial」が何を指すか docstring ごとに違う
- 場所：`CharacterLift.lean:252` `LValueData.trivialLift`（`stdClassSum X.chosenLevel X.kernelForm`）；`CharacterLiftNorm.lean:104` `CriticalPair.trivialLift`（上のスカラー倍）。両方 `open` されて同じファイルで混ざる（`AlgebraicPartSize.lean:205–210` は一つの主張に両方）。
- 何が起きているか：docstring は、CharacterLift:249「The lift of the character of `X` … a multiple of the theta lift of the constant function `1`」、CentralAction:11「lift `New.LValueData.trivialLift` of the trivial character」、CentralAction:105「the lift of the constant function」、AlgebraicPartIntegrality:10「`trivialLift` be the lift of `ν ϑ`, a normalised theta lift」、AlgebraicPartSize:10「for the trivial twist」。数学的には「指標 `ν ϑ` は Weil 作用の側に入れて、U(1) 上の定数関数 1 を持ち上げたもの」で、ひねりが自明とは関係ない。さらに「trivial twist」（`TameChar.one`）という別の trivial が同じ文に出る（「`trivialLift H TameChar.one`」）。
- どう直せそうか：`LValueData.characterLift`（または `constantLift`）と `CriticalPair.normalizedLift` のように名前を分ける。CentralAction:11 の「of the trivial character」は直す。
- 確かさ：コードを読んで確かめた。

#### D-5 〔F5・F8・F6〕「ℓ で整」の言い方が五通り、ℓ 進の埋め込みの型が四通り
- 場所と形：
  - `weylGauge (ι := j) κ 0 h v ≤ 1`（AlgebraicPartIntegrality:186、TwistedValueHeights:188）
  - `∈ LevelPlaces.LevelForm.integralForms j`（`j : PadicPlace l`。AlgebraicPartIntegrality:214、CentralAction:174）
  - `∈ Seesaw.integralAway ϑ.normQ`（AlgebraicPartIntegrality:66, :231）
  - `∈ embValRing (ι := j)`（AlgebraicPartIntegrality:345）、`Submodule embValRing …`（TwistedValueHeights:222）
  - `‖ι x‖ ≤ 1`、`‖ι x‖ ≤ exp β`（`ι : ℂ ≃+* PadicAlgCl ℓ`。AlgebraicPartIntegrality:256、CentralAction:283, :335）
  - 埋め込み：`PadicPlace l`（インスタンス引数 `[PadicPlace l]` と明示引数 `j` の両方）、`ι : ℂ ≃+* PadicAlgCl ℓ`、`ι : ℂ →+* ℂ_[l]`（TwistedValueHeights:107）、`PrimePadicIso`（AlgebraicPartSize:504）。素数の文字も `l`（ほとんど）と `ℓ`（CentralAction）。
- 何が起きているか：同じ「ℓ 進で整」「ℓ 進の大きさ」が場所ごとに別の型で述べられ、定理をつなぐたびに変換が要る（例 `PadicPlace.ofIso`）。分母の大きさも `exp β`（CentralAction）、`l ^ h l`（`HeightLe`）、`padicValNat ℓ (…) * log ℓ` と単位が混ざる（CentralAction:336 `exp (β + padicValNat ℓ (Nat.card …) * log ℓ)`）。
- どう直せそうか：数については「`x` は `j` で整」を一つの述語（`embValRing` の元）に、「すべての `l ∤ N` で整」を `integralAway N` に統一して、`‖ι x‖ ≤ 1` 形はその展開として補題で出す。素数の文字を一つに。分母は「ℓ 進付値（対数）」の単位で統一。
- 確かさ：コードを読んで確かめた（主張の型）。統一が証明の都合上どこまでできるかは未確認。

#### D-6 〔F4・F6〕`TameChar.IsIntegralMeasure` は `ϑ` を取るが Q しか使わない。中身は「群環の元」なのに ∃ で展開してある
- 場所：`AlgebraicPartIntegrality.lean:63`
  ```
  def TameChar.IsIntegralMeasure (F : D.TameChar → ℂ) : Prop :=
    ∃ (α : Type) (_ : Fintype α) (u : α → unitary (𝔸 D.E)) (c : α → ℂ),
      (∀ a, c a ∈ Seesaw.integralAway ϑ.normQ) ∧
      ∀ ϑ' : D.TameChar, ϑ'.Q = ϑ.Q → F ϑ' = ∑ a, c a * ϑ'.toAutChar.1 (u a)
  ```
- 何が起きているか：`ϑ.IsIntegralMeasure F` と書くが、`ϑ` の指標は使わず `ϑ.Q`（と `ϑ.normQ`）だけ。使う側は `∀ ϑ : D.TameChar, ϑ.IsIntegralMeasure F`（Congruences/Selmer/ClassSums.lean:72）で、実質「すべての法 Q について」。`(α, u, c)` は `MonoidAlgebra (integralAway N) (unitary (𝔸 E))` の元一つ。同じ事情で `kernelPairing H ϑ`、`TrivialLiftIndex ϑ`、`liftPoint ϑ`、`pointDatum H ϑ` も Q だけで決まるのに `ϑ` を引数にし、「法 Q の自明な指標」を `ϑ.pow 0` で作っている（:288, :304 `pointKernel H (ϑ.pow 0) …`）。
- どう直せそうか：法 `Q`（＝`TameChar` の `Q, star_notMem, coprime` の部分）を独立の型にして、`IsIntegralMeasure Q F`、`kernelPairing H Q a b`、`TameChar.trivialAt Q` とする。述語は「`∃ μ : MonoidAlgebra (integralAway N(Q)) U(1)(𝔸), ∀ ϑ' の法が Q, F ϑ' = μ の ϑ' による評価`」。`norm_sq`（:74）は「群環の対合との積」と読める。
- 確かさ：コードを読んで確かめた。

#### D-7 〔F4〕`LValueData`／`CriticalPair`：選ぶもの・決まるもの・条件の内訳
- 場所：`CharacterLift.lean:123` `structure LValueData extends LevelPlaces E`。自前のフィールド 6：
  - 選ぶもの：（`LevelPlaces` の二族の場所）、`u1Char`
  - ほかから決まるもの：`rowLength`（`u1Char` の重さ `-(rowLength + ⌊card n/2⌋)` から決まる）、`tamePart`（`u1Char` の tame part）
  - 条件：`hasWeight`、`one_lt_card`、`unramified`
- 同じ形：`CriticalPair`（Derivatives/Field/ChosenPlaces.lean:287、9 フィールド。選ぶ：`character`, `z`。決まる：`negWeight`, `tamePart`。条件 5）、`TameChar`（Reduction/Data/LevelAndTwists.lean:264、7 フィールド。選ぶ：`toAutChar`, `Q`。決まる：`tamePart`。条件 4）。PeriodAtOne の `detPeriod n α c 𝔪 ψ`（:68）も `α`, `c`, `ψ` を別々に取り、定理の側で `[α.HasWeight (-c) ψ]` と結ぶ。
- 何が起きているか：「指標」と「その重さ・tame part」を並べて持ち、`HasWeight` で結ぶ形が全体の流儀。そのため `map_trivialLift`（:742–748）では `μ`, `ψ`, `e`, `m` を別々に全称化して等式の仮定（`_he : placePerm s σ = e`、`_hX_places : X.toLevelPlaces = S`、`_hm : card n = 2 * m`）で結ぶことになっている。また重さに `card n / 2`（自然数の割り算）が入り、偶数であることは構造体になく、後の定理で `card n = 2 * m` や `HasLiftRank` として毎回足される。
- どう直せそうか：`HasWeight` が重さ・tame part を一意に決めるなら（未確認）、`AutChar` に `weight`, `tamePart` の関数を用意し、構造体は「指標＋条件」に。少なくとも docstring に「選ぶのは場所と指標、`rowLength`・`tamePart` は指標から決まる」と書く。階数は `card n = 2k` を構造体（または `k` を引数）にして `⌊card n/2⌋` をなくす。
- 確かさ：フィールドの内訳はコードを読んで確かめた。「`HasWeight` が重さ・tame part を一意に決める」は名前と使われ方からの推測。

#### D-8 〔F7〕直線を入れる添字が `Nonempty.some` で選ばれている
- 場所：`CharacterLift.lean:109` `nonempty_unit_embedding`、`:114` `arbitraryIndexEmbedding`、`:146` `descentPair`（`incl := arbitraryIndexEmbedding …`）。使う側：`TwistedValueHeights.lean:312` `twistRow`（`arbitraryIndexEmbedding.trans (.trans .inl (.trans .inr .inl))`）、`:319` `testColumn`（`inclMatrix _ arbitraryIndexEmbedding` 二回と `(lValueData H.hasLiftRank .one).descentPair.incl`）。
- 何が起きているか：ブロックデータ（chosen places で「ある固定した基底ベクトルに還元する列」の指示関数）の「固定した基底ベクトル」が、選択公理で取った中身の見えない添字。`Fin 4` や `Fin (2z-20)` のように自然な最初の元がある場合でもそうなっている。`testColumn` の中では「各ブロックの任意の添字」が三つ別々に選ばれる。結果が添字の選び方によらないこと（ノルム公式には出ない）は主張になっていない。
- どう直せそうか：`LValueData` に「印を付けた添字 `i₀ : n`」を持たせる（選ぶものとして明示）か、`n` を `Fin (k+1)` 型に限って `0` を使う。あるいは「どの添字でも持ち上げは U(n) の置換行列で移り合う」を補題にして、任意性が無害だと読めるようにする。
- 確かさ：コードを読んで確かめた（定義）。「選び方によらない」補題の有無は探していない。

#### D-9 〔F5・F6〕「核」が多すぎる：同じテータ核の別の姿に別の名前
- 場所：CharacterLift `kernelValue`（:167）、`liftKernel`（:201、`thetaKernel … ⊤`）、`kernelForm`（:222）、（他ファイルの）`DescentPair.vectorKernelForm`（:429 で `kernelForm` と等しいと示す）、`pairThetaKernel`；スカラー版 `modKernel`（:407）と `modKernelStdSpace`（TwistedValueHeights:298、PeriodAtOne:61）；AlgebraicPartIntegrality `pointKernel`（:116）、`kernelPairing`（:302）；PeriodAtOne `detKernel`（:59）。
- 何が起きているか：`kernelForm g = kernelValue 1 blockDatum g ·`、`pointKernel = kernelValue (π̄·jetScale) pointDatum`、`kernelForm = vectorKernelForm (x, g)`（任意の `x`）、行が空なら座標が `modKernel …`（:405）＝`modKernelStdSpace …`（TwistedValueHeights:292、こちらは法を `levelModulus 2` の倍数に一般化しただけ）。引数の並びも違う：`modKernel S T a b 𝔪 Ψ P (1,g) (1,h)` と `modKernelStdSpace S a b 𝔪 Ψ P (1,g) h`、PeriodAtOne では `modKernelStdSpace (stdSpace E n) α α 𝔪 Ψ P 1 g`。「どの核がどの核の特殊化か」が名前からは読めない。
- どう直せそうか：一つの親（データ `f` とスケール `c` をとる `kernelValue`）に対する特殊化として命名をそろえる（例 `kernelValue` → `jetKernel`、`kernelForm` → `blockKernelForm`、`pointKernel` → `scaledPointKernel`）。`kernelForm_of_rowLength_eq_zero`（:405）と `kernelForm_eq_modKernelStdSpace_of_hasEmptyRow`（TwistedValueHeights:292）は後者（一般の法）だけ残せそう。`LValueData.kernelForm_eq_vectorKernelForm` があるなら、`kernelForm` を最初から `vectorKernelForm (1, g)` で定義できないか。
- 確かさ：等式の関係はコードを読んで確かめた。一本化できるかは未確認。

#### D-10 〔F5・F8〕U(1) の類数・類の添字・主合同レベルが別々の形で出る
- 場所：
  - レベル：`LValueData.chosenLevel`（CharacterLift:247、`levelOf X.chosenPlace ⊥`）と `Data.chosenLevel`（UpperBound/Objects/LiftChains.lean:469、`levelOf D.chosenPlace ⊥`）。AlgebraicPartIntegrality:163 は `D.chosenLevel`、TwistedValueHeights:256 は `(lValueData …).chosenLevel`。
  - 類数：`Nat.card (StdClasses Y.chosenLevel)`（CentralAction:283, :336、AlgebraicPartSize:97）と `stdClassSum X.chosenLevel 1`（複素数。TwistedValueHeights:256, :620）と `classSum Γ K 1`（:113）。
  - 類の代表：CentralAction は `s : StdClasses _ → Gf` と `hs : ∀ c, DoubleCoset.mk … (s c) = c` を仮定に取り（:203–205, :245–247）、AlgebraicPartIntegrality は `c.1.out` を使う（:164, :275）。
  - 「安定化群が自明」：`h_aut : ∀ g, classAut stdRatPoints Y.chosenLevel g = ⊥` が CentralAction の四つの定理と TwistedValueHeights:109 の仮定にくり返される。一方 `D` については `D.classAut_eq_bot_of_le_chosenLevel` で証明できる事実（AlgebraicPartIntegrality:167 で使用）。
  - 添字型：`trivialLift_apply`（:163）は `StdClasses (n := Unit) D.chosenLevel × TwistGL (D.levelPlaces ϑ) Unit` を直書きし、その後で同じ型を `TrivialLiftIndex ϑ`（:269）、同じ点を `liftPoint`（:274）と名付ける。
- どう直せそうか：`TrivialLiftIndex`/`liftPoint` を先に定義して `trivialLift_apply` をそれで述べる。類数は一つの名前（`u1ClassNumber`）にして、`stdClassSum … 1 = Nat.card …`（安定化群が自明のとき）を補題に。`h_aut` は名前付きの述語（`IsNeat Γ K` など）に。
- 確かさ：コードを読んで確かめた。

#### D-11 〔docstring と中身が合わない〕`trivialLiftVolumeFactor` の docstring は古い存在定理の文
- 場所：`AlgebraicPartSize.lean:298–307`。
- 何が起きているか：定義は `(stdSpace D.E n).quotMeasure.real ⊤ * (stdSpace D.E Unit).quotMeasure.real ⊤ / eulerProd placeSign (card n / 2)`（二つの体積の積を Euler 積で割った数）なのに、docstring は「Size of the squared norm of a lift without twist. … There is a constant `c` such that for all data `Y` … `log ‖⟪φ, φ⟫‖ = c + r + ∑ τ, log (Y.rowLength τ)!` with `-4 f ≤ r` …」と定理の文のまま（最後の一行だけ "Rewritten … as the volume factor and the local unit orders"）。その定理の内容は `trivialLiftLogConstant_spec`（:315）にあり、そちらの docstring は「Uniform bound and identity of `exists_log_norm_inner_trivialLift_eq` for this constant.」の一行で、もう無い定理名を指す。
- 関連：`trivialLiftLogError`（:294）は `log (dim) + log ‖L(k)‖` で、「error」という名前だが中身は L 値の対数（主項の一部）。引数 `k` は `card n / 2` でなければ意味がないのに自由変数。`trivialLiftLogConstant` の docstring も「Logarithmic constant of `exists_log_norm_inner_trivialLift_eq`, before any twist restrictions」で、何の対数か（体積因子 × `∏(q_w - 1)`）を言わない。
- どう直せそうか：定理の文を `_spec` 側の docstring に移し、定義には中身（何の体積、何の Euler 積＝`ζ_F(2k)` か）を書く。`trivialLiftLogError` は `logDimMulLValue` のような名前にし、`k` は `card n / 2` から取る。
- 確かさ：コードを読んで確かめた。

#### D-12 〔F7〕`_spec` で束ねた連言
- 場所：
  - `AlgebraicPartSize.lean:315` `trivialLiftLogConstant_spec`：`⟪φ,φ⟫ ≠ 0 ∧ -(4f) ≤ err ∧ (rowLength = 0 → err ≤ 4f) ∧ log‖⟪φ,φ⟫‖ = const + err + Σ log rowLength!` の四つ。名前は「定数の仕様」だが、中身は「持ち上げは 0 でない」「L 値の対数の上下の評価」「ノルムの対数の公式」という別々の三つの事実。
  - `AlgebraicPartSize.lean:188` `starConjugateEmbedding_spec`：`(∀ x, σ' x = star (σ (star x))) ∧ placePerm s σ' = placePerm s σ`。一つ目は定義から `rfl` に近い。名前の「Embedding」も合わない（`Gal(ℂ/K)` の元。`star ∘ σ ∘ star`）。
  - `AlgebraicPartSize.lean:462` `emptyRowPair_spec`：`(rankTwist p.character n = χ.val.1 ∧ p.tamePart = χ.val.2) ∧ p.HasEmptyRow n`。
  - `TwistedValueHeights.lean:602` `monomialKernelTestForm_spec`：内積の公式 ∧ `IsTestForm`。
- どう直せそうか：それぞれ独立の補題に（`inner_trivialLift_self_ne_zero`、`abs_log_norm_L_le`、`log_norm_inner_trivialLift_eq`；`starConjugate_apply`、`placePerm_starConjugate`；`emptyRowPair_hasEmptyRow`；`inner_monomialKernelTestForm_kernelForm`、`isTestForm_monomialKernelTestForm`）。
- 確かさ：コードを読んで確かめた。

#### D-13 〔F6〕`HasEmptyRow`＝「flat」＝「行の長さ 0」、三通りの言い方。しかも `HasLiftRank` を抱えている
- 場所：定義 `CharacterLiftNorm.lean:72`（`(∀ τ, p.negWeight τ = p.z) ∧ p.HasLiftRank n`）。docstring：AlgebraicPartSize:11「flat pairs (`HasEmptyRow`, `c = z`)」、:50, :122, :136「flat pair」、TwistedValueHeights:202「flat (`HasEmptyRow` …)」、:244「have an empty row」；CharacterLift:393, :405 は `h_rowLength : X.rowLength = 0`；AlgebraicPartSize:320 は `∀ τ, Y.rowLength τ = 0`。変数名も `hp`/`hq`/`H`/`h_flat`。
- 何が起きているか：同じ条件（微分なし、重さ自明）に三つの語。`HasEmptyRow n` は階数の条件 `HasLiftRank n` を第二成分に持つので、使う側は `hp.2`（AlgebraicPartSize:57, :145）と `hp.hasLiftRank`（:472 で補題として同じものを定義）が混ざる。`n` に依存するのは `HasLiftRank` の部分だけ。
- どう直せそうか：「行が空」（`p.IsFlat : ∀ τ, c τ = z`、`n` によらない）と階数の条件を分け、語を一つに。
- 確かさ：コードを読んで確かめた。

#### D-14 〔F6〕同じ文字が別の意味（担当範囲内の一覧）
- `m`：`D.m`（持ち上げの個数。AlgebraicPartSize:495）／階数の半分（`card n = 2 * m`。CharacterLift:626, :743）／ブロックの階数（`Fin m`。TwistedValueHeights:200–258）。
- `q`：`CriticalPair`（TwistedValueHeights `q q₂ q₃`）／素点のノルム（docstring と `v.q`）／`P.q₁`（AlgebraicPartSize:59）。
- `p`：`CriticalPair`（全体）。素数は `l`/`ℓ`。ただし `weylGauge (p := l)`（TwistedValueHeights:188）。
- `l`：素数／定数 `l : ℂ`（CharacterLift:618, :739）／Harish-Chandra パラメータ（:91）／`HasLogUpper … l` の対数上界（AlgebraicPartIntegrality:94）／添字 `l < card n`（PeriodAtOne）。
- `z`：対の点 `p.z`／U(1)(𝔸_f) の元（CentralAction 全体、CharacterLift:284, :445）／固有値系 `z : FinPlace E → ℕ → ℂ`（CharacterLift:542）。
- `c`：スケール（`kernelValue c`）／重さ `c τ`（PeriodAtOne、`CriticalPair` の docstring）／類（CentralAction `s c`）／係数（`IsIntegralMeasure`）／整数ベクトル（TwistedValueHeights:358）／定数（AlgebraicPartSize:374）。
- `X`：`LValueData`（CharacterLift、TwistedValueHeights）／多項式の変数の値 `X : ℂ`（CentralAction:154、PeriodAtOne:261）。CentralAction では `LValueData` は `Y`。
- `H`：`HasLiftRank` の証明／剰余群（CharacterLift:93）／高さの乗数（`HeightLe`）。
- `j`：`PadicPlace l`／main pair の番号（`IsMainPair j`）／jet の階数（`jetSize j`）。`isTestForm_trivialLiftClassSum_pointForm` では `{j : ℕ}` と docstring の `j : ℂ → ℂ_l` が同居。
- `t`：`D.t = 5r`／定数 `t : ℂ`（CharacterLift:739）／`t = card n - card r`（:537）。
- `ψ`：tame part（全体）／群の元（TwistedValueHeights:165）。`χ`：`AutChar`／`tameChars` の元／法 𝔪 の指標。
- 「tame character」：`D.TameChar`（法 Q、chosen places の外）と `tameChars D.finite_isChosen.toFinset`（chosen places で分岐する重さ 0 の指標と tame part の対。Lib の定義）の両方がこう呼ばれる（AlgebraicPartSize:438 `emptyRowPair` の docstring「over a tame character」は後者）。
- 「normalized」：`normalizedDescent`、`normalizedCentralOp`（`charV(det z)` 倍）、「normalised lift」（`vacuumScale^n (π̄ jetScale)^J` 倍）で三種類の正規化。
- どう直せそうか：対は `p, q` をやめて `𝔭`…ではなく `(ν, z)` に合わせた名前、素数は `ℓ` に統一、U(1) の元は `u`、など規約を一つ決める。
- 確かさ：コードを読んで確かめた。

#### D-15 〔F3〕`levelModulus c (b : Bool)` の真偽値で法を選ぶ
- 場所：使う側 `CharacterLift.lean:408`（`X.levelModulus 2`）、`AlgebraicPartIntegrality.lean:107`（`levelModulus 1`）、`TwistedValueHeights.lean:320, :333, :357, :376, :454, :565, :579, :607, :625`（`levelModulus 1 false`）、`:294`（`levelModulus 2`）。定義は Lib/General/Algebra/LevelModulus.lean:74（`M^c · Q` if `b` else `M^c`。Lib は対象外）、New 側の包み `twistModulus (c) (b : Bool := true)`（UpperBound/Objects/Rows.lean:113）。
- 何が起きているか：`levelModulus 1 false` は「chosen places の積 M」、`levelModulus 1` は「M·Q」、`levelModulus 2` は「M²·Q」。`false` が何を消すのかは定義を見ないと分からない。
- どう直せそうか：New 側に `chosenModulus := levelModulus 1 false`、`fullModulus c := levelModulus c true` の略称（`chosenModulusSq` は GluedLattices:107 に既にある）。
- 確かさ：コードを読んで確かめた。

#### D-16 〔F1〕核の値の上界が主張に式のまま書かれ、証明でもう一度書かれる
- 場所：`AlgebraicPartSize.lean:57–59` `sqrt_weylNormSq_pointKernel_le`（`≤ (D.M ^ D.f : ℝ) ^ card n * exp (P.constantBound * (P.q₁ D.towerExp * card n + 1) ^ 2 + D.f * card n * log 4)`）と `:148–149`（同じ式を `let C` で再掲）。
- 何が起きているか：docstring は「has a bound that depends on `D` and `card n` only」としか言わず、式の意味（`M^f` = 法のノルム＝`ResidueRing` の元の数、`log 4`＝`schurGrowthExponent` 由来の `2+2`、`constantBound·(q₁ n+1)²`＝`jetSizeBound`）は証明（:60–82）を読まないと分からない。
- どう直せそうか：`D.pointKernelBound n : ℝ`（仮名）として定義し、docstring に三つの因子の出どころを書く。または一般の `jetSizeBound` の式のまま（特殊化せず）述べる。
- 確かさ：コードを読んで確かめた。

#### D-17 〔F1〕`denomBound` の指数
- 場所：`CharacterLiftNorm.lean:81`（担当外の定義だが担当範囲の中心）`D.M ^ (2 * D.f * (2 * p.z)) * (D.M * P.d) ^ p.rowLengthSum`。使う側 `AlgebraicPartIntegrality.lean:184`、`AlgebraicPartSize.lean:126`。
- 何が起きているか：docstring は `M^(4 f z) (M d)^j` とだけ。出どころは :186–207 の証明で読める：`datumDenom = (M^1)^(2 f · card (n × Unit))`（真空データの分母、`card n = 2z`）と、jet の箱一つごとの `M^1 · d`（箱の数＝`rowLengthSum`）。`2 z` は階数 `card n` であって `z` そのものではないが、定義は `p.z` で書かれ `n` によらない（`HasLiftRank` の下でだけ意味が合う）。
- どう直せそうか：`denomBound = datumDenom(card n) * jetDenom ^ rowLengthSum` と二つの名前付きの因子の積にし、「データの分母」「微分一回の分母」と読めるようにする。
- 確かさ：コードを読んで確かめた。

#### D-18 〔F7〕`isTestForm_trivialLiftClassSum_pointForm` の仮定 `h_fix` が証明の都合の形
- 場所：`TwistedValueHeights.lean:456–461`
  ```
  (h_fix : ∀ {R : Type} [Field R] [CharZero R] {g : D.Φ → GL (RankOneIndex p.z) R},
    (∀ τ a b, (g τ).val b (.inl (.inl a)) = if b = .inl (.inl a) then 1 else 0) →
    weylRep … g *ᵥ ((↑) ∘ c) = (↑) ∘ c)
  ```
- 何が起きているか：数学的には「整数ベクトル `c` は、第一ブロックの列を動かさない行列（放物型部分群の一部）で固定される」＝「`c` は第一ブロックの変数だけの多項式に対応する」。それを「標数 0 のすべての体 `R` 上の、各 τ の GL の族」で全称化した形で仮定にしている。実際に使うのは `integralWeylCoefficients X (.trans .inl .inl) α`（:570）だけ。
- どう直せそうか：`c` を仮定つきの任意のベクトルにせず、最初から `monomialBlockForm`（`integralWeylCoefficients`）について述べる。あるいは「第一ブロックに台を持つ」を述語にする。
- 確かさ：主張はコードを読んで確かめた。なぜすべての体が要るかは証明（:467–559）を読んでいない。

#### D-19 〔F5〕ほぼ同じ補題・同じ前置きのくり返し
- `CentralAction.lean:117` `commute_algFormRep_scalarFin`（`Commute …`）と `:125` `algFormRep_scalarFin_apply_comm`（その適用形。証明は一行で前者から）。`Y : LValueData` を引数に取るが重さしか使わない。
- `CentralAction.lean:276` と `:328`：仮定がまったく同じ二つの定理（docstring も九割同じ）。前者（類数倍の内積）は後者のためだけに使われる（grep で確認）。
- CentralAction の docstring 六つが「Let `Y` be data for a theta lift from `U(1)` to the definite `U(n)` over the CM field `D.E`, with space of algebraic forms …」で始まる。AlgebraicPartIntegrality は「Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`) …」を九回。節の冒頭に一度書けば足りる。
- `CharacterLift.lean:405` と `TwistedValueHeights.lean:292`（D-9 に書いた）。
- `AlgebraicPartIntegrality.lean:133` `smul_kernelForm_apply` の左辺の係数 `vacuumScale ^ card n * (star piMBar * jetScale) ^ rowLengthSum` は `CriticalPair.trivialLift` の定義の係数と同じ式（CharacterLiftNorm:105）、`AlgebraicPartSize.lean:205` でもう一度分解される。名前（`liftScale` など。TwistedRatio:187 に `algPartLiftScale` がある）を一つ付ければ三か所が読める。
- 確かさ：コードを読んで確かめた（`algPartLiftScale` の中身は見ていない）。

#### D-20 〔F8〕`‖φ‖²` の型が場所ごとに違う
- 場所：`(‖trivialLift H ϑ'‖ : ℂ) ^ 2`（AlgebraicPartIntegrality:316）、`inner ℂ φ φ`（AlgebraicPartSize:153, :318）、`normSqAt σ : ℝ`（:94）、`‖trivialLift …‖ ^ 2` を `PrimePadicIso → ℂ` の定数族として（:504）、`algPart : ℂ`（CharacterLiftNorm:112、「viewed in ℂ」）、`log ‖σ (‖φ‖ ^ 2)‖`（:377、実数を ℂ に入れて σ を当てる）。整数の因子も `(D.chosenGroupOrder * p.denomBound ^ 2 : ℕ)` を ℂ に（定義）と ℝ に（AlgebraicPartSize:128）。
- 何が起きているか：ガロア共役と ℓ 進ノルムを取るために複素数に入れているのだが、「実数 `‖φ‖²` の σ 共役」が何を意味するか（`‖φ‖²` は代数的数で、その共役）は主張からは読みにくい。
- どう直せそうか：`normSq φ : ℂ := inner ℂ φ φ`（代数的数として）を一つの名前にして、すべての主張をそれで書く。
- 確かさ：コードを読んで確かめた。

#### D-21 〔F2〕`exists_norm_le_norm_twisted_classSum` と鳩の巣：存在で選ぶ `z, χ` と `φ, χ`
- 場所：`TwistedValueHeights.lean:105`（`∃ z : Gf E Unit, ∃ χ : tameChars S, ‖ι (s 1)‖ ≤ ‖ι (classSum … (χ(det(g z)) · s(g z)) / classSum Γ K 1)‖`）、`:164`（`∃ φ χ : G, φ * χ = ψ ∧ ‖ι V‖ ≤ ‖ι (a φ * b χ)‖`）。
- 何が起きているか：どちらも「平均が大きいので、どれか一つは大きい」（非アルキメデスの三角不等式）で、選ばれるものは本当に存在だけ。元の等式（`s 1 = (1/h) Σ_χ Σ_z …`、指標の直交性）が主張になっていれば、選ぶ理由が読める。
- どう直せそうか：等式（直交関係）を独立の補題にし、存在はその系として短く。優先度は低い。
- 確かさ：主張と docstring からの推測（証明本体 :114–160 は読んでいない）。

#### D-22 〔F6・配置〕ファイルの題・名前空間と中身
- `PeriodAtOne.lean`：題「(used in rank two for the L-value at z = 1)」、名前空間 `New.Rows`。中身は `(I_n, I_n)` の行列式核の周期と Euler 因子で、OneLift の他ファイルからは使われず Congruences/Selmer/ClassSums だけが使う。ファイル名の「AtOne」は使われ方（z = 1）で、中身（detPeriod、法に素点を足すと `qPochhammer` 倍）を表さない。`detPeriod_insert` は `v` が分裂することを仮定に書かない（`Modulus` が共役と素という条件から出るのだろうが、主張からは読めない。途中の補題 :223 は `h_split : v.IsSplit` を取る）。
- `CharacterLift.lean` に一般の補題が同居：`LevelPlaces.LevelForm.inner_eq_petersson`（:89、任意の `LevelPlaces` と重さ）、`DescentPair.heckePolyOnForms_liftHeckeRoot_eq_zero`（:540、任意の `DescentPair`）、`schurJet_rename_perm`（:575）、`onHom_mul_scalarFin_inv`（:590）。
- `LValueData` という名前：中身は「U(1) からの持ち上げのデータ」で、L 値は後で出てくる結果。`CriticalPair.lValueData` も同様。
- `chosenGroupOrder`（UpperBound/Objects/LiftChains.lean:426）：`GL_{r t}` の位数の積で、役割は「安定化群の位数の公倍数」。`integralAlgebraicPart` の定義に入っているのに、名前からは役割が読めない。
- `TwistedValueHeights.lean:78, :105` の二つは `_root_.New.` の一般補題、`:164` は純粋な群論の補題で、`New.Data` 名前空間に置かれている。
- 確かさ：コードを読んで確かめた（`detPeriod_insert` の分裂の件は、`Modulus` の定義を読んでいないので推測）。

#### D-23 〔F7〕`map_trivialLift` と `map_pairWeilFinite_blockDatum`：仮定が「等式でつなぐ」形、同じ共役データを二通りに述べる
- 場所：`CharacterLift.lean:617`（`(Y : LValueData …) (hY_places : Y.toLevelPlaces = X.toLevelPlaces) (hY_char : ∀ u, u.fst = 1 → Y.u1Char.val u = σ (X.u1Char.val u))`）と `:737`（`let Y := { toLevelPlaces := X.toLevelPlaces, rowLength := fun τ ↦ X.rowLength (e.symm τ), u1Char := μ, … }`、`_he : placePerm s σ = e`、`_hX_places : X.toLevelPlaces = S`、`_hm : card n = 2 * m`）。
- 何が起きているか：前者は「`Y` が与えられ、条件二つ」、後者は「`μ, ψ, e, m` が与えられ、`Y` を主張の中で組み立てる」。`map_pairWeilFinite_blockDatum` はさらに `L`（σ 半線形写像）についての仮定 `hL_scale`, `hL_schrodinger`（`l`, `z`, `b` が現れる）を取り、これが `map_trivialLift` の `∃ t l u` の源らしい（`l` と `u = z` の対応は名前から）。数学の主張は「σ(持ち上げ) = 定数 ×（共役指標の持ち上げ）」の一行。
- どう直せそうか：D-1 (a) の共役データの定義を使い、仮定は「`μ` は `σ∘χ` の有限部分を持つ指標」の一つの述語（`IsConjugateOf σ X.u1Char μ`）に。
- 確かさ：主張はコードを読んで確かめた。`∃ t l u` の源が `hL_*` であることは名前と docstring からの推測。

#### D-24 〔そのほか〕細かいもの
- `AlgebraicPartIntegrality.lean:106`：`vacuumScale ^ Fintype.card (n × Unit)`、ほかは `^ card n`（:135、CharacterLiftNorm:105）。同じ数。
- `AlgebraicPartIntegrality.lean:94`：名前のない instance `D.HasLogUpper p.z l`（`HasLogUpper := D.HasLogBound true`、Reduction/Data/Magnitudes.lean:174。真偽値で上界／下界を選ぶ F3 の例だが定義は担当外）。大きさの不等式が型クラスの探索（`le_of_hasLogBound`）で出るので、D-2 の `x^33`, `x^34` が「何の和か」は証明にも書かれない所がある（:134, :157 は `simpa … using D.le_of_hasLogBound`）。
- `TwistedValueHeights.lean:372, :615`：主張の中の `let u : D.TameChar := TameChar.one`（略記だけの let）。同じ主張で `.one` と `u` が混ざる。
- `TwistedValueHeights.lean:319`：`testColumn` の引数名 `hE : p.IsMainPair j`（ほかは `hp`）、`H`（ほかは `hq`）。
- `AlgebraicPartSize.lean:472`：`HasEmptyRow.hasLiftRank` に docstring なし（`h_flat.2` と同じ）。
- `AlgebraicPartSize.lean:440`：`emptyRowPair` の docstring「of half the specified rank」は `z := card n / 2` のこと。偶数性は定義では要求せず `_spec` で要求（`h_even`）。指標が `ν · (υ^z)⁻¹`（splitting character の冪で重さを `-z` にする）であることは定義を読まないと分からない。
- `CentralAction.lean:44`：`centralRep` は `Gf D.E Unit`（U(1)(𝔸_f)）の表現だが `U.det (by simp)` を経由して `unitary (𝔸f)` のスカラーに移す。`normalizedCentralOp` は `detFin 1 z`。U(1) の元の表し方が `Gf E Unit`（1×1 行列）、`unitary (𝔸f E)`、`unitary (𝔸 E)`（無限成分つき、`(1, g)`）と三つあり、`G.det (s := 1) (1, liftPoint ϑ a)`（AlgebraicPartIntegrality:287）のような変換が主張に出る（F8 に近い）。
- `CharacterLift.lean:183–194`：`charW_hasWeight`, `charV_hasWeight` が `instance`（`X` に依存する事実を型クラスで運ぶ）。
- 確かさ：コードを読んで確かめた。

---

### 3. 読んだ範囲

| ファイル | 読んだ範囲 |
|---|---|
| CharacterLift.lean | 全部の主張を読んだ（写し全体＋`map_trivialLift` の主張の前半 :737–762 を元ファイルで。:762 以降の結論の式の残りは docstring で確認、元の行は読んでいない）。証明本体は読んでいない。 |
| CentralAction.lean | 全部の主張を読んだ。証明本体は読んでいない。 |
| PeriodAtOne.lean | 全部の主張を読んだ。証明本体は読んでいない。 |
| AlgebraicPartIntegrality.lean | 全部の主張を読んだ。証明は `weylGauge_denomBound_smul_pointKernel_le_one`（:186–207）だけ読んだ。 |
| AlgebraicPartSize.lean | 全部の主張を読んだ（`let` で始まる :205, :233 は元ファイルで結論まで）。証明は :57–82, :94–134, :145–163, :323–361, :379–419, :483–558 を読んだ。 |
| TwistedValueHeights.lean（<676） | 全部の主張を読んだ。証明本体は読んでいない。676 行以降は対象外（D-2 で数の続きとして :721, :750 の主張だけ引用）。 |

担当外で定義だけ確かめたもの：CharacterLiftNorm.lean:55–120（`HasLiftRank`, `HasEmptyRow`, `denomBound`, `lValueData`, `trivialLift`, `algPart`, `integralAlgebraicPart`）、`CriticalPair`、`IsMainPair`、`RankOneIndex`、`TameChar`/`Twist`/`TameChar.pow`、`chosenGroupOrder`、`Data.chosenLevel`、`IsTestForm`/`IsOrthogonalToFalseLifts`/`DenominatorLe`、`HeightLe`、`normSqAt`、`jetSize`、`denominatorBudget`、`levelModulus`（Lib）、`tameChars`（Lib）。

---

# ファイルごとの読んだ範囲（まとめ）

「全部の主張」は、全ての定義・構造体の本文と、全ての定理・補題の docstring と主張（型）を読んだという意味です。証明の本体は、括弧の中に書いた所だけ読みました。

| ファイル | 読んだ範囲 | 読んだ者 |
|---|---|---|
| ComparisonOperator/ExchangeData.lean | 全部の主張。証明は読んでいない | 書き手 |
| ComparisonOperator/OneExchange.lean | 全部の主張。証明は読んでいない | 書き手 |
| ComparisonOperator/ThreeExchanges.lean | 全部の主張（`let` で始まる :446 は元ファイルで結論まで）。証明は :231–235 の注釈だけ | 書き手 |
| ComparisonOperator/FirstFactors.lean | 全部の主張（`leftSidePhase_spec` :596–621 は元ファイルで結論まで）。証明は読んでいない | 書き手 |
| ComparisonOperator/GluingMaps.lean | 全部の主張。証明は読んでいない（`glue` の定義の中の証明項は見た） | 書き手 |
| ComparisonOperator/GluedForms.lean | 全部の主張。証明は読んでいない | 書き手 |
| TestedForms.lean | 全部の主張。証明は読んでいない | 書き手 |
| ComparisonOperator/DeterminantProducts.lean | 全部の主張。証明は読んでいない | 下請け（B 節） |
| ComparisonOperator/LineCoordinates.lean | 全部の主張。証明は五つ（B 節 2 に一覧） | 下請け（B 節）。書き手は :284–299、:366–385 だけ |
| ComparisonOperator/ProductsSpan.lean | 全部の主張。証明は四つ。`exists_sum_choiceFn_eq_integral`、`integral_mul_sum_choiceFn_eq_zero` の証明は読んでいない | 下請け（B 節） |
| ComparisonOperator/ThetaKernelEstimates.lean | 全部の主張。証明は二つ | 下請け（B 節） |
| ComparisonOperator/GluedLattices.lean | 全部の主張。証明は二つ | 下請け（B 節） |
| FalseLifts/BottomOfTower.lean | 全部の主張。証明は読んでいない | 下請け（C 節） |
| FalseLifts/HyperbolicPlaneStep.lean | 全部の主張。証明は :399–424、:443–485 | 下請け（C 節） |
| FalseLifts/PeriodsOfFalseLifts.lean | 全部の主張。証明は :137–188 | 下請け（C 節） |
| HeckeValues/CharacterLift.lean | 全部の主張。ただし `map_trivialLift` の結論の式（:762 以降）は docstring で確かめただけ | 下請け（D 節） |
| HeckeValues/CentralAction.lean | 全部の主張。証明は読んでいない | 下請け（D 節） |
| HeckeValues/PeriodAtOne.lean | 全部の主張。証明は読んでいない | 下請け（D 節） |
| HeckeValues/AlgebraicPartIntegrality.lean | 全部の主張。証明は :186–207 | 下請け（D 節） |
| HeckeValues/AlgebraicPartSize.lean | 全部の主張。証明は大半 | 下請け（D 節） |
| HeckeValues/TwistedValueHeights.lean（676 行より前） | 全部の主張。証明は読んでいない。書き手は :756 の注釈と `Fin 12` の出る行を grep で見た | 下請け（D 節） |

**読めなかった・確かめていないこと。**

- 第一の塊がなぜ 12 か（依頼の ④ との関係）。ソースの注釈「12 (the derivative)」と、12 変数の単項式 α の核が残ることまでは読めたが、12 という数の理由は担当範囲に無い。
- W♭ の階数がなぜ 6m + 1 か、`z_* = 7(m/2) + k/2` と `n = j + (t − 11m − 1)/2` の由来。A-2、A-11 に書いた対応は書き手の計算で、Lean の補題としては確かめていない。
- 交換の等式そのもの（`exists_mul_stdClassSum_eq_integral_modKernel`）は New の中に宣言が見つからず（Lib にあると思われる）、主張を読んでいない。
- `D.e₀` と `IsTestForm` の `tupleIdem (X − 1)` の関係、`ker normalizedDescent` と `(range goodLift)ᗮ` が同じ空間かどうか（A-6）。
- `map_trivialLift` の `∃ t l u` がどこで選ばれるか、`eq_zero_of_heckePolyOp_eq_zero` の閾値 `q^(card m + 1)` と `exists_col_k_mem_latticeBall` の 2 の出どころ、`supportedOn` の定義（C 節・D 節の各候補に記載）。
- 証明の本体は、上の表に書いた所のほかは読んでいない。「一度しか使われない」「どこからも使われない」という記述は、grep で確かめたと書いたものだけが確かめたもの。
