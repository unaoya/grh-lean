# UpperBound のリファクタリング候補（調査報告）

対象は `/Users/sugakubunka/LEAN_Projects/grh-lean/grh-snapshot/src/New/UpperBound/`。ファイルは一切書き換えていません。場所はすべて `UpperBound/` からの相対パスです。「確かさ」は各項目の末尾に書きました。Seesaw、Kernels、ElementaryDivisors は定義の一覧とごく一部の本体しか見ていないので、そこからの候補はほとんど出していません（末尾の一覧を参照）。

## 9. 重さ・パラメータの関係表

定義はすべて本体を読んで確かめました。「使われる所」は `src/New` 全体を名前で検索した結果です。

| 名前 | 場所 | 型・添字 | 2倍か | 定義（何から決まるか） | 使われる所 |
|---|---|---|---|---|---|
| `weight τ` (κ) | Reduction/Data/AdmissibleData.lean:144（`Data` の体） | `ℕ` | — | **基本**。`weight_eq`：b-場所で `natB`、他で `a / x₁` | 全体 |
| `halfGap`, `gap`, `reducedHalfGap` | 同 :219–225 | `ℕ` | — | `r^8`、`2·halfGap`、`halfGap − (t+1)/2` | 全体 |
| `shiftedWeight i σ` | 同 :256 | `ℕ` | — | `weight σ + (i+1)·halfGap` | `liftWeight`、`targetParameter` の定義と、大きさの補題 2 本だけ |
| `liftWeight j σ` (κ_j, w_j) | 同 :259 | `ℕ` | — | `shiftedWeight (2j) σ` ＝ `weight + j·gap + halfGap` | 全体。事実上の基本量 |
| `targetParameter v i` (λ^Y, ς) | Reduction/Data/LevelAndTwists.lean:164 | `ℕ → ℤ` | いいえ | `i+1<k` なら `k/2−1−i`、他は `−shiftedWeight(2(i+1−k)+1)` ＝ `halfGap − liftWeight(i+2−k)` | 下の鎖の全パラメータの元 |
| `paramW τ i` | Objects/LabelsAndIndexTypes.lean:290 | `RowIndex → ℤ` | はい | `2·targetParameter τ (basisNumber i)` | W_j と Y_0 の形式（`principalForms`）。他フォルダ多数 |
| `gridParam z o i j τ` | Objects/Parameters.lean:93 | `GridIndex z i j → ℤ` | はい | 土台は `2·targetParameter`、ブロックは `±2·liftWeight(l+1) + …`、`z` と `i+j` の偶奇で `±1` | 格子・三角形の全節点 |
| `paramY j` | Objects/Parameters.lean:143 | `D.Y j → ℤ` | はい | `gridParam false 0 0 j` | `FormY`、シーソー |
| `gridWeight c l n τ` | Objects/Parameters.lean:150 | `ℤ` | いいえ | `⌊(card n + [¬c])/2⌋ − liftWeight (l+1) τ`（指標の重さ） | 格子の一歩、Determinant |
| `columnCount τ h` (c) | Objects/Weights.lean:57 | `ℕ` | — | `h=1`：a-場所で `a`。`h=k`：`liftWeight 1 τ − (k+t+1)/2`。`h>k, h≡k`：`gap−(t+1)` | X_j の重さの**正式な形**（`FormX`、`liftKernel`、大きさ、整除性） |
| `firstRowExcess τ` | Objects/Weights.lean:145 | `ℕ` | — | `columnCount τ 1` と同じ式 | Weights と ArchimedeanSize だけ |
| `lastEntry j τ` | Objects/Weights.lean:75 | `ℤ` | いいえ | `j=0` なら `0`、他は `n_{j−1}/2 − liftWeight j τ` | X_j と Y_m の行列式の指数 |
| `paramX τ p` | Objects/Weights.lean:150 | `ℕ → ℤ` | はい | `[k] + (2a_τ,0,…)`、続けて `−2·liftWeight(i) + [t+1]` | **Weights.lean の中だけ** |
| `weightX j τ p` | Objects/Weights.lean:173 | `ℕ → ℤ` | いいえ | `(paramX − twiceBlockEntry (n j)) / 2`。`weightX_eq` で `lastEntry + Σ columnCount` | **Weights.lean の中だけ** |
| `liftDiagram j τ p` | Objects/Weights.lean:190 | `ℕ → ℤ` | いいえ | `p<n_j` で `weightX j + liftWeight(j+1) − n_{j+1}/2`、他は `0`。`Σ_{p<u<n_{j+1}} columnCount` に等しい | Weights と Columns.lean:697 の 1 本（`diagramWeight … columnCount` との一致） |
| `keptColumns h`, `columnsY τ h` | Objects/Weights.lean:81, 86 | `ℕ` | — | `reducedHalfGap`（`h≥k, h≡k`）。`kept h + (c(h+1) − kept(h+1))` | Y_m の重さの正式な形 |
| `sortedParamY τ p` | Objects/Weights.lean:403 | `ℕ → ℤ` | はい | `targetParameter` と `−2·liftWeight + [t]` を降順に並べたもの | Weights と Rows.lean:603 の証明の中だけ |
| `weightY τ p` | Objects/Weights.lean:446 | `ℕ → ℤ` | いいえ | `(sortedParamY − twiceBlockEntry(n_m−1))/2` ＝ `weightX m (p+1) + keptColumns (p+1)` | 同上 |
| `branchExponent τ` | Objects/Weights.lean:566 | `ℤ` | — | `Σ weightX m − Σ weightY` ＝ `firstRowExcess − m·halfGap` | 制限写像、大きさ |

表から読み取れること：
- **基本は `weight`、`halfGap`、`k`、`t`、`a`、`aPlaces` だけ**で、他はすべてそこから決まります。`shiftedWeight` は `liftWeight` と `targetParameter` を一つの式で書くための中間の名前です。
- X の側には重さの書き方が二系統あります（候補 1）。Y_m の側にも二系統あります（候補 3）。
- 2倍するかどうかが揃っていません。`targetParameter` と `weightX`/`weightY`/`gridWeight` は 2倍せず、`paramW`、`paramX`、`gridParam`、`paramY`、`sortedParamY` は 2倍です。名前からは区別できません。
- 添字も三通りです：自然数（降順の位置）、`RowIndex`、`GridIndex`。

## 候補（重要と思う順）

**1. X_j の重さが二系統で定義されている**（種類 1、3）
- 場所：Objects/Weights.lean:57 `columnCount`、:75 `lastEntry`、:150 `paramX`、:173 `weightX`、:190 `liftDiagram`
- `FormX j` や `liftKernel` が使う重さは `(columnCount, lastEntry j)` です。一方 `paramX → weightX → liftDiagram` は Harish-Chandra パラメータから作る別の定義で、`weightX_eq`（:347）と `liftDiagram_eq_sum_columnCount`（:295）で前者と結びます。`paramX` と `weightX` は Weights.lean の外で一度も使われません。`columnCount` の場合分けの式（`liftWeight 1 τ - (D.k + D.t + 1) / 2` など）は、この一致が成り立つように選ばれた形に見えます。
- 直し方：どちらを定義とするかを決め、「パラメータは `[k]+(a_τ,0,…)` と `−κ_i+[t+1]`、そこから列の数が決まる」という向きを一つの定理として表に出す。
- 確かさ：コードを読んで確かめた（使用箇所は検索）。

**2. 「階数の半分 − `liftWeight`」という指標の重さに名前が無く、三通りに書かれている**（種類 1、3）
- 場所：Objects/Weights.lean:75 `lastEntry`、Objects/Parameters.lean:150 `gridWeight`、Objects/Columns.lean:864 `isLiftWeight_columnCount`
- `lastEntry j = n_{j−1}/2 − liftWeight j`、`gridWeight true l n = ⌊card n/2⌋ − liftWeight (l+1)`、`isLiftWeight_columnCount` の引数 `fun τ ↦ (card (D.X (j + 1)) / 2 : ℕ) - D.liftWeight (j + 1) τ` は同じ形の量です。上の鎖では三つ目が無名のラムダです。`lastEntry` は `if j = 0 then 0 else …` と場合分けがあり、すべての `j` で通る式は補題 `lastEntry_eq`（:364）の側にあります。
- 直し方：「持ち上げ `j+1` の指標の、階数 `N` の空間での重さ」を一つ定義し、`lastEntry` と `gridWeight` をそれで書く。
- 確かさ：コードを読んで確かめた。

**3. Y_m と Y_0 のパラメータがそれぞれ二つある**（種類 1）
- 場所：Objects/Weights.lean:403 `sortedParamY`、Objects/Parameters.lean:143 `paramY`、Objects/LabelsAndIndexTypes.lean:290 `paramW`
- `paramY D.m`（`D.Y m` 上、並べていない）と `sortedParamY`（自然数上、降順）は同じ Y_m のパラメータです。両者の関係は `isHCParam_paramY`（Objects/Rows.lean:603）の証明の中の `suffices h_occurs : ∀ i, ∃ p < …, D.paramY D.m τ i = D.sortedParamY τ p` にしか現れません。また `paramY 0` は式の上で `paramW` と同じ（`gridParam false 0 0 0` の土台は `2 * targetParameter`、下げは無し）ですが、等しいと述べる補題は検索で見つかりませんでした。`principalForms` は `paramW`、PoincareMap.lean:215 は `paramY 0` を使います。
- 直し方：「`paramY m` は `sortedParamY` の並べ替え」「`paramY 0 = paramW`」を名前の付いた補題にするか、片方に寄せる。
- 確かさ：定義は読んで確かめた。補題が無いことは検索のみ。

**4. 大きさの評価に `x^29, x^30, x^50, x^60, x^70, x^99` が直に書かれ、段ごとに積み上がっている**（種類 4）
- 場所：Size/Estimates.lean:252, 307（`x^29`, `x^30` 類数）、Size/ArchimedeanSize.lean:230（`x^50` 核一つ）、Objects/Columns.lean:1036（`x^60` 係数）、Objects/Columns.lean:720（`x^70` 分岐）、Size/ArchimedeanSize.lean:528（`x^99` 良い部分）
- `weylNormSq_restrictedChain_le` の証明（ArchimedeanSize.lean:373–421）は `exp (x^70 − …) * (exp (x^30)^m * (exp (x^60) * R))^2` と四つを掛け、最後に `errorUnit` に吸収します。各補題の主張は「誤差がこれなら結論はこれ」の形ではなく、具体的な指数で固定されています。
- 直し方：類数・核・係数・分岐の上界を引数 `C₁…C₄` にして「合計は `C₄ + 2(m C₁ + C₃ + m C₂) + …`」と述べ、具体的な数は最後に一度だけ入れる。
- 確かさ：主張と証明の該当行を読んで確かめた。

**5. `D.x ^ 60` が無関係な二つの意味で使われている**（種類 4、6）
- 場所：Objects/Columns.lean:1038 `IsWeakChainDatum`（係数の和 `≤ exp (D.x ^ 60)`）、Divisibility/JetExponent.lean:211 `lowColumns_le`、:225 `lowBoxes_le`、:293、:324、:412
- フォルダ内に `D.x ^ 60` は 25 回現れます。一方は係数の大きさの上界、もう一方は「低い列の数 − `weight`」「低い箱の数 − `k·weight`」の誤差で、`D.lowColumns j σ ≤ (D.weight σ : ℝ) + D.x ^ 60` の形です。後者は補題五つで同じ値がくり返されます。
- 直し方：図形の側の誤差に名前（たとえば「`columnCount` が主な形 `(a_τ; κ(τ)×k)` からずれる量の上界」）を付け、係数の上界とは別の名前にする。
- 確かさ：コードを読んで確かめた（回数は検索）。

**6. 「主な行にわたる和」という同じ形が、名前なしで三回書かれている**（種類 1、4）
- 場所：Size/ShortColumns.lean:87 `gain`、Size/ArchimedeanSize.lean:218 `chainSize`、:363 と :440 の結論
- `gain p = m (∑_{τ∈Φ_a} s_p(a,τ) + k·∑_τ s_p(κ τ, τ))`、`chainSize = m (#Φ_a·s_∞(a) + k·∑_τ s_∞(κ τ))` は「長さ `a` の行が a-場所に一本、長さ `κ(τ)` の行が `k` 本」にわたる和です。`mainAmount`（担当外）も docstring では同じ形です。さらに指数 `D.mainAmount - D.m * D.totalRemainder + 2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.errorUnit` が二つの定理（:368、:445）にそのまま書かれています。
- 直し方：主な図形（行の長さの列）を一つ定義して「主な行にわたる和」を作り、`gain`、`chainSize` をそれで書く。くり返される指数にも名前を付ける。
- 確かさ：`gain`、`chainSize` と二つの定理は読んで確かめた。`mainAmount` は docstring からの推測。

**7. 素数の四つの場合分けが三つの定義に別々に書かれている**（種類 7）
- 場所：Size/Estimates.lean:322 `allowedLoss`、Divisibility/LocalDivisibility.lean:403 `localSourceExponent`、:411 `localSourceModule`、:431 `localSourceModule_spec`
- 三つとも `if p ∈ D.smallNonsplitPrimes then (if D.IsExceptional p …) else if p = D.N then … else …` で、証明は `h_cases` で四つの場合を作り直します。また `allowedLoss = 2 * D.loss p` の `2` は、例外的な素数では「付値の損 + 余長」、そうでない素数では「`m * collisionSum ≤ loss` と `loss`」という別の理由から来ますが、定義からは読めません。
- 直し方：素数の種類（分解または `x₁` 以上／小さい非分解で普通／例外的／水準 `N`）を帰納型にし、三つの定義をその上の場合分けにする。
- 確かさ：コードを読んで確かめた。`2` の由来は LocalDivisibility.lean の主張（:194、:259、:335）からの読み取り。

**8. `IsChainDatum` と `IsWeakChainDatum` の違いが、位置引数と別々の不変性の定義に隠れている**（種類 5、7）
- 場所：Objects/Columns.lean:995, 1036、Seesaw/AdmissibleCombinations.lean:114 `IsAdmissibleCoeffs`
- どちらも `IsAdmissibleCoeffs A n d p B r` を `… ϑ.normQ 1 (ϑ.Q = ∅) (D.M ^ (3 * D.f * D.m * D.n D.m ^ 2)) Ψ` のように位置引数で呼び、`p : Prop` は「成り立つときだけ大きさを課す」旗です。違いは (a) 台の集合、(b) 大きさ `M^(3 f m n_m²)` と `exp (x^60)`、(c) 不変性が `ChainTensor.IsInvariant`（テンソルの等式）と `IsJointlyInvariant`（すべての `β` で試す）の四点に散らばっています。
- 直し方：台・分母・大きさ・不変性を名前付きの体にし、「弱い方は何を緩めたか」が体の対応で読めるようにする。
- 確かさ：コードを読んで確かめた。

**9. 真偽値の旗が重なり、同じ旗が別の役に流用されている**（種類 7）
- 場所：Objects/Parameters.lean:150 `gridWeight (c : Bool)`、:158 `gridHarmonic (o : ℕ) (d c : Bool) (l : ℕ) (z : Bool) (a b i j : ℕ)`、:895, :928 の主張、Objects/Rows.lean:113 `twistModulus (c : ℕ) (b : Bool := true)`、:70 `HasLogBound u … (if u then 2 else -4)`
- `gridWeight` の `c` は丸め方（切り捨てか切り上げか）ですが、`paramsCorrespond_grid_succ_left` は `D.gridWeight z i …`、`…_succ_right` は `D.gridWeight (!z) (j + o) …` と、格子を選ぶ旗 `z` をそのまま渡しています。`gridHarmonic` は真偽値三つと自然数六つが並びます。`HasLogBound` の `u` は上界か下界かの選択です。
- 直し方：丸め、歩みの向き（上の中心か下の中心か）、上界／下界をそれぞれ名前の付いた型にする。
- 確かさ：コードを読んで確かめた（`HasLogBound` の定義は担当外で、冒頭の説明のみ）。

**10. 「weight」という語が少なくとも六つの別のものに使われている**（種類 6）
- 場所：`D.weight`（場所ごとの数 κ）、`liftWeight`（指標の重さ）、`weightX`/`weightY`（最高ウェイトの成分）、`gridWeight`（一歩の指標の重さ）、`diagramWeight`（**行の長さ**。Objects/Columns.lean:697）、`IsLiftWeight`、Objects/Columns.lean:606「A weight is a pair `(κ, e)`」、ElementaryDivisors の `indexWeight`/`copyWeight`/`entryWeight`/`defectWeight`/`adjointWeight`、Kernels の `diagonalWeight`
- 特に `diagramWeight (rankAt …) D.columnCount (τ, i)` はヤング図形の第 `i` 行の長さで、`liftDiagram j τ i` に等しいと補題が述べています。`rowSizeSum`（Size/ArchimedeanSize.lean:211）の定義もこの名前で行の長さを取っています。
- 直し方：行の長さには `rowLength` のような名前を使い、「weight」は一つの意味に絞る。
- 確かさ：Objects と Size の分は読んで確かめた。ElementaryDivisors と Kernels は名前だけ。

**11. 同じ量の記号がファイルごとに違う**（種類 8、6）
- 場所：Objects/Weights.lean:36–39（`κ_j`、`Δ`、`λ^Y`）、Objects/Rows.lean:14–16, 37（`w_j`、`h`、`h₂`、`ς`）、Objects/Parameters.lean:32（`w_j = κ_j`）、Reduction/Data/LevelAndTwists.lean:158（「The row parameter」）
- `liftWeight` は `κ_j` と `w_j`、`gap` は `Δ` と `h`、`halfGap` は `Δ/2` と `h₂`、`targetParameter` は `λ^Y` と `ς`、呼び名は「target parameter」と「row parameter」です。さらに `κ` は `D.weight` の記号でもあり、`AlgForm n κ e` の列の数の引数名でもあります。Weights.lean:36 と Estimates.lean:13 に「混同するな」という断り書きがあります。
- 直し方：記号表を一つ決めて docstring を揃え、列の数の引数名を `κ` 以外にする。
- 確かさ：docstring を読んで確かめた。

**12. `m` が `D.m`、`2 * D.ϱ + 2`、「`m` に等しい任意の `M`」の三通りに書かれ、移すための定義がある**（種類 3）
- 場所：Objects/Columns.lean:1009 `restrictToYOfEq {l} (hl : D.m = l)`、:1021 `chainOfTensor`（行き先が `D.FormX (2 * D.ϱ + 2)`）、Seesaw/SeesawIdentity.lean:71 `restrictToFormY (hM : D.m = M)`、Seesaw/EdgePairEvaluation.lean:1247 `lastGrading {M} (e : D.m = M)`、Seesaw/Cut.lean:77 `(hj : j ≤ 2 * D.ϱ + 1)`
- 二回持ち上げを単位にするために `m = 2ϱ + 2` と書き、型を合わせるために `subst` する定義が三つあります。docstring も「The index `m` is written as any number `M` equal to it.」です。
- 直し方：二回持ち上げの本数 `ϱ + 1` を基本にして `m` をそこから定義するか、鎖の長さを一か所で固定する。
- 確かさ：Columns と SeesawIdentity の二つは本体を読んだ。他は宣言の一覧から。

**13. 鎖を作る定義が多く、互いの関係が定義からは読めない**（種類 1、10）
- 場所：Objects/LiftChains.lean:71 `chain`、:150 `doubleLiftChain`、`TensorChain.lift`、Objects/Columns.lean:911 `chainCombination`、:918 `restrictedChain`、:1021 `chainOfTensor`、:1027 `compositeLift`、Objects/RowChain.lean:176 `lowerChainUpTo`、:182 `lowerChain`、:407 `lowerChainAtLevel`
- `restrictedChain` は「`chain` の `Ψ` 結合 + 制限」、`compositeLift` は「貼り合わせたテンソルでの `TensorChain.lift` + 制限」で、両者が等しいことは `IsChainDatum.expandedChainDatum_spec` という別ファイルの定理です。ArchimedeanSize.lean:461 は `lowerChain` と `lowerChainAtLevel` を「same lift with two target types」と説明しています。
- 直し方：基本の一つ（テンソルを受け取る鎖）を決め、他を「データの入れ方」の違いとして並べる。
- 確かさ：定義と docstring を読んで確かめた。等しさの定理の本体は読んでいない。

**14. 相手の場所 `(−p^e)τ` が二通りに書かれている**（種類 1、6）
- 場所：Divisibility/JetExponent.lean:75 `partnerTerm`（`P.partner D.towerExp p e τ`）、Size/ShortColumns.lean:76 `localPrimeSum` と :127 `IsCollision`（`D.placeOfInt (-p ^ e) * τ`）、Divisibility/JetExponent.lean:337（`P.partner D.towerExp P.d 0 τ` を「−τ」として使う）
- 同じファイルの中で、片方の補題は `placeOfInt` の積、もう片方は `partner` で書かれています。:337 では「−1 を掛ける」を `p = P.d`、`e = 0` の `partner` で表しています。なお場所の集合の引数も `ev` と `S` の二つの名前です（冒頭の説明に「`S` (also written `ev`)」）。
- 直し方：`D.partner p e τ` を一つ定義して両方をそれで書き、「−τ」にも名前を付ける。
- 確かさ：主張は読んで確かめた。`partner` の定義は担当外で未確認。

**15. `divisibilityBound` の定義に技術的な誤差が入っており、「loss」の名前が四つある**（種類 3、6）
- 場所：Divisibility/JetExponent.lean:60 `divisibilityBound`、Divisibility/ValuationAtNonSplitPrimes.lean:62 `liftLoss`、Size/ShortColumns.lean:100 `loss`、Size/Estimates.lean:322 `allowedLoss`
- `divisibilityBound` は「予想される整除性 + 取り除いた箱ごとに `γ_p` − `D.f * D.n (j + 1) ^ 3 * (1 + logb p …)`」で、最後の項は証明から来る誤差です。`liftLoss` は「`𝔯`×低い列の数 − `divisibilityBound`」で、`loss`（`f a (log b)²/p` という単位）とは別の種類の量です。`errorUnit` も docstring では「unit of loss」です。
- 直し方：数学的な主項と誤差項を分けて定義し、`loss` は単位、`liftLoss` は「隣での一回の持ち上げの付値の下がり」と分かる名前にする。
- 確かさ：コードを読んで確かめた。

**16. `IsMarked Λ` に、`Λ` ではなく `p` についての条件が入っている**（種類 5、6）
- 場所：Divisibility/MarkedPrimes.lean:62
- 体は `star_notMem`、`subset_inducedPlaces`（`Λ` の条件）と `isExceptional : D.IsExceptional p`、`isSmallNonsplit : D.IsSmallNonsplit p`（`p` の条件）です。docstring も「Moreover `p` is exceptional and below `x₁`.」と付け足しています。
- 直し方：`p` の条件を前提に出し、`IsMarked` は `Λ` の性質だけにする。
- 確かさ：コードを読んで確かめた。

**17. 同じ主張の補題が二つある**（種類 2）
- 場所：Objects/Weights.lean:393 `targetParameter_k_sub_one_add`、Objects/Parameters.lean:343 `targetParameter_sub_one_add`
- どちらも `D.targetParameter τ (D.k - 1 + a) = D.halfGap - D.liftWeight (a + 1) τ` です（変数名が `i` と `a`）。
- 直し方：片方を消す。
- 確かさ：両方の主張を読んで確かめた。

**18. `liftWeight` の差の補題が、等式一つから出る不等式として五本ある**（種類 2）
- 場所：Objects/Weights.lean:131 `liftWeight_add`、:136 `liftWeight_succ`、:139 `halfGap_le_liftWeight`、Objects/Parameters.lean:296 `liftWeight_add_gap_le`、:476 `gap_le_liftWeight_succ`、:480 `liftWeight_succ_add_gap_le`
- `liftWeight (j + i) = liftWeight j + i * gap` があれば、残りは引数の形を変えた不等式です（`liftWeight_add_gap_le` は `(if a + 1 < b then 2 else 1) * D.gap` という形）。
- 直し方：等式 `liftWeight_eq` と `liftWeight_add` を表に出し、不等式は使う所で導く。
- 確かさ：主張を読んで確かめた。証明は読んでいない。

**19. 主定理が `let … ; A ∧ B ∧ C` の形で、定義と性質が別々に置かれている**（種類 5）
- 場所：Divisibility/LocalDivisibility.lean:431 `localSourceModule_spec`、Objects/Columns.lean:734 `tallColumnBoxBound_spec`、Size/Estimates.lean:335 `liftQuotient_spec`、Divisibility/MarkOperator.lean:157 `aPlaceOrbit_spec`
- `localSourceModule_spec` は「`l ≤ allowedLoss * dim`」「余長が `p^l` を割る」「すべてのひねりと鎖のデータで付値の下界」の三つを束ねます。この節の中心の定理ですが、名前は `_spec` です。`tallColumnBoxBound_spec` の二つ目は `(((l : ℝ) ^ l) ^ 3) ^ 2 ≤ Real.exp (D.x ^ 70)` で、使う側の形そのままです。
- 直し方：三つを別の定理にし、名前を内容（余長、付値）で付ける。
- 確かさ：三つは読んで確かめた。`aPlaceOrbit_spec` は冒頭の `let` だけ見た。

**20. `IsBranchingMap` が同変性・大きさ・張ることを一つに束ね、大きさは `x^70` で固定**（種類 5、4）
- 場所：Objects/Columns.lean:705
- 体は `mul_weylRep`（同変）、`weylNormSq_le`（`≤ Real.exp (D.x ^ 70) * weylNormSq ξ`）、`spans` です。`branching` は `exists_isBranchingMap.choose` で選ばれます。
- 直し方：「分岐写像である」（同変で張る）と「ノルムの上界」を分け、上界は引数にする。
- 確かさ：コードを読んで確かめた。

**21. 定義の docstring が存在定理の文のまま、または数学の説明になっていない**（種類 8）
- 場所：Divisibility/ValuationAtNonSplitPrimes.lean:485 `liftHeckePolynomial`（「There is a polynomial `R` … such that …」）、Divisibility/ValuationAtLevel.lean:454 `gluedDoubleLiftChainFactor`（「**All lifts become direct.** … There is a scalar `c` …」）、Divisibility/MarkOperator.lean:152 `aPlaceOrbit`（「Then some injective family `t` …」）、Divisibility/ValuationAtNonSplitPrimes.lean:557–665（「Signed transfer coefficient.」「Coefficient at a nonsplit prime.」「Multiplier clearing the local power in a lift.」）、Divisibility/LocalDivisibility.lean:403（「Exponent in the local source module bound.」）、Seesaw/GoodDatum.lean:159, 564, 569（「Scalar from the middle or terminal splitting …」など）
- 定義なのに「…が存在する」と書かれていて、定義されたものがそのうちのどれかが分かりません。短い方は、何の係数かが式を読まないと分かりません。
- 直し方：定義の docstring は「これは何か」を式で書き、性質は `_spec` の側に移す。
- 確かさ：docstring を読んで確かめた（Seesaw は三つだけ）。

**22. 行の長さの誤差に `25 * D.logB`、水準の埋め合わせに `32`、内訳に `23` と `8` が直に書かれている**（種類 4）
- 場所：Size/ArchimedeanSize.lean:274 `sum_range_jetSize_add_eq`、:109 `mul_jetSize_sub_mainPrimeSum_sub_le`（`≤ 32 * (D.a * D.logB)`）、:134、:342、:118–126（`23 * D.logB + 8 * D.logB`）、Size/Estimates.lean:186 `rowSlack`（`halfGap ^ 2`）
- `25 * D.logB` は「余分な箱一つあたりの大きさ」で、フォルダ内に 6 回現れます。`rowSlack` の `D.halfGap ^ 2` は実際のずれより大きく取った上界で、定義に入っています。
- 直し方：箱一つあたりの値を一つの名前にし、`rowSlack` は実際のずれ（`liftDiagram − rowMainLength`）の上界として補題の側に置く。
- 確かさ：主張と定義を読んで確かめた。`halfGap^2` が大きめの上界だという点は `liftDiagram_le`（Weights.lean:319）との比較による推測。

**23. `gridParam` は、二つの格子を一つの式にするために符号を入れ替えて定義されている**（種類 3）
- 場所：Objects/Parameters.lean:93、冒頭の説明 :10–15
- 冒頭に「For `z = true` it is `Ỹ^j_i` with the negative of its parameter, so that one formula serves both grids」とあり、実際のパラメータは `gridParam_false`、`neg_gridParam_true` の二つの補題で読みます。添字の順も `z = true` では `(i, j)` が `Ỹ^j_i` と入れ替わり、ずらし `o` は三角形のためだけの引数です。定義の最後の行は `bif z then y + 1 else if (j + i) % 2 = 1 then y - 1 else y` です。
- 直し方：二つの格子のパラメータをそれぞれ数学の形で定義し、共通の式は証明用の補助に下げる。
- 確かさ：コードを読んで確かめた。

**24. `entrySign` の定義の第一の枝は、式ではなく「定義で等しくなるように」入れてある**（種類 3）
- 場所：Objects/LabelsAndIndexTypes.lean:298
- docstring が「The first branch, for `j = 0` and positive `o`, agrees with the formula. It makes the signs for `o + 1` the negatives of those for `o` by definition, as the passage to the opposite space in `New.Data.gridSpace` requires.」と述べています。閉じた式は補題 `entrySign_eq_neg_one_pow`（:307）と `entrySign_eq_ite`（Parameters.lean:77）の二つにあり、後者二つは同じ内容の別の書き方です。
- 直し方：閉じた式 `(-1) ^ (o + a + min (a - o) j)` を定義にし、`o + 1` での符号の反転を補題にする。
- 確かさ：docstring と主張を読んだ。定義の本体は最初の枝しか見ていない。

**25. ElementaryDivisors の閾値が、小さい定数の積として定義に埋まっている**（種類 4）
- 場所：ElementaryDivisors/ElementaryDivisorTheorem.lean:386 `IsLargeDegree`（`n ^ 4 ≤ T.q`、`(N * k * Real.log T.q / θ) ^ 5 * T.P ^ (3 * r) ≤ n`）、:413 `congruencePrecision`（`5 * (N * T.multinomialExponent k)`）、ElementaryDivisors/TwistingData.lean:71 `defectThreshold`（`3 * k * c`）、Divisibility/LocalDivisibility.lean:295（`12 * D.heckeScalingExponent l / (D.m * p) + 1 / (D.m ^ 2 * D.f) * D.collisionExponent p`）
- `θ = 1/(m² f)` や `12`、`5`、`3` が、どの段の評価から来たかは定義からは読めません。
- 直し方：閾値を引数にした形で定理を述べ、具体的な値は MarkOperator.lean の適用の所で入れる。
- 確かさ：定義だけ読んだ。どこまで引数にできるかは証明を読んでいないので推測。

## 読んだファイルと読まなかったファイル

**全部読んだ**
- Objects/Weights.lean
- Objects/Columns.lean の 600–1046 行

**すべての宣言の docstring と主張を読んだ（証明は読んでいない）**
- Objects/Parameters.lean、Objects/LabelsAndIndexTypes.lean
- Size/Estimates.lean、Size/ArchimedeanSize.lean、Size/ClassCount.lean
- Divisibility/JetExponent.lean、Divisibility/LocalDivisibility.lean

**冒頭の説明と、定義・構造体・`theorem` だけ読んだ（`lemma` は読んでいない）**
- Objects/Rows.lean、Objects/RowChain.lean、Objects/InsertBlock.lean、Objects/CharactersAtLevel.lean
- Divisibility/MarkedPrimes.lean、ValuationAtNonSplitPrimes.lean、ChainValuation.lean、ChainDatumExpansion.lean、ValuationAtLevel.lean、ColengthAtLevel.lean、SetupAtLevel.lean
- Divisibility/MarkOperator.lean（335 行目あたりまで）
- Size/ShortColumns.lean（60–165 行の定義だけ。後半の「短い形式」は定義の名前のみ）

**定義の名前の一覧と、数か所の本体だけ見た（実質読んでいない）**
- Objects/LiftChains.lean（60–75、145–200 行のみ）、Objects/AuxiliaryPair.lean、Objects/LiftLawsModuloN.lean、Objects/PoincareMap.lean、Objects/Columns.lean の 1–599 行
- Divisibility/HeckeEdges.lean、Divisibility/MarkOperator.lean の後半
- Seesaw の 15 ファイルすべて（`IsAdmissibleCoeffs`、`restrictToFormY`、三つの「Scale」の定義だけ本体を見た）
- Kernels の 3 ファイルすべて（`modKernelScale`、`IsModKernelScale` の冒頭、`jetSizeBound`、`schurGrowthExponent` だけ）
- ElementaryDivisors の 10 ファイルすべて（`IsLargeDegree`、`congruencePrecision`、`defectThreshold` だけ）

**担当外で、定義を確かめるために見たもの**
- Reduction/Data/AdmissibleData.lean の 130–268 行、Reduction/Data/LevelAndTwists.lean の 140–190 行
- 名前の使用箇所を調べるための `src/New` 全体の検索（中身は読んでいない）

grh-par-*、grh-edit、grh-export、Lib は読んでいません。
