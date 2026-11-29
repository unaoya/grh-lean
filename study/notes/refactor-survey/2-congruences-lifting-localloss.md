# Congruences/Lifting と Congruences/LocalLoss：リファクタリング候補の調査（第 2 回）

対象：`grh-snapshot/src/New/Congruences/` の Lifting/（11 ファイル）と LocalLoss/（5 ファイル）。
読み方：全 16 ファイルについて、定義・構造体の全文と、すべての定理・補題の docstring と主張（`:=` の手前まで）を読んだ。証明の本体は原則として読んでいない（読んだ所は末尾に書く）。行番号は元のファイルの行。場所は `Congruences/` からの相対パス。

「確かさ」の書き方：**[読]** = 定義や主張の文面を読んで確かめた。**[推]** = 主張どうしを見比べての推定、または名前・docstring からの推測（証明は確かめていない）。

---

## 0. 筋のまとめ

### 0.1 全体の向き

ℓ の上の素点 v での「局所的な損失」を上から抑えるのが、この二つのフォルダの仕事。

- **Lifting**（名前空間 `New.Lift`）は、純粋に局所的な p 進ホッジ理論。群 Γ → G_p と、係数環 O 上の格子 L について、「L の結晶的余輪体 Z_f(L) に p の何乗を掛ければ、ある類に属する格子すべての結晶的余輪体とのカップ積がコバウンダリになるか」（`HasCupExponent`）、あるいは「そうならない部分の長さ」（`dualDefect`）を、ホッジ・テイトの跳びがどの窓に入っているかだけから評価する。
- **LocalLoss**（名前空間 `New.Selmer`）は、その評価に証明全体のデータ D を代入し、Tate 双対で「法 ℓ^M の余輪体が結晶的条件からどれだけ外れうるか」に言い直す。

### 0.2 (a) LocalLoss の出口

量の定義（すべて [読]）：

- `crystallineLoss h b l : ℕ`（Basic.lean:147）＝ `v_l( (2b)! · (∏_{k ∈ (b−30h³, b+30h³]} k)^{h³} )`。**何かの加群の長さではなく、(h, b, l) だけで決まる算術的な数。**
- `defectBound D l : NNReal`（Basic.lean:154）＝ `10⁶ · (m/k) · ( natB · v_l(M) + crystallineLoss halfGap natB l )`。M = p₀p₁。
- `localDefectBound D l = 4 · D.f · defectBound D l` は担当範囲の外（`ClearingBound.lean:27`）。`FitTwistsExist.lean:141` で `∑ localDefectBound · log l ≤ 4·10⁶ e¹⁸⁰ f (m/k) b log b` に足し上げられる（docstring のみ確認）。

測っている対象（Lib 側の定義。`Lib/ClassField/LocalDuality/CrystallineDuality.lean` の該当行の見出しだけ確認）：

- `InClass F K U`：格子の類（フィルター F に沿って許容的＝潜在的に結晶的、各埋め込み γ での跳びが `U γ` に入る、惰性の元 s を多項式条件 `K s` が消す）。
- `cupOrthogonal 𝒬 L`：類 𝒬 のどの格子のどの結晶的余輪体とカップしてもコバウンダリになる写像 Γ → L。
- `dualDefect 𝒬 L : ℕ∞` ＝ Z_f(L) を `cupOrthogonal 𝒬 L` で割った長さ。`HasCupExponent 𝒬 L k` ＝ ℓ^k·Z_f(L) ⊆ cupOrthogonal。

定理の鎖（主張を読んで確かめた）：

1. **Tate 双対**（TateDualBound.lean:278 `relLength_ribetCocycles_le`）：
   `relLength (ribetCocycles u ρ (ℓ^m)) (L の結晶的余輪体の上で成り立つ線形関係をすべて満たすもの) ≤ dualDefect (InClass F K U) (L の Tate 双対)`。
   つまり「Ribet の余輪体（法 ℓ^m、`(u x g − 1)_x` の線形関係を満たすもの）が結晶的条件から外れうる長さ」は「双対格子の欠損」で抑えられる。途中の概念は `ComesFromClass`（:61、類の格子の結晶的余輪体の像であること）。
2. **階数公式**（CrystallineCocycles.lean:80 `finrank_crysCocycles_eq_add_neg_jumps`）：`rank Z_f(L) = rank L + (負の跳びの個数を、E の複素埋め込みにわたって足したもの)`。Bloch–Kato の階数公式の一つの場合。
3. **指数から欠損へ**（:139）：`HasCupExponent 𝒬 L k` なら `normLength(dualDefect) ≤ [G_ℓ : Γ] · y`（`y ≥ 2k · rank L`）。
4. **結晶的な場合の評価**（:575 `normLength_dualDefect_le_of_crystallineSizes`）：跳びが「低い窓 [−η, η]」と「遠い窓 ±[a, a+W]」（a は厚い埋め込みで b+δ、薄い埋め込みで G+δ）に入り、大きさの条件 `CrystallineSizes` が成り立てば、`normLength(dualDefect) ≤ [G_ℓ:Γ] · y`、`y ≥ 10⁵( rank L · ⌊2λ/Q⌋ · m + μ λ )`、λ = `crystallineLoss h b ℓ`。証明の冒頭の注釈（:590–593）によると三つの場合に分かれる：
   - ℓ ≤ Q（小さい素数）：厚い文字がまばら → `LettersReadThick.hasCupExponent_of_le`（:375、指数 `10⁴ K (⌊log_ℓ h³⌋+1)`）。
   - ℓ > Q かつ λ ≥ h³（ℓ が b の近くの整数を割る）：`CrystallineSizes.hasCupExponent_of_cube_le`（:429、指数 `10⁴ K m`）。
   - ℓ > Q かつ λ < h³（一般の素数）：ℓ は窓の近くの 0 でない整数を割らない（`NoMultipleNear`）→ `normLength_dualDefect_le_of_noMultipleNear`（:493、「低い跳びが少ない」場合の長さの評価）。
5. **データの代入**（CrystallineDefect.lean:694 `summand_defect_le_at_place`、同じ内容の束ねた版が :579）：主な直和成分（階数 r、跳び J）と t 個の Tate ひねり O(−c) について、各成分の Tate 双対の欠損は `≤ [G_ℓ:Γ] · rank · defectBound D ℓ / x`（主成分で x = 1、指標で x = D.t）。馴分岐の場合（ℓ = 水準の素数 p₀, p₁）は `normLength_dualDefect_le_defectBound_of_isTameType`（:528）。
6. 担当外：`FirstOrder/TraceRelations.lean:706, 817` が 1 と 5 を使う（grep で確認しただけ）。

三つの概念の関わり方：

- **結晶的余輪体** Z_f：欠損を測られる対象そのもの。
- **Tate 双対**：L の「非結晶的な余輪体」を、L^∨(1) の「カップ積で消えない結晶的余輪体」に移す（1）。跳びは u ↦ −u−1 で移る（`fitsWindows_and_image_neg_sub_one`、CrystallineDefect.lean:68）。そのため窓は符号が逆の対（`−ε` と `ε`）で現れる。
- **ホッジ・テイトの跳び**：評価の入力は「跳びがどの窓にあるか」と「低い窓の中の跳びの個数 μ」だけ。

### 0.3 (b) Lifting の出口と語彙

出口（CupOrthogonalityBounds.lean）：

| 定理 | 行 | 内容 |
|---|---|---|
| `dualDefect_eq_zero_and_dualDefect_le` | 357 | 不分岐、p ≥ 5、p が窓の近くの整数を割らない。小さい負の跳びが無ければ欠損 0。低い跳びが各埋め込みで m 個以下なら欠損 ≤ `11 f (m(a+1) + rank·(W+1)) · length(O/p)` |
| `hasCupExponent_any_pattern` | 385 | 不分岐、p ≥ 7。b 文字の並びは任意。指数 `10⁴ (K + ⌊log_p 2(b+M)⌋)` |
| `hasCupExponent_sparse_thick` | 411 | b 文字がまばら。指数 `10³ (δ + (J+1) M)` |
| `hasCupExponent_of_isTameType` | 538 | 馴分岐の惰性型。指数 `3 r²(N+1)² + 150(η+W+1)` |

語彙（定義を読んで確かめた）：

- **Kummer の図表** `KummerChart Γ`（Lib 側）：A_inf の中の環 S = Λ⟦z⟧（Λ = W(𝔽_{p^f})）、ker θ の生成元 E、分岐指数 e、p と素な指数の部分群 Γ'。不分岐とは E = z + p かつ e = 1。`differentBound` d は e = 1 で 0、それ以外で v_p(e)+1。**馴図表** `TameChart`（TameCharts.lean:60）は、z を定数 ξ 倍する惰性の元 s を持つもの。
- **文字** `Letter`：𝔽_{p^f} の単元。係数環 O の 1 の冪根 ζ の行き先 `g ζ = θ([i])` によって、O の埋め込み g を文字 i に振り分ける。フロベニウスが文字を i ↦ i^p で回す。`i.stepBack a` は a 歩前の文字。**厚い文字（b 文字）**は遠い窓が b から始まる文字、**薄い文字**は G から始まる文字。
- **水準 a と位数**：水準 a は素元 φ^a(E) のこと。「位数の関数」`c : ℕ → ℤ → ℤ`（水準 a、跳びの線 u ↦ t 進位数の下限）。`L.withOrders i c`（ExponentLattices.lean:328）は、文字 i の所で値 μ(φ^{−a}x) が t^{c(a,u)} B_dR⁺ に入る元の加群。**深さ**は「Γ' の元 g について g x − x が持つ位数」（`invariantsMod`、:940）。
- **側** `PairingSide`（CupProductBound.lean:65）：格子 Y、余輪体を添字づける格子 C、写像 C → Z_f(Y)、各文字での跳びの集合。これから拡大 0 → Y → Ỹ → C → 0 ができる。**点** `pointsOver c i e o o'`（SidePoints.lean:260）は、Ỹ の（φ^a E を可逆にした）Kisin 加群の元で、文字 i で p^e·c の上にあり、位数 o、深さ o' を持つもの。
- **余核を消す** `KillsCokernel i κ s`（CupProductBound.lean:628）：p^κ E^s が、文字 i での定数を拡大の Kisin 加群の像に持ち上げる。
- **カップ積・安全な動き**：`Pairing.IsSafe e w y`（:155）は、p^e × 対の値が W(𝔪^♭) の像（`smallPart`）に入ること。`IsSafeMoveFst/Snd` は、片側が動き、もう片側が止まっている間の安全性。`IsSafePath` は 4 回の安全な動き。**対の補題**（:416 `IsScaledCupCoboundary.of_isSafePath`）：(φx, φx') から (x, x') へ安全な道があれば、p^e 倍のカップ積がコバウンダリ。
- **歩き（walk）と切り口（cut）**（SafeMoves.lean:589 `isScaledCupCoboundary_of_stops`）：文字のうちいくつかを切り口とする。各切り口に両側の「標準の点」を置き、フロベニウスで次の切り口へ運ぶ。切り口ごとに片側が「止まり場（stop）」で休み、その間にもう片側が動く。規則 `ruleBound`（動きの位数 + 休む点の深さの下限）が安全性を保証する。
- **深い点**（DeepPoints.lean）：すべての段が水準 0 にあるとき、深さを上げる費用を `cost` で数える。小さい負の跳びが無い場合と、片側の跳びが [−η, 0] にある場合。
- **長い隙間**（LongGap.lean:442）：不分岐な図表で、遠い窓がずっと先から始まるとき、E の冪で展開（テイラー係数）して、非常に負の跳びの所で E での位数が大きい点を作る。費用は p^{4δ}。
- **切り口の方式**（CutExponentBounds.lean:616 `isScaledCupCoboundary_of_cut_windows`）：各文字から 2J+1 歩以内に切り口があり、切り口の間が「同符号（plain）」か「長い隙間」なら、指数 51κ。切り口の選び方が二通り：`isScaledCupCoboundary_sparse_thick`（:837）、`isScaledCupCoboundary_any_pattern`（:1025）。
- **低い跳びが少ない場合**（FewLowJumps.lean:954 `scaledCupLattice`）：指数 0 でカップが消える部分加群 V ⊆ C を、余長 ≤ `11 ∑_i (n_i(a+1) + r_i(W+1))` で与える。
- **側から格子へ**（CupOrthogonalityBounds.lean:94 `universalSide`）：C = Z_f(L) 全体、写像 = 恒等、とした側。

### 0.4 (c) 証明全体のデータの入り方

すべて CrystallineDefect.lean の主張から読める（[読]。ただし `D.weight` の中身は担当外で未確認）：

- 主成分の跳び J(σ) は `IsMainSummandWeights D r t J`（Basic.lean:114）で縛られる。各跳び u は「低い」（Δ/4 ≤ |u| ≤ 2mΔ、Δ = `D.gap` = 2r⁸）か、ある一つの j ≤ m について **`∓w_j(σ)` から D.t 以内**（w_j = `D.liftWeight j` ＝ κ(σ) + (2j+1)·r⁸。符号は CM 型 `cmSign σ`）。つまり **重さ w(τ) と隙間 Δ はホッジ・テイトの重さとして入る**。t = 5r は「遠い窓の幅」（W = 4·D.t）と「Tate ひねりの個数の上限」として入る。
- `crystallineSizes_data`（:448）の代入：`Q = D.k·D.t`、`m = D.m`、`h = D.halfGap = r⁸`、`G = D.offWeight`、`b = D.natB`、`δ = iΔ + h − 2t`、`η = h² + 1`、`W = 4t`。
- 厚い埋め込み＝ **b 素点**（`D.bPlaces`）の上の埋め込み。符号＝ `cmSign`。`eventually_exists_lettersReadThick`（:222）が、O が十分大きいとき、文字 g ζ から「b 素点かどうか」と「CM 符号」が読めることを言う。
- b 素点がまばらであること（Basic.lean:281 `notMem_bPlaces_of_short_arc`）が、小さい ℓ での「厚い文字がまばら」になる（CrystallineDefect.lean:178）。ℓ が導手を割るとき b 素点の符号がそろうこと（Basic.lean:314）が「符号が一定」になる。
- 低い跳びの個数：`card_small_le`（|u| ≤ 2h² の跳びは rm/k 個以下）が μ = ⌊rm/(kx)⌋ になる（:465）。
- 馴分岐：ℓ = `D.levelPrime n`、`IsTameType ℓ D.r ((D.r + D.t)·D.r)`。
- ヤング図形そのものは、このフォルダには現れない。現れるのは、そこから出てくる数（m, r, k = r+1−m, t）と重さだけ。

---

## 1. 候補（重要と思う順）

### C1 [F3・F5・F6]「位数の関数」`ℕ → ℤ → ℤ` が、15 個の名前つき定義と 6 個以上の無名のラムダで、`if` の組み合わせとして書かれている

場所（[読]）：
- Lib 側 `stdOrders l a u = if a < l then 0 else -u`
- `shiftedOrders l n c`（Lifting/HodgeExpansion.lean:116）`if a < l then n else c (a - l) u`
- `raiseOrder`（:592）、`raiseOrdersAt`（:597）
- `improvedOrders lo hi`（Lifting/ExponentLattices.lean:957）`min (hi a u) (if 0 < lo a u then hi a u else 0)`
- `raisedOrdersAtZero t`（Lifting/SidePoints.lean:60）`(if a = 0 then t else 0) - u`
- `standardDepth`（:267）、`plainDepth`（:272）、`stopOrders`（:278）、`ruleBound`（:284）
- `shiftedStdOrders l o`（Lifting/LongGap.lean:65）
- `cutOrders`（Lifting/CutExponentBounds.lean:187）、`longGapDepth`（:192）
- `negativeWindowDepth`（Lifting/FewLowJumps.lean:81）、`fewLowJumpsDepth`（:88）
- 無名：`fun a u ↦ c a u + if b = a then m else 0`（ExponentLattices.lean:534, 562）、`… if a ∈ s then r a else 0`（:574、HodgeExpansion.lean:398, 413）、`fun a u ↦ if a < 1 then 1 else -u`（CupProductBound.lean:778）、`fun a u ↦ (if a < l then g else 0) - u`（LongGap.lean:301）、`fun l v ↦ c l v + if 0 = l then N else 0`（FewLowJumps.lean:128）

何が起きているか：
- 同じものが別の形で書かれている。`raisedOrdersAtZero t` ＝ `shiftedStdOrders 0 (fun _ ↦ t)` ＝「`stdOrders 0` を水準 0 で t 上げたもの」。`raiseOrdersAt c 0` ＝ `fun l v ↦ c l v + if 0 = l then 1 else 0`（FewLowJumps.lean:127–128 は一つの主張の中で両方の書き方を使う）。`standardDepth t η l` ＝ `raisedOrdersAtZero t` ＋「水準 < l で η」。
- 名前が紛らわしい：`raiseOrdersAt`（既にある o を上げる操作）と `raisedOrdersAtZero`（特定の体系）、`shiftedOrders`（水準を l ずらす）と `shiftedStdOrders`（E での値を o u ずらす）。
- `raisedOrdersAtZero (-s)` は「上げる」に負の数を入れて「s 位以下の極」を表す。docstring は毎回「a pole of order at most s」と言い直している。
- 位数と深さは同じ型で、`pointsOver c i e o o'` の最後の二つの引数として位置だけで区別される。

どう直せそうか：位数の体系に型 `Orders` を与え、基本の体系 `std l` と、三つの操作（水準 a で m 上げる `raiseAt a m`、水準を l ずらす `shift l n`、点ごとの `⊓`）で書く。そうすれば `standardDepth t η l = (std 0).raiseAt 0 t + η·[a < l]` のように「何を足して何になっているか」が定義から読める。`pointsOver` は `orders` と `depth` を名前つきの引数（または構造体）にする。

### C2 [F7・F6] `crystallineLoss` は「証明に必要な二つの性質を持つ数」として作られていて、名前が中身を表していない

場所：LocalLoss/Basic.lean:143–149、LocalLoss/CrystallineCocycles.lean:189–212, 590–608。

何が起きているか（[読]）：定義は `padicValNat l ((2*b)! * (∏ k ∈ Ioc (b - 30*h^3) (b + 30*h^3), k) ^ h^3)`。使われる性質は二つだけで、証明の中の注釈がそう書いている（CrystallineCocycles.lean:601「Besides `hy`, only these facts about `v` and `K` are used below」）：
- `two_mul_lt_mul_crystallineLoss_succ`（:197）：`2b < ℓ(λ+1)`（(2b)! の因子から。ℓ が大きいと λ は小さくてよい）。
- `cube_le_crystallineLoss_of_dvd`（:209）：ℓ が (b−30h³, b+30h³] の整数を割れば `h³ ≤ λ`。

「結晶的」なものの「損失」ではなく、(h, b, ℓ) だけの算術関数。実際、下の段の定理 `normLength_dualDefect_le_of_noMultipleNear`（:493）や `hasCupExponent_of_cube_le`（:429）は、`crystallineLoss` ではなく抽象的な v と仮定 `2*b < ℓ*(v+1)`、`v < h^3` で述べられている。

どう直せそうか：述語 `IsLossBound h b ℓ v := 2b < ℓ(v+1) ∧ (∀ n ∈ (b−c, b+c], ℓ ∣ n → h³ ≤ v)` を立て、主定理をその v について述べる。`crystallineLoss` は「それを満たし、しかも ∑_ℓ λ log ℓ が b log b の程度で抑えられる一つの選び方」として別に置く。なぜこの形か（一般の ℓ では 0、b の近くを割る ℓ では h³ 以上）が主張から読めるようになる。

`30` の出どころ（[推]。`CrystallineSizes.noMultipleNear` :462 と `noMultipleNear_of_forall_not_dvd` :232 の主張を合わせた推定）：必要なのは `δ + 6(2(v+1) + η + W) < 30h³`。v < h³ なので主な項は 12h³、残りは `low_le`（99(…) ≤ h³）で h³ 未満。13 程度で足りるはずで、30 は余裕。

### C3 [F1] 具体的な定数が段ごとに積み上がる：12 → 25κ → 51κ → 10³ / 10⁴ → 10⁵ → 10⁶

場所と鎖（各段の主張は [読]、算術の照合は [推]）：
1. `CutSizes.cost_lt`（Lifting/CutExponentBounds.lean:163）：`12 * ((J+1)*X + δ) < κ`。
2. `CutSizes.sum_cost_windowSteps_le`（:210）：`κ + 4δ + ∑ cost ≤ 25κ`（κ は余核を消す分、4δ は長い隙間の p^{4δ}、残り 24κ−4δ が段の費用）。以後、点はすべて `p^(25κ)` の上（:339, 398, 482, 520–523）。
3. `isScaledCupCoboundary_of_cut_windows`（:625）：`51 * κ ≤ e`。51 = 25 + 25 + 1（歩きの定理 SafeMoves.lean:602 の `e + e' + κ ≤ N`）。
4. `isScaledCupCoboundary_sparse_thick`（:848）：`10^3 * (δ + (J+1)*X)`。κ = 12((J+1)X+δ)+1 なので 51κ ≤ 612(…)+51 ≤ 10³(…)。
5. `isScaledCupCoboundary_any_pattern`（:1031）：`10^4 * (K + p.log (2*(b+W)))`。κ = 12(2(3K+log)+4K)+1 = 120K+24log+1、51κ ≤ 10⁴(K+log)。
6. LocalLoss/CrystallineCocycles.lean:386, 441：`HasCupExponent … (10^4 * (K * …))`。
7. :508, 584：`10^5 * (finrank O L * (K*m) + μ*v)`。（:139 の `2k·rank` と合わせて 2·10⁴ ≤ 10⁵。）
8. Basic.lean:155：`10^6 * (D.m / D.k * …)`。CrystallineDefect.lean:360 `crystalline_bound_le_defectBound` が 10⁵(…) ≤ ρ·defectBound/x を言う。
9. 担当外：`localDefectBound = 4 * D.f * defectBound`、`4·10⁶ e¹⁸⁰ …`。

どう直せそうか：各段を「仮定の指数が κ なら結論の指数は c·κ」の形にし、c に名前を付ける（例：`walkFactor = 51`）。最後の `defectBound` の 10⁶ は「上の定数の積を丸めたもの」と分かるように、`defectBound` を `C_loc * (m/k) * (…)` と書いて `C_loc` を一か所で定義する。少なくとも、3 の 51 と 2 の 25 は「両側の点の費用 + 対の費用」と読める形（`2 * pointCost + κ`）にできる。

### C4 [F4・F1・F6] `CrystallineSizes Q m h G b δ η W`（自然数 8 個）

場所：LocalLoss/CrystallineCocycles.lean:244–258。代入は LocalLoss/CrystallineDefect.lean:448。

引数（[読]）：

| 引数 | 意味（docstring と使われ方から） | データでの値 |
|---|---|---|
| Q | 「小さい素数」の境（ℓ ≤ Q） | `D.k * D.t` |
| m | 対数の上界（`2 log(4b) < m`）。sq_le にも入る | `D.m`（持ち上げの回数！） |
| h | 大きさの基準。図表の分岐指数の上界でもある（`LettersReadThick.e_le : k.e ≤ h`） | `D.halfGap = r⁸` |
| G | 薄い埋め込みの遠い窓の始まり | `D.offWeight` |
| b | 厚い埋め込みの遠い窓の始まり | `D.natB` |
| δ | 遠い窓のずれ | `i·Δ + h − 2t`（i ≤ m） |
| η | 低い窓の半径 | `h² + 1` |
| W | 遠い窓の幅 | `4t` |

条件：`0 < Q`、`99(Q² + (W+1)Q + Q + W + m) ≤ h`、`99h³ ≤ G`、`99(Gh³ + G) ≤ b`、`2 log(4b) < m`（実数の log）、`δ < η`、`99((η+W)Q + η + h) ≤ h³`。

何が起きているか：
- 8 個のうち、データでは η と W は h と t から決まり、δ は (i, h, t) から、Q は (k, t) から決まる。独立なのは実質 (Q, m, h, G, b) の階層 `Q² ≪ h`、`h³ ≪ G`、`G h³ ≪ b`、`log b ≪ m ≪ h`。
- `99` が 4 回。docstring 自身が「`A ≪ B` stands for `99 A ≤ B`」と書いている。
- `m` は「持ち上げの回数 D.m」がそのまま「log b の上界」の役をする（`crystallineSizes_data` が `2 log(4 natB) < D.m` を言う）。構造体の中では意味が読めない。
- `h` は「窓の大きさの基準」と「分岐指数の上界」の二役。
- この一覧が docstring に 4 回、文章で写されている（:361–363, 418–420, 473–475, 557–558）。

どう直せそうか：関係 `a ≪ b :⇔ C·a ≤ b`（C = 99 は一か所）を定義し、構造体を「階層」（Q, h, G, b と m）と「窓の形」（η, W, δ と h, Q の関係）の二つに分ける。m の欄は `logBound` のように役の名前にし、D.m を入れるのは代入の補題で初めて見えるようにする。

### C5 [F4・F1] `CutSizes k s β W X δ κ b n J s₀ G`（関数 2 個 + 自然数 9 個）と `Letter.IsLongGap`（11 個）、`Letter.IsKillingCut`（8 個）

場所：Lifting/CutExponentBounds.lean:159–173（CutSizes）、:96–114（IsLongGap）、:145–151（IsKillingCut）。

`CutSizes` の引数（[読]）：s i（切り口での E の極の位数＝ずれ）、β i（遠い窓の始まり）、W（幅 V に 4η を足したもの以上。`V + 4η ≤ W` は別の仮定）、X（1 文字ぶんの費用）、δ（深さ 2b の費用）、κ（切り口で余核を消す p の指数）、b（`β+s+W ≤ 2b`）、n（`G ≤ (p−1)n`）、J（薄い後続の個数）、s₀（`β+W ≤ (p−3)s₀`、p ≥ 5 のとき）、G（薄い切り口の後の `β+W` の上界）。

条件：`n + log_p(2b) + (J+1+d)W + dG ≤ X`、`12((J+1)X+δ) < κ`、`e·2b ≤ p^{J+1}δ`、`8e ≤ p^{J+1}`、`β i + s i + W ≤ 2b`、`G ≤ (p−1)n`、`5 ≤ p → β i + W ≤ (p−3)s₀`。

何が起きているか：
- 二つの代入（`cutSizes_zero_shift` :684、`cutSizes_of_isUnramified` :890）のどちらでも、κ は `12((J+1)X+δ)+1` に、X と δ と n と s₀ は他から決まる値に置かれる。つまり κ, X, δ, n, s₀ は「選ぶもの」ではなく「決まるもの」。
- `killsCokernel_zero_of_next_le` の docstring（:256）が「`s₀` plays no part」と書いている。使わない欄を持つ述語を仮定している。
- 代入の側に新しい定数：`4(J+1+d)W`、`2W`、`(b+2W)/(p−3)+1`（:687–689）、`3K`、`4K`、`7K`、`12K`、`b/p + 12K`（:892–896, 939–940）。
- `IsLongGap i ε s β η V J s₀ ω l t`：`isUnramified` と `five_le`（図表と素数の性質で、隙間の性質ではない）が欄に入っている。`pivot_add : t + (J+1) = l` により t は l と J から決まる。
- `IsKillingCut` は帰納型で二つの場合（薄い切り口／不分岐で `s₀ − κ ≤ s i < β i`）を名前つきで分けていて、ここは読みやすい。

どう直せそうか：「選ぶもの」（s, β, W, J, b, G と図表）と「決まるもの」（X, δ, κ, n, s₀ を式で定義）に分ける。`IsLongGap` から `isUnramified`・`five_le` を外して別の仮定にし、t を `l − (J+1)` として消す（実際 :727 では `l - (J + 1)` を代入している）。

### C6 [F5・F4] 同じ仮定の束が 10 以上の補題にくり返される（窓の幾何）

場所（[読]）：Lifting/FewLowJumps.lean の :427–432, 451–453, 476–479, 550–554, 668–673, 748–753, 846–851, 909–914, 962–967、Lifting/DeepPoints.lean:386–391、Lifting/CupOrthogonalityBounds.lean:241–245, 295–299, 360–364。

くり返される形：
```
(hb_le  : ∀ j, b j + W + η ≤ (p - 3) * a)
(hb_gt  : ∀ j, 6 * (a + η + W) < b j)
(hb_gap : ∀ j, NoMultipleNear p (6 * (a + η + W)) (b j))
(h_window : ∀ j, FitsWindows η (ε j) (b j) W (S.jumpSet j))
(hn : ∀ j, ∑ u ∈ Icc (-η) η, k.f * S.jumpMultiplicity j u ≤ n j)
(hr : ∀ j, ∑ u ∈ S.jumpSet j, k.f * S.jumpMultiplicity j u ≤ r j)
```
`6 * (a + η + W)` は担当範囲で 25 回以上現れる。同じ仮定の名前がファイルで違う（`hb_le`／`h_height`、`hb_gt`／`h_far`、`hb_gap`／`h_gap`）。DeepPoints.lean:397 では `3 * (κ + (8 * (6 * (a + η + W)) + 4) * k.differentBound)` と入れ子で現れる。

どう直せそうか：`gapRadius a η W := 6 * (a + η + W)` と、構造体 `GenericWindows p a η W b ε`（上の最初の三つ）、`JumpCounts S η n r`（最後の二つ）を立てる。`6` の出どころは読み取れなかった。

### C7 [F3・F5] 窓：符号を `ℤˣ` で持ち、`if` で始まりを選ぶ。窓の上界の補題が 11 個

場所：
- `FitsWindows η ε b W U`（Lifting/SidePoints.lean:52）：`(−η ≤ u ∧ u ≤ η) ∨ ((ε:ℤ) = 1 ∧ b ≤ u ∧ u ≤ b+W) ∨ ((ε:ℤ) = −1 ∧ b ≤ −u ∧ −u ≤ b+W)`。
- `if th g then b else G`（LocalLoss/CrystallineCocycles.lean:310, 579–580）、`if T … then b + δ else G + δ`（:313, 383, 385, 437, 439, 501, 503, 507）、`if ℓ ≤ Q then 2 * G else η`（:312）、`if T i then b else G`（Lifting/CutExponentBounds.lean:839–840, 1027–1028）、`if IsBLetter i then b else G`（Lifting/CupOrthogonalityBounds.lean:390, 392, 416, 418）。
- 窓の上界の補題（どれも「窓に入る集合の元は ≤ …」）：`FitsWindows.le_add`（CutExponentBounds.lean:245）、`FitsWindows.le_add_add`（CupOrthogonalityBounds.lean:513）、`FitsWindows.neg_add_sub_one_le`（:125）、`FitsWindows.neg_add_le_of_opposite`（:519）、`le_of_mem_jumpSet_tateDualSide`（:137）、`low_or_far_of_fitsWindows`／`jump_le_of_fitsWindows`／`neg_le_jump_of_fitsWindows`（SafeMoves.lean:802, 809, 821）、`SidePairing.jumps_le_of_fitsWindows`（CutExponentBounds.lean:586）、`tateDualSide_jump_near`／`tateDualSide_jump_le`（FewLowJumps.lean:770, 787）。

どう直せそうか：`structure Window where low : ℕ; sign : Sign; start : ℕ; width : ℕ` と、文字の種類の型（`thick | thin`）を導入し、「始まり」を `start : LetterKind → ℕ` とする。「逆符号の窓どうしの和の Tate 双対（u, u' ↦ −u−u'−1）はどの窓に入るか」を一つの補題にすれば、上の 11 個の大半はその系になる。「上（up）＝跳び ≥ −η」「下（down）＝跳び ≤ η」（SafeMoves.lean:684, 772–773 の docstring にだけある語）も述語にできる。

### C8 [F5] (g − 1)/(zτ) という同じ作用素が三つの定義になっている。深さを上げる作用素は毎回 `∃` で取り直される（F2）

場所（[読]）：
- `zTauDisplacementQuotient g x = zTauUnit⁻¹ • (g • x − x)`（Lifting/ExponentLattices.lean:630）と `_spec`（:637）。同じ式を直接書いた補題 `zTauUnit_inv_smul_sub_mem_kisinLocAinf`（:667）、`zTauUnit_inv_smul_sub_mem_withOrders`（:903）。
- `depthStepOperator e υ t x = p^e • x + ∑ l, υ • zTauUnit⁻¹ • (t l • x − x)`（:1092、Ambient 上）。
- `PairingSide.depthOperator g υ`（Lifting/SidePoints.lean:604、kisinLoc 上、`coordRetract` を通したもの）。
- 無名の作用素：`exists_valueAt_depthStepOperator_sub_smul_mem`（ExponentLattices.lean:1114、`∃ t υ`）、`exists_valueAt_sub_mem_hodgeFil_succ`（:1163、`∃ m t υ`）、`exists_isOperatorOfCost_mem_hodgeFil_succ`（SidePoints.lean:653、`∃ B`）、`exists_isOperatorOfCost_and_mem_deepElements`（:693、`∃ A`）、`exists_isOperatorOfCost_zero_mem_deepElements`（FewLowJumps.lean:124、`∃ A`）、`exists_isOperatorOfCost_mem_deepElements_raiseOrder`（:216、`∃ A`）。
- 段の元になるデータ：`exists_isDepthStep`（ExponentLattices.lean:189、`∃ g ω υ X`）と、欄を書き下しただけの `exists_smul_frobE_eq_mul_and_zTau_mul_eq`（:243、docstring が「The statement of `exists_isDepthStep` with the four fields … written out」と言う）。

どう直せそうか：段 (a, n) に対する作用素 `depthRaise a n` を一つ定義し（費用 `cost a n`）、「深さ o の元を深さ o+[a,n] の元に移す」を一つの定理にする。段の集合 I に対する合成も定義にする。

費用 `cost a n = v_p(n) + d + 3a`（ExponentLattices.lean:77）の `3a` の出どころ（[推]。:99 と :159 の主張から）：`θ(ω−1) ∣ p^{d+a} θ(δ)` の a と、`θ(δ) ∣ p^{2a} θφ^{−a}(δ)` の 2a。

### C9 [F5]「深さを上げて点を作る」補題が 5 通り、「点が有る」は `Set.Nonempty` で 12 回

場所（[読]）：`pointsOver_nonempty_of_costs`（Lifting/SidePoints.lean:739）、`pointsOver_nonempty_of_sum_cost_le`（Lifting/CutExponentBounds.lean:316、前者に「o' ≤ improvedOrders」の緩めを付けただけに見える）、`pointsOver_nonempty_of_steps_level_zero`（Lifting/DeepPoints.lean:98）、`pointsOver_nonempty_of_noMultipleNear`（:117）、`pointsOver_nonempty_of_near_steps`（:224）。ほかに `_of_killsCokernel`（SidePoints.lean:581）、`_of_gap`（DeepPoints.lean:132）、`_of_fitsWindows`（:243）、`_of_jumps_nonpos`（:269）、`pointsOver_stopOrders_nonempty`（:294）、`_of_long_gap`（LongGap.lean:442）、`pointsOver_cutOrders_nonempty`（CutExponentBounds.lean:334）、`pointsOver_longGapDepth_nonempty`（:391）、`pointsOver_raisedOrdersAtZero_nonempty(_of_fitsWindows)`（FewLowJumps.lean:426, 448）。

「段」の表し方も三通り（F6）：`Finset ((_ : ℕ) × ℤ)`（SidePoints.lean:693, 741。水準と整数）、`Finset (Σ _ : ℕ, ℤ)`（CutExponentBounds.lean:198, 318。同じ型の別の書き方）、`Finset ℤ`（DeepPoints.lean:99。水準 0 だけ）。FewLowJumps.lean:320–322, 340 では `(U.sigma fun v ↦ Ico …)` で、組は **（跳び, 整数）**。

どう直せそうか：一般の補題（SidePoints.lean:739）を残し、ほかは「段の集合の費用の評価」（`sum_cost_le_of_noMultipleNear` DeepPoints.lean:73、`sum_cost_windowSteps_le` など）と組み合わせた系だと分かる形にする。段の型 `Step := ℕ × ℤ` を一つ決める。

### C10 [F7] 存在の主張を「最小の添字（無ければ 0）」と `_spec` に置き換えた所

| 定義 | 場所 | 元の主張 | 評価 |
|---|---|---|---|
| `mainSummandWeightIndex`（`min'`、無ければ 0）＋ `_spec` ＋構造体の欄 `weightIndex_spec` | LocalLoss/Basic.lean:94–124 | 「ある j ≤ m について、どの跳びも低いか w_j の近く」 | 数学の意味は ∃。構造体 `IsMainSummandWeights` の欄が `mainSummandWeightIndex D J ≤ D.m ∧ mainSummandFitsWeight D J (mainSummandWeightIndex D J)` になり、読めない |
| `summandJumpIndex`（`if … then none else … min'`）＋ `_spec` ＋欄 `jump_spec` | LocalLoss/CrystallineDefect.lean:390–436 | 「U γ の各元は、どれかの成分 L i の跳び」 | 同上。束ねない版 `summand_defect_le_at_place`（:704–705）には元の `∃ i, jump (L i).ρ γ u ≠ 0` が残っていて、二つの版の違いがちょうどここ |
| `Letter.firstThinCut`（`min.untopD 0`）＋ `firstThinCut_spec` | Lifting/CutExponentBounds.lean:122, 770 | 「2J+1 歩以内に、後ろ J 文字が薄い文字がある」 | 「一番近い切り口」は意味のある量なので、`IsNearestCut`（:79）と結びつければ定義として生きる |
| `jumpSetAt`（`surjInv coefficientEmbedding_surjective γ`） | LocalLoss/LocalLattices.lean:198 | 「γ を誘導する g を一つ選ぶ」 | 選び方に依らないかどうかは主張からは読めない（未確認）。CrystallineDefect.lean:603 の証明も `choose lift` で別に選んでいる |
| `localChart`（`choose_spec.choose_spec`） | LocalLoss/Basic.lean:520 | 素点を誘導する埋め込みの選択 | 選択そのものは数学的に自然。instance になっているので見えにくい |

以上 [読]。どう直せそうか：上の二つは構造体の欄を `∃ j ≤ D.m, mainSummandFitsWeight D J j`、`∀ γ u, u ∈ U γ → ∃ i, …` に戻す（または j を構造体の引数にする。CrystallineDefect.lean の窓 `farWindowStart D i σ` は j に依るので、j を引数にするのが筋に合う）。

### C11 [F7] 「割った商」「選んだ元」を定義にして `_spec` を付けた所（13 組）

[読]。「Rewritten from `exists_…`」と書かれたもの。数学として読める構成になっているものと、証明の途中の式に名前を付けただけのものが混じる。

構成として読めるもの（残してよい。ただし docstring を構成の説明に直す）：
- `monicDepthPolynomial p s g`（Lifting/LongGap.lean:284）：`X^s · ∏_{j<l} ((X−p)^{p^j} + p)^g`。`_spec`（:297）が次数と効果を言う。
- `stepBackRootExponent`／`stepBackPrimeExponent`（Lifting/CupProductBound.lean:1210, 1215）と `stepBackExponents_spec`（:1222）。
- `scaledCupLattice`（Lifting/FewLowJumps.lean:954）。**docstring が定義ではなく元の存在定理の主張（仮定つきの 20 行）になっている**（:933–953「Then there is a ℤ_p-submodule V … such that」）。定義は `⨅ i, (S.deepConstants i 0 (fewLowJumpsDepth …)).comap (S.constantAt i)` の一行。docstring と中身が合っていない。
- `ramificationRootFixer`（Lifting/TameCharts.lean:484）。

証明の都合の名前：
- `initialLiftIdealExponent S κ = k.e * (jumpBound + κ)`（CupProductBound.lean:1070）。
- `zTauDisplacementQuotient`（ExponentLattices.lean:630）、`tameCoordinateUnit`／`tamePolynomialQuotient`（TameCharts.lean:181, 189）、`dividedLatticeCoboundary`／`crystallineCoboundaryQuotient`（LocalLoss/TateDualBound.lean:90, 100）、`integralRamificationRoot`（TameCharts.lean:611）。どれも「可逆元で割る」「像に入るから割れる」の一手。
- `coordRetractWithSpec`（ExponentLattices.lean:804）：**データ（線形写像）をタクティクのブロック（`rw`、`refine`）で定義**し、部分型で仕様を抱える。`coordRetract` はその `.val`。
- `wittFst_kerWithOrders_spec`（SidePoints.lean:565）：定義は無く、三つの連言。

`_spec` の結論が連言になっていて、片方しか使わない所があるかは未確認。

### C12 [F5] ほぼ同じ主張が二つ以上ある

[読]：
1. `normLength_dualDefect_le_of_isSummandClass`（LocalLoss/CrystallineDefect.lean:579）と `summand_defect_le_at_place`（:694）。同じ定理の、構造体 `IsSummandClass` で束ねた版と束ねない版。docstring はどちらも約 25 行で、ほぼ同文。
2. `IsConjSelfDualOfLevel.hasJumps_localLattice`（LocalLoss/LocalLattices.lean:207）、`.inClass_localLattice`（:237）、`hasJumps_and_inClass_localLattice`（:267、二つの連言）。
3. `crysCocycles_le_cupOrthogonal_of_no_small_neg_jump`（Lifting/CupOrthogonalityBounds.lean:237）、`dualDefect_le_of_few_low_weights`（:292）、`dualDefect_eq_zero_and_dualDefect_le`（:357、二つをまとめたもの）。
4. `wittPairing_constantAt_and_extensionForm`（Lifting/SafeMoves.lean:80）＝ `wittPairing_constantAt_one`（SidePoints.lean:815）∧ `map_wittPairing_extensionForm`（:827）。
5. `relLength_iInf_comap_deepConstants_le`（Lifting/FewLowJumps.lean:907）と `scaledCupLattice_spec` の前半（:968–970）。`scaledCupLattice` がその `⨅` そのものなので同じ式。
6. `mem_pointsOver_of_le`／`mem_pointsOver_of_exponent_le`（SafeMoves.lean:277, 288）、`mem_stopPoints_of_le`／`mem_stopPoints_of_mem_pointsOver`（:316, 327）。
7. 左右の鏡像の対：`isSafeMoveFst_of_orders`／`isSafeMoveSnd_of_orders`（:186, 208）、`…_of_killsCokernel`（:356, 376）、`isSafeMoveFst_sum`／`isSafeMoveSnd_sum`（:497, 511）、`mem_stopPoints_and_isSafeMoveSnd`／`…Fst`（:768, 788）、**`isSafeMoveFst_of_neg_le_jumps`（:717）と `isSafeMoveSnd_of_up`（:740）**（docstring は「the statement with the sides exchanged」だが名前が対になっていない）。
8. `PairingSide.add_add_padicValNat_factorial_le`（CupProductBound.lean:501）と `killsCokernel_zero_of_jumps_le`（:1255）：仮定 `2 J d ω' + (2J+4) ω'/(p−1) + 8 e ω / p^(J+1) ≤ κ` と `8 * e ≤ p^(J+1)` が同じ形で二度書かれる。
9. 定義の言い換えだけの補題：`mem_deepElements_iff_mem_range_and_invariantsMod`（FewLowJumps.lean:105）、`mem_locKisinPart_kerWithOrders_iff`（:95）、`mem_twoWindows_union_iff`（DeepPoints.lean:88）。
10. 短い名前が同じ別の補題：`New.Selmer.fitsWindows_letterJumps`（LocalLoss/CrystallineCocycles.lean:304、厚さと符号を文字から読む版）と `New.Lift.KummerChart.fitsWindows_letterJumps`（Lifting/CupOrthogonalityBounds.lean:117、窓が一つの版）。

### C13 [F5・F6]「深い」「上にある（lies over）」が四通りずつ

[読]。

「Γ' で動かしても位数 o だけしか変わらない」：
- `invariantsMod (withOrders i o)`（ExponentLattices.lean:940）。docstring が「This is the notion of depth」。
- `deepElements S i o`（SidePoints.lean:230）＝ 定数の上にある ∧ invariantsMod。
- `pointsOver` の三つ目の条件（:263）。
- `constantsModE l A i`（LongGap.lean:74）＝ `stdOrdersPart l i` ∧ `invariantsMod (withOrders i (shiftedStdOrders l fun _ ↦ A))`。「E^A を法として定数」。
- `deepConstants S i t c`（FewLowJumps.lean:73）＝ 上の「深い元」の像。

「定数 c の上にある」：
- `LiesOver S c i e x`（SidePoints.lean:299）：`letterPart i` ∧ `projTrivial x = p^e • constantAt i c`。
- `pointsOver` の中（:262）：同じ式を直接。
- `deepElements` の中（:232）：`(S.constantAt i).range.comap S.localizedProjTrivial`（どの c かを言わない）。
- 対の補題（CupProductBound.lean:419–422）：`projTrivial x = p^e₁ • DiagTensor.mk 1 c`（文字に射影していない）。
- `kerWithOrders`（SidePoints.lean:237）：「0 の上」。

どう直せそうか：`HasDepth x i o` と `LiesOver` を一つずつ決め、`pointsOver`・`deepElements`・`constantsModE`・`deepConstants` をその組み合わせで定義する。

### C14 [F6] 同じ記号が別の意味で使われている（一覧）

すべて [読]。

| 記号 | 意味 |
|---|---|
| `m` | 持ち上げの回数 `D.m`／ℓ^m の指数（TateDualBound）／`CrystallineSizes` の「log の上界」（中身は D.m）／Weil の組 (s, m) の冪／低い跳びの個数の上界（CupOrthogonalityBounds.lean:300。LocalLoss では同じものが `μ`）／e ≤ p^m（TameCharts.lean:417） |
| `M` | 水準 `D.M = p₀p₁`／ℓ^M（Basic.lean:556）／**CupOrthogonalityBounds.lean:388 では「幅 + 4η」（`hM : V + 4*η ≤ M`）、:425 では「1 文字ぶんの費用」（CutExponentBounds の X に当たる）**。隣り合う二つの定理で M の意味が違う／部分加群 M |
| `W` | 遠い窓の幅（SidePoints, DeepPoints, FewLowJumps, LocalLoss）／**CutExponentBounds では幅は `V` で、`W` は `V + 4η ≤ W` を満たす別の数**／B_dR⁺ の部分加群 `W`（ExponentLattices.lean:876、SidePoints.lean:380）／W(·) |
| `b` | 厚い窓の始まり（＝`D.natB`）／文字ごとの始まり `b i`（CutExponentBounds では `β i`）／双線形写像 b（HodgeExpansion.lean:76）／水準 b（:712）／B_dR の元 b（SidePoints.lean:382） |
| `a` | 水準（ExponentLattices, HodgeExpansion）／E の冪・極の位数（DeepPoints, FewLowJumps の `KillsCokernel i κ a`）／ℓ^a の指数（Basic.lean:225）／A_inf の元／z の冪 |
| `l` | 標準位数の水準・前の切り口までの距離（SafeMoves）／**水準そのもの**（DeepPoints・FewLowJumps の `o l u`）／素数 l（Basic.lean:147） |
| `t` | `D.t = 5r`／ひねりの長さ t ≤ D.t／E の冪（SafeMoves の `KillsCokernel i κ t`）／枢軸（pivot）の位置（IsLongGap）／B_dR の一意化元／極の位数 t : ℤ（deepConstants）／元 t |
| `s` | CM 符号を読む関数（LettersReadThick）／切り口のずれ `s i`／E の冪／惰性の元／`towerExp`／A_inf の元 |
| `c` | 位数の体系（ExponentLattices）／**深さ**（FewLowJumps:91 以降）／`paramLattice` の元（SafeMoves）／ひねりの番号／成分の添字 `c : Option (Fin t)`（CrystallineDefect.lean:587）／費用の指数 |
| `h` | `halfGap`（CrystallineDefect の docstring では h₂）／分岐指数の上界／対 `h : S.SidePairing S'`（CutExponentBounds。ほかのファイルでは `P`） |
| `k` | Kummer の図表／`D.k`（CrystallineDefect.lean:226–229 では一つの主張に両方）／指数 k（HasCupExponent）／添字 |
| `r` | `D.r`／成分の階数／法 r（`liftIdeal r l i`）／個数の上界 `r j`（FewLowJumps）／`IsTameType p r N` の r |
| `δ` | 窓のずれ（CrystallineSizes）／費用（CutSizes, LongGap の p^{4δ}）／zτ（ExponentLattices の docstring） |
| `η` | 低い窓の半径／標準の点の極の位数の余裕／準同型 η : Γ →* G（TateDualBound）／形式 η（HodgeExpansion.lean:477） |
| `G` | 薄い窓の始まり（＝offWeight）／CutSizes の上界 G／群 G |
| `T` | 厚いという述語／側 T（FewLowJumps.lean:771, 850）／格子 T |
| `τ` | 跳びの族 `τ : (E →+* ℂ) → Multiset ℤ`（LocalLattices。ほかでは `J`）／`tau = [ε^{1/p}] − 1` |
| `ε` | 符号／`epsTilt` |
| `κ` | p の指数（Lifting）／データの重さ κ(σ)（Data の docstring）／補助関数 κ（CupProductBound.lean:218） |

素数は LocalLoss で `ℓ`、Lifting で `p`。型クラスも `ThePrime ℓ`、`Fact ℓ.Prime`、`[hp : Fact ℓ.Prime]`、`[j : ThePrime p]`、`[l : ThePrime p]` が混じる（Basic.lean:81, 174, 488、CutExponentBounds.lean:76、CupOrthogonalityBounds.lean:71）。

### C15 [F6] 同じ概念に複数の語、語と中身のずれ

[読]：
- **厚い／b**：`th`（埋め込みの述語）、`T`（ℂ_ℓ 上、または文字の上）、`IsBLetter`、「thick letter」「b-letter」「b-place」、`HasThinSuccessors`。5 通り。
- **位数**：ファイル名は ExponentLattices、定義は `withOrders`／`stdOrders`、HodgeExpansion の冒頭と LongGap・CupProductBound の docstring は「exponents」、変数名は `c, o, lo, hi, o', d, orders, depth, wOrders, νOrders, qOrders`。
- **跳び**：`jump ρ γ u`（重複度）、`HasJumps … J`（Multiset）、`U γ`（Finset、許される跳び）、`jumpSet i`（文字ごと。**跳びの集合ではなく、跳びを含み 0 も入れた有限集合**）、`embJumps`、「weights」（`IsMainSummandWeights`、`dualDefect_le_of_few_low_weights` は名前が weights で主張は jumps）、「line u」「type u」（`formsOfType`）。`forall_mem_U_stepBack_of_lt_one`（SafeMoves.lean:674）は名前に古い `U` が残る。
- **標準**：`stdOrders l`（標準の位数）と `standardPoints`（位数は `raisedOrdersAtZero (-η)`、深さは `standardDepth`）。標準の点は標準の位数を持たない。
- **止まり場**：`stopOrders`、`stopPoints`（位数も深さも `stopOrders`）。一方 `pointsOver_stopOrders_nonempty`（DeepPoints.lean:294）や `pointsOver_longGapDepth_nonempty`（CutExponentBounds.lean:391）は深さが別（`plainDepth a t 1 t`、`longGapDepth`）で、`stopPoints` には `mem_stopPoints_of_mem_pointsOver` で落とす。
- **切り口**：`cut : Letter → Prop`（任意の述語）、`IsNearestCut`、`IsKillingCut`、「plain cut」（定義なし。`HasSignBefore` がそれに当たる）、`firstThinCut`。
- **余核**：`KillsCokernel` は `liftIdeal 0 0 i` への所属で定義され、何の余核かは定義からは読めない（docstring にはある）。`liftIdeal r l i` の法 r は中山の補題のための道具（:675）。
- `PairingSide.kerLattice` ＝ Y、`paramLattice` ＝ C、`tateDualSide` ＝「三つ目の側」。docstring では Y, C, Ỹ。
- 名前空間：局所 p 進ホッジ理論の `matrixLattice`、`CrystallineSizes`、`LettersReadThick`、`HasFewLowJumps` が `New.Selmer` にあり、同じ種類の `FitsWindows`、`NoMultipleNear`、`IsTameType` は `New.Lift`。
- 欄や補題の名前が仮定の断片：`CrystallineSizes.sq_le／cube_le／mul_cube_le／low_le`、`HasFewLowJumps.two_mul_le`、`hasCupExponent_of_le`（ℓ ≤ Q の場合）、`hasCupExponent_of_cube_le`（λ ≥ h³ の場合）、`Letter.signBefore_zero_or_longGap_sub`、`isLongGap_two_zero`。
- `IsSafeMoveFst e y x'` は `IsSafe e y (g•x' − x')`、`IsSafeMoveSnd e x y'` は `IsSafe e (g•x − x) (g•y')`（CupProductBound.lean:161–169）。後者だけ動く側に g が掛かる（余輪体の式から来るはずだが、定義には説明がない）。

### C16 [F4] 構造体に種類の違うものが混ざっている

[読]：
- `LettersReadThick k letter th ε Q h T s`（LocalLoss/CrystallineCocycles.lean:276）：図表の大きさ（`e_mul_f_eq_index`、`e_le`）、文字から読めること（`thick_iff`、`sign_eq`。どちらも条件 `th g ∨ Q < ℓ` つき）、場合分け（`isUnramified_or_sign_eq : k.IsUnramified ∧ 7 ≤ ℓ ∨ ℓ ≤ Q ∧ ∀ z z', s z = s z'`）、まばらさ（`not_thick_pow`）。docstring（:271–274）は一文に詰めてあり読みにくい。三つに分けられる。
- `HasFewLowJumps L h μ η U U'`（:262）：「U, U' の負の元は ≤ −h/2」と「L の低い跳びは μ 個以下」。名前は後者だけを指す。
- `IsMainSummandWeights r t J`（Basic.lean:114）：`rank_mem : r ∈ Icc 1 D.r` と `t_le : t ≤ D.t` は J についての条件ではない。
- `IsSummandClass D r J L F K U`（CrystallineDefect.lean:423）：類 (F, K, U) の条件と、成分 L の条件（跳び、階数）が一緒。
- `TameChart`（Lifting/TameCharts.lean:60）：データ 4 個（ξ, s, ϖ と元の図表）と性質 7 個。ϖ（p の e 乗根）は部分群が固定する、とだけある。
- `IsDepthStep a n g ω υ X`（ExponentLattices.lean:173）：X は `δX = ω^n − 1` で決まる。
- `IsScaledCupCoboundary`（CupProductBound.lean:186）：`∀ ⦃_ : TopologicalSpace Γ⦄, IsOpenEmbedding … → …` と、位相を全称で束ねている（位相を引数に持たないための工夫）。

### C17 [F3] 場合分けが `∨` と `if` で、同じものが何度も書かれる

[読]：
- 馴／結晶：`(∃ n : Fin 2, ℓ = D.levelPrime n ∧ ∀ s, IsWeilPair … → IsTameType ℓ D.r ((D.r + D.t) * D.r) (K s)) ∨ (F = ⊤ ∧ K = ⊥)`（CrystallineDefect.lean:429–432 と :701–703 に同文）。
- 「小さい負の跳びが無い ∨ 双対側が非正」：DeepPoints.lean:392–396（`h_gap_or_nonpos`）、CupOrthogonalityBounds.lean:246–247（`h_small`）、:366–367、LocalLoss/CrystallineCocycles.lean:504, 582（`HasFewLowJumps … ∨ ∀ g, U' g ⊆ Icc (-η) 0`）。
- 「不分岐で p ≥ 7 ∨ 符号が一定」：CutExponentBounds.lean:722–723, 843–844、CupOrthogonalityBounds.lean:422–423、`LettersReadThick.isUnramified_or_sign_eq`。付く条件が少しずつ違う（`10 * p^J * η ≤ b`、`8 * k.e ≤ p^(J+1)`、`ℓ ≤ Q`）。
- 「止まり場がどちらかの側にある」：`(∃ q ∈ S.stopPoints …, P.IsSafeMoveSnd κ q (…)) ∨ ∃ q' ∈ S'.stopPoints …, P.IsSafeMoveFst κ (…) q'` が 5 回（SafeMoves.lean:428–429, 598–601, 664–665、CutExponentBounds.lean:524–526, 567–568）。
- 「同符号 ∨ 長い隙間」：`i.HasSignBefore … ∨ i.IsLongGap …`（CutExponentBounds.lean:623–624, 725–727, 993–994）。
- 成分の添字 `Option (Fin t)`：`none` が主成分。`SummandCoordIndex`（Basic.lean:472）、`summandRep`（:493）、`if c = none then 1 else D.t`（CrystallineDefect.lean:590, 711）、`i.elim (J …) fun c ↦ {↑c}`（:707）。
- `crystallinityFilter w := ⨅ _ : w.val ∈ placesAboveM D, ⊥`（LocalLoss/LocalLattices.lean:184）：「M の上なら ⊥、そうでなければ ⊤」を、命題を添字にした下限で書いている。
- まばらさ：`∀ i, ∀ s ∈ Icc 1 J, ∀ t ∈ Icc 1 J, T i → T ((letterFrob ^ s) i) → ¬T ((letterFrob ^ (s + t)) i)` が 5 回（CutExponentBounds.lean:131–132, 772–773, 809–810, 841–842、CupOrthogonalityBounds.lean:420–421）。ℂ_ℓ 上の形が `LettersReadThick.not_thick_pow`、素点の形が Basic.lean:281 と CrystallineDefect.lean:178。

どう直せそうか：`inductive LocalType | tame (n : Fin 2) | crystalline`、`inductive Summand t | main | twist (e : Fin t)`、`def IsSparse (T) (J)`、`def HasStop P κ …`、`inductive GapKind | sameSign | longGap` のように名前を付ける。`IsKillingCut`（帰納型）が良い手本。

### C18 [F8] 同じ種類の量が型を行き来する

[読]：
- **欠損**：`dualDefect : ℕ∞`、`relLength : ℕ∞`、`normLength : ℕ∞ →+ ℝ≥0∞`、上界は `index (ℕ) * y (NNReal)`。Lifting の出口（CupOrthogonalityBounds.lean:301–303）は正規化しない `dualDefect ≤ (… : ℕ) * length O (O/p)`（ℕ∞）、LocalLoss は正規化した `O.normLength (dualDefect …) ≤ …`（ℝ≥0∞）。換算は `length_quotient_mul_length_residueField`（:166）。同じ量に二つの正規化。
- **defectBound**：`NNReal`。中の `D.m / D.k` は NNReal の割り算。一方 `crystalline_bound_le_defectBound`（CrystallineDefect.lean:362–363）の左辺は ℕ の切り捨て割り算（`2 * crystallineLoss … / (D.k * D.t)`、`ρ * D.m / (D.k * x)`）を ℕ で計算してから NNReal に写す。`defectBound D ℓ / (… : ℕ)` は NNReal の割り算で、docstring（:578）の「the division by `x` is exact」は NNReal では意味がはっきりしない。
- **跳び**：`ℤ` の Multiset（複素埋め込みごと）、Finset（係数の埋め込みごと）、重複度の関数 `jump ρ γ : ℤ → ℕ`（次元。無限なら 0）。窓の端は ℕ、元は ℤ。`u.natAbs`（Basic.lean:88, 126）と `|…|`（:89）が一つの定義に混じる。`(-(D.halfGap ^ 2 + 1 : ℕ) : ℤ)`（CrystallineDefect.lean:498）、`Icc (-1 + -(h : ℤ) ^ 2) ((h : ℤ) ^ 2 + 1)`（:107）。
- **切り捨ての引き算**：`b - 30 * h ^ 3`（crystallineLoss。docstring は max(…, 0)）、`(a - s : ℕ)`（FewLowJumps.lean:455, 482。docstring が「With `a - s` taken in ℕ」と断る）、`b / p - 7 * K`（CutExponentBounds.lean:892）、`p - 3`、`p - 1`。
- **対数と実数**：`CrystallineSizes.log_lt` だけ `Real.log`、ほかは `ℓ.log`（Nat.log）。`natLog_lt_of_two_mul_log_lt`（CrystallineCocycles.lean:215）がつなぐ。CupProductBound.lean:503–505, 1259–1260, 1227 は仮定・結論が ℝ（`(n : ℝ) ≤ a / p ^ J + ω' / (p - 1)`）。
- **位数**：値は ℤ、費用・指数（κ, e, cost）は ℕ。`raisedOrdersAtZero (t : ℤ)` と `standardDepth (t : ℕ)`。
- **埋め込みの添字**：`g : Gp ℓ`、`γ : O →ₐ[ℤ_ℓ] ℂ_ℓ`、`σ : E →+* ℂ`、文字 `i`。同じ「埋め込み」が四つの型で現れ、`coefficientEmbedding`、`complexEmbeddingOf`、`letterJumps` でつながる。`IsSummandClass` の J は `Gp ℓ → Multiset ℤ`、`IsMainSummandWeights` の J は `(E →+* ℂ) → Multiset ℤ`、窓の U は `(O →ₐ ℂ_ℓ) → Finset ℤ`。
- **群と係数環**：`Γ : Type` + `[OverGp Γ ℓ]` と、束ねた `Γ : GroupOverGp ℓ`（`⟨Γ⟩` で移る。CrystallineDefect.lean:137, 226）。係数環は `O : CoeffRing ℓ`、`R` + `PadicIntegerRing R ℓ`（TateDualBound）、`O : Type` + `PadicIntegerRing O p`（CupOrthogonalityBounds）、`O : k.Coeffs`（ζ つき）、`⟨O, ζ⟩`。

### C19 [F1] データを代入した式が、名前なしで主張に書き下されている

[読]：
- `D.halfGap ^ 2 + 1`（低い窓の半径 η）：CrystallineDefect.lean で 8 回（:73, 74, 450, 474, 498, 539, 541 ほか）。`4 * D.t`（遠い窓の幅）も同じ所に。`2 * D.halfGap ^ 2`（`card_small_le`、Basic.lean:126）とは `sum_count_neg_sub_one_le`（CrystallineDefect.lean:106）がつなぐ。
- `farWindowStart D i σ`（:55）は名前がある（＝ `(natB か offWeight) + iΔ + h − 2t`、docstring によると w_i − 2t）。
- `(D.r + D.t) * D.r`（馴型の多項式の次数の上界）：:431, 536, 702 と docstring。出どころは `isTameType_of_roots`（LocalLattices.lean:57）の `N * r`（N 個以下の根、それぞれ次数 r 以下）で、N = r + t は持ち上げの階数（主成分 ≤ r と指標 t 個）と読める（[推]）。
- `two_mul_tame_exponent_le_defectBound`（:336–340）：`3 * (D.r ^ 2 * ((D.r + D.t) * D.r + 1) ^ 2) + 150 * (D.halfGap ^ 2 + 1 + 4 * D.t + 1)`。`hasCupExponent_of_isTameType`（CupOrthogonalityBounds.lean:545）の `3 * (r^2 * (N+1)^2) + 150 * (η + W + 1)` に N, η, W を代入したもの。
- `3 r²(N+1)² + 150(η+W+1)` の出どころ（[推]）：r² は `lcm_pow_sub_one_le`（:190、e ≤ p^{r²}）、(N+1) は `killsCokernel_of_isKilledBy`（TameCharts.lean:418、`m * (q.natDegree + 1) ≤ κ`）と拡大での次数 +1（:262）、3 と 150 は DeepPoints.lean:397 の `3 * (κ + (8 * (6 * (a+η+W)) + 4) * d)`（a = 0、d ≤ 1 で 144(η+W)+12）。
- `CrystallineSizes.differentBound_mul_add_log_le`（CrystallineCocycles.lean:340–341）：`20 * (ℓ.log (h^3) + 1 + d) * (2*G) + ℓ.log (2 * (b + δ + 5 * (2*G))) ≤ K`。`isScaledCupCoboundary_sparse_thick` の仮定（CutExponentBounds.lean:846 `20 * (J+1+d) * η + p.log (2 * (b + 5*η)) ≤ X`）に η := 2G、J := ⌊log_ℓ h³⌋、b := b+δ を代入した写し。その `20`、`5` は `cutSizes_zero_shift` の `4 * (J+1+d) * W`、W = 5η から（[推]）。
- `crystalline_bound_le_defectBound`（CrystallineDefect.lean:362–363）の左辺は、`normLength_dualDefect_le_of_crystallineSizes` の仮定 `hy` に Q = kt、μ = ρm/(kx) を代入した写し（docstring がそう言う）。
- `IsMainSummandWeights.low_or_high` の境：`D.gap ≤ 4 * u.natAbs ∧ u.natAbs ≤ 2 * D.m * D.gap`（Basic.lean:88）。docstring は別の単位で「h₂/2 ≤ |u| ≤ 4 m h₂」（CrystallineDefect.lean:560, 673）。

どう直せそうか：`D.lowRadius := D.halfGap ^ 2 + 1`、`D.farWidth := 4 * D.t`、`D.liftRank := D.r + D.t`、`D.tameDegree` を Data 側の定義にし、一般の定理の結論を関数（`tameExponent r N η W`）にして代入を一行にする。

### C20 [F1] Lifting の中のその他の定数

[読]（出どころは注記のあるもの以外は読み取れなかった）：
- `FewLowJumps`：`11 * ∑ i, (n i * (a+1) + r i * (W+1))`（:918, 969）。出どころは主張から読める：極を除く `a * n i`（:556）+ 負の窓の深さ `(a+1) n i + 3(W+1) r m + 6a n m`（:677）= `(2a+1) n i + 3(W+1) r m + 6a n m`（:755）。文字にわたって足すと `8(a+1)∑n + 3(W+1)∑r ≤ 11 ∑(…)`。
- `negativeWindowDepth`：`b + W + a + η`、`W + 1 − u + 2a`（:82–83）。`fewLowJumpsDepth`：`2a + η`。
- `SidePoints`：`4 * m + p.log H`（:102）、`8 * m + 2 * p.log H + (4*n+2) * d`（:136）。`DeepPoints`：`(8*n+4) * d`（:74。二つの `twoWindows` の合併なので前の 2 倍）、`3*κ + 2*stepCost`（:180）、`2*κ`（:332）。
- `LongGap`：`p^(4*δ)`、`3 ≤ p^l`、`A ≤ p^l * δ`、`N = s + g * ∑_{a<l} p^a`（:397）。
- `CupProductBound`：`(p−1) * a ≤ e * (ω + κ)`（:1119）、`e * ω ≤ p − 2`（:1153）、`(p−3)(s+t)`・`5 ≤ p`（:1168–1169）、`8 * e ≤ p^(J+1)`（:504, 1258）、`2J d ω' + (2J+4) ω'/(p−1) + 8eω/p^(J+1)`。
- `TameCharts`：`n + κ + 2 < p`（:417）。
- `CutExponentBounds`：`2*J+1`（切り口までの距離の上界）、`2*J+2`（段を考える水準の数、:199）、`s i + W ≤ p * n`、`4 ≤ W`（:211）、`V + 4*η ≤ W`、`10 * p^J * η ≤ b`（:723, 843）、`(b + 10*η)/(p−3) + 1`（:726）、`G + 7*K ≤ b/p`（:939）、`b < K * p^2`、`2*G < K*p`。
- 素数の下界が場所で違う：`5 ≤ p`（FewLowJumps、IsLongGap、IsKillingCut）、`7 ≤ p`（any_pattern、LettersReadThick）、`3 ≤ p`（:705）、`r < p`（CupOrthogonalityBounds.lean:497）。

### C21 [F2] 名無しのまま `∃` で出てくるもの（C8・C9 以外）

[読]：
- 「O が十分大きい」：`∀ᶠ O : CoeffRing ℓ in Filter.atTop`（CrystallineDefect.lean:225, 583, 698）。どの O より大きければよいかは名前がない。:225 ではさらに `∃ k ζ T s`（図表、冪根、厚さの述語、符号）。この四つは後の定理（:575）の明示的な引数になるので、構成として名前が欲しい所。
- `ribetCocycles.exists_graph_subrepresentation`（Basic.lean:423）：`∃ k Y`（Artin–Rees の指数 k と部分表現）。
- `ComesFromClass`（TateDualBound.lean:61）：`∃ Y, 𝒬 Y ∧ ∃ t, … ∧ ∃ a ∈ crysCocycles, t ∘ a = s`。定義そのものが三重の ∃。
- `IsTameType`（CupOrthogonalityBounds.lean:78）：`∃ q : ℤ_p[X], q.Monic ∧ q.natDegree ≤ N ∧ K (q.map …)`。
- `IsLatticeIn.exists_equivariant_embedding`（LocalLattices.lean:99）：`∃ F b`。
- `exists_z_pow_mem_liftIdeal`（CupProductBound.lean:1116、`∃ a`）、`exists_lift_of_mem_liftIdeal`（:742）、`exists_frobE_dvd_smul_sum_sub_sum`（ExponentLattices.lean:279、p^{cost a 0} 個の元 t_l）。
- `exists_tameChart`（TameCharts.lean:624）、`exists_tameChart_e_eq_lcm`（CupOrthogonalityBounds.lean:497）、`exists_chart_untilt_varpiFlat_eq`（TameCharts.lean:555）、`exists_inertia_smul_z_eq_teichmuller(_mul)`（:563, 582）。
- `exists_taylor_expansion_of_mem_stdOrdersPart`（LongGap.lean:237、`∃ ξ`）、`exists_expansion_pow_E`（:213）、`exists_wittMap_sub_smul_constantAt_mem_of_long_gap`（:393）。
- `exists_isSafePath_of_stop`（SafeMoves.lean:420、`∃ w w'`。docstring によれば道は `(w, φ^l x₀')` → `(w, w')` → `(x, w')` と決まっている）、`exists_stop_of_isLongGap`／`exists_stop_of_hasSignBefore`（CutExponentBounds.lean:511, 556）。
- `exists_extend_form`、`exists_(linearMap_)form_cocycle_eq_coboundary`（SidePoints.lean:380–436）、`exists_sum_smul_mem_locKisinPart_sup`（HodgeExpansion.lean:712）、`exists_sub_sum_smul_mem_withOrders_raiseOrder`（:629）、`exists_sum_smul_sub_mem_deepElements`（FewLowJumps.lean:231）、`exists_sub_mem_deepElements_of_smul_sub_mem`（:145）。これらは線形代数の存在で、名前を付ける必要は薄い。

### C22 [そのほか] 数学を読む人にとって分かりにくい構造

[読]：
1. **主定理の場合分けが証明の中にしかない**。`normLength_dualDefect_le_of_crystallineSizes` の「小さい ℓ／b の近くを割る ℓ／一般の ℓ」の三つは、主張からは見えず、証明の注釈（CrystallineCocycles.lean:590–593）で分かる。三つの補題（:375, 429, 493）の仮定は似ているが、窓の半径が `2*G`／`η`／`η`、文字の述語が ℂ_ℓ 上（`T (theta (k.letterTeich i))`）／文字の上（`T i`）と違う。
2. **長い docstring の写し**。`defectBound` の説明（6 行）が CrystallineDefect.lean の 5 つの docstring に同文で入っている（:331–335, 353–357, 523–527, 574–578, 689–693）。Kummer の図表などの「Notions from other files」は Lifting の 4 ファイルの冒頭でほぼ同文（DeepPoints.lean:32–54、FewLowJumps.lean:25–47、LongGap.lean:25–45、CutExponentBounds.lean:31–55）。主張より docstring の方がずっと長い定理が多い。
3. **使わない仮定・任意の引数**：`pow_smul_constantAt_mem_deepConstants` の `_hb_gt`（FewLowJumps.lean:477）、`sum_cost_zero_Ico_multiple_le` の `_ht_ge`（:616）、`sum_cost_one_Ico_negativeWindowDepth_le` の `β'`（:640。docstring が「it is arbitrary here」）、`LettersReadThick` の `ι, letter, th, ε`（docstring が「enter only through `h_chart`」、:370）。`summand_defect_le_at_place` の仮定はすべて `_h…` という名前（:701–708。使われているかは未確認）。
4. **`twoWindows n c`**（SidePoints.lean:63）は「0 と c の周り」の二つの窓。実際には `twoWindows n b ∪ twoWindows n (-b)`（0, b, −b の三つ）として使われ（DeepPoints.lean:74, 122, 228、FewLowJumps.lean:432）、`NoMultipleNear`（SidePoints.lean:70）は同じ集合を `|y| ≤ n ∨ |y − b| ≤ n ∨ |y + b| ≤ n` で書く。
5. **`PairingSide.extensionLattice` などが `abbrev` で、証明つきの欄を持つ**（CupProductBound.lean:81–90）。`trivialLattice` の `embJumps _ := {-0}`（:98）は docstring が理由を断っている。
6. **`universalSide`**（CupOrthogonalityBounds.lean:94）：格子から側への移り。`hF : Filter.map k.subgroup.subtype ⊤ ≤ F` は「F の集合はどれも Γ' を含む」の意味だが、式からは読みにくい。
7. **Tate 双対の向き**。類の側が符号 `−ε`、L の側が `ε`（Lifting）。LocalLoss では `L c` が類（U）に入り、その Tate 双対が U' = {−u−1} の側。`hasCupExponent_of_isTameType` と :534 では `fun s ↦ K s⁻¹`（逆元での条件）が双対側に現れる。どちらが「元の格子」かを決める語が無い。
8. **Basic.lean の中身が広い**。CM 符号、主成分の重さの条件、`crystallineLoss`、b 素点の間隔、Ribet の余輪体（Artin–Rees）、直和成分の添字、結晶的条件、局所の埋め込み、の 8 つの話題が一つのファイルにある。
9. `invariantsMod` は `.copy` で所属条件を整えている（ExponentLattices.lean:941–942。docstring が断っている）。

---

## 2. 候補の数

C1〜C22 の 22 項目（細目を数えると 100 か所以上）。型ごと：F1 が C3・C4・C5・C19・C20、F2 が C8・C21、F3 が C1・C7・C17、F4 が C4・C5・C6・C16、F5 が C6・C8・C9・C12・C13、F6 が C2・C14・C15、F7 が C2・C10・C11、F8 が C18、そのほかが C22。

---

## 3. ファイルごとの読んだ範囲

読み方：スクリプトで「定理・補題の証明の本体だけを落とした写し」（定義・構造体・docstring・主張は全文）を作り、16 ファイルぶん（約 6,700 行）を全部読んだ。主張が `let` で始まる二つ（TateDualBound.lean:112、FewLowJumps.lean:959）は元のファイルで結論まで読んだ。写しが主張を途中で切っていないかは、この二つ以外は個別には確かめていない。

| ファイル | 主張 | 証明を読んだ所 |
|---|---|---|
| Lifting/CupOrthogonalityBounds.lean | 全部読んだ | なし |
| Lifting/CupProductBound.lean | 全部読んだ | なし |
| Lifting/CutExponentBounds.lean | 全部読んだ | なし |
| Lifting/DeepPoints.lean | 全部読んだ | なし |
| Lifting/ExponentLattices.lean | 全部読んだ | `coordRetractWithSpec`（定義がタクティクなので全文） |
| Lifting/FewLowJumps.lean | 全部読んだ | `scaledCupLattice_spec` の冒頭 10 行 |
| Lifting/HodgeExpansion.lean | 全部読んだ | なし |
| Lifting/LongGap.lean | 全部読んだ | なし |
| Lifting/SafeMoves.lean | 全部読んだ | なし |
| Lifting/SidePoints.lean | 全部読んだ | なし |
| Lifting/TameCharts.lean | 全部読んだ | なし |
| LocalLoss/Basic.lean | 全部読んだ | なし |
| LocalLoss/CrystallineCocycles.lean | 全部読んだ | `normLength_dualDefect_le_of_crystallineSizes`（:589–652）全文 |
| LocalLoss/CrystallineDefect.lean | 全部読んだ | `normLength_dualDefect_le_of_isSummandClass`（:590–652 まで。最後の十数行は読んでいない） |
| LocalLoss/LocalLattices.lean | 全部読んだ | なし |
| LocalLoss/TateDualBound.lean | 全部読んだ | `crystallineCoboundaryQuotient_spec` |

確かめていないこと：
- Lib 側の定義（`InClass`、`Pairing`、`cupOrthogonal`、`dualDefect`、`HasCupExponent`、`KummerChart`、`JumpLattice`、`stdOrders`、`jumpBound` など）は、定義の一行目と、担当ファイルの docstring の説明だけで理解した。
- `D.weight`、`D.natB`、`D.bPlaces` の中身。「b 素点で重さが natB、ほかで offWeight」は `farWindowStart` の docstring からの読み。
- 定数の出どころのうち [推] と書いたもの（30、3a、51、10³、10⁴、150、20、5）は、主張どうしの算術の照合で、証明は読んでいない。`6 * (a + η + W)` の 6、`99`、`12`、`(p−3)`、`8e ≤ p^{J+1}` の出どころは分からなかった。
- `_spec` や欄のどれが実際に下流で使われているか、未使用の宣言があるかは調べていない。
- 担当外のファイル（`ClearingBound.lean`、`FitTwistsExist.lean`、`FirstOrder/TraceRelations.lean`、`Reduction/Data/AdmissibleData.lean`）は grep と数十行だけ。
