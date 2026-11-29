# Congruences/Selmer と Congruences/GaloisRepresentations のリファクタリング候補（第 2 回の調査）

読んだだけで、ソースは一切変更していません。パスは `grh-snapshot/src/New/Congruences/` からの相対、行番号は snapshot のものです。

読み方：21 ファイルすべてについて、定義・構造体の全文と、定理・補題の docstring と主張（結論まで）を読みました。証明の本体は、主張の意味や数の出どころを確かめる必要があった所だけ見ています（どこを見たかは各項目の「確かさ」に書きます）。範囲外の定義は `IsMainSummandWeights`（LocalLoss/Basic）、`IsAuxTwist`（FirstOrder/EvenClasses）、`IsFromU1`・`selmerModule`・`twistRep`（Lib）、出口の `FitTwistsExist.lean` の 280–560 行だけ確かめました。

前回の報告（`congruences.md`）の候補 2, 5–9, 13–15, 17–19, 21 はこの範囲に掛かっています。同じことはくり返さず、今回新しく分かったこと（数の出どころ、内訳、使われていない節など）を足す形で書きます。前回の番号は「前回 #n」と書きます。

---

## 筋のまとめ

### (a) Selmer：一般定理とひねりの定理

**入力（一般定理 `exists_anticyclotomic_twist`、GeneralTheorem.lean:439）**

- CM 体 `E`、素数 `ℓ`、素点の有限集合 `S₀ ⊇ {v ∣ ℓ}`、`S₀` の ℓ と素な素点での惰性の元 `g₀`。
- 有限個の **Selmer データ** `T i`（`SelmerDatum`、SelmerData.lean:109）。格子 `O^n` への作用 `ρ`、分岐してよい素点 `places ⊆ S₀`、ℓ の上の各素点での局所コサイクルの加群 `Z_w`、スカラー `ζ_*` で働く惰性の元 `γ_*`（`ζ_*² − 1` は単元）。各データに数 `β_T = globalTerm + placesTerm + firstPrimeTerm` が決まる（:181）。
  - `globalTerm`：`a ≠ 0` にわたる `Hom_G(T/a, (T/a)^{*c})` の長さの上限（:81）。
  - `placesTerm`：`places` の ℓ と素な素点での「局所コサイクルの長さ − `T/a` の長さ」の上限の和（:88, :94）。
  - `firstPrimeTerm`：`g = g₀, g₀^{-c}` での `v(det(ρ g − 1))` の和（:99）。
- 有限個の **Stickelberger の系** `Y k`（`StickelbergerSystem`、StickelbergerSystems.lean:226）。指標 `ϑ`（`ϑ(g₀) ≠ 1`）、整数の列 `exponents`、各有限集合 `Q` に類群 `Cl_Q`（ノルム 1 のイデール類、:110）の群環の元 `Θ_Q`。素点を足すとオイラー因子 `∏_e ∏_± (1 − (ϑψ)(φ)^{±1} N(P)^{−e})` が掛かる（ノルム関係式、:245）。数 `β = v(1(Θ_∅)) + 2·#exponents·v(ϑ(g₀) − 1)`（:260）。
- 係数環が十分大きいこと（`IsTorsionLevel T M`、Line.lean:495）：`M > β_T + 1`、剰余体の位数 `> 2·rank·len(O/ℓ^M) + 1`。
- `m ≥ 1`、`ε > 0`。

**結論**：補助の集合 `Q`（`IsAuxiliary S₀ Q`）と一つの指標 `ψ` があって、`ψ, ψ², …, ψ^m` のどれも `IsSmallTwist`（GeneralTheorem.lean:74）を満たす。すなわち

1. `ψ` は U(1) から来る（`IsFromU1 (placesDividing E ℓ) Q ψ`：`ψ(Art y) = η(y/ȳ)`、導手は `Q`、ℓ の上で自明）。位数は ℓ 冪、`Q` の各素点で分岐。
2. (a) 各データで `len Sel_Q(T ψ) ≤ β_T + ε`（係数 `Frac(O')/O'`、十分大きい `O'` すべてで。`TwistedLengthLe`、Line.lean:143）。
3. (b) 各系で `v(ψ(Θ_Q)) ≤ β + ε`。
4. (c) `∑_{w ∈ Q ∪ Q̄} v(ψ(γ_w) − 1) ≤ ε`（分岐が「浅い」＝ `ψ(γ_w)` が ℓ 進的に 1 から遠い）。

**「小さいひねり」**は、この `IsSmallTwist` を満たす `ψ` のこと。「小さい」は ε のことで、ひねり自体が小さいのではなく、**ひねっても Selmer 群・L 値・分岐の量が `β + ε` を超えない**という意味。

**証明の流れと、各語の意味**

- **補助の素点**（AuxiliaryPrimes.lean）：ノルムが素数で `≡ 1 mod ℓ^N`、`P ≠ P̄`、`S₀` の外の素点 `P`。データ `AuxPrimeData`（:60）＝ `Ω` の素点、馴分岐惰性の生成元 `γ_P`、フロベニウス `φ_P`、`ℤ/ℓ^N` への反円分指標 `λ_P`（`λ_P(γ_P) = 1`、`P, P̄` の外で不分岐）。チェボタレフで、フロベニウスを指定した元の近くに取れる（`exists_isAuxPrimeDataAt`、:383）。
- **結ばれた素点（tied）**（`IsTiedPrimes`、:495）：補助素点の集合 `J`、最初の素点 `P₀ ∈ J`（傾き 0、`φ_{P₀}` は `g₀` の近傍 `W` の中）、各 `v ∈ J` と各データ `i` に**傾き** `s_v ∈ O`。**結び（tie）**はコサイクルへの条件 `z(γ_v) = s_v · z(φ_v)`（と共役側）（`tieRelations`、:540）。結ばれた Selmer 群 `tiedSelmer R J x i a`（SelmerData.lean:247）は、`places ∪ R ∪ R̄` の外で不分岐、局所条件、`γ_*` で 0、`J` の上で結びを満たすコサイクル（mod `a`）。傾き 0 は「そこで不分岐」と同じ（Descent.lean:389）。
- **降下**（Descent.lean）：新しい補助素点を、傾きを選びながら足していく。「傾け（tilting）」の補題（:71）で、悪い剰余類（高々 `2·rank` 個）を避ければ、足した後の群は「古い群のうち `frobInTameImage` に入る部分」より長くない。足すたびに長さの総和 `totalTiedLength` が 1 以上減る。もう減らせなくなったとき（すべての新しい素点で `Sel(J) ≤ frobInTameImage`）、次の「鏡」で長さが抑えられる。結論（:727）：ある `s` があって、すべての `N > M` で `#J ≤ s` かつ `len Sel(J) mod ℓ^M ≤ globalTerm + placesTerm`。
- **数える（Count.lean）**：Greenberg–Wiles の不等式。`len Sel(J) ≤ len Sel^*(J) + placesTerm`（:530）。双対 `Sel^*` は「分裂する素点での関係式の加群」として与えられる（`dualSelmer`、:279）。
- **鏡（Mirror.lean）**：共役な素点での相互法則。`z ∈ Sel(J)`、`y ∈ Sel^*(J)` に形式 `Ψ(h, h') = ⟨z(h), y(h')⟩ − ⟨z(h'^c), y(h^c)⟩`（`mirrorForm`、:263）を作る。`h ↔ h'^c` を入れ替えて映すので「鏡」。群 `H`（`sahGroup`：`γ_*` と `γ_*^c` との交換子で生成、SelmerData.lean:467）の上で `Ψ = 0` を示し、`η(z(h)) = y(h^c)` となる `G` 写像 `η : T/a → (T/a)^{*c}` を作る（`conjugateDualSelmerMap`、:592）。よって `len Sel^* ≤ globalTerm`（:711）。Sah の補題（`γ_*` で消えるコサイクルは `H` の上で決まる）が土台。
- **一つの連立方程式（OneSystem.lean）**：`ψ_X(g) = ∏ (1 + X_j)^{λ_j(g)}`（`universalChar`、:69）。点 `x` でのひねりの Selmer 加群 `Sel(x)`（`selmerAtPoint`、:414）は、`O[X]` 上の一つの行列 `A` の `A(x)` の核と同型。その極大小行列式の付値の最小が `len Sel(x)`（:496）。`x_j = ζ_j − 1` のとき `ψ_x` は本当の指標 `∏ ζ_j^{λ_j}`（`pointChar`）。
- **ほどいた（Untied.lean、表題は「The failure to be tied」）**：結びを外したときの長さの増え方。馴分岐の関係式 `(φ − 1) z(γ) = (γ − 1) z(φ)`（:137）から、直線上の点では `tie_w(z) = z(γ_w) − s z(φ_w)` が `(1+y) ρ(φ_w) − 1` の核に入る。よって増え方は `v(P¹(y))`、`P¹ = ∏_w det((1+Y) ρ(φ_w) − 1)`（`tiePolynomial`、:208）以下（:527）。最初の素点の結びを外す代価は `∑ v(det(ρ(g) − 1))`、`g = g₀, g₀^{-c}`（:563）。これが `firstPrimeTerm` の出どころ。
- **直線（Line.lean）**：変数 `X_v`（`v ∈ J`）の空間の中の直線 `X_{P₀} = Y`、`X_v = s_v Y`（`lineDirection`、Untied.lean:170）。データ `T` の多項式 `P` は、直線上で `P(x) ∣ P⁰(y) P¹(y)`、`v(P⁰(0)) ≤ β_T`、`v_r(P¹) ≤ s₀ r`（ガウス付値）。座標の付値が `r` 以上のある点で `v(P) ≤ β_T + s₀ r`（:391）。結果は `TwistPolynomials`（:507）にまとめられる。
- **Stickelberger の系を直線上で（StickelbergerLine.lean）**：系の多項式は `P = ψ_X(Θ_J)`。こちらの直線は「`P₀` の変数以外を 0 にした直線」。`(1+X)^{j₀} P(X, 0) ≡ R₀ R₁ mod (1+X)^{ℓ^N} − 1`（:438）。`R₀` は `Θ_{P₀}` から来て `v(R₀(0)) ≤ β`、`R₁` はオイラー因子で、ガウス付値が小さい。
- **1 の冪根（RootsOfUnity.lean）**：付値 `≥ ρ` の点で `∑ v(P_i(x_i)) ≤ β` なら、位数が ℓ 冪の 1 の冪根 `ζ_j`（`v(ζ_j − 1) ≤ ρ`）で、`v(P_i((ζ_j − 1)_j)) ≤ v(P_i(x_i)) + ε` となるものがある（:500）。座標を一つずつ動かす。調和級数の発散で「根の少ない半径」を見つける。
- **一般定理（GeneralTheorem.lean）**：以上を合わせる。`r` は `s₀ r ≤ ε` となる有理数（`rationalRadius`、:163）、`ψ = ∏ ζ_𝔮^{λ_𝔮}`（`TwistPolynomials.twist`、:188）。`ψ^j` は `ζ^j` に当たる。

**L 値の系（ClassSums.lean、LValueSystems.lean）**：分岐する組 `p = (ν, z)` と符号 `δ` に対して、`Θ_Q` が「ひねった L 値 `L(z, (ν ξ^δ)^{-1})` の比」を補間する Stickelberger の系を作る（LValueSystems.lean:316）。ℂ の側の補間（`IsTwistMeasure`、ClassSums.lean:66）は、`z ≥ 2` なら U(1) からのテータ持ち上げのノルムの二乗（`integralAlgebraicPart`）、`z = 1` なら U(2) 上の周期の絶対値の二乗（`detPeriodMeasure`、:314）。結論：`v(ψ(Θ_Q)) ≤ β + c` なら `v(ι(比)) ≤ 4 v(N w − 1) + c`（:401）。

**主成分は Selmer データである（MainSummands.lean）**：`IsMainSummandLike` を満たす表現 `R` には、十分大きい係数環の上で Selmer データになる格子があり、`normLength β_T ≤ (4f + 3)·rank·v_ℓ(chosenGroupOrder)`（:302）。

**ひねりの定理（`exists_mFoldTwist_hasDivisibleSelmerLengthLe`、TwistingTheorem.lean:375）**：入力は、データ `D`、`ℓ`、`ι : ℂ ≃ ℚ̄_ℓ`、`IsMainSummandLike` を満たす有限個の表現 `R i`。結論は、`m` 重のひねり `τ`（`D.MFoldTwist`：重さ 0 の U(1) の馴分岐指標で、`τ^j`（`1 ≤ j ≤ m`）がどれも導手の各素点で分岐）があって、各 `ξ = τ^j` と `ψ = ξ.invAvatar` について

1. `IsAuxTwist (badPlaces D ℓ) ξ.Q ψ (twistError ℓ D)`（導手は補助的、分岐の和 `≤ e'_ℓ`）、
2. 各 `i` で `ψ R i` の格子の結晶的 Selmer 群（係数 `Frac(O)/O`）の長さ `≤ e'_ℓ`、
3. 分岐する組 `p` と符号 `s` すべてで `v(ι(|L(z,(νξ^s)^{-1})| / |L(z,ν^{-1})|)) ≤ e'_ℓ`。

ここで `e'_ℓ = twistError ℓ D = (4f + 3)·r·v_ℓ(chosenGroupOrder) + 2^{−ℓ}`。一般定理を `S₀ = badPlaces`、`g₀ =` 選ばれた素点 `w` の馴分岐生成元、`m = D.m`、`ε = 2^{−ℓ}` で使い、ガロア指標を「馴分岐指標の逆の ℓ 進アバター」と読み直す（`exists_tameChar_invAvatar_eq`、ClassSums.lean:461）。

### (b) GaloisRepresentations：固有値の組・ラベルから主成分まで

1. **形式からガロア表現へ**：`Attached H R`（Lib）は「ヘッケ多項式の系 `H` に表現 `R` が付く」。付いた表現は共役自己双対（跡で `tr R(g^c) = cyc(g)^{1−n} tr R(g^{-1})`、`isConjSelfDual_of_attached`、AttachedRepresentations.lean:388）。
2. **ラベル（型の多項式）**：選ばれた素点 `w`（`p₀ p₁` の上）ごとに、剰余体上の多項式 `c i`。形式が「ラベル `c` を持つ」＝ `∏ GL_r(k_w)` の群環の冪等元 `tupleIdem r c` で固定される（`typeProjection`、SelmerHypotheses.lean:692）。ガロア側では「`w` での惰性が `c i` の根を通して働く」（`IsRepOfType.labelled`、:721）。
3. **型を持つ表現**（`IsRepOfType O k J c S R`、:718）：共役自己双対（ひねり `1 − k`）、ホッジ・テイトの跳び `J`、水準 `S`、ラベル `c`。ラベル付きの固有形式に付く表現はこれを満たす（`isRepOfType_of_hasProductLabel`、AttachedRepresentations.lean:682）。指標のアバターでひねっても保たれる（跳びとラベルがずれる、`twist_avatar`、:603）。
4. **正規化**：`normalisedRep O R = R ⊗ normalizingAvatar O`（SelmerHypotheses.lean:592）。降下の組 `O`（階数 `r` の空間 `W` と階数 `n = r + t` の空間 `V`）の `V` 上の形式に付く表現を、`W` の指標でひねる。その跳び（`normalisedJumps`、BaseLevelOfLabel.lean:259）は、`0, 1, …, t − 1` と `(t − 1)/2 ∓ (λ_c + κ')`（`c : r`）（:341）。**前半が「円分指標の逆の冪の列（string）」、後半が主成分の跳び**。
5. **主成分**：
   - 条件の束 `IsMainSummandLike D t J R`（SelmerHypotheses.lean:458）：水準が空の共役自己双対表現（`t` は列の長さ）、跳びが `IsMainSummandWeights` を満たす、`p₀p₁` の上の惰性が有限位数で `det(R γ − 1)` の付値が抑えられる、格子の像が全行列を張る、円分指標が `p_i^{rank}` の元がスカラーで働く、ある惰性の元が位数の大きいスカラーで働く。
   - `IsMainSummand O z R`（:706）：(a) `R` はある跳びで `IsMainSummandLike D O.rankDiff`、(b) `O` のすべての馴分岐ひねり `ϑ` について、固有値の組 `z` を持ち上げる固有形式に付く正規化した表現の跡が `ψ·tr R + ∑_{e<t} cyc^{−e}`（`HasLiftTrace`、:696）。つまり**持ち上げの表現は「ひねった主成分 ⊕ 円分指標の列」**で、主成分はひねりによらない。
   - 作り方（RowsFromEigensystems.lean:494）：`W_m` 上の良い形式の固有値の組 `p` → 代数的形式 → 付いた表現 `R`（階数 `r`）→ `mainSummandRep ι O R = R ⊗ avatar(μ_j^{-1}|·|^a)`（:386）。U(1) の主対（`IsMainPair`）では、自明表現から同じ式で作る（`mainPairSummandRep`、FitTwistsExist.lean:295）。
6. **ヤング図形・重さ・跳びとの結びつき**：`W` 上の形式の重さは `(d, κ)`（列の数とデターミナントの冪）で、その Harish-Chandra パラメータの 2 倍が `D.paramW = 2·targetParameter`。跳びは `jumps (d, κ) r σ`。主成分の跳びは `t/2 − ε(λ_q + w_j)`（`ε = cmSign σ`、`λ_q = D.targetParameter v q`、`w_j = D.liftWeight j v`）（`map_jumps_sub_eq_map_targetParameter`、RowsFromEigensystems.lean:456）。`IsMainSummandWeights`（LocalLoss/Basic.lean:114）は、これらが「低い（`Δ/4 ≤ |u| ≤ 2mΔ`）か、`∓w_j` から `t` 以内（高い）」「小さいものは高々 `rm/k` 個」「負のものは共役の対で高々 `r` 個」を満たすと言う。`q + 1 < k` が高い跳び、`k ≤ q + 1 ≤ r` が低い跳び（:77, :95）。ヤング図形（`O.columnCount`）は `V` 上の形式の重さとして現れる（`(τ, i) ↦ k⁺(τ, i) + k⁻(τ, n − i)`）。
7. **水準の基礎データ**（`baseLevelOfLabels`、BaseLevelOfLabel.lean:593）：冪等元の像を含む形式の空間と、その固有値系の表現が `IsRepOfType` を満たし、補助素点の上の惰性で `(R g − ψ(g))(R g − 1) = 0` を満たすこと（:623）。パッチング（FirstOrder）への入力。

### (c) 出口へ渡すもの

`exists_isRegularFamily`（FitTwistsExist.lean:539）は `exists_mFoldTwist_hasDenominatorsLe`（:493）を各 `(ℓ, ι)` に使う。その中でこの二つのフォルダから使われるのは：

| 渡す定理 | 場所 | 渡すもの |
|---|---|---|
| `exists_isMainSummand_descentPair` | RowsFromEigensystems.lean:494 | 各 `j` と `W_m` の各固有値系に、階数 `r` の主成分 `R`（`choose` で取る） |
| `mainSummandRep`、`mainSummandRep_spec`、`isLiftSetting_mainPair`、`isMainSummandWeights_mainPair` | RowsFromEigensystems.lean:386, 400、AttachedRepresentations.lean:134、RowsFromEigensystems.lean:206 | 各主対に、階数 1 の主成分 `R₁` |
| `exists_mFoldTwist_hasDivisibleSelmerLengthLe` | TwistingTheorem.lean:375 | ひねり `τ` と、三つの上界（分岐、Selmer、L 値の比）。すべて `twistError ℓ D` |
| `isLiftSetting_descentPair` | AttachedRepresentations.lean:83 | 良いラベルの組が持ち上げの設定になること（持ち上げの空間を張る形式の記述に） |
| `trivialLift_mem_range_typeProjection` | AttachedRepresentations.lean:163 | U(1) からの自明な持ち上げが、ラベル `X − 1` の冪等元の像に入ること |
| `coprime_prod_q_of_isAuxiliary` | ClassSums.lean:414 | `ℓ ∤ τ.normQ`（`IsRegularFamily.coprime`） |
| `baseLevelOfLabels`、`_spec`、`offPrimeChosenPlace` | BaseLevelOfLabel.lean:593, 623、AttachedRepresentations.lean:276 | FirstOrder/DenominatorBound を通して、分母の上界へ |

`IsRegularFamily` の三つのフィールドとの対応：`coprime` ← `IsAuxTwist` の中の `IsAuxiliary`、`height_le` ← L 値の比の上界（`twistError` を素数にわたって足す）、`denominatorBound_spec` ← Selmer の上界と `IsAuxTwist` を FirstOrder に渡して得た `DenominatorLe`。

---

## 候補（重要と思う順）

### 1. `IsMainSummandLike` は数学の定義ではなく「Selmer 側が要る帰結の一覧」で、主成分の定義が三通りある
- 型：F4、F6、F1
- 場所：GaloisRepresentations/SelmerHypotheses.lean:458–488（`IsMainSummandLike`）、:706（`IsMainSummand`）、Selmer/MainSummands.lean:10–12（冒頭の説明）、GaloisRepresentations/RowsAndColumnsFromLabels.lean:609（`IsRepOfType.isMainSummandLike`）、:317
- 何が起きているか：
  - フィールドの内訳（継承を含めて 13）：`IsConjSelfDual` から 3（`continuous`、`nondeg`、`trace_conj`）、`IsConjSelfDualOfLevel` から 1（`local_conditions`、三つの連言）、`IsMainSummandWeights` から 5（`rank_mem`、`t_le`、`weightIndex_spec`、`card_small_le`、`card_neg_le`）、自前の 4（`inertia_above_M_spec`、`span_eq_top`、`exists_scalar_cyclotomicChar`、`exists_scalar_inertia`）。選ぶものは無く、全部が `R`、`t`、`J` への条件。
  - 自前の 4 つは、どれも `IsRepOfType`（水準が空、ラベルつき）と `IsLiftSetting` から**証明される帰結**（RowsAndColumnsFromLabels.lean:609）。`inertia_above_M_spec` は `IsRepOfType.levelInertiaExponent_spec`（:317）の結論を一字一句そのまま写した 5 連言で、その中に上界 `ellVal ((R γ).val - 1).det ≤ card n * padicValNat ℓ D.chosenGroupOrder` が二つ入っている（F1：結論の不等式が述語に入っている）。`span_eq_top` と `exists_scalar_cyclotomicChar` は `∀ᶠ O : CoeffRing ℓ in atTop, ∀ u, IsLatticeIn R u → …` という、格子についての帰結。
  - 「主成分」の説明が三つある。(i) `IsMainSummandLike` の docstring：「A main summand: a conjugate self-dual representation of empty level …」。(ii) `IsMainSummand` の docstring：「`R` is a main summand (`IsMainSummandLike`), and it serves all twists of `O`」。(iii) MainSummands.lean の冒頭：「A row is an ℓ-adic representation `R` that satisfies `IsMainSummandLike`. A main summand is a lattice `u` in a row `R`, with the crystalline conditions above ℓ」。(iii) では主成分は格子で、`R` は「row」。
- どう直せそうか：数学の定義（「ラベル `c` を持ち、水準が空で、跳びが …」＝ `IsRepOfType … ∅ R ∧ IsMainSummandWeights`）を主成分の定義にする。Selmer 側の定理 `eventually_exists_selmerDatum` は、要る帰結（三つの述語「`p₀p₁` の上の惰性」「像が大きい」「スカラーで働く元」）を仮定として受け取る形にし、上界 `card n · v_ℓ(chosenGroupOrder)` は引数にする。「row」と「main summand」はどちらか一つに。
- 確かさ：コードを読んで確かめた（`isMainSummandLike` の証明は 61 行のうち、フィールドを埋めている末尾だけ見た）。

### 2. `twistError = (4f + 3)·r·v + 2^{−ℓ}` の出どころは読み取れるが、主張からは見えない
- 型：F1
- 場所：GaloisRepresentations/SelmerHypotheses.lean:312、Selmer/MainSummands.lean:161, 199, 228, 245, 302、Selmer/TwistingTheorem.lean:248, 309、Selmer/LValueSystems.lean:316, 401、GaloisRepresentations/AttachedRepresentations.lean:227, 252
- 何が起きているか（`v = v_ℓ(D.chosenGroupOrder)`、`n` は階数）：
  - `globalTerm ≤ n·v`（MainSummands.lean:161）。円分指標が `p_l^n` の元 `g` がスカラーで働くので、`congruenceTerm_le`（SelmerData.lean:686）から `n·v(α − cyc(g^c) α')`、それが `v(p_l^{…} − 1)` で抑えられる。
  - 各 `localTerm ≤ n·v`（:199）。`p₀p₁` の上の素点は高々 `4f` 個（`card_le_of_subset_placesAboveM`、`#T ≤ 4 * D.f`）。よって `placesTerm ≤ 4f·n·v`。
  - `firstPrimeTerm ≤ 2·n·v`（:228）。`g = γ, γ^{-c}` の二つ。
  - 合わせて `placeTerms + firstPrimeTerms ≤ (4f + 2)·n·v`（:245）、`β_T ≤ (4f + 3)·n·v`（:302）。
  - `chosenGroupOrder`（`GL(r·t)` の位数の積）は「`1 ≤ d ≤ r·t` のすべての `p_i^d − 1` で割り切れる数」として使われている（AttachedRepresentations.lean:227）。
  - L 値の側：`β ≤ v(1(Θ_∅)) + 4·v(N w − 1)`。`4` は「符号 2 通り × オイラー指数の個数（`z = 1` で `{0, 1}` の 2 個、ほかは 1 個）」（LValueSystems.lean:316）。`4·v(p_i − 1) + 2^{−ℓ} ≤ twistError` で吸収する（TwistingTheorem.lean:248）。
  - `2^{−ℓ}` は一般定理の `ε`。ねじれの水準は `M = c + 2`（`c = (4f + 3)·r·v`、`β + 1 < M` のため。TwistingTheorem.lean:309）。
- 前回 #2 は「三つの役を兼ねている」ことを指摘した。今回分かったのは、三つとも**一般定理の `β + ε` の形**（`β_T + ε`、`β_Y + ε`、`ε`）で出てきて、それを最大の `(4f+3) r v + ε` 一つに丸めている、ということ。
- どう直せそうか：`selmerDefectBound D ℓ := (4f + 3)·r·v`（内訳は `1 + 4f + 2` と分かる形）、`lValueDefectBound := 4·v(p − 1)`、`ε` を別の名前にし、ひねりの定理の結論を「Selmer `≤ selmerDefectBound + ε`、L 値 `≤ lValueDefectBound + ε`、分岐 `≤ ε`」の形で述べる。丸めるのは出口で。
- 確かさ：コードを読んで確かめた（各補題の主張と docstring。`four_mul_…_le_twistError` の証明は見ていない）。

### 3. 定理の名前が `…_spec` になり、何を言う定理かが名前から消えている
- 型：F7、F6
- 場所と、その定理が実際に言っていること：
  - `IsRepOfType.levelInertiaExponent_spec`（RowsAndColumnsFromLabels.lean:317）＝「型を持つ表現の、`p₀p₁` の上での分岐」（docstring の一文目は「Ramification of a representation of a type above `M`」）。
  - `levelInertiaGenerator_spec`（:282）＝「水準の素数の上の惰性の固有値」。
  - `IsLiftSetting.commonRootExponent_spec`、`…_primitive_spec`（:504, :406）＝「スケールした型の多項式の根は、位数の大きい共通の冪を持つ」。
  - `selmerAtPointMinors_spec`（OneSystem.lean:496）＝「`len Sel(x)` は小行列式の値の付値の最小」。`selmerAtPointMatrix_spec`（:460）、`selmerRelationMatrix_spec`（:331）＝「Selmer 加群は一つの行列の核と同型」。
  - `mainSummandRep_spec`（RowsFromEigensystems.lean:400）＝「型を持つ表現から主成分ができる」。
  - `baseLevelOfLabels_spec`（BaseLevelOfLabel.lean:623）＝三つの性質 (a)(b)(c)。
  - `criticalTwistMeasure_spec`（ClassSums.lean:393）＝「L 値を補間する整な測度がある」。`detPeriodScale_spec`（:240）。
  - `totalTiedLengthBound_spec`（Descent.lean:682）、`selmerAnnihilatingExponent_spec`（:217、docstring は「Passage to the exponent」）、`conjugateDualSelmerMap_spec`（Mirror.lean:629）、`pointTwistRepresentation_spec`（Untied.lean:275）、`sparseRadiusExponent_spec`（RootsOfUnity.lean:220）、`eulerPairPolynomial_spec`・`eulerPolynomial_spec`（StickelbergerLine.lean:187, 219）、`rationalRadius_spec`（GeneralTheorem.lean:166）、`twistInertiaElement_spec`（:238）、`smallTwistExponent_spec`（:58）、`localDiscreteLog_spec`・`ideleClassCharOfLocal_spec`（AuxiliaryPrimes.lean:153, 246）、`offPrimeChosenPlace_spec`（AttachedRepresentations.lean:281）、`liftSettingExponent_spec`・`liftSettingPrimeIndex_spec`（SelmerHypotheses.lean:612, 650）、`inertiaSpectrumDegree_spec`（RowsAndColumnsFromLabels.lean:150）、`quotSpanMul_spec`（Descent.lean:161）。
- 何が起きているか：存在定理を「定義 ＋ `_spec`」に置き換えた結果、定理の名前が「その定義の仕様」になった。`_spec` の docstring の多くは「Specification of the expression from `exists_…`」で、もう無い定理の名前を指す。定義の側の docstring には、元の存在定理の主張が残っている（たとえば `baseLevelOfLabels`（:593）は `def` なのに「Then there are jumps `J` and base data `B` of that weight with three properties.」）。
- 三つに分かれる：
  - 作ったものに意味があり、名前を付ける価値があるもの：`localDiscreteLog`、`ideleClassCharOfLocal`、`conjugateDualSelmerMap`、`eulerPolynomial`、`lineEulerPolynomial`、`baseLevelOfLabels`、`mainSummandRep`、`criticalTwistMeasure`、`selmerAtPointMatrix`、`rationalRadius`。これらは定理の名前だけ直せばよい。
  - 「最小の添字（無ければ 0 や 1）」で、最小性に意味がないもの：`liftSettingExponent`（`else 0`）、`liftSettingPrimeIndex`（`else 1`、順序は `D.cyclotomicPlaceOrder`）、`inertiaSpectrumDegree`（`else 0`）、`sparseRadiusExponent`（`.min.untopD 0`）、`smallTwistExponent`（`(orderOf ψ).factorization ℓ`）。前回 #5 に挙げたもの。
  - 最小性に意味があるもの：`selmerAnnihilatingExponent`（`Nat.find`。Selmer 加群の指数）。これは「指数」と名付ければ数学の定義。
- どう直せそうか：定理の名前を主張の内容に戻す（`IsRepOfType.ramification_above_M` など）。二番目の組は `∃` に戻すか、添字を引数にする。定義の docstring は「何であるか」を書き、主張は定理の側へ。
- 確かさ：コードを読んで確かめた。

### 4. `IsTiedPrimes` は 8 つの引数を持ち、使う側の多くは一部しか使わない
- 型：F4、F3、F6
- 場所：Selmer/AuxiliaryPrimes.lean:495–521、使う側は Selmer の 6 ファイル（`IsTiedPrimes ℓ S₀ V W N P₀ J x` の形の仮定が 44 か所）
- 何が起きているか：
  - 引数：`ℓ`、`S₀`（避ける素点）、`U`（フロベニウスへの条件、`ι → Gal → Prop`）、`W`（`g₀` の近傍）、`N`、`P₀`、`J`、`x : FinPlace E → AuxPrimeData E (ℓ^N) × (ι → O)`。
  - フィールド 8 つは全部条件：`auxiliary`、`first_mem`、`isAuxPrimeDataAt`、`char_frob_eq_ite`、`first_frob_mem`、`first_slope`、`notMem_placesDividing`、`frob_of_slope_ne_zero`。
  - 選ぶもの：`P₀`、`J`、各素点のデータと傾き。外から与えるもの：`S₀`、`U`、`W`、`N`。
  - `x` は**全素点の上の関数**で、`J` の外の値は使われない。データと傾きの対になっていて、`(x v).1.frob`、`(x v).2 i` と射影で読む。足すときは `Function.update x P (l, Pi.single i t)`（SelmerData.lean:372）。
  - `U` は一般の述語だが、実際に入るのは `fun i g ↦ reduceModPow ℓ M (T i).ρ g = 1` だけ（Descent.lean:734、Line.lean:583）。そのため Count・Mirror・Descent の定義と補題が `hV : ∀ g, V i g ↔ reduceModPow ℓ M T.ρ g = 1` を別に持ち回る（三つのファイルで 26 か所。grep）。Untied・Line では同じものが `V i g → …`（片向き）で、名前は `h_triv_of_V`、`hV`。
  - `W` は `first_frob_mem` にしか出ない。docstring 自身が「whose Frobenius element lies in the set `W`, otherwise unused」（Line.lean:563）と書く。
  - 一部しか使わないことを docstring が断っている補題：OneSystem.lean:117「`S₀`, `V`, `W` and the slopes play no part」、:128、Untied.lean:333「This is the part of `hp` that is used; its conditions on the first prime `P₀`, the set `W`, the properties `V` and the slopes play no role」。
  - `notMem_placesDividing` は docstring によれば「so that the Greenberg–Wiles count can choose its extra primes away from the first prime」で、証明の都合の条件。
  - 引数の名前がファイルごとに違う：述語は `U`（AuxiliaryPrimes、StickelbergerLine）と `V`（ほか）、データは `x`（SelmerData、Count、Mirror、Descent、StickelbergerLine）と `d`（OneSystem、Untied、Line）。
- どう直せそうか：三層に分ける。(i) 補助素点の族（`J` とそのデータ。`J → AuxPrimeData`）、(ii) 指標の値の表（`char_frob_eq_ite` と最初の素点）、(iii) 傾きと `T` への条件（`U` は `T` から決まるものとして消す）。傾きは別の関数 `J → ι → O` に。
- 確かさ：コードを読んで確かめた（回数は grep）。

### 5. `IsSmallTwist`（一般定理の結論）に、使われない節と、証明用に足した引数がある
- 型：F4、F7
- 場所：Selmer/GeneralTheorem.lean:74–98、:53（`smallTwistExponent`）、:439
- 何が起きているか：
  - 引数：`T`、`Y`、`ε`、`Q`、`ψ`、`ramificationElement : Q → Gal(Ω/E)`。フィールド 6：`isFromU1`、`pow_spec`、`ramification_spec`、`length_le`、`ellVal_value_le`、`sum_le_of_isTameGenerator`。
  - `pow_spec : ψ ^ ℓ ^ smallTwistExponent ψ = 1`（「位数が ℓ 冪」）は、New 全体で定義（:82）と構成（:345）にしか現れない。**証明して使っていない**（grep で確認）。
  - `ramification_spec (v : Q) : ramificationElement v ∈ inertiaAbove {v} ∧ ψ (ramificationElement v) ≠ 1`。「`Q` の各素点で分岐する」という存在を、引数 `ramificationElement` に移してある。そのため一般定理の結論は `∃ Q ψ, ∃ g : Q → Gal(Ω/E), IsAuxiliary S₀ Q ∧ ∀ j ∈ Icc 1 m, IsSmallTwist T Y ε Q (ψ ^ j) g` と、意味のない `g` が `∃` に並ぶ。使うのは TwistingTheorem.lean:435 の一か所（`τ^j` の馴分岐部分が非自明と言うため）。
  - `sum_le_of_isTameGenerator` は「どんな素点 `A w`、どんな生成元 `γ w` でも」の形。使う側（`IsAuxTwist`）は「ある生成元で、`Q` の上だけ」。前回 #9。
  - 一般定理の仮定 `IsTorsionLevel T M` の `M` は、結論に現れない証明用の量。
- どう直せそうか：`pow_spec` は外すか `∃ N, ψ ^ ℓ ^ N = 1` に。分岐は `∀ v ∈ Q, ∃ g ∈ inertiaAbove {v}, ψ g ≠ 1`（または「`ψ` は `v` で分岐する」という述語）に。`IsTorsionLevel` は「剰余体が `β` に対して十分大きい」という `M` を含まない形に（`∃ M` を中に入れる）。
- 確かさ：コードを読んで確かめた。

### 6. 主成分の跳びの式が名無しで、三通りの書き方がある
- 型：F5、F1
- 場所：GaloisRepresentations/RowsFromEigensystems.lean:79–81, 97–99, 129–131, 154–157, 458–460（`t/2 − ε(λ_q + w_j)`）、:207–208（主対：`z − 1 − ε c`）、:276, :406–408（ずらし `u − ((r − t)/2 − ε·O.weight)`）、GaloisRepresentations/BaseLevelOfLabel.lean:311–313, 343–346
- 何が起きているか：
  - 主成分の跳び `D.t / 2 - cmSign σ * (D.targetParameter (InfinitePlace.mk σ) q + D.liftWeight j (InfinitePlace.mk σ))` が、仮定 `hu : u = …` や主張の中に 5 回、そのまま書かれている。名前はない。
  - 同じ数が、BaseLevelOfLabel.lean:343 では `((O.rankDiff : ℤ) - 1 - cmSign σ * (l … c - 2 * O.weight …)) / 2`（`l = 2λ`）、docstring では `(t − 1)/2 ∓ (λ_c + κ')`。
  - 前者は `D.t / 2`（整数の切り捨て。`t` は奇数なので `(t − 1)/2` に等しい）、後者は「the division in the statement is exact」と断った割り算。同じ量だと分かるには、`t` が奇数であること（`IsLiftSetting.odd`）と `O.weight = −liftWeight` を自分で補う必要がある。
  - 跳びをずらす量 `(card r − rankDiff)/2 − cmSign σ * O.weight v` も 3 回、そのまま出る。これは `mainSummandRep` のひねり（`O.hasWeight.inv.toAlgebraic 0 ((card r − rankDiff)/2)`）の無限型だが、そうは書かれていない。
  - `n` 次元の側には `normalisedJumps`（BaseLevelOfLabel.lean:259）という名前がある。主成分の側にはない。
- どう直せそうか：`D.mainSummandJumps j σ : Multiset ℤ`（階数 `r`）と、主対用の `p.mainSummandJump σ` を定義し、「`normalisedJumps = range t + mainSummandJumps`」を一つの定理にする。
- 確かさ：コードを読んで確かめた（二つの式が等しいことは、主張を見比べての判断。`t = 5r`、`r` 奇数は docstring による）。

### 7. `SelmerDatum`：20 フィールドの内訳。`S₀` と `g₀` は一つのフィールドにしか効かない
- 型：F4
- 場所：Selmer/SelmerData.lean:109–155
- 内訳（前回 #21 に足す）：
  - 選ぶもの 5：`ρ`、`places`、`Z`、`γ`、`ζ`。
  - 決まるもの：`ζ` は `ρ` と `γ` から決まる（`ρ γ = ζ • 1`、`n` は空でない）。
  - 条件 13：`nonempty`、`isLocallyConstant`、`subset`、`placesDividing_subset`、`unramified`、`finite_Z`、`apply_mul_of_mem_Z`、`coboundary_mem_Z`、`span_range_eq_top`、`sum_finrank_Z_le`、`γ_mem_inertiaAbove`、`ρ_eq_smul_one`、`isUnit_sq_sub_one`。
  - 派生する量の有限性 2：`congruenceTerm_ne_top`、`localTerms_ne_top`。応用では上界（`normLength … ≤ card n · v`）から `ne_top_of_normLength_le` で出している（MainSummands.lean:50）。つまり「上界がある」ことを先に示し、それを「有限」に弱めて構造体に入れ、後でまた上界を言い直している。
  - 引数 `S₀` は `subset : places ⊆ S₀` だけ、`g₀` は `localTerms_ne_top` と `β` だけに出る。
  - `ρ_eq_smul_one (b : Bool) : ρ (idOrConjInv b γ) = ζ • 1` は「`γ` も `γ^{-c}` も同じ `ζ` で働く」。応用では `cyc(γ) = 1` と共役自己双対から出る（MainSummands.lean:79）。
  - `sum_finrank_Z_le` の docstring は「`∑ (rk Z_w − r') ≤ f r'`」、フィールドは `∑ finrank (Z w) ≤ (#{w ∣ ℓ} + f) * card n`。同値だが形が違う。
- どう直せそうか：`SelmerDatum`（`ρ`、`places`、`Z`、`γ` と条件）から `S₀`、`g₀` を外す。`β` は `T.β g₀`。有限性は「`β ≤ b`」を仮定に取る定理の形にするか、`β` を持つ別の述語に。
- 確かさ：コードを読んで確かめた。`g₀` を外しても証明が通るかは未確認。

### 8. `TwistPolynomials`：17 フィールドのうち、点は証明用、系の多項式は決まる量
- 型：F4
- 場所：Selmer/Line.lean:507–559、:578、:653
- 内訳：
  - データ 7：`auxPrimes`、`primeChar`、`inertiaElement`、`datumPoly`、`systemPoly`、`datumPoint`、`systemPoint`。
  - 条件 10：`auxiliary`、`two_mul_card_le`、`isFromU1_primeChar`、`inertiaElement_spec`、`le_ellVal_datumPoint`、`le_ellVal_systemPoint`、`ellVal_datumPoly_le`、`ellVal_systemPoly_le`、`groupRingEval_eq_eval`、`length_le`。
  - `systemPoly k` は決まる量。`groupRingEval_eq_eval` は「`ℓ^N` 乗根の点で `ψ(Θ_Q)` に等しい」としか言わないが、作るときは `groupRingEval (universalChar primeChar) ((Y k).element Q)`（StickelbergerLine.lean:535 の式）である。
  - `datumPoint`、`systemPoint` は「付値 `≥ r` の点で `v(P) ≤ β + s₀ r`」という**存在**の証人で、後の 1 の冪根の補題の入力にしかならない。
  - `inertiaElement` と `inertiaElement_spec` は `∃` を外したもの（docstring：「Rewritten from `exists_eq_ofAdd_one`」）。
  - `Type` に値を取る構造体で、使う側は `Nonempty (TwistPolynomials T Y s₀ r N)` だけ。
  - 引数 `s₀`、`r` は「`2·#Q ≤ s₀`」「点の付値 `≥ r`」「`β + s₀ r`」に出る。`twist` の docstring（GeneralTheorem.lean:186）は「The parameters `s₀` and `r` play no part in the definition」と断る。
- どう直せそうか：`AuxCharacters`（`Q` と `λ_𝔮`、条件 3 つ）をデータの構造体にし、多項式は「`Q` と `λ` から決まる系の多項式」（定義）と「データの多項式がある」（`BoundsSelmer` を使った存在）に分ける。点は `∃` に戻す。
- 確かさ：コードを読んで確かめた（`systemPoly` の中身は `nonempty_twistPolynomials_of_isTiedPrimes` の証明を見ていないので、`exists_point_ellVal_universalChar_le` の主張からの推測）。

### 9. `tiedSetting` と `dualSelmer` は証明を引数に取り、鏡の補題は 6 つの暗黙の引数を持ち回る
- 型：F7、F2
- 場所：Selmer/Count.lean:209（`tiedSetting`）、:279（`dualSelmer`）、:366, :530、Selmer/Mirror.lean:285–719
- 何が起きているか：
  - `dualSelmer (hp : IsTiedPrimes …) (hV : …) (hN : M < N) (ha : a ∣ ℓ ^ M) (A : ∀ v, {A // IsPlaceOver A v}) (R : Finset (FinPlace E))`。双対 Selmer 群が、四つの証明と、素点の選び `A` と、有限集合 `R` に依存する形で定義されている。
  - Mirror.lean の 10 の補題は、どれも `{hp} {hV} {hN} {ha} {A} {R} {y} (hy : y ∈ T.dualSelmer hp hV hN ha A R)` で始まる。
  - `A` と `R` は `exists_length_tiedSelmer_le : ∃ A R, len Sel(J) ≤ len (dualSelmer … A R) + placesTerm`（Count.lean:530）で出てくる。`R` は Greenberg–Wiles が選ぶ「余分な素点」、`A` は「長さが抑えられる素点の選び」（:482）。どちらも名無し。
  - `Sel^*` の定義は「`R \ {P₀, P̄₀}` の外の関係式の加群」（`RelationSetting.relations`）。docstring は「the dual of the tied Selmer group, given as the module of relations」。双対コサイクルではなく関係式で与えるのは証明の都合（Count.lean:34「in place of dual cocycles」）。
  - 同じ仮定「すべての新しい補助素点で `z ∈ frobInTameImage`」が 3 行の式のまま 7 回くり返される（Mirror.lean:410, 478, 560, 597, 634, 716、Descent.lean:501, 528）。名前がない。
- どう直せそうか：`TiedSetup`（`T`、`J`、`x`、`M < N`、`a ∣ ℓ^M`）を一つの構造体にして、`dualSelmer` はその上の定義にする。「もう降下できない」（`∀ P l, IsNewAuxiliaryPrime … → Sel(J) ≤ frobInTameImage`）に `IsDescentStable` のような名前を付ける。
- 確かさ：コードを読んで確かめた。

### 10. 具体的な数：`2·rank·e + 1`、`s₀`、`β + 1`、`4`、`4·rank + 2` など（出どころつき）
- 型：F1
- 場所と出どころ：
  - **`2 * card n * e + 1 < #(剰余体)`**（Descent.lean:579, 632, 730、Line.lean:501）。`tilting`（Descent.lean:71）が避ける剰余類は高々 `card m` 個、`m = Bool × n` なので `2·card n`（:466 `#bad ≤ 2 * Fintype.card n`）。水準 `ϖ^k`、`1 ≤ k ≤ e` の `e` 通りで `2·card n·e`。`+ 1` は単元を選ぶため（`exists_unit_residue_notMem`、:257 の `#bad + 1 < card`）。同じ式が 4 か所。
  - **`s₀`**：`2 * c * #J ≤ s₀`（Line.lean:592）。`c` は階数と `exponents` の長さの上界。`2·rank·#I ≤ s₀`（`gaussVal_tiePolynomial_le`、:202：`P¹` は `2·#I` 個の因子、各次数 `rank`）と、`2·#exponents·#J ≤ s₀`（StickelbergerLine.lean:531）と、`2·#Q ≤ s₀`（`Q ∪ Q̄` の分岐の和 `≤ s₀ r`、GeneralTheorem.lean:310）の三つを一つで兼ねる。`s₀ r < 1`。
  - **`β + 1 < M`**（`IsTorsionLevel.β_lt`、Line.lean:497。`hM' : Y.β + 1 < M'`、:590。`length_le` の仮定 `< β + 1`、:556）。`ε < 1` で `β + ε < β + 1 < M` とし、「長さが `v(ℓ^M)` 未満なら mod `ℓ^M` の群と `Frac/O` の群が同じ」（`length_selmerModule_divisibleQuot_le`、:90）を使うため。`M = c + 2`（TwistingTheorem.lean:321）はここから。
  - **Stickelberger の `β`**：`exponents.length * (2 * ellVal (ϑ g₀ − 1))`（StickelbergerSystems.lean:262）。オイラー因子一つが `(1 − aq^{−e})(1 − a^{−1}q^{−e})` で、各因子の付値が `v(ϑ(g₀) − 1)`（StickelbergerLine.lean:132, 152）。
  - **`4 * ellVal (w.q − 1)`**（LValueSystems.lean:320, 407）。候補 2 に書いた。
  - **`IsTwistMeasure {p.z} 0` と `{0, 1} 1`**、`if p.z = 1 then 2 else 1`（ClassSums.lean:146, 330, 396、LValueSystems.lean:325）。`I` はオイラー指数の集合、`m + 1` は比の冪。`z = 1` だけ周期の二乗を使うので、比が二乗で出る。
  - **`D.twistModulus ϑ 2`、`Fin 2`、`upsilonU1 ^ 1`、`p.negWeight τ − 1`**（ClassSums.lean:173–180 ほか）。`z = 1` の場合の U(2) の周期の引数。同じ 4 行の式（`detPeriod (Fin 2) (… * upsilonU1 ^ 1) (fun τ ↦ p.negWeight τ − 1) (D.twistModulus ϑ 2) (p.tamePart * ϑ.tamePart)`）が、`detPeriod (Fin 2)` で数えて 9 回書かれている（grep。:173, :177, :210, :214, :244, :316 など）。名前は `detPeriodMeasure` の中にしかない。
  - **`4 * card n + 2`**（SelmerHypotheses.lean:488、RowsAndColumnsFromLabels.lean:115）。出どころは FirstOrder/HeckeStrings.lean:269 の仮定（範囲外）。Selmer 側（MainSummands.lean:270）が使うのは `ζ² − 1` が単元であることだけ。
  - **`q ^ rank.factorial − 1`**（`levelInertiaExponent`、SelmerHypotheses.lean:451）、**`(card r).factorial`**（`IsRepOfType.labelled`、:722、`IsInertiaSpectrum.pow_factorial_eq_one`）。次数 `≤ rank` の拡大をすべて含む水準、という意味だと思われる。
  - **`card n ≤ 2 * D.n D.m`**（`IsLiftSetting.card_le`、SelmerHypotheses.lean:757）、**`IsMainSummandWeights D 1 (2 * p.z − 1)`**（RowsFromEigensystems.lean:207。U(1) から U(2z) への持ち上げで列の長さが `2z − 1`）。
  - **RootsOfUnity の `δ < 1`、`#σ·δ ≤ 1`、`β + 1`、`h + 1`**（RootsOfUnity.lean:248, 327, 455–456）。`h + 1` は「`α` に近い `ζ − 1` は少ない」（`∑ min(v(ζ − 1 − α), 1) ≤ h + 1`）から。
  - **`rationalRadius s ε = 1 / (⌈s/ε⌉₊ + 1)`**（GeneralTheorem.lean:163）。`s·r ≤ ε` となる有理数。
  - **`(1/2)^ℓ`**（`twistError`）。`ε` の値。足して有限にするための選び（出口で `isNegligible_twistError`）。
  - **`CMFieldWithRoot5040`**（TwistingTheorem.lean:70 ほか）。5040 = 7!。範囲外の定義。
- 「仮定の誤差がこれなら結論の誤差はこれ」の形に直せそうな所：`exists_boundsSelmer_ellVal_eval_le`（`β_T + s₀ r`）、`exists_point_ellVal_universalChar_le`（`β + s₀ ρ`）、`exists_rootsOfUnity_ellVal_eval_le_add`（`+ ε`）、`isSmallTwist_twist`（`s₀ r ≤ ε`）はすでにその形。そうなっていないのは、`MainSummands` の三つの上界（`card n * padicValNat ℓ D.chosenGroupOrder` が直に入る）と `IsMainSummandLike.inertia_above_M_spec`。
- どう直せそうか：`2 * card n * e + 1` に `slopeRoom n e` のような名前を付けて 4 か所をそろえる。`s₀` の三つの役を別の仮定にする。`detPeriod …` の式を `p.detPeriodAt ϑ` として定義する。
- 確かさ：コードを読んで確かめた（`factorial` の意味と `5040` は推測）。

### 11. 同じ語・同じ文字が別の意味で使われている
- 型：F6
- 場所と内容：
  - **`β`**：`SelmerDatum.β : ℕ∞`（正規化前の長さ、SelmerData.lean:181）、`StickelbergerSystem.β : ℝ≥0∞`（付値、StickelbergerSystems.lean:260）、RootsOfUnity の `β : ℝ≥0`（和の上界、:454）、`β : ι → ℝ≥0∞`（GeneralTheorem.lean:372）。前回 #21。
  - **`γ`**：`T.γ = γ_*`（スカラーで働く元）、`γ_v`（補助素点の馴分岐生成元）、`γ₀ = (x P₀).1.tameGenerator`（Mirror.lean:132）、`g₀`（引数）。`γ₀` と `g₀` は別物で、`φ_{P₀} ≈ g₀`（`γ₀` ではない）。
  - **`ζ`**：`T.ζ`（スカラー）、`ζ_𝔮`（1 の冪根）、`IsTwistedLattice` の `ζ`。
  - **`ϑ`**：Selmer では Stickelberger の系の指標 `twistChar`、GaloisRepresentations では馴分岐ひねり `ϑ : D.Twist`。LValueSystems.lean:11 は「In this file `ϑ` is the character of the system, `τ` a tame character and `ξ` a twist」と断るが、TwistingTheorem では `τ : D.MFoldTwist`、`ξ = τ.powTwist j`、出口では `ϑ = τ.powTwist j`。
  - **`R`**：ガロア表現（`GalRep`）、素点の有限集合（`tiedSelmer R J …`、Greenberg–Wiles の `R`）、多項式（StickelbergerLine.lean:274 の `R`）、環（`universalChar (R := R)`）、`pointTwistRepresentation_spec` の `let R`。
  - **`T`**：Selmer データ、素点の集合（`IsAuxPrimeDataAt T P l`）、表現（`∃ T : GalRep …`、RowsFromEigensystems.lean:497）、忠実な指標（`let T := faithfulChar …`、SelmerHypotheses.lean:215）。
  - **`O`**：Selmer では係数環、GaloisRepresentations では降下の組 `O : DescentPair`（係数環は `𝒪` や `O : CoeffRing ℓ` が同じファイルに混ざる。SelmerHypotheses.lean:318 と :560）。
  - **`J`**：結ばれた素点の集合、ホッジ・テイトの跳び。`Q`：補助素点の集合（Line 以降。それまでは `J`）、ヘッケ多項式の系（AttachedRepresentations.lean:390）、`GL` の行列（SelmerHypotheses.lean:523）。`S`：素点の集合、表現（`IsMainSummand` の中の `{S : GalRep ℓ D.E n}`、:711）。`τ`：ひねり、跳び（`∃ τ : (D.E →+* ℂ) → Multiset ℤ`、:708）、単射（RowsAndColumnsFromLabels.lean:534）。
  - **半径**：`r`（Line、GeneralTheorem）と `ρ`（StickelbergerLine、RootsOfUnity）。`ρ` は表現でもある。
  - **`t` と `k`**：共役自己双対のひねりの引数が `IsConjSelfDual t R` では `t`、`IsRepOfType O k J c S R` では `k`。`IsInertiaSpectrum` の `t` は `(X − 1)` の冪。`HasProductLabel … t` の `t : Fin s → ℕ` はブロックの大きさ。
  - **「twist」**：馴分岐指標 `ϑ : D.Twist`、`TwistPolynomials.twist`（ガロア指標 `ψ`）、`twistRep`・`pointTwist`（表現のひねり）、降下の組の「twist places」、`twistChar`、`twistError`。
  - **「system」**：Stickelberger の系、「one system of equations」（OneSystem.lean）、ヘッケの固有値系（eigensystem）。
  - **「level」**：ねじれの水準 `ℓ^M`（`IsTorsionLevel`）、表現の水準 `S`（`IsConjSelfDualOfLevel`）、水準群、`levelPrime`、Descent.lean の「Levels」節（`ϖ^k`）。
  - **「line」**：データの直線は `X_{P₀} = Y, X_v = s_v Y`（`lineDirection`）、系の直線は「`P₀` の変数以外は 0」（`lineChar`、`Pi.single`）。別の直線。`lineDirection` は `P₀` で 1 を返すが、`IsTiedPrimes.first_slope` は「`P₀` の傾きは 0」。結びの傾きと直線の方向で、`P₀` の扱いが違う。
  - **「first prime」**：`firstPrimeTerms`（SelmerData.lean:99）は `g₀` で定義され、`P₀` は出てこない。`φ_{P₀} ≡ g₀ mod ℓ^M` を通して初めて「最初の素点の項」になる（Untied.lean:563）。
  - **「chosen」**：`D.IsChosen`（`piM` を割る素点）と、「the chosen generator of tame inertia」（選択公理で選んだ生成元）と、`galoisLift`「a chosen element」。
  - **「auxiliary」**：`IsAuxiliary`（集合）、`AuxPrimeData`、`IsAuxPrimeDataAt`、`IsNewAuxiliaryPrime`、`IsAuxTwist`、`tameCharOfAuxiliary`。
  - **「label」と「type polynomial」**：同じ `c i`。BaseLevelOfLabel・SelmerHypotheses は label、RowsAndColumnsFromLabels は type polynomial、定義名は `scaledTypePoly`、`IsLabel`、`typeProjection`、`tupleIdem`。
  - **Hecke の固有値系の持ち方**：`z : FinPlace D.E → ℕ → ℂ`（`IsMainSummand`）、`p : FinPlace D.E × ℕ → ℂ`（`exists_isMainSummand_descentPair`、`fun w i ↦ p (w, i)` で変換）、`b`（RowsFromEigensystems）、`H : FinPlace → ℂ[X]`（ヘッケ多項式）。`p` は別の所では `CriticalPair`。
  - **`s` のつく名前**：`localTerm`（一つの素点）、`placeTerms`（和、`ρ` の関数）、`placesTerm`（`T` の abbrev）、`localTerms`（`placesTerm + firstPrimeTerm`）、`firstPrimeTerms`・`firstPrimeTerm`、`congruenceTerm`・`globalTerm`。
- どう直せそうか：文字は少なくとも `β`（`selmerDefect`／`stickelbergerDefect`）、`ϑ`、`O`（降下の組は `V` か `Π` に）、`t`／`k` をそろえる。「line」は二つに名前を分ける。`firstPrimeTerms` は `detTerm g₀` のように中身の名前に。
- 確かさ：コードを読んで確かめた。

### 12. 同じ対象の別名・書き方の重複
- 型：F5
- 場所と内容：
  - `congruenceTerm ℓ T.ρ` と `T.globalTerm`、`placeTerms` と `T.placesTerm`、`firstPrimeTerms` と `T.firstPrimeTerm`（SelmerData.lean:169–178 の abbrev）。応用側（MainSummands）は前者、降下側は後者を使う。
  - 指標 `∏ ζ_j^{λ_j}`：`pointChar h ζ hζ`（AuxiliaryPrimes.lean:477）、`X.twist hζ`（GeneralTheorem.lean:188、abbrev）、一変数では `(AddChar.zmodChar (ℓ^N) hζ).toMonoidHom.comp h`（StickelbergerLine.lean:343, 396）。
  - 「直線への制限」：`restrictToLine a P`（Line.lean:184）、`freeCoordinate x j P`（RootsOfUnity.lean:380）、`MvPolynomial.eval (Pi.single j y)` と `lineChar`（StickelbergerLine.lean:304, 315）。
  - `S ∪ J ∪ J̄`：`unionWithConj S J`（Finset、AuxiliaryPrimes.lean:470）、`Set.conjClosure`、`Q ∪ Q.image star`（GeneralTheorem.lean:98）。一つの定義 `selmerCocycles` の中で `placesDividing D.E ℓ ∪ placesAboveM D ∪ .conjClosure Q`、`twistedSelmer` では `unionWithConj T.places Q`。
  - 「ℓ と素」：`v ∉ placesDividing E ℓ`、`↑ℓ ∉ v.asIdeal`、`(ℓ : 𝓞 D.E) ∉ w.asIdeal`、`A.valuation ℓ = 1`、`S₀ \ placesDividing E ℓ`。
  - 「`Q` の指標」：StickelbergerSystems.lean:12 は「A character for `Q` is a Galois character with `IsFromU1 (placesDividing E ℓ) Q`」と言葉で定義するが、Lean の名前はなく、`IsFromU1 (placesDividing … ℓ) …` が二つのフォルダで 15 回そのまま書かれる（grep）。
  - 降下の組の水準：`levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)) O.levelChar` が BaseLevelOfLabel.lean に 11 回（grep。:80, :128, :151, :409, :439, :495, :525, :602 など）。名前がない。`translationAtPlaces O`（:507）は定義される前に 2 回（:150, :598）展開形で書かれている。`(stdSpace D.E n).forms (O.columnCount, O.detExp)` も 10 回以上。
  - 同じ主張の四段：`isRepOfType_of_hasProductLabel`（AttachedRepresentations.lean:682）→ `isRepOfType_normalisedRep`（BaseLevelOfLabel.lean:273）→ `IsFormOfType.isRepOfType_normalisedRep`（:544）→ `baseLevelOfLabels_spec` の (c)（:634–640）。結論の `IsRepOfType O O.rankDiff (normalisedJumps O) (fun i ↦ scaledTypePoly O c i * (X − 1) ^ O.rankDiff) …` が 3 回そのまま。
  - `IsMainSummandLike.eventually_span_eq_top_and_exists_eq_smul_one`（SelmerHypotheses.lean:495）は二つのフィールドの連言。`eventually_span_eq_top_and_exists_scalar_of_tame_pair`（RowsAndColumnsFromLabels.lean:571）と結論が同じ。
  - Selmer 群の族（前回 #8）。今回分かったこと：`twistedSelmer`（Line.lean:118）は一つの補題の証明の中でしか使われず、そこで `rw [twistedSelmer]` とすぐ展開される（:367–371）。`tiedSelmer R J x i a` は二つの集合を取り、`(J, J)`、`(insert P J, J)`、`(J, J.erase P₀)` の三通りで使う。docstring はそれぞれ `Sel(J)`、`Sel^𝔮(J)` と呼ぶ。
  - 二つの存在定理が同じ系を別々に `∃` する：`exists_stickelbergerSystem_β_le_and_norm_eq` と `exists_stickelbergerSystem_ellVal_ratio_le`（LValueSystems.lean:316, 401）。後者は前者の 5 行の系。`criticalTwistMeasure` が明示的になったので、系も `p.stickelbergerSystem δ` として定義できそう。
- どう直せそうか：それぞれ一つの名前に。特に `O.levelSpaceOf π`、`O.forms`、`IsCharFor Q ψ`（`Q` の指標）。
- 確かさ：コードを読んで確かめた（回数は目で数えたもので、おおよそ）。

### 13. 真偽値・`Fin 2`・符号・`if` で場合を選んでいる所
- 型：F3
- 場所と内容：
  - `idOrConjInv b g`（`g` と `g^{-c}`）：この二つのフォルダで 98 回。`tieRelations` は `J × Bool`、`evalConjPair` は `Bool × n → B`、`tiePolynomial` は `∏ p : I × Bool`。引数の名前は `b`（多数）と `side`（Count.lean:118, 166）。前回 #14。
  - `lineDirection`（Untied.lean:172）：`if ↑v = P₀ then 1 else (d v).2 i`。
  - `char_frob_eq_ite`（AuxiliaryPrimes.lean:509、SelmerData.lean:344）：`if w = P₀ then Multiplicative.ofAdd 1 else 1`。
  - `twistInertiaElement`（GeneralTheorem.lean:227）：`if w = v.val then X.inertiaElement v else idOrConjInv false (X.inertiaElement v)`。
  - `levelInertiaGenerator`（SelmerHypotheses.lean:443）：`if D.IsChosen v then hA.tameGenerator else ⟨conjGal …⁻¹, …⟩`。「選ばれた素点か、その共役か」。
  - `criticalTwistMeasure`（ClassSums.lean:378）：`if h : 1 < p.z then integralAlgebraicPart … else detPeriodMeasure p`。主張の側も `if p.z = 1 then {0, 1} else {p.z}`、`if p.z = 1 then 1 else 0`、`if p.z = 1 then 2 else 1`。「`z = 1`（U(2) の周期）」と「`z ≥ 2`（テータ持ち上げ）」の二つの場合。
  - `IsLiftSettingPrimeLabel`（SelmerHypotheses.lean:633）：`card r = D.r ∧ IsPrimitivePolynomial (card r) (c i) ∨ card r = 1 ∧ c i = X - 1`。「階数 `r` の降下の組」と「U(1) の主対」の二つの場合を一つの述語の `∨` で持つ。同じ `∨` が RowsAndColumnsFromLabels.lean:506 に仮定として出る。
  - `Fin 2`：二つの水準素数 `D.levelPrime l`。`offPrimeLevelIndex := if D.levelPrime 0 = ℓ then 1 else 0`（前回 #15）。
  - 符号 `ℤˣ`：`δ`（LValueSystems）、`s`（TwistingTheorem）、`cmSign σ`、オイラー因子の `ε : ℤˣ`。同じ「L 値の符号」が `δ` と `s`。
  - ブロックの番号：`fun a ↦ if a ∈ Set.range O.incl then 0 else 1`（BaseLevelOfLabel.lean:85）と `… then 2 else 1`（RowsAndColumnsFromLabels.lean:716）。同じ分け方で番号が違う。
  - 自然数の引き算：`cyclotomicInv … ^ (t − 1)`（「`t = 0` is read as `t = 1`」、SelmerHypotheses.lean:305）、`(b − 1 : ℕ) + (2 * j − k') = (k − 1 : ℕ)`（AttachedRepresentations.lean:608）。
- どう直せそうか：`z = 1`／`z ≥ 2` と「階数 `r`／階数 1」は、名前の付いた二つの場合（帰納型か、二つの定理）に。共役自己双対のひねりは整数 `w = 1 − t` を引数に。
- 確かさ：コードを読んで確かめた。

### 14. 定数や対象が名無しのまま `∃` で出てくる
- 型：F2
- 場所と内容：
  - `∃ s : ℕ, ∀ N > M, …, #J ≤ s`（Descent.lean:732）。`s` は `1 + totalTiedLengthBound T ϖ e`（:667 に名前がある）だと思われるが、主張には出ない。`∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ r, …`（Line.lean:656）は、その `s` と階数から決まる。`∃ h₀`（RootsOfUnity.lean:502、GeneralTheorem.lean:373）。
  - `∃ C : ℝ, ∀ ϑ : D.Twist, detPeriod … ≠ 0 ∧ C ≠ 0 ∧ C * ‖…‖ ^ 2 = …`（ClassSums.lean:172）。定数の性質 `C ≠ 0` が `∀ ϑ` の内側にある。
  - `∃ T : GalRep ℓ D.E D.RowIndex, IsMainSummand (D.descentPair TameChar.one j) … T`（RowsFromEigensystems.lean:497）。証明を見ると `T = mainSummandRep ι O R` で、`R` は固有値系 `p` に付く表現（`j` によらない）。主張は `j` ごとに別々の `T` を `∃` しており、「一つの `R` を `j` ごとの指標でひねったもの」であることが消えている。出口では `choose R hR` で取り直す。階数 1 の側は `mainPairSummandRep` と明示的（前回 #6）。
  - `∃ (t : ℕ) (J : …), IsMainSummandLike D t J (R i)`（TwistingTheorem.lean:312, 378）、`∃ τ, IsMainSummandLike D O.rankDiff τ R`（SelmerHypotheses.lean:708）。跳びは分かっている（候補 6）のに `∃` で隠す。
  - `∃ (γ : AbsGal D) (ζ : intQpBar ℓ), HasDivisibleSelmerLengthLe …`（TwistingTheorem.lean:384）。`T.γ`、`T.ζ`（前回 #13）。
  - `∃ (O : CoeffRing ℓ) (T : ∀ i, SelmerDatum …)` と 5 連言（TwistingTheorem.lean:315–321）。
  - `∃ Θ : ∀ I, MonoidAlgebra …`（LValueSystems.lean:191）。
  - `∃ bad : List (ResidueField O)`（Descent.lean:74）、`∃ bad : Finset`（:466）。
  - `∃ μ : Multiset (PadicAlgCl ℓ), IsInertiaSpectrum …`（RowsAndColumnsFromLabels.lean:216, 287）。`μ` はラベルの根の像の冪（`τ(ξ)^a`）だと思われるが、`IsInertiaSpectrum` は「すべての `R` で多項式が消す」という外からの性質で述べる。
- どう直せそうか：`descentPrimeBound`、`twistPolynomialSize` のように定数に名前を付ける。主成分は `eigensystemRep ι p`（付いた表現）を定義し、`mainSummandRep ι (D.descentPair 1 j) (eigensystemRep ι p)` が主成分である、と述べる。
- 確かさ：`exists_isMainSummand_descentPair` は証明を読んで確かめた。`s`、`s₀`、`μ` の中身は推測。

### 15. 同じ種類の量が `ℕ∞`・`ℝ≥0∞`・`ℝ≥0`・`ℚ≥0`・`ℕ`・`ℝ` を行き来する
- 型：F8
- 場所と内容（前回 #17 に足す）：
  - 長さ：`Module.length : ℕ∞`。`CoeffRing.normLength : ℕ∞ →+ ℝ≥0∞`（`len(O/ℓ) = 1` に正規化）。`SelmerDatum.β : ℕ∞` は正規化前、主張では必ず `O.normLength (T i).β`。`StickelbergerSystem.β : ℝ≥0∞` は正規化済み。同じ「`β`」で単位が違う。
  - 付値：`addVal O : ℕ∞`（`O` の一意化元で 1）と `ellVal : ENNReal`（`ℓ` で 1）。橋は `IsLatticeIn.normLength_addVal_det_sub_one`（MainSummands.lean:187）。Untied・Descent は `addVal`、Line の後半からは `ellVal`。
  - 半径：`r : ℚ≥0`。主張では `(r : ℝ≥0)` に、さらに `ℝ≥0∞` に上げる（`((rootRadius ℓ h : ℝ≥0) : ℝ≥0∞)`、RootsOfUnity.lean:56）。`M ≤ N * r` は `ℚ≥0` で比べる（Line.lean:300）。
  - 誤差：`ε : ℝ≥0`、`twistError : NNReal`、`sel : ENNReal`、`c : ENNReal`（`IsAuxTwist`）、`c : ℕ`（`exists_selmerData_isTorsionLevel` の `hc : c = (4 * D.f + 3) * D.r * padicValNat …`）、最後は `‖…‖ ≤ exp (c * log ℓ)`（`ℝ`、TwistingTheorem.lean:61）。
  - `totalTiedLength : ℕ∞` と `totalTiedLengthBound : ℕ`（`.toNat` で落とす、Descent.lean:667–670）。`(#J' : ℕ∞) ≤ #J + totalTiedLength`（:637）。
  - `primePowDivisibilityBound x := ⌈(ellVal x).toReal⌉₊`（AttachedRepresentations.lean:212）。
  - オイラー指数：`StickelbergerSystem.exponents : List ℤ`、`IsTwistMeasure` の `I : Finset ℕ`。変換は `K.toList.map Nat.cast`（LValueSystems.lean:267）。
  - `IsTwistMeasure` の `F : D.TameChar → ℂ` は実際には非負の実数（`‖·‖ ^ 2` を `ℂ` に入れたもの、ClassSums.lean:314）。
  - `ℤ/q` への指標：`Gal(Ω/E) →* Multiplicative (ZMod q)`。値は `Multiplicative.ofAdd 1`、冪は `(h j g).toAdd.val`（`[0, q)` の代表元）。
- どう直せそうか：長さは「正規化した長さ `ℝ≥0∞`」を `SelmerDatum` の側で定義して `β` をそれで持つ。半径は `ℝ≥0` で持ち、有理数であることは要る所でだけ仮定する。
- 確かさ：コードを読んで確かめた。

### 16. `IsLiftSetting`、`IsInertiaSpectrum`、`IsCommonRootPower` などの内訳
- 型：F4
- 場所と内容：
  - `IsLiftSetting O c ϑ`（SelmerHypotheses.lean:668）：7 フィールド、全部条件。`toLevelPlaces_eq`、`tameExponent_spec`（最小添字つきの 2 連言）、`odd`（2 連言）、`rank_le`（2 連言）、`isLabel`、`primeIndex_spec`（最小添字つき）、`not_isRoot_scaledTypePoly`。`: Prop` の注釈がない（`∧` の中で使われているので `Prop` にはなっている。FitTwistsExist.lean:365）。`O` についての条件（前半 4 つ）と `c` についての条件（後半 3 つ）が一つになっている。応用では `O` は `(ϑ, j)` から決まり（`D.descentPair ϑ j`）、`tameExponent_spec` の指数は `j` そのもの。
  - `IsLiftSetting` を仮定に取りながら `c` を使わない定理がある：`IsRepOfType.twist_avatar`（AttachedRepresentations.lean:609）と `isRepOfType_of_hasProductLabel`（:685）は `{d} (h_setting : IsLiftSetting O d ϑ)` と、**別のラベル `d`** の設定を仮定する。docstring は「Let the descent pair `O` with some polynomials `d` form a lift setting for `ϑ`, so that the places `O.chosenPlace i` are chosen」。要るのは「`O` の素点は選ばれた素点」だけ。
  - `IsInertiaSpectrum O c m l A t s μ`（RowsAndColumnsFromLabels.lean:170）：8 引数、5 フィールド。`card_eq`、`pow_factorial_eq_one`、`pow_degree_spec`、`polyKillsAt`、`polyKillsAt_conjPlace`。後の二つは「この型のすべての表現 `R`（任意の `k`、`J`、`S`）で」という全称を中に持つ。
  - `IsCommonRootPower ℓ O c i j e y`（:366）：7 引数、4 フィールド。
  - `IsFormOfType O c S f H`（BaseLevelOfLabel.lean:519）：4 フィールド。`tupleIdem_apply` は前のフィールド `mem_levelSpace` に依存する。
  - `IsTwistedLattice ψ R γ ζ u ψ' ζ'`（SelmerHypotheses.lean:330）：7 引数、6 フィールド。`ψ'`、`ζ'` は `ψ`、`ζ` の「`O` の上のモデル」で、`scalar_eq`、`twist_eq` がそれを言う。決まる量。
  - `IsNewAuxiliaryPrime`（SelmerData.lean:323）：10 フィールド（前回 #19）。`IsAuxPrimeDataAt`（AuxiliaryPrimes.lean:75）：`IsFromU1` の 2 つ ＋ 6 つ。`tame_gen` は 3 連言。
  - `StickelbergerSystem`（StickelbergerSystems.lean:226）：データ 3（`twistChar`、`exponents`、`element`）、条件 5。引数 `g₀` は `twistChar_apply_ne_one` と `β` にだけ出る（`SelmerDatum` と同じ形）。
  - `IsTwistMeasure p I m F`（ClassSums.lean:66）：4 フィールド。`IsTorsionLevel`：2。`IsConjSelfDual`：3。`IsMainSummandWeights`：5（`weightIndex_spec` が最小添字つき）。
- どう直せそうか：`IsLiftSetting` を「`O` が `(ϑ, j)` の降下の組の形をしている」と「`c` は `O` の良いラベル」に分ける。`twist_avatar` などは前者だけを仮定に取る。
- 確かさ：コードを読んで確かめた。

### 17. 局所条件が「関係式の集合」で表されている（証明の都合）
- 型：F7
- 場所：Selmer/SelmerData.lean:192（`localRelations`）、:238（`classRelations`）、Selmer/AuxiliaryPrimes.lean:540（`tieRelations`）、Selmer/OneSystem.lean:311（`selmerModuleRelations`）、`crysRelations`・`relationsOn`・`obeying`・`mapRel`（Lib）
- 何が起きているか：`selmerModule ρ S L B` の局所条件 `L` は `Set (Gal(Ω/E) →₀ Matrix n n O)`、つまり「`∑ g, f g • c g = 0`」という形式的な関係式の集合。Selmer データの局所条件は「`Z_w` に入る」ではなく「`Z_w` の元がみな満たす関係式を満たす」（`localRelations`）。「`γ_*` で 0」も関係式 `Finsupp.single T.γ 1`、結びも関係式。こうすると、係数を変えても（`mapRel`）、多項式環の上でも（OneSystem の行列）同じ形で書ける。
- 読む人にとって：`H¹_f` に当たるものがどこにも「部分群」として出てこない。`length_localCocycles_le_finrank_mul`（:225）が「関係式を満たす局所コサイクルの長さ `≤ rk Z_w · len(O/a)`」と言うのが、局所条件の大きさについての唯一の主張。
- どう直せそうか：定義は変えなくてよい。`SelmerDatum` の docstring か冒頭に「局所条件は関係式で持つ。理由は係数の変更と多項式化」と書き、`T.localCondition w a`（`(O/a)^n` 値の局所コサイクルの部分加群）を名前として用意する。
- 確かさ：コードを読んで確かめた（理由は OneSystem の構成からの判断）。

### 18. 「十分大きい係数環すべてで」が六つの述語にくり返される
- 型：そのほか（F7 に近い）
- 場所：`TwistedLengthLe`（Line.lean:143）、`HasTwistedLattice`・`HasDivisibleSelmerLengthLe`（SelmerHypotheses.lean:355, 374）、`IsMainSummandLike.span_eq_top`・`exists_scalar_cyclotomicChar`（:476, :480）、`eventually_exists_selmerDatum`（MainSummands.lean:302）、`eventually_lattice_unique`（SelmerHypotheses.lean:519）
- 何が起きているか：`∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∃ (u) (ψ') (ζ'), …`。表現 `R` は `ℚ̄_ℓ` の上、指標 `ψ` は `ℚ̄_ℓ` 値で、係数環 `O` は「`R` の格子と `ψ` の値が入る有限次拡大の整数環」。主張のたびに「`O` の上のモデル `u`、`ψ'`、`ζ'` がある」と言い直す。一般定理の側は `O` を固定して始め（`T : SelmerDatum … O.val n`）、結論で `O' ≥ O` に移る。
- どう直せそうか：「`ℚ̄_ℓ` の上の対象の、十分大きい `O` の上のモデル」を一つの仕組み（たとえば `Eventually O, P O` の記法と、`IsModelOver O R u`）にまとめる。
- 確かさ：コードを読んで確かめた。

### 19. ファイル名・節名・名前空間が中身と合っていない
- 型：F6
- 場所と内容：
  - `Selmer/ClassSums.lean`：表題は「L-values of a pair as integral measures, and avatars of tame characters」。「class sums」という語は中に出ない。名前空間は前半が `New.Data.CriticalPair`、後半が `New.Selmer`。import は `New.OneLift.HeckeValues.*`。
  - `Selmer/Untied.lean`：表題は「The failure to be tied」。`lineDirection`、`selmerOnLine`、`tiePolynomial` はここにあり、`Selmer/Line.lean`（表題「Restriction to a line」）には `TwistedLengthLe`、`BoundsSelmer`、`IsTorsionLevel`、`TwistPolynomials` がある。
  - `Selmer/OneSystem.lean`：「The universal twist and one system of equations for all twists」。
  - `GaloisRepresentations/BaseLevelOfLabel.lean`（単数）と定義 `baseLevelOfLabels`（複数）。
  - `GaloisRepresentations/RowsAndColumnsFromLabels.lean`：表題は「Main summands and conjugate self-dual representations from type polynomials」。「column」に当たる対象は 5 ファイルのどこにも定義されていない（`columnCount` は重さの話）。節名 `RowColumnDefs`（SelmerHypotheses.lean:285）、`RowJumps`、`RowsExist`、仮定名 `hrow`。前回 #6。
  - `GaloisRepresentations/SelmerHypotheses.lean`：「仮定」と言いながら、`twistError`（結論の上界）、`HasDivisibleSelmerLengthLe`（結論の述語）、`selmerCocycles`、`badPlaces`、`invAvatar`、`IsLiftSetting`、`typeProjection`、`IsMainSummand` が入っている。824 行。
  - GaloisRepresentations の 5 ファイルはすべて `namespace New.Selmer`。`IsLiftSetting`、`typeProjection`、`normalisedRep` は Selmer 群と関係がない。
  - `IsFromU1.mono`／`map`／`one`／`mul`、`IsAuxiliary.mono` が StickelbergerSystems.lean（:59–96）にある。
  - 一般的な補題が途中に入っている：`smul_mem_span_of_forall_smul_mem`、`eq_top_of_stable_of_isUnit`（SelmerData.lean:416, 424）、`sum_lt_sum_of_ne_top`、`exists_unit_residue_notMem`（Descent.lean:256, 270）、`characterModule_*`（Mirror.lean:71–81）、`le_add_of_sum_le_sum_add`（RootsOfUnity.lean:365）、`eval_aeval`（GeneralTheorem.lean:149）、`ellVal` の補題 6 つ（StickelbergerLine.lean:92–155）、`norm_natCast_le_norm_sub_of_pow_eq_one`（SelmerHypotheses.lean:112）、`not_isRoot_one_scaleRoots_inv`、`prod_aroots_dvd_…`（AttachedRepresentations.lean:71, 575）。
  - `exists_mFoldTwist_hasDivisibleSelmerLengthLe`：三つの結論のうち一つの名前。`exists_point_ellVal_universalChar_le`、`exists_boundsSelmer_ellVal_eval_le` も主張の形の名前で、「系の多項式の小さい点」「データの多項式」という役が出ない。
  - `mainSummandRep ι O R`：与えた `R` を指標でひねる関数（前回 #6）。
- どう直せそうか：`ClassSums` → `LValueMeasures`（OneLift 側に置く）、`Untied`／`Line` の中身を入れ替えるか名前を `TieDefect`／`TwistPolynomials` に、`RowsAndColumnsFromLabels` → `InertiaOfTypedRepresentations`、`SelmerHypotheses` を「素点とアバター」「共役自己双対と主成分」「持ち上げの設定」の三つに分ける。
- 確かさ：コードを読んで確かめた。

### 20. docstring と中身のずれ
- 型：そのほか
- 場所と内容（「Rewritten from …」は数えない）：
  - `baseLevelOfLabels`（BaseLevelOfLabel.lean:571–593）：`def` の docstring が存在定理の主張（「Then there are jumps `J` and base data `B` … with three properties」）。`J` は `normalisedJumps O` で、`∃` ではない。
  - `conjugateDualSelmerMap`（Mirror.lean:585）、`pointTwistRepresentation`（Untied.lean:257）、`localDiscreteLog`（AuxiliaryPrimes.lean:118）、`ideleClassCharOfLocal`（:224）：同じく、定義の docstring が「Then there is …」「Then some character …」。
  - `IsMainSummandLike`（SelmerHypotheses.lean:453）：「A main summand: …」。候補 1。
  - Descent.lean:31–32 と :705–706 の `SelmerDatum` の説明：「on which `det(g − 1) ≠ 0` for `g = g₀, g₀^{-c}`」。フィールドは `placeTerms + firstPrimeTerms ≠ ⊤`（:145）で、局所項の有限性も含む。
  - `SelmerDatum.sum_finrank_Z_le`：docstring と式の形が違う（候補 7）。
  - `IsLiftSetting.isSymmetric_typeProjection` など 3 つは仮定を使わない（前回 #18）。節の説明が自分でそう断っている。
  - `exists_mFoldTwist_hasDivisibleSelmerLengthLe` の docstring（TwistingTheorem.lean:370）：「for each pair `p = (ν, z)` … `1 ≤ z ≤ D.t` with `z ≤ c ≤ 4 D.b`」。主張は `∀ (p : D.CriticalPair), p.IsRamified → …` で、これらの不等式は `CriticalPair` の定義の中にあるはず（定義は範囲外で、確かめていない）。同じ docstring の「`ζ − 1` a unit」は `IsTwistedLattice.isUnit_sub_one` に入っている。
  - TwistPolynomials.twist の docstring（GeneralTheorem.lean:186）と OneSystem.lean:117, 128、Untied.lean:333：「…play no part」。主張が広すぎることを docstring で補っている（候補 4, 8）。
  - LValueSystems.lean:22：`badPlaces D ℓ` を「places of `E` dividing `ℓ p₀ p₁ N`」と書く。定義（SelmerHypotheses.lean:85）は `ℓ * (D.M * D.N)`。`D.M = p₀ p₁` であることは別の所の docstring（RowsAndColumnsFromLabels.lean:36）から分かる。
- 確かさ：コードを読んで確かめた（`CriticalPair` の件だけ未確認）。

### 21. 馴分岐の生成元とフロベニウスが「置いてあるだけ」のデータになっている
- 型：F4、F7
- 場所：Selmer/AuxiliaryPrimes.lean:60–69（`AuxPrimeData`）、:75–95（`IsAuxPrimeDataAt`）
- 何が起きているか：`AuxPrimeData` のフィールドの docstring は「A place of `Ω`, meant to lie over the auxiliary prime」「The element meant to be the tame generator」「The element meant to be a Frobenius」。意味は `IsAuxPrimeDataAt T P l` が付ける。その中で `tame_gen` は `l.tameGenerator ∈ inertiaGroup … ∧ l.character l.tameGenerator = ofAdd 1 ∧ isPlaceOver.tameGenerator = l.tameGenerator` の 3 連言で、三つ目は「`tameGenerator` は `place` から決まる選ばれた生成元に等しい」。つまり `tameGenerator` は `place` から**決まる量**で、一つ目の節は三つ目から出る。素点 `P` 自身は `AuxPrimeData` に入っておらず、`IsAuxPrimeDataAt` の引数。
- どう直せそうか：`AuxPrime`（`P`、その上の `Ω` の素点、フロベニウス、指標）を一つの構造体にし、馴分岐の生成元は `place` から定義する。
- 確かさ：コードを読んで確かめた（一つ目の節が三つ目から出るかは定義を見ての判断で、証明は試していない）。

### 22. 一般定理が「データ」と「系」の二本立てで、同じ形の主張が二つずつある
- 型：F5（軽い）
- 場所：Selmer/Line.lean:391 と Selmer/StickelbergerLine.lean:528、`TwistPolynomials` の `datum…`／`system…` の 4 組、`IsSmallTwist.length_le`／`ellVal_value_le`
- 何が起きているか：どちらも「変数 `X_𝔮` の多項式 `P` と、付値 `≥ r` の点で `v(P) ≤ β + s₀ r`、1 の冪根の点で `v(P(x))` が量を抑える」。データでは「抑える」が不等式（`len Sel ≤ v(P(x))`、ただし `v(P(x)) < β + 1` のとき）、系では等式（`ψ(Θ_Q) = P(x)`）。この共通の形に名前がない。
- どう直せそうか：`HasTwistPolynomial (量 : 指標 → ℝ≥0∞) β`（「多項式で抑えられ、小さい点を持つ」）という述語を一つ作り、データと系はその例にする。一般定理は「有限個のそういう量に対して、一つの `ψ` で全部が `β + ε` 以下」という形になる。
- 確かさ：主張の形はコードを読んで確かめた。一本化できるかは推測。

### 23. `HasLiftTrace` と `IsMainSummand` は跡だけの主張で、暗黙の引数に条件が隠れている
- 型：そのほか、F6
- 場所：GaloisRepresentations/SelmerHypotheses.lean:696–713
- 何が起きているか：`IsMainSummand O z R` の (b) は `∀ {ϑ} {V} {y} {H} {S}, V.u1Char = O.u1Char * ϑ.toAutChar → V.HasLiftHeckePolynomial y z → IsEigenform y H → Attached H S → HasLiftTrace ϑ.invAvatar R V.rankDiff (normalisedRep V S)`。五つの量が暗黙の `∀` で、`S` は表現（ほかでは素点の集合）、`V` は降下の組（ほかでは空間）。「`V` は `O` を `ϑ` でひねった組」は `V.u1Char = O.u1Char * ϑ.toAutChar` という指標の等式だけで言われ、`V` の素点や重さについては何も言わない。「持ち上げの表現 ≅ ひねった主成分 ⊕ 円分指標の列」は跡の等式としてしか述べられない（半単純化の同型とは言わない）。
- どう直せそうか：`O.twistBy ϑ`（ひねった降下の組）を定義して `V` を消す。docstring に「跡の等式で述べる（半単純化までで十分なので）」と書く。
- 確かさ：コードを読んで確かめた。

### 24. `IsConjSelfDualOfLevel` の水準 `S` の読み方
- 型：そのほか
- 場所：GaloisRepresentations/SelmerHypotheses.lean:425–432、BaseLevelOfLabel.lean:551, 640
- 何が起きているか：`local_conditions : ∀ v ∉ S \ (placesDividing D.E ℓ ∪ placesAboveM D), …`。「`S` の外か、`ℓ p₀ p₁` の上」で条件が掛かる。使う側は `S = ∅`（主成分）と `S = Set.conjClosure ϑ.Q ∪ (range u).conjClosure`（基礎データ）。後者では `S` は bad places と交わらないので引き算は効かない。前回 #7 に「二重否定」として挙げたもの。今回分かったのは、引き算が効く使い方が一つもなさそうなこと。
- どう直せそうか：`S` は bad places と交わらないと仮定して `∀ v ∉ S` にする。
- 確かさ：二つの使い方は主張を読んで確かめた。ほかの使い方（FirstOrder）は見ていない。

### 25. `exists_isAuxPrimeDataAt` と `IsNewAuxiliaryPrime.anticyclotomic` の「すべての `T ⊆ …`」
- 型：F7
- 場所：Selmer/AuxiliaryPrimes.lean:395、Selmer/SelmerData.lean:339
- 何が起きているか：`∀ T : Set (FinPlace E), T ⊆ ↑S ∪ placesDividing E ℓ → IsAuxPrimeDataAt T P auxData`。`IsAuxPrimeDataAt T` は「`T` の分解群の上で指標が自明」を含み、`T` が大きいほど強い。それなのに「すべての部分集合 `T` で」と述べる（最大の `T` で言えば足りるはず。`IsFromU1.mono` は導手 `I` についての単調性で、`S` についての単調性の補題は見当たらない）。
- どう直せそうか：`IsFromU1` の `S` についての単調性（小さくする向き）を補題にし、主張は最大の `T` だけにする。
- 確かさ：主張はコードを読んで確かめた。単調性が成り立つかは定義（`idelesUnitOff (conjClosure S)` が `S` について単調かどうか）を見ての推測。

---

## ファイルごとの読んだ範囲

「全部の主張を読んだ」は、すべての定義・構造体の全文と、すべての定理・補題の docstring と主張を結論まで読んだ、という意味です。証明の本体は原則として読んでいません。

| ファイル | 行数 | 主張 | 証明を見た所 |
|---|---|---|---|
| Selmer/AuxiliaryPrimes.lean | 562 | 全部読んだ | なし（定義の本体は読んだ） |
| Selmer/SelmerData.lean | 715 | 全部読んだ | なし |
| Selmer/Count.lean | 563 | 全部読んだ | なし（`tiedSetting` の本体は読んだ） |
| Selmer/Mirror.lean | 751 | 全部読んだ | `conjugateDualSelmerMap` の本体 |
| Selmer/Descent.lean | 759 | 全部読んだ | なし |
| Selmer/OneSystem.lean | 532 | 全部読んだ | なし |
| Selmer/Untied.lean | 600 | 全部読んだ | なし |
| Selmer/Line.lean | 693 | 全部読んだ | `divisibleLength_pointChar_le` の 3 行（`twistedSelmer` の使われ方） |
| Selmer/StickelbergerSystems.lean | 328 | 全部読んだ | なし |
| Selmer/StickelbergerLine.lean | 581 | 全部読んだ | なし |
| Selmer/RootsOfUnity.lean | 539 | 全部読んだ | なし |
| Selmer/ClassSums.lean | 501 | 全部読んだ | なし |
| Selmer/LValueSystems.lean | 413 | 全部読んだ | grep で出た 3 行だけ |
| Selmer/MainSummands.lean | 362 | 全部読んだ | grep で出た 1 行だけ |
| Selmer/GeneralTheorem.lean | 504 | 全部読んだ | `isSmallTwist_twist` のフィールドの埋め方（grep） |
| Selmer/TwistingTheorem.lean | 457 | 全部読んだ | grep で出た 3 行だけ |
| GaloisRepresentations/SelmerHypotheses.lean | 824 | 全部読んだ | なし |
| GaloisRepresentations/AttachedRepresentations.lean | 745 | 全部読んだ | なし |
| GaloisRepresentations/BaseLevelOfLabel.lean | 715 | 全部読んだ | `baseLevelOfLabels` の本体 |
| GaloisRepresentations/RowsAndColumnsFromLabels.lean | 825 | 全部読んだ | `isMainSummandLike` の末尾（grep） |
| GaloisRepresentations/RowsFromEigensystems.lean | 579 | 全部読んだ | `exists_isMainSummand_descentPair` の証明全体 |

確かめていないこと：

- 範囲外の定義のうち、`DescentPair`、`CriticalPair`、`Data` のフィールド（`D.t = 5r`、`D.M = p₀p₁` など）、`HasProductLabel`、`HasParahoricType`、`RelationSetting`、`crysRelations`、`BaseLevel` は docstring の説明に頼っています。
- 各候補の「どう直せそうか」は、どれも実際に書き換えて試してはいません。
- 「使われていない」と書いたのは `IsSmallTwist.pow_spec` と `twistedSelmer` で、`grh-snapshot/src/New` の中を grep して確かめました。Lib や他の版は見ていません。
- 回数は、「grep」と書いた所（98 回、44 か所、26 か所、15 回、11 回、9 回）は grep によるもの、それ以外（「3 回」「5 回」「7 回」など）は目で数えたもので、多少の誤差があり得ます。
- この調査で使った「証明を省いた写し」を作る小さなスクリプトは scratchpad に置いただけで、study/tools には入れていません（書いてよいファイルが報告一つと指定されていたため）。
