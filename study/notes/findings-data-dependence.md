# 上界の宣言は、データ D のどの成分に依存するか（grh-snapshot）

文章はすべて Claude が作成した。人間は全部は理解していない。著者：Naoya Umezaki、Claude。

道具：`study/tools/data_dependence.py`（入力 `study/tools/data-dependence.json`）。出力：`study/data/grh-snapshot/data-dependence.{md,tsv}`、`data-dependence-logbound.tsv`（主な宣言の閉包）、`data-dependence-all.*`（フォルダの全部）。数はすべて依存のデータ `decls.*.tsv` から機械で出したもの。Lean のビルドはしていない。調査はサブエージェント（Opus）による（2026-12-02、印 snap-20261202-6）。

## 結論（要約）

1. 対象（上界の 7 フォルダのうち、主な宣言 26 個の閉包に入るもの）は 1,738 宣言、定理 1,178。そのうち 733 定理（62%）は D も P も取らない一般の補題（ア）。ElementaryDivisors の 346 定理は全部（ア）。D を取る定理は 428。
2. 主張に「名指しで」現れる成分（フィールドと、AdmissibleData の量 k、n、a、M、errorUnit など）だけで段を付けると、D を取る 428 定理のうち 291 が（ウ）。証明の閉包（Prop の宣言だけをたどる）で付けると、（ウ）は 81 に減り、エ 120・オ 227。主張が要るより多くの条件を証明が使っている定理が 220（主張ウ→証明エ 101、ウ→オ 109、エ→オ 10）。
3. 主な宣言で証明の閉包が（オ）でないのは、`FrobeniusCycle.elementary_divisors`（ア）、一般の `span_isShort_eq_top`（ア）、`mem_raises_of_standardData`（イ）、`isLargeDegree_of_le_card`（エ）、`isBranchingMap_branching`（エ）だけ。残りの 21 個は、主張の段がウ・エでも、証明はオ。
4. 条件が入る道は少数の「門」に集まる。対象の外の門の上位：`Fact D.N.Prime`（直接使う対象の宣言 48）、`scale_inequalities`（42）、`m = 2ϱ + 2`（39）、`0 < k`（27）、`Even k`（26）、`IsSplitLevel …`（23・17）、`r + 1 = k + m`（23）、`100 m ≤ k`（19）、`k + t + 1 ≤ halfGap`（19）。階数の小さな関係（`k_pos` など 13 個）が中で `nat_le_of_hasLogBound`（尺度の五つの不等式を grind に渡す）を使うため、`card (X j) = n j` のような事実まで、尺度の条件全部に依存して見える。
5. 見積もり：その 13 個を「仮定」とみなすと、証明の段が（ウ）の定理は 81 → 152（+71。うち YoungDiagram 54）。レベルの基本の事実（N が素数、π ≠ 0、分解、IsLevel）も仮定とみなして 156。（オ）は 227 → 209 にしか減らない。（オ）の多くは、空間の列とレベル（π_M・π_N で作る）の性質を通して入る。
6. 上界の閉包で使わない条件：b の素点の `sparse` と `towerDeg_le_card_bPlaces_mul`（0 定理）。`placeClass_of_mem_bPlaces` は 21 定理（割り切れ方の勘定）だけ。
7. 切り分けの候補で確度が高いもの：類の数の評価 `card_stdClasses_le_exp(_mul_log)`（一般の上界 c^(4fr²)·G^(2fr²) を出してから最後に x^29、x^30 に丸めている）、`weylNormSq_chainCombination_le`（一般形 `sqrt_weylNormSq_chainCombination_le` がすでにあり、D からは三つの数を入れるだけ。係数の和 ≤ exp(x^60) は `IsWeakChainDatum` の定義に丸めた形で入っている）、`weylNormSq_restrictToY_le`（ππ̄ = N と分岐の行列の倍率 C を仮定にした一般形 + D の値）。
8. 機械的に出せるもの：フィールドの射影の直接の使用（主張・証明）、条件のフィールドの使用（直接と、Prop の閉包）、定義をたどって主張に入るフィールド、どの量の大きさ（HasLogBound の原子のインスタンス：m、a、f、weight、M、log N など）を使ったか、比較の補題を使った場所。「見えない」と思っていた HasLogBound の経路も、インスタンスの定数が証明の項に残るので、どの量の評価を使ったかまでは見える。grind の属性で暗に使う補題も見える。
9. 出せないもの：五つの尺度の不等式のどれを grind が使ったか（連言の射影で、定数として残らない）、式がソースに書いていない比較の場所（主な宣言の閉包の 59 か所のうち 17）、条件の使用が本質か便宜か（例：`k_pos` は r ≥ m で足りるのに尺度の条件全部から出している）。出すには、Lean の側で証明の項をたどる道具（比較の補題の適用の引数 F、G、l、l′ と `scale_inequalities` の射影を印字）と、条件を外して証明し直す実験が要る。

## 1. 段の決め方

| 区分 | 段 | フィールド |
|---|---|---|
| 形 | ウ | towerExp、m、r |
| 重さ | ウ | weight、natX、natX₁、natB |
| 尺度の対数 | エ | logX、logX₁、logB |
| 尺度の条件 | エ | exp_logX・exp_logX₁・exp_logB、constantBound_le、mul_log_logB_le_logX、logX_le_logX₁、logX₁_le_logB、log_logX₁_le_log_logB、m_mem、r_mem、towerExp_le |
| 冪の条件 | エ | binaryPowerIndex_spec、ternaryPowerIndex_spec |
| 重さの条件 | エ | weight_eq、dvd_natB |
| b の素点 | オ | bPlaces、placeClass_of_mem_bPlaces、towerDeg_le_card_bPlaces_mul、sparse |
| レベル M | オ | levelPrime、levelPrime_prime、levelPrime_modEq_one_q₂_sq、levelPrime_injective、levelPrime_mem、piMBar、piMBar_mul_star |
| レベル N | オ | N、N_prime、N_modEq_one_q₂_sq、log_N_mem、piN、piN_mul_star |

段の意味：（ア）D も P も要らない、（イ）P と一般の階数・図形だけ、（ウ）D のうち体と空間の列だけ、（エ）それに加えて大きさの条件、（オ）それに加えて特殊な成分。大きさの比較を使えば（エ）以上。見方は四つ：主張の台の段（定義の型と値をたどって届くフィールド全部）、主張の段（名指し：主張に直接現れるフィールドと AdmissibleData の量の台。空間 X_j などの D の対象は中を見ない）、直接の段（名指しと証明の値に直接現れるもの）、証明の段（名指しと、Prop だけの閉包の条件。定義の値の中の証明は数えない）。区分は書き手の判断で、JSON を変えれば作り直せる。D のフィールドは 42 個（うち条件 27）。

## 2. 段ごとの数（定理 1,178）

| 見方 | ア | イ | ウ | エ | オ |
|---|---:|---:|---:|---:|---:|
| 主張の台の段 | 733 | 17 | 134 | 33 | 261 |
| 主張の段（名指し） | 733 | 17 | 291 | 29 | 108 |
| 証明の段 | 733 | 17 | 81 | 120 | 227 |
| 証明の段（場面 1：階数の関係 13 個を仮定に） | 733 | 17 | 152 | 49 | 227 |
| 証明の段（場面 2：＋レベルの基本の事実） | 733 | 17 | 156 | 63 | 209 |

主張の段 → 証明の段：ウ→ウ 81、ウ→エ 101、ウ→オ 109、エ→エ 19、エ→オ 10、オ→オ 108。

フォルダごと（主張／証明）：AutomorphicForm ウ 47/13・エ 1/9・オ 31/57；ElementaryDivisors 全部ア 346；JetEstimates ウ 12/4・エ 4/7・オ 3/8（イ 14）；NumberTheory.Size ウ 13/7・エ 8/14・オ 5/5；ThetaLift ウ 79/25・エ 2/11・オ 28/73（ア 234）；UpperBound ウ 43/8・エ 8/3・オ 39/79；YoungDiagram ウ 97/24・エ 6/76・オ 2/5。

- YoungDiagram は、主張はほぼ（ウ）なのに、証明で 76 定理が（エ）。場面 1 で 54 定理が（ウ）に戻る（Weights 35、Parameters 11 など）。図形の勘定が要るのは階数の関係だけ、という見込み（Lean では未確認）。
- ThetaLift・UpperBound・AutomorphicForm の（ウ）→（オ）は、ほとんどがレベルの性質を通る。
- フォルダ全体（2,462 宣言、定理 1,648）でも形は同じ：ア 948、イ 31、主張ウ 494 → 証明ウ 163。

## 3. 主な宣言（主張／直接／証明。閉包＝証明の閉包の中の対象の定理の、証明の段ごとの数 ア・イ・ウ・エ・オ）

| 宣言 | 主張 | 直接 | 証明 | 閉包 |
|---|---|---|---|---|
| `FrobeniusCycle.elementary_divisors`（ElementaryDivisorTheorem:522） | ア | ア | ア | 345・0・0・0・0 |
| `span_isShort_eq_top`（一般、ShortForms:205） | ア | ア | ア | 6・0・0・0・0 |
| `Parameters.mem_raises_of_standardData`（ThetaLiftGauge:131） | イ | イ | イ | 2・4・0・0・0 |
| `isLargeDegree_of_le_card`（MarkOperator:52） | エ | エ | エ | 0・0・0・5・0 |
| `isBranchingMap_branching`（ColumnLiftData:413） | ウ | ウ | エ | 0・0・13・27・0 |
| `sqrt_weylNormSq_chainCombination_le`（ChainConjugateNorm:19） | ウ | ウ | オ | 7・0・1・1・5 |
| `gaugeLe_chainCombination`（ChainValuation:108） | ウ | ウ | オ | 8・0・1・1・5 |
| `translateDatum_mem_conjGrowth`（ChainSize:37） | ウ | オ | オ | 4・7・11・16・0 |
| `sum_rowSizeSum_le`（RowSize:137） | ウ | エ | オ | 0・0・11・14・2 |
| `Data.span_isShort_eq_top`（RamifiedShortSpanning:88） | ウ | ウ | オ | 7・0・1・2・5 |
| `span_isShort_ramifiedSourceForm_eq_top`（同:101） | ウ | ウ | オ | 13・0・7・2・17 |
| `seesaw_identity`（SeesawIdentity:338） | ウ | ウ | オ | 239・0・38・63・99 |
| `IsMarked.isOntoUpToColength_scaledHeckeOperator`（MarkOperator:89） | ウ | ウ | オ | 375・0・4・15・9 |
| `IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum`（RestrictedChainValuation:77） | ウ | オ | オ | 46・5・21・43・17 |
| `localSourceModule_spec`（LocalDivisibility:109） | ウ | オ | オ | 481・10・45・68・100 |
| `signedIndexAtLe_projectedPoincare`（TheoremAIndex:154） | ウ | ウ | オ | 698・10・70・101・196 |
| `sqrt_weylNormSq_jetMap_le`（ChainSize:52） | エ | エ | オ | 4・7・11・20・1 |
| `weylNormSq_chainCombination_le`（ChainSize:77） | エ | オ | オ | 17・7・13・21・10 |
| `weylNormSq_restrictedChain_le`（CompositeLiftSize:93） | エ | オ | オ | 18・7・17・47・21 |
| `weylNormSq_compositeLift_le`（CompositeLiftSize:149） | エ | エ | オ | 25・7・20・48・36 |
| `normSqAt_projectedPoincare_le`（ProjectedPoincareNorm:42） | エ | エ | オ | 258・7・51・79・145 |
| `span_setOf_normSqAt_projectedPoincare_le_eq_top`（TheoremASpanning:24） | エ | エ | オ | 268・7・54・80・150 |
| `weylNormSq_restrictToY_le`（CompositeLiftSize:38） | オ | オ | オ | 0・0・13・29・0 |
| `IsWeakChainDatum.gaugeLe_restrictedChain_of_mem_raises`（:32） | オ | オ | オ | 9・0・16・28・10 |
| `IsWeakChainDatum.gaugeLe_restrictedChain_one`（:49） | オ | オ | オ | 12・5・16・30・13 |
| `card_stdClasses_le_exp`（ClassNumberBounds:77） | オ | オ | オ | 5・0・0・1・0 |

`gaugeLe_chainCombination` は ThetaLift.Chain.ChainValuation にある。RestrictedChainValuation の主な定理三つも加えた。

要点（依存のデータとソースで確かめた）：
- `sqrt_weylNormSq_chainCombination_le`：主張は（ウ）で、c_j と B を引数に取る一般形。証明の（オ）は `chainCombination_eq_sum`（同時不変性 → 類の和）→ `classAut_eq_bot_of_le_chosenLevel` から入る。レベルの自由さを `(2·(4 n_m))² < p_i`（`classAut_eq_bot_of_le_levelOf_chosenPlace` 46 行、`nat_lt_of_hasLogBound`）から出しており、levelPrime_mem を本当に使う。`gaugeLe_chainCombination` も同じ入口。
- `translateDatum_mem_conjGrowth`：丸めない形。一般の P の補題 `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（イ）に、|π̄_M|² = M（`norm_map_star_piMBar_sq`）と `card_X` を入れるだけ。
- `sqrt_weylNormSq_jetMap_le`：上を丸めたもの。丸めは 74 行の一か所（`jetMapConjugateExponent j ≤ x^50 + rowSizeSum j / 2`）。大きさのインスタンスは f、a、k、m、t、towerDeg。
- `weylNormSq_chainCombination_le`：一般形に三つの数を入れたもの。類の数 ≤ exp(x^30)、係数の和 ≤ exp(x^60)（`IsWeakChainDatum` の定義の一部）、核の倍率。
- `weylNormSq_restrictToY_le`：|π_N|² = N と、分岐の倍率 ≤ exp(x^70)（`tallColumnBoxBound_spec` の丸め）。
- `weylNormSq_restrictedChain_le`：120 行の `have`（exp(70 log x) + f m halfGap log N + 2(…) + 32 f a log b ≤ errorUnit/2）に丸めが集まる。`weylNormSq_compositeLift_le` は `expandedChainDatum_spec` でこれに帰着する。
- `sum_rowSizeSum_le`：主張の台に levelPrime が入るのは jetSize の log(M/Ω) から。比較の 2 か所はどちらも非負性の引数の中。
- `isLargeDegree_of_le_card`：閉包の 5 定理は全部（エ）で、（オ）が入らない。
- `localSourceModule_spec`、`signedIndexAtLe_projectedPoincare`：素数の場合分けを含み、b の素点も含めてほぼ全部の条件を使う（183 行 `(ϱ+2) a ≤ m b k`、139・199 行は引数の中）。

## 4. 条件への門

対象の外の門の上位：`instFactPrimeN`（Fact N.Prime）48、`scale_inequalities` 42、`m_eq_two_mul_varrho_add_two` 39、`k_pos` 27、`k_even` 26、`isSplitLevel_nonInducedPlaces` 23、`r_add_one` 23、m の大きさのインスタンス 21、a のインスタンス 19、`hundred_mul_m_le_k` 19、`k_add_t_add_one_le_halfGap` 19、`isSplitLevel_piNPlaces` 17。
（オ）の門（対象の中も含む）の上位：`instFactPrimeN` 48、`isLevel_levelX` 40、`isSplitLevel_nonInducedPlaces` 23、`isSplitLevel_piNPlaces` 17、`hasWeight_liftChar` 10、`isSplitSquarefree_piNIdele` 8、`isStd_spaceY_last` 7、M のインスタンス 6。

- `card_X : card (D.X j) = D.n j` は `by grind [n]` の中で、`attribute [grind! .]` で登録された `k_pos` を使う。`k_pos` は `nat_le_of_hasLogBound` で出すので、尺度の条件全部が閉包に入る。ソースに名前は無いが、依存のデータに残る。
- `m = 2ϱ + 2` も `ten_thousand_le_m` を grind に渡して出している（m ≥ 2 で足りる）。

## 5. 切り分けの見込み

すでにその形になっている例：
- `elementary_divisors`（ア。`IsLargeDegree k n r θ` を仮定）＋ `isLargeDegree_of_le_card`（エ）
- `New.span_isShort_eq_top`（ア。しきい値と `free` を仮定）＋ `Data.span_isShort_eq_top`（オ）
- `sqrt_weylNormSq_chainCombination_le`（ウ）＋ `weylNormSq_chainCombination_le`
- 一般の P の補題（イ）＋ `translateDatum_mem_conjGrowth`

候補（Lean では試していない）：
1. `card_stdClasses_le_exp_mul_log`／`card_stdClasses_le_exp`（確度：高）：証明が三段。一般の `card_stdClasses_le` と指数の上界から ≤ c^(4fr²)·G^(2fr²) を出し、61・63 行の二つの `le_of_hasLogBound` で x^29、最後に G = MN と x^30。一般の部分に要るのは E、階数の上界 r、G だけ。
2. `weylNormSq_chainCombination_le`（中〜高）：一般形はある。係数の上界 exp(x^60) は `IsWeakChainDatum` の定義（`IsAdmissibleCoeffs … (Real.exp (D.x ^ 60)) Ψ`）に入っており、`IsChainDatum.isWeakChainDatum`（452 行）で M^(3 f m n_m²) から丸めている。`IsAdmissibleCoeffs` は上界を引数に取るので、`IsWeakChainDatum` も上界を引数にできる見込み。
3. `weylNormSq_restrictToY_le`（中）：ππ̄ = N となる π と分岐の倍率を仮定にすれば一般の補題になる。`IsBranchingMap` は倍率 exp(x^70) を定義に含んでいる。
4. `weylNormSq_restrictedChain_le`／`compositeLift_le`（中）：120 行の丸め。handoff の候補 116 に当たる（中身は未確認）。
5. 階数の関係 13 個の構造化（中）：場面 1 で 71 定理が（ウ）に。ただし `100 m ≤ k` などは尺度の条件から出る本物の不等式。
6. `sum_rowSizeSum_le`（低）、`chainCombination_eq_sum`（低：使っているのはレベルの自由さで、本物の条件。自由さを仮定にした形はありうるが、大きな直し）。
7. 割り切れ方の主な定理（`localSourceModule_spec` など）は、素数の場合分けそのものが D の特殊な成分で決まるので、全体を一般化する候補ではない。

## 6. 機械的に区別できるか

できること：フィールドの射影の直接の使用（主張・証明）、AdmissibleData の量とほかの D の対象の区別、定義をたどって主張に入るフィールドとその持ち込み手（主張の台に π_N・N が入るのは `RamifiedSourceForm`、`compositeLift`、`levelX`、`liftKernel` の定義から）、条件の使用（直接と Prop の閉包）と門、大きさのインスタンス（21 種）、grind の属性で暗に使う補題、比較の場所 59 か所（have 16、have（書き換えの後）10、calc の段 4、型の注記 5、show 1、宣言の主張 6、引数の中 17）。

できないこと：五つの尺度の不等式のどれか（`grind [D.scale_inequalities]` の項の中は `And.left` などの射影）、比較の不等式の正確な形（引数の中、書き換えの後）、本質か便宜か、定義の値の中の証明の条件。

足せばよいもの：(1) Lean の印字の道具（`dump_decls.lean` と同じくビルド済みの環境を読むだけ）で、`le_of_hasLogBound` の各適用の F、G、l、l′ と、`scale_inequalities` の射影を印字する。(2) 条件を外して比較の場所を elaborate し直す実験（重ねの仕組みで、借りた VM で）。(3) 定義の値の中の証明の辺を、主張の台に足す。

## 確かめたこと・確かめていないこと

- 確かめた：数は道具の出力。主な宣言の主張と丸めの場所（ChainSize 74、CompositeLiftSize 120、ClassNumberBounds 61・63、ChainDatumExpansion 452、ChosenLevel 46）はソースを読んだ。`card_X` が grind で `k_pos` を使うことは、依存のデータとソースで確かめた。
- 確かめていない：場面 1・2 の数（見積もり）、候補が実際に書けるか、比較の式の読み（正規表現）、候補 116 の中身。
