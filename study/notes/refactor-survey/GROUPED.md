# 整理の候補：主題ごとのまとめ

`index-*.tsv`（サブエージェントが、調査の報告から候補を一行ずつ抜き出して分類したもの）を、`study/tools/survey_index.py` でまとめた。分類の決まりは `GROUPING.md`。全部の行は `index.tsv`。

行の数は 1485。一つの候補が別々の話を含むときは行を分けてあるので、報告の候補の数（約 800）より多い。一巡目と二巡目の報告で、同じ所を指している行もある（重なりは除いていない）。

**確かさ**：この表は、報告を機械的に並べ直したものである。報告そのものが、メインのチャットの確かめ直しを受けていない。「確」は、報告の担当が「コードを読んで確かめた」と書いたもの、「推」は推測と書いたもの。

版 grh-snapshot で引き直した：無い名前を含む行 76（うち、挙げた名前が全部無い行 31）、宣言が別のファイルにある行 274。`index.tsv` の列 now（今の場所）と gone（その版に無い名前）を見ること。下の一覧の場所と名前は、候補を書いた時点のもの。

## 主題 × 型の件数

一つの行に型が複数付くことがあるので、横の合計は行の数より多い。

| 主題 | 行 | F1 | F2 | F3 | F4 | F5 | F6 | F7 | F8 | F9 | 確 | 推・混・不明 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| T01 データとパラメータ | 37 | 8 |  | 11 |  | 8 | 4 | 5 |  | 8 | 26 | 11 |
| T02 重さ・パラメータ・ヤング図形 | 25 | 7 |  |  |  | 11 | 9 | 1 | 2 |  | 16 | 9 |
| T03 主な量と素数の和 | 8 | 3 |  |  |  | 3 |  | 1 |  | 1 | 5 | 3 |
| T04 上界：大きさ | 15 | 8 | 1 | 1 | 2 | 2 | 1 | 5 | 1 | 1 | 13 | 2 |
| T05 上界：整除性 | 126 | 22 | 6 | 12 | 19 | 21 | 21 | 25 | 13 | 20 | 108 | 18 |
| T06 jet・真空・枠・尺度 | 77 | 10 | 10 | 6 | 4 | 23 | 8 | 15 | 5 | 17 | 43 | 34 |
| T07 ④ と試験形式 | 51 | 6 | 5 | 1 | 4 | 18 | 3 | 8 | 4 | 13 | 37 | 14 |
| T08 上の鎖・シーソー・ポアンカレ写像 | 69 | 8 | 3 | 7 | 9 | 16 | 10 | 15 | 4 | 12 | 58 | 11 |
| T09 下の鎖・三角形・補助の形式 | 77 | 9 | 14 | 12 | 9 | 21 | 12 | 15 | 5 | 2 | 58 | 19 |
| T10 一本の持ち上げ | 140 | 12 | 11 | 10 | 14 | 44 | 32 | 25 | 4 | 20 | 111 | 29 |
| T11 交換・L 値・ひねり | 119 | 15 | 15 | 14 | 11 | 35 | 29 | 22 | 12 | 10 | 100 | 19 |
| T12 p 進・整・高さ・格子 | 42 | 6 | 1 | 2 | 1 | 14 | 6 | 2 | 6 | 13 | 30 | 12 |
| T13 良いひねり：分母と合同 | 88 | 13 | 8 | 9 | 13 | 12 | 16 | 15 | 6 | 15 | 82 | 6 |
| T14 セルマー群・ガロア表現・局所の損失 | 230 | 31 | 17 | 21 | 34 | 41 | 40 | 27 | 15 | 42 | 203 | 27 |
| T15 定理 B：ベッセル関数 | 66 | 12 | 8 | 5 | 14 | 23 | 9 | 12 | 3 | 5 | 55 | 11 |
| T16 定理 B：ポアンカレ級数とモーメント | 145 | 20 | 7 | 14 | 22 | 36 | 29 | 20 | 4 | 28 | 125 | 20 |
| T17 定理 B：素点の理論（Frames） | 79 | 19 | 3 | 7 | 18 | 15 | 12 | 9 | 1 | 12 | 67 | 12 |
| T18 全体にわたるもの | 91 |  |  |  |  |  | 15 | 4 | 3 | 71 | 78 | 13 |
| 合計 | 1485 | 209 | 109 | 132 | 174 | 343 | 256 | 226 | 88 | 290 | 1215 | 270 |

型：F1 具体的な数の直書き（誤差、指数、定数）、F2 定数や対象が名無しのまま `∃` で出る、F3 真偽値・符号・`Option`・`if` で場合を選ぶ、F4 構造体や述語に、証明用のデータ・決まる量・結論が入っている、F5 同じ対象が別の名前で何度も定義されている、ほぼ同じ補題が複数ある、F6 同じ語や名前が別の意味で使われている、名前が中身を表さない、記号の不統一、F7 存在を「最小の添字」「choose」「`_spec` の束」に置き換えた跡、証明の都合で決まった定義、F8 数の型の行き来、F9 そのほか（説明文と中身のずれ、置き場所、使われていない宣言、読みにくい構造）

## 主題ごとの一覧

### T01　データとパラメータ（37 行）

報告ごと：`reduction-derivatives` 16、`2-upperbound-objects-divisibility` 6、`2-onelift` 4、`2-appendix-derivatives` 3、`2-congruences-firstorder` 3、`2-congruences-selmer-galoisreps` 2、`2-upperbound-seesaw` 1、`congruences` 1、`upperbound` 1

| 報告 | 番号 | 型 | 何が起きているか | 宣言 | 確かさ |
|---|---|---|---|---|---|
| 2-appendix-derivatives | B23c | F6 | piMBar が元で piM がその共役と、名前が逆向き | piM, piMBar | 確 |
| 2-appendix-derivatives | B27d | F7 | 「p₀ を含めば 0、さもなければ 1」は _spec と isChosen_iff のためだけの定義 | chosenLevelPrimeIndex | 不明 |
| 2-appendix-derivatives | D18h | F9 | l₀ と s・m の関係が一行で書かれ、ほかの説明と突き合わせる価値がある | l₀ | 確 |
| 2-congruences-firstorder | 14d | F3 | levelPrimeIndex が ℓ がどちらの水準素数でもないときも 1 を返す | levelPrimeIndex | 確 |
| 2-congruences-firstorder | 21a | F1 | D.t = 5 * D.r、D.halfGap = D.r ^ 8 などが docstring と主張に直書き | D.t, D.halfGap | 確 |
| 2-congruences-firstorder | 21e | F1,F5 | 4 ≤ 無限素点の数が三つの名前で書かれる | Core.numInfPlaces, D.f | 確 |
| 2-congruences-selmer-galoisreps | 10k | F1 | CMFieldWithRoot5040 の 5040 = 7! | CMFieldWithRoot5040 | 推 |
| 2-congruences-selmer-galoisreps | 13f | F3 | 二つの水準素数を Fin 2 で持ち if で番号を選ぶ | offPrimeLevelIndex | 確 |
| 2-onelift | A-14d | F3 | untwistedModulus の false が「Q の因子を除く」を表す | untwistedModulus, twistModulus | 確 |
| 2-onelift | B-17a | F3 | levelModulus c false の Bool で ϖ^c か ϖ^c·Q かを選び、false が生で出る | levelModulus, chosenModulusSq | 確（下請け） |
| 2-onelift | D-15 | F3 | levelModulus c (b : Bool) の真偽値で法 M か M·Q かを選び、false が何を消すか読めない | levelModulus, twistModulus | 確（下請け） |
| 2-onelift | D-24b | F3,F9 | 名前のない instance が真偽値で上界／下界を選び、大きさの不等式が型クラス探索で出る | HasLogUpper, HasLogBound, le_of_hasLogBound | 確（下請け） |
| 2-upperbound-objects-divisibility | A5 | F1 | 有界な階数が r t、2 n_m、4 n_m の三つの式で書かれている | chosenGroupOrder | 確 |
| 2-upperbound-objects-divisibility | A6 | F1 | LiftChains に 8m、logB/9、x^32 などの大きさの定数が直書きされている | chiMLocal_zpow_ne_one_iff_isChosen, log_chosenGroupOrder_le | 混 |
| 2-upperbound-objects-divisibility | A8a | F1,F3 | HasLogBound に logX/2 + (if u then 2 else −4) が直書きされている | HasLogBound | 確 |
| 2-upperbound-objects-divisibility | D3b | F3 | HasLogBound の u が上界か下界かを選ぶ Bool | HasLogBound | 確 |
| 2-upperbound-objects-divisibility | F8c | F6 | piM を π̄₀π̄₁、piMBar を π₀π₁ と書き、名前の Bar と記号の横棒が逆 | piM, piMBar | 確 |
| 2-upperbound-objects-divisibility | H3d | F9 | chosenGroupOrder の docstring「D.t = 5 r」が定義と合わない | chosenGroupOrder | 混 |
| 2-upperbound-seesaw | B4 | F1 | HasPrimitiveRoot5040 の 5040 がなぜ要るかが主張から読めない | HasPrimitiveRoot5040, HasBoundedOrbit.of_forall, normNegOne | 混 |
| congruences | 15 | F3,F5 | ℓ でない方／ℓ である方の水準素数を選ぶ関数が逆向きに二つあり、意味のない値も返す | offPrimeLevelIndex, levelPrimeIndex, offPrimeChosenPlace | 確 |
| reduction-derivatives | 13a | F3 | HasLogBound は上界と下界を Bool で選び、インスタンスの指数も if u で書かれる | HasLogBound, HasLogUpper, HasLogLower | 確 |
| reduction-derivatives | 13b | F7 | log F のインスタンスの指数に証明の都合（max(99+log logB, …)+1）がそのまま出ている | HasLogBound | 確 |
| reduction-derivatives | 17d | F9 | 素数の「窓」∃ p, p ≡ 1, log p ∈ Icc の仮定が Existence で三度 |  | 確 |
| reduction-derivatives | 24c | F5 | π_M のノルムと非零の補題が複数の場所で重なる | piMBar_mul_star, piM_mul_star, piMBar_mul_conj, coe_piMBar_ne_zero | 確 |
| reduction-derivatives | 24d | F5,F6 | 合同条件の補題が重なり、同じ法を D.cyclotomicConductor とも書く | levelPrime_modEq_one_q₂_sq, levelPrime_modEq_one, dvd_levelPrime_sub_one, N_modE | 確 |
| reduction-derivatives | 24g | F9 | 長い連言の主張（5〜7 個）が並ぶ | eventually_exists_data, reductionRanks_spec, scale_inequalities, shortPairedOrbi | 確 |
| reduction-derivatives | 4a | F5 | AdmissibleFieldBounds の 17 フィールドは Data の不等式フィールドを log で書き直した写し | AdmissibleFieldBounds, Data | 確 |
| reduction-derivatives | 4b | F5 | IsAdmissibleData がレベル素数の三つ組を並べるが、同じ三つ組の IsPrincipalLevelPrime がある | Parameters.IsAdmissibleData, IsPrincipalLevelPrime | 確 |
| reduction-derivatives | 4c | F5,F7 | m の決め方が IsLeast・reductionBinaryRank・Data のフィールドの三通りで書かれている | reductionBinaryRank, binaryPowerIndex_spec, Data.HasFields | 確 |
| reduction-derivatives | 4d | F6,F7 | rankPowerIndex は存在を消す道具で、名前は rank なのに m にも使われる | rankPowerIndex | 確 |
| reduction-derivatives | 5 | F5 | logLevelTarget と logLevelMin は同じ式で、log N の範囲も三度述べられている | logLevelMin, logLevelTarget, logLevelTarget_eq_logLevelMin, log_N_mem_Icc | 確 |
| reduction-derivatives | N2 | F1 | IsLargeScale の 5184・7776 などや Data の 1e12 などの由来が主張から読めない | IsLargeScale, Data | 不明 |
| reduction-derivatives | N3 | F9 | constantBound は性質の違う定数五つの和 | constantBound | 不明 |
| reduction-derivatives | N5 | F7 | placeOfInt は q₁ と素でない整数に単位元を返し、primeSum がそれに頼る | placeOfInt, primeSum | 不明 |
| reduction-derivatives | N7a | F9 | docstring で m を「The rank m」と呼ぶ所がある（ほかでは持ち上げの回数） | HasFields.m_eq | 不明 |
| reduction-derivatives | N7b | F9 | toData の docstring が空行で定義から離れている | toData | 不明 |
| upperbound | 9c | F3 | HasLogBound の u が上界か下界かを真偽値で選んでいる | HasLogBound | 混 |

### T02　重さ・パラメータ・ヤング図形（25 行）

報告ごと：`upperbound` 7、`2-onelift` 4、`reduction-derivatives` 4、`2-congruences-selmer-galoisreps` 3、`2-determinant-auxforms-chain-norms` 3、`2-upperbound-objects-divisibility` 2、`2-appendix-derivatives` 1、`2-spanning-bessel-mainterm` 1

| 報告 | 番号 | 型 | 何が起きているか | 宣言 | 確かさ |
|---|---|---|---|---|---|
| 2-appendix-derivatives | D3 | F1 | x^42 についての不等式が四つ別々の場所で出て、Sharpness が使うのは二つだけ | x_pow_le_lossFactorCount, IsNearWeights | 混 |
| 2-congruences-selmer-galoisreps | 6a | F1,F5 | 主成分の跳びの式 t/2 − ε(λ_q + w_j) が名前なしで 5 回書かれている | map_jumps_sub_eq_map_targetParameter | 確 |
| 2-congruences-selmer-galoisreps | 6b | F5,F8 | 同じ数が切り捨ての D.t / 2 と割り切れる割り算の別の式で書かれる | normalisedJumps | 確 |
| 2-congruences-selmer-galoisreps | 6c | F1 | 跳びのずらし量がそのまま 3 回出て、ひねりの無限型だと書かれていない | mainSummandRep | 確 |
| 2-determinant-auxforms-chain-norms | 候補 11a | F5 | 三連言の _spec とその成分の補題が両方ある | lastPathWeights_spec, isLiftWeight_lastPathColumns, gridWeight_eq_lastPathDetExp | 確 |
| 2-determinant-auxforms-chain-norms | 候補 21 | F7 | lastPathColumns・lastPathDetExp の定義から何のウェイトか読めない | lastPathColumns, lastPathDetExp, columnGaps, columnsFromHalves | 混 |
| 2-determinant-auxforms-chain-norms | 候補 44 | F8,F1 | 最低 K 型の公式が切り捨て引き算と % 2 の式で、名前が中身を言わない | abs_targetParameter_sub_lowestKType_le_and_eq | 確 |
| 2-onelift | A-19j | F6 | 五つの「重さ」の名前が並ぶ | conjHolomorphicWeight, kernelWeight, holomorphicWeight, flatKernelWeight | 確 |
| 2-onelift | A-27 | F1 | kernelWeight などの重さのずらしが指標の重さとして名前でなく数で書かれる | kernelWeight, conjHolomorphicWeight_eq_add_kernelWeight, mul_nStar_le_sum_colsMi | 混 |
| 2-onelift | A-8-8 | F5 | 重さの同じ量 card (DetIndex j τ) が符号違いを含め三通り以上に書かれる | firstFactorCharExp, card_detIndex_add_firstFactorCharExp, kernelWeight | 確 |
| 2-onelift | B-16c | F6 | 一般的な名前 holomorphic weight が特定の重みを指し、重さの名前が多い | flatKernelWeight, holomorphicWeight, antiholomorphicWeight | 確（下請け） |
| 2-spanning-bessel-mainterm | 29 | F6 | 三つの隙間の述語があり、その関係が書かれていない | HCParam.HasLargeGap,HCParam.HasGap,gapThreshold | 混 |
| 2-upperbound-objects-divisibility | A7 | F1 | ブロックの規則の隙間 500 (n + n')³ が仮定に二度直書きされている | IsBlockRule | 混 |
| 2-upperbound-objects-divisibility | F12 | F5,F6 | Y₀ の同じパラメータに paramW と paramY 0 の二つの名前があるように見える | paramW, paramY | 推 |
| reduction-derivatives | 20a | F6 | 重みの添字が整数 i・半整数 s・整数 j の三つの数え方でファイルごとに違う | shiftedWeight, liftWeight, targetParameter, targetParameter_eq | 確 |
| reduction-derivatives | 20b | F6 | 同じ重みを w₀、w_j(σ) と書き、w は有限素点・枠ベクトル・チャージ指数にも使われる |  | 確 |
| reduction-derivatives | 24b | F5 | 重みの値の補題が五か所に重なっている | Data.weight_eq, weight_eq_ite, cast_weight, weight_of_mem | 確 |
| reduction-derivatives | 8a | F1 | x^42 が三つのファイルにくり返し現れ、重みのずれの上限に名前がない | shiftedWeight_mem_Icc | 混 |
| upperbound | 1 | F5 | X_j の重さが (columnCount, lastEntry) と paramX→weightX→liftDiagram の二系統で定義されている | columnCount, lastEntry, paramX, weightX | 確 |
| upperbound | 10 | F6 | 「weight」という語が六つ以上の別のものに使われ、diagramWeight は行の長さ | weight, liftWeight, diagramWeight, gridWeight | 混 |
| upperbound | 11 | F6 | 同じ量の記号（κ_j と w_j、Δ と h、λ^Y と ς など）がファイルごとに違う | liftWeight, gap, halfGap, targetParameter | 確 |
| upperbound | 17 | F5 | 同じ主張の補題が二つある | targetParameter_k_sub_one_add, targetParameter_sub_one_add | 確 |
| upperbound | 18 | F5 | liftWeight の差の補題が、等式一つから出る不等式として五本ある | liftWeight_add, liftWeight_add_gap_le, gap_le_liftWeight_succ | 確 |
| upperbound | 2 | F5,F6 | 「階数の半分 − liftWeight」という指標の重さに名前が無く三通りに書かれている | lastEntry, gridWeight, isLiftWeight_columnCount | 確 |
| upperbound | 3 | F5 | Y_m のパラメータが paramY と sortedParamY、Y_0 が paramY 0 と paramW の二つずつあり、等しいと言う補題が無い | sortedParamY, paramY, paramW | 混 |

### T03　主な量と素数の和（8 行）

報告ごと：`reduction-derivatives` 6、`upperbound` 2

| 報告 | 番号 | 型 | 何が起きているか | 宣言 | 確かさ |
|---|---|---|---|---|---|
| reduction-derivatives | 24e | F5 | 素数和の同じ恒等式が三つの補題に | primeRemainder_eq_sum_posPart, primeRemainder_eq_sum, sum_lambdaKResidueClass_mu | 確 |
| reduction-derivatives | 24f | F1 | 定数 c₁ = (logDerivMean d 1 1).re が名前なしで 4 回現れる | logDerivMean, re_logDerivMean_one | 確 |
| reduction-derivatives | 6a | F5 | divisibilityError は allowedLoss の別名で、三つの補題も言い直し | divisibilityError, allowedLoss | 確 |
| reduction-derivatives | 6b | F9 | 三補題の docstring が「The proof now applies …」という経過の説明で終わっている | divisibilityError | 確 |
| reduction-derivatives | 7 | F1 | 主不等式まわりの誤差が数のままじか書きで、errorUnit を使わず表の誤差も主張に出ない | errorUnit, star_inequality | 混 |
| reduction-derivatives | N4 | F7 | lambdaKSum (r : ℕ) は r = 0 と 1 にだけ使うと docstring にある | lambdaKSum | 不明 |
| upperbound | 6a | F5 | 「主な行にわたる和」という同じ形が gain、chainSize などに名前なしで書かれている | gain, chainSize, mainAmount | 混 |
| upperbound | 6b | F1 | 同じ指数 mainAmount − m·totalRemainder + … が二つの定理にそのまま書かれている | mainAmount, totalRemainder, errorUnit | 確 |

### T04　上界：大きさ（15 行）

報告ごと：`2-upperbound-kernels-elementarydivisors` 10、`upperbound` 3、`2-onelift` 1、`2-upperbound-objects-divisibility` 1

| 報告 | 番号 | 型 | 何が起きているか | 宣言 | 確かさ |
|---|---|---|---|---|---|
| 2-onelift | D-16 | F1 | 核の値の上界が主張に式のまま書かれ、証明でもう一度書かれる | sqrt_weylNormSq_pointKernel_le | 確（下請け） |
| 2-upperbound-kernels-elementarydivisors | 14 | F1 | P.constantBound·(q₁ n + 1)² が 6 か所に書き下されている | constantBound, jetSizeBound, norm_omega_vac_le | 確 |
| 2-upperbound-kernels-elementarydivisors | 15 | F1,F7 | HasConjugateGrowth の定義に積分の計算が閉じる形の (2L+2) が入っている | HasConjugateGrowth | 確 |
| 2-upperbound-kernels-elementarydivisors | 16 | F1 | 多重円板の半径 M^4、上界 exp x₁ などが直書きで、どの因子が効くか読めない | norm_modKernelScale_mul_modKernelStdSpace_le, le_of_hasLogBound | 確 |
| 2-upperbound-kernels-elementarydivisors | 28 | F5,F3 | IsVacuumCombination は IsAdmissibleCombination に univ・0・0・True を入れたものと同じ | IsVacuumCombination, IsAdmissibleCombination | 混 |
| 2-upperbound-kernels-elementarydivisors | 40 | F6,F8 | σ の型が 4 通りで、ノルムを保つ自己同型への取り替えが主張に現れない | HasConjugateGrowth, norm_jet_le_of_isVacuumCombination, normPreservingAut | 確 |
| 2-upperbound-kernels-elementarydivisors | 46 | F9 | norm_jet_translate_le に使われない仮定 _hA があり、使う側がそのために仮定を作っている | norm_jet_translate_le | 確 |
| 2-upperbound-kernels-elementarydivisors | 4h | F7 | 「長さの二乗は整数」が床関数の定義と _spec になっている | archSquaredLength, archSquaredLength_spec | 確 |
| 2-upperbound-kernels-elementarydivisors | 4i | F7 | modKernelScale_spec が ≠ 0 と IsModKernelScale の連言 | modKernelScale_spec | 確 |
| 2-upperbound-kernels-elementarydivisors | 6 | F4,F5,F7 | IsModKernelScale は ∃ c の中身を構造体にしたもので、フィールドは補題の主張の写し | IsModKernelScale, modKernelScale, norm_modKernelScale_mul_modKernelStdSpace_le | 確 |
| 2-upperbound-kernels-elementarydivisors | 7 | F2,F7 | exists_isJetConjugation が ∃ t b L で、b が V によらないことや c の大きさが主張から消えている | exists_isJetConjugation, IsJetConjugation, exists_map_schrodingerOp, norm_map_in | 確 |
| 2-upperbound-objects-divisibility | A8d | F1 | 制限の大きさに exp(x^70 − …) が直書きされている | weylNormSq_restrictToY_le | 確 |
| upperbound | 20 | F4,F1 | IsBranchingMap が同変性・大きさ・張ることを束ね、大きさは x^70 で固定 | IsBranchingMap, branching | 確 |
| upperbound | 22 | F1 | 行の長さの誤差 25·logB、埋め合わせ 32、内訳 23 と 8 が直書きで、rowSlack に大きめの上界が入る | sum_range_jetSize_add_eq, mul_jetSize_sub_mainPrimeSum_sub_le, rowSlack | 混 |
| upperbound | 4 | F1 | 大きさの評価に x^29〜x^99 が直に書かれ段ごとに積み上がり、補題が具体的な指数で固定されている | weylNormSq_restrictedChain_le | 確 |

### T05　上界：整除性（126 行）

報告ごと：`2-upperbound-kernels-elementarydivisors` 50、`2-upperbound-objects-divisibility` 39、`2-appendix-derivatives` 19、`reduction-derivatives` 9、`upperbound` 9

| 報告 | 番号 | 型 | 何が起きているか | 宣言 | 確かさ |
|---|---|---|---|---|---|
| 2-appendix-derivatives | B21 | F3,F2 | 非分裂が chiK ≠ 1 で、ϖ と l が名無しの ∃ | exists_hasNormalForm_jetSeries | 確 |
| 2-appendix-derivatives | B22 | F1,F8 | ③ の主定理の損失の式が二つの定理にじか書きで、同じ説明が二か所にある | norm_jet_minorProd_jetSeries_le, norm_schurJet_jetSeries_le_of_charges | 確 |
| 2-appendix-derivatives | C1 | F7,F1,F4 | predictedDivisibility は γ_p·B − v(π_p)·控除を開いた式で定義され、由来は補題の証明の中 | predictedDivisibility, deductionAt, mul_tsum_deductionAt | 確 |
| 2-appendix-derivatives | C10 | F8,F6 | π_p と「π_p を法とする合同」の書き方がそれぞれ三通り以上 | piPrime, piPrimeInt, reducePiPrime, piPrimeValuation | 確 |
| 2-appendix-derivatives | C11 | F7,F6 | 「e ∈ I についての和」の書き方が三通りで、deductionAt は if … else 0 | deductionAt, partnerExponents, positivePartnerExponents | 混 |
| 2-appendix-derivatives | C13 | F7,F9 | 定義の docstring が存在定理の文で、_spec の docstring は中身を言わない | coveringCongruenceChoice, coveringCongruenceChoice_spec | 混 |
| 2-appendix-derivatives | C15 | F9,F1 | 節の説明と補題の尺度が合わず、尺度の P.d がじか書きで理由が読めない | norm_jet_jetSeries_le_one, norm_jet_jetSeries_le_pow | 混 |
| 2-appendix-derivatives | C16 | F4,F7 | y・g・κ の添字が全部の自然数で、使う範囲は主張の外で決まる | minorProd, minorProd_eq_sum, newDirection, deductionTerm | 混 |
| 2-appendix-derivatives | C17 | F3 | 非分裂の場合分けが補題ごとに四通りの仮定で渡され、判定の軸も二つ | leastFlatDegree, primeNormExponent, partnerExponents | 確 |
| 2-appendix-derivatives | C20 | F6 | 「チャージ」「印」「免除」の語と名前が中身を表していない | IsChargeExponent, fillingCharge | 確 |
| 2-appendix-derivatives | C21e | F9 | 同じ式の説明が docstring に三度あり記号 ₊ と ⁺ が混じる | predictedDivisibility | 確 |
| 2-appendix-derivatives | C3 | F1,F8 | 誤差 card Φ * N^3 * (1 + log_p …) が名前なしで 5 つの主張にあり形が二通り | card_directionVar_le, norm_jet_le_of_isHomogeneous | 確 |
| 2-appendix-derivatives | C4b | F7,F4 | substFactor は HasNormalForm の ∃ W を使わず W を作り直している | normalPrefactor, HasNormalForm.substFactor, substFactor_spec | 確 |
| 2-appendix-derivatives | C6a | F6 | 数え上げの定理が三つあり、名前が結論の形の違いを表していない | norm_jet_minorProd_le_of_isChargeExponent, norm_jet_minorProd_le_of_charges, nor | 確 |
| 2-appendix-derivatives | C6b | F5 | κ に限った弱い仮定の版が、唯一の外の使用者で前提を捨てて使われている | norm_jet_minorProd_le_of_charges, norm_schurJet_jetSeries_le_of_charges | 確 |
| 2-appendix-derivatives | C6c | F6 | IsChargeExponent は e を固定した partner、ほかは pr : ℕ → Φ → Φ | IsChargeExponent | 確 |
| 2-appendix-derivatives | C7 | F1 | c_ϖ と収束半径 p^(-1/(p-1)) が一般の述語 HasNormalForm にじかに入っている | HasNormalForm, norm_pow_succ_div_mul_piPrimeInt | 確 |
| 2-appendix-derivatives | C8 | F6 | 同じ三つの数に文字が三組あり、l・B・n'・c も別の意味で重なる | deductionTerm, coveringCongruenceChoice, predictedDivisibility | 確 |
| 2-appendix-derivatives | C9 | F6 | 「列」「行」「高さ」が図形と行列の両方に使われる | minorProd, CongruenceChoice, cost | 確 |
| 2-upperbound-kernels-elementarydivisors | 1 | F7,F4 | 一つの存在定理が 5 つの定義と _spec にばらされ、定義が証明 h_large を引数に取る | edgeRightIndex, edgeIntegralConditions, edgeAveragingMatrix, edgeConditionData_s | 確 |
| 2-upperbound-kernels-elementarydivisors | 10 | F1 | N n k (ℓ+2) が損失・仮定・次数の三役で 10 回以上書かれ、積の順序も変わる | substitutionOperator_mem | 混 |
| 2-upperbound-kernels-elementarydivisors | 11 | F1 | 主定理の大きさの条件と定数（n^4 ≤ q、5 乗、5Nc₀、3c_div）が丸めた形で書かれている | IsLargeDegree, congruencePrecision, divisorConstant, multinomialExponent | 混 |
| 2-upperbound-kernels-elementarydivisors | 12 | F1,F4 | フロベニウスの輪の定義に根の補題の評価に要る 5 ≤ p^frobExp が入っている | FrobeniusCycle, five_le_P | 確 |
| 2-upperbound-kernels-elementarydivisors | 13 | F1 | 一般の補題に 1/20 が直に書かれ、[1/2, 1]、+2 も同じ系統 | algHom_sub_mem_of_mem_gaussFiltration, HasBoundedIncrements | 混 |
| 2-upperbound-kernels-elementarydivisors | 17 | F1 | ThetaLiftGauge に f N³(1 + log_p …)、(N d)^boxes、N^(2f∣n∣) が直書きされ、③ の誤差を写している | norm_jet_minorProd_jetSeries_le, norm_jet_jetSeries_le_pow | 確 |
| 2-upperbound-kernels-elementarydivisors | 18 | F1,F5 | deepOrder という名前があるのに深い変数の費用の式が 10 か所に書き下されている | deepOrder, exists_le_weight_of_mem_deepForms, divisorConstant | 確 |
| 2-upperbound-kernels-elementarydivisors | 19 | F4 | FrobeniusCycle はフィールド 11 個で、決まる isEven、補助の sqrtPrime、大きさの条件が混ざる | FrobeniusCycle | 確 |
| 2-upperbound-kernels-elementarydivisors | 2 | F4 | IsEdgeCondition は 6 フィールドで、一つは結論の不等式、θ はそこにしか現れない | IsEdgeCondition | 確 |
| 2-upperbound-kernels-elementarydivisors | 20 | F4,F6 | 根 (a, a') と切れ目 r の渡し方が 5 通りある | RootAt, defect_nonpos_of_extreme_term, defectCone, deepIndicator | 確 |
| 2-upperbound-kernels-elementarydivisors | 21 | F4 | IsLargeDegree の 6 フィールドに形の条件と大きさの条件が混ざる | IsLargeDegree | 確 |
| 2-upperbound-kernels-elementarydivisors | 22 | F4 | EdgeCoordinates は 6 フィールドで、docstring の半分は構造体に入っていない対象の説明 | EdgeCoordinates, edgeHeckeOperator | 混 |
| 2-upperbound-kernels-elementarydivisors | 23 | F4 | IsEdgePairing の b' は b から決まる証明用のデータ | IsEdgePairing, edgePairingWeights, nearInverse | 確 |
| 2-upperbound-kernels-elementarydivisors | 24 | F4 | IsAverage はパラメータ 7 個で、三つ目のフィールドが ∀ J と ∀ a の入れ子で書かれている | IsAverage, evalAtOne, invariantAverage_spec | 確 |
| 2-upperbound-kernels-elementarydivisors | 25 | F5,F8 | 単項式・形式・作用の表し方が二系統ずつあり、欠損が三通りに書かれ defect の定義が無い | Exponents, polyAction, letterRep, defectWeight | 確 |
| 2-upperbound-kernels-elementarydivisors | 26 | F5 | 同じ対角行列が w^depth、p^depth、t^depth で別々に定義されている | depthScaling, depthPower, diagonal_pow_depth | 確 |
| 2-upperbound-kernels-elementarydivisors | 27 | F5 | 根の補題が三つの形、「欠損が大きい ⇒ 割り切れる」が五段で、仮定と docstring をくり返す | weight_zeroOrder_mul_card_le, defect_nonpos_of_extreme_term, weight_defectWeight | 確 |
| 2-upperbound-kernels-elementarydivisors | 29 | F5 | 二つの補題の仮定 15 行が同じ | omega_mem_raises_of_schurJet_le, omega_mem_raises_of_jet_minorProd_le | 確 |
| 2-upperbound-kernels-elementarydivisors | 3 | F7 | 「どれか一つ」の選択を三重リストの辞書式順序の最小元にしている | blockExponentKey, firstExceptionalExponent, packingKey, firstPackingTerm | 確 |
| 2-upperbound-kernels-elementarydivisors | 30 | F5,F9 | monomialLattice などは定義だけで使われず、docstring は「安定」と言う | monomialLattice, dividedPowerLattice, dividedPowerCoeff | 確 |
| 2-upperbound-kernels-elementarydivisors | 31 | F5,F8 | q の書き方が T.q、P^N、Nat.card、D.card などの 4 通り | FrobeniusCycle.q | 確 |
| 2-upperbound-kernels-elementarydivisors | 32 | F5,F3 | p_dvd_letterMatrix_of_mem_parahoric が偶数・奇数・まとめの 3 本ある | p_dvd_letterMatrix_of_mem_parahoric | 確 |
| 2-upperbound-kernels-elementarydivisors | 33 | F3,F8 | 標準か双対かの一つの区別が Bool、±1、0/1、if の入れ替えに形を変えて現れる | isEven, deepIndicator, twoBlock, rootVar | 確 |
| 2-upperbound-kernels-elementarydivisors | 34 | F3 | 位置の番号 Fin r × Fin (m+1) が二種類の位置を 0 とそれ以外で押し込んでいる | entryRow, entryCol | 確 |
| 2-upperbound-kernels-elementarydivisors | 35 | F3 | 切り捨ての引き算と max が場合分けの代わりに使われている | adicFiltration, packingRemainder | 確 |
| 2-upperbound-kernels-elementarydivisors | 36 | F6 | P、T、N、L、h、r、τ、d、c、D、b、w の一文字の名前が同じフォルダで別の意味に使われている | P, T, N, L | 確 |
| 2-upperbound-kernels-elementarydivisors | 37 | F6 | 「weight」が 10 通り以上に使われ、copyWeight と entryWeight は同じ重みの二つの式 | defectWeight, copyWeight, entryWeight, adjointWeight | 確 |
| 2-upperbound-kernels-elementarydivisors | 38 | F6 | 同じ二変数に X_s, Y_s と u_s, ū_s、同じ ℤ/N に「文字」と「写し」が使われる | rootVar, varX, varY | 確 |
| 2-upperbound-kernels-elementarydivisors | 39a | F6 | stepanov_count、evalAtOne、edgeRestriction、divisorConstant などの名前が中身と合わない | stepanov_count, evalAtOne, edgeRestriction, divisorConstant | 確 |
| 2-upperbound-kernels-elementarydivisors | 41 | F8 | 重みと閾値が ℕ・ℤ・ℝ を行き来する | rootVector, indexWeight, defectThreshold, divisorConstant | 確 |
| 2-upperbound-kernels-elementarydivisors | 42 | F8 | 体積が volume、volume.real、‖·‖ₑ の三通り、個数が Fintype.card と Nat.card | volume, Fintype.card, Nat.card | 確 |
| 2-upperbound-kernels-elementarydivisors | 43 | F2 | 基底 Q・左逆 R・d が三つの主張で別々に ∃ される | exists_originFunctions_factorization_det_dvd, IsLargeDegree.exists_basis_det_dvd | 確 |
| 2-upperbound-kernels-elementarydivisors | 44 | F2 | 決まっている A = Δρ(u)Δ⁻¹ を ∃ A で述べている | exists_depthScaling_mul_letterRep_eq | 確 |
| 2-upperbound-kernels-elementarydivisors | 45a | F9 | 定義の docstring にもとの存在定理の主張が残っている | signedStepShift, defectShiftInteger, defectSlabDegrees, edgeRightIndex | 確 |
| 2-upperbound-kernels-elementarydivisors | 45b | F9 | docstring が今は無い宣言の名前を参照している | edgeConditionData, exists_isEdgeCondition | 確 |
| 2-upperbound-kernels-elementarydivisors | 45c | F9 | Depth の補助の多項式の docstring から何の多項式かが分からない | interpolationGraph, interpolationMatrix | 確 |
| 2-upperbound-kernels-elementarydivisors | 47 | F9 | elementary_divisors_length は使われていないが、主定理の読み方として先頭に置く候補 | elementary_divisors_length | 確 |
| 2-upperbound-kernels-elementarydivisors | 48 | F9 | 辺の関数の添字が三つの型の間を regroup で行き来し、H が辺に混ぜられている | regroup, edgewise, pairingMap, nearInverse | 確 |
| 2-upperbound-kernels-elementarydivisors | 49 | F9 | 主定理の結論が IsOntoUpToColength と ColengthDvd の二重の言い換えを経て docstring から遠い | valuedIn, IsOntoUpToColength, ColengthDvd | 確 |
| 2-upperbound-kernels-elementarydivisors | 4a | F7 | defectConeShift_spec が 4 連言で、整数ベクトルを言うため同じベクトルを ℤ 値で再定義している | defectShiftInteger, defectConeShift, defectConeShift_spec | 確 |
| 2-upperbound-kernels-elementarydivisors | 4b | F7 | defectSlabDegrees_spec が let D := … で始まる連言 | defectSlabDegrees, defectSlabDegrees_spec | 確 |
| 2-upperbound-kernels-elementarydivisors | 4c | F7 | 行列の定義 defectAverage が証明 2 つを引数に取る | defectAverage, invariantAverage | 確 |
| 2-upperbound-kernels-elementarydivisors | 4d | F7 | edgePairingWeights は組の定義と _spec に分けられている | edgePairingWeights, edgePairingWeights_spec | 確 |
| 2-upperbound-kernels-elementarydivisors | 4e | F7 | adjointWeight は if の定義と let ＋ 2 連言の _spec で、中身は p^{mf}/多項係数 | adjointWeight, adjointWeight_spec | 確 |
| 2-upperbound-kernels-elementarydivisors | 4f | F7 | Depth の補助の多項式などが定義と _spec にされ、GL の元をタクティクで定義している | evenLetterOffset, shallowTranslation, interpolationGraph, deepPowerPolynomial | 混 |
| 2-upperbound-kernels-elementarydivisors | 4g | F7 | 値が使われない定数 permStepDetFactor が定義と _spec になっている | signedStepShift, triangularStep, permStepDetFactor, permStepDetFactor_spec | 確 |
| 2-upperbound-kernels-elementarydivisors | 5 | F7 | allEdgesForms と originFunctions が「分母を払えば」を ∃ m で書いた定義 | allEdgesForms, originFunctions | 確 |
| 2-upperbound-kernels-elementarydivisors | 51 | F9 | positiveStepSet は 4 引数の証明用の集合で、最後の定理には出ない | positiveStepSet, volume_positiveStepSet, sum_indicator_positiveStepSet | 確 |
| 2-upperbound-kernels-elementarydivisors | 8 | F6,F7 | Kernel.raises は「上げる」の名前だが中身は max c 0 倍以下で、max は 0 を元にする細工 | Kernel.raises | 確 |
| 2-upperbound-kernels-elementarydivisors | 9 | F1 | 欠損の閾値が c*、3c*、2c*P^ℓ、3j、3t、4t と段ごとに書かれ、c* = 3kc は丸め | defectThreshold, abs_defect_sub_copyWeight_le | 混 |
| 2-upperbound-objects-divisibility | A1 | F1 | N 進の損失が段ごとに N^(fb) などの具体的な式で書かれ、本当の指数を f b に丸めて積み上げている | schrodingerOpAt_directDatum_mem_raises, norm_gluedFactor_le, gaugeLe_compositeLi | 確 |
| 2-upperbound-objects-divisibility | A2 | F1 | 非分裂の素数での損失 p^(f𝔯t)、ν_p、liftLoss が丸められて積み上がり、差を p のべきで埋めている | pow_mul_pow_choose_two_dvd, mul_le_transferExponent, heckeTransferCoeff | 確 |
| 2-upperbound-objects-divisibility | A3 | F1 | スケールしたヘッケ作用素の余長の定数 12A/(mp)、1/(m² f) が具体化され、12 の出どころが読めない | isLargeDegree_of_le_card, three_mul_divisorConstant_le | 確 |
| 2-upperbound-objects-divisibility | A8e | F1 | upIntegralExponent に sumDegreeOf·(ϱ+1+1) が直書きされている | upIntegralExponent | 確 |
| 2-upperbound-objects-divisibility | A8f | F1 | 27s より上の最小の 3 のべき l₀ や 2^s = m^22 が直書きされている | l₀ | 確 |
| 2-upperbound-objects-divisibility | B1 | F7,F9 | 「定義＋_spec」で、定義の docstring が定理の文のまま | gluedDoubleLiftChainFactor, liftHeckePolynomial, aPlaceOrbit, markedFrobeniusCyc | 確 |
| 2-upperbound-objects-divisibility | B2 | F7 | _spec が 2〜3 個の別々の主張を連言にし、球面性が三回同じ形で入っている | liftHeckePolynomial_spec, heckeTransferCoeff_spec, datumTransfer_spec | 確 |
| 2-upperbound-objects-divisibility | B3a | F7 | 満ちた印や誘導する a-素点を、ラベルやリストの順で先に出る方として選んでいる | cyclotomicPlaceOrder, orderedInducedPrimes, fullMark, inducingAPlace | 確 |
| 2-upperbound-objects-divisibility | B3b | F7 | 最小の非負の代表を if の和で書いている | inducedBetaRepresentative | 確 |
| 2-upperbound-objects-divisibility | B3c | F7 | 整でなければ 0 とする選び方が定義に入っている | integralResidueInput, residueTranslation | 確 |
| 2-upperbound-objects-divisibility | B3d | F7 | upOperator の定義が surjInv で選んだ持ち上げ lastRowColGL に依っている | matrixWithLastRowCol, lastRowColGL, upOperator | 混 |
| 2-upperbound-objects-divisibility | B6a | F7,F2 | IsOntoUpToColength の中に ∃ l ≤ c があり、余長の指数が取り出せない | IsOntoUpToColength | 確 |
| 2-upperbound-objects-divisibility | B6b | F2 | ramified が各 w について ∃ x で定義され、docstring の言い方から遠い | IsSplitLevel.ramified | 確 |
| 2-upperbound-objects-divisibility | C1 | F4 | IsMarked に p だけの条件が入っている | IsMarked | 確 |
| 2-upperbound-objects-divisibility | C2 | F4,F5 | HasExceptionalOrbits は IsExceptional の帰結の束で、大半が独立の補題と同じ内容 | HasExceptionalOrbits, IsExceptional.hasExceptionalOrbits | 確 |
| 2-upperbound-objects-divisibility | C4 | F4,F7 | HeckeEdges は存在の証人の束で、等式に選んだ代表 b.out が入っている | HeckeEdges, nonempty_heckeEdges | 混 |
| 2-upperbound-objects-divisibility | C5 | F4 | 主定理の仮定が 12 個並び、一つの内容を表している | isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle | 確 |
| 2-upperbound-objects-divisibility | C6 | F4 | IsSplitLevel は class だが明示の仮定としても使われている（フィールドの数の一覧） | IsSplitLevel | 確 |
| 2-upperbound-objects-divisibility | D3c | F3 | 偶／奇（𝔩 の側／𝔩̄ の側）が Bool の isEven と if で表されている | FrobeniusCycle.isEven, markedFrobeniusCycle | 確 |
| 2-upperbound-objects-divisibility | D4 | F3 | 無限素点の三分類（Λ を誘導／共役を誘導／どちらでもない）を毎回所属の if で書いている | markedIndices, neighborExponent, neighborCharge, embeddingToward | 確 |
| 2-upperbound-objects-divisibility | D5 | F3,F5 | diag(1,…,1,N) を if i.isLeft で書く同じ式が 4 回ある | diagN, diagPointN | 確 |
| 2-upperbound-objects-divisibility | E2 | F5 | 「ノルムは p^o」「共役と違う」「奇数べきで共役へ」「p は MN を割らない」が何度も述べられる | IsExceptional.q_eq_pow_orderOf, IsExceptional.star_ne, IsMarked.not_dvd_M_mul_N | 確 |
| 2-upperbound-objects-divisibility | E3 | F5,F8 | 素元であることが三つの付値の書き方で述べられている | v_N_eq_exp_neg_one, intValuation_piN, IsMarked.valuation_natCast_eq_exp_neg_one | 確 |
| 2-upperbound-objects-divisibility | E4 | F5,F6 | 「分岐した」が局所と大域の二つの定義で、橋は片方向の含みだけ | IsSplitLevel.ramified, ramifiedSourceForms, mem_ramified_of_mem_ramifiedSourceFo | 確 |
| 2-upperbound-objects-divisibility | E5 | F5,F9 | 直接のデータの条件を付値で書いた補題が 5 つあり、一般論が D の側にある | directDatum_apply, directDatum_ne_zero_iff, lastRowDatum_apply | 確 |
| 2-upperbound-objects-divisibility | E6 | F5 | liftAtN と lift (schrodingerOpAtN …) が同じもので、同じ評価の補題が二つある | liftAtN, schrodingerOpAtN, schrodingerOpAtN_directDatum_mem_raises | 確 |
| 2-upperbound-objects-divisibility | E8d | F5 | algFormRep … が 20 回以上くり返され、5 つ組の仮定が 7 つの定理で同じ | algFormRep, liftKernel, translateDatum, IsWeakChainDatum | 確 |
| 2-upperbound-objects-divisibility | E9b | F5 | LiftLawsModuloN の三つ目の等式は前の二つを等号でつないだもの | mirror_eq_upOperator_direct, upOperator_direct | 確 |
| 2-upperbound-objects-divisibility | F1 | F6 | Λ が IsSplitLevel のインスタンス名と印の付いた素点の集合の両方に使われている | IsSplitLevel, IsMarked | 確 |
| 2-upperbound-objects-divisibility | F2 | F6 | 「印（marked）」が格子、素点の集合、添字の三つの無関係な意味で使われる | IsMarked, markedIndices | 確 |
| 2-upperbound-objects-divisibility | F7 | F6 | 接尾辞 N の意味が揃わず、nonInducedPlaces の名前が中身（誘導された素点の共役）と逆 | liftAtN, diagPointN, nonInducedPlaces, piNPlaces | 確 |
| 2-upperbound-objects-divisibility | G1 | F8 | 損失の指数が ℕ・ℤ・ℝ を行き来し、べきの取り方も実数べき・整数べき・割り算と混ざる | heckeScalingExponent, transferExponent, liftLoss, divisibilityBound | 確 |
| 2-upperbound-objects-divisibility | G2 | F8 | 「p のべきを失う」の表し方がノルム・付値・ゲージ・余長の四通り | GaugeLe, Kernel.raises, ColengthDvd, IsOntoUpToColength | 確 |
| 2-upperbound-objects-divisibility | G4 | F8 | ZMod N の値を局所体で読む変換が入っている | residueOverN, reduction_eq_iff, residueEquiv | 確 |
| 2-upperbound-objects-divisibility | G5 | F8 | 係数の型が ℂˣ、ℂ、embValRing と揃っていない | gluedFactor, gluedDoubleLiftChainFactor, chainTransferCoeff, heckeTransferCoeff | 確 |
| 2-upperbound-objects-divisibility | H3a | F9 | docstring が無い内容を紹介し、空の namespace や空の section が残っている | — | 確 |
| 2-upperbound-objects-divisibility | H3e | F9 | docstring に主張に現れない M が出る | gaugeLe_compositeLift_at_N | 確 |
| 2-upperbound-objects-divisibility | H5 | F9 | 作用素の積が順序を選んだ List Λ の積で書かれている | datumTransfer | 確 |
| 2-upperbound-objects-divisibility | H6 | F2 | HeckeEdges の三つの exists_… は同じ対応を別々に ∃ している可能性がある | exists_schur_eq_symPowMatrix, exists_weylIndex_equiv, exists_schur_eq_map | 推 |
| reduction-derivatives | 10a | F5 | IsChargeExponent は IsExemptPair の h=1 の場合で、定理の一つは同じ条件をじか書き | IsChargeExponent, IsExemptPair, norm_jet_minorProd_le_of_charges | 確 |
| reduction-derivatives | 10b | F6 | 同じ集合が ev／marked／erasedPlaces、同じ指数が w／chargeExp と呼ばれる | IsChargeExponent | 確 |
| reduction-derivatives | 11a | F3 | CongruenceChoice は ℕ→Bool 四つで、合同の種類を Option で選び命題を Bool に落とす | CongruenceChoice, imposes, coveringCongruenceChoice | 確 |
| reduction-derivatives | 11b | F5 | 高さ1の列数などの同じ三つの数が局所定義で三度書かれている | deductionTerm, coveringCongruenceChoice, heightOneColumns, lowColumnCount | 確 |
| reduction-derivatives | 14 | F3 | 分解しない素数の惰性か分岐かが、その都度 if p = d や連言の選言で書かれる | leastFlatDegree, ramified_or_inert, predictedDivisibility, chiK_eq_neg_one_of_ne | 混 |
| reduction-derivatives | 17a | F9 | Y ≡ ∑ z^{q^j} の仮定 hY が名前なしで 5 回くり返される | piPrimeInt, primeNorm | 確 |
| reduction-derivatives | 17b | F9 | rescale ϖ の式と ‖ϖ‖ = p^(-varpiValuation) が名前なしで多数（後者 23 行） | varpiValuation, seriesToCp | 確 |
| reduction-derivatives | 17c | F9,F1 | c_ϖ = ϖ^(p+1)/p と上界 p^(-1/(p-1)) は docstring にあるのに定義がない | HasNormalForm | 確 |
| reduction-derivatives | N7c | F9 | lowColumnCount の docstring が高さ 0 の列も数えると断り、定義が意図より広い | lowColumnCount | 不明 |
| upperbound | 14 | F5,F6 | 相手の場所 (−p^e)τ が partner と placeOfInt の積の二通りに書かれ、「−τ」も partner で表す | partnerTerm, partner, placeOfInt, IsCollision | 混 |
| upperbound | 15a | F1,F4 | divisibilityBound の定義に証明から来る技術的な誤差項が入っている | divisibilityBound | 確 |
| upperbound | 15b | F6 | 「loss」の名前が種類の違う四つの量に付いている | liftLoss, loss, allowedLoss, errorUnit | 確 |
| upperbound | 16 | F4 | IsMarked Λ に Λ ではなく p についての条件が入っている | IsMarked | 確 |
| upperbound | 19 | F7 | 中心の定理が let … ; A ∧ B ∧ C の _spec の形で、定義と性質が別々に置かれている | localSourceModule_spec, tallColumnBoxBound_spec, liftQuotient_spec, aPlaceOrbit_ | 混 |
| upperbound | 25 | F1 | ElementaryDivisors の閾値が小さい定数の積として定義に埋まっている | IsLargeDegree, congruencePrecision, defectThreshold | 混 |
| upperbound | 5 | F1,F6 | D.x^60 が係数の上界と低い列・箱の数の誤差という無関係な二つの意味で使われている | IsWeakChainDatum, lowColumns_le, lowBoxes_le | 確 |
| upperbound | 7a | F3 | 素数の四つの場合分けが三つの定義に別々の if で書かれ、証明でも作り直している | allowedLoss, localSourceExponent, localSourceModule, localSourceModule_spec | 確 |
| upperbound | 7b | F1 | allowedLoss = 2·loss の 2 が素数の種類ごとに別の理由から来るが定義から読めない | allowedLoss, loss | 確 |

### T06　jet・真空・枠・尺度（77 行）

報告ごと：`2-appendix-derivatives` 54、`reduction-derivatives` 23

| 報告 | 番号 | 型 | 何が起きているか | 宣言 | 確かさ |
|---|---|---|---|---|---|
| 2-appendix-derivatives | B1 | F2,F7 | ① の入口が B・F・F'・t を名無しの ∃∀∃ で出し、手前の補題の式と性質が消える | exists_isJetConjugate_translates, IsThetaProduct.isJetConjugate_of_map_taylorAtZ | 混 |
| 2-appendix-derivatives | B10 | F1 | 整性の上界の P.d が「微分の分母」だと主張から読めず、d が二役 | norm_jet_jetSeries_le_pow, pderiv_mem_jetRing | 混 |
| 2-appendix-derivatives | B12 | F1,F7 | 差積の大きさ x^10・x^12 の出どころが読めず、_spec は三つの主張の束 | differentCyclotomicFactor, differentCyclotomicFactor_spec, hasLogBound_deltaE, r | 混 |
| 2-appendix-derivatives | B13 | F6 | deltaE が ϖ とも δ とも呼ばれ、δ・ϖ はほかの意味でも使われる | deltaE | 確 |
| 2-appendix-derivatives | B14 | F6 | 「level」「exponent」「index」が s・δ・e・M に使われる | levelPrime, levelFrame | 確 |
| 2-appendix-derivatives | B15 | F5,F6 | 重複度が関数 m と添字のくり返しの二通りで表される | isTightFrame_zeta_pow, isResolution_resolutionVectors_zeta_pow, IsTightFrame.rep | 確 |
| 2-appendix-derivatives | B16a | F5 | periodFactor の整性の補題が二つで、後者は弱めた成分ごとの版 | norm_periodFactor_mul_conj_le_one, norm_periodFactor_mul_daggerForms_le_one | 混 |
| 2-appendix-derivatives | B16b | F5 | 右辺が同じで前者は後者の一行の系 | norm_iota_periodFactor, norm_iota_vacuumRoot | 混 |
| 2-appendix-derivatives | B16c | F5 | 後者は前者の δ = q₁、N = q₁² の場合 | exists_smul_vac_eq_sum, IsThetaProduct.exists_smul_vacElem_eq_sum | 混 |
| 2-appendix-derivatives | B16d | F5 | Frobenius 元の冪の補題とその特別な場合が並ぶ | smul_eq_iff_exists_frobElem_pow | 混 |
| 2-appendix-derivatives | B16e | F5,F2 | n = f·k と読める二補題で、指数は名無し | exists_chiFin_alpha_pow_mem, exists_vacuumRoot_pow_mem | 混 |
| 2-appendix-derivatives | B17 | F9 | 「面積が ∣Ω∣²√d/2」という仮定が名前なしで 5 回 | exists_isResolutionProduct_of_isTightFrame | 混 |
| 2-appendix-derivatives | B18 | F8 | 周期・尺度・レベルが ℂˣ／ℂ／ℝ、ℕ+／𝓞 K＋ℕ／E を行き来する | cmPeriod, areaScale, periodFactor, jetScale | 確 |
| 2-appendix-derivatives | B19a | F7,F1 | zetaFactorPhase は最小の e を探して ζ^(q₁/4)（= i）で位相を作り、数学が定義から読めない | zetaFactorPhase, zetaFactorPhase_spec | 混 |
| 2-appendix-derivatives | B19b | F7,F1 | zetaCorrection* は i(ζ−1) の冪で、ノルム 1 の書き方も二通り | zetaCorrectionBase, zetaCorrectionUnit, zetaCorrectionUnit_spec | 混 |
| 2-appendix-derivatives | B20 | F7 | 主張の中に代表元の選択 y.out と ∑ᶠ がある | omega_finHeisenbergOp_intVacuum | 確 |
| 2-appendix-derivatives | B23a | F9 | 「a ā = p c、c は p と素」という仮定の組が名前なしで 3 補題に | star_mem_iff_notMem, intValuation_eq_of_mul_star, piM_mul_star_eq_levelPrime_mul | 確 |
| 2-appendix-derivatives | B23b | F2 | 無限素点と有限素点の全単射を名無しの Nonempty で出す | nonempty_infinitePlace_equiv_finPlace | 確 |
| 2-appendix-derivatives | B24a | F9 | docstring がもう無い exists_isTightFrame_coprime を指す | dualResolutionFactor, le_b_of_eq_dualResolutionFactor | 確 |
| 2-appendix-derivatives | B24b | F9 | Scale の冒頭が挙げる補題が Cases にあり Scale にない | norm_conj_piMBar_mul_jetScale_sq, norm_taylorScale_eq_one_of_not_dvd | 確 |
| 2-appendix-derivatives | B24c | F9 | docstring が「Rewritten from …」だけで主張や定義の説明がない | generatorPowerTrace_spec, orbitFrameIndex, lastPairedOrbitIndex | 確 |
| 2-appendix-derivatives | B24d | F9 | docstring は存在の形で、主張は定義済みの対象についての式 | differentCyclotomicFactor_spec, pairedOrbitLength_spec, levelFrame_spec | 確 |
| 2-appendix-derivatives | B24e | F9 | 主張にある第二引数 conj (quadGen d) • 1 が docstring に出てこない | normalizedShift_prod_comp_of_mem_lattice, normalizedShift | 確 |
| 2-appendix-derivatives | B24f | F9 | docstring は「some y among …」、主張は二つの決まった元のどちらか | shortPairedOrbit_spec | 確 |
| 2-appendix-derivatives | B24g | F9 | 主張の途中に (b) の注釈があり (a) がない | vacuumBoundConst_spec | 確 |
| 2-appendix-derivatives | B26 | F1 | h ≤ b への道の粗い上界の数（2^q₀、3s+10、1/100 など）が主張に一つずつ出る | le_b_of_eq_dualResolutionFactor, ceilLogQ₁ | 混 |
| 2-appendix-derivatives | B27a | F1 | 5040 が型クラスと定義の名前に入り、何のためか読めない | towerRoot5040, HasPrimitiveRoot5040 | 不明 |
| 2-appendix-derivatives | B27b | F1 | 結論の法 2^(s+1) の理由が主張から読めない | natCast_eq_neg_one_of_star_eq | 不明 |
| 2-appendix-derivatives | B27e | F3 | 単項式の指数が名無しの三つ組 ℕ × ℕ × ℕ | monomialDeg | 不明 |
| 2-appendix-derivatives | B27f | F3,F7 | 「σ か σ∘共役が K を固定する」の場合分けを dite で定義にしている | normPreservingAut | 不明 |
| 2-appendix-derivatives | B27g | F7,F8 | 切り捨ての定義と「切り捨てても等しい」を仮定つきで言い直す _spec | QuadField.rationalPart, realIntegerCoord, orbitSquaredLength, pairedFrameLength | 不明 |
| 2-appendix-derivatives | B27h | F9 | 定義に @[simp] が付き、補題では展開された形が出る | frobElem | 不明 |
| 2-appendix-derivatives | B2a | F4,F5 | IsThetaProduct の 5 フィールドは IsResolutionProduct の帰結と存在定理の結論を束ねたもの | IsThetaProduct, exists_isThetaProduct, IsResolutionProduct | 確 |
| 2-appendix-derivatives | B2b | F4 | IsVacuumExpansion は枠・F・展開の条件を 6 フィールドに束ね、一か所でだけ使う | IsVacuumExpansion, exists_isVacuumExpansion | 混 |
| 2-appendix-derivatives | B3a | F2 | 式で定義済みの枠 b・w まで 9 個の ∃ で隠している | exists_isVacuumExpansion, squareFrameBase, squareFrameVector | 確 |
| 2-appendix-derivatives | B3b | F2 | ③ へ渡す結論で u = resolutionVectors、m = k*k が ∃ で隠れる | exists_jetSeries_map_eq_thetaProd_pow_mul, resolutionVectors | 混 |
| 2-appendix-derivatives | B3c | F2 | 添字の型 Γ まで ∃ で出し個数だけを等式で言う | exists_smul_vac_eq_sum | 確 |
| 2-appendix-derivatives | B4 | F3,F7 | squareFrameVector_spec は Bool で枠を選び、長さの平方と * 1 が残る | squareFrameVector_spec | 混 |
| 2-appendix-derivatives | B5a | F7,F5 | 組にした軌道の枠の _spec が四段重なり、同じ主張が三度出る | pairedFrameLength_spec, pairedOrbitVector_spec, pairedOrbitLength_spec, shortPai | 確 |
| 2-appendix-derivatives | B5b | F9 | 最上段の連言 5 個のうち 2 個は唯一の使用者で使われない | shortPairedOrbit_spec, levelFrame_spec | 確 |
| 2-appendix-derivatives | B5c | F6 | 同じ選言の向きが二通り（y = 1 ∨ … と 1 = y ∨ …） | unitLinearVector_spec, shortPairedOrbit_spec | 確 |
| 2-appendix-derivatives | B6 | F3,F5 | p での単位ベクトルを選ぶ条件がノルムの不等式の if で二度書かれている | unitLinearVector, levelUnitIndex, HasUnitLinearForm | 混 |
| 2-appendix-derivatives | B7 | F1,F8 | 枠の重複度の下限 6fb（= 3·f·2b）がじか書きで、天井と実数の行き来がある | levelFrameCopies, levelFrame_spec | 確 |
| 2-appendix-derivatives | B8 | F7 | 二元一次不定方程式の解を「最大の a を探す」で定義している | frameRemainder, cyclotomicBlockCount, orbitBlockCount, frameCopies | 確 |
| 2-appendix-derivatives | B9 | F1,F2,F8 | vacuumBoundConst = ⌈sup⌉₊ + 2 と上界 exp(C q₁²) の出どころが主張から読めない | torsionValueBound, vacuumBoundConst, vacuumBoundConst_spec, sq_q₁_pow_card_infin | 確 |
| 2-appendix-derivatives | C12 | F9,F7 | 整な持ち上げ μ と「それが持ち上げである」等式を仮定で渡している | IsResolution.sum_smul_linearSeries, dvd_pow_sub_sum_partner, daggerForms | 確 |
| 2-appendix-derivatives | C18 | F5,F2 | Frobenius 合同が五つの形で述べ直され、そのたびに ∃ と値の表がくり返される | exists_negLogTheta_frobenius_congruence, exists_functional_equation_exponentSeri | 混 |
| 2-appendix-derivatives | C19 | F1 | 数 2 と「n > 2」がじか書き | norm_piPrime_pow_div_le, norm_coeff_exponentSeries_sub_le | 確 |
| 2-appendix-derivatives | C2 | F2 | ϖ と λ が段ごとに別々に ∃ され、単数であることは途中で捨てられる | exists_exponent_tsum, exists_hasNormalForm, exists_hasNormalForm_jetSeries, HasN | 混 |
| 2-appendix-derivatives | C21c | F9 | thetaProd の docstring で CMLattice d の d が 0 でもよい作りが初めて出る | thetaProd, CMLattice | 確 |
| 2-appendix-derivatives | C21d | F9 | partner は p ∣ q₁ のとき恒等写像になるが定義からは読めない | Parameters.partner | 確 |
| 2-appendix-derivatives | C4a | F7 | Exponent に「存在」を消すための定義と _spec が並び、主張が証明の都合の形 | integralCoeffSeries_congruent, integralThetaFactor, classRemainder_spec | 混 |
| 2-appendix-derivatives | C5a | F7,F2 | exists_exponent_tsum は分岐の場合の係数の形（λ/2、λ、2λ）を捨てている | exists_exponent_tsum | 確 |
| 2-appendix-derivatives | C5b | F4 | 分岐の補題が 2 の逆元 half と hY から出るはずの hY_two を引数に取る | exists_seriesToCp_eq_exponentSeries_of_ramified, exists_exponentSeries_tsum_of_r | 混 |
| reduction-derivatives | 12 | F3 | squareFrame* は Bool（p∣q₁ か）で二つの枠を選び、添字に *1 が残る | squareFrameBase, squareFrameIndex, squareFrameVector | 確 |
| reduction-derivatives | 15 | F3 | IsIdOrConjWithSign と frobElem は c から決まる符号を整数 ℤ の別引数で持つ | frobElem, IsIdOrConjWithSign | 確 |
| reduction-derivatives | 16a | F9 | 「y が格子 𝔞₀ に入る」が finiteImage id y ∈ Ô のじか書きで 26 行 | finiteImage | 確 |
| reduction-derivatives | 16b | F9,F5 | 「p の上で整」が IsIntegralAbove・integralAfter・integralAbove の三通り | IsIntegralAbove, integralAfter, integralAbove | 確 |
| reduction-derivatives | 16c | F9 | 「w が p の上にある」が (p : 𝓞 E) ∈ w.asIdeal のじか書きでほぼ全補題の仮定 | w.asIdeal | 確 |
| reduction-derivatives | 18 | F5,F8 | 枠の長さが複素数と自然数で二度定義され、整数に戻す切り捨てが定義に入っている | dualResolutionFactor, pairedOrbitLength, orbitSquaredLength, realIntegerCoord | 混 |
| reduction-derivatives | 19c | F7 | zetaFactorPhase が def … := by classical; … とタクティクで定義されている | zetaFactorPhase | 確 |
| reduction-derivatives | 19d | F7 | vacuumBoundConst の +2、_spec が後の IsVacuumScale の中身を書き出した ∃ | vacuumBoundConst, vacuumBoundConst_spec, IsVacuumScale | 確 |
| reduction-derivatives | 1a | F5 | 枠のベクトルの一次形式「定数×conj(Φ_τ(w))」が少なくとも五つの形で別々に定義されている | resolutionFormCoeff, zetaLinearSeries, dagger_resolutionVectors, Parameters.reso | 混 |
| reduction-derivatives | 1b | F5 | 平行移動の点も zetaCoord・resolutionShift・じか書きの三通りで書かれている | zetaCoord, resolutionShift, IsVacuumExpansion.jetSeries_eq_prod | 確 |
| reduction-derivatives | 2 | F5,F4 | 「テータ関数が枠に沿った積になる」構造体が三つあり、同じ形のフィールドを持つ | IsThetaProduct, IsResolutionProduct, IsVacuumExpansion | 混 |
| reduction-derivatives | 21a | F6 | 枠の定数 M が length・frame bound・factor と呼ばれ、tight frame と resolution の呼び分けもずれる | IsTightFrame, IsResolution, dualResolutionFactor | 確 |
| reduction-derivatives | 21b | F6 | 尺度が areaScale・periodFactor・jetScale・taylorScale・vacuumScale などに散らばる | areaScale, periodFactor, jetScale, taylorScale | 確 |
| reduction-derivatives | 21c | F6 | vacuumRoot が docstring で s₀ と呼ばれ、s・s_∞・s_fin と紛れる | vacuumRoot | 確 |
| reduction-derivatives | 22a | F5 | integralCoeffSeries と integralCoefficients は同じ作りで、整性の証明の渡し方だけ違う | integralCoeffSeries, integralCoefficients | 確 |
| reduction-derivatives | 22b | F5 | 「g(∑cz) の変数を a 倍する」が三通りの補題で述べられる | rescale_subst_linearSeries_eq_subst_smul, rescale_subst_linearSeries, rescale_su | 混 |
| reduction-derivatives | 22c | F5 | 結論が同じで μ の整性の書き方だけ違う二補題 | rescale_mem_range_of_mem_multiSeriesRing, rescale_mem_range_seriesToCp_of_mem_mu | 混 |
| reduction-derivatives | 22d | F5 | 同じ上界で、前者は後者の特別な場合 | norm_gal_intVacuum_le, norm_ringEquiv_intVacuum_le | 混 |
| reduction-derivatives | 22e | F5 | ほぼ同じ jet の整性の補題が二つ | norm_jet_jetSeries_le_one, norm_jet_jetSeries_le_pow | 混 |
| reduction-derivatives | 22f | F5 | weilData_j_eq が rfl なので同じ主張の二補題 | v_neg_inv_sqrtNegDInE_mul_alpha_mul_star, v_weilData_j_mul_alpha_mul_star | 確 |
| reduction-derivatives | 23 | F5 | 相対差積の主張が束ねた形と射影・特殊化で重なり、同じ式が主張に 8 回 | differentIdeal_eq_span_and_adjoin_eq_top, relDifferent_spec, relDifferentGen_dvd | 確 |
| reduction-derivatives | 3 | F6 | resolutionVectors という同じ名前が、添字も割る数も違う二つの定義に使われている | New.resolutionVectors, New.Data.resolutionVectors | 確 |
| reduction-derivatives | N6 | F5 | ChosenPlace は IsChosen を使わず中身を書き出している | ChosenPlace, IsChosen | 不明 |

### T07　④ と試験形式（51 行）

報告ごと：`2-appendix-derivatives` 38、`2-onelift` 8、`reduction-derivatives` 4、`congruences` 1

| 報告 | 番号 | 型 | 何が起きているか | 宣言 | 確かさ |
|---|---|---|---|---|---|
| 2-appendix-derivatives | D1 | F1 | 12 と 6 が数のまま型・主張に入り、6 のうち 1 個は詰め物、12 は OneLift まで伝わる | LeastValLE, twelveSpace, twelveTaylor, exists_scaledThetaProd_mem_mul_eq_one | 混 |
| 2-appendix-derivatives | D10 | F4 | IsNearPair は p = d を許すが実際は惰性だけで、補題の h_nonsplit は余分 | IsNearPair, IsNearPair.inert_and_odd, exponent_unique | 混 |
| 2-appendix-derivatives | D11 | F6 | near・b・k・c・e・j・l・γ・ν・δ・κ・loss・scale などが Sharpness の中で別の意味 | IsNearPair, IsNearWeights | 確 |
| 2-appendix-derivatives | D12a | F8 | 階数 1 の変数の型が Φ × Unit で、主定理だけ Φ → ℕ と書き証明で直す | IsNearWeights | 確 |
| 2-appendix-derivatives | D12b | F8 | 重み・次数・padicValNat を ℕ→ℝ に写して比べ、自然数の引き算と割り算で切り捨てる | lossFactorCount, partnerMinTerm | 確 |
| 2-appendix-derivatives | D12c | F8 | docstring は付値、主張はノルムで書かれ向きが違う | norm_coeff_formalParam_of_eq_primeNorm_pow | 確 |
| 2-appendix-derivatives | D13 | F5,F4 | ④ の主定理の仮定は IsNearWeights と同じ内容のじか書きで、補助の定理は上半分だけ | IsNearWeights, norm_map_mul_intVacuum_le | 混 |
| 2-appendix-derivatives | D14 | F2 | F とその三つの性質が名無しの束で受け渡され、IsResolutionProduct の情報が潰れる | exists_integral_isThetaFunction_twelveTaylor_eq, exists_norm_le_norm_indicatorDa | 確 |
| 2-appendix-derivatives | D15a | F5 | 連言の補題とその射影、フィールドの書き直しが並ぶ | IsNearPair.inert_and_odd, inert, odd, pow_mul_mem | 確 |
| 2-appendix-derivatives | D15b | F5 | 前者は後者と constantCoeff_thetaProd から出る形 | isLowestTerm_thetaProd, isLowestTerm_zero_one | 確 |
| 2-appendix-derivatives | D15c | F5 | 一行の系が別の補題として並ぶ | norm_taylorScale_eq_one_of_not_dvd, norm_taylorScale | 確 |
| 2-appendix-derivatives | D15d | F5 | ほぼ同じ損の補題の組 | padicValNat_factorial_lossFactorCount_le, lossFactorCount_div_sub_one_le | 確 |
| 2-appendix-derivatives | D15e | F5 | Couplings の結論を Data の言葉で言い直した定理 | leastValLE_six_of_isNearPair, leastValLE_six_of_isCouplingFamily | 確 |
| 2-appendix-derivatives | D15f | F5 | 二つの場合の「結合の次数の和は l 以下」が別々の補題 | powerDegree_add_partnerDegree_le_of_isNearPair, powerDegree_add_partnerDegree_le | 確 |
| 2-appendix-derivatives | D16 | F9,F5 | ④ の目標 S_p は UpperBound で定義され、③ の予測と結ぶ主張が Derivatives に無い | localPrimeSumTotal, predictedDivisibility, mul_sum_weight_sub_localPrimeSumTotal | 混 |
| 2-appendix-derivatives | D17 | F2,F7 | 法 𝔪 が「イデアルが (π_M) のもの全部」について条件つきで量化される | indicatorDatum, Modulus | 混 |
| 2-appendix-derivatives | D18a | F9 | 存在しない名前を指す docstring 3 か所と自分を指す 1 か所 | exists_scaledThetaProd_mul_eq_one | 確 |
| 2-appendix-derivatives | D18b | F9 | 冒頭の説明のすぐ後に同じ題の節の説明がもう一つある |  | 確 |
| 2-appendix-derivatives | D18c | F9 | docstring は集合 T、主張はリスト L | iteratedDeriv_spec | 確 |
| 2-appendix-derivatives | D18d | F9 | docstring と主張で同じ値を別の形（2b/p^n/2/2^e）で書く | partnerMinTerm_add_le | 確 |
| 2-appendix-derivatives | D18e | F9 | 左辺は l に依らず、docstring の比較が主張に出ない | error_le_padicValNat_lossProduct | 確 |
| 2-appendix-derivatives | D18f | F9 | docstring で m を rank と呼ぶ（ほかでは持ち上げの回数） | CriticalPair | 確 |
| 2-appendix-derivatives | D18g | F9 | docstring の末尾が「Rewritten using …」という証明の経過 | leastValLE_twelve_localPrimeSumTotal_of_le | 確 |
| 2-appendix-derivatives | D18i | F9 | docstring のない補題が並ぶ |  | 確 |
| 2-appendix-derivatives | D2a | F2 | ④ の主定理の t は式で決まっているのに ∃ で、中身が主張から読めない | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff | 確 |
| 2-appendix-derivatives | D2b | F1 | B_τ^2 の 2 は一つの場合から来て、ほかの場合を .mono で 2 に揃えている | leastValLE_twelve, padicValNat_factorial_sub_min_le | 確 |
| 2-appendix-derivatives | D2c | F1 | 上界 exp(f m b / k) の勘定が証明の中の自動比較にあり内訳が見えない | norm_map_mul_intVacuum_le | 確 |
| 2-appendix-derivatives | D4a | F7,F5 | 「最小の付値」は定義されず ∃ の述語で、OneCurve の同種の量は sSup で定義 | LeastValLE, maxDerivNorm | 確 |
| 2-appendix-derivatives | D4b | F9 | 主張は v(l!) を右辺に移した形で、r が 3〜4 行の式になる | leastValLE_twelve, leastValLE_six_of_isCouplingFamily | 確 |
| 2-appendix-derivatives | D5a | F2,F4 | 六つの δ の ∃ の結論のうち二つは全ての δ で成り立ち、使う側が捨てる | exists_scaledThetaProd_mem_mul_eq_one | 確 |
| 2-appendix-derivatives | D5b | F5 | 同じ δ を Couplings で ℂ_p 値としてもう一度 ∃ し、p だけで決まることが見えない | exists_prod_rescale_rescale_thetaProd_eq | 確 |
| 2-appendix-derivatives | D5c | F9 | docstring が存在しない名前と自分自身を指す | scaledThetaProdInverse, scaledThetaProd_mul_inverse, scaledThetaProdInverse_mem | 確 |
| 2-appendix-derivatives | D6 | F1 | Legendre の誤差と損の勘定（3f(log b+2)、⌈6b/k⌉ など）が数のまま主張に並ぶ | lossFactorCount, partnerMinSum_le, error_le_padicValNat_lossProduct | 混 |
| 2-appendix-derivatives | D7a | F6,F5 | 三つの場合の定理の名前・仮定・損がそろっていない | leastValLE_twelve_of_split, leastValLE_twelve_of_lt, leastValLE_twelve_localPrim | 確 |
| 2-appendix-derivatives | D7b | F3 | 場合分けが尽くされる根拠が証明の中にあり主張から読めない | leastValLE_twelve, nat_le_of_hasLogBound, thirteen_le_of_chiK_ne_one | 確 |
| 2-appendix-derivatives | D7c | F7 | 近い指数を「最小の添字、無ければ 0」で作り、手前の補題がそれに合わせた仮定を取る | leastValLE_twelve_localPrimeSumTotal_of_le, gammaPrime_mul_degree_sub_le_localPr | 確 |
| 2-appendix-derivatives | D8 | F7 | Couplings の「存在を消す」定義 5 個と let 始まりの _spec、リストで微分の順序を持つ | constantUnit, logDerivative, iteratedDeriv, copyDeriv | 確 |
| 2-appendix-derivatives | D9 | F9,F5 | 惰性の正規形の仮定の束が 2 定理で 7 行ずつ、docstring が 15 行ずつくり返される | leastValLE_partnerDegree_of_isCouplingFamily, leastValLE_six_of_isCouplingFamily | 混 |
| 2-onelift | A-19i | F6,F9 | ファイル名 TestedForms に試験形式の構成がなく、別の名前空間の定義が置かれる | IsTestForm, Selmer.DenominatorLe | 確 |
| 2-onelift | A-28 | F7 | 点形式が存在定理の choose で取った pointLift を使う | IsPointLift, exists_isPointLift, pointLift, pointForm | 混 |
| 2-onelift | A-8-6 | F5 | 点形式まわりの補題が同じ形の三つ組で、データも三通りに書かれる | classForm, pointForm, normalizedDescent_classForm, residueBlockDatum | 確 |
| 2-onelift | A-8-7 | F5 | adjointHeckePolyOnForms と同じ式が別の補題の右辺に生で書かれる | adjointHeckePolyOnForms, innerAt_heckePolyOnForms | 確 |
| 2-onelift | D-12d | F7 | monomialKernelTestForm_spec が内積の公式と IsTestForm の連言 | monomialKernelTestForm_spec | 確（下請け） |
| 2-onelift | D-18 | F7 | 仮定 h_fix が全ての標数 0 の体上の GL の族で全称化された証明の都合の形 | isTestForm_trivialLiftClassSum_pointForm, integralWeylCoefficients | 混（下請け） |
| 2-onelift | D-21 | F2 | 鳩の巣で z・χ・φ を ∃ で選び、元の直交関係の等式が主張になっていない | exists_norm_le_norm_twisted_classSum, exists_mul_eq_norm_map_le_norm_map_mul | 推（下請け） |
| 2-onelift | D-3 | F1,F4,F7 | ブロック 12・4・4・2z−20 が型と主張に直書きで、z ≥ 10 が card = 2z に隠れている | RankOneIndex, monomialKernelTestForm, monomialKernelTestForm_spec, IsMainPair | 確（下請け） |
| congruences | 20a | F5 | 偽の持ち上げの空間が DenominatorLe と IsTestForm で二通りに指定されている | IsTestForm, DenominatorLe, IsOrthogonalToFalseLifts | 混 |
| reduction-derivatives | 22g | F5 | どちらも「六つの尺度をかけた写しの積が単数」の二補題 | exists_prod_rescale_rescale_thetaProd_eq, exists_scaledThetaProd_mem_mul_eq_one | 混 |
| reduction-derivatives | 8b | F5,F8 | IsNearWeights があるのに最終定理の仮定は添字の型の違いで同じ条件をじか書き | IsNearWeights, exists_rpow_neg_localPrimeSumTotal_le_norm_coeff | 確 |
| reduction-derivatives | 9 | F1 | 12 個と 6 個の写しが数のまま型と主張に入り、LeastValLE の n は使う側で固定 | twelveSpace, twelveTaylor, LeastValLE | 混 |
| reduction-derivatives | N8 | F5 | partner があるのに NearPairs では placeOfInt (-p^e) * σ とじか書き | Parameters.partner, placeOfInt | 不明 |

### T08　上の鎖・シーソー・ポアンカレ写像（69 行）

報告ごと：`2-upperbound-seesaw` 57、`2-upperbound-objects-divisibility` 7、`upperbound` 3、`reduction-derivatives` 2

| 報告 | 番号 | 型 | 何が起きているか | 宣言 | 確かさ |
|---|---|---|---|---|---|
| 2-upperbound-objects-divisibility | A4 | F1 | 鎖のデータの大きさ M^(3fmn_m²)、N^(fmn_m)、exp(x^60) が直書きで、上界が緩いように見える | IsChainDatum, IsWeakChainDatum, card_gluingClasses_le, gluingClassCoeffs_spec | 混 |
| 2-upperbound-objects-divisibility | B3f | F7 | chosenEquiv が Nonempty の .some、classPoints が代表の out で決まる | chosenEquiv, classPoints | 確 |
| 2-upperbound-objects-divisibility | B3g | F7 | levelTrace が剰余類の代表 q.out についての和で定義されている | Form.levelTrace | 確 |
| 2-upperbound-objects-divisibility | B5 | F7,F5 | 不変性の定義がすべての線形写像 β で試す形で、テンソルの等式の形と二つある | IsJointlyInvariant, isJointlyInvariant_of_plainTensor | 確 |
| 2-upperbound-objects-divisibility | E1 | F5 | 鎖の作り方が 7 通りあり、それに応じて同じ内容の補題が並ぶ | chain, TensorChain.lift, doubleLiftChain, compositeLift | 確 |
| 2-upperbound-objects-divisibility | F8a | F6 | 持ち上げの添字が ファイルごとに一つずれて呼ばれる | liftKernel, liftY | 確 |
| 2-upperbound-objects-divisibility | H1 | F9 | 添字が ℕ 全体で m より先はごみ、二重持ち上げの添字が書き分けられて橋が要る | Translations, chain, restrictToYOfEq, compUpTo | 確 |
| 2-upperbound-seesaw | A1 | F2,F7 | 主定理の c:ℂˣ は非零を示して得たものでなく、定数が 0 なら等式は 0 = 0 になる | seesaw_identity, normUnit, vacuumProjectionScale | 確 |
| 2-upperbound-seesaw | A2 | F1 | IsChainDatum の大きさ M^(3f m n_m²) は B^4、B^(2m)、B^m の積から来るが名前が無い | IsChainDatum, residueMatrixCount, normUnit_smul | 確 |
| 2-upperbound-seesaw | A3 | F7,F3 | Ω_j が .choose で取った集合で 0 段だけ別扱い、選び方によらないことが主張されていない | cutPoints, cutMultiplicity, seesawDatum, evaluatedTensor | 確 |
| 2-upperbound-seesaw | A4a | F4,F7 | IsStageCut の「m は q のべきを割る」が証明の都合の指数 divisorPowerExponent で書かれている | IsStageCut, divisorPowerExponent | 確 |
| 2-upperbound-seesaw | A4b | F1 | IsStageCut の界で q の指数が段の番号 j そのものとして現れる | IsStageCut, HasBoundedOrbit | 確 |
| 2-upperbound-seesaw | A5 | F6 | unfoldStage k が 𝒲_{k+1} で添字がずれ、「On」の意味が名前から読めない | unfoldStage, unfoldStageOn, unfoldedPeriod | 確 |
| 2-upperbound-seesaw | A6 | F7,F9 | 外側の変数を ℕ 全体の組で持ち、update と「m 番目は 1」で調整している | lowerChainCutScale_spec, cutSum, unfoldStageOn_update | 確 |
| 2-upperbound-seesaw | A7 | F2 | 名無しの定数・線形形式・Fock ベクトルが段ごとに ∃ され、正体は証明の中にしかない | exists_integral_constTermAtStringMap_mul_eq, exists_lowerChainUpTo_poincareAt_eq | 確 |
| 2-upperbound-seesaw | A8a | F6,F7 | …Scale の _spec が実は主定理級の主張なのに「定数の性質」の名前になっている | gluedVacuumScale_spec, evaluatedDatumScale_spec, lowerChainCutScale_spec, gluedV | 確 |
| 2-upperbound-seesaw | A8b | F7 | vacuumProjectionScale は定数を内積の比で取り出す式で、意味も「≠ 0」も失われる | vacuumProjectionScale, evaluationScale | 確 |
| 2-upperbound-seesaw | A8c | F7 | β によらないはずの lowerChainCutScale が cutoff β つきで定義されている | lowerChainCutScale, stageCutoffs_exist | 推 |
| 2-upperbound-seesaw | B1a | F1 | residueMatrixCount とそのべき（^4、^k、^(2ϱ+2)、^(2m)）が当てはめの所に直に書かれている | residueMatrixCount | 確 |
| 2-upperbound-seesaw | B1b | F9 | 行列の数 residueMatrixCount が辺の組の評価のファイル末尾にあり、使うのは Cut 以降 | residueMatrixCount | 確 |
| 2-upperbound-seesaw | B5a | F1,F6 | 段の数が 2ϱ+1、2ϱ+2、D.m、M と書き分けられ、m に等しい M を取る写像が三つある | lt_m_of_le, restrictToFormY, lastGrading | 確 |
| 2-upperbound-seesaw | B5b | F5 | 同じ写像が代数的形式版と保型形式版で二つある | lowerChain_eq_of_lowerChainUpTo_eq, restrictToFormY | 確 |
| 2-upperbound-seesaw | B6 | F1 | 一組の評価の分母 Nat.card(…⧸span{β}) が IsAdmissibleEval の定義に直書きされている | IsAdmissibleEval, card_awayLatticeQuotient_dvd, evaluationScale | 確 |
| 2-upperbound-seesaw | B7a | F1 | 位相 semichar の 2 乗が直に書かれている | semichar, finHeisenbergOp_vacElem_eq_smul_arrowTensor | 確 |
| 2-upperbound-seesaw | B7d | F1 | 剰余環の個数の上界の式が直に書かれている | card_residueRing_pi_dvd | 確 |
| 2-upperbound-seesaw | B7e | F3 | 中の組と最後の組の区別が s'' = s' − 1 の切り捨ての引き算に隠れている | HasConsecutiveStrings | 確 |
| 2-upperbound-seesaw | B7f | F5 | 「q の外の素点」の集合が約 20 か所に直書きされている | placesAwayFrom | 確 |
| 2-upperbound-seesaw | C1 | F3,F4 | IsAdmissibleCombination が大きさの界の有無を p:Prop で切り替え、位置引数が 6 つ | IsAdmissibleCombination, IsAdmissibleCoeffs | 確 |
| 2-upperbound-seesaw | C2 | F3 | 「0 か 1 の冪根」が ζ = 0 ∨ IsOfFinOrder ζ と書かれている | IsOfFinOrder | 確 |
| 2-upperbound-seesaw | C3 | F3,F5 | 中の組／最後の組／範囲外を if で選ぶ同じ三分岐が二か所にある | doubleLiftEvalY, evaluatedDatumScale | 確 |
| 2-upperbound-seesaw | C4 | F3 | 組の種類が型引数 q = Unit/Empty、X'' = X₀/X₀⊕Unit で表されている | DoubleLiftData, middleDoubleLift, lastDoubleLift | 確 |
| 2-upperbound-seesaw | C6 | F6 | selfOrConj の名前が意味（V⁻ 側は β、V'' 側は β̄）を表さない | selfOrConj | 確 |
| 2-upperbound-seesaw | C7 | F3 | coverMultiplicity は無限なら 0 で、「有限かつ正」を一つの数で表している | coverMultiplicity, IsStageCut.ne_zero_of_hasBoundedOrbit | 混 |
| 2-upperbound-seesaw | C8 | F7 | 添字の並べ方 rows cols と証明 hr hc hn が定義と主張の引数に出ている | zeroTermFinLatticeComponent, zeroTermFinVacuumComponents | 確 |
| 2-upperbound-seesaw | D1 | F4 | DoubleLiftData に選ぶもの・条件・ほかから決まるものが混ざっている | DoubleLiftData, GradeZeroPart, HasConsecutiveStrings | 混 |
| 2-upperbound-seesaw | D2 | F4,F6 | IsScalingAtM の 6 フィールドに β,δ だけの条件と κ の条件が混ざり、名前も合わない | IsScalingAtM, isScalingAtM_one, lastScaling | 確 |
| 2-upperbound-seesaw | D3 | F4 | IsNeighbourVector の一番目 δ·c = c は x の出ない台の条件 | IsNeighbourVector | 混 |
| 2-upperbound-seesaw | D4 | F4,F5 | 重なる条件の IsSplitSquarefree と IsSplitLevel がいつも組で現れ、docstring が繰り返される | IsSplitSquarefree, IsSplitLevel, IsScalingAtM | 確 |
| 2-upperbound-seesaw | D5 | F4 | IsAdmissibleEval が長い ∀ の主張で、引数 d と C はいつも同じ値 | IsAdmissibleEval, selfOrConj, evaluationScale | 確 |
| 2-upperbound-seesaw | D6 | F9 | gradingY の証明の引数 hk が既定値つきで、書き方が使う所で変わる | gradingY | 確 |
| 2-upperbound-seesaw | E10 | F5 | 代数的形式版と保型形式版で同じ二つの写像が二組ある | restrictToFormY, restrictToYOfEq, lowerChain, lowerChainUpTo | 確 |
| 2-upperbound-seesaw | E11 | F9 | translations の補題が三つのファイルに散っている | translations, weightedTranslations | 確 |
| 2-upperbound-seesaw | E12 | F8 | β = piM が algebraMap の形とキャストの形の二通りに書かれ、同じ主張の中で混ざる | piM | 確 |
| 2-upperbound-seesaw | E4 | F5 | 二つの辺と一つの空間の対応が向きごとに別名で定義され、逆である補題が無い | neighbourFirstTranslation, arrowTranslation, neighbourTranslationPhase, arrowTra | 確 |
| 2-upperbound-seesaw | E5 | F5 | neighbourVacuumSum と同じ和が直書きされている | neighbourVacuumSum, exists_zeroTermFin_splitting_vacElem_eq_sum | 確 |
| 2-upperbound-seesaw | E6 | F5 | 「N の上の部分／外の部分」の同じ分解に名前が二組ある | translationAtPlaces, translationAway, awayRemainder_mem, awayRemainderClass | 確 |
| 2-upperbound-seesaw | E7 | F5,F7 | 存在の形と _spec の形の補題が両方残っている組がある | exists_sub_orthogonal_of_zeroTermFin_ne_zero, zeroTermFinLatticeComponent_spec,  | 確 |
| 2-upperbound-seesaw | E8 | F5 | gluedFrameRows と gradeZeroRows はどちらも枠の X⊕Unit に当たる行で、一致するはず | gluedFrameRows, gradeZeroRows | 混 |
| 2-upperbound-seesaw | F1' | F6 | q、p、M、m、s、β、κ、a、D、R、ξ、t、N などの文字が別々の意味で使われている | q, p, M, m | 確 |
| 2-upperbound-seesaw | F2' | F6 | level、cut、glue、translations、datum、zero term、stage などの語が別の意味で使われている | IsStageCut, IsCutoff, gluedGram, doubleLiftGluing | 確 |
| 2-upperbound-seesaw | F3' | F6 | 名前が中身を表さない宣言やファイル名（Sandwich、Frequency）がある | kroneckerOne, latticeUnitary, starResidueClass, stackedDifference | 確 |
| 2-upperbound-seesaw | F4' | F9 | EdgePairEvaluation などの一つのファイルに別の主題が入っている | gradingY, twistIdele | 確 |
| 2-upperbound-seesaw | G1 | F7 | 数学の主張が定義した成分の性質の連言 _spec になっているものが 25 個ある | translationAway_spec, neighbourTranslationPhase_spec, neighbourCosetRep_spec | 確 |
| 2-upperbound-seesaw | G2 | F7 | zeroTermFin などの定義が .choose に依り、選び方によらないことが主張されていない | zeroTermFin, neighbourCosetRep, seesawConst | 混 |
| 2-upperbound-seesaw | G3 | F7 | divisorPowerExponent は存在を証明の都合の指数に置き換えたもの（A4 と同じ） | divisorPowerExponent | 確 |
| 2-upperbound-seesaw | H1 | F8 | 大きさ B が ℝ で、実際の値は自然数なので絶対値が付いて回る | IsAdmissibleCoeffs, residueMatrixCount | 混 |
| 2-upperbound-seesaw | H2 | F8 | 重複度が ℕ → NNReal → ℂ、cutoff が ENNReal、ψ が NNReal と型を行き来する | coverMultiplicity, cutSumAt, IsCutoff | 確 |
| 2-upperbound-seesaw | H4 | F8 | N が E の元と自然数の両方で使われ暗黙のキャストが入る | Grading, gradingY, gluedGram | 確 |
| 2-upperbound-seesaw | I1 | F9 | docstring が定義でなく定理を述べ、存在しない宣言や自分自身だけを指している | starResidueClass, neighbourResidues, neighbourTranslationPhase | 確 |
| 2-upperbound-seesaw | I2 | F9 | docstring が「定数が存在する」と言うが主張は具体的な定数の等式、などの小さなずれ | IsAdmissibleEval, cutIntegral_spec, seesaw_identity | 確 |
| 2-upperbound-seesaw | I3 | F2,F4 | テータの積の定数 z が定理ではなく仮定 hz、hθ として渡されている | arrowProduct | 混 |
| 2-upperbound-seesaw | I4 | F9 | 支持の補題の二つの述語 HasLatticeBounds と HasBoundedOrbit の関係が主張から読みにくい | hasLatticeBounds_of_unfoldStage_ne_zero, HasLatticeBounds, HasBoundedOrbit | 混 |
| 2-upperbound-seesaw | I5 | F9 | IsScalingAtM などの証明を引数に取る定義が多く、和の添字の型が証明項に依存する | neighbourLattice, AwayLatticeQuotient, evaluationScale | 確 |
| 2-upperbound-seesaw | I6 | F9 | lastGrading が構造体を等式 e ▸ で移して定義している | lastGrading | 確 |
| reduction-derivatives | 24a | F5 | enough_forms は前の補題に 0 < targetDim を足しただけ | exists_le_finrank_iSup_range_normalizedPoincare, enough_forms | 確 |
| reduction-derivatives | N1 | F5 | Poincaré 写像がスカラー違いの五段になっている | scaledInclusion, projectedPoincare, normalizedPoincare, goodPoincare | 確 |
| upperbound | 12 | F6,F9 | m が D.m、2ϱ+2、「m に等しい M」の三通りで書かれ、型を合わせる定義が三つある | restrictToYOfEq, chainOfTensor, restrictToFormY, lastGrading | 混 |
| upperbound | 13 | F5 | 鎖を作る定義が多く、互いの関係が定義から読めない | chain, restrictedChain, compositeLift, lowerChainAtLevel | 確 |
| upperbound | 8 | F4,F5 | IsChainDatum と IsWeakChainDatum の違いが位置引数と別々の不変性の定義に散らばっている | IsChainDatum, IsWeakChainDatum, IsAdmissibleCoeffs | 確 |

### T09　下の鎖・三角形・補助の形式（77 行）

報告ごと：`2-determinant-auxforms-chain-norms` 56、`determinant-onelift` 13、`2-upperbound-objects-divisibility` 5、`upperbound` 3

| 報告 | 番号 | 型 | 何が起きているか | 宣言 | 確かさ |
|---|---|---|---|---|---|
| 2-determinant-auxforms-chain-norms | 候補 1 | F2,F5 | 同じ定数 c・道のデータ Ψ・β が段ごとに別々の ∃ で出し直されている | exists_squareLaw_grid_hasAbsUpToNormPower, exists_transfersPeriods_first_last, e | 混 |
| 2-determinant-auxforms-chain-norms | 候補 10 | F4,F5 | IsBranchingPairing が不変性・大きさの上界・周期の定理の束で、同じ三つがもう一度書かれる | IsBranchingPairing, exists_isBranchingPairing, lastPathBranching, branchingLineE | 混 |
| 2-determinant-auxforms-chain-norms | 候補 11b | F5 | isBranchingPairing の束とばらした三本が両方ある | isBranchingPairing_lastPathBranching, lastPathBranchingExponent_spec | 確 |
| 2-determinant-auxforms-chain-norms | 候補 11c | F5 | 三角形の第一の持ち上げの (a)(b) の束とばらした補題が両方ある | exists_hasSum_inner_triangleFirstLift, eq_zero_of_triangleFirstLift_eq_zero, exi | 確 |
| 2-determinant-auxforms-chain-norms | 候補 11d | F5 | 二つの事実が _spec 版と ∃ 版などで合計 7 本ある | chainAdjoint_spec, exists_chainAdjoint, chainCommutes_spec, exists_chainCommutes | 確 |
| 2-determinant-auxforms-chain-norms | 候補 11e | F5 | 同じ消滅の定理が型の移し替えや書き方を変えて複数ある | eq_zero_of_petersson_translate_eq_zero, peterssonRestrictPoint_spec, gridRestric | 確 |
| 2-determinant-auxforms-chain-norms | 候補 13 | F5,F6 | 節点の形式・核が格子用と三角形用で二組あり、持ち上げは 7 つの定義、ずらしが行番号を兼ねる | GridForm, TriangleForm, gridKernel, triangleDatumLift | 確 |
| 2-determinant-auxforms-chain-norms | 候補 14 | F5 | 同じ式が同じファイルで oppositeChar と leftPairChar として二度定義されている | oppositeChar, leftPairChar | 確 |
| 2-determinant-auxforms-chain-norms | 候補 18a | F6 | triangle が「格子の第一列の法」と「三角形」の二つの意味で使われる | triangleModulus, triangleGLCard, TriangleForm, IsTriangle | 確 |
| 2-determinant-auxforms-chain-norms | 候補 18b | F6 | vertical が「捻りが乗る辺」の意味で、同じ一歩に四つの言い方がある | IsVerticalEdge, columnEdge, rowEdge, GridPath | 確 |
| 2-determinant-auxforms-chain-norms | 候補 18c | F6 | period が積分の和・双線形形式・有限和・項の数・自然数などに使われる | gridPeriod, diagonalPeriodForm, lastPathPeriod, lastPathPeriodDenominator | 確 |
| 2-determinant-auxforms-chain-norms | 候補 18d | F6 | principal・level の語が別々の水準の意味で使われる | principalForms, principalLevel, gridLevelForms, chosenLevel | 確 |
| 2-determinant-auxforms-chain-norms | 候補 18e | F5,F6 | Y_m の水準が J(𝔪) と J(𝔪₀) の二つあり、橋を掛けて使っている | lastPathLevel, levelY, FixedByOuterLevels, fixedByOuterLevels_lastPathConjDelta | 確 |
| 2-determinant-auxforms-chain-norms | 候補 18f | F6 | flat が res♭・Θ♭ に使われ、Θ♭ 自体の名前は transposedChain 1 true 0 | IsFlatRestriction, flatRestriction, flatChainMap | 確 |
| 2-determinant-auxforms-chain-norms | 候補 19 | F4,F2 | TransfersPeriods が向きの逆な二主張を束ね、周期の等式を比例の移りに弱めている | TransfersPeriods, IsProportional | 混 |
| 2-determinant-auxforms-chain-norms | 候補 2 | F1 | x^98→x^99→x^200→x^201→x^202→2x₁² と指数が積み上がり、同じ exp(x^99 b²) が意味の違う五か所に出る | lastPathPeriodDenominator_spec, norm_lastPathPeriod_le, exists_span_short_lifts_ | 確 |
| 2-determinant-auxforms-chain-norms | 候補 20a | F7,F3 | transposedChain・singleLift が範囲外の添字で 0 を返す | transposedChain, singleLift | 確 |
| 2-determinant-auxforms-chain-norms | 候補 20c | F7 | matchOf が extend で定義され、代表 γ の選び方の断りがある | matchOf | 確 |
| 2-determinant-auxforms-chain-norms | 候補 20d | F7 | column が Nat.decreasingInduction で定義されている | GridPath.column | 確 |
| 2-determinant-auxforms-chain-norms | 候補 22a | F5 | 有限データについての線形性（一点の指示関数の和）が 5 回述べられる | modKernel_eq_sum_single, modTransposedLift_eq_sum, triangleTransposedLift_eq_sum | 確 |
| 2-determinant-auxforms-chain-norms | 候補 22b | F5 | 和の分解の補題が何本も別々にある | sum_tuplesOn_insert, sum_tuplesOn_union, sum_tuplesOn_oldEdges, sum_eq_sum_fromR | 確 |
| 2-determinant-auxforms-chain-norms | 候補 23 | F1,F4 | 冪根の個数の上界が実際の数でなく一様な数式で書かれ、IsPathDatum の N を更新していく | edgeMatrixCountBound, vectorCountBound, lastPathBound, IsPathDatum | 確 |
| 2-determinant-auxforms-chain-norms | 候補 24 | F1 | 最後の道の分母の定義に 2·n_m や natB·r⁴ という上界が入り、本当の値でない | liftDenominator, lastPathPairingDenominator, lastPathPeriodDenominator, boxes_la | 混 |
| 2-determinant-auxforms-chain-norms | 候補 25a | F8 | 位数が ℕ と ℂ を行き来し、Nat.card・Fintype.card・card が混在する | triangleGLCard, levelIndex, triangleGLCard_eq_mul_levelIndex, blockMass | 確 |
| 2-determinant-auxforms-chain-norms | 候補 25b | F8 | 分母が対数と指数の二様式、大きさが二乗ノルムとノルムで混在する | lastPathPairingDenominator_spec, lastPathPeriodDenominator_spec, weylNormSq | 確 |
| 2-determinant-auxforms-chain-norms | 候補 25c | F8 | c : → ℂˣ を毎回ラムダで ℂ に変換し、ℤ 乗と実数乗が混在する | HasAbsUpToNormPower, turnRatio | 確 |
| 2-determinant-auxforms-chain-norms | 候補 25d | F8 | b と natB、x と ⌈x⌉、ℕ の切り捨て引き算や割り算・toNat が式に入る | gridChar | 確 |
| 2-determinant-auxforms-chain-norms | 候補 26 | F4 | 辺の上のデータを全域の関数で表し、道が通らない節点にも条件を課している | EdgeTuple, IsAdmissibleFamily, IsPathDatum, tuplesOn | 確 |
| 2-determinant-auxforms-chain-norms | 候補 27 | F4,F2 | HasSquareModuli が抽象関係 M の公理と正方形の主張を同じ構造体に持ち、β が二度 ∃ | HasSquareModuli, IsTriangle | 確 |
| 2-determinant-auxforms-chain-norms | 候補 28 | F2 | 正方形の定数が ∃ なので族を選ぶ補題が要り、重みの因子が式のまま 6 か所に出る | chainSquareProduct, weightedChainStepFactor, exists_squareFactorFamily | 確 |
| 2-determinant-auxforms-chain-norms | 候補 3 | F3,F6 | 旗 z : Bool が格子・縦横・負のパラメータ・0/1 の数の四役をし、呼び出しが読めない | GridNode, GridIndex, gridChar, IsVerticalEdge | 確 |
| 2-determinant-auxforms-chain-norms | 候補 30 | F5 | IsFlatRestriction は実例が一つの述語で、diagonalPeterssonFunctional_spec と同じ文 | IsFlatRestriction, flatRestriction_spec, diagonalPeterssonFunctional_spec | 確 |
| 2-determinant-auxforms-chain-norms | 候補 31 | F5 | 対角線上の道や辺の集合の同じ式が複数の場所に直書きされている | downPath, rightPath, Turn.diagonal, oldEdges | 確 |
| 2-determinant-auxforms-chain-norms | 候補 34 | F7 | 定義の中に証明用の have と型クラスの局所的な証明が入っている | diagonalPeterssonFunctional, gridStationaryPoints | 確 |
| 2-determinant-auxforms-chain-norms | 候補 35 | F7 | 対角線の同一視を、塊の構造と無関係な「同じ符号を番号順に」の全単射で選んでいる | orderedSubdiagonalMatching, subdiagEquiv, gridDiagEquiv | 混 |
| 2-determinant-auxforms-chain-norms | 候補 37 | F1 | 四角形の法則のフーリエ版の指数が直書きで、= と ·=1 の二様式がある | nextDatumFourierFactor, columnLineFactor, nextDatum | 混 |
| 2-determinant-auxforms-chain-norms | 候補 38 | F7 | firstPathDatum が剰余類の代表を Quotient.out で選んで平均し、数え過ぎを勘定に入れる | LevelCosets, LevelCosets.out, firstPathDatum | 確 |
| 2-determinant-auxforms-chain-norms | 候補 39a | F2 | 解析的と代数的な持ち上げの比 c が (z,j) ごとの名無しの定数 | exists_gridPathMap_eq_ofAlgForm_smul_lastPathChain | 確 |
| 2-determinant-auxforms-chain-norms | 候補 39b | F2 | 実点ごとの定数が ∀ g, ∃ c／∃ β で名無し | IsBranchingPairing.exists_integral_eq, IsProportional | 確 |
| 2-determinant-auxforms-chain-norms | 候補 39c | F2 | columnPeriod の比例定数 β が ∃ | columnPeriod | 確 |
| 2-determinant-auxforms-chain-norms | 候補 39d | F2 | 随伴の有限データ Ψ′ と三角形の Rallis 定数 C が ∃ | exists_inner_modLift_eq_inner_modTransposedLift, fourierDatum | 混 |
| 2-determinant-auxforms-chain-norms | 候補 39e | F2 | 正方形の β、結論の κ、HasAbsUpToNormPower の C k が ∃ | IsTriangle.square_commutes, HasAbsUpToNormPower | 確 |
| 2-determinant-auxforms-chain-norms | 候補 39f | F7 | dualPairing・lastPathBranching が choose で取られる | dualPairing, lastPathBranching | 確 |
| 2-determinant-auxforms-chain-norms | 候補 4 | F4 | HasDeepLevelSizes が 8 個の不等式の束で、パラメータは使う所で全部 D から決まる | HasDeepLevelSizes, peterssonRestrictPoint_spec | 確 |
| 2-determinant-auxforms-chain-norms | 候補 40 | F6 | 「曲がり角」が道の関係 Turn と群作用の条件 IsTurn の別のものに使われ、座標も違う | Turn, IsTurn, isTurn_innerCorner | 確 |
| 2-determinant-auxforms-chain-norms | 候補 41 | F3 | gridSpace が四つの場合分けで格子と三角形の空間を兼ねる | gridSpace, isStd_gridSpace_last | 確 |
| 2-determinant-auxforms-chain-norms | 候補 42 | F1 | Ξ が項の数個の和であることを集合のスカラー倍で述べ、項の数が式で入る | lastPathPeriodTermCount_spec | 混 |
| 2-determinant-auxforms-chain-norms | 候補 43 | F6,F9 | nextDatum の名前が中身を表さず、blockInlGL が無関係な SquareLaw に置かれ、添字の記号もばらばら | nextDatum, pointDatum, swapFirstTwo, blockInlGL | 確 |
| 2-determinant-auxforms-chain-norms | 候補 45 | F7 | IsLastColumn の定義が使う形の全称になっていて「y は γ の最後の列」と読めない | IsLastColumn, rationalLineLastColumn | 確 |
| 2-determinant-auxforms-chain-norms | 候補 46 | F5 | 同じ決まった水準の形式の空間に三つの名前がある | triangleBaseLevel, triangleBase, gridLevelForms, principalForms | 混 |
| 2-determinant-auxforms-chain-norms | 候補 47 | F6,F5 | 「鎖」が 7 種類あり、どれがどれの特殊化・随伴か名前から分からない | formMap, lastPathChain, transposedChain, weightedChain | 確 |
| 2-determinant-auxforms-chain-norms | 候補 5 | F1 | 消滅判定の仮定と誤差が具体的な数の式で、同じ式が複数の主張に写されている | pow_places_le_div, integral_typeKernelMajorant_le, norm_poincare_period_sub_le,  | 混 |
| 2-determinant-auxforms-chain-norms | 候補 6 | F7,F9 | 定義に元の存在定理の docstring がそのまま付き、名前は量・説明は定理になっている | regularParameterMinimum, lastPathPeriodTermCount, diagonalPeterssonFunctional, p | 確 |
| 2-determinant-auxforms-chain-norms | 候補 7 | F7 | 存在の主張を ∀ P, (∀ q r, … → P) → P の続きの形に置き換えてある | Turn.corner_of_lt, Turn.corner_of_gt, Turn.diagonal_cases | 確 |
| 2-determinant-auxforms-chain-norms | 候補 8 | F7,F3 | 「次の曲がり角」を Option と走査で定義し、起きない場合は元の道を返す | turnCorner, cornerSquare, cornerPath, nextTurnPath | 確 |
| 2-determinant-auxforms-chain-norms | 候補 9 | F4 | Corner（9 欄）と IsTurn（8 欄）の中身は二つの使い道とも (z,a,b) か j から全部決まる | Corner, IsTurn, innerCorner, diagonalCorner | 混 |
| 2-upperbound-objects-divisibility | A8b | F1,F8 | latticeScale の指数が ℕ の引き算と割り算 (m − j + 1)/2 で書かれている | latticeScale | 確 |
| 2-upperbound-objects-divisibility | B3e | F7,F3 | spaceY が if m ≤ j で分け、残りを .choose、indexEquivY を任意の全単射で取っている | spaceY, indexEquivY, spaceYFiniteChange | 確 |
| 2-upperbound-objects-divisibility | D1 | F3 | up/down と格子の種類が Bool で表され、false 0 0 0 のような呼び出しが読めない | CentreSystem.isUp, gridCentres, gridWeight | 確 |
| 2-upperbound-objects-divisibility | E8c | F5 | RowChain で同じ ∀ x : ChosenIndex ⊕ TwistIndex が 10 回以上書かれている | LevelReductionsY | 確 |
| 2-upperbound-objects-divisibility | E9a | F5 | RowChain に連言とその成分、lowerChainUpTo と lowerChain 版などの小さな重複がある | isArrow_datumY, mem_lastResidueLevel, formRep_lowerChainUpTo_eq_lowerChainUpTo_s | 確 |
| determinant-onelift | 1 | F2,F5 | 鎖の行列式の分解が名無しの指数 e を持つほぼ同じ主張で 4 本ある | exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant, exists_div_chainDetermi | 確 |
| determinant-onelift | 10a | F1 | 補助の形式の側で x^99・x^200・x^201・x^202 と指数が直書きで一つずつ上がる | IsAuxiliaryForm | 混 |
| determinant-onelift | 11-1 | F6 | gridSpace の添字の向きが z で入れ替わり、ずらし o が三角形の行 i を兼ねる | gridSpace | 不明 |
| determinant-onelift | 11-2 | F4,F2 | TransfersPeriods が二方向の主張を一つに入れ、IsProportional の β が名無し | TransfersPeriods, IsProportional | 不明 |
| determinant-onelift | 11-3 | F1 | IsPathDatum の個数 N に edgeMatrixCountBound ϑ^(2m) が直に入る | IsPathDatum, edgeMatrixCountBound | 不明 |
| determinant-onelift | 11-4 | F5 | 鎖 ι_ϑ の制限 Θ が 5 つの形で現れ、一つの主張の中でも使い分けられる | Θ, lowerChainAtLevel, lowerChain, lowerChainUpTo | 不明 |
| determinant-onelift | 15 | F5,F2 | 随伴の補題が左右を入れ替えただけで 2 本あり、定数はどちらも名無しの ∃ | exists_inner_triangleTransposedLift_eq, exists_inner_triangleReversedLift_eq | 確 |
| determinant-onelift | 18b | F7 | 任意の関数を受け取って掛け合わせる、証明から切り出した因子の定義がある | chainDeterminantFactor, triangleAdjointSquareFactor, weightedChainStepFactor, ch | 推 |
| determinant-onelift | 2 | F2,F7 | HasAbsUpToNormPower が定数 C と指数 k を ∃ に隠し、指数を後から対数で復元している | HasAbsUpToNormPower, normDivLogExponent, normDivExponent, normDivExponent_spec | 確 |
| determinant-onelift | 24 | F5,F3 | 同じ二つの形式の組が積と ∀ z : Bool の二通りで書かれ、詰め替えが要る | PeriodTriple, lastPathPeriod | 混 |
| determinant-onelift | 25 | F4,F2 | HasSquareModuli が一般的な乗法性を欄に持ち、β が IsTriangle と別に ∃ で取られる | HasSquareModuli, IsTriangle | 確 |
| determinant-onelift | 5 | F3 | 旗 z : Bool が二つの格子 Y・Ỹ を選び、その意味が何か所にも散らばる | triangleTwist, triangleExponent, gridSpace, GridForm | 確 |
| determinant-onelift | 6 | F3 | さらに二つの Bool 旗（辺の種類、形式か共役か）があり !z で変換されている | gridChar, gridKernel | 確 |
| upperbound | 23 | F3 | gridParam は二つの格子を一つの式にするため符号と添字を入れ替えて定義されている | gridParam, gridParam_false, neg_gridParam_true | 確 |
| upperbound | 24 | F3,F7 | entrySign の第一の枝が式ではなく定義で等しくなるように入れてあり、閉じた式は補題二つにある | entrySign, entrySign_eq_neg_one_pow, entrySign_eq_ite | 混 |
| upperbound | 9a | F3 | gridWeight の丸めの旗に格子を選ぶ旗 z を流用し、gridHarmonic は真偽値三つが並ぶ | gridWeight, gridHarmonic, paramsCorrespond_grid_succ_left | 確 |

### T10　一本の持ち上げ（140 行）

報告ごと：`2-onelift` 112、`2-upperbound-objects-divisibility` 13、`2-determinant-auxforms-chain-norms` 5、`2-spanning-bessel-mainterm` 5、`determinant-onelift` 4、`2-congruences-selmer-galoisreps` 1

| 報告 | 番号 | 型 | 何が起きているか | 宣言 | 確かさ |
|---|---|---|---|---|---|
| 2-congruences-selmer-galoisreps | 12g | F5 | 降下の組の水準の空間の長い式が 11 回、forms の式も 10 回以上名前なしで書かれる | levelSpace, translationAtPlaces | 確 |
| 2-determinant-auxforms-chain-norms | 候補 12 | F5,F2 | 一本の持ち上げのグラム形式が四通りの規格化で述べられ、定数が名無しを受け取る定義になる | exists_hasSum_rallisTerm_inner_singleLift, singleLiftGramFactor_spec, singleLift | 確 |
| 2-determinant-auxforms-chain-norms | 候補 15 | F5 | Rallis の項・剰余類の型・階数の補題・質量が鎖用と一本の持ち上げ用で二つずつある | triangleRallisTerm, rallisTerm, TriangleCoset, isSharp_blockDatum | 混 |
| 2-determinant-auxforms-chain-norms | 候補 16 | F6 | card (D.Y 1) を V_j の階数 r+t として代用している | cosetTerm, WeylIndex | 確 |
| 2-determinant-auxforms-chain-norms | 候補 20b | F7 | rallisSeries は収束しなければ 0、rallisOperator は定義の中に線形性の証明がある | liftSeries, rallisOperator, rallisSeries | 確 |
| 2-determinant-auxforms-chain-norms | 候補 29 | F5 | DescentPair 版と Data 版で同じ補題が二本ずつある | inner_thetaLift, inner_singleLift, thetaLift_eq_integral, vectorKernel_equivaria | 確 |
| 2-onelift | A-10 | F6 | twistFactor が c′_ϑ と c_Q の二つの別の量に使われ、factor・scale・phase・scalar が混ざる | Rows.twistFactor, DescentPair.twistFactor, glueFactor, firstFactorScale | 確 |
| 2-onelift | A-11 | F1 | 添字集合の大きさとパラメータの不等式（6m+1、300n_*、x^999 など）が生の数 | CarrierIndex, FlatIndex, SecondFactorIndex, PadIndex | 混 |
| 2-onelift | A-14a | F3 | orderW などが符号の if で「正のベクトルを先に逆順で」を ℤ の値で表す | orderW, staircaseWeight | 確 |
| 2-onelift | A-14b | F3 | どの塊に入るかを if で選んでいる | negIndex, posRowIndex | 確 |
| 2-onelift | A-14c | F7 | 範囲外の番号を r−1 に丸めて全域の関数にしている | rowIndexOfNumber | 確 |
| 2-onelift | A-14e | F3 | 台の条件と値が一つの if … then 指標の値 else 0 に入る | columnDatum, productDatum, pointFormDatum | 確 |
| 2-onelift | A-15a | F7 | _spec で性質を束ねた連言が多く、leftSidePhase_spec は主張だけで 26 行 | stdClassSumNegPhase_spec, leftSidePhase_spec, leftSideSeriesScale_spec, integral | 確 |
| 2-onelift | A-15b | F7 | _and_ で結論を束ねた主張がある | integrable_and_mul_stdClassSum_eq_integral_mul, card_le_gap | 確 |
| 2-onelift | A-15c | F7 | shortRows・pointLift などが choose／some で選ばれる | shortRows, pointLift, glueLattice, dividedEmb | 確 |
| 2-onelift | A-15d | F7 | leftSidePhase_spec が証明の段取りのため任意のスカラーと整数についての恒等式になっている | leftSidePhase_spec, modKernelScale, stackedMinorDenominator | 確 |
| 2-onelift | A-16 | F8 | 定数の ℝ/ℂ、指数の ℕ/ℤ、濃度の書き方、大きさの実数/p 進などが行き来する | heckeValueProd, firstFactorCharExp, exchangePair, DenominatorLe | 確 |
| 2-onelift | A-18 | F6 | m・c・γ・w・b・n・χ・Ψ・K・e₀・h などの文字が別々の対象に使い回される |  | 確 |
| 2-onelift | A-19a | F6 | choiceFn・ChoiceIndex が「選択」としか言わず中身を表さない | choiceFn, ChoiceIndex, RowChoice | 確 |
| 2-onelift | A-19c | F6 | flat が W♭ と「行が空の対」の両方に使われる | FlatIndex, HasEmptyRow | 確 |
| 2-onelift | A-19d | F6 | First が「第一因子」と「一回目の交換」で紛れる | firstFactor, SecondFactorIndex | 確 |
| 2-onelift | A-19g | F6 | enlarged・padded・added が別々の空間を指す | enlargedSpace, paddedSpace, AddedIndex | 確 |
| 2-onelift | A-19h | F6 | periodLift の中身は貼り合わせの随伴∘持ち上げで、period とも lift とも呼ばれる | periodLift | 確 |
| 2-onelift | A-19k | F5,F6 | 同じ作用の入口が三つある | DescentPair.groupAlgAction, formAction, chosenGLRep | 確 |
| 2-onelift | A-21 | F4 | 水準が十分小さいことが型の作り方に入り、V° 側の形式・整性・ノルムを別に定義し直している | FormTuples, SecondFactorFormValues, IsIntegralFormTuple, formTupleNormSq | 混 |
| 2-onelift | A-23 | F5,F6 | 一つの等式の両辺で同じ素点を二通りに書き、dividedEmb は濃度だけ使われる | liftFn_datum_point_inv_mul, denominatorExponent, dividedEmb | 確 |
| 2-onelift | A-24 | F2 | h_kernels の ∃ c g b φ の仮定を C 節の定理から書き直した 27 行の主張がある | stdClassSum_gramForm_eq_zero_of_mem_falseLiftsAt, sum_slice_eq_zero_of_mem_false | 混 |
| 2-onelift | A-26 | F5 | ひねりに依らない図形 μ⁺・μ⁻ を untwistedDescentPair と descentPair ϑ の両方で書く | untwistedDescentPair, descentPair, colsPlus, colsMinus | 確 |
| 2-onelift | A-3 | F1 | exp(f m b log² b) が同じ式で 13 か所に出て、別々の三つの量の予算になっている | firstFactorSize_sq_le_exp, normSqAt_glue_le, IsIntegralAndSmall | 確 |
| 2-onelift | A-30 | F5 | 「保型で急減少」が三つの語で書かれ、可積分性の補題が筋に混ざる | rapidOfLevel, rapidFunctions, IsRapid | 混 |
| 2-onelift | A-31 | F7 | 添字の並べ替えが ofBijective・equivFinOfCardEq で、どの基底がどれに当たるかが任意 | signOrder, splittingV | 確 |
| 2-onelift | A-32 | F9 | glue の定義と補題で同じ和が三つの書き方になっている | glue, inner_adjoint_glue | 確 |
| 2-onelift | A-33 | F5,F1 | 一つの階数の等式から用途ごとの上界を出す小さい補題が散らばる | card_firstFactorIndex, card_le_gap | 確 |
| 2-onelift | A-34 | F9 | 偽の持ち上げの橋渡しの補題が descentPair ϑ j に特殊化されて GluingMaps に置かれている | hyperplaneSum_apply_eq_zero, normalizedDescent_eq_zero_of_mem_orthogonal | 混 |
| 2-onelift | A-4 | F4,F7,F6 | 貼り合わせの対象が ϑ に依らないのに型が ϑ に依り、格子は choose、主張に余分な ϑ′ が出る | glueLattice, splittingV, gluingLevel, conj_normalizedDescent_glue | 混 |
| 2-onelift | A-5 | F7 | Θ°（periodLift）がひねり 1 での左辺として定義され、中身の式は補題にある | periodLift, inner_periodLift, twistFactor_smul_adjoint_glue_comp | 混 |
| 2-onelift | A-6 | F6 | 偽の持ち上げの Z の向き（持ち上げ側か補空間か）と e₀ が場所ごとに違う | falseLiftsAt, IsOrthogonalToFalseLifts, IsTestForm, Selmer.DenominatorLe | 混 |
| 2-onelift | A-7 | F4 | IsIntegralAndSmall が結論二つを束ね、自明なひねりを ϑ.Q = ∅ で言う | IsIntegralAndSmall | 確 |
| 2-onelift | A-8-1 | F5 | enlargedSpace と同じ空間・同じ式が choiceFn の中などに別々に書かれる | enlargedSpace, choiceFn, integral_carrierForm_mul_eq_card_mul_choiceFn | 確 |
| 2-onelift | A-8-2 | F5,F9 | firstFactorScale は leftSideSeriesScale の単なる別名で docstring が自分の名前を指す | firstFactorScale, leftSideSeriesScale | 確 |
| 2-onelift | A-8-3 | F5 | 同じ thetaNegSourcePhase の特殊化が二つあり、それぞれ _spec を持つ | stdClassSumNegPhase, leftSidePhase, thetaNegSourcePhase | 確 |
| 2-onelift | A-8-9 | F6 | 名前が一字違いで別の事実を述べる二本 | firstFactorChar_mul_upsilonU1_pow, firstFactorChar_mul_upsilonU1_zpow | 確 |
| 2-onelift | A-9 | F6 | 同じ行列 Λ に名前が五つあり、組の成分の取り方が三通り | ChoiceIndex, ChoiceIndex.matrix, RowChoice | 確 |
| 2-onelift | B-1 | F1 | 5b・b²³・b¹³・20n_*・19n_*・6n_*・300n_* の指数の連鎖が主張に生の数で書かれ、必要な関係が読めない | inv_pow_le_firstMinimum_mul, inv_pow_twenty_mul_pow_nStar, two_pow_mul_pow_f_le_ | 確（下請け） |
| 2-onelift | B-10a | F4,F5 | 重みの組の仮定 7 本の束が多くの定理でくり返される | flatKernelWeight_antiholomorphicWeight_bounds | 確（下請け） |
| 2-onelift | B-10b | F4,F5 | 離れの尺度の仮定 (c, hc_ne, m, hm_pos, hm) が 4 か所でくり返される |  | 確（下請け） |
| 2-onelift | B-10c | F9 | b・t・n_* だけに依る評価が Data D 全体を引数に取っている | norm_apply_one_le_of_forall_isPeak, eight_mul_pow_mul_two_pow_le | 混（下請け） |
| 2-onelift | B-11a | F4 | DividedSplitting が添字の分割と別の話の条件を同居させ、dividedEmb は濃度しか使われない | DividedSplitting | 混（下請け） |
| 2-onelift | B-11b | F4,F6 | DividedLattice は docstring では格子だが中身は点 γ | DividedLattice, weilScalar | 確（下請け） |
| 2-onelift | B-11c | F4,F2 | IsGlued の三つ目の欄が、式で作れる可逆行列を ∃ K で持つ | IsGlued | 確（下請け） |
| 2-onelift | B-11d | F4 | IsSmallSpecialization は HasWeightNormSqLeIf の条件に渡すためだけにある | IsSmallSpecialization | 確（下請け） |
| 2-onelift | B-11e | F4 | IsHomogeneousOverEntries は一か所でしか使われない | IsHomogeneousOverEntries | 確（下請け） |
| 2-onelift | B-12a | F5 | card_detIndex が他の二本の連言で、三つとも使われている | card_detIndex, card_detIndex_eq_sum, card_detIndex_le | 確（下請け） |
| 2-onelift | B-12b | F5 | 結論の一部が既にある補題そのもの | integral_norm_holMinorsPi_mul_pow_le, tsum_inv_norm_realCoord_pow_le | 確（下請け） |
| 2-onelift | B-12c | F5 | 「P_V の座標が ζ」を三通りに言っている | toPoly_stackedDetProdCoords, toPoly_comp_eval_stackedDetProdCoords, comp_eval_st | 確（下請け） |
| 2-onelift | B-12d | F5 | 斉次性の書き方が三つあり Mathlib の IsHomogeneous を使っていない |  | 確（下請け） |
| 2-onelift | B-12e | F5 | 次数の式が二度書かれる | aeval_smul_X_stackedDetProdCoords, stackedMinorDegree | 確（下請け） |
| 2-onelift | B-13 | F7 | 連言でまとめた定理・_and_ の名前が多く、射影が結論になるものは特に読みにくい | negIndex_posRowIndex_injective_and_padSigns, flatKernelWeight_antiholomorphicWei | 確（下請け） |
| 2-onelift | B-14 | F2 | F₀・C・g₁・B・c・K など名無しの定数や関数が ∃ で出る | exists_choiceFn_approx, exists_isPeak_carrierForm, exists_sum_choiceFn_eq_integr | 混（下請け） |
| 2-onelift | B-15a | F6 | ζ・Y・γ・m・N・M・b・Φ・V・K・F・u・L・c が別々の意味で使われる |  | 確（下請け） |
| 2-onelift | B-15b | F6 | FirstFactorIndex の呼び名が三つあり、CarrierIndex が符号の違う二つの空間の添字を兼ねる | FirstFactorIndex, CarrierIndex | 確（下請け） |
| 2-onelift | B-15c | F6 | (u, u′) が二度別の重みの組として使われる | exists_choiceFn_approx, antiholomorphicWeight, flatKernelWeight, conjHolomorphic | 確（下請け） |
| 2-onelift | B-16b | F6 | leftSideSeries などの名前が中身を表さない | leftSideSeries, addedDatum, stackedDetProdCoords, choiceFn | 確（下請け） |
| 2-onelift | B-16d | F6 | divided の名前が構造体の主な中身を表さない | DividedLattice, DividedSplitting | 確（下請け） |
| 2-onelift | B-16e | F9 | 記法のために O にしか依らない量が V を引数に取る | genResidue, congruenceGroup | 確（下請け） |
| 2-onelift | B-16f | F6 | 最初の p 列が何かが使う側でしか分からない | inFirstCols, firstColsCoord | 確（下請け） |
| 2-onelift | B-17b | F3 | constantRows が ⊕ᵥ と if で列の種類を分け、ブロックに名前がない | constantRows | 確（下請け） |
| 2-onelift | B-17c | F3 | DetIndex が高さ r₊ の列だけ Sum で別扱いし、数え方と食い違う | DetIndex, card_detIndex_eq_sum | 確（下請け） |
| 2-onelift | B-17d | F3 | 対角を if i ∈ range z で選んでいる | glueMatrix, gluingChangeMatrix | 確（下請け） |
| 2-onelift | B-18 | F8 | ℕ・ℤ・ℝ のキャスト、b と natB、逆数と平方根の書き方が docstring と違う | prod_sum_norm_sq_le_M_pow, paddedMinorDegree, stackedMinorDenominator | 混（下請け） |
| 2-onelift | B-19 | F2,F9 | IsGlued の三つ目の欄が基底変換 K を ∃ にし、「整」を ϖ 倍で書き、像の書き方も二通り | IsGlued, dividedEmb | 確（下請け） |
| 2-onelift | B-2 | F1 | LineCoordinates に M⁴・M⁹・12m+1・10m+1・(d^d)³ が名前なしで出る | prod_sum_norm_sq_le_M_pow, IsSmallSpecialization, hasWeightNormSqLeIf_stackedDet | 確（下請け） |
| 2-onelift | B-20 | F1,F9 | 一度しか使われない数の不等式の補題が多く、名前が式の読み上げ | inv_pow_twenty_mul_pow_nStar, two_pow_mul_pow_f_le_b_pow_nStar, eight_mul_card_s | 混（下請け） |
| 2-onelift | B-3 | F7,F2 | 一つに決まる座標ベクトルを ∃ で包み、条件のために If 版まで作っている | HasWeightNormSqLe, HasWeightNormSqLeIf, hasWeightNormSqLeIf_iff | 混（下請け） |
| 2-onelift | B-4 | F7,F2 | 貼り合わせた格子が最後は choose で、部品は List 引数と 4 つ組、読める ∃ 版は未使用 | exists_isGlued, stackOverGenScalarFactors, clearStackOverGenScalar, exists_det_f | 確（下請け） |
| 2-onelift | B-5 | F7,F3 | 「ただ一つの Y」を if つきの関数 blockNormalizer と _spec の欄で言い換えている | blockNormalizer, IsGlued, isBlockNormalised_mul_iff | 確（下請け） |
| 2-onelift | B-6 | F7 | 「ϖ を法として合同」を「ϖ を掛けて ϖ² を法として等しい」で書いている | congruenceGroup, IsBlockNormalised, stackOverGenScalar, genResidue_smul_eq_inclM | 確（下請け） |
| 2-onelift | B-7 | F7 | 行列式の行と列の対応を濃度が等しいことから equivOfCardEq で選んでいる | posEquiv, regroupEquiv | 混（下請け） |
| 2-onelift | B-9-1 | F5 | P_V に名前がなく同じ式が 14 行に出る | stackedDetProd, posEquiv, constantRows | 確（下請け） |
| 2-onelift | B-9-2 | F5 | W̃ の paddedSpace と同じ式が choiceFn の中に書き下される | paddedSpace, choiceFn | 確（下請け） |
| 2-onelift | B-9-3 | F5 | ϖ² の法が二つの名前で書かれる | chosenModulusSq, untwistedModulus, levelModulus, twistModulus | 確（下請け） |
| 2-onelift | B-9-4 | F5 | 還元 O/ϖ²Q → O/ϖ² が二つの名前で書かれる | reduceToChosenModulusSq, forgetTwist | 確（下請け） |
| 2-onelift | B-9-5 | F5 | E^{3m−j} の Fin (2m + (m − j)) が三か所に生で出る | PadIndex, AddedIndex, paddedSpace | 確（下請け） |
| 2-onelift | B-9-6 | F5 | V° 側の指標 υ^(m/2−j) に名前がなく生で出る | firstFactorChar | 確（下請け） |
| 2-onelift | B-9-7 | F5 | thetaKernelPairing の一項と同じ式が証明の中で書き直されている | thetaKernelPairing | 確（下請け） |
| 2-onelift | B-9-8 | F5 | 「τ に高さ h の列が一本」の重み Pi.single τ (Pi.single h 1) に名前がない |  | 確（下請け） |
| 2-onelift | B-9-9 | F5 | DetIndex の列の高さを返す関数がなく仮定に生で書く | hasWeightNormSqLeIf_stackedDet, DetIndex | 確（下請け） |
| 2-onelift | C-1 | F5,F6,F4 | 偽の持ち上げの仮定の束 9 個が 7 つの主張にばらで書かれ、定義 falseLiftsAt と別の形になっている | descentsVanish_hyperbolicSum, falseLiftsAt, HyperplaneSumsAnnihilate | 確（下請け） |
| 2-onelift | C-10 | F7,F1 | 存在の中に含意があり、数 2 と 2/height が直書き | exists_col_k_mem_latticeBall | 確（下請け） |
| 2-onelift | C-11a | F7 | _spec の結論が連言で、let で始まる主張が 10 組ある | translatedBlockLevel_spec, blockDatumPhase_spec, finiteOrbitMean_spec | 確（下請け） |
| 2-onelift | C-11d | F9 | _spec が rfl | integralBoxEntries_spec | 確（下請け） |
| 2-onelift | C-12 | F6 | 名前に minor とあるが中身は行を最大の成分で割ったもの | maximalMinorAnnihilatingRow | 混（下請け） |
| 2-onelift | C-13 | F7 | 証明の都合で選んだ i! を法とする類の列が主張に出て、他の場合と言い方が違う | factorialIdele, factorialBox, mem_of_nested_cosets | 確（下請け） |
| 2-onelift | C-14 | F5,F2 | 同変な共役線形写像 C の条件と h_kernels の ∃ c g b φ が長い式のまま何度もくり返される | stdClassSum_gramForm_kernelVector_eq_zero | 混（下請け） |
| 2-onelift | C-15 | F7 | 最終定理の結論が let f …; 不変性 ∧ 周期が 0 の連言 | stdClassSum_period_eq_zero | 確（下請け） |
| 2-onelift | C-16a | F6 | 同じ仮定の名前（hQ/h_ramified/h_twist、h_sums/h_hyperplane/h_reflect）が 3 ファイルで違う |  | 確（下請け） |
| 2-onelift | C-16b | F6 | 形式・剰余指標・素点・分裂・線形形式の記号がファイルごとに違う | placeAt, chosenPlace | 確（下請け） |
| 2-onelift | C-16c | F6 | S が「真空である素点」と「真空でない素点」、空間の両方に使われ、ι・k・t・v・m も多義 | DescentsVanish, projOn, schrodingerOp, cosetIndicator | 確（下請け） |
| 2-onelift | C-16d | F6 | level が素点の集合と部分群の両方を指す | levelGroup, stdLevel, principalLevel | 確（下請け） |
| 2-onelift | C-17 | F9 | 「最高ベクトルで示して全ベクトルに広げる」一歩が補題にならず証明の後半に埋まっている | descentsVanish_hyperbolicSum, eq_zero_of_forall_map_translate_highestVector_eq_z | 確（下請け） |
| 2-onelift | C-18 | F7,F9 | 引数が 20 個を超え、f を等式の仮定で受け、K の条件が連言と存在の入れ子 | stdClassSum_period_eq_zero | 確（下請け） |
| 2-onelift | C-19 | F4 | DividedSplitting の引数 z : r ↪ l に条件がなく使われない | DividedSplitting | 確（下請け） |
| 2-onelift | C-2 | F1 | 2r+2N+3<n と ‖X‖=(√q^r·q^(n−r−1))⁻¹ が直書きで、等式の仮定のうち使うのは上からの評価だけ | descentsVanish_add_planes, lift_eq_zero_of_heckePolyOp_eq_zero, liftHeckeRoot | 確（下請け） |
| 2-onelift | C-20 | F5 | ブロックデータ Ψ_bl が三つの顔で書かれ、A=1 の関数に名前がない | translatedBlockFn, residueBlockDatum, blockDatum, blockDatum_val | 混（下請け） |
| 2-onelift | C-21 | F9 | 三角性を inclMatrix との積の等式や成分の条件で書き、同じ補題で二つの書き方が混ざる | mem_levelGroup_of_reduceAt | 混（下請け） |
| 2-onelift | C-22 | F7 | finiteOrbitMean が有限性の証明を引数に取る場当たりの平均として定義されている | finiteOrbitMean, finite_range_levelTranslate | 混（下請け） |
| 2-onelift | C-23 | F1 | 小さい根の閾値 q^(card m + 1) の意味が主張にない | eq_zero_of_heckePolyOp_eq_zero | 確（下請け） |
| 2-onelift | C-24 | F9 | w の四つの条件が「レベル外」の一語にまとまらず、それぞれの役割が読めない | descentsVanish_add_planes | 確（下請け） |
| 2-onelift | C-25 | F9 | ブロック比 x″x′⁻¹ が対象として定義されず、成分の付値で毎回書かれる | HasIntegralBlockRatio | 確（下請け） |
| 2-onelift | C-26 | F5 | 同じ集合が Lib では if の条件、New では部分群として二度現れる | hyperplaneGroup, hyperplaneSum, coeff_hyperplaneSum_eq_ite | 混（下請け） |
| 2-onelift | C-28 | F9 | 一枚足す補題が独立しておらず、帰納の途中で添字型を取り替えている | DescentsVanish.of_isEmpty, descentsVanish_add_planes | 確（下請け） |
| 2-onelift | C-3 | F8,F1 | 根の大きさが √q の冪と q の冪を行き来し、同じ量が三通りに書かれる | eq_zero_of_heckePolyOp_eq_zero, qPochhammer_ne_zero | 確（下請け） |
| 2-onelift | C-4 | F6,F9 | N がブロック I_N の添字と双曲平面の枚数を兼ねることが文字の使い回しでしか表されない | hyperbolicSum, integral_conj_pairTheta_mul_algFormCoeff_eq_zero | 混（下請け） |
| 2-onelift | C-5 | F5 | データ v_P⊗Ψ⊗vac に名前がなく毎回展開され、BlockDescentVanishes と descentPairing は同じものの二つの書き方 | BlockDescentVanishes, descentPairing, polyVector | 確（下請け） |
| 2-onelift | C-6 | F6 | 「降下」「持ち上げ」が複数の意味で使われ、二つの降下の関係が等式で書かれていない | normalizedDescent, Space.lift, descentPairing, lift_polyVector_blockDatum_eq_zer | 混（下請け） |
| 2-onelift | C-7 | F3 | 選んだ素点かどうかを chosen : Prop と j.isLeft で渡し、二つの述語で向きが逆 | HasIntegralBlockRatio, IsAnnihilatingRow | 確（下請け） |
| 2-onelift | C-8 | F7,F9 | HyperplaneSumsAnnihilate が指標を掛けて戻していて、χ が本質的に入るように見える | HyperplaneSumsAnnihilate, blockAction, hyperplaneSum | 推（下請け） |
| 2-onelift | C-9 | F2,F8 | 定数 K と有理点 γ が名無しで、有界性が ∃ K・BddAbove・引数 B の三通り | exists_norm_theta_sub_zeroTerm_le, bddAbove_lift, norm_theta_sub_zeroTerm_le | 確（下請け） |
| 2-spanning-bessel-mainterm | 19b | F5 | Multiplicities で長い型やインスタンス引数が名前なしでくり返される | formRep,typeKernel,HasGap | 確 |
| 2-spanning-bessel-mainterm | 20 | F7,F5 | ラリスの項で係数を割ってから同じ数を掛け戻し、Hecke 作用素が ∃ のまま | rallisTermCoefficient,rallisHeckeOperator,rallisOnGood | 混 |
| 2-spanning-bessel-mainterm | 21 | F3,F7 | heckeOperator と eigenPart の添字に分裂しない素点と i>r が入り、固有値を内積の商で定義 | heckeOperator,eigenPart,heckeEigenvalue | 確 |
| 2-spanning-bessel-mainterm | 35 | F7 | heckeAlgebra がすべての空間に一斉に働く作用素の族として定義されている | heckeAlgebra,sphericalAlgebra,trace_mul_tupleIdem_eq | 確 |
| 2-spanning-bessel-mainterm | 40e | F9 | targetDim が Y₀ の良い形式の次元だと主張からは分からない | targetDim_eq_finrank_goodForms_spaceW,targetDim | 確 |
| 2-upperbound-objects-divisibility | A8c | F1 | blockDatum が levelModulus 2 を使い、2 にする理由が書かれていない | blockDatum, identityBlockIndicator | 確 |
| 2-upperbound-objects-divisibility | B4 | F2 | 明示的な証人 productOfMinors があるのに、わざわざ ∃ に包み直している | FitsParams.exists_isJointHarmonic, productOfMinors, fockPoly_highestVector | 確 |
| 2-upperbound-objects-divisibility | C3 | F4 | DescentPair に numbering、weight、tamePart などの決まる量が入り、FitsParams で後から合わせている | DescentPair, FitsParams, numbering | 確 |
| 2-upperbound-objects-divisibility | D2 | F3,F5 | 符号 η = ±1 で k⁺/k⁻ を選ぶ if が 4 回書かれている | colsPlus, colsMinus, fockRowSubst | 確 |
| 2-upperbound-objects-divisibility | E7a | F5 | 「レベル＋剰余の部分群＋指標」の組が四つ別々に作られている | descentResidueLevel, levelGroup, lastResidueLevel, principalForms | 確 |
| 2-upperbound-objects-divisibility | E7b | F5 | chosenGLRep と principalRep が同じ作り、ChosenGL と chosenGL が同じ群の二つの名前 | chosenGLRep, principalRep, LevelPlaces.ChosenGL, chosenGL | 確 |
| 2-upperbound-objects-divisibility | E7c | F5,F6 | Q での放物型の向きが二通りに書かれている | rangeParabolic, parabolic | 確 |
| 2-upperbound-objects-divisibility | E8a | F5 | 重さ −(card n/2 + O.weight) が 6 回など同じ式がくり返され、符号も場所で変わる | DescentPair.weight, negCount, FitsParams | 確 |
| 2-upperbound-objects-divisibility | E8b | F5 | mixedWeight と columnCount、levelOf … と levelGroup の展開形と名前が混ざる | mixedWeight, columnCount, levelGroup | 確 |
| 2-upperbound-objects-divisibility | E9c | F5 | 同じ条件を三回書いたものや rfl の小さい補題 5 つがある | residueBlockDatum, identityBlockIndicator, twistResidue_inl | 確 |
| 2-upperbound-objects-divisibility | F11 | F6,F9 | 降下が持ち上げの随伴という関係が定義の側に無く、thetaLift が別フォルダにある | normalizedDescent, thetaLift, normalizedDescent_eq_smul_star_lift_swap | 確 |
| 2-upperbound-objects-divisibility | H3b | F9 | rankDiff が引数を使わない | rankDiff | 確 |
| 2-upperbound-objects-divisibility | H3c | F9 | liftHeckeRoot の docstring の式と定義の一致が読めない | liftHeckeRoot | 推 |
| determinant-onelift | 14b | F5 | 偽の持ち上げの Z が normalizedDescent.ker と goodLift.rangeᗮ の二通りで書かれる | IsTestForm, normalizedDescent | 推 |
| determinant-onelift | 3 | F2,F5 | 一本の持ち上げのグラム形式が 4 つの形で述べられ、定数はどれも ∃ | exists_hasSum_rallisTerm_inner_singleLift, exists_adjoint_singleLift_comp_eq, si | 確 |
| determinant-onelift | 4 | F6 | Q・r・t だけで決まる c_Q が「j=1 の組の twistFactor」として書かれている | DescentPair.twistFactor, descentPair | 混 |
| determinant-onelift | 9 | F1,F4 | 比較の作用素の定義に exp(3·f m b logB²) という具体的な大きさが欄として入る | IsComparisonOperator | 確 |

### T11　交換・L 値・ひねり（119 行）

報告ごと：`2-determinant-exchange` 56、`2-onelift` 38、`determinant-onelift` 10、`2-congruences-selmer-galoisreps` 8、`2-appendix-derivatives` 2、`2-upperbound-objects-divisibility` 2、`2-determinant-auxforms-chain-norms` 1、`reduction-derivatives` 1、`upperbound` 1

| 報告 | 番号 | 型 | 何が起きているか | 宣言 | 確かさ |
|---|---|---|---|---|---|
| 2-appendix-derivatives | B11 | F4,F8,F1 | CriticalPair の 9 フィールドで、選ぶもの 4 のうち 2 は指標から決まる | CriticalPair | 混 |
| 2-appendix-derivatives | B27c | F7 | 一般の (a, n) で述べるが使うのは (1,0) と (0,1) だけ | exists_char_hasWeight | 不明 |
| 2-congruences-selmer-galoisreps | 10e | F1,F3 | IsTwistMeasure の {p.z} 0 と {0, 1} 1、if p.z = 1 then 2 else 1 の数 | IsTwistMeasure | 確 |
| 2-congruences-selmer-galoisreps | 10f | F5 | z = 1 の U(2) の周期の同じ 4 行の式が 9 回書かれている | detPeriod, detPeriodMeasure | 確 |
| 2-congruences-selmer-galoisreps | 13d | F3 | z = 1（U(2) の周期）と z ≥ 2（テータ持ち上げ）の二つの場合を if で書く | criticalTwistMeasure | 確 |
| 2-congruences-selmer-galoisreps | 13g | F3,F6 | 同じ「L 値の符号」が δ と s の別の名前の ℤˣ で書かれる | cmSign | 確 |
| 2-congruences-selmer-galoisreps | 14b | F2 | ∃ C : ℝ の定数の性質 C ≠ 0 が ∀ ϑ の内側にある | detPeriod | 確 |
| 2-congruences-selmer-galoisreps | 15f | F8 | オイラー指数が List ℤ と Finset ℕ、非負実数の F が ℂ 値 | StickelbergerSystem.exponents, IsTwistMeasure | 確 |
| 2-congruences-selmer-galoisreps | 19a | F9 | ClassSums.lean の中身は L 値の測度とアバターで、class sums の語が出ない | ClassSums | 確 |
| 2-congruences-selmer-galoisreps | 20c | F9 | docstring の不等式が主張ではなく CriticalPair の定義の中にあるはず | exists_mFoldTwist_hasDivisibleSelmerLengthLe, CriticalPair | 混 |
| 2-determinant-auxforms-chain-norms | 候補 36 | F4,F5 | squarePair の 9 欄のうち選ぶのは指標と z だけで、turnRatio は squarePair を通さず直に書かれる | squarePair, turnRatio, isRamifiedRatio_turnRatio | 確 |
| 2-determinant-exchange | 1 | F2,F5 | 交換の定数がほぼ同じ形で 10 か所に別々に ∃ され、大きさの書き方が 5 通りある | exists_rowColExchangeIdentity_sum, exchange_of_matches, exchange_theorem, exchan | 確 |
| 2-determinant-exchange | 10 | F4 | IsSquare が欄 13・引数 21 で全部が条件、指標 8 個のうち自由なのは実質 2 族 | IsSquare | 確 |
| 2-determinant-exchange | 11 | F4,F7 | IsWittBump が選ぶもの・結論の式・他から決まる欄を持ち、名前は bump だけを指す | IsWittBump, wittSpanCoefficient | 混 |
| 2-determinant-exchange | 12 | F4,F7 | IsPeriodIdentity が証明の途中の式をそのまま述語にし、周期 0 の道具も兼ねる | IsPeriodIdentity | 確 |
| 2-determinant-exchange | 13a | F7 | let x := 定義; A ∧ B ∧ C の形の _spec が 21 本ある | …_spec | 確 |
| 2-determinant-exchange | 13b | F9 | 定義の docstring が中身でなく元の存在定理の文のままになっている | IntegralFrame.orderedBasisMatrix, standardMatchedPolynomial, lineRotationMatrix, | 確 |
| 2-determinant-exchange | 14a | F7 | modKernelIntegralForm が可積分性のためだけに h_matched を引数に取る | modKernelIntegralForm | 確 |
| 2-determinant-exchange | 14b | F7,F5 | 定義が 5 行の存在の仮定 hframe を引数に取り、同じ仮定が 4 回くり返される | unitaryFrameFirst, unitaryFrameComplement | 確 |
| 2-determinant-exchange | 14c | F7 | commonCosetRep・commonCosetSum が choose で作られている | commonCosetRep, commonCosetSum | 確 |
| 2-determinant-exchange | 15 | F7,F9 | 剰余類の和が choose で全関数に延ばした汎関数で、sameSectionPairs の意味が読めない | exists_linearMap_eq_sum, commonCosetSum, localSection, sameSectionPairs | 確 |
| 2-determinant-exchange | 16a | F3 | d : Bool と Bool → … の族が「型かその共役か」を選ぶ | one_square_identity_of_isEdgeFamily, IsEdgeFamily | 確 |
| 2-determinant-exchange | 16b | F3 | 二つの別の使い道が一つの仮定の ∨ になっている | SlicesVanishOutside | 確 |
| 2-determinant-exchange | 16c | F3 | IsSelfDualTestPair が自己双対格子と表現されない添字の二種類を ∨ で持つ | IsSelfDualTestPair | 確 |
| 2-determinant-exchange | 16d | F3 | if で値や指数を切り替えている | frameTorus | 確 |
| 2-determinant-exchange | 17a | F6 | 三つの空間（共通・大きい側・小さい側）の名前がファイルごとに 6 通りある |  | 確 |
| 2-determinant-exchange | 17b | F6 | X・A・σ・γ・κ・ν・j・C・M が別々の対象を指す |  | 確 |
| 2-determinant-exchange | 18 | F6 | matched・partner・same-section pair、datum が何種類もの意味で使われる | AreMatched, sameSectionPairs, stdColDatum, modDatum | 確 |
| 2-determinant-exchange | 19 | F6 | thetaLarge/thetaSmall の大小は階数でなく指標と読む場所の違い | thetaSmall, thetaLarge | 確 |
| 2-determinant-exchange | 2 | F2,F7 | 頂上の恒等式で L 値を掛けて割って入れ、定数の実体 ‖c‖=K‖I₀‖ が主張から消える | rowColExchangeIdentity_of_periods, exists_thetaLarge_eq_smul_of_isPeriodIdentity | 確 |
| 2-determinant-exchange | 20 | F6,F2 | equalRankThetaRatio は正規化した二乗で、定数が三つの符号の約束で出る | equalRankThetaRatio, exists_equalRankThetaRatio_eq_const | 確 |
| 2-determinant-exchange | 21 | F8 | 絶対値 1 の数が Circle・‖·‖=1・η conj η=1 など 4 通りに書かれる | adjointDatumPhase, frameTorus | 確 |
| 2-determinant-exchange | 22 | F8,F2 | フォック・ベクトルのモーメントが ENNReal で ≠⊤ と toReal がくり返され、定数は毎回 ∃ | fockMoment, integrableKernelBound | 確 |
| 2-determinant-exchange | 23 | F8 | 重み μ が ℤ と ℕ を行き来する | SplitTameChar, exchangeSection | 確 |
| 2-determinant-exchange | 24a | F8 | 途中は lValueProdInt（ℤ）、最後は lValueProd（ℕ）で変換が要る | lValueProd, lValueProdInt | 確 |
| 2-determinant-exchange | 24b | F8,F1 | matchedPoly の指数が ℕ の切り捨ての引き算で、docstring が断っている | matchedPoly | 確 |
| 2-determinant-exchange | 24c | F6 | ∣·∣^(n/2) が √(ideleAbs …)^card n と書かれ名前がない |  | 確 |
| 2-determinant-exchange | 25 | F5,F1 | 実ヴェイユ表現の重み ⌊n/2⌋−μ が 3 通りに書かれ、hγ の形で仮定に渡される | targetWeight | 確 |
| 2-determinant-exchange | 26 | F5,F7 | 降下の主張が 5 段に重なり、最後は removePlaneVector を忘れて ∃ x₀ になる | of_planeConstantTerm_eq, removePlaneVector_spec, exists_…_removing_planes | 確 |
| 2-determinant-exchange | 27 | F4 | いつも成り立つ等式 h_std を、ε を自由にしたまま仮定に取っている | IntegralFrame.rowDatumScalar_spec | 確 |
| 2-determinant-exchange | 28 | F1,F5 | [U(0)] の体積が 1 と分かっているのに記号のまま主張に出る | integral_one_quotMeasure_of_isEmpty | 混 |
| 2-determinant-exchange | 29a | F5 | 枠 (1;0) のグラム行列の補題が二つある | gram_signMatrix_fromRows_one_zero, gram_sum_fromRows_one_zero | 確 |
| 2-determinant-exchange | 29b | F5 | 反対の空間 flipSpace U と W.neg が二つあり、同じ形の補題がある | neg_mem_flipSpace_Gamma_iff, neg_mem_neg_Gamma_iff | 混 |
| 2-determinant-exchange | 29c | F5 | adeleMatrix の逆と fromRows の積の補題が 3 本ある | adeleMatrix_inv_sum_mul_mul_fromRows, map_snd_adeleMatrix_inv_mul, atRealPlace_i | 確 |
| 2-determinant-exchange | 29d | F5 | thetaLarge 版と thetaSmall 版がほぼ同じ補題として並ぶ | hasIntegrableTerms_and_centreCoeff_thetaLarge_eq_zero | 確 |
| 2-determinant-exchange | 29e | F5 | 後者は前者を (B z)⁻¹ • v に使うだけ | exists_thetaLarge_cone_eq_mul, exists_thetaLarge_cone_eq | 確 |
| 2-determinant-exchange | 29f | F5 | coneMellin と integral_pos の中に同じ積分がある | coneMellin, HasPosMellinTransform.integral_pos | 確 |
| 2-determinant-exchange | 29g | F5 | 明示版の _spec と存在版の補題が組で並ぶ | evalStackedDetFactors_spec, exists_eval_stackedDet_eq, integrableKernelBound_spe | 確 |
| 2-determinant-exchange | 29h | F5 | 後者は前者の 3 行の特殊化 |  | 確 |
| 2-determinant-exchange | 29i | F5 | up/down の鏡像の補題が対で並び、up だけ評価の補題が 3 本ある | modKernel_single_sum_left, upIntegrand, downIntegrand, pairLift_comp_pairTranspo | 確 |
| 2-determinant-exchange | 3 | F4,F2 | RowColExchangeIdentity がシュワルツ性・名無しの定数・符号の無い C・任意の ℓ を束ねる | RowColExchangeIdentity | 確 |
| 2-determinant-exchange | 30 | F7 | 既にある補題を連言で束ねた主張がある | isForm_neg_iff_and_integral_neg, equivariant_and_exists_sum_eq_of_areMatched | 確 |
| 2-determinant-exchange | 31 | F6,F9 | 階数の関係が添字型 6・同値 4・等式 2 に散らばり、読む人が解く必要がある | exists_stdClassSum_eq_mul_integral_modKernel | 確 |
| 2-determinant-exchange | 32a | F1 | 殻の 2⁻¹ と 2 が bump の台を決める任意の数として直書きされる |  | 確 |
| 2-determinant-exchange | 32b | F1 | トーラスの指数 2・1 などが名前なしで書かれる | frameTorus | 混 |
| 2-determinant-exchange | 33 | F1 | 重みが -(-μ + ⌊N/2⌋) という整理されていない式で出る | IsTameFor.inv_rankTwist_inv | 確 |
| 2-determinant-exchange | 34a | F6 | _spec の名前に当たる定義が存在しない | frameBumpSection_spec, unitaryFrameBlocks_spec | 確 |
| 2-determinant-exchange | 34b | F6 | mul の位置だけが違う紛らわしい名前の二本がある | exists_stdClassSum_eq_mul_integral_modKernel, exists_mul_stdClassSum_eq_integral | 確 |
| 2-determinant-exchange | 34c | F6 | 名前が中身（定数であること等）を表さない | thetaLarge_eq_apply_one_of_even_rank, lineRotationMatrix_forms | 確 |
| 2-determinant-exchange | 36 | F2,F4 | 実体 coneDensity・coneMellin が主張では ∃ ρ・∃ B になり関係が読めない | HasPosMellinTransform, coneDensity, exists_coneIntegrand_eq_smul, coneMellin | 混 |
| 2-determinant-exchange | 37 | F5,F6 | 二本で符号の条件と y の型が違い、同じ u が別の符号を指す | exchange_of_matches, exists_rowColExchangeIdentity_of_even_rank | 確 |
| 2-determinant-exchange | 4 | F2 | 0<C を場合分けで作り、C*lValueProd≠0 が結論に重ねて入っている | exchange_identity, exchange_theorem | 確 |
| 2-determinant-exchange | 5 | F2 | 零かもしれない定数 κ・c′ が出どころの見えないまま主張に出る | standardMatchedPolynomial_classSum, exists_eq_mul_of_forall_polyVector | 混 |
| 2-determinant-exchange | 6 | F6,F1 | 「階数の差の半分」が e・t・d・z・添字式の 5 通りで書かれ、文字も他の意味と重なる | exchange_theorem | 確 |
| 2-determinant-exchange | 7 | F1,F5 | 負の符号の数と重みの同じ条件が 3 通りの数式で書かれる | exchange_identity, IsSquare | 確 |
| 2-determinant-exchange | 8 | F1,F3,F7 | 錐の指数 z+1 が名無しで、Poisson の側を Bool と match で cone/dualCone に分けている | RowColExchangeIdentity.cone, .dualCone, removePlaneVector, of_planeConstantTerm_ | 確 |
| 2-determinant-exchange | 9 | F5 | テータ核の項の公式が 4 回書かれ、前の因子と if…vacuumFactor に名前がない | thetaTerm_localDatum_of_eq_stdDatum, thetaTerm_eq_and_centreCoeff_eq_zero, theta | 確 |
| 2-onelift | A-1 | F2,F7,F8 | ひねりの定数 c′_ϑ が三段の ∃ と choose で運ばれ、三回の交換の定数も全部名無し | exists_mul_stdClassSum_modKernelStdSpace_eq_one, exists_mul_thirdExchangeLeftSid | 混 |
| 2-onelift | A-12 | F7,F2 | 担い手の性質の主張が結論に出ない指標を仮定に取り、順序 o は ∃、二つの結論を束ねる | carrierForm_mem_rapidOfLevel_and_isAdelicHol, carrierForm_ne_zero | 混 |
| 2-onelift | A-13 | F7 | 交換の等式そのものを無名の K と c について仮定 h_exchange として受け直している | integrable_and_mul_stdClassSum_eq_integral_mul, mul_stdClassSum_eq_integral_mul_ | 混 |
| 2-onelift | A-14f | F3 | signedRowSubst が if s j = 1 で二つの式を切り替える | signedRowSubst | 確 |
| 2-onelift | A-17 | F6,F8 | ϑ の型が TameChar と Twist で行き来し、「ひねりなし」が三通りに書かれる | TameChar, Twist, twistedChiMPow, forgetTwist | 確 |
| 2-onelift | A-19b | F6 | 「左辺」の名前が何の左辺か分からない | thirdExchangeLeftSide, leftSideSeries, leftSideSeriesScale, leftSidePhase | 確 |
| 2-onelift | A-19e | F6 | carrierCoeff の 𝖺 そのものに名前の付いた定義がない | carrierCoeff | 確 |
| 2-onelift | A-2 | F3,F1 | 三つの組が Option ℤˣ で番号づけられ、点 m・m/2・7(m/2)+k/2 と指数が直書き | signPoint, mainPairPoint, exchangePair, heckeValueProd | 混 |
| 2-onelift | A-29 | F3,F9 | 行の固定群を Subgroup.copy で作り、主張の両辺に if がある | FixesColsOff, rowStabilizer, columnDatum | 確 |
| 2-onelift | A-8-4 | F5 | 前者は後者の両辺に c″ を掛けただけ | exists_mul_firstFactorPairing_eq, exists_mul_thirdExchangeLeftSide_eq_choiceFn | 確 |
| 2-onelift | A-8-5 | F5 | twistedChiMod と同じ式が別の補題の結論に生で出る | twistedChiMod, isTameFor_twistedChiMPow | 確 |
| 2-onelift | D-1 | F2,F7 | 共役のノルムの式で定数が三段の ∃ になり、半分は既に名前があるのに主張は ∃ のまま | map_trivialLift, exists_norm_map_inner_trivialLift_eq_mul, exists_log_norm_map_n | 確（下請け） |
| 2-onelift | D-10 | F5,F8 | U(1) の類数・類の添字・主合同レベル・安定化群の条件が別々の形で出る | LValueData.chosenLevel, Data.chosenLevel, TrivialLiftIndex, liftPoint | 確（下請け） |
| 2-onelift | D-11b | F6 | trivialLiftLogError は error という名前だが中身は L 値の対数で、k が自由変数 | trivialLiftLogError | 確（下請け） |
| 2-onelift | D-12a | F7 | 定数の仕様という名の _spec に別々の三つの事実が束ねられている | trivialLiftLogConstant_spec | 確（下請け） |
| 2-onelift | D-12b | F7,F6 | starConjugateEmbedding_spec の連言で一つ目は rfl に近く、名前の Embedding も合わない | starConjugateEmbedding_spec | 確（下請け） |
| 2-onelift | D-12c | F7 | emptyRowPair_spec が連言で束ねられている | emptyRowPair_spec | 確（下請け） |
| 2-onelift | D-13 | F6,F4 | HasEmptyRow・flat・行の長さ 0 の三通りの言い方があり、HasLiftRank を抱えている | HasEmptyRow, HasLiftRank, HasEmptyRow.hasLiftRank | 確（下請け） |
| 2-onelift | D-14 | F6 | m・q・p・l・z・c・X・H・j・t・ψ・χ や tame character・normalized が別々の意味で使われる |  | 確（下請け） |
| 2-onelift | D-19a | F5 | Commute の補題とその適用形が二本ある | commute_algFormRep_scalarFin, algFormRep_scalarFin_apply_comm | 確（下請け） |
| 2-onelift | D-19b | F5 | 仮定がまったく同じ二つの定理があり、前者は後者のためだけに使われる |  | 確（下請け） |
| 2-onelift | D-19d | F5 | 行が空のときの核の座標の補題が二本ある | kernelForm_of_rowLength_eq_zero, kernelForm_eq_modKernelStdSpace_of_hasEmptyRow | 確（下請け） |
| 2-onelift | D-19e | F5 | 正規化の係数 vacuumScale^n (π̄·jetScale)^J が三か所に同じ式で出る | smul_kernelForm_apply, CriticalPair.trivialLift, algPartLiftScale | 混（下請け） |
| 2-onelift | D-2 | F1 | x^30・x^33・x^34・4f・8f が主張に直書きで積み上がる | normSqAt_trivialLift_le, chosenGroupOrder_mul_denomBound_sq_le, norm_map_integra | 確（下請け） |
| 2-onelift | D-20 | F8 | ‖φ‖² の型が ℂ・ℝ・inner など場所ごとに違う | algPart, normSqAt, trivialLift | 確（下請け） |
| 2-onelift | D-22c | F6 | LValueData の名前が中身（U(1) からの持ち上げのデータ）を表さない | LValueData, CriticalPair.lValueData | 確（下請け） |
| 2-onelift | D-22d | F6 | chosenGroupOrder の名前から安定化群の位数の公倍数という役割が読めない | chosenGroupOrder | 確（下請け） |
| 2-onelift | D-23 | F7,F5 | 共役データを等式の仮定でつなぎ、同じ共役データを二通りに述べている | map_trivialLift, map_pairWeilFinite_blockDatum | 混（下請け） |
| 2-onelift | D-24a | F5 | vacuumScale ^ card (n × Unit) と ^ card n が同じ数を二通りに書く | vacuumScale | 確（下請け） |
| 2-onelift | D-24c | F9 | 主張の中の略記だけの let u := TameChar.one で .one と u が混ざる | TameChar.one | 確（下請け） |
| 2-onelift | D-24d | F6 | testColumn の引数名がほかと違う | testColumn | 確（下請け） |
| 2-onelift | D-24f | F9 | emptyRowPair の docstring が中身を言わず、偶数性は _spec 側で要求する | emptyRowPair | 確（下請け） |
| 2-onelift | D-24g | F8 | U(1) の元の表し方が三つあり、変換が主張に出る | centralRep, normalizedCentralOp | 確（下請け） |
| 2-onelift | D-24h | F9 | X に依存する事実を instance で運んでいる | charW_hasWeight, charV_hasWeight | 確（下請け） |
| 2-onelift | D-4 | F6,F5 | trivialLift が二つあり、trivial が何を指すか docstring ごとに違う | LValueData.trivialLift, CriticalPair.trivialLift | 確（下請け） |
| 2-onelift | D-7 | F4 | 指標とその重さ・tame part を並べて持ち HasWeight で結ぶ形で、決まる量も欄にある | LValueData, CriticalPair, TameChar, detPeriod | 混（下請け） |
| 2-onelift | D-8 | F7 | 直線を入れる添字が Nonempty.some で選ばれ、選び方によらないことが主張にない | arbitraryIndexEmbedding, nonempty_unit_embedding, descentPair, testColumn | 確（下請け） |
| 2-onelift | D-9 | F5,F6 | 同じテータ核の別の姿に別の名前が付き、どれがどれの特殊化か読めない | kernelValue, kernelForm, pointKernel, modKernelStdSpace | 混（下請け） |
| 2-upperbound-objects-divisibility | D3a | F3 | twistModulus の Bool の引数で ϖ^c Q と ϖ^c を選んでいる | twistModulus | 確 |
| 2-upperbound-objects-divisibility | F8b | F6 | 「lift」と「chain」の指標の名前の使い分けの規則が読めない | liftChar, chainChar, liftTamePart, chainTamePart | 確 |
| determinant-onelift | 10b | F1 | L 値の側で x^33・x^34・x^42 などの指数が直書きされる |  | 確 |
| determinant-onelift | 11 | F5,F2 | L 値の比の積が二つの名前であり、同じ分解の補題が 3 本、同一主張の補題が 2 本ある | lRatioProd, CriticalPair.ratio, lValueProd_mul_inv_eq, L_mul_inv | 確 |
| determinant-onelift | 12 | F5 | quotientRatio・turnRatio・IsRamifiedRatio が同じ形なのに別々に定義されている | quotientRatio, turnRatio, IsRamifiedRatio | 確 |
| determinant-onelift | 13 | F5 | U(1)→U(2z) の持ち上げのノルムの定数が 3 回書かれている | trivialLiftNormFactor, trivialLiftVolumeFactor, inner_trivialLift_self_eq_L | 確 |
| determinant-onelift | 17 | F4 | 主な組 IsMainPair が、試験形式を作る 4 つの塊の添字型 RankOneIndex を欄に含む | RankOneIndex, IsMainPair, HasLiftRank | 確 |
| determinant-onelift | 20 | F6,F5 | ひねりの冪と自明なひねりが何通りもあり、liftDeterminant ϑ j は実は ϑ^j での値 | TameChar.pow, MFoldTwist.powTwist, liftDeterminant | 確 |
| determinant-onelift | 21 | F6,F5 | trivialLift の trivial は定数関数 1 の意味で自明なひねりでなく、同名が 2 つある | LValueData.trivialLift, CriticalPair.trivialLift | 混 |
| determinant-onelift | 22 | F7,F2,F6 | 貼り合わせの twistFactor c′_ϑ が choose で取られ、ヘッケ値との関係の定数 C が名無し | exists_mul_firstFactorPairing_eq, twistFactor, heckeValueProd_div_eq | 確 |
| determinant-onelift | 23 | F2 | 交換の恒等式の定数の符号と零が主張の中で宙に浮き、非零の節が重複している | exchange_identity, RowColExchangeIdentity, SquareCommutes | 混 |
| determinant-onelift | 7 | F3 | 三回の交換を Option ℤˣ で番号づけ、点やひねりを getD・if で取り出している | exchangePair, heckeValueProd, signPoint | 確 |
| reduction-derivatives | 20c | F9,F1 | CriticalPair の docstring は「A pair」だけで、negWeight ≤ 4b の 4b に説明がない | CriticalPair | 確 |
| upperbound | 9b | F3 | twistModulus が真偽値の引数 b で法を選んでいる | twistModulus | 確 |

### T12　p 進・整・高さ・格子（42 行）

報告ごと：`2-upperbound-seesaw` 13、`congruences` 12、`2-congruences-firstorder` 8、`reduction-derivatives` 4、`2-onelift` 3、`2-congruences-lifting-localloss` 1、`determinant-onelift` 1

| 報告 | 番号 | 型 | 何が起きているか | 宣言 | 確かさ |
|---|---|---|---|---|---|
| 2-congruences-firstorder | 6a | F5 | フロベニウスの値という同じ複素数が三通りに書かれている | frobValue, normalizingAvatar, liftHeckeRoot | 確 |
| 2-congruences-firstorder | 6b | F5,F6 | 同じ環が EllAdicIntegers と intQpBar ℓ の二つの名前で書かれる | EllAdicIntegers, intQpBar, integralDetOneSub | 確 |
| 2-congruences-firstorder | d1 | F9 | 仮定 h_comb の ιℓ.symm (d p) は d : ℂ で書けば要らず、結論と向きが混ざる | exists_diagonal_mem_norm_ge | 混 |
| 2-congruences-firstorder | d2 | F5 | 鎖の起点の ιℓ.symm (normalizingAvatar …) は frobValue に等しく要らなさそう | prod_X_sub_C_dvd_comp_of_hasHeckePolyAt, eventually_exists_hasRootChain, exists_ | 混 |
| 2-congruences-firstorder | d3 | F9 | Ribet の元の ℓ 進係数を複素の形式に掛ける所で ιℓ.symm は本当に要る | diagOp_toSmoothForm_typeProjection, diagOp | 確 |
| 2-congruences-firstorder | d4 | F9 | ℓ 進の跡を形式に掛ける所は要るが、heckeAction で書けば式から消える | weightedSum_mul_heckeAction_eq_of_eigen, tameTrace_smul_eq_diamond_sub_one, tame | 確 |
| 2-congruences-firstorder | d5 | F9 | 証明内の固有値の往復と整多項式 e を ℂ に戻す所は本当に要る | exists_operator_ellVal_le_liftValuationBound | 確 |
| 2-congruences-firstorder | d6 | F5 | algebraMap EllAdicIntegers ℂ も同じことで、応用では同じ複素数が三通りに書かれる | EllAdicIntegers, normalizingAvatar, frobValue | 混 |
| 2-congruences-lifting-localloss | C18g | F8,F6 | 同じ「埋め込み」が g・γ・σ・文字の四つの型で現れ、跳びの添字の型もそろわない | coefficientEmbedding, complexEmbeddingOf, letterJumps | 確 |
| 2-onelift | D-17 | F1 | denomBound の指数が名前のない式で、2z は階数 card n なのに p.z で書かれる | denomBound | 確（下請け） |
| 2-onelift | D-5 | F5,F8,F6 | 「ℓ で整」の言い方が五通り、ℓ 進の埋め込みの型が四通りある | weylGauge, integralForms, integralAway, embValRing | 混（下請け） |
| 2-onelift | D-6 | F4,F6 | IsIntegralMeasure は ϑ を取るが Q しか使わず、中身は群環の元なのに ∃ で展開してある | TameChar.IsIntegralMeasure, kernelPairing, TrivialLiftIndex, pointDatum | 確（下請け） |
| 2-upperbound-seesaw | B2 | F1,F5 | 格子の尺度の指数が (s+2)/2、(m−j+1)/2 などと三通りに書かれている | divStar, latticeScale, lineIdele_divStar_pow, SpansLattice | 確 |
| 2-upperbound-seesaw | B3 | F3,F1 | 列の「真ん中」「前半」「次数の正負」が 5 通りの不等式で書かれている | eq_rev_iff, eq_rev_iff_of_odd, gradeOf | 確 |
| 2-upperbound-seesaw | B7b | F1 | powerIdele の指数 a^(s−i)·ā^(−1−i) の出どころが書かれていない | powerIdele | 推 |
| 2-upperbound-seesaw | B7c | F1 | stringSign と negCount = (s+1)/2 に数が直に書かれている | stringSign, negCount | 確 |
| 2-upperbound-seesaw | C5 | F3 | 奇数の s と偶数の s の別の構成が一つの式の if に入っている | gradedLatticeBasis, lineIdele, gluedGram, gluedFrameRows_spec | 混 |
| 2-upperbound-seesaw | E1 | F5 | lineIdele は gradedLatticeBasis の対角成分の写し | lineIdele, gradedLatticeBasis | 確 |
| 2-upperbound-seesaw | E2 | F5 | stringLineValue と同じ式が前の主張に直書きされている | stringLineValue, gradedBasisCoords, mem_lattice_iff | 確 |
| 2-upperbound-seesaw | E3 | F5,F8 | 「g Λ」の書き方が四通り、格子の型が AddSubgroup と Submodule の二通り | stdLattice, V.lattice, zeroTermLattice, neighbourLattice | 確 |
| 2-upperbound-seesaw | E9 | F5 | inv_xFin_mulVec_mem_of_spansLattice は mem_lattice_iff の特別な場合に見える | inv_xFin_mulVec_mem_of_spansLattice, mem_lattice_iff | 推 |
| 2-upperbound-seesaw | G4 | F7 | 「ある素点 w で …」という存在を有限集合 stringPoles の Nonempty で述べている | stringPoles, localPoleQuotient_spec | 確 |
| 2-upperbound-seesaw | H3 | F8 | 格子が AddSubgroup と Submodule (Ô E) の二つの型で持たれている（E3） | stdLattice, latticePlus | 確 |
| 2-upperbound-seesaw | H5 | F8 | 「同じ付値を持つ」が ∀ w, v(x w) = v(y w) と直書きされ、付値の書き方も二通り | MatchesDenominators, powerIdele | 確 |
| 2-upperbound-seesaw | I7 | F2 | SpansLattice が ∃ k ∈ intGL の存在で、補題は毎回 k を取り出して使う | Grading.SpansLattice | 混 |
| congruences | 20b | F5 | 整性が一方は ι での整性、他方は全ての PadicPlace での整性と食い違う | IsTestForm, DenominatorLe | 確 |
| congruences | 3b | F5 | ClearsProjection が PadicPlace.ofIso を使わず埋め込みを二度展開して書いている | ClearsProjection, PadicPlace.ofIso | 確 |
| congruences | p進-1 | F9 | 出口の述語は順方向 ‖ι x‖ と integralForms だけで逆写像は定義に出ない（要らない） | IsRegularFamily, HasDenominatorsLe, DenominatorLe, IsTestForm | 確 |
| congruences | p進-10 | F9 | 出口で PrimePadicIso の κ.2 を PadicIso κ.1 に包み直している（型が三つの件） | PrimePadicIso, PadicIso | 確 |
| congruences | p進-2 | F9 | ℓ 進指標から複素指標を作る所は逆向きが本質だが、1 の冪根の範囲の逆で足りるはず | exists_tameChar_invAvatar_eq | 混 |
| congruences | p進-3 | F9 | ℓ 進係数で複素作用素を足し合わせる所（分母を払う作用素）は逆写像が要る | exists_diagonal_mem_norm_ge | 確 |
| congruences | p進-4 | F9 | ℓ 進ヘッケ環の元を複素の形式に働かせる所と EllAdicIntegers の Algebra は逆写像が要る | EllAdicIntegers, heckeAction | 確 |
| congruences | p進-5 | F5 | ιℓ.symm (normalizingAvatar O y.frob) は複素数 frobValue⁻¹ を直に書けるはず（要らなさそう） | normalizingAvatar, normalizingAvatar_eq_of_isFrob_inv | 推 |
| congruences | p進-6 | F9 | complexEmbeddingOf は ιℓ ∘ σ = g⁻¹ ∘ e と順方向で特徴づけられる（要らなさそう） | complexEmbeddingOf | 推 |
| congruences | p進-7 | F9 | ℓ 進整数係数の多項式を複素係数に写す所は代数的係数なら埋め込みで足りるかもしれない | EllAdicIntegers | 推 |
| congruences | p進-8 | F9 | invAvatar、HasLiftTrace、L 値比の評価などは順方向だけで済んでいる | TameChar.invAvatar, normalizingAvatar, HasLiftTrace | 確 |
| congruences | p進-9 | F6 | invAvatar がインスタンス経由の ι に依存し、明示の ι とインスタンスの ιℓ が同じ定理に混ざる | invAvatar, PadicIso, ιℓ | 確 |
| determinant-onelift | 8 | F1 | ヘッケ値の高さの評価に 10*m*x₁ と 6*denominatorBudget が直に出て出所が読めない | heightLe_inv_heckeValueProd_div, heightLe_inv_ratio, heightLe_liftDeterminant_ra | 確 |
| reduction-derivatives | 25a | F5 | 「行列で族を運ぶ」概念が四つあり、関係が書かれていない | ColengthDvd, IsOntoUpToColength, PrimePadicIso.Carries, IndexLe | 確 |
| reduction-derivatives | 25b | F8,F7 | 実数 c を取って中で自然数に戻し、⌊c⌋ の定義の docstring が主張とずれる | IsOntoUpToColength, colengthExponent, colengthExponent_spec | 確 |
| reduction-derivatives | 25c | F9 | 「素数の有限集合ごとの和が c 以下」が名前なしで五度書かれる | HeightLe, IndexLe, indexLe_of_colengthDvd | 確 |
| reduction-derivatives | 25d | F6 | normSqAt が TwistedLattice と LevelForm の二つで同じ名前 | normSqAt | 確 |

### T13　良いひねり：分母と合同（88 行）

報告ごと：`2-congruences-firstorder` 71、`congruences` 15、`2-onelift` 1、`determinant-onelift` 1

| 報告 | 番号 | 型 | 何が起きているか | 宣言 | 確かさ |
|---|---|---|---|---|---|
| 2-congruences-firstorder | 10a | F4,F6 | IsPrimeTriangle に素点と無関係な a の性質が入り、同じ数を二通りに書き分ける | IsPrimeTriangle, prod_dvd, four_mul_sq_dvd | 確 |
| 2-congruences-firstorder | 10b | F2,F7 | 添字集合の構造である試験点 s が ∃ の中に隠れている | IsPrimeTriangle.exists_test_points | 確 |
| 2-congruences-firstorder | 10c | F4 | 結論の不等式 (card J + (s.card + 1)) * h ≤ c が構造体に入っている | IsPrimeTriangle | 確 |
| 2-congruences-firstorder | 10d | F6 | 一文字の h・c が応用側で sep・b などと呼び方が変わる | IsPrimeTriangle | 確 |
| 2-congruences-firstorder | 10e | F9 | 構造体の中で a⁻¹ を取り外で逆元を渡す二重の反転になっている | IsPrimeTriangle | 確 |
| 2-congruences-firstorder | 11a | F4,F6 | 6 フィールドに docstring がなく、別の降下対 pair の役割が名前から読めない | LiftGeneratorData | 確 |
| 2-congruences-firstorder | 11b | F7 | type_spec 3 連言・hecke_spec 4 連言で、もとの ∃ を _spec に束ねた形 | IsLiftGenerator | 確 |
| 2-congruences-firstorder | 11c | F3,F5 | 同じ中身を ∃ で持つ abbrev で、基点 x₀ でだけ Selmer の評価を場合で選ぶ | IsLiftWithTwistedLattice | 確 |
| 2-congruences-firstorder | 11d | F3 | つなぎの補題の主張が let d' := if x = x₀ then … で始まり Decidable を取る | IsLiftGenerator.exists_weights_hasTwistedLattice | 確 |
| 2-congruences-firstorder | 11e | F6 | 惰性の元とスカラーが inertiaElement/scalar、γ/y、γ/ζ などファイルごとに呼び名が違う | LiftGeneratorData, ribet_columns | 確 |
| 2-congruences-firstorder | 12 | F4,F7 | CharacterRows が 16 引数・13 フィールドの存在の証人の束で、決まる量も入っている | CharacterRows, nonempty_characterRows | 確 |
| 2-congruences-firstorder | 13a | F4,F6 | 名前は費用だが三角形の条件も入り、b は結論の不等式 | HasTriangleCost | 確 |
| 2-congruences-firstorder | 13b | F9,F6 | 定義の言い換えが docstring 5 か所に全文コピーされ、集合の名前も A と L で違う | HasTriangleCost | 確 |
| 2-congruences-firstorder | 14a | F3 | J × Bool で τ j と共役の逆を選び、別の所では四つ組に変換している | withConjInv, idOrConjInv | 確 |
| 2-congruences-firstorder | 14b | F3,F5 | 主成分と指標の添字が Option (Fin t) と r ⊕ Fin t の二通りで橋渡しが要る | summandRep, summandCoordIndexEquiv, blockEquiv | 確 |
| 2-congruences-firstorder | 14c | F3 | 自明指標を Fin t の 0 番で表し、素点の指数の型も {e // 0 < e} と Fin t で違う | exists_isCommonRibetElement_addVal_le | 確 |
| 2-congruences-firstorder | 14f | F3 | if hx … else fallback、if S = ∅ と自然数の引き算などの if で場合を選ぶ定義 | blockDiagonalLatticeFamily, normFamilyFactor, galPlusRepresentative | 確 |
| 2-congruences-firstorder | 15a | F6 | 紐の多項式・変数・馴生成元・分離元・基点などの記号がファイルごとに違う | IsTraceIdeal, ribet_columns | 確 |
| 2-congruences-firstorder | 15b | F6 | δ・c・N・P・S・E・ψ などの一文字が別の意味で使い回されている | normFamilyFactor | 確 |
| 2-congruences-firstorder | 16a | F2,F7 | 添字の型 J と ty が ∃ で出るが、実際は指数×試験点と第一成分で明示できる | exists_isPrimeTriangle, exists_taylorWilesPlaces_hasRootChain | 確 |
| 2-congruences-firstorder | 16b | F2 | 素点や元の添字集合 J・K・W を ∃ (Type) で出しているが明示できる | exists_ellVal_le_and_diagOp_mem_ellIntegralForms, exists_prod_sub_det_one_sub_eq | 混 |
| 2-congruences-firstorder | 16c | F2 | ∃ s₀ z、∃ F C U、円分指標の元の三段の ∃ など名無しの存在が渡り歩く | exists_areCoordinates_ribetGenerators, eventually_exists_inClass_sum_dualDefect_ | 確 |
| 2-congruences-firstorder | 17a | F7 | もとは ∃ の補題を def と _spec の対にしたものが 20 組以上あり、証明を引数に取る定義もある | integralDetOneSub, normalizedIntegralMultiple, cosetDerivativeFactor, characterI | 確 |
| 2-congruences-firstorder | 17b | F9 | 定義の docstring が定理の文のままで、定義される量が何か書いていない | cosetShiftMultiplier, cosetDerivativeFactor, normFamilyCoefficients | 確 |
| 2-congruences-firstorder | 17c | F9 | docstring が src に存在しない消えた補題の名前だけで説明している | familyCofactor, residueLogarithm, polynomialCoefficientHom | 確 |
| 2-congruences-firstorder | 17d | F7 | 最小の添字（無ければ 0）、choose、逆写像を和で書く定義がある | rootAvoidingIndex, familyPlaceIndex, relationKummerMap | 確 |
| 2-congruences-firstorder | 17e | F9 | _spec などの主張が let で始まるものが十個ほどある | mainLatticeSelmerBound_spec, clearPivotRow_spec, normFamilyCoefficients_spec | 確 |
| 2-congruences-firstorder | 17f | F7 | oddClassBound := Nat.find … の性質を Classical つきの三つの補題で取り出す | oddClassBound | 確 |
| 2-congruences-firstorder | 18a | F8 | 付値と上界が ENNReal・ℕ∞・ℕ・NNReal・ℝ を行き来し、自然数の量が ENNReal になっている | ellVal, addVal, liftValuationBound, denominatorError | 確 |
| 2-congruences-firstorder | 18b | F8 | sel ram : ENNReal に sel ≠ ⊤ の仮定が付いて回る | liftValuationBound, ribet_columns | 確 |
| 2-congruences-firstorder | 18c | F8 | 長さが ℕ と ℕ∞ に分かれ、toNat で落として _spec で失われないと言い直す | mainLatticeSelmerBound, exists_isCommonRibetElement_addVal_le | 確 |
| 2-congruences-firstorder | 18d | F8 | 分離の量（指数と元 C）、⌈·⌉₊ の上界、‖·‖ と ‖·‖₊ が混ざる | primePowDivisibilityBound | 確 |
| 2-congruences-firstorder | 19a | F7 | 「y は 𝓧 に支えを持つ」などを試験関数についての全称で書いている | exists_ellVal_le_and_diagOp_mem_ellIntegralForms, exists_diagOp_mem_ellIntegralF | 確 |
| 2-congruences-firstorder | 19b | F7 | 像の性質を値の大きい空間からの逆像の条件として述べている | exists_linearMap_eq_smul_mem_integralForms | 確 |
| 2-congruences-firstorder | 19c | F7 | 抽象的な性質 Good を引数に取りモデルに付いて回る性質を運ぶ | eventually_exists_twistedLattice_and_block_lattices, exists_diagonal_mem_norm_ge | 確 |
| 2-congruences-firstorder | 19d | F9 | IsCharacterCocycle の (c) は証明由来の条件で数学的な意味が書かれていない | IsCharacterCocycle | 混 |
| 2-congruences-firstorder | 19e | F7 | IsTameGeneratorFamily 0 q δ 1 とダミーの引数で条件を外している | IsTameGeneratorFamily | 確 |
| 2-congruences-firstorder | 19f | F3 | ofGalPlus は準同型でなく ∨ で述べ、半直積として書けば場合分けが消えそう | ofGalPlus, ofGalPlus_mul_eq_or, cyclotomicPlus | 混 |
| 2-congruences-firstorder | 19g | F7 | 先の成分に続く時に限り Kummer 写像で、Nonempty の証人は零写像 | TriangleEntry.kummerCandidate | 確 |
| 2-congruences-firstorder | 19h | F6 | 一か所だけ鎖の長さが t + 1 で、ほかは長さ t と t ≠ 0 | HasRootChain, heckeAction_mul_norm_mul_eq_zero | 確 |
| 2-congruences-firstorder | 1a | F1 | 付値の予算が五段に分かれ、段ごとに具体的な式が書き直されている | exists_isCommonRibetElement_addVal_le, ellVal_add_le_of_addVal_le, ribet_columns | 確 |
| 2-congruences-firstorder | 1b | F5 | ribet_columns は liftValuationBound を使わず式を開いて書いている | ribet_columns, liftValuationBound | 確 |
| 2-congruences-firstorder | 20a | F4 | IsCommonRibetElement に f でなく β の性質と f から決まる c が入っている | IsCommonRibetElement | 確 |
| 2-congruences-firstorder | 20c | F4 | IsTraceIdeal の引数 k は id と Prod.fst などの三通りでしか使わない | IsTraceIdeal | 確 |
| 2-congruences-firstorder | 20d | F4 | LocalChoice のデータ ind は tameUnit から決まる量 | LocalChoice, residueLogarithm | 確 |
| 2-congruences-firstorder | 20e | F4 | TriangleEntry にデータと証明、MayFollow に条件 10 個と損失の引数 n が入る | TriangleEntry, MayFollow | 確 |
| 2-congruences-firstorder | 21b | F1 | 仮定の範囲 4 * card n + 2 の出どころが主張から読めない | eventually_rootAvoidingIndex_spec, rootAvoidingIndex_spec | 混 |
| 2-congruences-firstorder | 21d | F1 | oddClassBound の上界 2^(4(N+t+3)^27)·classNumber が直書き | oddClassBound_le | 確 |
| 2-congruences-firstorder | 21f | F1 | 5040、4(…)²、ℓ^(3h)、t + 2 ≤ y、2 • などの数が並ぶ（出どころは読める） | CMFieldWithRoot5040, mul_prod_pow_sub_pow_dvd | 確 |
| 2-congruences-firstorder | 21h | F1,F6 | 役割の違う sel と ram の上界に同じ twistError を使う | twistError | 確 |
| 2-congruences-firstorder | 22a | F9 | 主張が長く、仮定 (1)–(7) や結論の (a)(b)(c) がコメントだけ | exists_isCommonRibetElement_addVal_le, ribet_columns, exists_ellVal_le_and_diagO | 確 |
| 2-congruences-firstorder | 22b | F5 | 型つき表現と二次関係の「全ての水準で」の二条件が四か所に対で出る | h_isRepOfType, h_quad | 確 |
| 2-congruences-firstorder | 23a | F9 | OnePrime.lean は中身が純代数で名前空間は New.Patching | OnePrime | 確 |
| 2-congruences-firstorder | 23b | F9 | 名前空間が New.Selmer・New.Patching・New・ルートと混在し手書きの接頭辞もある | New.Selmer, New.Patching | 確 |
| 2-congruences-firstorder | 23c | F9 | 表題コメントが応用先ではなく同じファイルの主定理を挙げている | exists_isCommonRibetElement_addVal_le | 確 |
| 2-congruences-firstorder | 23d | F6 | 節名 RibetElement が別ファイルと同名で、三ファイルの節名が同じ RibetFirstOrder | RibetElement, RibetFirstOrder | 確 |
| 2-congruences-firstorder | 23e | F9 | denominatorError の三つ目の項の説明が、このフォルダでの c² の現れ方と直接は結びつかない | denominatorError | 混 |
| 2-congruences-firstorder | 25 | F6 | Λ・X などが作用素・代数・環・変数と別の意味で使われ、docstring の L f は定義名 weightedSum | weightedSum, aevalHecke | 確 |
| 2-congruences-firstorder | 2a | F1 | halfGap * h と halfGap ^ 22 * h が名無しで 6 か所以上にくり返される | IsPrimeTriangle, clearingBound | 確 |
| 2-congruences-firstorder | 2b | F2 | h が ∃ で名無しに出て、その性質が仮定として五つの定理を渡り歩く | exists_cyclotomicChar_pow_sub_one_dvd, ribet_columns | 混 |
| 2-congruences-firstorder | 2c | F3 | 「ℓ ≤ halfGap² ∨ h = 0」の選言で大きい ℓ では損失なしの場合分けをしている | exists_cyclotomicChar_pow_sub_one_dvd | 確 |
| 2-congruences-firstorder | 3 | F1 | 馴の費用 2 * ram + 8 * D.f * v(N) が名無しで三か所に書かれる | exists_tame_relations, ellVal_add_le_of_addVal_le | 確 |
| 2-congruences-firstorder | 4 | F1 | 法の 2 * (card n)! が名無しで 6 か所にあり、ν が大きいという条件も式のまま | IsReductionMod, exists_diagOp_mem_ellIntegralForms | 確 |
| 2-congruences-firstorder | 5a | F1 | c² と N • N • の掛け算で全体に N³ が掛かるが、主張では 2v(N) と v(N) に分かれて見える | exists_ellVal_le_and_diagOp_mem_ellIntegralForms, normFamilyFactor | 確 |
| 2-congruences-firstorder | 5b | F6 | 同じ整数が c・n・N・D.chosenGroupOrder と四通りに呼ばれる | BaseLevel, chosenGroupOrder | 確 |
| 2-congruences-firstorder | 7 | F6 | 紐のイデアルが似た名前で別の環の別物になり、IsTraceIdeal は名前と中身がずれる | traceIdeal, traceLeftIdeal, tieIdeal, tiedIdeal, IsTraceIdeal | 確 |
| 2-congruences-firstorder | 8 | F7,F2 | 全ての跡のイデアルについての高階の仮定を一組にしか使わず、∃ f をほどき直している | exists_heckeAlgebra_ribetElement, IsCommonRibetElement, tiedIdeal | 確 |
| 2-congruences-firstorder | 9a | F5 | Ribet の元の存在が三つの名前で重なり、三つ目は言い換えだけ | exists_isCommonRibetElement_addVal_le, ribet_columns, exists_isCommonRibetElemen | 確 |
| 2-congruences-firstorder | 9b | F5 | 出口の二定理で前者は DenominatorLe を量化の順を変えて開いただけ | exists_operator_det_clearingBound, denominatorLe_clearingBound | 確 |
| 2-congruences-firstorder | 9c | F5,F8 | 固有値の評価から行列式の評価への補題が ‖·‖₊ 版と ellVal・exp 版の二つある | pow_finrank_le_nnnorm_det, exp_le_norm_det_smul_of_ellVal_le | 確 |
| 2-congruences-firstorder | 9d | F5,F9 | 述語とそれをほどいた形が並び、定義が使う側のファイルより後ろにある | IsNonzeroIn, IsWeakLift, IsCongruent, HasLiftTrace | 確 |
| 2-onelift | A-22 | F4 | DenominatorLe が存在する作用素 Λ と結論の不等式二つを一つの述語にしている | Selmer.DenominatorLe | 確 |
| congruences | 10a | F4,F7 | LiftGeneratorData に docstring がなく、IsLiftGenerator は _spec の連言で結局 ∃ に戻る | LiftGeneratorData, IsLiftGenerator, liftGenerators | 確 |
| congruences | 10b | F3 | IsLiftWithTwistedLattice に x = x₀ で場合を選ぶ節がある | IsLiftWithTwistedLattice | 確 |
| congruences | 10c | F6 | 群環の元の引数名が E で体 D.E と紛らわしく、ほかでは e₀ と呼ぶ | IsLiftGenerator | 確 |
| congruences | 11 | F9 | 結論の PreservesHeckeEigenspaces を唯一の呼び出し側が捨てている | PreservesHeckeEigenspaces, exists_operator_ellVal_le_liftValuationBound | 確 |
| congruences | 16b | F1 | denominatorError の四項や無視できる補題の指数 2000・999 などが名無しの数で並ぶ | denominatorError, localDefectBound, IsNegligible, oddClassBound | 確 |
| congruences | 17 | F8 | 同種の量が ℕ・NNReal・ENNReal・ℝ を行き来し、自然数の denominatorError が ENNReal | denominatorError, clearingBound, twistError, regularDenominatorBound | 確 |
| congruences | 1a | F4 | IsDenominatorBound は上界 γ を取るのに IsRegularFamily のフィールドが regularDenominatorBound に固定し import を増やす | IsRegularFamily, IsDenominatorBound, regularDenominatorBound | 確 |
| congruences | 1b | F1,F5 | 出口が regularDenominatorBound の名を使わず同じ式を三か所に直書きしている | exists_isRegularFamily, exists_mFoldTwist_hasDenominatorsLe, sum_clearingBound_a | 確 |
| congruences | 23a | F9 | IsRegularFamily の docstring が上界の regularDenominatorBound への固定に触れていない | IsRegularFamily | 確 |
| congruences | 23b | F9 | docstring が本文で three properties、末尾で four properties と言う | exists_mFoldTwist_hasDenominatorsLe | 確 |
| congruences | 2a | F6,F1 | twistError が分岐・セルマー長・L 値比の三つの上界を兼ね、ram と sel にも同じ値を入れる | twistError, liftValuationBound | 確 |
| congruences | 2b | F1 | clearingBound の (1+2t)·twistError が sel 1 個と ram 2t 個の和だと式から読めない | clearingBound, add_denominatorError_le_mul_clearingBound | 確 |
| congruences | 3a | F5,F2 | 「分母を払う作用素がある」が四通りに書かれ、展開形の定理と包み直しが並ぶ | ClearsProjection, Selmer.DenominatorLe, exists_operator_det_clearingBound, denom | 確 |
| congruences | 4 | F4,F5 | 性質の違う clearsProjection と mainPair を同じ β で束ね、片方をわざわざ弱めて合わせる | HasDenominatorsLe, ClearsProjection, mainPair | 確 |
| congruences | 5b | F7 | oddClassBound が Nat.find による最小の値として定義されている | oddClassBound | 確 |
| determinant-onelift | 14a | F5,F2 | 「射影の分母を払う」が ClearsProjection と DenominatorLe の二つの定義である | ClearsProjection, Selmer.DenominatorLe | 確 |

### T14　セルマー群・ガロア表現・局所の損失（230 行）

報告ごと：`2-congruences-lifting-localloss` 99、`2-congruences-selmer-galoisreps` 98、`congruences` 28、`2-congruences-firstorder` 5

| 報告 | 番号 | 型 | 何が起きているか | 宣言 | 確かさ |
|---|---|---|---|---|---|
| 2-congruences-firstorder | 14e | F3 | shaLocalSet の自然数の引数が 0 かどうかの旗として使われている | shaLocalSet, evenClasses | 確 |
| 2-congruences-firstorder | 20b | F4,F2 | IsAuxTwist で馴生成元が ∃、上界 c が引数になっている | IsAuxTwist | 確 |
| 2-congruences-firstorder | 21c | F1 | (D.r + D.t) * D.r と ℓ^i - 1 の最小公倍数が直書きされている | isTameType_atLevelPrime | 確 |
| 2-congruences-firstorder | 21g | F1 | 指標一個の費用 defectBound / D.t と localDefectBound の 4f の出どころ | sum_index_mul_defectBound_le, localDefectBound | 推 |
| 2-congruences-firstorder | 24 | F6 | IsConjSelfDual の t（自然数の引き算）と指標の数・鎖の長さ・D.t が同じ t | IsConjSelfDual | 確 |
| 2-congruences-lifting-localloss | C10a | F7 | 「ある j ≤ m」の存在が min'（無ければ 0）と _spec の欄に置き換わっている | mainSummandWeightIndex, IsMainSummandWeights | 確 |
| 2-congruences-lifting-localloss | C10b | F7,F3 | 「どれかの成分の跳び」が Option を返す最小添字の定義になり、束ねない版と違う | summandJumpIndex, IsSummandClass | 確 |
| 2-congruences-lifting-localloss | C10c | F7 | firstThinCut が min.untopD 0 で、意味のある「一番近い切り口」と結びついていない | Letter.firstThinCut, IsNearestCut | 確 |
| 2-congruences-lifting-localloss | C10d | F7 | jumpSetAt が surjInv で g を選び、選び方に依らないかは主張から読めない | jumpSetAt | 確 |
| 2-congruences-lifting-localloss | C10e | F7 | 埋め込みの選択が choose_spec で、instance なので見えにくい | localChart | 確 |
| 2-congruences-lifting-localloss | C11a | F7 | 構成として読める定義＋_spec だが docstring が構成の説明になっていない | monicDepthPolynomial, stepBackRootExponent, ramificationRootFixer | 確 |
| 2-congruences-lifting-localloss | C11b | F9 | scaledCupLattice の docstring が元の存在定理の主張のままで一行の定義と合わない | scaledCupLattice | 確 |
| 2-congruences-lifting-localloss | C11c | F7 | 「可逆元で割る」一手などの証明の途中の式に名前を付けただけの定義 | initialLiftIdealExponent, zTauDisplacementQuotient, dividedLatticeCoboundary, in | 確 |
| 2-congruences-lifting-localloss | C11d | F7,F9 | 線形写像をタクティクのブロックで定義し部分型で仕様を抱えている | coordRetractWithSpec, coordRetract | 確 |
| 2-congruences-lifting-localloss | C11e | F7 | 定義の無い _spec で中身は三つの連言 | wittFst_kerWithOrders_spec | 確 |
| 2-congruences-lifting-localloss | C12a | F5 | 束ねた版と束ねない版、連言でまとめた版などほぼ同じ主張が並ぶ | normLength_dualDefect_le_of_isSummandClass, summand_defect_le_at_place, hasJumps | 確 |
| 2-congruences-lifting-localloss | C12b | F5 | scaledCupLattice そのものの ⨅ について同じ式の補題が二つある | relLength_iInf_comap_deepConstants_le, scaledCupLattice_spec | 確 |
| 2-congruences-lifting-localloss | C12c | F5 | 所属の補題がほぼ同じ形で対になって二つずつある | mem_pointsOver_of_le, mem_pointsOver_of_exponent_le, mem_stopPoints_of_le | 確 |
| 2-congruences-lifting-localloss | C12d | F5,F6 | 左右の鏡像の補題の対が多く、一組は名前が対になっていない | isSafeMoveFst_of_neg_le_jumps, isSafeMoveSnd_of_up | 確 |
| 2-congruences-lifting-localloss | C12e | F5 | 同じ形の仮定 8 * e ≤ p^(J+1) などが二度書かれる | PairingSide.add_add_padicValNat_factorial_le, killsCokernel_zero_of_jumps_le | 確 |
| 2-congruences-lifting-localloss | C12f | F5 | 定義の言い換えだけの補題がある | mem_deepElements_iff_mem_range_and_invariantsMod, mem_twoWindows_union_iff | 確 |
| 2-congruences-lifting-localloss | C12g | F6 | 短い名前が同じ fitsWindows_letterJumps が名前空間違いで別の補題 | fitsWindows_letterJumps | 確 |
| 2-congruences-lifting-localloss | C13a | F5 | 「深い」という同じ考えが四通りに定義されている | invariantsMod, deepElements, constantsModE, deepConstants | 確 |
| 2-congruences-lifting-localloss | C13b | F5,F6 | 「定数 c の上にある」が四通りに書かれている | LiesOver, pointsOver, deepElements, kerWithOrders | 確 |
| 2-congruences-lifting-localloss | C14a | F6 | m・M・W・b・a・t など同じ記号が別の意味で使われ、隣の定理で M の意味が違う | CrystallineSizes, CutSizes | 確 |
| 2-congruences-lifting-localloss | C14b | F6 | 素数が LocalLoss で ℓ、Lifting で p で、型クラスの書き方も混じる | ThePrime | 確 |
| 2-congruences-lifting-localloss | C15a | F6 | 「厚い／b」が th・T・IsBLetter・thick letter・b-place と 5 通りに呼ばれる | IsBLetter, HasThinSuccessors, LettersReadThick | 確 |
| 2-congruences-lifting-localloss | C15b | F6 | 位数がファイル名・定義・docstring・変数名で orders と exponents などに分かれる | withOrders, stdOrders | 確 |
| 2-congruences-lifting-localloss | C15c | F6 | 跳びの語と型が jump・U・jumpSet・weights などに分かれ、jumpSet は跳びの集合でない | jump, HasJumps, jumpSet, dualDefect_le_of_few_low_weights | 確 |
| 2-congruences-lifting-localloss | C15d | F6 | 標準・止まり場・切り口・余核などの名前と中身がずれている | standardPoints, stopPoints, KillsCokernel, IsKillingCut | 確 |
| 2-congruences-lifting-localloss | C15e | F6 | docstring の Y, C, Ỹ に対して定義名が kerLattice・paramLattice・tateDualSide | PairingSide.kerLattice, paramLattice, tateDualSide | 確 |
| 2-congruences-lifting-localloss | C15f | F9 | 同じ種類の局所 p 進ホッジ理論が New.Selmer と New.Lift に分かれる | CrystallineSizes, LettersReadThick, FitsWindows, NoMultipleNear | 確 |
| 2-congruences-lifting-localloss | C15g | F6 | 欄や補題の名前が仮定の断片になっている | CrystallineSizes.sq_le, hasCupExponent_of_cube_le, isLongGap_two_zero | 確 |
| 2-congruences-lifting-localloss | C15h | F9 | IsSafeMoveSnd だけ動く側に g が掛かり、定義に説明がない | IsSafeMoveFst, IsSafeMoveSnd | 確 |
| 2-congruences-lifting-localloss | C16a | F4 | LettersReadThick に図表の大きさ・文字から読めること・場合分け・まばらさが混ざる | LettersReadThick | 確 |
| 2-congruences-lifting-localloss | C16b | F4,F6 | HasFewLowJumps は二つの条件を持つが名前は後者だけを指す | HasFewLowJumps | 確 |
| 2-congruences-lifting-localloss | C16c | F4 | J についてでない条件や類と成分の条件が一つの構造体に入っている | IsMainSummandWeights, IsSummandClass | 確 |
| 2-congruences-lifting-localloss | C16d | F4 | TameChart はデータ 4・性質 7、IsDepthStep の X は他から決まる | TameChart, IsDepthStep | 確 |
| 2-congruences-lifting-localloss | C16e | F9 | 位相を引数に持たないために位相を全称で束ねている | IsScaledCupCoboundary | 確 |
| 2-congruences-lifting-localloss | C17a | F3,F5 | 馴か結晶的かの ∨ が二か所に同文で書かれる | IsSummandClass, summand_defect_le_at_place | 確 |
| 2-congruences-lifting-localloss | C17b | F3,F5 | 「小さい負の跳びが無い ∨ 双対側が非正」の場合分けがくり返される | HasFewLowJumps | 確 |
| 2-congruences-lifting-localloss | C17c | F3 | 「不分岐で p ≥ 7 ∨ 符号が一定」が付く条件を少しずつ変えてくり返される | LettersReadThick.isUnramified_or_sign_eq | 確 |
| 2-congruences-lifting-localloss | C17d | F3,F5 | 止まり場がどちらかの側にあるという ∨ が 5 回書かれる | stopPoints, IsSafeMoveSnd, IsSafeMoveFst | 確 |
| 2-congruences-lifting-localloss | C17e | F3 | 「同符号 ∨ 長い隙間」の場合分けが名無しの ∨ | HasSignBefore, IsLongGap | 確 |
| 2-congruences-lifting-localloss | C17f | F3 | 成分の添字を Option (Fin t) の none で主成分として選ぶ | SummandCoordIndex, summandRep | 確 |
| 2-congruences-lifting-localloss | C17g | F3 | 「M の上なら ⊥、そうでなければ ⊤」を命題を添字にした下限で書いている | crystallinityFilter | 確 |
| 2-congruences-lifting-localloss | C17h | F5 | まばらさの条件が同じ式で 5 回、別の形でも三か所に書かれる | LettersReadThick.not_thick_pow | 確 |
| 2-congruences-lifting-localloss | C18a | F8 | 欠損に正規化しない版と正規化した版の二つがあり型も ℕ∞ と ℝ≥0∞ | dualDefect, normLength, length_quotient_mul_length_residueField | 確 |
| 2-congruences-lifting-localloss | C18b | F8 | defectBound の NNReal の割り算と ℕ の切り捨て割り算が混ざる | defectBound, crystalline_bound_le_defectBound | 確 |
| 2-congruences-lifting-localloss | C18c | F8 | 跳びが Multiset・Finset・重複度関数で持たれ、ℕ と ℤ、natAbs と ∣·∣ が混じる | jump, IsMainSummandWeights | 確 |
| 2-congruences-lifting-localloss | C18d | F8 | 自然数の切り捨ての引き算 b - 30h³、a - s、p - 3 などが使われる | crystallineLoss | 確 |
| 2-congruences-lifting-localloss | C18e | F8 | 対数が Real.log と Nat.log に分かれ、一部の主張は ℝ | CrystallineSizes.log_lt, natLog_lt_of_two_mul_log_lt | 確 |
| 2-congruences-lifting-localloss | C18f | F8 | 位数の値は ℤ、費用・指数は ℕ で型が分かれる | raisedOrdersAtZero, standardDepth | 確 |
| 2-congruences-lifting-localloss | C18h | F9 | 群と係数環の持ち方が束ねた形と型クラスの形で混ざる | GroupOverGp, CoeffRing, PadicIntegerRing | 確 |
| 2-congruences-lifting-localloss | C19a | F1 | η = halfGap² + 1 や 4 * D.t が名前なしで 8 回ほど書かれる | farWindowStart, card_small_le | 確 |
| 2-congruences-lifting-localloss | C19b | F1 | 馴型の次数の上界 (D.r + D.t) * D.r が名前なしで書かれる | isTameType_of_roots | 混 |
| 2-congruences-lifting-localloss | C19c | F1 | 3r²(N+1)² + 150(η+W+1) に代入した式がそのまま主張に書かれる | two_mul_tame_exponent_le_defectBound, hasCupExponent_of_isTameType | 混 |
| 2-congruences-lifting-localloss | C19d | F1 | 別の定理の仮定に代入した写しが 20、5 などの数とともに書かれる | CrystallineSizes.differentBound_mul_add_log_le, isScaledCupCoboundary_sparse_thi | 混 |
| 2-congruences-lifting-localloss | C19e | F1 | 左辺が別の定理の仮定 hy に代入した写し | crystalline_bound_le_defectBound, normLength_dualDefect_le_of_crystallineSizes | 確 |
| 2-congruences-lifting-localloss | C19f | F1,F6 | 低い跳びの境が主張と docstring で別の単位で書かれる | IsMainSummandWeights.low_or_high | 確 |
| 2-congruences-lifting-localloss | C1a | F3,F5 | 位数の関数が 15 個の定義と無名のラムダで if の組合せとして書かれ、同じものが別の形で出る | raisedOrdersAtZero, shiftedStdOrders, raiseOrdersAt, standardDepth | 確 |
| 2-congruences-lifting-localloss | C1b | F6 | raiseOrdersAt と raisedOrdersAtZero、shiftedOrders と shiftedStdOrders の名前が紛らわしい | raiseOrdersAt, raisedOrdersAtZero, shiftedOrders, shiftedStdOrders | 確 |
| 2-congruences-lifting-localloss | C1c | F6 | 「上げる」に負の数を入れて極を表し、docstring が毎回言い直している | raisedOrdersAtZero | 確 |
| 2-congruences-lifting-localloss | C1d | F9 | 位数と深さが同じ型で pointsOver の引数の位置だけで区別される | pointsOver | 確 |
| 2-congruences-lifting-localloss | C20a | F1 | 11 * ∑(…) や深さの式など FewLowJumps の定数（出どころは読める） | scaledCupLattice, negativeWindowDepth, fewLowJumpsDepth | 確 |
| 2-congruences-lifting-localloss | C20b | F1 | SidePoints・DeepPoints・LongGap・CupProductBound・TameCharts などに出どころ不明の定数が多い | SidePoints, DeepPoints, LongGap, CupProductBound | 確 |
| 2-congruences-lifting-localloss | C20c | F1,F6 | 素数の下界が 5 ≤ p、7 ≤ p、3 ≤ p、r < p と場所で違う | IsLongGap, IsKillingCut, LettersReadThick | 確 |
| 2-congruences-lifting-localloss | C21a | F2 | 「O が十分大きい」に名前がなく、図表などの四つ組が ∃ で出る | eventually_exists_lettersReadThick | 確 |
| 2-congruences-lifting-localloss | C21b | F2 | ComesFromClass の三重の ∃、Artin–Rees の ∃ k Y などが名無し | ComesFromClass, ribetCocycles.exists_graph_subrepresentation, IsTameType | 確 |
| 2-congruences-lifting-localloss | C21c | F2 | 図表・展開・指数などの存在が名無しの ∃ で出る | exists_tameChart, exists_taylor_expansion_of_mem_stdOrdersPart, exists_z_pow_mem | 確 |
| 2-congruences-lifting-localloss | C21d | F2 | 道は決まっているのに exists_isSafePath_of_stop が ∃ w w' で出す | exists_isSafePath_of_stop, exists_stop_of_isLongGap | 確 |
| 2-congruences-lifting-localloss | C21e | F2 | 線形代数の存在（名前を付ける必要は薄い） | exists_extend_form, exists_sum_smul_sub_mem_deepElements | 確 |
| 2-congruences-lifting-localloss | C22a | F9 | 主定理の三つの場合分けが主張に見えず証明の注釈にしかない | normLength_dualDefect_le_of_crystallineSizes | 確 |
| 2-congruences-lifting-localloss | C22b | F9 | defectBound の説明や「Notions from other files」が複数の docstring に同文で写されている | defectBound | 確 |
| 2-congruences-lifting-localloss | C22c | F9 | 使わない仮定や任意の引数がある | pow_smul_constantAt_mem_deepConstants, sum_cost_one_Ico_negativeWindowDepth_le,  | 確 |
| 2-congruences-lifting-localloss | C22d | F5,F9 | 二つの窓の twoWindows が三つの窓として使われ、同じ集合を別の式でも書く | twoWindows, NoMultipleNear | 確 |
| 2-congruences-lifting-localloss | C22e | F9 | abbrev が証明つきの欄を持ち、embJumps _ := {-0} の断りがある | PairingSide.extensionLattice, trivialLattice | 確 |
| 2-congruences-lifting-localloss | C22f | F9 | universalSide の仮定 hF の意味が式から読みにくい | universalSide | 確 |
| 2-congruences-lifting-localloss | C22g | F6 | Tate 双対のどちらが元の格子かを決める語がなく、符号と逆元の向きが場所で違う | hasCupExponent_of_isTameType | 確 |
| 2-congruences-lifting-localloss | C22h | F9 | Basic.lean に 8 つの話題が一つのファイルに入っている | crystallineLoss, ribetCocycles, SummandCoordIndex | 確 |
| 2-congruences-lifting-localloss | C22i | F9 | invariantsMod が .copy で所属条件を整えている | invariantsMod | 確 |
| 2-congruences-lifting-localloss | C2a | F7,F6 | crystallineLoss は二つの性質を持つ算術的な数として作られ、名前が中身を表さない | crystallineLoss, two_mul_lt_mul_crystallineLoss_succ, cube_le_crystallineLoss_of | 確 |
| 2-congruences-lifting-localloss | C2b | F1 | crystallineLoss の 30 は余裕で、13 程度で足りるはず | crystallineLoss, CrystallineSizes.noMultipleNear | 推 |
| 2-congruences-lifting-localloss | C3 | F1 | 定数が段ごとに 12 → 25κ → 51κ → 10³/10⁴ → 10⁵ → 10⁶ と積み上がる | CutSizes.cost_lt, isScaledCupCoboundary_of_cut_windows, defectBound | 混 |
| 2-congruences-lifting-localloss | C4a | F4 | CrystallineSizes の自然数 8 個のうち η・W・δ・Q はデータでは他から決まる | CrystallineSizes, crystallineSizes_data | 確 |
| 2-congruences-lifting-localloss | C4b | F1 | 99 が 4 回現れ、docstring が A ≪ B を 99A ≤ B と説明する | CrystallineSizes | 確 |
| 2-congruences-lifting-localloss | C4c | F6 | 欄 m に D.m が log b の上界として入り、h も二役を持つ | CrystallineSizes, crystallineSizes_data | 確 |
| 2-congruences-lifting-localloss | C4d | F9 | 条件の一覧が docstring に 4 回文章で写されている | CrystallineSizes | 確 |
| 2-congruences-lifting-localloss | C5a | F4 | CutSizes の κ・X・δ・n・s₀ は代入ではいつも他から決まる量 | CutSizes, cutSizes_zero_shift, cutSizes_of_isUnramified | 確 |
| 2-congruences-lifting-localloss | C5b | F4,F9 | docstring が s₀ は効かないと書く、使わない欄を持つ述語を仮定している | killsCokernel_zero_of_next_le, CutSizes | 確 |
| 2-congruences-lifting-localloss | C5c | F1 | 代入の側に 4(J+1+d)W、3K、7K、12K などの新しい定数が出る | cutSizes_zero_shift, cutSizes_of_isUnramified | 確 |
| 2-congruences-lifting-localloss | C5d | F4 | IsLongGap に図表と素数の性質が入り、t は l と J から決まる | Letter.IsLongGap | 確 |
| 2-congruences-lifting-localloss | C6a | F5,F4 | 窓の幾何の同じ仮定の束が 10 以上の補題にくり返される | NoMultipleNear, FitsWindows | 確 |
| 2-congruences-lifting-localloss | C6b | F1 | 6 * (a + η + W) が 25 回以上現れ、6 の出どころは読み取れない | NoMultipleNear | 確 |
| 2-congruences-lifting-localloss | C6c | F6 | 同じ仮定の名前がファイルで違う（hb_le と h_height など） | hb_le, hb_gt, hb_gap | 確 |
| 2-congruences-lifting-localloss | C7a | F3 | 窓の符号を ℤˣ で持ち、窓の始まりを if th g then b else G などで選ぶ | FitsWindows | 確 |
| 2-congruences-lifting-localloss | C7b | F5 | 「窓に入る集合の元は ≤ …」という窓の上界の補題が 11 個ある | FitsWindows.le_add, FitsWindows.le_add_add, jump_le_of_fitsWindows, tateDualSide | 確 |
| 2-congruences-lifting-localloss | C7c | F9 | 「上」「下」の語が docstring にだけあり述語になっていない | isSafeMoveSnd_of_up | 確 |
| 2-congruences-lifting-localloss | C8a | F5 | (g − 1)/(zτ) という同じ作用素が三つの定義になっている | zTauDisplacementQuotient, depthStepOperator, PairingSide.depthOperator | 確 |
| 2-congruences-lifting-localloss | C8b | F2 | 深さを上げる作用素が毎回 ∃ で取り直される | exists_isOperatorOfCost_mem_hodgeFil_succ, exists_isOperatorOfCost_and_mem_deepE | 確 |
| 2-congruences-lifting-localloss | C8c | F5 | 段のデータの存在定理と、その欄を書き下しただけの定理が並ぶ | exists_isDepthStep, exists_smul_frobE_eq_mul_and_zTau_mul_eq | 確 |
| 2-congruences-lifting-localloss | C8d | F1 | 費用 cost a n の 3a の出どころ（a と 2a の和） | cost | 推 |
| 2-congruences-lifting-localloss | C9a | F5 | 深さを上げて点を作る補題が 5 通り、点が有るは Set.Nonempty で 12 回 | pointsOver_nonempty_of_costs, pointsOver_nonempty_of_sum_cost_le, pointsOver_non | 確 |
| 2-congruences-lifting-localloss | C9b | F6 | 段の表し方が (_ : ℕ) × ℤ、Σ _ : ℕ, ℤ、Finset ℤ と三通りある | pointsOver_nonempty_of_costs | 確 |
| 2-congruences-selmer-galoisreps | 10a | F1 | 2 * card n * e + 1 < #剰余体 が 4 か所に同じ式で出る | tilting, exists_unit_residue_notMem | 確 |
| 2-congruences-selmer-galoisreps | 10b | F1,F6 | s₀ が三つの上界の役を一つで兼ねている | gaussVal_tiePolynomial_le | 確 |
| 2-congruences-selmer-galoisreps | 10c | F1 | β + 1 < M とその帰結 M = c + 2 の出どころ | IsTorsionLevel.β_lt | 確 |
| 2-congruences-selmer-galoisreps | 10d | F1 | Stickelberger の β の exponents.length * (2 * ellVal …) と L 値側の 4 * ellVal | StickelbergerSystem.β | 確 |
| 2-congruences-selmer-galoisreps | 10g | F1 | 4 * card n + 2 の出どころは範囲外で、Selmer 側は ζ² − 1 が単元であることだけ使う | exists_scalar_inertia | 確 |
| 2-congruences-selmer-galoisreps | 10h | F1 | q ^ rank.factorial − 1、(card r).factorial、2 * D.n D.m、2z − 1 などの数 | levelInertiaExponent, IsRepOfType.labelled, IsLiftSetting.card_le | 混 |
| 2-congruences-selmer-galoisreps | 10i | F1 | RootsOfUnity の δ < 1、h + 1 や rationalRadius の式 | rationalRadius | 確 |
| 2-congruences-selmer-galoisreps | 10j | F1 | twistError の (1/2)^ℓ は ε の値 | twistError, isNegligible_twistError | 確 |
| 2-congruences-selmer-galoisreps | 10l | F1 | MainSummands の三つの上界と inertia_above_M_spec に card n * v(N) が直に入り誤差の形になっていない | IsMainSummandLike.inertia_above_M_spec | 確 |
| 2-congruences-selmer-galoisreps | 11a | F6 | β・γ・ζ・ϑ・R・T・O・J・Q・S・τ などの文字が別の意味で使われている | SelmerDatum.β, StickelbergerSystem.β | 確 |
| 2-congruences-selmer-galoisreps | 11b | F6 | twist・system・level・line・first prime・chosen・auxiliary・label の語が別の意味で使われる | lineDirection, lineChar, firstPrimeTerms | 確 |
| 2-congruences-selmer-galoisreps | 11c | F6,F5 | ヘッケの固有値系の持ち方が z・p・b・H と四通りある | IsMainSummand, exists_isMainSummand_descentPair | 確 |
| 2-congruences-selmer-galoisreps | 11d | F6 | s のつく名前 localTerm・placeTerms・placesTerm・localTerms などが紛らわしい | localTerm, placeTerms, placesTerm, localTerms | 確 |
| 2-congruences-selmer-galoisreps | 12a | F5 | abbrev の対で同じ量が二つの名前を持ち、応用側と降下側で使い分ける | congruenceTerm, globalTerm, placeTerms, firstPrimeTerms | 確 |
| 2-congruences-selmer-galoisreps | 12b | F5 | 指標 ∏ ζ_j^{λ_j} が三通りに書かれる | pointChar, TwistPolynomials.twist | 確 |
| 2-congruences-selmer-galoisreps | 12c | F5 | 「直線への制限」が三通りに書かれる | restrictToLine, freeCoordinate, lineChar | 確 |
| 2-congruences-selmer-galoisreps | 12d | F5 | S ∪ J ∪ J̄ が三通りに書かれ、一つの定義の中でも混ざる | unionWithConj, Set.conjClosure, selmerCocycles | 確 |
| 2-congruences-selmer-galoisreps | 12e | F5 | 「ℓ と素」が五通りに書かれる | placesDividing | 確 |
| 2-congruences-selmer-galoisreps | 12f | F5 | 「Q の指標」に Lean の名前がなく IsFromU1 (placesDividing … ℓ) … が 15 回 | IsFromU1 | 確 |
| 2-congruences-selmer-galoisreps | 12h | F5 | 同じ主張が四段にあり、長い結論の式が 3 回そのまま | isRepOfType_of_hasProductLabel, isRepOfType_normalisedRep, baseLevelOfLabels_spe | 確 |
| 2-congruences-selmer-galoisreps | 12i | F5 | 二つのフィールドの連言の補題と結論が同じ補題がある | IsMainSummandLike.eventually_span_eq_top_and_exists_eq_smul_one, eventually_span | 確 |
| 2-congruences-selmer-galoisreps | 12j | F5,F9 | twistedSelmer は一つの証明でしか使われずすぐ展開され、tiedSelmer は三通りの呼び名 | twistedSelmer, tiedSelmer | 確 |
| 2-congruences-selmer-galoisreps | 12k | F5 | 同じ系を二つの存在定理が別々に ∃ し、後者は前者の 5 行の系 | exists_stickelbergerSystem_β_le_and_norm_eq, exists_stickelbergerSystem_ellVal_r | 確 |
| 2-congruences-selmer-galoisreps | 13a | F3 | idOrConjInv b g で g と g^{-c} を選ぶのが 98 回 | idOrConjInv, tieRelations, evalConjPair, tiePolynomial | 確 |
| 2-congruences-selmer-galoisreps | 13b | F3 | w = P₀ などの if で値を選ぶ定義がある | lineDirection, char_frob_eq_ite, twistInertiaElement | 確 |
| 2-congruences-selmer-galoisreps | 13c | F3 | 選ばれた素点かその共役かを if で選ぶ | levelInertiaGenerator | 確 |
| 2-congruences-selmer-galoisreps | 13e | F3 | 階数 r の降下の組と U(1) の主対の二つの場合を一つの述語の ∨ で持つ | IsLiftSettingPrimeLabel | 確 |
| 2-congruences-selmer-galoisreps | 13h | F3,F6 | ブロックの番号が同じ分け方で 0/1 と 2/1 と違う | baseLevelOfLabels | 確 |
| 2-congruences-selmer-galoisreps | 13i | F8 | 自然数の引き算 t − 1 や (b − 1 : ℕ) で場合を隠している | IsConjSelfDual | 確 |
| 2-congruences-selmer-galoisreps | 14a | F2 | ∃ s、∃ s₀、∃ h₀ の定数が名前のある量のはずなのに主張に出ない | totalTiedLengthBound | 推 |
| 2-congruences-selmer-galoisreps | 14c | F2 | 主成分を j ごとに ∃ し、一つの R を指標でひねったものであることが消えている | exists_isMainSummand_descentPair, mainSummandRep | 確 |
| 2-congruences-selmer-galoisreps | 14d | F2 | 分かっている跳びを ∃ (t J) や ∃ τ で隠している | IsMainSummandLike | 確 |
| 2-congruences-selmer-galoisreps | 14e | F2 | ∃ γ ζ が名前のある T.γ・T.ζ なのに名無し | HasDivisibleSelmerLengthLe | 確 |
| 2-congruences-selmer-galoisreps | 14f | F2 | ∃ O T と 5 連言で係数環とデータを出す | exists_selmerData_isTorsionLevel | 確 |
| 2-congruences-selmer-galoisreps | 14g | F2 | ∃ Θ や ∃ bad のリスト・Finset が名無しで出る | tilting | 確 |
| 2-congruences-selmer-galoisreps | 14h | F2 | ∃ μ が外からの性質で述べられ、中身はラベルの根の冪と思われる | IsInertiaSpectrum | 推 |
| 2-congruences-selmer-galoisreps | 15a | F8 | 同じ β が正規化前の ℕ∞ と正規化済みの ℝ≥0∞ で単位が違う | SelmerDatum.β, StickelbergerSystem.β, normLength | 確 |
| 2-congruences-selmer-galoisreps | 15b | F8 | 付値が addVal と ellVal でファイルの前後で分かれる | addVal, ellVal | 確 |
| 2-congruences-selmer-galoisreps | 15c | F8 | 半径 r : ℚ≥0 を ℝ≥0、ℝ≥0∞ に上げて使う | rootRadius | 確 |
| 2-congruences-selmer-galoisreps | 15d | F8 | 誤差が ℝ≥0・NNReal・ENNReal・ℕ・ℝ に分かれる | twistError, IsAuxTwist | 確 |
| 2-congruences-selmer-galoisreps | 15e | F8 | totalTiedLength の ℕ∞ を toNat で落とし、⌈·⌉₊ の上界もある | totalTiedLength, totalTiedLengthBound, primePowDivisibilityBound | 確 |
| 2-congruences-selmer-galoisreps | 15g | F8 | ℤ/q への指標を Multiplicative (ZMod q) で持ち代表元で冪を取る | AuxPrimeData | 確 |
| 2-congruences-selmer-galoisreps | 16a | F4 | IsLiftSetting に O についての条件と c についての条件が一緒に入る | IsLiftSetting | 確 |
| 2-congruences-selmer-galoisreps | 16b | F4,F9 | 別のラベル d の IsLiftSetting を仮定するが、要るのは選ばれた素点という部分だけ | IsRepOfType.twist_avatar, isRepOfType_of_hasProductLabel | 確 |
| 2-congruences-selmer-galoisreps | 16c | F4 | IsInertiaSpectrum が 8 引数で、全ての表現についての全称を中に持つ | IsInertiaSpectrum | 確 |
| 2-congruences-selmer-galoisreps | 16d | F4 | IsCommonRootPower・IsFormOfType などの引数とフィールドの内訳 | IsCommonRootPower, IsFormOfType, IsTwistMeasure | 確 |
| 2-congruences-selmer-galoisreps | 16e | F4 | IsTwistedLattice の ψ' と ζ' は決まる量 | IsTwistedLattice | 確 |
| 2-congruences-selmer-galoisreps | 16f | F4 | IsNewAuxiliaryPrime は 10 フィールド、IsAuxPrimeDataAt の tame_gen は 3 連言 | IsNewAuxiliaryPrime, IsAuxPrimeDataAt | 確 |
| 2-congruences-selmer-galoisreps | 16g | F4 | StickelbergerSystem の引数 g₀ は一つの条件と β にだけ出る | StickelbergerSystem | 確 |
| 2-congruences-selmer-galoisreps | 17 | F7 | 局所条件が関係式の集合で表され、H¹_f に当たるものが部分群として出てこない | localRelations, classRelations, tieRelations, selmerModuleRelations | 混 |
| 2-congruences-selmer-galoisreps | 18 | F9,F7 | 「十分大きい係数環すべてで」とモデルの存在が六つの述語でくり返される | TwistedLengthLe, HasDivisibleSelmerLengthLe, eventually_exists_selmerDatum | 確 |
| 2-congruences-selmer-galoisreps | 19b | F9 | Untied と Line のファイル名と中身が入れ替わったようになっている | lineDirection, tiePolynomial, TwistPolynomials | 確 |
| 2-congruences-selmer-galoisreps | 19c | F6,F9 | BaseLevelOfLabel の単複、RowsAndColumns の column に当たる対象が無い | baseLevelOfLabels, RowColumnDefs | 確 |
| 2-congruences-selmer-galoisreps | 19d | F9 | SelmerHypotheses が仮定と言いながら結論の上界や持ち上げの設定まで 824 行入る | twistError, HasDivisibleSelmerLengthLe, IsLiftSetting | 確 |
| 2-congruences-selmer-galoisreps | 19e | F9 | GaloisRepresentations の 5 ファイルがすべて namespace New.Selmer | IsLiftSetting, typeProjection, normalisedRep | 確 |
| 2-congruences-selmer-galoisreps | 19f | F9 | IsFromU1 の補題や一般的な補題がファイルの途中に置かれている | IsFromU1.mono, IsAuxiliary.mono | 確 |
| 2-congruences-selmer-galoisreps | 19g | F6 | 定理名が三つの結論の一つや主張の形だけで役が出ない | exists_mFoldTwist_hasDivisibleSelmerLengthLe, exists_point_ellVal_universalChar_ | 確 |
| 2-congruences-selmer-galoisreps | 1a | F4 | IsMainSummandLike は数学の定義でなく IsRepOfType などから証明される帰結の一覧 | IsMainSummandLike, IsRepOfType.isMainSummandLike | 確 |
| 2-congruences-selmer-galoisreps | 1b | F1,F4,F5 | inertia_above_M_spec が別の定理の結論の写しで、上界の不等式を二つ含む | inertia_above_M_spec, IsRepOfType.levelInertiaExponent_spec | 確 |
| 2-congruences-selmer-galoisreps | 1c | F6 | 「主成分」の説明が三通りあり、一つでは主成分は格子で R は row | IsMainSummandLike, IsMainSummand | 確 |
| 2-congruences-selmer-galoisreps | 2 | F1 | twistError の出どころ（β_T の内訳、L 値側の 4、ε）が主張から見えず一つに丸められている | twistError, eventually_exists_selmerDatum, exists_stickelbergerSystem_β_le_and_n | 確 |
| 2-congruences-selmer-galoisreps | 20a | F9 | 定義の docstring が「Then there is …」と存在定理の主張のまま | baseLevelOfLabels, conjugateDualSelmerMap, pointTwistRepresentation, localDiscre | 確 |
| 2-congruences-selmer-galoisreps | 20b | F9 | Descent の SelmerDatum の説明がフィールドの中身（局所項の有限性も含む）とずれる | SelmerDatum | 確 |
| 2-congruences-selmer-galoisreps | 20d | F9 | 「…play no part」と主張が広すぎることを docstring で補っている | TwistPolynomials.twist | 確 |
| 2-congruences-selmer-galoisreps | 20e | F9 | badPlaces の docstring の言い方が定義 ℓ * (D.M * D.N) と直接対応しない | badPlaces | 確 |
| 2-congruences-selmer-galoisreps | 21 | F4,F7 | 馴分岐の生成元は place から決まる量なのに置いてあるだけのデータで、節が冗長 | AuxPrimeData, IsAuxPrimeDataAt | 混 |
| 2-congruences-selmer-galoisreps | 22 | F5 | 一般定理がデータと系の二本立てで、同じ形の主張が二つずつある | TwistPolynomials, IsSmallTwist.length_le, IsSmallTwist.ellVal_value_le | 混 |
| 2-congruences-selmer-galoisreps | 23 | F9,F6 | IsMainSummand の (b) が五つの暗黙の ∀ を持ち、跡の等式だけで述べる | HasLiftTrace, IsMainSummand | 確 |
| 2-congruences-selmer-galoisreps | 24 | F9 | 水準 S の引き算が効く使い方が一つもなさそう | IsConjSelfDualOfLevel | 混 |
| 2-congruences-selmer-galoisreps | 25 | F7 | 最大の T で足りるのに「すべての部分集合 T で」と述べている | exists_isAuxPrimeDataAt, IsNewAuxiliaryPrime.anticyclotomic | 混 |
| 2-congruences-selmer-galoisreps | 3a | F7,F6 | 存在定理を def ＋ _spec に置き換えた結果、定理の名前から内容が消えている | IsRepOfType.levelInertiaExponent_spec, selmerAtPointMinors_spec, baseLevelOfLabe | 確 |
| 2-congruences-selmer-galoisreps | 3b | F9 | _spec の docstring が消えた定理を指し、定義の docstring に元の存在定理が残る | baseLevelOfLabels | 確 |
| 2-congruences-selmer-galoisreps | 3c | F7 | 最小性に意味のない「最小の添字（無ければ 0 や 1）」の定義がある | liftSettingExponent, inertiaSpectrumDegree, sparseRadiusExponent, smallTwistExpo | 確 |
| 2-congruences-selmer-galoisreps | 3d | F6 | 最小性に意味がある selmerAnnihilatingExponent は「指数」と名付ければ数学の定義 | selmerAnnihilatingExponent | 確 |
| 2-congruences-selmer-galoisreps | 4a | F4 | IsTiedPrimes は 8 引数・8 フィールドで、選ぶものと外から与えるものが混ざる | IsTiedPrimes | 確 |
| 2-congruences-selmer-galoisreps | 4b | F4 | データ x が全素点上の関数で J の外は使わず、データと傾きの対を射影で読む | IsTiedPrimes, AuxPrimeData | 確 |
| 2-congruences-selmer-galoisreps | 4c | F4,F5 | 一般の述語 U に入るのは一つの式だけで、その同値 hV を 26 か所で持ち回る | IsTiedPrimes | 確 |
| 2-congruences-selmer-galoisreps | 4d | F9 | W は一つのフィールドにしか出ず、一部しか使わないことを docstring が断る補題が多い | IsTiedPrimes, first_frob_mem | 確 |
| 2-congruences-selmer-galoisreps | 4e | F7 | notMem_placesDividing は Greenberg–Wiles の都合の条件 | IsTiedPrimes.notMem_placesDividing | 確 |
| 2-congruences-selmer-galoisreps | 4f | F6 | 引数の名前が U と V、x と d でファイルごとに違う | IsTiedPrimes | 確 |
| 2-congruences-selmer-galoisreps | 5a | F9 | pow_spec は証明して使っていない | IsSmallTwist.pow_spec, smallTwistExponent | 確 |
| 2-congruences-selmer-galoisreps | 5b | F7,F2 | 「各素点で分岐」の存在を引数 ramificationElement に移し、結論に意味のない ∃ g が並ぶ | IsSmallTwist, ramificationElement | 確 |
| 2-congruences-selmer-galoisreps | 5c | F5 | 分岐の和の節が IsAuxTwist と量化の形が違う | IsSmallTwist.sum_le_of_isTameGenerator, IsAuxTwist | 確 |
| 2-congruences-selmer-galoisreps | 5d | F7 | 一般定理の仮定の M が結論に現れない証明用の量 | IsTorsionLevel | 確 |
| 2-congruences-selmer-galoisreps | 7a | F4 | SelmerDatum の 20 フィールドで ζ は ρ と γ から決まる | SelmerDatum | 確 |
| 2-congruences-selmer-galoisreps | 7b | F4 | 上界を有限性に弱めて構造体に入れ、後でまた上界を言い直している | congruenceTerm_ne_top, localTerms_ne_top | 確 |
| 2-congruences-selmer-galoisreps | 7c | F4 | 引数 S₀ と g₀ がそれぞれ一つのフィールド（と β）にしか効かない | SelmerDatum, S₀, g₀ | 混 |
| 2-congruences-selmer-galoisreps | 7d | F3 | ρ_eq_smul_one が Bool で γ と γ^{-c} を表す | ρ_eq_smul_one | 確 |
| 2-congruences-selmer-galoisreps | 7e | F9 | sum_finrank_Z_le の docstring とフィールドの式の形が違う | sum_finrank_Z_le | 確 |
| 2-congruences-selmer-galoisreps | 8a | F4 | TwistPolynomials の systemPoly は決まる量 | TwistPolynomials, systemPoly | 混 |
| 2-congruences-selmer-galoisreps | 8b | F4,F7 | datumPoint と systemPoint は存在の証人で後の補題の入力にしかならない | datumPoint, systemPoint | 確 |
| 2-congruences-selmer-galoisreps | 8c | F7 | inertiaElement と _spec は ∃ を外したもの | inertiaElement, inertiaElement_spec | 確 |
| 2-congruences-selmer-galoisreps | 8d | F9 | Type 値の構造体で、使う側は Nonempty だけ | TwistPolynomials | 確 |
| 2-congruences-selmer-galoisreps | 8e | F4 | 引数 s₀ と r は定義に効かないと docstring が断っている | TwistPolynomials.twist | 確 |
| 2-congruences-selmer-galoisreps | 9a | F7,F4 | 双対 Selmer 群が四つの証明・素点の選び・有限集合に依存する形で定義されている | dualSelmer, tiedSetting | 確 |
| 2-congruences-selmer-galoisreps | 9b | F2 | A と R が ∃ A R で名無しのまま出てくる | exists_length_tiedSelmer_le | 確 |
| 2-congruences-selmer-galoisreps | 9c | F7 | Sel^* を双対コサイクルでなく関係式の加群で与えるのは証明の都合 | dualSelmer | 確 |
| 2-congruences-selmer-galoisreps | 9d | F5 | 「新しい補助素点で z ∈ frobInTameImage」の 3 行の仮定が名前なしで 7 回くり返される | frobInTameImage | 確 |
| congruences | 12a | F5 | ひねりの定理を階数 r と階数 1 の族に分けて型合わせのためだけに述べ直している | exists_mFoldTwist_selmerLengthLe_inv_ratio_le, exists_mFoldTwist_hasDivisibleSel | 確 |
| congruences | 12b | F3,F7 | 証明で Option (Fin t) → Type の SummandCoordIndex を別目的に流用して族をまとめる | SummandCoordIndex | 確 |
| congruences | 12c | F8 | L 値の比の結論を ellVal ≤ twistError から ‖…‖ ≤ exp(…) に言い換えている | exists_mFoldTwist_selmerLengthLe_inv_ratio_le | 確 |
| congruences | 13 | F2,F9 | 中心の定理の結論が let…; A ∧ B ∧ C で、名前のある T.γ・T.ζ が名無しの ∃ γ ζ で出る | exists_mFoldTwist_hasDivisibleSelmerLengthLe, exists_selmerData_isTorsionLevel,  | 確 |
| congruences | 14 | F3 | Bool で g と g^{-c} を選ぶ idOrConjInv が 109 回現れ、真偽値で読ませる | idOrConjInv, firstPrimeTerms, ρ_eq_smul_one, withConjInv | 確 |
| congruences | 16a | F1 | crystallineLoss の 30h³、defectBound の 10⁶ など素の数が多い | crystallineLoss, defectBound | 確 |
| congruences | 18a | F6 | IsLiftSetting を仮定しない補題が IsLiftSetting. の名前空間にある | IsLiftSetting.isSymmetric_typeProjection, IsLiftSetting.typeProjection_eq_self_o | 確 |
| congruences | 18b | F9 | structure に : Prop の注釈がなく Type になっているかは未確認 | IsLiftSetting, IsMainSummandWeights | 推 |
| congruences | 19a | F5 | IsNewAuxiliaryPrime のフィールドが IsAuxiliary の P での条件を成分ごとに書き直している | IsNewAuxiliaryPrime, IsAuxiliary, IsAuxPrimeDataAt | 混 |
| congruences | 19b | F4 | 補助素点のデータを全素点上の関数と傾きの対で持ち射影で読み、意味は別の述語が付ける | IsTiedPrimes, AuxPrimeData | 混 |
| congruences | 21a | F4 | SelmerDatum が 20 フィールドでデータと性質が混ざり、g₀ は局所項と β にしか出ない | SelmerDatum, g₀ | 混 |
| congruences | 21b | F6 | 二つの β が同じ文字で別の量で、docstring は clearingBound も β_ℓ と呼ぶ | SelmerDatum.β, StickelbergerSystem.β, clearingBound | 確 |
| congruences | 22a | F1 | CrystallineSizes に 99 * … が 4 か所あり「A ≪ B は 99A ≤ B」と docstring で説明 | CrystallineSizes | 推 |
| congruences | 22b | F3,F4 | 位数の関数が if の組合せで十種類ほどあり、述語が 8〜11 個の自然数を引数に取る | standardDepth, stopOrders, cutOrders, CutSizes | 推 |
| congruences | 23c | F9 | 「four more conditions」の数え方が継承分と合わせて読み取りにくい | IsMainSummandLike | 確 |
| congruences | 23d | F9 | docstring の「Q の素点は ℓ の上にない」が独立の節でなく別の述語の中にある | IsAuxTwist | 確 |
| congruences | 5a | F7,F3 | 「ある添字が存在する」が最小の添字（無ければ 0 や 1）の定義と *_spec フィールドに置き換わっている | liftSettingExponent, liftSettingPrimeIndex, mainSummandWeightIndex, summandJumpI | 確 |
| congruences | 6a | F6 | IsMainSummandLike と IsMainSummand の名前・docstring が揺れ、同じものを row とも呼び、ファイル名もずれる | IsMainSummandLike, IsMainSummand | 混 |
| congruences | 6b | F6,F7 | mainSummandRep は R をひねる関数で、階数 1 は定義・階数 r は存在＋choose と非対称 | mainSummandRep, mainPairSummandRep, exists_isMainSummand_descentPair | 確 |
| congruences | 7a | F4,F5 | inertia_above_M_spec が 5 連言で、第一節は levelInertiaGenerator の定義から従うように見える | IsMainSummandLike, inertia_above_M_spec, levelInertiaGenerator | 混 |
| congruences | 7b | F1 | 4 * card n + 2 や levelPrime i ^ card n が述語のフィールドに直書きされている | exists_scalar_inertia, exists_scalar_cyclotomicChar | 確 |
| congruences | 7c | F8 | trace_conj が自然数の引き算 t - 1 を使い「t = 0 は t = 1 と読む」と断っている | IsConjSelfDual, trace_conj | 確 |
| congruences | 7d | F9 | local_conditions の条件の掛かる範囲が集合の差と否定で二重否定になっている | IsConjSelfDualOfLevel, local_conditions | 確 |
| congruences | 8a | F5 | セルマー群が selmerModule に場所・関係式・係数を入れた形で層ごとに別名で定義されている | selmerCocycles, crystallineSelmerLength, twistedSelmer, tiedSelmer | 混 |
| congruences | 8b | F6 | 「γ で消える」が proj の核と single γ 1 の関係式の二通りで書かれる | selmerCocycles, crystallineSelmerLength, classRelations | 確 |
| congruences | 8c | F5 | 長さの上界が SelmerDatum 側と Data 側の二つあり橋渡し補題でつなぐ | TwistedLengthLe, HasDivisibleSelmerLengthLe, HasTwistedLattice | 混 |
| congruences | 9a | F5 | IsSmallTwist と IsAuxTwist が U(1) 由来と分岐の和の小ささを形を変えて重複して持つ | IsSmallTwist, IsAuxTwist, IsSmallTwist.isAuxTwist | 確 |
| congruences | 9b | F7 | IsAuxTwist が ν = 0、φ = 1 のダミー引数で IsTameGeneratorFamily を流用している | IsAuxTwist, IsTameGeneratorFamily | 確 |

### T15　定理 B：ベッセル関数（66 行）

報告ごと：`2-appendix-derivatives` 44、`2-spanning-bessel-mainterm` 15、`spanning` 7

| 報告 | 番号 | 型 | 何が起きているか | 宣言 | 確かさ |
|---|---|---|---|---|---|
| 2-appendix-derivatives | A1 | F1,F2 | スケール β・L・h の仮定の束と結論 β^(20N²) が名前なしで 9 回以上くり返される | laplace_method, integrable_periodIntegrand_and_measure_le, period_lower_bound_of | 混 |
| 2-appendix-derivatives | A10a | F4 | IsStationary・IsPosition の内訳で、L = L'+2d+1 が構造体の中で結び付いていない | IsPosition, IsStationary | 確 |
| 2-appendix-derivatives | A10b | F3 | グラムの符号が = 1 ∨ = -1 の選言で持たれ、実際の値は別に出る | IsPosition, gram_last_eq_sign, gram_eq_zero | 確 |
| 2-appendix-derivatives | A11a | F7 | stationaryPeriodPoint はユニタリの証明のため仮定 5 本を引数に取る定義 | IsSteep.stationaryPeriodPoint | 確 |
| 2-appendix-derivatives | A11b | F7,F9 | extendPositionUnitary の本体に 18 行の証明が入り、docstring はもとの存在定理 | IsPosition.extendPositionUnitary | 確 |
| 2-appendix-derivatives | A11c | F5,F6 | 名前が一字違いの二つの「延長」が同じ作り方 | extendPositiveUnitary, extendPositionUnitary | 確 |
| 2-appendix-derivatives | A12 | F8,F4 | 節点が実数で整数の重みから毎回渡され、「1 以上離れる」は整数なら自動 | AreOppositeNodes, AreSeparatedNodes, stationaryNodes | 混 |
| 2-appendix-derivatives | A13 | F1 | 評価の定数 10⁴→10⁵→5·10⁵→10⁶ などがじか書きで段ごとに積み上がる | principalMinorRemainder, mul_norm_exp_sub_one_le | 混 |
| 2-appendix-derivatives | A14 | F3,F5 | offBlockIndicator は 0/1 の整数ベクトルで射影を表すが射影 coordProj が別にある | offBlockIndicator, coordProj | 混 |
| 2-appendix-derivatives | A15 | F3 | 0 ^ i * φ s で i = 0 かどうかの場合分けを表している | IsLaplaceDatum.phase_pow_mul | 確 |
| 2-appendix-derivatives | A16 | F6,F1 | HasLargeGap が仮定とインスタンスの両方で渡され、500n³ が Lib に埋まり役が違う | HasLargeGap, HasGap, gapThreshold | 混 |
| 2-appendix-derivatives | A17a | F5 | IsPosition の直交の補題が転置違いで 4 つ | orthogonal_initCols, initCols_isotropic, vec_orthogonal | 確 |
| 2-appendix-derivatives | A17b | F5,F7 | 座標写像が 4 つあり、flagCoordinates は存在を消すための明示的な左逆 | flagCoordinates, initFlagCoordinates, positionCoordinates, loweringCoordinates | 確 |
| 2-appendix-derivatives | A18 | F5 | 「二つのトレース」が個別二つと連言一つで三度述べられる | IsPosition.trace_eq, IsStationary.phase_eq, IsStationary.trace_eq_and_phase_eq | 確 |
| 2-appendix-derivatives | A19a | F5,F1 | 停留の位置の定理が一般の d と d=0 の二つで、Even M の役が書かれていない | IsSteep.stationaryMatrices_spec, IsSteep.stationaryMatrices_even | 混 |
| 2-appendix-derivatives | A19b | F5 | 行列の定義が position* と stationary* の二層になっている | positionVec, positionIsometry, stationaryVectors, stationaryIsometry | 確 |
| 2-appendix-derivatives | A2 | F4,F5 | 相手側 k の条件が三通りに書かれ、フィールドと仮定で束ね方が違う | IsLaplaceDatum, stationaryMatrices_spec, stationaryMatrices_even | 確 |
| 2-appendix-derivatives | A20a | F8 | 結論の体積が ENNReal.ofReal と volume.real を行き来し、球の形も変わる | laplace_method, stationaryPeriodPoint_spec | 確 |
| 2-appendix-derivatives | A20b | F6 | ノルムが Frobenius と作用素ノルムで節ごとに切り替わり同じ記法の意味が違う |  | 確 |
| 2-appendix-derivatives | A20c | F8 | ギャップ h : ℕ や L : ℕ を実数の不等式で比べる（キャスト） |  | 確 |
| 2-appendix-derivatives | A21 | F9 | docstring が定義ではなく「もとの定理」を説明し、消えた名前を指す | gaussianAmplitude, gaussianAmplitude_spec, positionWeightCorrection, diagonal_sp | 確 |
| 2-appendix-derivatives | A22a | F9 | 一般の線形代数の極分解の補題が「急なパラメータ」のファイルにある | polarFactors_spec | 確 |
| 2-appendix-derivatives | A22b | F7,F5 | polarTranslate は k をじか書きし、局所化の存在を t の式に置き換えている | polarTranslate, blockTranslate, polarTranslate_spec | 確 |
| 2-appendix-derivatives | A23 | F5 | Periods の錐の補題が同じ結論で四段あり、名前から違いが読めない | le_mul_re_add_of_near, le_mul_re_add, le_two_mul_re_add_mul_pow, le_two_mul_re_a | 確 |
| 2-appendix-derivatives | A24 | F5,F6 | subOnePair とじか書きの (g : Matrix) − 1 が混在 | subOnePair | 確 |
| 2-appendix-derivatives | A25 | F3 | 交代する符号が (−1)^i、(−1)^L' などの自然数の冪で持ち回られる | alternatingSignForm, IsSteep | 確 |
| 2-appendix-derivatives | A26 | F4 | IsExpansion は全部不等式の 3 フィールドで、L・S は人が与える展開の項 | IsExpansion | 確 |
| 2-appendix-derivatives | A27 | F7,F2 | ∃ を含む述語のあとに明示的な証人が別に定義され、同じ形の仮定が二通り | positionGroup, InducesOn, LowersFlag, positionWeightCorrection | 確 |
| 2-appendix-derivatives | A28a | F6 | 節の名前（section Localization、Restriction to U(ε)）と中身がずれている |  | 確 |
| 2-appendix-derivatives | A28b | F6 | 「停留点」の語が Spanning にだけあり、位置と点の対応が Appendix から読めない | IsSteep.exists_stationary_point, stationaryPeriodPoint | 混 |
| 2-appendix-derivatives | A29 | F2 | T の三つの下界が毎回ばらの仮定で並び、Periods の式とのつなぎが証明の中 | gaussianAmplitude_spec, one_le_pow_mul_kTypeNormSq | 確 |
| 2-appendix-derivatives | A30 | F1 | Localization の 6、4r、r ≤ 1/6 がじか書き | norm_sq_add_re_trace_le | 混 |
| 2-appendix-derivatives | A3a | F4 | IsLaplaceDatum は j・l・k から決まる φ を引数に取り phase_eq で縛る | IsLaplaceDatum, phase_eq | 確 |
| 2-appendix-derivatives | A3b | F7 | 存在を消すため切断 lift を引数に上げ、作る側は if で全域関数にしている | IsLaplaceDatum, diagonal_spec, IsStationary.diagonalLift | 確 |
| 2-appendix-derivatives | A3c | F6 | τ : X → m が IsStationary の e' と揃わず、呼ぶ側が e' ∘ Sum.inl を渡す | IsLaplaceDatum, IsStationary | 確 |
| 2-appendix-derivatives | A4a | F4 | IsSteep に l によらない符号の条件 sign_inl・sign_inr が入っている | IsSteep | 確 |
| 2-appendix-derivatives | A4b | F1 | 区間 [-3B, -B] の 3 が定義にじか書きで、3B・6B などに伝わる | IsSteep | 確 |
| 2-appendix-derivatives | A4c | F4 | いつも一緒に要る 1 ≤ B（と Even M）が IsSteep の外の仮定になっている | IsSteep | 確 |
| 2-appendix-derivatives | A5 | F7 | 位置の群の上の和 σ が finsum を使った「存在を消す」定義になっている | positionSum, LowersFlag, loweringCoordinates | 混 |
| 2-appendix-derivatives | A6 | F5 | 同じ結論の定理が三段あり、被積分関数も二つの名前で同じ式 | laplaceIntegrand, periodIntegrand, laplace_method | 混 |
| 2-appendix-derivatives | A7 | F7,F2 | 余りが 9 個、明示的な式で定義され _spec が証明の段取りそのもの | principalMinorRemainder, logMinorRemainder, expMinorError, weightMinorRemainder | 確 |
| 2-appendix-derivatives | A8a | F5 | 三つの指数関数の小行列式の展開が、余りの違う二通りで述べられている | expMinorError_spec, expMinor_eq_cexp_logMinorQuadratic_add_logMinorRemainder | 確 |
| 2-appendix-derivatives | A8b | F5 | minorLinearPart や expMinor が主定理では使われず展開して書かれる | minorLinearPart, expMinor | 確 |
| 2-appendix-derivatives | A9 | F6 | L・M・N・k・τ・σ・ρ・S・Q・h などの記号がファイルごとに別の意味 |  | 確 |
| 2-spanning-bessel-mainterm | 1 | F1 | ベッセル関数の存在で指数（b^(5n)、9r²、400r² など）が段ごとに積み上がり主張に直書き | exists_besselSystem,InCut,IsDecayMajorant,mul_sqrt_mul_pow_le_pow | 確 |
| 2-spanning-bessel-mainterm | 10 | F7,F2 | ベッセル系の choose に入るのは 3 つの存在だけで、残りはもう定義になっている | exists_besselSystem,Data.besselSystem,normalizedBesselAverage,IsDiscreteSeriesBe | 確 |
| 2-spanning-bessel-mainterm | 11 | F4,F5 | IsOpenCellBound・IsKernelBound は結論を束ねた述語で、証人が引数に出ている | IsOpenCellBound,IsKernelBound,exists_isOpenCellBound | 確 |
| 2-spanning-bessel-mainterm | 12 | F4 | IsBoundedInCell が一つの P で三つの量を抑え、𝗀 の下界の仮定と二重の書き方になる | IsBoundedInCell,mem_openCell_iff | 確 |
| 2-spanning-bessel-mainterm | 13b | F4,F7 | UnitarySignFrame の枠が Nonempty.some で取られる | UnitarySignFrame,unitarySignFrameY | 確 |
| 2-spanning-bessel-mainterm | 13c | F4,F5,F2 | IsDiscreteSeriesBessel が決まる deg、∃ のフィールド、二つの形の再生性を持つ | IsDiscreteSeriesBessel,deg_eq,integral_dsKernel_mul | 確 |
| 2-spanning-bessel-mainterm | 13d | F2,F5 | HasSchurBound が定義の中に微分の族の ∃ を持ち、HasDerivWords と並ぶ | HasSchurBound,HasDerivWords,derivativeKernel | 確 |
| 2-spanning-bessel-mainterm | 17 | F5 | Bessel にほぼ同じ補題（sectionMatrix の評価、piKernel と pairKernel など）が多い | norm_sectionMatrix_le_pow,piKernel,pairKernel,exists_eq_mul_gramSection_mul | 確 |
| 2-spanning-bessel-mainterm | 18 | F5 | 枠の固定群の測度と型が二通り以上あり、略記が後のファイルで初めて定義される | fixerHaar,Shape.fixerMeasure,Shape.FixerFactors,gramSectionMeasure | 確 |
| 2-spanning-bessel-mainterm | 19a | F5 | e_λ の核、既約性、U(κ) が名前なしでくり返し書かれる | BesselSystem.irreducible,formalDegree,dsCoeffInFrame | 確 |
| 2-spanning-bessel-mainterm | 2 | F1 | 開胞体の評価で P の冪が 12→18・25→…→10⁵n⁴ と鎖になり直書きされる | scale_mul_le_pow,lintegral_gramSection_integral_le,pairingBoundSq,HasSchurBound | 確 |
| 2-spanning-bessel-mainterm | 39a | F9 | docstring の m ≤ 301r² と仮定 m+99r² ≤ 400r² の形が違う | besselAverageMajorant_spec,normalizedBesselAverage_spec | 確 |
| 2-spanning-bessel-mainterm | 39d | F6 | OpenCellBound の説明は scale B、Basic は size parameter b と記号が違う | BesselSystem | 確 |
| 2-spanning-bessel-mainterm | 39g | F9 | 停留点の docstring の位相の符号がコードと合うか分からない | IsSteep.exists_stationary_point,laplaceIntegrand | 推 |
| 2-spanning-bessel-mainterm | 9 | F4,F5,F7 | IsCutPair の優関数が選ぶものの形なのに最小のものに固定され、定義から出るフィールドもある | IsDecayMajorant,IsCutPair,cutDecayMajorant,cutDecayBound | 確 |
| spanning | 12 | F3 | FullOrCut で W と W♭ を選び、使う側は片方だけを使う | FullOrCut,FullOrCut.select,BesselSystem.besselFn,IsCutPair | 確 |
| spanning | 17 | F1 | 局所評価の定数（2000n⁹、n⁷、10⁵n⁴ など）が定義の中に直書きされている | HasLocalBounds,pairingBoundSq,HasSchurBound,IsDecayMajorant | 確 |
| spanning | 3 | F4,F1 | BesselSystem は 14 フィールドで評価用データを含み、deg は型から決まり、b^5 などを直に持つ | BesselSystem,bandLimit,deg,hasSchurBound | 確 |
| spanning | 4 | F7,F2 | Data.filling の Bessel 系が choose で取られ、W=besselAverage の作り方が定義から見えない | exists_besselSystem,Data.filling,IsDiscreteSeriesBessel.exists_eq_besselAverage | 確 |
| spanning | 5 | F5,F4,F1 | IsCutBessel と BesselSystem が同じ束を二度持ち、ρ が等式で決まり、大きさ条件が強さを変えて並ぶ | IsCutBessel,RealPlaceSizes,rho_eq,BesselSystem.irreducible | 確 |
| spanning | 6 | F1 | 切断の半径 b^(6n+2)、b^26、b^27、b^(37n) などが名前なしで直書きでくり返される | InCut,IsCutPair.lt_besselLength_of_ne,scaledBesselLength,residueDomain | 確 |
| spanning | 9 | F5 | IsOpenCellBound と IsKernelBound はほぼ同じ構造体 | IsOpenCellBound,IsKernelBound | 確 |

### T16　定理 B：ポアンカレ級数とモーメント（145 行）

報告ごと：`2-spanning-remainingterms` 51、`2-spanning-unfolding` 43、`2-spanning-bessel-mainterm` 33、`spanning` 18

| 報告 | 番号 | 型 | 何が起きているか | 宣言 | 確かさ |
|---|---|---|---|---|---|
| 2-spanning-bessel-mainterm | 14 | F5 | 無限素点の軌道積分と正規化のスカラーに名前がなく、展開形でくり返される | besselOrbitalIntegral,normalizedOrbitalIntegral | 確 |
| 2-spanning-bessel-mainterm | 15 | F5,F7,F9 | 連言の真ん中が定義の言い換えで、docstring は存在の形で説明する | scaledSiegelConst_eq_and_massRatio_le,scaledSiegelConst | 確 |
| 2-spanning-bessel-mainterm | 16a | F6 | cosetAmplitude の符号の向き（u γ u'⁻¹ など）が補題ごとに違う | cosetAmplitude,hasSum_besselOrbitalIntegral_cosetAmplitude,entry_mem_entrySet | 確 |
| 2-spanning-bessel-mainterm | 16b | F5 | 有限素点の同じ対象についてほぼ同じ補題が二つ・三つある | entry_mem_entrySet,head_and_last_mem_entrySet,orbitPoint_top_translateByClassRep | 確 |
| 2-spanning-bessel-mainterm | 22 | F3 | side : FullOrCut を持ち回るが MainTerm の主張は .cut だけ | cosetAmplitude,FullOrCut | 確 |
| 2-spanning-bessel-mainterm | 23 | F3,F7 | if … then … else 0 で外側に値を付ける定義が多い | gramSection,headWeight,kloostermanSum,unitOrOne | 確 |
| 2-spanning-bessel-mainterm | 24 | F3 | 一つの補題に二つの場合を ∨ の仮定で入れている | norm_floorForm_div_massRatio_le | 確 |
| 2-spanning-bessel-mainterm | 25 | F3 | 二つの水準素数を Fin 2 で持ち、0 番だけが得を取る別の役をする | goodIdempotentAbove,chosenPlaces | 混 |
| 2-spanning-bessel-mainterm | 26 | F6 | 胞体・開が三つの別の条件を指し、大胞体に定義がない | Shape.openCell,IsOpenElement,termDisc | 確 |
| 2-spanning-bessel-mainterm | 27 | F6 | density・mass が多くの別の量に付く | lastEntryDensity,densitySum,massRatio,sphereMass | 確 |
| 2-spanning-bessel-mainterm | 28 | F6 | S・T・D・b・M・N・f・ρ などの一文字の名前が別の意味で衝突する | S,T,D,M | 確 |
| 2-spanning-bessel-mainterm | 3 | F1 | 篩の誤差の指数 2000n⁹→2403n⁹f→(1+b⁻⁴) が直書きで積み上がる | sieve,boundsDecay_prod,sq_sum_globalWeight_le,sieve_constant_le | 確 |
| 2-spanning-bessel-mainterm | 30a | F6 | 名前が中身を表さない定義（ν²、篩の形式 bandLimit、各種定数など） | oneSubNormSqInvCorner,bandLimit,besselGraph,normalizingConst | 確 |
| 2-spanning-bessel-mainterm | 30b | F9 | ファイルの中身と名前・使い先が合わない（Basic.lean に大域の対象など） | BadTypes,PositiveType,FillingLevel | 確 |
| 2-spanning-bessel-mainterm | 31 | F6,F5 | 高さ [ν]_v に定義がなく、式が毎回展開される | sum_height_inv_cube_le,frequency_term_le | 確 |
| 2-spanning-bessel-mainterm | 32a | F7 | Rewritten from exists_… で証人を定義にして _spec の連言を付けたものが多い | besselAverageMajorant,cutDecayMajorant,denominatorCosetNumerator,derivativeKerne | 確 |
| 2-spanning-bessel-mainterm | 32b | F9 | 書き換えた定義の docstring が元の存在定理の文のまま | cutPairingScalar,integralOffLift,translatePairingOperator | 確 |
| 2-spanning-bessel-mainterm | 33 | F7 | 等式の仮定（hM : M = 9r² など）で名前を入れている主張 | hM,hP,hR,hC | 確 |
| 2-spanning-bessel-mainterm | 34 | F7 | 𝔰.k−1 を避けるための引数 kPred が通される | kPred,normalizingConst,sieve_constant_le | 確 |
| 2-spanning-bessel-mainterm | 36a | F7 | sectionMatrix の二変数化、BoundsDecay の全称など証明の都合で決まった形 | sectionMatrix,IsSpread,densitySum,BoundsDecay | 確 |
| 2-spanning-bessel-mainterm | 37 | F8 | ℝ と ℝ≥0∞（と ℝ≥0、ℂ）の行き来が多い | besselBallVolume,massRatio,linkSecondMoment,pairingBoundSq | 確 |
| 2-spanning-bessel-mainterm | 38a | F2 | 同じ中間群 Z が二つの主張で別々の ∃ として出る | exists_intermediateGroup_norm_floorForm_div_le,exists_intermediateGroup_sieveSys | 混 |
| 2-spanning-bessel-mainterm | 38b | F2 | 対象が ∃ で出てくる主張（多連言のものを含む）が多い | exists_isOpenCellBound,exists_unitary_schur_rep,exists_injective_mem_besselU_and | 確 |
| 2-spanning-bessel-mainterm | 39b | F9 | SieveSystem 冒頭の B₀ と構造体の引数 En が違う | SieveSystem | 確 |
| 2-spanning-bessel-mainterm | 39c | F9 | IsAdmissible の要約がファイルごとに違う | Filling.IsAdmissible | 確 |
| 2-spanning-bessel-mainterm | 39e | F6 | 証明の中で Filling の別のフィールドと同じ名前を付けている | pow_chain,half_pow_le_inv_pow_six | 確 |
| 2-spanning-bessel-mainterm | 39h | F9 | goodPoincare の docstring と定義が合うか確かめられていない | goodPoincare,goodProjTranslate | 推 |
| 2-spanning-bessel-mainterm | 4 | F1 | 第二モーメントから enough_forms まで 5b⁻⁴、9b⁻⁴、(8b²)⁻¹、3/2 などが直書き | isNearIsometry_e₀_comp_scaledPoincare,isSpread_goodPoincare,IsSpread | 確 |
| 2-spanning-bessel-mainterm | 40d | F9 | 筋の上で要の関係が補題の名前からは見つけにくい所にある | mem_openCell_iff,gramDiscReal_eq_norm_det_sq_mul,scale_mul_le_pow,exponent_add_l | 確 |
| 2-spanning-bessel-mainterm | 5 | F4,F6,F7 | SieveSystem は連言のフィールド、ℕ 添字の頭、ファイルごとに違う質量の界の名前を持つ | SieveSystem,integrable_and_integral_update,integrable_and_integral_sum_update | 確 |
| 2-spanning-bessel-mainterm | 6 | F5,F6 | 頭の表し方が 5 通りあり、同じ let x … let y … が 4 つの主張にくり返される | sieve,gramScalar_mul_headDensity,prod_bandLimit_eq_gram,scaledHead | 確 |
| 2-spanning-bessel-mainterm | 7 | F4,F7 | ジーゲルの段の 5 つの主張が同じ長い仮定の列を持ち、R を等式の仮定で入れる | sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity,NamesLink,siegel_constant | 確 |
| 2-spanning-bessel-mainterm | 8a | F4 | T が十分大きいという条件が 5 つの仮定に分かれて通され、説明文も 10 回くり返す | exists_places_integralOff,exists_integralPlace,exists_isFillingData | 確 |
| 2-spanning-remainingterms | 1 | F1 | τ=tailScale の指数の勘定（2、l+2、6、10、16、32）が主張の中に数として散らばる | tailScale,cellRankSecondMoment,orbitBound,sum_termSize_mul_le | 確 |
| 2-spanning-remainingterms | 10 | F5,F3 | maxGauge の定義の形と使う形が違い、別の形が何度も書かれる | maxGauge,maxGauge_eq,isotropicRowsIndex_top | 確 |
| 2-spanning-remainingterms | 11 | F5 | levelGauge の因子 M^(2min(ϱ,j)f) が orbitBound の中にも入っている | levelGauge,orbitBound,termSize,termSize_sq_le | 確 |
| 2-spanning-remainingterms | 12 | F3 | 頂上かどうかを j−ϱ の切り捨て、if、x ≠ 1 → の仮定で選んでいる | minorNorm,orbitBound,pairDiscriminant_sq_le | 確 |
| 2-spanning-remainingterms | 13 | F1 | 切る前後の差の b⁻⁴⁰ は意味の無い数で、尾 b^(−k³f) が 3 か所に同じ式 | secondMoment_sub_cut_le,card_residueGL_mul_b_pow_le | 確 |
| 2-spanning-remainingterms | 14a | F7 | 存在を sInf、if、Nonempty.some、out、無限なら 0 に置き換えた定義が多い | discriminant,frameTermReduction,sublatticeBasis,torsionIndex | 確 |
| 2-spanning-remainingterms | 14b | F6,F7 | 明示された定義の定理名がすべて _spec で、何を言う定理かが名前から消えている | volumeRatioMajorant_spec,schurProductMajorant_spec,frameDifferenceColumns_spec | 確 |
| 2-spanning-remainingterms | 15 | F5,F6 | γf の X₀ 成分が語順だけ違う二つの名前と第三の書き方で出る | framePartX₀,RealPlace.frameX₀Part | 確 |
| 2-spanning-remainingterms | 16a | F5 | 積の行列が E・ℂ・アデールで三つの名前を持つ | frameProducts,realFrameGram,frameGram | 確 |
| 2-spanning-remainingterms | 16b | F5 | 部分枠とその小行列式が五通りの書き方で出る | subframeIndices,RealPlace.subframeIndex,IndexBelow,initialIsotropicIndex | 確 |
| 2-spanning-remainingterms | 16c | F5 | z と γz の二本が添字の型と順の違う二つの定義で出る | lastPair,lastFramePair,zFormIndex | 確 |
| 2-spanning-remainingterms | 16d | F5 | 共有ベクトルが三つの版で定義されている | sharedFrameCoords,sharedAdjugateFrameCoords,sharedVectors | 確 |
| 2-spanning-remainingterms | 16e | F5 | 格子の判別式が五通りに定義されている | sublatticeDiscriminant,discriminant,latticeDisc,linkDiscSq | 確 |
| 2-spanning-remainingterms | 16f | F5 | 指数が sublatticeIndex と submoduleIndex の二通り | sublatticeIndex,submoduleIndex,submoduleIndex_termLattice | 確 |
| 2-spanning-remainingterms | 16g | F5 | Λ∩X₀ が二つの定義と仮定の直書きで出る | classLatticeX₀,integralColumns,classCoordX₀ | 確 |
| 2-spanning-remainingterms | 16h | F5 | 判別式が有界な格子の型が二つの名前と直書きで出る | BoundedDiscSublattice,ClassBoundedDiscLattice,sum_discriminant_inv_le | 確 |
| 2-spanning-remainingterms | 16i | F5,F9 | 同じ主張の補題が二つ三つあり、基本補題の置き場所も違う | exists_isIntMatrix_mul_eq,exists_isIntMatrix_mul_eq_of_col_mem,columnCoordinates | 確 |
| 2-spanning-remainingterms | 16j | F5 | 二つの補題とその連言が並んでいる | of_le_and_discriminant_eq_mul_index,map_of_unitary,linearIndependent_linkVectors | 確 |
| 2-spanning-remainingterms | 16k | F5 | リンクごとの項が四通りに書かれ、linkSecondMoment の T はいつも {𝗀≠0} | InSameLinkClass,piece,termsOfLink,linkSecondMoment | 確 |
| 2-spanning-remainingterms | 17 | F8 | 二次モーメント・大きさ・判別式・個数で ℝ と ℝ≥0∞、ℕ、二乗と平方根が混ざる | secondMoment,linkSecondMoment,discriminant,linkDiscSq | 確 |
| 2-spanning-remainingterms | 18a | F9 | Denominators.lean の全宣言がファイルの外で使われていない | linearIndependent_mkQ_frameImage_coe_and_sup_eq | 確 |
| 2-spanning-remainingterms | 18b | F9 | termLattice の意味を述べる定理などがファイルの外で使われていない | exists_lift_mem_linkedX₀_iff_exists_orthogonal,linkVectors_mulVec_eq_zero_iff | 確 |
| 2-spanning-remainingterms | 18c | F9 | columnCoordinates などが外で使われていない | columnCoordinates,columnLatticeMap,IsValuationPair.isBezout | 確 |
| 2-spanning-remainingterms | 19a | F6,F9 | ファイル名と中身が合わない（BorderedDeterminant、Denominators など） | BorderedDeterminant,OrbitSize,Size,Denominators | 確 |
| 2-spanning-remainingterms | 19b | F9 | Unfolding と RemainingTerms が互いに import し合い、Box は残りの項専用でない | Box,SiegelLemma,BorderedDeterminant | 確 |
| 2-spanning-remainingterms | 2 | F1 | 箱と切断の半径 b^26→b^27→…→b^(10⁵n⁹f) が各補題の具体的な指数として積み上がる | residueDomain,frameBoxRadius,InCut,two_mul_count_exponent_le | 混 |
| 2-spanning-remainingterms | 20a | F6 | 判別式・ゲージ・余階数・レベル・大きさ・ブロックの語が別の意味で使われる | termDisc,discriminantBound,linkCorank,minorGauge | 確 |
| 2-spanning-remainingterms | 20b | F6 | ν、τ/α、f、A/X、z、i などの記号が場所によって別のもの | ν,τ,f,z | 確 |
| 2-spanning-remainingterms | 20c | F6 | 名前が中身を表していない定義がある | InSameLinkClass,IsNearTermAt,tailScale,RowVanishesModPiN | 確 |
| 2-spanning-remainingterms | 21 | F1,F2 | 名前の無い定数（200fk·rd の冪、N^f、b^(366n⁴f)、2ϱ+4+2）がくり返される | tsum_sublatticeDiscriminant_inv_le,sum_tsum_discWeightIfRowVanishes_le | 確 |
| 2-spanning-remainingterms | 22a | F2,F4 | 格子 L から決まる有理的な張る空間 V を ∃ で述べている | IsLatticeOfRank.exists_eq_colLattice_sublatticeBasis_mul,exists_saturatedLattice | 確 |
| 2-spanning-remainingterms | 22b | F2 | sum_termSize_mul_le の仮定 ∃ η D に入るのは三通りの決まった値 | sum_termSize_mul_le,sum_termSize_mul_inSameLinkClass_le | 確 |
| 2-spanning-remainingterms | 23 | F3 | Option、指示関数、if による場合分けが多い | Piece,piece,sharedVectors,subspaceDiscWeight | 確 |
| 2-spanning-remainingterms | 24 | F1 | 余階数の上界 l ≤ n³ が数学的な上界ではなく評価の副産物 | sum_pairDiscriminant_inv_le,corank_le_and_pairDiscriminant_le | 確 |
| 2-spanning-remainingterms | 25 | F1 | Gain の 2/M と (2²)^(2if) が名前なしでくり返される | pairDiscriminant_sq_le | 確 |
| 2-spanning-remainingterms | 26 | F1 | 出どころを確かめていない数（270n²f、92n³、1/5、7 ≤ k など）が主張に直書き | pairingBoundConst,OrbitSize | 混 |
| 2-spanning-remainingterms | 27a | F9 | 定義の docstring が定理の文のままか Rewritten from だけ | frameDifferenceQuotient,linkLastCoordinate,sharedFrameCoords,residueBlockLabel | 確 |
| 2-spanning-remainingterms | 27b | F9 | +0 の残りかす、途中で切れた docstring、次の定義を説明する docstring がある | schurLocalMajorant,cellRank,maxGauge | 確 |
| 2-spanning-remainingterms | 28 | F4,F9 | 仕分けの補題が長い仮定の列を引きずり、各段で何を固定するかが読めない | IsFrameSet.encard_le,encard_le_of_colouring | 確 |
| 2-spanning-remainingterms | 29 | F6 | 類の格子を一行が π̄ を法として消えると行列の操作の名前で書く | RowVanishesModPiN,LatticeStabilizerCoset,InverseRowsCongruent | 確 |
| 2-spanning-remainingterms | 3 | F1 | OneRealPlace は半径を引数に取るが kernelBound で数に戻り (b^13/M²)^… が 4 回出る | volumeRatioMajorant_spec,kernelBound,kernelBound_le,b_pow_div_M_sq_le | 混 |
| 2-spanning-remainingterms | 30 | F6,F5 | リンクの余階数 c⁺ と格子の余階数 l の関係が主張の中の式でしか分からない | linkCorank,le_finrank_commonLink_add,commonLink | 確 |
| 2-spanning-remainingterms | 31 | F9 | HasCellRank の説明文が全体で 20 回以上くり返される | HasCellRank | 確 |
| 2-spanning-remainingterms | 4 | F4 | LinkSplitting に選ぶデータ・条件・データに依らない結論・結論の不等式が一つに入る | LinkSplitting,nonempty_linkSplitting,isLatticeOfRank_commonPart | 確 |
| 2-spanning-remainingterms | 5 | F4 | IsLabelledPair の 6 フィールドのうち 4 つは定義や別の定理から決まる | IsLabelledPair,residueBlockLabel_spec,pairLattice | 確 |
| 2-spanning-remainingterms | 6a | F4 | IsKernelExtension の 6 フィールドのうち 3 つは他から決まる | IsKernelExtension | 確 |
| 2-spanning-remainingterms | 6b | F4,F9 | IsOrthogonalLift の一番大事な性質がフィールドにも補題名にも無い | IsOrthogonalLift | 確 |
| 2-spanning-remainingterms | 6c | F4 | IsTriangularBasis の引数 ω と L が互いに決まる | RealPlace.IsTriangularBasis,exists_triangularFrameChange | 確 |
| 2-spanning-remainingterms | 7 | F3,F7 | cellRank は無ければ 0 だが 0 は意味のある階数で、使う側が ¬HasCellRank 0 を仮定する | cellRank,HasCellRank | 確 |
| 2-spanning-remainingterms | 8 | F5,F6 | 数える項の述語が 6 通りあり、決まるブロックの s を毎回 ∃ s で書く | IsNearRepresentative,IsNearTermAt,nearRepresentativesOver,frameTermReduction | 確 |
| 2-spanning-remainingterms | 9 | F2,F7 | 格子 L¹・L⁺_γ が定義されず、型についての存在の述語でしか述べられない | HasIntegralLifts,HasLevelLifts,exists_hasLevelLifts_linkDiscSq_le | 確 |
| 2-spanning-unfolding | A1 | F1 | ほぼ等長までの誤差の鎖が b⁻¹⁵、b⁻¹²、b⁻⁸/2、5b⁻⁴ など段ごとに違う具体的な数で書かれる | sqrt_secondMoment_compl_besselS_le,secondMoment_compl_besselS_le,isNearIsometry_ | 確 |
| 2-spanning-unfolding | A2 | F1 | 全体の第二モーメントの鎖で 1+9/b⁴、b^(−6k)、3/b¹⁰ などが直書きで、証明内の名前 stabFactor が主張に出ない | sum_secondMoment_le,le_one_add_nine_mul_of_le_add,sum_not_isOpenElement_le | 混 |
| 2-spanning-unfolding | A3 | F1 | 箱と長さの数 b^26、b^27、b^(6n+2)、b^(37n)、b^(134n)、b^(270n²) が直書き | frameBoxRadius,residueDomain,IsBoxPartitionOfUnity.mem_frameBox_besselLength,IsN | 混 |
| 2-spanning-unfolding | A4 | F1 | AmplitudeSums の指数 r³f、3r³f、12n³rf、400r²、k³f と切断の誤差が名前なしでくり返される | cut_exponent_le,classCutoffSumBound,tsum_classCutoff_mul_inv_pow_le | 確 |
| 2-spanning-unfolding | A5 | F1,F4 | IsAdmissible の b^(11kf)、(M/b⁶)^(kf)、1+b⁻⁹ の出どころが主張から読めない | Filling.IsAdmissible,mainSecondMoment_div_identitySecondMoment_mem_Icc | 確 |
| 2-spanning-unfolding | A6 | F4 | Filling のフィールドに他のフィールドから出るもの（le_M、one_le_b など）がある | Filling,le_M,M_le_b_pow,pow_chain | 確 |
| 2-spanning-unfolding | A8 | F1 | FrameMass と Terms に 18l、2/N、10⁵n⁹f、40 ≤ kf などの数が直書き | unitSphereMass,tailScale | 混 |
| 2-spanning-unfolding | A9 | F1 | unipotentOrder は数に意味が付いている良い例だが定義は式のまま | unipotentOrder,card_freeEntry_besselIndex | 確 |
| 2-spanning-unfolding | B1 | F5,F7 | ポアンカレ写像が七段あり、Data.poincare が choose の点での poincareAt として定義される | poincareMap,Data.poincare,besselPoint,besselForm | 確 |
| 2-spanning-unfolding | B2 | F2,F7 | 同じ (g₀,t) が四回 ∃ され最後に choose、名前を付けた定数がまた ∃ に吸い込まれる | exists_besselFn_eq_integral,exists_poincareAt_eq_poincareMap_comp,besselMeasureF | 確 |
| 2-spanning-unfolding | B3 | F4,F5 | IsResidueDomain と IsBoxPartitionOfUnity は実例が一つずつしかない抽象 | IsResidueDomain,IsBoxPartitionOfUnity,reducedIndicator,residueDomain | 確 |
| 2-spanning-unfolding | B4a | F7 | 代表系や一意な元を最小点・有限和・sInf で定義している | residueDomain,residueShift,reducedChar,topFrameIndex | 確 |
| 2-spanning-unfolding | B4b | F7 | classFixerCutoff、weylBesselEquiv などが choose で定義される | classFixerCutoff,weylBesselEquiv | 確 |
| 2-spanning-unfolding | B4c | F7 | 閉じた式で定義し、余体積・次元などの意味は後の定理になっている | unipotentCovolume,sourceDim,unipotentOrder,scaledSiegelConst | 確 |
| 2-spanning-unfolding | B5 | F7 | _spec で束ねた補題が 26 個あり、要の定理が _spec の名前で定義の言い直しも含む | classFixerCutoff_spec,firstNormOnePairIndex_spec,firstFrameScalar_spec,frameEich | 確 |
| 2-spanning-unfolding | B6a | F9 | 定義なのに docstring が定理の文になっている | nonpositiveFrameCoordinates,middleClassBlock,principalLeviFactor,besselMeasureFa | 確 |
| 2-spanning-unfolding | B6b | F9 | _spec の docstring が Reconstruction from … だけで中身が読めない | principalLevelFactors_spec,singleResidueLift_spec,chosenResidueSum_spec | 確 |
| 2-spanning-unfolding | B7 | F4,F9 | HasAmplitudeBlocks を使う定理が毎回ユニタリ・正定値型の仮定を別に取り、docstring の共役が式から読みにくい | HasAmplitudeBlocks | 確 |
| 2-spanning-unfolding | C1 | F3 | M の上の素点が (Σ i, chosenPlaces i) × Bool で、Finset による別の表し方もある | reduceAboveM,idOrInvAdjoint,FrameVector,chosenPlacesAndConj | 確 |
| 2-spanning-unfolding | C2 | F3 | 二つの素数が Fin 2 で「もう一方」が i+1、役割の非対称が型から読めない | fixer,IsOpenElement,trace_besselTranslate_eq_mul_reducedChar | 確 |
| 2-spanning-unfolding | C3 | F3 | 有限群 ResidueGL がカリー化と Σ 添字の二つの形で出る | ResidueGL,reducedImageBesselHEquiv,chosenGL | 確 |
| 2-spanning-unfolding | C4 | F3 | if … then … else 0 で書いた主張や定義がある | amplitudeSum_besselS_one_eq_ite,amplitudeSum_besselS_apply,cutBessel,exists_eich | 確 |
| 2-spanning-unfolding | D1 | F5 | 同じ第二モーメントの評価が作用素の形と塊の形で二度ずつ述べられる | sum_secondMoment_le,HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le,secondMoment | 確 |
| 2-spanning-unfolding | D2 | F5 | 旗の共通ベクトルの理論が E の上と剰余体の上で二つある | PairOccursAt,PairOccursInColumnsAt,CharsAgree,Agrees | 混 |
| 2-spanning-unfolding | D3 | F5 | 左右を入れ替えただけなど同じ主張の補題が多い | frameImage_mulVec,mulVec_frameImage_one_mulVec,termDisc_eq_zero_iff,tsum_classCu | 確 |
| 2-spanning-unfolding | D4 | F5 | いくつかの定理を連言でまとめ直しただけの定理がある | norm_sq_middle_part_eq,ker_perpToPositive_and_surjective,card_mul_prod_frameMass | 確 |
| 2-spanning-unfolding | D5 | F5 | 同じ空間が isotropicSpan と flagSpan など別名で定義され、補題も対で並ぶ | isotropicSpan,flagSpan,isotropicPerp,framePerp | 混 |
| 2-spanning-unfolding | D6 | F5 | 同じ水準の部分群に三つ以上の名前があり、行き来の補題が列をなす | stdPrincipalLevel,principalLevel,latticeStabilizer,unitaryLevel | 確 |
| 2-spanning-unfolding | D7 | F5 | classCutoff の和が 1・積分が ν が形を変えて何度も述べられる | tsum_classCutoff_eq_one,lintegral_classCutoff_eq_unipotentCovolume,integral_clas | 確 |
| 2-spanning-unfolding | D8 | F5 | アイヒラー写像を二度作り、等長性も二系統ある | frameEichler,classEichlerElement,classEichlerCorrection | 混 |
| 2-spanning-unfolding | E1 | F6 | cut が三つの意味で使われ、cutBessel の中身は .full | cutBessel,classCutoff,FullOrCut.cut,boxedPoints | 確 |
| 2-spanning-unfolding | E2 | F6 | h_c、𝖴⁰、Λ、κ、R̄₀、D_l などの記号が別のものを指し、添字の始まりもずれる | classRep,classPoint,besselU0,realM | 確 |
| 2-spanning-unfolding | E3 | F6,F4 | Fits の仮定の名前が X と h で揺れ、7 個の引数の列が 81 回書かれる | Fits | 確 |
| 2-spanning-unfolding | E4 | F6 | 指標の名前が六つ以上あり、指標の条件 hj_genericConst が名前なしで引数に出る | selfDualChar,unipotentChar,reducedChar,besselChar | 確 |
| 2-spanning-unfolding | E5a | F6 | reduced・near・frame・class の語が別の意味に使われ、同じ写像の二つの版もある | reducedPoints,reducedImage,frameMass,classUnipotentToInf | 確 |
| 2-spanning-unfolding | E5b | F6 | identitySecondMoment などはモーメントでなく比べる相手の数で、名前から中身が読めない | identitySecondMoment,mainSecondMoment,pairCountScale,tailScale | 確 |
| 2-spanning-unfolding | E6 | F6 | M・N・b・k・s・r・T・W・P などの一文字の名前が衝突する | M,N,b,k | 確 |
| 2-spanning-unfolding | E7 | F6 | Agrees と CharsAgree の版の違いが名前から分からず、IsStable は何について安定か名前にない | Agrees,CharsAgree,Filling.IsStable | 確 |
| 2-spanning-unfolding | F1 | F8 | 重みと評価が ℝ・ℝ≥0∞・NNReal・ℕ を行き来する | classCutoff,classCutoffSumBound,unipotentCovolume,linkSecondMoment | 確 |
| 2-spanning-unfolding | G2 | F9 | 抽象と Data への適用が同じフォルダに混じり、一般の補題や無関係な定義が散らばる | FrameMass,FillingAdmissible,finHeadWeight,ReducedPoints | 確 |
| 2-spanning-unfolding | G4 | F9 | termsOver と塊の添字・内積の左右の対応を追うのに三つの定義を見比べる必要がある | termsOver,petersson_poincare,HasAmplitudeBlocks,besselTranslate | 混 |
| 2-spanning-unfolding | G5 | F7 | 類ごとの余体積が c に依らないという二段の主張が定義の時点で一つに畳まれている | unipotentCovolume,lintegral_classCutoff_eq_unipotentCovolume | 確 |
| 2-spanning-unfolding | G6 | F4 | IsAdmissible.scaledSiegelConst_le は結論の不等式で、その意味が仮定の式から読めない | IsAdmissible.scaledSiegelConst_le | 確 |
| spanning | 10 | F5,F1 | 同じ第二モーメントの評価が四つの層でくり返され、誤差 b⁻¹² などが直書き | sum_secondMoment_le,HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le | 混 |
| spanning | 11 | F1 | 補題が IsSpread B (3/2·ε) の形で仮定し、結論に 16ε、5/2 などが出る | IsSpread,isSpread_of_second_moment | 確 |
| spanning | 13 | F3 | M の上の共役な素点を Bool で選び、作用を Bool で切り替える | actionAt,FrameVector,vectorFixer,MeetsAt | 確 |
| spanning | 14 | F3 | 胞体の階数は無いとき 0、モーメントは if で切り替え、最上の胞体かを大小比較で表す | cellRank,cellRankSecondMoment,HasCellRank,termSize | 確 |
| spanning | 15 | F6 | gauge・near・stable・cut・Size・Data・admissible などの語が別の意味で使われる | Floors.Gauge,PlaceData.IsNear,Filling.IsStable,IsCutPair | 混 |
| spanning | 19 | F4 | Fits は引数 8・フィールド 7 で証人が引数に出て、l だけの条件も混ざる | Fits,IsDiscreteSeriesBessel,fitScale,fitChange | 確 |
| spanning | 1a | F4,F9 | Filling は 42 フィールドで、Shape だけの条件や導けそうな重複（one_le_b など）を含む | Filling,ten_pow_five_le_varrho,pow_le_k,pow_chain | 混 |
| spanning | 1b | F4 | 選ぶもの sourceLevel が IsAdmissible で principalLevel.comap と等式で決まる | Filling.sourceLevel,IsAdmissible.sourceLevel_eq | 確 |
| spanning | 2 | F4,F1 | 大きさの仮定が Filling と IsAdmissible に分かれ、6 定数を組んだ一つの不等式もある | Filling.IsAdmissible,five_le_N,N_le,scaledSiegelConst_le | 確 |
| spanning | 20 | F5,F6 | 有限群・表現・冪等元・ポアンカレ写像が D 側と S 側で二重になっている | chosenGL,ResidueGL,levelRepresentation,poincare | 混 |
| spanning | 21 | F5,F8 | secondMoment と linkSecondMoment で正規化も型（ℝ と ℝ≥0∞）も違う | secondMoment,linkSecondMoment | 確 |
| spanning | 22 | F7 | 代表系を埋め込みの最小元で定義するなど、証明の都合で決まった定義 | orbitMinima,residueDomain,residueShift,IsCutPair.majorant_spec | 確 |
| spanning | 23 | F4 | LinkSplitting が結論の判別式の不等式までフィールドに持つ | LinkSplitting,nonempty_linkSplitting | 混 |
| spanning | 25a | F9 | Sum.lean 冒頭の termSize の説明と定義がずれる（候補 8） | termSize | 確 |
| spanning | 25b | F9 | IsAdmissible の要約がファイルごとに違い、実際のフィールドと合わない | Filling.IsAdmissible | 確 |
| spanning | 25d | F9,F4 | Filling の docstring が他から導ける M の上下界を独立の条件として書く | Filling,M_le_b_pow,le_M | 推 |
| spanning | 7 | F5,F6 | 枠のグラム行列 Z と判別式 𝗀 が何重にも別の名前で定義されている | frameDisc,gramDiscReal,termDisc,frameProducts | 混 |
| spanning | 8 | F5,F9 | M^(2min(ϱ,j)f)·gauge が orbitBound と levelGauge に別々に書かれ、termSize の説明と定義がずれる | orbitBound,levelGauge,termSize,maxGauge | 確 |

### T17　定理 B：素点の理論（Frames）（79 行）

報告ごと：`2-spanning-frames` 73、`2-spanning-bessel-mainterm` 3、`spanning` 2、`2-spanning-unfolding` 1

| 報告 | 番号 | 型 | 何が起きているか | 宣言 | 確かさ |
|---|---|---|---|---|---|
| 2-spanning-bessel-mainterm | 13a | F4 | IsFillingData の P.ψ と F.levelUnit が選ぶものの顔をして等式で決まる | IsFillingData,psi_eq,levelUnit_eq | 確 |
| 2-spanning-bessel-mainterm | 39f | F9 | 双曲対の数の説明がファイルによって食い違う | PlaceData,HyperbolicBasis | 推 |
| 2-spanning-bessel-mainterm | 8b | F1 | PlaceData の型（6ϱ+13 など）が 18 行に直書きされる | IsFillingData,PlaceData | 確 |
| 2-spanning-frames | C1 | F1,F4 | 99n が構造体 IsCommonBound の条件に入り、そこから j+2、j+6 などと全体に広がる | IsCommonBound.lintegral_le,volume_pow_mul_le,correlation_plancherel | 混 |
| 2-spanning-frames | C10 | F4,F5 | star levelUnit = levelUnit の同じ条件が二度ある | PlaceData.star_levelUnit,IsLatticeData.integral_data | 確 |
| 2-spanning-frames | C11a | F1,F4 | IsLargeLatticeData に 1+2⁻ⁿ、m<9n、53n ≤ card ι が直に入る | IsLargeLatticeData.zeta_le_and_le_card,Gauge.pairs_le | 確 |
| 2-spanning-frames | C11b | F1 | PlaceData (Fin (k−(6ϱ+13))) … (ϱ+1+2ϱ+5) の型が同じ字面で 6 回以上出る | PlaceData,IsFillingData | 確 |
| 2-spanning-frames | C11c | F1 | 有限素点の殻と深さに 10⁸n⁴、10¹⁰n⁴、200n² などが直書き | lintegral_shells_le,enorm_floorForm_le | 混 |
| 2-spanning-frames | C11d | F1 | FixedLines に b^10、b^9、b^(6k)、p^r−1 などが直書き | fixedLineExponent,onePlaceVectorFixer | 混 |
| 2-spanning-frames | C12a | F2,F5 | 同じ生成元・尺度・比が別々の ∃ で名無しのまま出る | exists_stableProducts_eq_unit_mul_integers,exists_unit_mem_stableProducts,exists | 確 |
| 2-spanning-frames | C12b | F2,F4 | 構造体のフィールドの中に ∃ がある | Gauge.exists_blockKernel,Gauge.exists_commonBound,IsShell.exists_cover | 確 |
| 2-spanning-frames | C12c | F2 | 基底が ∃ なので PlaceData なども ∃ で出る | exists_isLatticeData,exists_unit_formIntegrandL1Norm_sq_le,exists_centre_of_isNe | 確 |
| 2-spanning-frames | C13a | F4 | 「左不変で近くない点で 0」の仮定の束が名無しでくり返される | partialUnitriangularGroup,IsNear | 確 |
| 2-spanning-frames | C13b | F4 | 「x と xy が M を法として近い」の仮定の束が名無しでくり返される | HasMatrixSize | 確 |
| 2-spanning-frames | C13c | F4 | TwoGauges の四つ組の仮定が 5 補題にくり返される | IsNear | 確 |
| 2-spanning-frames | C13d | F4 | 頭 p,q に合った尺度の仮定の束が実・有限素点でくり返される | IsHead,gauge | 確 |
| 2-spanning-frames | C14 | F5,F4 | 同じ三条件を IsBalanced は引数 ζ で、HasShortDual は ∃ で書く | Size.IsBalanced,HasShortDual,IsOrthogonalBelow | 確 |
| 2-spanning-frames | C15 | F3 | 重みと周波数の二つの型が選言の仮定で二度書かれる | exists_unit_formIntegrandL1Norm_sq_le,enorm_floorForm_le | 確 |
| 2-spanning-frames | C16 | F3,F7 | 測度が階全体の体積か二次曲面の測度かを測度の等式の if で判定している | floorModelMeasure | 確 |
| 2-spanning-frames | C17 | F3 | 自然数 ε と ε ≤ 1 で真偽値を表している | heisenbergElem | 確 |
| 2-spanning-frames | C18 | F3 | if の連鎖で階の種類を選び、範囲外に dirac 1 などを置く | floorMeasure,weightedSquareSum,climbConst,cutBesselLocalCorrelation | 確 |
| 2-spanning-frames | C19 | F3 | e < 1 →、j ≠ 0 → などの条件つきの仮定で場合をまとめている | lintegral_le_of_shells,formMajorant_sq_le | 確 |
| 2-spanning-frames | C2 | F1,F4 | IsShell の条件に 9n、高さの 2 乗、1200n²、400n² が直に入っている | Gauge.IsShell | 混 |
| 2-spanning-frames | C20 | F3 | 素点のブロック分けに Option と o.elim を使っている | onePlaceVectorFixer,selectedPlaceIndex?,conjugatePlaceBlock? | 確 |
| 2-spanning-frames | C21 | F7 | ∑ᶠ で一つしかない値を取り出す定義が三つあり、意味が読めない | extendedBesselChar,fiberPairing,stepFunctionExtension | 確 |
| 2-spanning-frames | C22a | F7,F9 | Rewritten の定義と _spec の対が 29 あり、定義の docstring が定理の文のまま | besselSubgroupMeasure_spec,closeBelowLift_spec,minorScalingUnit | 確 |
| 2-spanning-frames | C22b | F7 | 証明の項をそのまま定義にした読みにくい式（n⁻¹⁻¹ など）がある | closeBelowLift,heisenbergSectionCoefficient,stableProductUnit,haarRatio | 確 |
| 2-spanning-frames | C23 | F7 | 最小の添字、最小の 2 冪による定義があり、殻が実・有限で別の形 | realDepthIndex,dyadicShell,dyadicShellIndex | 確 |
| 2-spanning-frames | C24 | F7 | cutSquare が指示関数を ∞*m と ⊓ で書いている | cutSquare,closeMass | 確 |
| 2-spanning-frames | C25 | F7 | normFiberMeasure が Classical.epsilon で定義されている | Place.normFiberMeasure | 確 |
| 2-spanning-frames | C26 | F9 | 使わない引数 _F でドット記法だけを得ている定義がある | PlaceData.blockRank,PlaceData.headDensity,floorModelMeasure | 確 |
| 2-spanning-frames | C27 | F5 | 実素点と有限素点で殻・深さ・殻の和などの同じ形が二度書かれる | dyadicShell,isShell_dyadicShell,lintegral_formMajorant_ne_top,headGaugeRadius_sp | 混 |
| 2-spanning-frames | C28 | F5 | 完全に同じ主張・ほぼ同じ主張・連言で束ねただけの補題が多い | boxSet_eq,box_eq,mem_gauge_ofSize_iff,leadingMinor_mem_ofSize | 確 |
| 2-spanning-frames | C29a | F5 | Heisenberg 群の階数 r_l に定義がなく式が何度も書かれる | floorModulus,headDensity,sectionMeasure | 確 |
| 2-spanning-frames | C29b | F5 | ∏ floorModulus が有限素点だけで名付けられ、他では書き下される | unipotentMass,shellNormalization | 確 |
| 2-spanning-frames | C29c | F5 | ‖k‖² が W の場合だけ名付けられ、一般の k では書き下される | pairingNormSq | 確 |
| 2-spanning-frames | C29d | F5 | θ_(j−1)∗⋯∗θ_0 に名前がなく毎回 descConv で書く | descConv,quotientMeasureFrom | 確 |
| 2-spanning-frames | C29e | F5,F6 | 二点からの近さが三通りの述語で書かれる | IsShortFrom,IsStable,Size.AgreesModulo | 確 |
| 2-spanning-frames | C29f | F5,F6 | position ball が二つの別の定義を指し関係が証明の中にしかない | positionsOfSize,positionBall | 混 |
| 2-spanning-frames | C3 | F1 | 殻の和の指数（2·10⁶n³、10⁵n²、3·10⁸n⁴ など）が段ごとに積み上がる | IsShell.setLIntegral_le,lintegral_le_of_shells | 確 |
| 2-spanning-frames | C30 | F5 | 実素点の本物の長さと抽象の長さの述語をつなぐ橋の補題がない | lengthAt,inducedLength,realDepth,Size.LengthLeAt | 確 |
| 2-spanning-frames | C31 | F6 | gauge が三つの意味で使われ、Gauge の定義の場所もファイル名から探せない | Gauge,Size.GaugesDifferLe,TwoGauges | 確 |
| 2-spanning-frames | C32 | F6 | floor・level・cut・near/close・head の語が多義で使われる | floorForm,floorConst,floorsConst,levelUnit | 確 |
| 2-spanning-frames | C33a | F6 | depthWeight など名前が中身と逆・ずれている定義がある | depthWeight,volumeExponent,weightedSquareProduct,shellNormalization | 確 |
| 2-spanning-frames | C33b | F6,F9 | ファイル名や名前空間が中身を表さない | FixedLines,TopFloor,BesselVector,RealPlaceSizes | 確 |
| 2-spanning-frames | C33c | F6 | IsPairingKernel の第三引数の名が w、d、weylRatio と場所で違う | IsPairingKernel | 確 |
| 2-spanning-frames | C34 | F6 | F・K・T・S などの一文字の名前が場所によって別のもの | F,K,T,S | 確 |
| 2-spanning-frames | C35 | F6 | 引数の順と、二点か点と位置かの使い分けが揃っていない | weightedSquare,weightedSquareSum,depth,IsStable | 確 |
| 2-spanning-frames | C36 | F8 | ℕ・ℝ・ℝ≥0∞ の行き来が深さ・モジュラス・定数で多い | PlaceData.depth,realDepth,floorModulus,genIndex | 確 |
| 2-spanning-frames | C37 | F9 | フォルダの案内が依存の順でなく、無い定理を挙げ、出口の SieveSystem を書かない | Lengths | 確 |
| 2-spanning-frames | C38a | F9 | lastEntryDensity が q を読まず p と q で対称でないと docstring が断る | PlaceData.lastEntryDensity | 確 |
| 2-spanning-frames | C38b | F9 | docstring が無い補題・定義や書き換えの経緯を指す | dyadicShellIndex,secondBlockIndex,fiberPairing_off_orbit | 確 |
| 2-spanning-frames | C38c | F9 | docstring と名前・式の形がずれている | fiberPairingSupport,IsCutBessel.norm_floorForm_le,IsFillingData | 確 |
| 2-spanning-frames | C38d | F9 | docstring の無い補題がある | le_depth_iff,lengthAt_nonneg,measurableSet_positionBall | 確 |
| 2-spanning-frames | C39 | F9 | 一般の補題と数の不等式が筋の定理と同じ並びに置かれている | volume_closedBall_pi_complex,setLIntegral_inv_pow_sphereDensity_le,sum_sum_mul_i | 確 |
| 2-spanning-frames | C4 | F1 | 深さと一つの枠の定数 10⁴n、10⁶n²、4600n、4900n などが直書きされ名前が使われない | floorMassLe_depth_pow,floorsConst,floorConst,headDensity_mul_lintegral_le_mul_pa | 確 |
| 2-spanning-frames | C40 | F9 | 主張が長く結論までに仮定が十以上並ぶ定理がある | integrable_and_integral_succ_eq_mul_floorForm,exists_volume_stableProducts_le,id | 確 |
| 2-spanning-frames | C41 | F4,F7 | 上界の存在を上限の有限性に書き換え、連言で定数として引き回す | IsPairingKernel,pairingIntegralBound,lintegral_enorm_unfoldedPairing_le | 確 |
| 2-spanning-frames | C42 | F1 | 和で大きさが +1 になる法則が実素点だけのためで、有限素点では不要 | Size.sum_mem_ofSize | 確 |
| 2-spanning-frames | C43 | F3,F6 | update p a (unitOrOne c) で測度 0 の集合の値を埋めている | unitOrOne | 確 |
| 2-spanning-frames | C44 | F5,F6 | Bessel 関数の述語が抽象と実素点で別に定義されている | Place.IsBessel,PlaceData.IsCut,IsBesselFunction | 推 |
| 2-spanning-frames | C45 | F4 | IsShell の条件の多くは W,p,q を使わず、覆いと深さの二つが混ざる | Gauge.IsShell | 混 |
| 2-spanning-frames | C46 | F7 | 添字を equivFin の番号で切って三つのブロックに分ける | firstBlockIndex,secondBlockIndex,PlaceData.freeIndex | 確 |
| 2-spanning-frames | C47 | F1 | 実素点の IsCommonBound に定数 36 が直書きされる | IsCommonBound | 確 |
| 2-spanning-frames | C48 | F5 | formMajorant_sq_le の四つの補題が並び、j=0 だけ指数が 2 倍で合わない | formMajorant_sq_le,formMajorant_zero_sq_le_of_hasDeepVector | 確 |
| 2-spanning-frames | C5 | F1 | 大きさの番号（5、7、11、17、60n²、99n など）が固定で、別の由来の同じ数 99n もある | Size.sum_mem_ofSize,GaugesDifferLe.of_succ,floorMassLe_of_chart,closeBelowLift_s | 混 |
| 2-spanning-frames | C6a | F1 | 階の質量の上界 (πρ²⁴)^k ρ^(9999n) が名前なしで何度も出る | floorMassLe,one_le_massBound | 確 |
| 2-spanning-frames | C6b | F1 | 殻の和の上界の長い式が名前なしで何度も出る | formConst_mul_lintegral_le | 確 |
| 2-spanning-frames | C6c | F1,F5 | 減衰 b^(2000n⁹)·dampedPower と重みの同じ式が 4 回書かれる | HasLocalBounds,headWeight,dampedPower | 確 |
| 2-spanning-frames | C6d | F4 | 形式次数についての仮定の束が同じ文字で 3 回くり返される | deg_pos,h_coeff,deg_le,h_degree | 確 |
| 2-spanning-frames | C6e | F1 | 位置の球の尺度 b^(6r)ρ^(11n) などが直書きされる | positionBall | 確 |
| 2-spanning-frames | C6f | F1 | RealPlaceSizes の数（6n+2、8r、s+3n+6、10⁸ など）が直書き | RealPlaceSizes | 混 |
| 2-spanning-frames | C7 | F4 | Gauge に尺度と無関係な条件と証明用のデータ closePairUnit が入っている | Gauge,pairs_le,closePairUnit,two_mul_blockRank_le | 混 |
| 2-spanning-frames | C8 | F4 | PlaceData の選ぶもの三つが具体化では等式で決まり、条件 4 つが連言の束 | PlaceData,IsLatticeData,boxSet_eq,closePairs_eq | 確 |
| 2-spanning-frames | C9 | F4,F6 | RealPlaceSizes・IsCutBessel の引数 ρ、s が等式で決まり、名前が Size と紛れる | RealPlaceSizes,IsCutBessel,rho_eq,k_eq | 確 |
| 2-spanning-frames | 表-IsPairingKernel | F9 | IsPairingKernel の引数 j を使うのは conj_eq_self だけ | PlaceData.IsPairingKernel | 確 |
| 2-spanning-unfolding | A7 | F1 | 型の中の数 6ϱ+13、3ϱ+6 が三つの補題の引数にそのまま出る | PlaceData,IsFillingData | 確 |
| spanning | 16 | F4 | PlaceData と Gauge で選ぶものが後で等式で決まり、連言がフィールドに束ねてある | PlaceData,Gauge,IsLatticeData | 確 |
| spanning | 18 | F1 | Frames と MainTerm で次元や指数（6ϱ+13、99n、P^20 など）が直書きされている | IsFillingData,IsLargeLatticeData,positionBall | 確 |

### T18　全体にわたるもの（91 行）

報告ごと：`2-onelift` 29、`2-appendix-derivatives` 19、`2-determinant-auxforms-chain-norms` 11、`2-upperbound-objects-divisibility` 9、`2-determinant-exchange` 4、`2-spanning-bessel-mainterm` 4、`determinant-onelift` 4、`reduction-derivatives` 3、`2-spanning-unfolding` 2、`2-upperbound-kernels-elementarydivisors` 2、`spanning` 2、`2-spanning-remainingterms` 1、`upperbound` 1

| 報告 | 番号 | 型 | 何が起きているか | 宣言 | 確かさ |
|---|---|---|---|---|---|
| 2-appendix-derivatives | B25a | F9 | ① の主定理は UpperBound にあり、逆に Vacuum が UpperBound/Seesaw を import する | Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination, norm_finMultiplie | 混 |
| 2-appendix-derivatives | B25b | F6 | Vacuum が FormalGroup と Divisibility に依存し、Vacuum/Divisibility の名前がフォルダと同じ語 |  | 確 |
| 2-appendix-derivatives | B25c | F6 | ShortVectors の見出しは Tight frames で、TightFrames の中心は尺度と IsResolutionProduct | IsTightFrame | 確 |
| 2-appendix-derivatives | C14a | F6 | NullFrames の題は「The change of directions」で null frame の語が本文に出ない |  | 確 |
| 2-appendix-derivatives | C14b | F9 | NormalForm 後半は Sharpness 専用の補題 | partnerPowerSum | 確 |
| 2-appendix-derivatives | C14c | F9 | ThetaProducts が Divisibility と Vacuum を import し、FormalGroup が逆向きに依存 | Parameters.partner, exists_hasNormalForm | 確 |
| 2-appendix-derivatives | C14d | F6 | FormalGroup/Resolution の中身は形式群の話ではない | IsResolution, IsIntegralAbove, thetaProd | 確 |
| 2-appendix-derivatives | C14e | F9 | FrobeniusCongruence の後半は Sharpness 用の別の話 | norm_coeff_taylorVia_translatedX_eq_one | 確 |
| 2-appendix-derivatives | C14f | F6 | Vacuum/Divisibility.lean と Divisibility/ フォルダが同じ語で、別の評価も入っている | norm_jet_jetSeries_le_one | 確 |
| 2-appendix-derivatives | C14g | F9 | Count の Schur 行列から小行列式への節は数え上げと独立 |  | 確 |
| 2-appendix-derivatives | C14h | F9 | NullFrames が Lib.Cohomology.Etale.Basic を import する（中身は行列の消去） |  | 混 |
| 2-appendix-derivatives | C21a | F9 | docstring の末尾が「Rewritten using …」という証明の経過 | exists_det_dvd_and_dvd_mulVec, congruencePart_eq_smul_X_pow_add | 確 |
| 2-appendix-derivatives | C21b | F9 | docstring のない補題が多数ある |  | 確 |
| 2-appendix-derivatives | C21f | F9 | 剰余体上の一次独立から整な点を取る一般の補題で Lib 向き | exists_norm_le_norm_sum_mul_eval | 確 |
| 2-appendix-derivatives | D15g | F9 | 定義の展開の補題と、New 直下にある Lib 向きの一般の補題 | copySubst_apply, copySubst, IsLowestTerm, padicInt_sum_four_squares | 確 |
| 2-appendix-derivatives | D19a | F9 | NearPairs は曲線も級数も出ない素点の組合せと Legendre の勘定 |  | 確 |
| 2-appendix-derivatives | D19b | F9 | Cases の前半は枠と尺度の話で、場合分けは後半だけ | resolutionForms, resolutionVectors, taylorScale | 確 |
| 2-appendix-derivatives | D19c | F9 | LeastValuation の前半は一般の級数の補題 | IsLowestTerm, copySubst | 確 |
| 2-appendix-derivatives | D19d | F9 | Vacuum/Scale の冒頭が挙げる補題が Cases にある |  | 確 |
| 2-determinant-auxforms-chain-norms | 候補 17 | F6 | m・β・N・z・S・c・L・w・t・d が場所ごとに別の意味で使われる | HasDeepLevelSizes, IsProportional, IsPathDatum, gridChar | 確 |
| 2-determinant-auxforms-chain-norms | 候補 18g | F9 | New.Exchange 名前空間に交換と関係のない宣言が入っている | HasDeepLevelSizes, IsBranchingPairing, IsTriangle | 確 |
| 2-determinant-auxforms-chain-norms | 候補 32 | F9 | Chain と AuxiliaryForms の依存が入り組み、共通の土台が二つのファイルに分かれている | PathData, SquareLaw | 確 |
| 2-determinant-auxforms-chain-norms | 候補 33a | F9 | 見出しと docstring が存在しない宣言名 weightsOfRegularParameter を挙げる | weightsOfRegularParameter | 確 |
| 2-determinant-auxforms-chain-norms | 候補 33b | F9 | 見出しが自然数の定義を定理のように説明している | lastPathPeriodTermCount | 確 |
| 2-determinant-auxforms-chain-norms | 候補 33c | F9 | docstring が言う仮定を構造体が持っていない | IsBranchingPairing | 確 |
| 2-determinant-auxforms-chain-norms | 候補 33d | F9 | rallisOperator の docstring が書き換えの説明で、作用素が何かは別の所にある | rallisOperator, liftSeries | 確 |
| 2-determinant-auxforms-chain-norms | 候補 33e | F9 | 型の中に (0 + 1)・(0 + i) という式が残っている | GridIndex | 確 |
| 2-determinant-auxforms-chain-norms | 候補 33f | F9 | 見出しと gridChar の定義で番号が 1 ずれることが gridChar の docstring にしかない | gridChar, untwistedLiftChar | 確 |
| 2-determinant-auxforms-chain-norms | 候補 33g | F9 | 「b = m で恒等」がタクティクの型の移し替えで実装されている | transposedChain | 確 |
| 2-determinant-auxforms-chain-norms | 候補 33h | F9 | structure SquareLaw に : Prop がない | SquareLaw | 混 |
| 2-determinant-exchange | 34d | F9 | 名前空間の外の _root_ 宣言があり、名前空間がファイルごとにばらばら | AreMatched.right_eq_pow_mul_apply_smul | 確 |
| 2-determinant-exchange | 35a | F9 | 枠のブロックの並びが docstring どうしで食い違う | IntegralFrame | 確 |
| 2-determinant-exchange | 35b | F9 | SplitTameChar の重みの正値性の説明が docstring ごとに違う | SplitTameChar | 確 |
| 2-determinant-exchange | 35c | F6 | docstring が重みの μ と同じ文字を指標に使う |  | 確 |
| 2-onelift | A-19f | F6 | 節の名前の Line・Natural form に当たる対象がない | LineIdentity, LineLeftSide, NaturalFormHolomorphic | 確 |
| 2-onelift | A-20a | F9 | 定義に 8 行の定理の docstring が付いている | weylColumnExponent | 確 |
| 2-onelift | A-20b | F9 | docstring が宣言に付いていない可能性があり、今は無い補題名を引く | integralWeylCoefficients | 混 |
| 2-onelift | A-20c | F9 | docstring が「Rewritten from firstFactorScale」と自分の名前を指す | firstFactorScale | 確 |
| 2-onelift | A-20d | F9 | 定義の docstring が一行で、何の数かは _spec 側にある | leftSidePhase, leftSideSeriesScale, stdClassSumNegPhase | 確 |
| 2-onelift | A-20e | F9 | 定義の docstring が定理の文で、中身は証明 hG を抱える式 | invariantFormPairing | 確 |
| 2-onelift | A-20f | F9 | 冒頭が名前から内容の分からない補題を主結果とし、存在しない宣言名を引く | leftSideSeriesScale_spec, stackedMinorDegreeAndDenominator | 確 |
| 2-onelift | A-20g | F9 | 冒頭の説明が主張（‖c‖²=C/Γ_j）と逆向きの関係を書く | heckeValueProd | 確 |
| 2-onelift | A-20h | F9 | 「glue_ϑ は ϑ=1 で short」の意味が上界の主張でしか分からない | glue | 確 |
| 2-onelift | A-20i | F9 | docstring が階数 1 を言うが定義は階数を仮定しない | IsTestForm | 確 |
| 2-onelift | A-25 | F9 | ExchangeData に五つ以上の別々の話が同居し、依存が逆向きに見える |  | 混 |
| 2-onelift | B-16a | F6 | ファイル名 LineCoordinates の Line に当たる対象がない | LineCoordinates | 確（下請け） |
| 2-onelift | B-16g | F9 | 格子と無関係な内容や一般論が GluedLattices・LineCoordinates・DeterminantProducts に置かれる | kernelVector, kernelClassSum, rowFixingLevel | 確（下請け） |
| 2-onelift | B-16h | F9 | 一般の補題が New.Rows、b と t だけの評価が New.Data の名前空間にある | firstMinimum_mul_le_hom, averagedKernelDatum | 確（下請け） |
| 2-onelift | B-8a | F9 | 定義に元の存在定理の docstring がそのまま付いている | singleColumnUnit, stackedMinorDegree, averagedKernelDatum, gluingChangeMatrix | 確（下請け） |
| 2-onelift | B-8b | F9 | 冒頭の Main results に実在しない名前や定義を定理として紹介している | stackedMinorDegreeAndDenominator, averagedKernelDatum | 確（下請け） |
| 2-onelift | C-11b | F9 | docstring が存在しない補題名を指すだけ | maximalMinorAnnihilatingRow_spec, blockDatumPhase_spec, assembleAtPlaces_spec | 確（下請け） |
| 2-onelift | C-11c | F9 | 定義の docstring が補題の主張になっていて、何の数か分からない | maximalMinorAnnihilatingRow, blockDatumPhase | 確（下請け） |
| 2-onelift | C-27a | F9 | 冒頭の「調和多項式」が主張に出てこない | lift_polyVector_blockDatum_eq_zero | 混（下請け） |
| 2-onelift | C-27b | F9 | docstring の条件と仮定 supportedOn の関係が確かめられない | blockDatumPhase | 推（下請け） |
| 2-onelift | C-27c | F9 | 冒頭が言う u・P・g が variable で入り、量化の場所が分からない | descentPairing | 確（下請け） |
| 2-onelift | C-27d | F9 | docstring は q の冪、Lean は √q の冪で書く |  | 確（下請け） |
| 2-onelift | C-27e | F9 | realShiftedVacuum 周りの docstring が短く、何のための対象か分からない | realShiftedVacuum | 混（下請け） |
| 2-onelift | D-11a | F9 | trivialLiftVolumeFactor の docstring が古い存在定理の文で、_spec は無い定理名を指す | trivialLiftVolumeFactor, trivialLiftLogConstant_spec, trivialLiftLogConstant | 確（下請け） |
| 2-onelift | D-19c | F9 | docstring の同じ前置きが六回・九回くり返される |  | 確（下請け） |
| 2-onelift | D-22a | F9 | PeriodAtOne の題・名前空間・ファイル名が中身と合わず、他の OneLift から使われない | detPeriod, detPeriod_insert | 混（下請け） |
| 2-onelift | D-22b | F9 | CharacterLift に一般の補題が同居している | LevelPlaces.LevelForm.inner_eq_petersson, DescentPair.heckePolyOnForms_liftHecke | 確（下請け） |
| 2-onelift | D-22e | F9 | 一般補題や純粋な群論の補題が New.Data 名前空間に置かれている |  | 確（下請け） |
| 2-onelift | D-24e | F9 | HasEmptyRow.hasLiftRank に docstring がない | HasEmptyRow.hasLiftRank | 確（下請け） |
| 2-spanning-bessel-mainterm | 36b | F9 | seal Finset.sum in などの検査を通すための注釈が点在する | seal Finset.sum | 確 |
| 2-spanning-bessel-mainterm | 40a | F9 | 主張の前の変数が毎回くり返され、名前空間を開かない | FiniteSieveSystem | 確 |
| 2-spanning-bessel-mainterm | 40b | F9 | omit [WeilData E] などが点在し、どの主張がどの仮定を使うかが宣言ごとに違う | omit | 確 |
| 2-spanning-bessel-mainterm | 40c | F9 | docstring が主張全体を英文で言い直して長く、同じ記号の説明がくり返される | sieve,lintegral_gramSection_integral_le | 確 |
| 2-spanning-remainingterms | 27c | F9 | Relation to the literature の節に中身が無い | FrameCount,ColumnLattice,Size | 確 |
| 2-spanning-unfolding | G1 | F9 | 10 行ほどの前提の段落が 16 個の docstring にくり返され、一か所で σ が τ になっている | HasAmplitudeBlocks,IsFillingData,HasCellRank,IsDecayMajorant | 確 |
| 2-spanning-unfolding | G3 | F9 | 型クラスの仮定が補題ごとにばらばらに付いたり omit されたりする | HasPrimitiveRoot5040,WeilData,IsAdmissible | 確 |
| 2-upperbound-kernels-elementarydivisors | 39b | F9 | 名前空間 New.Rows が行と無関係で、ThetaLiftGauge.lean の前後半が別の話題 | New.Rows | 確 |
| 2-upperbound-kernels-elementarydivisors | 50 | F9 | 対象に名前が無いため、長い docstring で設定を主張ごとに言い直している | — | 確 |
| 2-upperbound-objects-divisibility | F10 | F6 | lift、kernel、weight、numbering、rep、raises が別々の意味に使われている | liftKernel, liftGL, Kernel.raises, numbering | 確 |
| 2-upperbound-objects-divisibility | F3 | F6 | 「chosen」が固有名と「任意に一つ選んだ」の両方の意味で使われる | chosenPlace, chosenLevel, chosenEquiv, chosenGL | 確 |
| 2-upperbound-objects-divisibility | F4 | F6 | M、N、P、Q がそれぞれ複数の別のものに使われている | M, N, P, Q | 確 |
| 2-upperbound-objects-divisibility | F5 | F6 | r、n、k、t、h、π、Φ、ψ/Ψ、ω、θ/ϑ が複数の別の意味で使われている | r, n, k, t | 確 |
| 2-upperbound-objects-divisibility | F6 | F6 | 「レベル」が素数、部分群、場所、述語など複数の意味で使われる | levelX, IsSplitLevel | 確 |
| 2-upperbound-objects-divisibility | F9 | F9 | ファイル名・名前空間・節の名前が中身と合わない（AuxiliaryPair、Rows/Columns、namespace New.Columns など） | DescentPair, HeckeEdges | 確 |
| 2-upperbound-objects-divisibility | G3 | F8 | 切り捨ての引き算・割り算が多く、Rows の docstring 同士で式の書き方が違う | latticeScale, markedHalfDegree | 確 |
| 2-upperbound-objects-divisibility | H2 | F9 | 一般論と D の話が同じファイルにある | — | 確 |
| 2-upperbound-objects-divisibility | H4 | F9 | 証明が定義の中に入っている | heckePolyOnForms, thetaLift, scaledHeckeOperator, besselPeriod | 確 |
| determinant-onelift | 11-5 | F7,F9 | 「Rewritten from …」で切り出された定義の docstring が元の補題名を指すだけ | …Factor, …Constant, …_spec | 不明 |
| determinant-onelift | 16 | F7 | 性質を連言で束ねた主張と let…; A ∧ B ∧ … の形の _spec が多い | isTameFor_mul_and_lValueProd_eq, heckeValueRatioFactors_spec, HasEmptyRow | 混 |
| determinant-onelift | 18a | F8 | 全域化のため範囲外の添字を切り捨て・0 でつぶして型を合わせている | lowerPoint, quotientRatio, singleLift, liftDeterminant | 混 |
| determinant-onelift | 19 | F6 | 「flat」「♭」が空の行の組・W♭・res♭・Θ♭ の 4 つの別のものに使われている | HasEmptyRow, FlatIndex, flatRestriction, flatChainMap | 確 |
| reduction-derivatives | 19a | F7 | 周期・指標・定数などが .choose による選択で定義されている | seesawConst, chiM, vacuumScale, cmCurve | 確 |
| reduction-derivatives | 19b | F7,F8 | 「見つからなければ 0」の探索で定義され、中身は _spec を読まないと分からない | zetaExponent, lastIndex, cyclotomicBlockCount, colengthExponent | 確 |
| reduction-derivatives | 21d | F9 | ShortVectors と TightFrames のファイル名と見出し・中身がずれている |  | 確 |
| spanning | 24 | F9 | HasPrimitiveRoot5040 と WeilData が全体に通され、どこで本当に要るか読めない | HasPrimitiveRoot5040,WeilData | 混 |
| spanning | 25c | F9 | HasAmplitudeBlocks の意味を述べる同じ段落が 9 回くり返される | HasAmplitudeBlocks | 確 |
| upperbound | 21 | F9 | 定義の docstring が存在定理の文のまま、または何の係数かを説明していない | liftHeckePolynomial, gluedDoubleLiftChainFactor, aPlaceOrbit | 確 |

