# 宣言の単位の表（layout-split.tsv、5,663 行）の検証：第二回

> 文章はすべて Claude が作成した。人間は全部は理解していない。

版：grh-snapshot（印 snap-20261201-3、データ `study/data/grh-snapshot/`）。対象：`study/notes/layout-split.tsv`、説明 `layout-split.md`、`layout-plan.json`。読むだけの検証で、Lean のファイル・表・案の JSON は書き換えていない。書き手の言うことを前提にせず、依存のグラフ（`depgraph.Graph('grh-snapshot', drop_shared_proofs=True)`）と、宣言の docstring・主張・一部の証明を読んで判定した。

判定の記号：**○** 合っている／**△** 判断が分かれる（勧めを併記。今の案でも Lean として置ける）／**×** 別の行き先のほうが合う。

## 0. 結論

- **抜き取り 614 個**（下の内訳）のうち ○ 559（91%）、△ 52（8.5%）、× 3（0.5%）。× は 3 個とも `vectorOfLastEntry` の一族（§3.1）。
  - (a) Spanning/Appendix の境目：閉包の外で PoincareMap に寄せた 115 個の全部、PoincareMap（閉包の中）から無作為に 150、Spanning から無作為に 60。計 325。
  - (b) 行き先が変わった 144 行と、三つの定理のまとまりの間の辺を消すために下ろした宣言・直下の 3 ファイルの宣言（表の新しい行のうち Spanning/Appendix の外でまとまりが変わる 35 行）。計 179、全部。
  - (c) そのほか（Spanning/Appendix の外で、(b) に入らない 1,930 行）から無作為に 110。
- **道具の数（`--drop-shared-proofs`）は書き手の言うとおり**：順の違反 0、独立の違反 0、輪 0。`assume_removed` を空にすると独立の違反がちょうど 2 本（Spanning → UpperBound、`exists_le_finrank_iSup_range_normalizedPoincare` → `normalizedPoincare`（主張）・`range_normalizedPoincare`（証明））。`--drop-shared-proofs` なしでは順の違反 4 対・輪 2 で、全部 `_proof_N` を通る見かけの辺（§1 の説明どおり）。
- **前の確認（`layout-split-review.md`）の 10 宣言の直しは、全部入っている**（§5）。
- **115 個の寄せ**：○ 72、△ 40、× 3。△ の 40 個（有限素点の床の形式の評価の一続き 19、篩の系 `SieveSystem` の理論 21）は、どちらも「主項の本体」に近いが、実素点の側の同じ種類のもの（約 170 個）が、構造体 `BesselSystem` の欄 `hasLocalBounds` のせいで閉包に入って PoincareMap にあるので、今は並びとして許容できる（§3.1、§3.4）。
- **構造上の問題で直すべきもの 1 つ**：同じまとまり NumberTheory の中に、`Foundation/Fields/ChosenPlaces`（43）と新しい `NumberTheory/Fields/ChosenPlaces`（24）の二つができる。フォルダを NumberTheory に揃えると、同じパスがぶつかる。道具の注意（違うまとまりの間だけを見る）には出ない。合わせると輪ができる（`IsMainPair.isRamified` が CriticalPairs を使う。確かめた）ので、新しい方を改名するのがよい（§3.3）。
- **仮定した 2 本の辺**：今の証明の最後は `rw [range_normalizedPoincare]` の 1 か所で、その後の `calc` の行が `⨆ s ∈ t, RamifiedSourceForm.map (goodPoincare s)` の形。書き換えれば 2 本とも消え、Spanning から UpperBound への辺はほかに無い（§4）。
- **全体として：この表は依頼に使ってよい。**先に §6 の 2 点（`ChosenPlaces` の改名、`vectorOfLastEntry` の 3 個）を直し、§3.1 の △（有限素点の評価と篩の系）をどう扱うかを利用者に決めてもらうこと。

## 1. 方法

- 道具：`PYTHONHASHSEED=0 python3 -P -s study/tools/layout_check.py grh-snapshot study/notes/layout-plan.json --split study/notes/layout-split.tsv --drop-shared-proofs [--decls]`。ほかに、`assume_removed` を空にした案、`--drop-shared-proofs` なし、勧める直しを入れた表（作業用の写し）でも走らせた。
- 閉包：根 `Data.isNearIsometry_e₀_comp_scaledPoincare`、`Data.finrank_targetForm_ne_zero`、`Data.targetDim_pos`、`Data.poincare`。Spanning/Appendix の 3,589 個のうち閉包に入るのは 3,082 で、書き手の数と合う。
- 「置ける範囲」：使う宣言の行き先のうち最も上（下限）と、使われる宣言の行き先のうち最も下（上限）。表の割り振りで計算した。
- 無作為の抜き取り：`random.Random(202612012)`。名前に `ctorIdx`・`_apply`（末尾）・`.elim`・`splitter`・`ctorElim` を含むものは除いた母集団から `sample`。(a) PoincareMap の閉包の中 3,082 から 150、Spanning 376（ShortAndEnough から来た 4 個を除く）から 60。(c) Spanning/Appendix の外で、変わった 144 行に入らない 1,930 行から 110。
- 115 個は、閉包の外の宣言から「推移的な使い手」（閉包の外の宣言を通って届く、閉包の外でない最初の使い手）のまとまりを出して分類し、使い手が Spanning のものは全部ソースを読んだ。
- 抜き取りの台本は作業用の場所の一回限りのもの（残していない）。

## 2. 表の形式（機械的）

| 検査 | 結果 |
|---|---|
| 行の数・列 | 5,663 行、6 列、空の欄 0 |
| 同じ宣言の二重 | 0 |
| 印 snap-20261201-3 に無い名前 | 0 |
| 「今のファイル」とデータのモジュールの食い違い | 0 |
| 表に載せた今のファイルにあって、表に無い宣言 | **2**：`Data.n_apply`、`Data.n_apply_zero`（`Reduction/Data/AdmissibleData`。`@[simps]` で作られる補題で、親に寄っていない）。規則で Setting・今のファイルのままになるので害は無いが、「ファイルの宣言を全部載せた」（§4）とは合わない。`src/Main.lean` の 5 個はモジュール名が `Main`（New の外）で、New の `Main.lean` と名前が重なって見えるだけ |
| 宣言の無いファイル | `Spanning/RemainingTerms/Denominators.lean`、`Spanning/Multiplicities/EqualMultiplicities.lean`、`Spanning/Multiplicities/HeckeEigensystems.lean` は再輸出だけ（宣言 0）で、表に出てこない。Spanning/Appendix を空にするなら、この 3 つを消すか import を付け替えることを依頼に書く必要がある |
| 一つのファイルに二つのまとまり | 0 |
| 同じファイル名が二つのまとまりに | 道具の 6 つ（`Basic`、`Count`、`Cut`、`Depth`、`Setup`、`SteepParameters`）だけ。大文字小文字を無視しても同じ |
| **同じファイル名が同じまとまりに** | **1**：NumberTheory の `Foundation.Fields.ChosenPlaces` と `NumberTheory.Fields.ChosenPlaces`（§3.3）。道具は検査していない |
| ファイルとフォルダの名前のぶつかり（`X.lean` と `X/`） | 0 |
| 行き先が `PoincareMap/…`・`Spanning/…` なのに、まとまりが違う行／その逆 | 0 |
| 「種類」の列とデータの種類の食い違い | 19 行（例：`IsRegularFamily.toHasSmallRatios` が structure、`IsSplitLevel.v_natCast` が def、`Data.instNumberFieldE` が def など。データでは定理）。行き先には関係しない |

数の確かめ：PoincareMap 3,219 = 閉包 3,082 ＋ Appendix の残り 15 ＋ 寄せた 115 ＋ `Seesaw/PoincareMap` の 6 ＋ `targetDim_pos` 1（合う）。115 = SieveSystem の残り 21 ＋ `goodPoincare`・`poincareScale_pos` ＋ 92（合う）。Spanning 380（合う）。前の版の 1,758 行は全部残っていて、行き先が変わったのは 144 行（合う）。

### 見つからない辺の危険

依存のデータは、`rfl` で証明した補題を `simp`/`dsimp` で使ったとき、辺を持たないことがある（例：`Data.volume_targetLattice` は `LongForms` の `simp only` で使われているが、使い手が 0 と出る）。`:= rfl` の補題 150 個について、名前が本文に出るのに辺が無い所を探した：ファイルをまたぐもの 167、まとまりの順や独立に反するものは 2 で、2 つとも Mathlib の同名の補題（`smul_apply`、`add_apply`）による見かけ。この方法で見た範囲では、隠れた違反は無い。

## 3. PoincareMap と Spanning の境目、下のフォルダ

### 3.1 閉包の外で PoincareMap に寄せた 115 個（全数。表は §10.1）

推移的な使い手で分けると：使い手なし 44（`ctorIdx`、`elim`、`_apply`、使われない補題）、Spanning だけ 70、Spanning と UpperBound 1（`goodPoincare`）。閉包の外なので、PoincareMap の閉包の中の宣言が使うものは一つも無い（確かめた）。

| 組 | 数 | 判定 | 理由 |
|---|---:|:-:|---|
| 使い手なし（自動生成・未使用） | 41 | ○ | 定義の隣に残すのが自然 |
| 構造体の欄（`BesselSystem.bandLimit`・`hasLocalBounds`、`Filling.half_pow_le_inv_pow_six`・`rootDiscr_le_b`） | 4 | ○ | 構造体から離せない |
| `goodPoincare`、`poincareScale_pos` | 2 | ○ | A と B の共通の写像と、閉包の中の定義の直接の補題 |
| Climbing の `FrameVector`・`vectorFixer`・`fixer`・`IsOpenElement` と `mem_…` | 10 | ○ | 項の分類の言葉（固定群、開いた元）。定義と直接の補題 |
| Link の `weylElem` の補題 4、`termsOfLink`、SquareExpansion の 5、`secondMoment_nonneg`、`floorForm_zero_eq_integral`、`lastIsotropicDual_spec`、BesselVector の 2 | 15 | ○ | 定義の直接の補題・一般の小補題 |
| **有限素点の床の形式の評価**：FiniteDepth の 8（`formMajorantGaugeScale` 一族、`minorScalingUnit` 一族ほか）、FiniteShells の 10（`enorm_floorForm_le`、`lintegral_formMajorant_ne_top`、`commonDivisorOfStep` 一族ほか）、`finHeadWeight` | 19 | △ | 主項の篩を有限素点で作るための局所の評価で、「直接の補題」ではなく本体（`enorm_floorForm_le` は 80 行の評価）。ただし実素点の同じ種類の評価（`HasLocalBounds` の証明。RealPlace 129、Places 30 など New で約 170 個）は、構造体 `BesselSystem` が欄 `hasLocalBounds` を持つため閉包に入り、PoincareMap にある。有限素点の側だけを Spanning に上げると、実と有限の局所の評価が二つのまとまりに分かれる。今は寄せたままでよい |
| **篩の系の理論**：`SieveSystem.pi`、`…_sum_update`、`sum_nonneg`、`lowerSemicontinuousAt_sum` など | 21 | △ | 抽象の篩（積、和、非負、半連続）で、使うのは主項の大域の篩だけ。閉包に入るのは構造体 `SieveSystem`・`dampedPower`・`headWeight`・`headWeight_nonneg` の 4 個（`HasLocalBounds` の型）だけ。上と同じ理由で今は許容 |
| **`vectorOfLastEntry`、`continuous_vectorOfLastEntry`、`form_vectorOfLastEntry`** | 3 | × | 最後の成分の座標。使い手 23 か所がすべて Spanning（FiberMeasures 5、TopFloor 7、主項 11）。`hasLocalBounds` とも関係が無い。最後の成分の密度の言葉なので `Spanning/LocalDensities/FinitePlaces/FiberMeasures` へ |

**△ の 40 個についての勧め**：二つの道がある。(i) 今のまま（実と有限の局所の評価を PoincareMap にそろえる）。(ii) Lean の候補「`BesselSystem` の欄 `hasLocalBounds` を構造体から外し、主項の側の定理にする」を足し、それが入ったら実素点の約 170 個・有限素点の 19 個・篩の系の 25 個をまとめて Spanning へ。根から `hasLocalBounds` と `cutBesselLocalCorrelation_spec` を外して閉包を取り直すと、New の宣言が 169 個減ることを確かめた（RealPlace 129、Places 30、BesselFunctions 6、Abstract 4）。数学の中身は同じで、構造体の形が変わる（確かめていない）。第一段では (i) を勧める。

確かめたこと：表の写しで、FiniteDepth・FiniteShells の閉包の外 18 と `finHeadWeight` を `Spanning/LocalDensities/FinitePlaces/FloorFormBounds`、篩の系の 21 を `Spanning/Abstract/SieveSystemTheory`、`vectorOfLastEntry` の 3 を `Spanning/…/FiberMeasures`、`besselVector` の補題 4 を `PoincareMap/…/BesselVector` に置いても、順の違反 0、独立の違反 0、輪 0（PoincareMap 3,180、Spanning 419）。

### 3.2 逆向き：Spanning に残ったもので、中身は基礎のもの

Spanning の 380 個の名前を全部見て、Spanning の中の宣言を一つも使わないもの（PoincareMap 以下に置けるもの）を読んだ。中身はほとんど主項（軌道の和、篩、Kloosterman の和、Siegel の評価、周波数）・第二モーメントの評価・少ない平行移動の線形代数で、Spanning でよい。基礎に置くほうがよいものは小さな補題だけ：

| 宣言 | 今の案 | 勧め | 理由 |
|---|---|---|---|
| `Floors.PlaceData.besselVector_apply`、`continuous_besselVector`、`besselVector_mul_left`、`besselVector_mul_right` | Spanning/…/TopCorrelation | △ PoincareMap/…/FinitePlaces/BesselVector | `besselVector`（PoincareMap）の rfl・連続性・平行移動。定義と直接の補題が離れている |
| `Data.comap_scaledPoincare_eq_comap_goodPoincare` | Spanning/SecondMoment/SpanningTheorem | △ PoincareMap/NearIsometry | PoincareMap の二つの定義（`e₀ s P` と `goodPoincare s`）の比較 |
| `Data.finrank_principalForm_spaceW` | 同上 | ○（書き手どおり） | 定めた空間の主レベルの形式の次元（ワイルの次元公式）。下限は AutomorphicForm だが、唯一の使い手の上界と一緒でよい |
| `besselOrbitalIntegral_apply`、`Filling.selfDualChar_apply`、`continuous_charOnPlaces`、`ratToInf_weylElem` | Spanning の各所 | △（任意） | PoincareMap の定義の `_apply`・連続性。使い手が主項だけなので今のままでも読める |

### 3.3 同じまとまりの中で同じファイル名（直すべき）

NumberTheory に `Foundation/Fields/ChosenPlaces`（43：`ChosenPlace`、`chiM`、`chiMLocal` など）と `NumberTheory/Fields/ChosenPlaces`（24：前の `ChosenPlaceFacts` の (a)）の二つができる。`Foundation/Fields/*` を NumberTheory のフォルダに移すと同じパスになる。二つを一つにすると輪ができる（`Data.CriticalPair.IsMainPair.isRamified` が `Foundation/Fields/CriticalPairs` を使い、CriticalPairs が ChosenPlaces を使う。道具で確かめた）。**新しい方を改名する**（例：`NumberTheory/Fields/ChosenPlaceCounts`）。道具の注意は、違うまとまりの間でしか同名を見ていないので、同じまとまりの中も見るとよい。

### 3.4 下のフォルダ（`layout-split.md` §3）

自分で数えた：下のフォルダ（2 段目）の間の辺は 44 種類で、逆向き（Abstract < BesselFunctions < LocalDensities < Terms < PoincareSeries < RemainingTerms < MainTerm < SecondMoment < 直下、かつ PoincareMap の全部 < Spanning の全部）は **0**。3 段目（`Terms/Setting` など）の間の輪も 0。中の順は Terms/Setting < Cells < Cutoffs < Contributing、RemainingTerms では Lattices < Data < Links < Count < Schur < Sum < SquareExpansion、OpenCell は Schur だけが使う。

数学の段との対応：

| 段 | 下のフォルダ | 評価 |
|---|---|---|
| ベッセル関数 | `BesselFunctions`（＋`Periods` に離散系列の周期 9 ファイル） | ○ |
| 局所の評価 | `LocalDensities/Places`・`FinitePlaces`・`RealPlace`、Spanning の `LocalDensities/FinitePlaces`（最上階・最後の成分） | ○。ただし §3.1 の △ |
| 項 | `Terms/Setting`・`Cells`・`Cutoffs`・`Contributing` | ○。`Terms/Setting/Setup`（152）は充填のデータ `Filling` の定義そのもので、ポアンカレ級数（PoincareSeries → Terms の辺 1,064 のうち 1,022 が Setup）を含む全部の土台。「項」より「設定」に近い。PoincareSeries は Cutoffs・Cells・Contributing も少し使う（28 本）ので、Lean の順としては今の並びが要る |
| ポアンカレ級数 | `PoincareSeries`（`BesselPeriod` 6 を含む） | ○ |
| 残りの項 | `RemainingTerms` | ○。`OpenCell`（今の Bessel の 5 ファイル）は開いたセルの上のベッセル関数の評価で、残りの項だけが使う |
| ほぼ等長 | PoincareMap の `SecondMoment`（Moments 39、BadTypes 6）と直下の `NearIsometry`（16） | △ 名前。PoincareMap の `SecondMoment` はほぼ等長の証明の部品で、Spanning の `SecondMoment` と同じ名前になる。`NearIsometry` の出口のファイルには `bad_types_rare` と `goodIdempotentAbove` の一族（悪い型）が入っていて、出口と部品が混ざる。PoincareMap の `SecondMoment` を `NearIsometry`（フォルダ）にし、悪い型 5 個をその中の `BadTypes` に移すと読みやすい（任意） |
| 主項／第二モーメント／張ること | Spanning の `MainTerm`、`SecondMoment`、`Abstract`、`EnoughForms` | ○ |

ファイルの大きさ：PoincareMap と Spanning に 1 個だけのファイルは無い（最小は `Terms/Setting/AdelicMatrices` 4、`BesselPeriod` 6、`BadTypes` 6）。最大は `Terms/Setting/Setup` 152、`BesselFunctions/Basic` 115 で、今のファイルの大きさのまま。表が行き先に書くファイル全体では、1 個のファイルは `Exchange/FirstExchange`（前の確認で残すことにしたもの）だけ。2 個のファイル：`Determinant/Twist/TargetLatticeVolume`（唯一の使い手 `LongForms` に入れてもよい）、`Lattice/IntegralMatrixScaling`、`NumberTheory/Fields/PadicPlaces`。寄せ集めのファイルは見つからなかった。

## 4. Lean の書き換えを仮定した 2 本の辺

- 今の `exists_le_finrank_iSup_range_normalizedPoincare`（`Reduction/ShortAndEnough.lean` 444 行）の主張は `⨆ s ∈ t, (D.normalizedPoincare s).range`、証明の UpperBound への依存は最後の `rw [iSup_congr … D.range_normalizedPoincare s]` だけ。その後の `calc` の右辺が `⨆ s ∈ t, D.RamifiedSourceForm.map (D.goodPoincare s)`。主張をこの形にすれば、`normalizedPoincare`（主張）と `range_normalizedPoincare`（証明）の 2 本が消える。
- この宣言から UpperBound への辺は、この 2 本だけ（`--drop-shared-proofs` なしでも同じ）。Spanning のほかの宣言から UpperBound・GoodTwists・LowerBound への辺は 0。だから仮定の下で独立の違反は 0 になる。
- 書き換えの後：`range_normalizedPoincare` の使い手は `star_inequality`（Main → UpperBound。違反でない）に移る。`normalizedPoincare` の Spanning からの使用は無くなる。ほかに同じ仮定で消える辺・残る辺は無い。docstring（「s 𝔭 は `normalizedPoincare`」）も直す必要がある。
- `enough_forms` を二つに分けた後：`targetDim_pos` は PoincareMap/NearIsometry、t の存在は Spanning/EnoughForms、`enough_forms` は無くなり、`star_inequality` が二つを直接使う。それまでは MainInequality に置けば違反は出ない（確かめた。`enough_forms` は Main → PoincareMap・Spanning・UpperBound を使うだけ）。
- `layout-split.md` §5 の 5（定理 B を全部の源 `SourceForm` の上で述べる）：証明は確かに、まず全部の源で t を取り（`h_candidate_span`）、最後に分岐した源への制限の損を引いている。二段に分けられる。そうしても `centralRep` は PoincareMap（`sourceFormCoords`）が使うので AutomorphicForm に要り、分岐した源の置き場所は変わらない。

## 5. 前の確認の 10 宣言

| 宣言 | 前の勧め | 今の表 |
|---|---|---|
| `Parameters.latticeModule_cmCurve` | Setting/CMConstants | Setting/CMConstants ✓ |
| `Data.instHasLogUpperCastRealQ₂TowerExpHDivLogBOfNat` | Setting（Sizes） | Setting、`Foundation/Fields/Sizes` ✓ |
| `PadicPlace.ofIso`、`PadicPlace.ιₚ_ofIso` | NumberTheory | NumberTheory/Fields/PadicPlaces ✓ |
| `Data.untwistedModulus`、`Data.ideal_untwistedModulus_eq_span` | AutomorphicForm/Levels | ✓ |
| `Data.heckePolyOnForms_liftHeckeRoot_singleLift_eq_zero` | ThetaLift/GoodLifts | ✓ |
| `Data.mem_levelX` | AutomorphicForm/Levels | ✓ |
| `coe_algFormCentralRep_apply` | CentralAction（定義の隣） | 定義 `algFormCentralRep` ごと AutomorphicForm/RamifiedSourceForms ✓（隣にある） |
| `Data.localPrimeSumTotal_nonneg` | PrimeSums | NumberTheory、`UpperBound/Size/PrimeSums` ✓ |

前の確認の「細かい点」（ChosenPlaceFacts を三つに、1 個のファイル、IsSplitLevel の算術、EqualMultiplicities の改名）も入っている。ただし三つに分けた (a) の名前が §3.3 の問題を作った。

## 6. 行き先を変えるべき宣言

| 宣言 | 今の案 | 勧める行き先 | 理由 |
|---|---|---|---|
| `Floors.vectorOfLastEntry` | PoincareMap/…/FinitePlaces/StandardLevel | Spanning/LocalDensities/FinitePlaces/FiberMeasures | 最後の成分の座標。使い手は全部 Spanning（23） |
| `Floors.continuous_vectorOfLastEntry` | 同上 | 同上 | 上の直接の補題 |
| `Floors.form_vectorOfLastEntry` | 同上 | 同上 | 同上 |
| （ファイル名）`NumberTheory/Fields/ChosenPlaces`（24 宣言） | — | 改名（例 `ChosenPlaceCounts`） | `Foundation/Fields/ChosenPlaces` と同じパスになる（§3.3） |

△（利用者の判断。どれも今の案で Lean として置ける）：
- 有限素点の床の形式の評価 19、篩の系の理論 21（§3.1。`hasLocalBounds` を外す候補と一緒に決める）。
- `besselVector` の補題 4 を PoincareMap の BesselVector へ、`comap_scaledPoincare_eq_comap_goodPoincare` を PoincareMap/NearIsometry へ（§3.2）。
- 尺度の一族 5（`IsScalingAt`、`scalingGeneratorWithSpec`、`scalingGenerator`、`isScalingAt_scalingGenerator`、`valuation_scalingGenerator_pow_sub_one_lt_one_iff`）と `not_isChosen_of_N_mem`：AutomorphicForm/RamifiedSourceForms → NumberTheory（SplitLevel、ChosenPlaces）。境目の決まり「体・素点 → NumberTheory」に合う。分岐した源の一続きとして読むなら今のままでもよい。
- `Data.finrank_sourceForm_le_two_mul`（UpperBound/Divisibility/RamifiedSources）→ AutomorphicForm/RamifiedSourceForms（`le_finrank_ramifiedSourceForm` の隣）。
- PoincareMap の `SecondMoment` フォルダの名前と、`NearIsometry` の中の悪い型（§3.4）。
- 既存の規則によるもの（今回の範囲外）：`Data.chosenGL`、`Data.e₀` が YoungDiagram（`LabelsAndIndexTypes`）にある。

## 7. 書き手が迷った所（`layout-split.md` §6）への賛否

1. **閉包の外の 115 個を PoincareMap に**：おおむね賛成。72 個は定義・欄・直接の補題・未使用で、寄せて当然。`vectorOfLastEntry` の 3 個は反対（Spanning へ）。有限素点の評価 19 と篩の系 21 は「主項の本体」だが、実素点の対応物が構造体の欄のせいで PoincareMap にあるので、今は寄せたままでよい（§3.1）。閉包だけで切って Spanning/Appendix の 40 ファイルを割る案より、今の案がよい。
2. **`FillingLevel` を `Terms/Setting` に**：賛成。PoincareMap の側の 42 は有限素点の充填の局所データ（`IsFillingData`、`exists_isFillingData`、ハール測度、`charOnPlaces`）で、材料 1 が使う設定。PoincareMap に MainTerm のフォルダを作らないのは正しい。
3. **分岐した源の形式を AutomorphicForm へ**：賛成（決まり「保型形式の空間 → AutomorphicForm」）。ThetaLift に置く理由は無い。`algFormCentralRep`（形式への中心の作用）と `scalarFin_atPlace`（スカラー行列の成分）も AutomorphicForm で自然。尺度の一族を NumberTheory に分ける手もある（§6 の △）。
4. **短い形式を AutomorphicForm へ、ヤング図形の恒等式を YoungDiagram へ**：賛成。`sum_diagramWeight_eq_boxes` は列の数と箱の数の恒等式で、もともと YoungDiagram の中身。JetEstimates にあったほうが不自然だった。
5. **`goodPoincare` を PoincareMap の出口に**：賛成。
6. **`IsSplitLevel` の剰余の算術の境目**：賛成。剰余・還元・剰余体の GL までは素点の算術、`LiftLaw`・シュレーディンガー模型は持ち上げの道具。
7. **`cyclotomicPlaceOrder` を Setting に**：賛成。使うラベル `placeMulEquiv` が Setting（`Reduction/Data/FieldsAndPlaces`）にあり、その隣に近い。NumberTheory に置いても違反は出ない（下限は Setting）。
8. **`enough_forms` を MainInequality に**：賛成（暫定。書き換えの後は消える）。
9. **残る同じファイル名 6 つ**：PoincareMap の側を改名するのを勧める（PoincareMap はどのみち新しいフォルダに移るので、改名の手間が増えない）。加えて §3.3 の `ChosenPlaces`（同じまとまりの中）は必ず直す。
10. **前の決定 3 の上書き**：賛成（新しい決定のとおり）。
11. **名前 PoincareMap**：今の名前で通じる。ただし中の `SecondMoment` は「ほぼ等長」の部品なので、§3.4 のとおりフォルダ名を変えると、まとまりの名前の範囲（構成＋ほぼ等長＋dim 𝒯 > 0）と中身が揃う。

## 8. 直下の 3 ファイルと出口

- **Main（14）**：`MainInequality` に `star_inequality`・`enough_forms`、`OneSidedBound` に `Reduction/OneSidedBound` の 9 と `LFunction_ne_zero_of_primeRemainder_le`（Criterion）、`Main` に `zeros_on_line`・`zeta_zeros_on_line`。過不足なし。`OneSidedBound` の初等的な補題（`natFloor_rpow_le_two_mul_rpow`、`dvd_two_mul_succ_and_not_dvd_succ`、`primeRemainder_sub_primeRemainder_floor_le`）は NumberTheory にも置けるが、使い手が片側の評価だけで、利用者の決定（1 ファイル）どおりでよい。`eventually_exists_data_scales` は NumberTheory の `DataExistence` を使う包み。
- **UpperBound の出口**：`TheoremA` に A(a)・A(b) と補助 2、`NormalizedPoincare` に s𝔭 の 7。`star_inequality` が使う UpperBound の宣言は `indexLe_normalizedPoincare`、`span_short_integralRamified_eq_top`、`normalizedPoincare`、`integralRamified`（RamifiedSources。A(a) の主張の対象）で、出口と主張の対象だけ。`seesawConst` は `NormalizedPoincare` の中だけで使われる。過不足なし。
- **Spanning の出口**：`EnoughForms` の 4（t の存在、`bestGoodTranslateSubset`(+spec)、数値の補題 1）。過不足なし。
- **PoincareMap の出口**：`NearIsometry` の 16。出口として使われるのは `isNearIsometry_e₀_comp_scaledPoincare`、`finrank_targetForm_ne_zero`（下界の `GluingMaps` が使う）、`targetDim_pos`、`goodPoincare`、`scaledPoincare`・`poincareScale`・`levelRepresentation`・`hasAmplitudeBlocks_scaledPoincare`（Spanning の `SpanningTheorem` が使う）。`bad_types_rare` と `goodIdempotentAbove` の一族 5 は、どこからも外から使われない内部の段（§3.4 の △）。
- **定理 C の出口**：`integral_forms_long` は `Determinant/Twist/LongForms`（LowerBound）のまま。`star_inequality` が LowerBound から使うのはこれだけ。

## 9. 確かめていない範囲

- PoincareMap の閉包の中 3,082 個は、150 個を読んだだけ。閉包の中にあること自体は機械的に正しく、読んだのは下のフォルダの中身との合い方。
- Spanning は 380 個の名前を全部見て、60 個と、基礎に置けるもの約 20 個を読んだ。
- (c) の 1,930 行は 110 個だけ（前の確認で多くを見ている部分）。
- 判定は docstring・主張・一部の証明（`ShortAndEnough` の後半、`SieveSystem` の見出し、`BesselSystem` の欄、FiniteDepth・FiniteShells の評価の主張）を読んだもの。証明の全部は読んでいない。
- `hasLocalBounds` を構造体から外す候補は、閉包の数え直しだけで、Lean で書けるかは確かめていない。
- Lean として分けた後に通るか（`open … in`、`variable`、`section`、インスタンス、`@[simp]`、`private`、`_proof_N` の作り直し）、ビルドは確かめていない。
- 隠れた辺（rfl の補題を `simp` で使うもの）は名前の一致での探しで、取りこぼしがありうる。

## 10. 判定の表

略号：PM = PoincareMap、SP = Spanning。「置ける範囲」は §1 の下限..上限。

### 10.1 閉包の外で PoincareMap に寄せた 115 個（全数。○ 72、△ 40、× 3）

| # | 宣言 | 今のファイル | 案の行き先（PM/…） | 推移的な使い手 | 判定 | 理由・勧め |
|---:|---|---|---|---|:-:|---|
| 1 | `Floors.RealPlaceSizes.complexData_positions` | Archimedean.RealPlaceGauge | LocalDensities/RealPlace/RealPlaceGauge | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 2 | `Floors.RealPlaceSizes.complexData_topFloorMeasure` | Archimedean.RealPlaceGauge | LocalDensities/RealPlace/RealPlaceGauge | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 3 | `Floors.RealPlaceSizes.fixedKernelFrame` | Archimedean.RealPlaceGauge | LocalDensities/RealPlace/RealPlaceGauge | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 4 | `Floors.RealPlaceSizes.fixedKernelFrame_spec` | Archimedean.RealPlaceGauge | LocalDensities/RealPlace/RealPlaceGauge | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 5 | `Shape.besselGraphChart_symm_apply` | Bessel.Average | BesselFunctions/Average | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 6 | `BesselSystem.bandLimit` | Bessel.Basic | BesselFunctions/Basic | Spanning 4 | ○ | 構造体 BesselSystem の欄の射影。構造体と離せない |
| 7 | `BesselSystem.ctorIdx` | Bessel.Basic | BesselFunctions/Basic | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 8 | `BesselSystem.hasLocalBounds` | Bessel.Basic | BesselFunctions/Basic | Spanning 2 | ○ | 構造体 BesselSystem の欄の射影。構造体と離せない |
| 9 | `FullOrCut.ctorElim` | Bessel.Basic | BesselFunctions/Basic | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 10 | `FullOrCut.ctorElimType` | Bessel.Basic | BesselFunctions/Basic | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 11 | `FullOrCut.cut.elim` | Bessel.Basic | BesselFunctions/Basic | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 12 | `FullOrCut.full.elim` | Bessel.Basic | BesselFunctions/Basic | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 13 | `DiscreteSeries.UnitarySignFrame.ctorIdx` | Bessel.LargeFunction | BesselFunctions/LargeFunction | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 14 | `Filling.IsDiscreteSeriesBessel.exists_eq_besselAverage` | Bessel.LargeFunction | BesselFunctions/LargeFunction | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 15 | `RealPlace.convolutionWeight_nil` | Bessel.SobolevBound | RemainingTerms/OpenCell/SobolevBound | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 16 | `Floors.IntegralPlace.IsLargeLatticeData.massRatio_ne_zero_and_ne_top` | Frames.BesselVector | LocalDensities/FinitePlaces/BesselVector | Spanning 2 | ○ | 定義の直接の補題（spec・正値性・値の式） |
| 17 | `Floors.IntegralPlace.inv_modulus_eq_sqrt_genIndex_sq` | Frames.BesselVector | LocalDensities/FinitePlaces/BesselVector | Spanning 3 | ○ | 定義の直接の補題（spec・正値性・値の式） |
| 18 | `Floors.Gauge.ctorIdx` | Frames.Correlations | LocalDensities/Places/Correlations | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 19 | `Floors.PlaceData.IsPairingKernel.partialCorrelation_eq_integral_succ` | Frames.Correlations | LocalDensities/Places/Correlations | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 20 | `Floors.PlaceData.IsActive.inner_ne_zero` | Frames.Densities | LocalDensities/Places/Densities | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 21 | `Floors.PlaceData.IsActive.isNear_left` | Frames.Densities | LocalDensities/Places/Densities | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 22 | `Floors.PlaceData.IsActive.isNear_right` | Frames.Densities | LocalDensities/Places/Densities | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 23 | `Floors.PlaceData.floorForm_zero_eq_integral` | Frames.Densities | LocalDensities/Places/Densities | Spanning 2 | ○ | 定義の直接の補題（spec・正値性・値の式） |
| 24 | `Floors.IntegralPlace.IsLargeLatticeData.formMajorantGaugeScale` | Frames.FiniteDepth | LocalDensities/FinitePlaces/FiniteDepth | Spanning 2 | △ | 有限素点の床の形式の評価（主項の篩の局所の評価＝本体）。実素点の対応物が BesselSystem の欄 hasLocalBounds のせいで閉包に入っているので、今は並びとして許容。欄を外す候補が入れば Spanning/LocalDensities/FinitePlaces へ（道具で順・独立・輪 0 を確認） |
| 25 | `Floors.IntegralPlace.IsLargeLatticeData.formMajorantGaugeScale_mem` | Frames.FiniteDepth | LocalDensities/FinitePlaces/FiniteDepth | Spanning 2 | △ | 有限素点の床の形式の評価（主項の篩の局所の評価＝本体）。実素点の対応物が BesselSystem の欄 hasLocalBounds のせいで閉包に入っているので、今は並びとして許容。欄を外す候補が入れば Spanning/LocalDensities/FinitePlaces へ（道具で順・独立・輪 0 を確認） |
| 26 | `Floors.IntegralPlace.IsLargeLatticeData.formMajorantGaugeScale_spec` | Frames.FiniteDepth | LocalDensities/FinitePlaces/FiniteDepth | Spanning 2 | △ | 有限素点の床の形式の評価（主項の篩の局所の評価＝本体）。実素点の対応物が BesselSystem の欄 hasLocalBounds のせいで閉包に入っているので、今は並びとして許容。欄を外す候補が入れば Spanning/LocalDensities/FinitePlaces へ（道具で順・独立・輪 0 を確認） |
| 27 | `Floors.IntegralPlace.IsLargeLatticeData.formMajorantGaugeScale_star` | Frames.FiniteDepth | LocalDensities/FinitePlaces/FiniteDepth | Spanning 2 | △ | 有限素点の床の形式の評価（主項の篩の局所の評価＝本体）。実素点の対応物が BesselSystem の欄 hasLocalBounds のせいで閉包に入っているので、今は並びとして許容。欄を外す候補が入れば Spanning/LocalDensities/FinitePlaces へ（道具で順・独立・輪 0 を確認） |
| 28 | `Floors.IntegralPlace.IsLargeLatticeData.minorScalingUnit` | Frames.FiniteDepth | LocalDensities/FinitePlaces/FiniteDepth | Spanning 2 | △ | 有限素点の床の形式の評価（主項の篩の局所の評価＝本体）。実素点の対応物が BesselSystem の欄 hasLocalBounds のせいで閉包に入っているので、今は並びとして許容。欄を外す候補が入れば Spanning/LocalDensities/FinitePlaces へ（道具で順・独立・輪 0 を確認） |
| 29 | `Floors.IntegralPlace.IsLargeLatticeData.minorScalingUnit_spec` | Frames.FiniteDepth | LocalDensities/FinitePlaces/FiniteDepth | Spanning 2 | △ | 有限素点の床の形式の評価（主項の篩の局所の評価＝本体）。実素点の対応物が BesselSystem の欄 hasLocalBounds のせいで閉包に入っているので、今は並びとして許容。欄を外す候補が入れば Spanning/LocalDensities/FinitePlaces へ（道具で順・独立・輪 0 を確認） |
| 30 | `Floors.IntegralPlace.IsLargeLatticeData.prod_mem_of_formMajorant_ne_zero` | Frames.FiniteDepth | LocalDensities/FinitePlaces/FiniteDepth | Spanning 2 | △ | 有限素点の床の形式の評価（主項の篩の局所の評価＝本体）。実素点の対応物が BesselSystem の欄 hasLocalBounds のせいで閉包に入っているので、今は並びとして許容。欄を外す候補が入れば Spanning/LocalDensities/FinitePlaces へ（道具で順・独立・輪 0 を確認） |
| 31 | `Floors.IntegralPlace.IsLargeLatticeData.two_div_modulus_pow_le_mul_sqrt_genIndex_pow` | Frames.FiniteDepth | LocalDensities/FinitePlaces/FiniteDepth | Spanning 2 | △ | 有限素点の床の形式の評価（主項の篩の局所の評価＝本体）。実素点の対応物が BesselSystem の欄 hasLocalBounds のせいで閉包に入っているので、今は並びとして許容。欄を外す候補が入れば Spanning/LocalDensities/FinitePlaces へ（道具で順・独立・輪 0 を確認） |
| 32 | `Floors.IntegralPlace.IsLargeLatticeData.commonDivisorOfStep` | Frames.FiniteShells | LocalDensities/FinitePlaces/FiniteShells | Spanning 1 | △ | 有限素点の床の形式の評価（主項の篩の局所の評価＝本体）。実素点の対応物が BesselSystem の欄 hasLocalBounds のせいで閉包に入っているので、今は並びとして許容。欄を外す候補が入れば Spanning/LocalDensities/FinitePlaces へ（道具で順・独立・輪 0 を確認） |
| 33 | `Floors.IntegralPlace.IsLargeLatticeData.commonDivisorOfStep_spec` | Frames.FiniteShells | LocalDensities/FinitePlaces/FiniteShells | Spanning 1 | △ | 有限素点の床の形式の評価（主項の篩の局所の評価＝本体）。実素点の対応物が BesselSystem の欄 hasLocalBounds のせいで閉包に入っているので、今は並びとして許容。欄を外す候補が入れば Spanning/LocalDensities/FinitePlaces へ（道具で順・独立・輪 0 を確認） |
| 34 | `Floors.IntegralPlace.IsLargeLatticeData.enorm_floorForm_le` | Frames.FiniteShells | LocalDensities/FinitePlaces/FiniteShells | Spanning 1 | △ | 有限素点の床の形式の評価（主項の篩の局所の評価＝本体）。実素点の対応物が BesselSystem の欄 hasLocalBounds のせいで閉包に入っているので、今は並びとして許容。欄を外す候補が入れば Spanning/LocalDensities/FinitePlaces へ（道具で順・独立・輪 0 を確認） |
| 35 | `Floors.IntegralPlace.IsLargeLatticeData.exists_unit_common_divisor` | Frames.FiniteShells | LocalDensities/FinitePlaces/FiniteShells | Spanning 1 | △ | 有限素点の床の形式の評価（主項の篩の局所の評価＝本体）。実素点の対応物が BesselSystem の欄 hasLocalBounds のせいで閉包に入っているので、今は並びとして許容。欄を外す候補が入れば Spanning/LocalDensities/FinitePlaces へ（道具で順・独立・輪 0 を確認） |
| 36 | `Floors.IntegralPlace.IsLargeLatticeData.exists_unit_formIntegrandL1Norm_sq_le` | Frames.FiniteShells | LocalDensities/FinitePlaces/FiniteShells | Spanning 1 | △ | 有限素点の床の形式の評価（主項の篩の局所の評価＝本体）。実素点の対応物が BesselSystem の欄 hasLocalBounds のせいで閉包に入っているので、今は並びとして許容。欄を外す候補が入れば Spanning/LocalDensities/FinitePlaces へ（道具で順・独立・輪 0 を確認） |
| 37 | `Floors.IntegralPlace.IsLargeLatticeData.lintegral_formMajorant_ne_top` | Frames.FiniteShells | LocalDensities/FinitePlaces/FiniteShells | Spanning 1 | △ | 有限素点の床の形式の評価（主項の篩の局所の評価＝本体）。実素点の対応物が BesselSystem の欄 hasLocalBounds のせいで閉包に入っているので、今は並びとして許容。欄を外す候補が入れば Spanning/LocalDensities/FinitePlaces へ（道具で順・独立・輪 0 を確認） |
| 38 | `Floors.IntegralPlace.IsLargeLatticeData.min_sqrt_genIndex_pow_le` | Frames.FiniteShells | LocalDensities/FinitePlaces/FiniteShells | Spanning 1 | △ | 有限素点の床の形式の評価（主項の篩の局所の評価＝本体）。実素点の対応物が BesselSystem の欄 hasLocalBounds のせいで閉包に入っているので、今は並びとして許容。欄を外す候補が入れば Spanning/LocalDensities/FinitePlaces へ（道具で順・独立・輪 0 を確認） |
| 39 | `Floors.IntegralPlace.IsLargeLatticeData.modulus_le_inv_denomIndex` | Frames.FiniteShells | LocalDensities/FinitePlaces/FiniteShells | Spanning 1 | △ | 有限素点の床の形式の評価（主項の篩の局所の評価＝本体）。実素点の対応物が BesselSystem の欄 hasLocalBounds のせいで閉包に入っているので、今は並びとして許容。欄を外す候補が入れば Spanning/LocalDensities/FinitePlaces へ（道具で順・独立・輪 0 を確認） |
| 40 | `Floors.IntegralPlace.IsLargeLatticeData.modulus_le_volume_nonunits` | Frames.FiniteShells | LocalDensities/FinitePlaces/FiniteShells | Spanning 1 | △ | 有限素点の床の形式の評価（主項の篩の局所の評価＝本体）。実素点の対応物が BesselSystem の欄 hasLocalBounds のせいで閉包に入っているので、今は並びとして許容。欄を外す候補が入れば Spanning/LocalDensities/FinitePlaces へ（道具で順・独立・輪 0 を確認） |
| 41 | `_private.New.Spanning.Frames.FiniteShells.0.Option.elim.match_1.splitter` | Frames.FiniteShells | LocalDensities/FinitePlaces/FiniteShells | なし | △ | 有限素点の床の形式の評価（主項の篩の局所の評価＝本体）。実素点の対応物が BesselSystem の欄 hasLocalBounds のせいで閉包に入っているので、今は並びとして許容。欄を外す候補が入れば Spanning/LocalDensities/FinitePlaces へ（道具で順・独立・輪 0 を確認） |
| 42 | `Floors.Size.IsBalanced.dual_spec` | Frames.Lengths | LocalDensities/Places/Lengths | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 43 | `Floors.Size.ctorIdx` | Frames.Lengths | LocalDensities/Places/Lengths | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 44 | `Floors.PlaceData.ctorIdx` | Frames.Levels | LocalDensities/Places/PlaceData | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 45 | `Floors.IntegralPlace.IsLatticeData.lastIsotropicDual_spec` | Frames.StandardLevel | LocalDensities/FinitePlaces/StandardLevel | Spanning 1 | ○ | 定義の直接の補題（spec・正値性・値の式） |
| 46 | `Floors.IntegralPlace.exists_isIntMatrix_hyperbolicBasis` | Frames.StandardLevel | LocalDensities/FinitePlaces/StandardLevel | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 47 | `Floors.IntegralPlace.exists_isLatticeData` | Frames.StandardLevel | LocalDensities/FinitePlaces/StandardLevel | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 48 | `Floors.continuous_vectorOfLastEntry` | Frames.StandardLevel | LocalDensities/FinitePlaces/StandardLevel | Spanning 5 | × | 最後の成分の座標（最後の成分の密度の言葉）。使い手 23 か所すべて Spanning（FiberMeasures・TopFloor・主項）。Spanning/LocalDensities/FinitePlaces/FiberMeasures へ（確認済み） |
| 49 | `Floors.form_vectorOfLastEntry` | Frames.StandardLevel | LocalDensities/FinitePlaces/StandardLevel | Spanning 2 | × | 最後の成分の座標（最後の成分の密度の言葉）。使い手 23 か所すべて Spanning（FiberMeasures・TopFloor・主項）。Spanning/LocalDensities/FinitePlaces/FiberMeasures へ（確認済み） |
| 50 | `Floors.vectorOfLastEntry` | Frames.StandardLevel | LocalDensities/FinitePlaces/StandardLevel | Spanning 21 | × | 最後の成分の座標（最後の成分の密度の言葉）。使い手 23 か所すべて Spanning（FiberMeasures・TopFloor・主項）。Spanning/LocalDensities/FinitePlaces/FiberMeasures へ（確認済み） |
| 51 | `SieveSystem.continuous` | MainTerm.SieveSystem | Abstract/SieveSystem | Spanning 2 | △ | 篩の系の抽象論（積・和・非負・半連続）。使うのは主項だけ。閉包に入るのは構造体 SieveSystem・dampedPower・headWeight(_nonneg) の 4 個だけ（BesselSystem の欄の型）。分けるなら Spanning/Abstract へ（確認済み） |
| 52 | `SieveSystem.integrable_and_integral_sum_update` | MainTerm.SieveSystem | Abstract/SieveSystem | なし | △ | 篩の系の抽象論（積・和・非負・半連続）。使うのは主項だけ。閉包に入るのは構造体 SieveSystem・dampedPower・headWeight(_nonneg) の 4 個だけ（BesselSystem の欄の型）。分けるなら Spanning/Abstract へ（確認済み） |
| 53 | `SieveSystem.integrable_and_integral_update` | MainTerm.SieveSystem | Abstract/SieveSystem | Spanning 4 | △ | 篩の系の抽象論（積・和・非負・半連続）。使うのは主項だけ。閉包に入るのは構造体 SieveSystem・dampedPower・headWeight(_nonneg) の 4 個だけ（BesselSystem の欄の型）。分けるなら Spanning/Abstract へ（確認済み） |
| 54 | `SieveSystem.integrable_mul_update` | MainTerm.SieveSystem | Abstract/SieveSystem | Spanning 4 | △ | 篩の系の抽象論（積・和・非負・半連続）。使うのは主項だけ。閉包に入るのは構造体 SieveSystem・dampedPower・headWeight(_nonneg) の 4 個だけ（BesselSystem の欄の型）。分けるなら Spanning/Abstract へ（確認済み） |
| 55 | `SieveSystem.integrable_sum_update` | MainTerm.SieveSystem | Abstract/SieveSystem | Spanning 2 | △ | 篩の系の抽象論（積・和・非負・半連続）。使うのは主項だけ。閉包に入るのは構造体 SieveSystem・dampedPower・headWeight(_nonneg) の 4 個だけ（BesselSystem の欄の型）。分けるなら Spanning/Abstract へ（確認済み） |
| 56 | `SieveSystem.integrable_update` | MainTerm.SieveSystem | Abstract/SieveSystem | Spanning 3 | △ | 篩の系の抽象論（積・和・非負・半連続）。使うのは主項だけ。閉包に入るのは構造体 SieveSystem・dampedPower・headWeight(_nonneg) の 4 個だけ（BesselSystem の欄の型）。分けるなら Spanning/Abstract へ（確認済み） |
| 57 | `SieveSystem.integral_sum_update` | MainTerm.SieveSystem | Abstract/SieveSystem | Spanning 3 | △ | 篩の系の抽象論（積・和・非負・半連続）。使うのは主項だけ。閉包に入るのは構造体 SieveSystem・dampedPower・headWeight(_nonneg) の 4 個だけ（BesselSystem の欄の型）。分けるなら Spanning/Abstract へ（確認済み） |
| 58 | `SieveSystem.integral_update` | MainTerm.SieveSystem | Abstract/SieveSystem | Spanning 4 | △ | 篩の系の抽象論（積・和・非負・半連続）。使うのは主項だけ。閉包に入るのは構造体 SieveSystem・dampedPower・headWeight(_nonneg) の 4 個だけ（BesselSystem の欄の型）。分けるなら Spanning/Abstract へ（確認済み） |
| 59 | `SieveSystem.lowerSemicontinuousAt_sum` | MainTerm.SieveSystem | Abstract/SieveSystem | Spanning 1 | △ | 篩の系の抽象論（積・和・非負・半連続）。使うのは主項だけ。閉包に入るのは構造体 SieveSystem・dampedPower・headWeight(_nonneg) の 4 個だけ（BesselSystem の欄の型）。分けるなら Spanning/Abstract へ（確認済み） |
| 60 | `SieveSystem.norm_bot_le` | MainTerm.SieveSystem | Abstract/SieveSystem | Spanning 2 | △ | 篩の系の抽象論（積・和・非負・半連続）。使うのは主項だけ。閉包に入るのは構造体 SieveSystem・dampedPower・headWeight(_nonneg) の 4 個だけ（BesselSystem の欄の型）。分けるなら Spanning/Abstract へ（確認済み） |
| 61 | `SieveSystem.norm_integral_mul_sum_update_le` | MainTerm.SieveSystem | Abstract/SieveSystem | Spanning 1 | △ | 篩の系の抽象論（積・和・非負・半連続）。使うのは主項だけ。閉包に入るのは構造体 SieveSystem・dampedPower・headWeight(_nonneg) の 4 個だけ（BesselSystem の欄の型）。分けるなら Spanning/Abstract へ（確認済み） |
| 62 | `SieveSystem.norm_integral_mul_update_le` | MainTerm.SieveSystem | Abstract/SieveSystem | Spanning 2 | △ | 篩の系の抽象論（積・和・非負・半連続）。使うのは主項だけ。閉包に入るのは構造体 SieveSystem・dampedPower・headWeight(_nonneg) の 4 個だけ（BesselSystem の欄の型）。分けるなら Spanning/Abstract へ（確認済み） |
| 63 | `SieveSystem.norm_le_of_isUnit_sub` | MainTerm.SieveSystem | Abstract/SieveSystem | Spanning 2 | △ | 篩の系の抽象論（積・和・非負・半連続）。使うのは主項だけ。閉包に入るのは構造体 SieveSystem・dampedPower・headWeight(_nonneg) の 4 個だけ（BesselSystem の欄の型）。分けるなら Spanning/Abstract へ（確認済み） |
| 64 | `SieveSystem.pi` | MainTerm.SieveSystem | Abstract/SieveSystem | Spanning 1 | △ | 篩の系の抽象論（積・和・非負・半連続）。使うのは主項だけ。閉包に入るのは構造体 SieveSystem・dampedPower・headWeight(_nonneg) の 4 個だけ（BesselSystem の欄の型）。分けるなら Spanning/Abstract へ（確認済み） |
| 65 | `SieveSystem.posSemidef` | MainTerm.SieveSystem | Abstract/SieveSystem | Spanning 3 | △ | 篩の系の抽象論（積・和・非負・半連続）。使うのは主項だけ。閉包に入るのは構造体 SieveSystem・dampedPower・headWeight(_nonneg) の 4 個だけ（BesselSystem の欄の型）。分けるなら Spanning/Abstract へ（確認済み） |
| 66 | `SieveSystem.psi_zero` | MainTerm.SieveSystem | Abstract/SieveSystem | Spanning 4 | △ | 篩の系の抽象論（積・和・非負・半連続）。使うのは主項だけ。閉包に入るのは構造体 SieveSystem・dampedPower・headWeight(_nonneg) の 4 個だけ（BesselSystem の欄の型）。分けるなら Spanning/Abstract へ（確認済み） |
| 67 | `SieveSystem.sum_nonneg` | MainTerm.SieveSystem | Abstract/SieveSystem | Spanning 2 | △ | 篩の系の抽象論（積・和・非負・半連続）。使うのは主項だけ。閉包に入るのは構造体 SieveSystem・dampedPower・headWeight(_nonneg) の 4 個だけ（BesselSystem の欄の型）。分けるなら Spanning/Abstract へ（確認済み） |
| 68 | `SieveSystem.sum_nonneg_and_lowerSemicontinuousAt` | MainTerm.SieveSystem | Abstract/SieveSystem | なし | △ | 篩の系の抽象論（積・和・非負・半連続）。使うのは主項だけ。閉包に入るのは構造体 SieveSystem・dampedPower・headWeight(_nonneg) の 4 個だけ（BesselSystem の欄の型）。分けるなら Spanning/Abstract へ（確認済み） |
| 69 | `headAt` | MainTerm.SieveSystem | Abstract/SieveSystem | Spanning 1 | △ | 篩の系の抽象論（積・和・非負・半連続）。使うのは主項だけ。閉包に入るのは構造体 SieveSystem・dampedPower・headWeight(_nonneg) の 4 個だけ（BesselSystem の欄の型）。分けるなら Spanning/Abstract へ（確認済み） |
| 70 | `norm_prod_mul_le_prod_mul` | MainTerm.SieveSystem | Abstract/SieveSystem | Spanning 1 | △ | 篩の系の抽象論（積・和・非負・半連続）。使うのは主項だけ。閉包に入るのは構造体 SieveSystem・dampedPower・headWeight(_nonneg) の 4 個だけ（BesselSystem の欄の型）。分けるなら Spanning/Abstract へ（確認済み） |
| 71 | `posSemidef_prod_mul` | MainTerm.SieveSystem | Abstract/SieveSystem | Spanning 1 | △ | 篩の系の抽象論（積・和・非負・半連続）。使うのは主項だけ。閉包に入るのは構造体 SieveSystem・dampedPower・headWeight(_nonneg) の 4 個だけ（BesselSystem の欄の型）。分けるなら Spanning/Abstract へ（確認済み） |
| 72 | `Filling.conjColumnsAtInfinity_apply` | RemainingTerms.ColumnLattice | RemainingTerms/Count/ColumnLattice | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 73 | `Filling.LinkSplitting.ctorIdx` | RemainingTerms.Cut | RemainingTerms/Links/Cut | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 74 | `Filling.exists_colLattice_eq_of_submoduleIndex_ne_zero` | RemainingTerms.Discriminants | RemainingTerms/Lattices/Discriminants | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 75 | `Filling.IsKernelExtension.finrank_eq` | RemainingTerms.SiegelLemma | RemainingTerms/Lattices/SiegelLemma | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 76 | `Filling.secondMoment_nonneg` | RemainingTerms.Size | RemainingTerms/Schur/Size | Spanning 2 | ○ | 定義の直接の補題（spec・正値性・値の式） |
| 77 | `Filling.InScalarCoset.not_isOpenElement` | RemainingTerms.SquareExpansion | RemainingTerms/SquareExpansion | Spanning 1 | ○ | 一般の小補題、または InScalarCoset・frameGram の直接の補題 |
| 78 | `Filling.inScalarCoset_one` | RemainingTerms.SquareExpansion | RemainingTerms/SquareExpansion | Spanning 2 | ○ | 一般の小補題、または InScalarCoset・frameGram の直接の補題 |
| 79 | `le_apply_one_of_inner_eq` | RemainingTerms.SquareExpansion | RemainingTerms/SquareExpansion | Spanning 1 | ○ | 一般の小補題、または InScalarCoset・frameGram の直接の補題 |
| 80 | `leadingMinor_frameGram_eq_zero` | RemainingTerms.SquareExpansion | RemainingTerms/SquareExpansion | Spanning 1 | ○ | 一般の小補題、または InScalarCoset・frameGram の直接の補題 |
| 81 | `sum_subgroup_filter` | RemainingTerms.SquareExpansion | RemainingTerms/SquareExpansion | Spanning 1 | ○ | 一般の小補題、または InScalarCoset・frameGram の直接の補題 |
| 82 | `Data.goodPoincare` | SecondMoment.SpanningTheorem | NearIsometry | Spanning 5、UpperBound 2 | ○ | A の s𝔭 と B が共に使う写像の定義。PM の出口でよい |
| 83 | `Data.poincareScale_pos` | SecondMoment.SpanningTheorem | NearIsometry | Spanning 1 | ○ | poincareScale（閉包）の直接の補題 |
| 84 | `Filling.Fits.besselRealToPi_apply_snd` | Unfolding.BesselFormula | PoincareSeries/BesselFormula | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 85 | `besselU_dense` | Unfolding.BesselLevelStructure | Terms/Setting/BesselLevelStructure | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 86 | `denseRange_skewPart_algebraMap` | Unfolding.BesselLevelStructure | Terms/Setting/BesselLevelStructure | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 87 | `finHeadWeight` | Unfolding.BesselLevelStructure | LocalDensities/FinitePlaces/FiniteDepth | Spanning 7 | △ | 有限素点の床の形式の評価（主項の篩の局所の評価＝本体）。実素点の対応物が BesselSystem の欄 hasLocalBounds のせいで閉包に入っているので、今は並びとして許容。欄を外す候補が入れば Spanning/LocalDensities/FinitePlaces へ（道具で順・独立・輪 0 を確認） |
| 88 | `Filling.FrameVector` | Unfolding.Climbing | Terms/Contributing/Climbing | Spanning 15 | ○ | 項の分類の言葉（固定群・開いた元）の定義と直接の補題。Terms/Contributing の語彙 |
| 89 | `Filling.IsOpenElement` | Unfolding.Climbing | Terms/Contributing/Climbing | Spanning 5 | ○ | 項の分類の言葉（固定群・開いた元）の定義と直接の補題。Terms/Contributing の語彙 |
| 90 | `Filling.fixer` | Unfolding.Climbing | Terms/Contributing/Climbing | Spanning 10 | ○ | 項の分類の言葉（固定群・開いた元）の定義と直接の補題。Terms/Contributing の語彙 |
| 91 | `Filling.meetsAt_of_mem_vectorFixer` | Unfolding.Climbing | Terms/Contributing/Climbing | Spanning 1 | ○ | 項の分類の言葉（固定群・開いた元）の定義と直接の補題。Terms/Contributing の語彙 |
| 92 | `Filling.mem_fixer` | Unfolding.Climbing | Terms/Contributing/Climbing | Spanning 3 | ○ | 項の分類の言葉（固定群・開いた元）の定義と直接の補題。Terms/Contributing の語彙 |
| 93 | `Filling.mem_fixer_insert` | Unfolding.Climbing | Terms/Contributing/Climbing | Spanning 1 | ○ | 項の分類の言葉（固定群・開いた元）の定義と直接の補題。Terms/Contributing の語彙 |
| 94 | `Filling.mem_vectorFixer` | Unfolding.Climbing | Terms/Contributing/Climbing | Spanning 1 | ○ | 項の分類の言葉（固定群・開いた元）の定義と直接の補題。Terms/Contributing の語彙 |
| 95 | `Filling.mem_vectorFixer_false` | Unfolding.Climbing | Terms/Contributing/Climbing | Spanning 1 | ○ | 項の分類の言葉（固定群・開いた元）の定義と直接の補題。Terms/Contributing の語彙 |
| 96 | `Filling.mem_vectorFixer_true` | Unfolding.Climbing | Terms/Contributing/Climbing | Spanning 1 | ○ | 項の分類の言葉（固定群・開いた元）の定義と直接の補題。Terms/Contributing の語彙 |
| 97 | `Filling.vectorFixer` | Unfolding.Climbing | Terms/Contributing/Climbing | Spanning 14 | ○ | 項の分類の言葉（固定群・開いた元）の定義と直接の補題。Terms/Contributing の語彙 |
| 98 | `_private.New.Spanning.Unfolding.Climbing.0.New.Filling.mk_subgroup_mul_coset` | Unfolding.Climbing | Terms/Contributing/Climbing | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 99 | `Filling.coe_classUnipotentToInf_apply` | Unfolding.CutoffIntegral | Terms/Cutoffs/CutoffIntegral | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 100 | `Data.card_mul_prod_frameMass_le` | Unfolding.FillingAdmissible | PoincareSeries/FillingAdmissible | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 101 | `Filling.frameDisc_weylElem_mul` | Unfolding.Link | Terms/Cells/Link | Spanning 2 | ○ | link の定義の直接の補題 |
| 102 | `Filling.link_weylElem_mul_eq_iff` | Unfolding.Link | Terms/Cells/Link | Spanning 2 | ○ | link の定義の直接の補題 |
| 103 | `Filling.mem_link_weylElem_mul_iff` | Unfolding.Link | Terms/Cells/Link | Spanning 2 | ○ | link の定義の直接の補題 |
| 104 | `mem_link` | Unfolding.Link | Terms/Cells/Link | Spanning 2 | ○ | link の定義の直接の補題 |
| 105 | `Filling.exists_eichler_classUnipotent` | Unfolding.ReducedPoints | Terms/Cutoffs/ReducedPoints | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 106 | `Filling.Fits.sourceFormCoords_apply` | Unfolding.SeriesPeriod | PoincareSeries/SeriesPeriod | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 107 | `Filling.IsBoxPartitionOfUnity.le_one` | Unfolding.Setup | Terms/Setting/Setup | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 108 | `Filling.coe_ratToFin` | Unfolding.Setup | Terms/Setting/Setup | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 109 | `Filling.ctorIdx` | Unfolding.Setup | Terms/Setting/Setup | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 110 | `Filling.half_pow_le_inv_pow_six` | Unfolding.Setup | Terms/Setting/Setup | Spanning 2 | ○ | 構造体 Filling の欄。離せない |
| 111 | `Filling.rootDiscr_le_b` | Unfolding.Setup | Terms/Setting/Setup | Spanning 1 | ○ | 構造体 Filling の欄。離せない |
| 112 | `Filling.termsOfLink` | Unfolding.Setup | Terms/Setting/Setup | Spanning 3 | ○ | 項の集合の定義（Setup の言葉） |
| 113 | `Filling.nonpositiveFrameCoordinates` | Unfolding.Terms | Terms/Cells/Terms | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 114 | `Filling.nonpositiveFrameCoordinates_spec` | Unfolding.Terms | Terms/Cells/Terms | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |
| 115 | `Filling.norm_sq_middle_part_eq` | Unfolding.Terms | Terms/Cells/Terms | なし | ○ | 使い手なし（自動生成・未使用の補題）。定義の隣に残してよい |

### 10.2 行き先が変わった 144 行と、辺を消すために下ろした宣言・直下の 3 ファイル（179、全数。○ 173、△ 6）

| # | 宣言 | 今のファイル | 案（まとまり：ファイル） | 直接の使い手（まとまり） | 判定 | 注 |
|---:|---|---|---|---|:-:|---|
| 1 | `IsShort` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.ShortForms | {'UpperBound': 5, 'AutomorphicForm': 2, 'LowerBound': 2} | ○ |  |
| 2 | `norm_weylEval_le_one_of_integral` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.ShortForms | {'AutomorphicForm': 1} | ○ |  |
| 3 | `weylRep_mul_weylRep_zero` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.ShortForms | {'AutomorphicForm': 1} | ○ |  |
| 4 | `norm_weylRep_mulVec_det_smul_weylEval_le_one` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.ShortForms | {'AutomorphicForm': 1} | ○ |  |
| 5 | `weylNormSq_det_smul_weylRep_mulVec_weylEval_le` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.ShortForms | {'AutomorphicForm': 1} | ○ |  |
| 6 | `isShort_deltaForm` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.ShortForms | {'AutomorphicForm': 1} | ○ |  |
| 7 | `span_isShort_eq_top` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.ShortForms | {'LowerBound': 1, 'UpperBound': 1} | ○ |  |
| 8 | `algFormCentralRep` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'AutomorphicForm': 3, 'UpperBound': 2, 'ThetaLift': 1} | ○ |  |
| 9 | `coe_algFormCentralRep_apply` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'AutomorphicForm': 1} | ○ |  |
| 10 | `iInf_ker_sum_pow_eq_range` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'AutomorphicForm': 1} | ○ |  |
| 11 | `relIndex_mul_finrank_levelSpace` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'AutomorphicForm': 1} | ○ |  |
| 12 | `Data.not_isChosen_of_N_mem` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'UpperBound': 7, 'AutomorphicForm': 1} | △ | N の上の素点は選んだ素点でない（素点の話）。NumberTheory/Fields/ChosenPlaces に置ける |
| 13 | `Data.inf_supportedOn_le_chosenLevel` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'AutomorphicForm': 1, 'UpperBound': 1} | ○ |  |
| 14 | `Data.IsScalingAt` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'AutomorphicForm': 5, 'UpperBound': 4} | △ | NumberTheory（SplitLevel か ChosenIdeles）に置ける。素点 w∣π での尺度のイデール |
| 15 | `Data.scalingGeneratorWithSpec` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'AutomorphicForm': 3} | △ | 同上 |
| 16 | `Data.scalingGenerator` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'AutomorphicForm': 15, 'UpperBound': 9} | △ | 同上 |
| 17 | `Data.isScalingAt_scalingGenerator` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'UpperBound': 3, 'AutomorphicForm': 2} | △ | 同上 |
| 18 | `Data.valuation_scalingGenerator_pow_sub_one_lt_one_iff` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'AutomorphicForm': 1} | △ | 同上 |
| 19 | `Data.scalarFin_mem_maxCompactAt_of_isScalingAt` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'UpperBound': 1, 'AutomorphicForm': 1} | ○ |  |
| 20 | `Data.scalarFin_scalingGenerator_mem_maxCompactAt` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'AutomorphicForm': 1, 'UpperBound': 1} | ○ |  |
| 21 | `Data.scalarFin_scalingGenerator_mem_chosenLevel` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'AutomorphicForm': 2} | ○ |  |
| 22 | `Data.scalarFin_scalingGenerator_pow_mem_levelX_iff` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'AutomorphicForm': 2} | ○ |  |
| 23 | `Data.centralRep` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'UpperBound': 2, 'AutomorphicForm': 10, 'PoincareMap': 2} | ○ |  |
| 24 | `Data.coe_centralRep_apply` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'AutomorphicForm': 1} | ○ |  |
| 25 | `Data.algFormCentralRep_scalingGenerator_pow` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'UpperBound': 1, 'AutomorphicForm': 1} | ○ |  |
| 26 | `Data.centralRep_scalingGenerator_pow_eq_one` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'AutomorphicForm': 1} | ○ |  |
| 27 | `Data.RamifiedSourceForm` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'UpperBound': 30, 'AutomorphicForm': 2, 'Main': 2, 'Spanning': 1} | ○ |  |
| 28 | `Data.cast_N_sub_one_ne_zero` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'UpperBound': 1, 'AutomorphicForm': 1} | ○ |  |
| 29 | `Data.ramifyingOp` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'UpperBound': 2, 'AutomorphicForm': 5} | ○ |  |
| 30 | `Data.ramifiedSourceForm_eq_range` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'AutomorphicForm': 1, 'UpperBound': 1} | ○ |  |
| 31 | `Data.N_sub_one_le_relIndex_levelX` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'AutomorphicForm': 1} | ○ |  |
| 32 | `Data.coe_mem_levelSpace_sup_zpowers` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'AutomorphicForm': 1} | ○ |  |
| 33 | `Data.finrank_ker_one_sub_scalingGenerator_le` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'AutomorphicForm': 1} | ○ |  |
| 34 | `finrank_ker_mul_le` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'AutomorphicForm': 1} | ○ |  |
| 35 | `Data.ramifyingOp_empty` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'UpperBound': 1, 'AutomorphicForm': 1} | ○ |  |
| 36 | `Data.ramifyingOp_cons` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'UpperBound': 1, 'AutomorphicForm': 1} | ○ |  |
| 37 | `Data.finrank_ker_ramifyingOp_le` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'AutomorphicForm': 1} | ○ |  |
| 38 | `Data.le_finrank_ramifiedSourceForm` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'UpperBound': 1, 'Spanning': 1} | ○ |  |
| 39 | `Data.f_div_N_sub_one_le` | UpperBound/Size/ShortColumns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'UpperBound': 1, 'Spanning': 1} | ○ |  |
| 40 | `Data.normQ_mem_and_notMem_of_mem_Q` | UpperBound/Objects/Rows | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'UpperBound': 5, 'NumberTheory': 1, 'LowerBound': 4, 'AutomorphicForm': 3, 'GoodTwists': 3, 'ThetaLift': 1} | ○ |  |
| 41 | `Data.chosenIdele` | UpperBound/Objects/Rows | NumberTheory:NumberTheory.Fields.ChosenIdeles | {'NumberTheory': 3, 'UpperBound': 11} | ○ |  |
| 42 | `Data.valued_chosenIdele` | UpperBound/Objects/Rows | NumberTheory:NumberTheory.Fields.ChosenIdeles | {'UpperBound': 2} | ○ |  |
| 43 | `Data.chosenIdele_apply_of_not_isChosen` | UpperBound/Objects/Rows | NumberTheory:NumberTheory.Fields.ChosenIdeles | {'UpperBound': 2} | ○ |  |
| 44 | `Data.ideleA` | UpperBound/Objects/Rows | NumberTheory:NumberTheory.Fields.ChosenIdeles | {'UpperBound': 10, 'AutomorphicForm': 11, 'PoincareMap': 2} | ○ |  |
| 45 | `Data.piNIdele` | UpperBound/Objects/Rows | NumberTheory:NumberTheory.Fields.ChosenIdeles | {'AutomorphicForm': 10, 'PoincareMap': 5, 'UpperBound': 8, 'NumberTheory': 1} | ○ |  |
| 46 | `Data.isSplitSquarefree_piNIdele` | UpperBound/Objects/Rows | NumberTheory:NumberTheory.Fields.ChosenIdeles | {'AutomorphicForm': 1, 'UpperBound': 7, 'PoincareMap': 1} | ○ |  |
| 47 | `scalarFin_atPlace` | UpperBound/Objects/Columns | AutomorphicForm:AutomorphicForm.RamifiedSourceForms | {'AutomorphicForm': 2, 'ThetaLift': 1} | ○ |  |
| 48 | `IsSplitLevel.isConjDisjoint` | UpperBound/Objects/Columns | NumberTheory:NumberTheory.Fields.SplitLevel | {'ThetaLift': 2, 'UpperBound': 2, 'NumberTheory': 2} | ○ |  |
| 49 | `IsSplitLevel.natCast_level_mem` | UpperBound/Objects/Columns | NumberTheory:NumberTheory.Fields.SplitLevel | {'UpperBound': 9, 'AutomorphicForm': 1, 'NumberTheory': 1} | ○ |  |
| 50 | `IsSplitLevel.reduction_eq_iff_idem_mul_mem` | UpperBound/Objects/Columns | NumberTheory:NumberTheory.Fields.SplitLevel | {'NumberTheory': 1, 'ThetaLift': 1} | ○ |  |
| 51 | `IsSplitLevel.integralResidueInput` | UpperBound/Objects/Columns | NumberTheory:NumberTheory.Fields.SplitLevel | {'NumberTheory': 2} | ○ |  |
| 52 | `IsSplitLevel.residueTranslation` | UpperBound/Objects/Columns | NumberTheory:NumberTheory.Fields.SplitLevel | {'NumberTheory': 3, 'UpperBound': 2} | ○ |  |
| 53 | `IsSplitLevel.residueTranslation_spec` | UpperBound/Objects/Columns | NumberTheory:NumberTheory.Fields.SplitLevel | {'NumberTheory': 1, 'UpperBound': 1} | ○ |  |
| 54 | `IsSplitLevel.star_residueOverN_mul_self` | UpperBound/Objects/Columns | NumberTheory:NumberTheory.Fields.SplitLevel | {'ThetaLift': 2} | ○ |  |
| 55 | `IsSplitLevel.idem_add_star_eq` | UpperBound/Objects/Columns | NumberTheory:NumberTheory.Fields.SplitLevel | {'NumberTheory': 1, 'ThetaLift': 1} | ○ |  |
| 56 | `IsSplitLevel.gluedResidueClass` | UpperBound/Objects/Columns | NumberTheory:NumberTheory.Fields.SplitLevel | {'NumberTheory': 1, 'ThetaLift': 1} | ○ |  |
| 57 | `IsSplitLevel.gluedResidueClass_spec` | UpperBound/Objects/Columns | NumberTheory:NumberTheory.Fields.SplitLevel | {'ThetaLift': 1} | ○ |  |
| 58 | `Data.piN_ne_zero` | UpperBound/Objects/Columns | NumberTheory:NumberTheory.Fields.SplitLevel | {'UpperBound': 2, 'AutomorphicForm': 1, 'NumberTheory': 2} | ○ |  |
| 59 | `Data.piNPlaces` | UpperBound/Objects/Columns | NumberTheory:NumberTheory.Fields.SplitLevel | {'PoincareMap': 2, 'AutomorphicForm': 22, 'UpperBound': 55, 'NumberTheory': 5, 'ThetaLift': 1} | ○ |  |
| 60 | `Data.mem_piNPlaces` | UpperBound/Objects/Columns | NumberTheory:NumberTheory.Fields.SplitLevel | {'PoincareMap': 1, 'AutomorphicForm': 1, 'NumberTheory': 3} | ○ |  |
| 61 | `Data.star_mem_piNPlaces_iff` | UpperBound/Objects/Columns | NumberTheory:NumberTheory.Fields.SplitLevel | {'NumberTheory': 1} | ○ |  |
| 62 | `Data.isSplitLevel_piNPlaces` | UpperBound/Objects/Columns | NumberTheory:NumberTheory.Fields.SplitLevel | {'UpperBound': 15, 'PoincareMap': 2, 'AutomorphicForm': 3, 'NumberTheory': 2} | ○ |  |
| 63 | `Data.card_piNPlaces` | UpperBound/Objects/Columns | NumberTheory:NumberTheory.Fields.SplitLevel | {'UpperBound': 2, 'PoincareMap': 1, 'AutomorphicForm': 1} | ○ |  |
| 64 | `Data.nonempty_infinitePlace_equiv_chosenPlace` | Foundation/Objects/LiftChains | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'NumberTheory': 1} | ○ |  |
| 65 | `Data.chosenEquiv` | Foundation/Objects/LiftChains | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'AutomorphicForm': 1, 'GoodTwists': 6, 'NumberTheory': 1} | ○ |  |
| 66 | `Data.card_chosenPlace` | Foundation/Objects/LiftChains | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'GoodTwists': 1, 'PoincareMap': 3, 'AutomorphicForm': 1, 'NumberTheory': 2} | ○ |  |
| 67 | `Data.v_N_eq_exp_neg_one` | Foundation/Objects/LiftChains | NumberTheory:NumberTheory.Fields.SplitLevel | {'UpperBound': 1, 'NumberTheory': 1} | ○ |  |
| 68 | `Data.piN_mul_star_eq_N_mul_one` | Foundation/Objects/LiftChains | NumberTheory:NumberTheory.Fields.SplitLevel | {'NumberTheory': 3} | ○ |  |
| 69 | `Data.intValuation_piN` | Foundation/Objects/LiftChains | NumberTheory:NumberTheory.Fields.SplitLevel | {'NumberTheory': 1, 'AutomorphicForm': 1, 'PoincareMap': 1, 'UpperBound': 1} | ○ |  |
| 70 | `Data.intValuation_piM` | Foundation/Objects/LiftChains | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'NumberTheory': 1} | ○ |  |
| 71 | `Data.chosenGroupOrder` | Foundation/Objects/LiftChains | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'GoodTwists': 49, 'NumberTheory': 4, 'ThetaLift': 7, 'LowerBound': 22, 'JetEstimates': 5, 'AutomorphicForm': 1} | ○ |  |
| 72 | `Data.instNeZeroNatChosenGroupOrder` | Foundation/Objects/LiftChains | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'LowerBound': 7, 'GoodTwists': 7, 'NumberTheory': 1, 'ThetaLift': 2, 'JetEstimates': 1} | ○ |  |
| 73 | `Data.prod_q_chosenPlace` | Foundation/Objects/LiftChains | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'JetEstimates': 1, 'LowerBound': 1, 'UpperBound': 1} | ○ |  |
| 74 | `Data.card_GL_resField_eq_card_GL_zmod` | Foundation/Objects/LiftChains | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'NumberTheory': 1} | ○ |  |
| 75 | `Data.card_pi_GL_chosenPlace` | Foundation/Objects/LiftChains | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'NumberTheory': 1} | ○ |  |
| 76 | `Data.isChosen_star_iff` | Foundation/Objects/LiftChains | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'NumberTheory': 2, 'GoodTwists': 2, 'PoincareMap': 1} | ○ |  |
| 77 | `Data.card_GL_dvd_chosenGroupOrder` | Foundation/Objects/LiftChains | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'GoodTwists': 2, 'AutomorphicForm': 1, 'ThetaLift': 1} | ○ |  |
| 78 | `Data.isConjApart_chosenPlace` | Foundation/Objects/LiftChains | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'AutomorphicForm': 11, 'PoincareMap': 4, 'Spanning': 2, 'ThetaLift': 2, 'NumberTheory': 1, 'GoodTwists': 1} | ○ |  |
| 79 | `Data.range_chosenPlace` | Foundation/Objects/LiftChains | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'ThetaLift': 3, 'AutomorphicForm': 1, 'UpperBound': 1, 'NumberTheory': 1, 'GoodTwists': 1} | ○ |  |
| 80 | `Data.IsChosen.not_star` | Foundation/Objects/LiftChains | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'GoodTwists': 2, 'NumberTheory': 1, 'PoincareMap': 1} | ○ |  |
| 81 | `Data.chiMLocal_zpow_ne_one_iff_isChosen` | Foundation/Objects/LiftChains | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'LowerBound': 5, 'NumberTheory': 1} | ○ |  |
| 82 | `Data.log_chosenGroupOrder_le` | Foundation/Objects/LiftChains | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'NumberTheory': 1} | ○ |  |
| 83 | `Data.instHasLogUpperLogCastRealChosenGroupOrderHMulOfNatLogX` | Foundation/Objects/LiftChains | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'LowerBound': 2, 'JetEstimates': 1, 'ThetaLift': 1, 'GoodTwists': 3} | ○ |  |
| 84 | `IsSplitLevel` | Foundation/Objects/LiftLawsModuloN | NumberTheory:NumberTheory.Fields.SplitLevel | {'NumberTheory': 26, 'ThetaLift': 72, 'UpperBound': 33} | ○ |  |
| 85 | `IsSplitLevel.star_notMem` | Foundation/Objects/LiftLawsModuloN | NumberTheory:NumberTheory.Fields.SplitLevel | {'ThetaLift': 6, 'PoincareMap': 1, 'UpperBound': 3, 'NumberTheory': 3, 'AutomorphicForm': 2} | ○ |  |
| 86 | `IsSplitLevel.q_eq` | Foundation/Objects/LiftLawsModuloN | NumberTheory:NumberTheory.Fields.SplitLevel | {'PoincareMap': 2, 'AutomorphicForm': 1, 'NumberTheory': 1, 'ThetaLift': 1} | ○ |  |
| 87 | `IsSplitLevel.v_natCast` | Foundation/Objects/LiftLawsModuloN | NumberTheory:NumberTheory.Fields.SplitLevel | {'UpperBound': 3, 'NumberTheory': 3, 'ThetaLift': 2} | ○ |  |
| 88 | `IsSplitLevel.natCast_mem_iff` | Foundation/Objects/LiftLawsModuloN | NumberTheory:NumberTheory.Fields.SplitLevel | {'UpperBound': 12, 'NumberTheory': 2, 'ThetaLift': 1} | ○ |  |
| 89 | `residueOverN` | Foundation/Objects/LiftLawsModuloN | NumberTheory:NumberTheory.Fields.SplitLevel | {'NumberTheory': 5, 'UpperBound': 10, 'ThetaLift': 8} | ○ |  |
| 90 | `idem_mul_residueOverN` | Foundation/Objects/LiftLawsModuloN | NumberTheory:NumberTheory.Fields.SplitLevel | {'UpperBound': 1, 'ThetaLift': 2, 'NumberTheory': 2} | ○ |  |
| 91 | `IsSplitLevel.diagN` | Foundation/Objects/LiftLawsModuloN | NumberTheory:NumberTheory.Fields.SplitLevel | {'ThetaLift': 8, 'NumberTheory': 1, 'UpperBound': 16} | ○ |  |
| 92 | `IsSplitLevel.residueEquiv` | Foundation/Objects/LiftLawsModuloN | NumberTheory:NumberTheory.Fields.SplitLevel | {'ThetaLift': 3, 'NumberTheory': 3, 'UpperBound': 1} | ○ |  |
| 93 | `IsSplitLevel.reduction` | Foundation/Objects/LiftLawsModuloN | NumberTheory:NumberTheory.Fields.SplitLevel | {'NumberTheory': 11, 'ThetaLift': 17, 'UpperBound': 3} | ○ |  |
| 94 | `IsSplitLevel.reduction_eq_iff` | Foundation/Objects/LiftLawsModuloN | NumberTheory:NumberTheory.Fields.SplitLevel | {'NumberTheory': 4, 'UpperBound': 2} | ○ |  |
| 95 | `IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction` | Foundation/Objects/LiftLawsModuloN | NumberTheory:NumberTheory.Fields.SplitLevel | {'ThetaLift': 2, 'NumberTheory': 1} | ○ |  |
| 96 | `IsSplitLevel.reduction_surjective` | Foundation/Objects/LiftLawsModuloN | NumberTheory:NumberTheory.Fields.SplitLevel | {'NumberTheory': 1} | ○ |  |
| 97 | `IsSplitLevel.inclGL` | Foundation/Objects/LiftLawsModuloN | NumberTheory:NumberTheory.Fields.SplitLevel | {'ThetaLift': 27, 'UpperBound': 5} | ○ |  |
| 98 | `IsSplitLevel.reductionGL` | Foundation/Objects/LiftLawsModuloN | NumberTheory:NumberTheory.Fields.SplitLevel | {'ThetaLift': 21, 'UpperBound': 3, 'NumberTheory': 1} | ○ |  |
| 99 | `IsSplitLevel.liftGL` | Foundation/Objects/LiftLawsModuloN | NumberTheory:NumberTheory.Fields.SplitLevel | {'NumberTheory': 1, 'ThetaLift': 2} | ○ |  |
| 100 | `IsSplitLevel.reductionGL_liftGL` | Foundation/Objects/LiftLawsModuloN | NumberTheory:NumberTheory.Fields.SplitLevel | {'ThetaLift': 2} | ○ |  |
| 101 | `IsSplitLevel.diagNInv` | Foundation/Objects/LiftLawsModuloN | NumberTheory:NumberTheory.Fields.SplitLevel | {'ThetaLift': 16, 'UpperBound': 4} | ○ |  |
| 102 | `IsSplitLevel.reduction_eq_zero_iff` | Foundation/Objects/LiftLawsModuloN | NumberTheory:NumberTheory.Fields.SplitLevel | {'ThetaLift': 1} | ○ |  |
| 103 | `IsSplitLevel.reduction_eq_one_iff` | Foundation/Objects/LiftLawsModuloN | NumberTheory:NumberTheory.Fields.SplitLevel | {'ThetaLift': 1} | ○ |  |
| 104 | `Data.chosenPlace` | Foundation/Objects/LabelsAndIndexTypes | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'NumberTheory': 9, 'LowerBound': 20, 'JetEstimates': 6, 'ThetaLift': 21, 'AutomorphicForm': 52, 'UpperBound': 11, 'PoincareMap': 14, 'Spanning': 6, 'YoungDiagram': 6, 'GoodTwists': 7} | ○ |  |
| 105 | `Data.instFintypeChosenPlace` | Foundation/Objects/LabelsAndIndexTypes | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'JetEstimates': 6, 'LowerBound': 10, 'AutomorphicForm': 18, 'UpperBound': 5, 'PoincareMap': 5, 'ThetaLift': 13, 'Spanning': 4, 'YoungDiagram': 5, 'GoodTwists': 6, 'NumberTheory': 5} | ○ |  |
| 106 | `Seesaw.IsSplitSquarefree` | UpperBound/Objects/AdmissibleCombinations | NumberTheory:NumberTheory.Fields.SplitLevel | {'UpperBound': 69, 'NumberTheory': 4} | ○ |  |
| 107 | `Seesaw.IsSplitSquarefree.algebraMap_eq_mul_star` | UpperBound/Objects/AdmissibleCombinations | NumberTheory:NumberTheory.Fields.SplitLevel | {'UpperBound': 3, 'AutomorphicForm': 1, 'PoincareMap': 1} | ○ |  |
| 108 | `Seesaw.IsSplitSquarefree.v_apply` | UpperBound/Objects/AdmissibleCombinations | NumberTheory:NumberTheory.Fields.SplitLevel | {'UpperBound': 5, 'PoincareMap': 1} | ○ |  |
| 109 | `Seesaw.IsSplitSquarefree.star_notMem` | UpperBound/Objects/AdmissibleCombinations | NumberTheory:NumberTheory.Fields.SplitLevel | {'UpperBound': 4, 'PoincareMap': 1} | ○ |  |
| 110 | `Data.exists_isPrimitivePolynomial` | Determinant/Multiplicities/EqualMultiplicities | AutomorphicForm:AutomorphicForm.GoodFormMultiplicities | {'AutomorphicForm': 1} | ○ |  |
| 111 | `Data.trace_heckeOnGood_eq_sum` | Determinant/Multiplicities/EqualMultiplicities | AutomorphicForm:AutomorphicForm.GoodFormMultiplicities | {'AutomorphicForm': 1} | ○ |  |
| 112 | `Data.trace_mul_tupleIdem_eq` | Determinant/Multiplicities/EqualMultiplicities | AutomorphicForm:AutomorphicForm.GoodFormMultiplicities | {'AutomorphicForm': 1} | ○ |  |
| 113 | `Data.trace_heckeOnGood_eq` | Determinant/Multiplicities/EqualMultiplicities | AutomorphicForm:AutomorphicForm.GoodFormMultiplicities | {'AutomorphicForm': 3} | ○ |  |
| 114 | `Data.charpoly_heckeOnGood_eq` | Determinant/Multiplicities/EqualMultiplicities | AutomorphicForm:AutomorphicForm.GoodFormMultiplicities | {'AutomorphicForm': 1} | ○ |  |
| 115 | `Data.det_heckeOnGood_eq` | Determinant/Multiplicities/EqualMultiplicities | AutomorphicForm:AutomorphicForm.GoodFormMultiplicities | {'LowerBound': 1} | ○ |  |
| 116 | `Data.trace_heckeOnGood_eq_finrank` | Determinant/Multiplicities/EqualMultiplicities | AutomorphicForm:AutomorphicForm.GoodFormMultiplicities | {'AutomorphicForm': 1} | ○ |  |
| 117 | `Data.finrank_goodForm_inf_eigenPart_eq` | Determinant/Multiplicities/EqualMultiplicities | AutomorphicForm:AutomorphicForm.GoodFormMultiplicities | {'AutomorphicForm': 1} | ○ |  |
| 118 | `Data.goodForm_inf_eigenPart_eq_bot_of_eq_bot` | Determinant/Multiplicities/EqualMultiplicities | AutomorphicForm:AutomorphicForm.GoodFormMultiplicities | {'GoodTwists': 1} | ○ |  |
| 119 | `Data.targetDim_eq_finrank_goodForm_spaceW` | Determinant/Multiplicities/EqualMultiplicities | AutomorphicForm:AutomorphicForm.GoodFormMultiplicities | {'Spanning': 1, 'LowerBound': 3} | ○ |  |
| 120 | `Exchange.boxes_le_card_mul_of_isHCParam` | Determinant/AuxiliaryForms/RegularParameters | YoungDiagram:YoungDiagram.RegularParameters | {'LowerBound': 1} | ○ |  |
| 121 | `Data.CriticalPair.IsMainPair.isRamified` | Determinant/Twist/FitTwists | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'GoodTwists': 1, 'LowerBound': 1} | ○ |  |
| 122 | `Data.IsRegularFamily.heightLe_of_eq_zpow_mul` | OneLift/TwistRatios/TwistedRatio | LowerBound:OneLift.HeckeValues.TwistedValueHeights | {'LowerBound': 1} | ○ |  |
| 123 | `Data.localPrimeSum_eq_tsum` | UpperBound/Size/Estimates | NumberTheory:UpperBound.Size.PrimeSums | {'NumberTheory': 1} | ○ |  |
| 124 | `Data.posPart_div_sub_weight_eq_zero` | UpperBound/Size/Estimates | NumberTheory:UpperBound.Size.PrimeSums | {'NumberTheory': 1, 'UpperBound': 1} | ○ |  |
| 125 | `Data.primeSum_eq_sum_localPrimeSum` | UpperBound/Size/Estimates | NumberTheory:UpperBound.Size.PrimeSums | {'NumberTheory': 1, 'UpperBound': 1} | ○ |  |
| 126 | `Data.sum_localPrimeSumTotal_mul_log_le` | UpperBound/Size/Estimates | NumberTheory:UpperBound.Size.PrimeSums | {'LowerBound': 1} | ○ |  |
| 127 | `Data.norm_map_star_piMBar_sq` | UpperBound/Size/Estimates | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'UpperBound': 1, 'JetEstimates': 1} | ○ |  |
| 128 | `Data.jetSize_le_add` | UpperBound/Size/Estimates | NumberTheory:NumberTheory.Fields.FieldSizes | {'LowerBound': 1, 'UpperBound': 1} | ○ |  |
| 129 | `Data.norm_star_piMBar_le_one` | UpperBound/Divisibility/ChainValuation | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'JetEstimates': 1, 'UpperBound': 3} | ○ |  |
| 130 | `Rows.span_piM` | UpperBound/Objects/LiftChainIdeals | NumberTheory:NumberTheory.Fields.ChosenPlaces | {'UpperBound': 3, 'AutomorphicForm': 2} | ○ |  |
| 131 | `Data.Θ` | Determinant/Chain/NormOfChain | ThetaLift:UpperBound.Objects.RowChain | {'UpperBound': 3, 'LowerBound': 9, 'Main': 1, 'ThetaLift': 3} | ○ | 決まりどおり ThetaLift |
| 132 | `Data.seesawConst` | Reduction/ShortAndEnough | UpperBound:UpperBound.NormalizedPoincare | {'UpperBound': 3} | ○ |  |
| 133 | `Data.scaledInclusion` | Reduction/ShortAndEnough | UpperBound:UpperBound.NormalizedPoincare | {'UpperBound': 5} | ○ |  |
| 134 | `Data.projectedPoincare` | Reduction/ShortAndEnough | UpperBound:UpperBound.NormalizedPoincare | {'UpperBound': 5} | ○ |  |
| 135 | `Data.normalizedPoincare` | Reduction/ShortAndEnough | UpperBound:UpperBound.NormalizedPoincare | {'UpperBound': 6, 'Spanning': 1, 'Main': 2} | ○ |  |
| 136 | `Data.exists_lowerChain_poincare_eq` | Reduction/ShortAndEnough | UpperBound:UpperBound.NormalizedPoincare | {'UpperBound': 2} | ○ |  |
| 137 | `Data.normSqAt_normalizedPoincare` | Reduction/ShortAndEnough | UpperBound:UpperBound.NormalizedPoincare | {'UpperBound': 1} | ○ |  |
| 138 | `Data.span_short_integralRamified_eq_top` | Reduction/ShortAndEnough | UpperBound:UpperBound.TheoremA | {'Main': 1} | ○ |  |
| 139 | `Data.normalizedPoincare_mem_integralVectors` | Reduction/ShortAndEnough | UpperBound:UpperBound.TheoremA | {'UpperBound': 1} | ○ |  |
| 140 | `Data.indexLe_of_mem_image_normalizedPoincare` | Reduction/ShortAndEnough | UpperBound:UpperBound.TheoremA | {'UpperBound': 1} | ○ |  |
| 141 | `Data.indexLe_normalizedPoincare` | Reduction/ShortAndEnough | UpperBound:UpperBound.TheoremA | {'Main': 1} | ○ |  |
| 142 | `Data.range_normalizedPoincare` | Reduction/ShortAndEnough | UpperBound:UpperBound.NormalizedPoincare | {'Spanning': 1} | ○ |  |
| 143 | `Data.targetDim_pos` | Reduction/ShortAndEnough | PoincareMap:PoincareMap.NearIsometry | {'Main': 1, 'Spanning': 1} | ○ |  |
| 144 | `Data.enough_forms` | Reduction/ShortAndEnough | Main:MainInequality | {'Main': 1} | ○ | 暫定。分けた後は消える |
| 145 | `Data.levelOf_lastResidueLevel_le_chosenLevel` | Determinant/Twist/TargetLattice | ThetaLift:ThetaLift.TargetLattice | {'ThetaLift': 1} | ○ |  |
| 146 | `Data.classAut_lastResidueLevel_eq_bot` | Determinant/Twist/TargetLattice | ThetaLift:ThetaLift.TargetLattice | {'ThetaLift': 2} | ○ |  |
| 147 | `Data.targetLattice` | Determinant/Twist/TargetLattice | ThetaLift:ThetaLift.TargetLattice | {'UpperBound': 3, 'LowerBound': 3, 'ThetaLift': 2, 'Main': 1} | ○ | 決まりどおり ThetaLift |
| 148 | `Data.mem_integralVectors_targetLattice` | Determinant/Twist/TargetLattice | ThetaLift:ThetaLift.TargetLattice | {'UpperBound': 1} | ○ |  |
| 149 | `Data.normSqAt_targetLattice` | Determinant/Twist/TargetLattice | ThetaLift:ThetaLift.TargetLattice | {'Main': 1, 'LowerBound': 1} | ○ |  |
| 150 | `Data.volume_targetLattice` | Determinant/Twist/TargetLattice | LowerBound:Determinant.Twist.TargetLatticeVolume | {} | ○ |  |
| 151 | `Data.injective_lift_targetLattice` | Determinant/Twist/TargetLattice | LowerBound:Determinant.Twist.TargetLatticeVolume | {'LowerBound': 1} | ○ |  |
| 152 | `zeros_on_line` | Main | Main:Main | {None: 1} | ○ |  |
| 153 | `zeta_zeros_on_line` | Main | Main:Main | {None: 1} | ○ |  |
| 154 | `star_inequality` | Reduction/MainInequality | Main:MainInequality | {'Main': 1} | ○ |  |
| 155 | `Data.primeRemainder_le` | Reduction/OneSidedBound | Main:OneSidedBound | {'Main': 1} | ○ |  |
| 156 | `eventually_exists_data_scales` | Reduction/OneSidedBound | Main:OneSidedBound | {'Main': 1} | ○ |  |
| 157 | `eventually_abs_primeRemainder_exp_le` | Reduction/OneSidedBound | Main:OneSidedBound | {'Main': 1} | ○ |  |
| 158 | `eventually_primeRemainder_natCast_le` | Reduction/OneSidedBound | Main:OneSidedBound | {'Main': 1} | ○ |  |
| 159 | `primeRemainder_sub_primeRemainder_floor_le` | Reduction/OneSidedBound | Main:OneSidedBound | {'Main': 1} | ○ |  |
| 160 | `natFloor_rpow_le_two_mul_rpow` | Reduction/OneSidedBound | Main:OneSidedBound | {'Main': 1} | ○ |  |
| 161 | `dvd_two_mul_succ_and_not_dvd_succ` | Reduction/OneSidedBound | Main:OneSidedBound | {'Main': 1} | ○ |  |
| 162 | `eventually_primeRemainder_le_rpow` | Reduction/OneSidedBound | Main:OneSidedBound | {'Main': 1} | ○ |  |
| 163 | `grh` | Reduction/OneSidedBound | Main:OneSidedBound | {None: 3} | ○ |  |
| 164 | `LFunction_ne_zero_of_primeRemainder_le` | Reduction/Zeros/Criterion | Main:OneSidedBound | {'Main': 1} | ○ |  |
| 165 | `Data.cyclotomicPlaceOrder` | UpperBound/Divisibility/MarkedPrimes | Setting:Reduction.Data.AdmissibleData | {'UpperBound': 4, 'GoodTwists': 2} | ○ | ラベル placeMulEquiv（Setting）の隣。NumberTheory でもよい |
| 166 | `FitsRanks.sum_diagramWeight_eq_boxes` | UpperBound/Kernels/JetConjugatesAndBounds | YoungDiagram:YoungDiagram.RegularParameters | {'LowerBound': 3, 'AutomorphicForm': 1, 'YoungDiagram': 1} | ○ | ヤング図形の恒等式。前の置き場所（JetEstimates）のほうが不自然だった |
| 167 | `Data.gradingY` | UpperBound/Seesaw/EdgePairEvaluation | AutomorphicForm:AutomorphicForm.Spaces | {'UpperBound': 52, 'PoincareMap': 17, 'Spanning': 1} | ○ | Y_k の次数付け＝空間の構造 |
| 168 | `Filling.isIntMatrix_scaleAt_mul_iff` | UpperBound/Seesaw/IntegralMatrixScaling | Lattice:Lattice.IntegralMatrixScaling | {'PoincareMap': 3, 'Lattice': 1} | ○ |  |
| 169 | `Filling.isIntMatrix_scaleAt_mul_sub_one_mul_scaleAt` | UpperBound/Seesaw/IntegralMatrixScaling | Lattice:Lattice.IntegralMatrixScaling | {'PoincareMap': 1, 'UpperBound': 1} | ○ |  |
| 170 | `Data.chosenLevel_inf_trivialOn_le` | UpperBound/Seesaw/LevelIdeles | AutomorphicForm:AutomorphicForm.Levels | {'LowerBound': 1, 'UpperBound': 1} | ○ |  |
| 171 | `Data.isEquivariant_sourceFn` | UpperBound/Seesaw/PoincareMap | PoincareMap:PoincareMap.PoincareSeries.BesselPeriod | {'PoincareMap': 2} | ○ |  |
| 172 | `Data.besselPeriod` | UpperBound/Seesaw/PoincareMap | PoincareMap:PoincareMap.PoincareSeries.BesselPeriod | {'PoincareMap': 3} | ○ |  |
| 173 | `Data.besselPeriod_apply` | UpperBound/Seesaw/PoincareMap | PoincareMap:PoincareMap.PoincareSeries.BesselPeriod | {'PoincareMap': 1} | ○ |  |
| 174 | `Data.poincareAt` | UpperBound/Seesaw/PoincareMap | PoincareMap:PoincareMap.PoincareSeries.BesselPeriod | {'UpperBound': 7, 'PoincareMap': 4} | ○ |  |
| 175 | `Data.inner_poincareAt` | UpperBound/Seesaw/PoincareMap | PoincareMap:PoincareMap.PoincareSeries.BesselPeriod | {'PoincareMap': 2} | ○ |  |
| 176 | `Data.integral_mul_poincareAt` | UpperBound/Seesaw/PoincareMap | PoincareMap:PoincareMap.PoincareSeries.BesselPeriod | {'UpperBound': 1} | ○ | 𝒫 の随伴の性質。使い手は上界だけだが 𝒫 の基本性質 |
| 177 | `Data.lowerChain_goodProjTranslate_apply` | UpperBound/Size/ArchimedeanSize | ThetaLift:ThetaLift.GoodProjectionLifts | {'ThetaLift': 2} | ○ |  |
| 178 | `Data.goodProjTranslate_mem_integralForm` | UpperBound/Size/ArchimedeanSize | ThetaLift:ThetaLift.GoodProjectionLifts | {'UpperBound': 1, 'LowerBound': 1} | ○ |  |
| 179 | `Data.normSqAt_goodProjTranslate_le` | UpperBound/Size/ArchimedeanSize | ThetaLift:ThetaLift.GoodProjectionLifts | {'LowerBound': 1, 'UpperBound': 1} | ○ |  |

### 10.3 PoincareMap（閉包の中）から無作為に 150（○ 150）

| # | 宣言 | 今のファイル | 案（まとまり：ファイル） | 置ける範囲 | 判定 | 注 |
|---:|---|---|---|---|:-:|---|
| 1 | `hilbertSchmidtNorm_sq_eq_trace` | Spanning/SecondMoment/FewTranslates | PoincareMap:PoincareMap.Abstract.HilbertSchmidt | PoincareMap..PoincareMap | ○ |  |
| 2 | `orthoProj_comp_self` | Spanning/SecondMoment/FewTranslates | PoincareMap:PoincareMap.Abstract.HilbertSchmidt | PoincareMap..PoincareMap | ○ |  |
| 3 | `Shape.besselGraphMeasure_finiteOnCompacts` | Spanning/Bessel/Average | PoincareMap:PoincareMap.BesselFunctions.Average | PoincareMap..PoincareMap | ○ |  |
| 4 | `Shape.besselGraph` | Spanning/Bessel/Average | PoincareMap:PoincareMap.BesselFunctions.Average | PoincareMap..PoincareMap | ○ |  |
| 5 | `IsDecayMajorant.cutDecay_spec` | Spanning/Bessel/Basic | PoincareMap:PoincareMap.BesselFunctions.Basic | PoincareMap..PoincareMap | ○ |  |
| 6 | `besselLength_le_norm_inv_mul_mul_besselLength` | Spanning/Bessel/Basic | PoincareMap:PoincareMap.BesselFunctions.Basic | PoincareMap..PoincareMap | ○ |  |
| 7 | `realFrameGram_eq_inner` | Spanning/Bessel/Basic | PoincareMap:PoincareMap.BesselFunctions.Basic | Setting..PoincareMap | ○ |  |
| 8 | `IsDecayMajorant` | Spanning/Bessel/Basic | PoincareMap:PoincareMap.BesselFunctions.Basic | PoincareMap..PoincareMap | ○ |  |
| 9 | `normalizedBesselAverage_spec` | Spanning/Bessel/CutTailBound | PoincareMap:PoincareMap.BesselFunctions.CutTailBound | PoincareMap..PoincareMap | ○ |  |
| 10 | `DiscreteSeries.lintegral_decay_le_besselBallVolume` | Spanning/Bessel/LargeFunction | PoincareMap:PoincareMap.BesselFunctions.LargeFunction | PoincareMap..PoincareMap | ○ |  |
| 11 | `DiscreteSeries.gapWeightedNormSq` | Appendix/DiscreteSeries/GaussianShape | PoincareMap:PoincareMap.BesselFunctions.Periods.GaussianShape | Setting..PoincareMap | ○ |  |
| 12 | `DiscreteSeries.weightMinorRemainder` | Appendix/DiscreteSeries/GaussianShape | PoincareMap:PoincareMap.BesselFunctions.Periods.GaussianShape | PoincareMap..PoincareMap | ○ |  |
| 13 | `DiscreteSeries.gapWeightedNormSq_nonneg` | Appendix/DiscreteSeries/GaussianShape | PoincareMap:PoincareMap.BesselFunctions.Periods.GaussianShape | PoincareMap..PoincareMap | ○ |  |
| 14 | `DiscreteSeries.sub_one_apply_eq_zero_of_weight_ne_zero` | Appendix/DiscreteSeries/Localization | PoincareMap:PoincareMap.BesselFunctions.Periods.Localization | PoincareMap..PoincareMap | ○ |  |
| 15 | `DiscreteSeries.IsLaplaceDatum.polarTranslate_spec` | Appendix/DiscreteSeries/Localization | PoincareMap:PoincareMap.BesselFunctions.Periods.Localization | PoincareMap..PoincareMap | ○ |  |
| 16 | `DiscreteSeries.mem_blockDiagAlg_of_sub_one_eq_inclMatrix` | Appendix/DiscreteSeries/Localization | PoincareMap:PoincareMap.BesselFunctions.Periods.Localization | PoincareMap..PoincareMap | ○ |  |
| 17 | `DiscreteSeries.IsExpansion.norm_le` | Appendix/DiscreteSeries/MinorSecondOrder | PoincareMap:PoincareMap.BesselFunctions.Periods.MinorSecondOrder | PoincareMap..PoincareMap | ○ |  |
| 18 | `DiscreteSeries.norm_trace_inv_one_add_smul_mul_sub_le` | Appendix/DiscreteSeries/MinorSecondOrder | PoincareMap:PoincareMap.BesselFunctions.Periods.MinorSecondOrder | Setting..PoincareMap | ○ |  |
| 19 | `DiscreteSeries.expMinorError_spec` | Appendix/DiscreteSeries/MinorSecondOrder | PoincareMap:PoincareMap.BesselFunctions.Periods.MinorSecondOrder | PoincareMap..PoincareMap | ○ |  |
| 20 | `DiscreteSeries.differentiable_expMinor_scaleCross` | Appendix/DiscreteSeries/MinorSecondOrder | PoincareMap:PoincareMap.BesselFunctions.Periods.MinorSecondOrder | PoincareMap..PoincareMap | ○ |  |
| 21 | `DiscreteSeries.crossTrace_coordProj` | Appendix/DiscreteSeries/OneMinor | PoincareMap:PoincareMap.BesselFunctions.Periods.OneMinor | PoincareMap..PoincareMap | ○ |  |
| 22 | `DiscreteSeries.norm_cross_le` | Appendix/DiscreteSeries/OneMinor | PoincareMap:PoincareMap.BesselFunctions.Periods.OneMinor | Setting..PoincareMap | ○ |  |
| 23 | `DiscreteSeries.norm_crossTraceSum_sub_le` | Appendix/DiscreteSeries/OneMinor | PoincareMap:PoincareMap.BesselFunctions.Periods.OneMinor | PoincareMap..PoincareMap | ○ |  |
| 24 | `DiscreteSeries.norm_crossTrace_sub_le` | Appendix/DiscreteSeries/OneMinor | PoincareMap:PoincareMap.BesselFunctions.Periods.OneMinor | PoincareMap..PoincareMap | ○ |  |
| 25 | `DiscreteSeries.crossTraceSum_coordProj_eq` | Appendix/DiscreteSeries/OneMinor | PoincareMap:PoincareMap.BesselFunctions.Periods.OneMinor | PoincareMap..PoincareMap | ○ |  |
| 26 | `DiscreteSeries.IsStationary.diagonalLift` | Appendix/DiscreteSeries/PositionGroup | PoincareMap:PoincareMap.BesselFunctions.Periods.PositionGroup | PoincareMap..PoincareMap | ○ |  |
| 27 | `DiscreteSeries.IsPosition.vec_orthogonal_sub_one_mul` | Appendix/DiscreteSeries/PositionGroup | PoincareMap:PoincareMap.BesselFunctions.Periods.PositionGroup | PoincareMap..PoincareMap | ○ |  |
| 28 | `DiscreteSeries.IsStationary.apply_inl` | Appendix/DiscreteSeries/Positions | PoincareMap:PoincareMap.BesselFunctions.Periods.Positions | PoincareMap..PoincareMap | ○ |  |
| 29 | `DiscreteSeries.IsPosition.gram_eq_zero` | Appendix/DiscreteSeries/Positions | PoincareMap:PoincareMap.BesselFunctions.Periods.Positions | PoincareMap..PoincareMap | ○ |  |
| 30 | `DiscreteSeries.IsPosition.independent` | Appendix/DiscreteSeries/Positions | PoincareMap:PoincareMap.BesselFunctions.Periods.Positions | PoincareMap..PoincareMap | ○ |  |
| 31 | `DiscreteSeries.IsPosition.trace_eq` | Appendix/DiscreteSeries/Positions | PoincareMap:PoincareMap.BesselFunctions.Periods.Positions | PoincareMap..PoincareMap | ○ |  |
| 32 | `DiscreteSeries.IsPosition.initCols_orthogonal` | Appendix/DiscreteSeries/Positions | PoincareMap:PoincareMap.BesselFunctions.Periods.Positions | PoincareMap..PoincareMap | ○ |  |
| 33 | `DiscreteSeries.formAdjoint_one` | Appendix/DiscreteSeries/Positions | PoincareMap:PoincareMap.BesselFunctions.Periods.Positions | PoincareMap..PoincareMap | ○ |  |
| 34 | `DiscreteSeries.formAdjoint_val` | Appendix/DiscreteSeries/Positions | PoincareMap:PoincareMap.BesselFunctions.Periods.Positions | PoincareMap..PoincareMap | ○ |  |
| 35 | `DiscreteSeries.AreOppositeNodes.strictAnti` | Appendix/DiscreteSeries/StationaryPosition | PoincareMap:PoincareMap.BesselFunctions.Periods.StationaryPosition | PoincareMap..PoincareMap | ○ |  |
| 36 | `DiscreteSeries.IsLaplaceDatum.re_phase_eq_zero` | Appendix/DiscreteSeries/SteepParameters | PoincareMap:PoincareMap.BesselFunctions.Periods.SteepParameters | PoincareMap..PoincareMap | ○ |  |
| 37 | `IsBesselFunction.convolve_of_integrable` | Spanning/Bessel/SchurBound | PoincareMap:PoincareMap.BesselFunctions.SchurBound | Setting..PoincareMap | ○ |  |
| 38 | `Floors.IntegralPlace.IsLargeLatticeData.enorm_integral_extendedBesselChar_eq_enorm_mul` | Spanning/Frames/BesselVector | PoincareMap:PoincareMap.LocalDensities.FinitePlaces.BesselVector | PoincareMap..PoincareMap | ○ |  |
| 39 | `Floors.IntegralPlace.extendedBesselChar_besselU_mul` | Spanning/Frames/BesselVector | PoincareMap:PoincareMap.LocalDensities.FinitePlaces.BesselVector | PoincareMap..PoincareMap | ○ |  |
| 40 | `Floors.IntegralPlace.IsLargeLatticeData.stableProductWeight` | Spanning/Frames/FiniteDepth | PoincareMap:PoincareMap.LocalDensities.FinitePlaces.FiniteDepth | Setting..PoincareMap | ○ |  |
| 41 | `Floors.IntegralPlace.IsLargeLatticeData.modulus_le_inv_of_le_cardQuot` | Spanning/Frames/FiniteShells | PoincareMap:PoincareMap.LocalDensities.FinitePlaces.FiniteShells | Setting..PoincareMap | ○ |  |
| 42 | `Floors.PlaceData.unimodularMeasure` | Spanning/Frames/StandardLevel | PoincareMap:PoincareMap.LocalDensities.FinitePlaces.StandardLevel | PoincareMap..PoincareMap | ○ |  |
| 43 | `Floors.Gauge.positionsOfSize` | Spanning/Frames/Correlations | PoincareMap:PoincareMap.LocalDensities.Places.Correlations | PoincareMap..PoincareMap | ○ |  |
| 44 | `Floors.Gauge.loss_ne_top` | Spanning/Frames/Correlations | PoincareMap:PoincareMap.LocalDensities.Places.Correlations | PoincareMap..PoincareMap | ○ |  |
| 45 | `Floors.Gauge.integral_weight_mul_floorForm_succ` | Spanning/Frames/Densities | PoincareMap:PoincareMap.LocalDensities.Places.Densities | PoincareMap..PoincareMap | ○ |  |
| 46 | `Floors.PlaceData.depth_unipotentBelow_mul` | Spanning/Frames/Depth | PoincareMap:PoincareMap.LocalDensities.Places.Depth | PoincareMap..PoincareMap | ○ |  |
| 47 | `Floors.Gauge.closeBelowLift` | Spanning/Frames/Depth | PoincareMap:PoincareMap.LocalDensities.Places.Depth | Setting..PoincareMap | ○ |  |
| 48 | `Floors.PlaceData.formMajorant_zero_eq` | Spanning/Frames/Gains | PoincareMap:PoincareMap.LocalDensities.Places.Gains | PoincareMap..PoincareMap | ○ |  |
| 49 | `Floors.Gauge.formMajorant_sq_le` | Spanning/Frames/Gains | PoincareMap:PoincareMap.LocalDensities.Places.Gains | PoincareMap..PoincareMap | ○ |  |
| 50 | `Floors.CongrBelow` | Spanning/Frames/Lengths | PoincareMap:PoincareMap.LocalDensities.Places.Lengths | Setting..PoincareMap | ○ |  |
| 51 | `Floors.PlaceData.IsPairingKernel.fixesLeft_weightedSquareSum_and_eq_zero` | Spanning/Frames/OneFrame | PoincareMap:PoincareMap.LocalDensities.Places.OneFrame | PoincareMap..PoincareMap | ○ |  |
| 52 | `Floors.lintegral_weightedSquareIntegral_le_of_lintegral_le` | Spanning/Frames/OneFrame | PoincareMap:PoincareMap.LocalDensities.Places.OneFrame | PoincareMap..PoincareMap | ○ |  |
| 53 | `Floors.PlaceData.IsPairingKernel.pivotL1Norm_sq_le_of_floorMassLe_one` | Spanning/Frames/OneFrame | PoincareMap:PoincareMap.LocalDensities.Places.OneFrame | PoincareMap..PoincareMap | ○ |  |
| 54 | `Floors.PlaceData.ae_partialGroupMeasure_mem` | Spanning/Frames/Levels | PoincareMap:PoincareMap.LocalDensities.Places.PlaceData | PoincareMap..PoincareMap | ○ |  |
| 55 | `Floors.PlaceData.lintegral_weylRatio_mul` | Spanning/Frames/Levels | PoincareMap:PoincareMap.LocalDensities.Places.PlaceData | PoincareMap..PoincareMap | ○ |  |
| 56 | `Floors.PlaceData.gram_inclMatrix_floorIndexEnum` | Spanning/Frames/Levels | PoincareMap:PoincareMap.LocalDensities.Places.PlaceData | PoincareMap..PoincareMap | ○ |  |
| 57 | `Floors.IsCutBessel.norm_floorForm_zero_le` | Spanning/Archimedean/RealBandLimits | PoincareMap:PoincareMap.LocalDensities.RealPlace.RealBandLimits | PoincareMap..PoincareMap | ○ |  |
| 58 | `Floors.sq_lintegral_enorm_inner_le` | Spanning/Archimedean/RealBandLimits | PoincareMap:PoincareMap.LocalDensities.RealPlace.RealBandLimits | Setting..PoincareMap | ○ |  |
| 59 | `Floors.IsCutBessel.partialCorrelationProduct_top_eq` | Spanning/Archimedean/RealBandLimits | PoincareMap:PoincareMap.LocalDensities.RealPlace.RealBandLimits | PoincareMap..PoincareMap | ○ |  |
| 60 | `Floors.lintegral_dualColumnGaussian_inv_besselHaar` | Spanning/Archimedean/RealPlaceGauge | PoincareMap:PoincareMap.LocalDensities.RealPlace.RealPlaceGauge | PoincareMap..PoincareMap | ○ |  |
| 61 | `Floors.RealPlaceSizes.haarRatio` | Spanning/Archimedean/RealPlaceGauge | PoincareMap:PoincareMap.LocalDensities.RealPlace.RealPlaceGauge | PoincareMap..PoincareMap | ○ |  |
| 62 | `Floors.norm_toLp_sq_le` | Spanning/Archimedean/RealPlaceGauge | PoincareMap:PoincareMap.LocalDensities.RealPlace.RealPlaceGauge | Setting..PoincareMap | ○ |  |
| 63 | `Floors.inducedLength_nonneg` | Spanning/Archimedean/RealPlaceGauge | PoincareMap:PoincareMap.LocalDensities.RealPlace.RealPlaceGauge | PoincareMap..PoincareMap | ○ |  |
| 64 | `Floors.RealPlaceSizes.mem_stableProducts_iff` | Spanning/Archimedean/RealPlaceGauge | PoincareMap:PoincareMap.LocalDensities.RealPlace.RealPlaceGauge | PoincareMap..PoincareMap | ○ |  |
| 65 | `Floors.IsCutBessel.headWeight_succ_of_le` | Spanning/Archimedean/RealShells | PoincareMap:PoincareMap.LocalDensities.RealPlace.RealShells | PoincareMap..PoincareMap | ○ |  |
| 66 | `Floors.IsCutBessel.shell_bound_le_dampedPower` | Spanning/Archimedean/RealShells | PoincareMap:PoincareMap.LocalDensities.RealPlace.RealShells | PoincareMap..PoincareMap | ○ |  |
| 67 | `Data.finrank_targetForm_ne_zero` | Spanning/SecondMoment/SpanningTheorem | PoincareMap:PoincareMap.NearIsometry | PoincareMap..PoincareMap | ○ |  |
| 68 | `Data.filling` | Spanning/Unfolding/FillingData | PoincareMap:PoincareMap.PoincareSeries.FillingData | PoincareMap..PoincareMap | ○ |  |
| 69 | `Data.realPlaceSizes` | Spanning/Unfolding/FillingData | PoincareMap:PoincareMap.PoincareSeries.FillingData | PoincareMap..PoincareMap | ○ |  |
| 70 | `Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB` | Spanning/Unfolding/FillingData | PoincareMap:PoincareMap.PoincareSeries.FillingData | YoungDiagram..PoincareMap | ○ |  |
| 71 | `Data.abs_log_prod_unitSphereMass_sub_le` | Spanning/Unfolding/FrameMass | PoincareMap:PoincareMap.PoincareSeries.FrameMass | PoincareMap..PoincareMap | ○ |  |
| 72 | `Data.apply_deltaE_mem_Icc` | Spanning/Unfolding/FrameMass | PoincareMap:PoincareMap.PoincareSeries.FrameMass | NumberTheory..PoincareMap | ○ |  |
| 73 | `Filling.Fits.cutBessel` | Spanning/Unfolding/PoincareSeries | PoincareMap:PoincareMap.PoincareSeries.PoincareSeries | PoincareMap..PoincareMap | ○ |  |
| 74 | `kroneckerPi_mulVec_prod` | Spanning/Unfolding/PoincareSeries | PoincareMap:PoincareMap.PoincareSeries.PoincareSeries | Setting..PoincareMap | ○ |  |
| 75 | `Filling.Fits.tsum_enorm_cutBessel_le` | Spanning/Unfolding/PoincareSeries | PoincareMap:PoincareMap.PoincareSeries.PoincareSeries | PoincareMap..PoincareMap | ○ |  |
| 76 | `Filling.Fits.coe_finiteEquiv_eq_conj` | Spanning/Unfolding/PoincareSeries | PoincareMap:PoincareMap.PoincareSeries.PoincareSeries | PoincareMap..PoincareMap | ○ |  |
| 77 | `Filling.Fits.adelicEquiv_ratEquiv` | Spanning/Unfolding/PoincareSeries | PoincareMap:PoincareMap.PoincareSeries.PoincareSeries | PoincareMap..PoincareMap | ○ |  |
| 78 | `Filling.Fits.classSection` | Spanning/Unfolding/SeriesPeriod | PoincareMap:PoincareMap.PoincareSeries.SeriesPeriod | PoincareMap..PoincareMap | ○ |  |
| 79 | `Filling.Fits.tsum_classCutoff_realHomeomorph` | Spanning/Unfolding/SeriesPeriod | PoincareMap:PoincareMap.PoincareSeries.SeriesPeriod | PoincareMap..PoincareMap | ○ |  |
| 80 | `Filling.Fits.measurable_classWeight` | Spanning/Unfolding/SeriesPeriod | PoincareMap:PoincareMap.PoincareSeries.SeriesPeriod | PoincareMap..PoincareMap | ○ |  |
| 81 | `Filling.Fits.ratEquiv_classUnipotent_mem_besselGroup` | Spanning/Unfolding/SeriesPeriod | PoincareMap:PoincareMap.PoincareSeries.SeriesPeriod | PoincareMap..PoincareMap | ○ |  |
| 82 | `Filling.two_mul_count_exponent_le` | Spanning/RemainingTerms/Count | PoincareMap:PoincareMap.RemainingTerms.Count.Count | Setting..PoincareMap | ○ |  |
| 83 | `Filling.residueBlockLabel_spec` | Spanning/RemainingTerms/Count | PoincareMap:PoincareMap.RemainingTerms.Count.Count | PoincareMap..PoincareMap | ○ |  |
| 84 | `Filling.sum_smul_frameVector_eq` | Spanning/RemainingTerms/FrameCount | PoincareMap:PoincareMap.RemainingTerms.Count.FrameCount | PoincareMap..PoincareMap | ○ |  |
| 85 | `Filling.norm_coeff_le_norm_sum_frameVector` | Spanning/RemainingTerms/FrameCount | PoincareMap:PoincareMap.RemainingTerms.Count.FrameCount | PoincareMap..PoincareMap | ○ |  |
| 86 | `Filling.exists_isIntMatrix_mul_eq_of_col_mem` | Spanning/RemainingTerms/FrameParts | PoincareMap:PoincareMap.RemainingTerms.Count.FrameParts | Setting..PoincareMap | ○ |  |
| 87 | `Filling.isIntMatrix_mul_finAdeleMatrix_inv_smul` | Spanning/RemainingTerms/FrameParts | PoincareMap:PoincareMap.RemainingTerms.Count.FrameParts | PoincareMap..PoincareMap | ○ |  |
| 88 | `_private.New.Spanning.RemainingTerms.FramesOverLattice.0.New.Filling.varrho_add_two_le_b_pow` | Spanning/RemainingTerms/FramesOverLattice | PoincareMap:PoincareMap.RemainingTerms.Count.FramesOverLattice | PoincareMap..PoincareMap | ○ |  |
| 89 | `_private.New.Spanning.RemainingTerms.FramesOverLattice.0.New.Filling.frameTermReduction_spec` | Spanning/RemainingTerms/FramesOverLattice | PoincareMap:PoincareMap.RemainingTerms.Count.FramesOverLattice | PoincareMap..PoincareMap | ○ |  |
| 90 | `Filling.IsFrameSet.encard_range_frameProducts_le` | Spanning/RemainingTerms/FramesOverLattice | PoincareMap:PoincareMap.RemainingTerms.Count.FramesOverLattice | PoincareMap..PoincareMap | ○ |  |
| 91 | `Filling.prod_pairingBoundSq_eq` | Spanning/RemainingTerms/OrbitSize | PoincareMap:PoincareMap.RemainingTerms.Data.OrbitSize | PoincareMap..PoincareMap | ○ |  |
| 92 | `Filling.IsLatticeOfRank.exists_sublatticeBasis_mul` | Spanning/RemainingTerms/Discriminants | PoincareMap:PoincareMap.RemainingTerms.Lattices.Discriminants | PoincareMap..PoincareMap | ○ |  |
| 93 | `Filling.submoduleZeta` | Spanning/RemainingTerms/Discriminants | PoincareMap:PoincareMap.RemainingTerms.Lattices.Discriminants | Setting..PoincareMap | ○ |  |
| 94 | `Filling.exists_det_ne_zero_prod_frameLength_le` | Spanning/RemainingTerms/SiegelLemma | PoincareMap:PoincareMap.RemainingTerms.Lattices.SiegelLemma | PoincareMap..PoincareMap | ○ |  |
| 95 | `Filling.IsKernelExtension.colSpan_fromCols` | Spanning/RemainingTerms/SiegelLemma | PoincareMap:PoincareMap.RemainingTerms.Lattices.SiegelLemma | PoincareMap..PoincareMap | ○ |  |
| 96 | `Filling.LinkSplitting.complCols` | Spanning/RemainingTerms/Cut | PoincareMap:PoincareMap.RemainingTerms.Links.Cut | PoincareMap..PoincareMap | ○ |  |
| 97 | `Filling.IsOrthogonalLift.apply_inl` | Spanning/RemainingTerms/OrthogonalLifts | PoincareMap:PoincareMap.RemainingTerms.Links.OrthogonalLifts | PoincareMap..PoincareMap | ○ |  |
| 98 | `Filling.toRows₂_gram_framePair_isotropicFramePair` | Spanning/RemainingTerms/OrthogonalLifts | PoincareMap:PoincareMap.RemainingTerms.Links.OrthogonalLifts | PoincareMap..PoincareMap | ○ |  |
| 99 | `Filling.IsOrthogonalLift.dual` | Spanning/RemainingTerms/OrthogonalLifts | PoincareMap:PoincareMap.RemainingTerms.Links.OrthogonalLifts | PoincareMap..PoincareMap | ○ |  |
| 100 | `RealPlace.sectionMatrix_mul_frameCols` | Spanning/Bessel/GramSection | PoincareMap:PoincareMap.RemainingTerms.OpenCell.GramSection | PoincareMap..PoincareMap | ○ |  |
| 101 | `RealPlace.norm_inv_sqrt_one_sub_invCorner_mul_le` | Spanning/Bessel/GramSection | PoincareMap:PoincareMap.RemainingTerms.OpenCell.GramSection | PoincareMap..PoincareMap | ○ |  |
| 102 | `RealPlace.one_add_inv_frameGram_inv_top` | Spanning/Bessel/MeanValue | PoincareMap:PoincareMap.RemainingTerms.OpenCell.MeanValue | PoincareMap..PoincareMap | ○ |  |
| 103 | `RealPlace.lintegral_fixerHaar` | Spanning/Bessel/MeanValue | PoincareMap:PoincareMap.RemainingTerms.OpenCell.MeanValue | Setting..PoincareMap | ○ |  |
| 104 | `RealPlace.euclidean_enorm_sq_eq_sum` | Spanning/Bessel/OpenCellBound | PoincareMap:PoincareMap.RemainingTerms.OpenCell.OpenCellBound | Setting..PoincareMap | ○ |  |
| 105 | `lintegral_mul_le_of_frameMatrix_le` | Spanning/Bessel/SobolevBound | PoincareMap:PoincareMap.RemainingTerms.OpenCell.SobolevBound | PoincareMap..PoincareMap | ○ |  |
| 106 | `Shape.fixerBall` | Spanning/Bessel/SobolevBound | PoincareMap:PoincareMap.RemainingTerms.OpenCell.SobolevBound | Setting..PoincareMap | ○ |  |
| 107 | `RealPlace.IsNegativeBasis` | Spanning/RemainingTerms/OneRealPlace | PoincareMap:PoincareMap.RemainingTerms.Schur.OneRealPlace | PoincareMap..PoincareMap | ○ |  |
| 108 | `RealPlace.eq_mul_of_J₁_mul_eq_neg` | Spanning/RemainingTerms/OneRealPlace | PoincareMap:PoincareMap.RemainingTerms.Schur.OneRealPlace | PoincareMap..PoincareMap | ○ |  |
| 109 | `RealPlace.triangularFrameChange` | Spanning/RemainingTerms/OneRealPlace | PoincareMap:PoincareMap.RemainingTerms.Schur.OneRealPlace | PoincareMap..PoincareMap | ○ |  |
| 110 | `Filling.div_tailScale_pow_mul_identitySecondMoment_le_cellRankSecondMoment` | Spanning/RemainingTerms/SchurOrbit | PoincareMap:PoincareMap.RemainingTerms.Schur.SchurOrbit | PoincareMap..PoincareMap | ○ |  |
| 111 | `Filling.IsLatticeTranslate.frameX₀Part_eq` | Spanning/RemainingTerms/SchurOrbit | PoincareMap:PoincareMap.RemainingTerms.Schur.SchurOrbit | PoincareMap..PoincareMap | ○ |  |
| 112 | `Filling.initialIsotropicIndex` | Spanning/RemainingTerms/SchurOrbit | PoincareMap:PoincareMap.RemainingTerms.Schur.SchurOrbit | Setting..PoincareMap | ○ |  |
| 113 | `Filling.enorm_amplitudeSum_le_tsum_fibre` | Spanning/RemainingTerms/Size | PoincareMap:PoincareMap.RemainingTerms.Schur.Size | PoincareMap..PoincareMap | ○ |  |
| 114 | `card_not_primitive_mul_le` | Spanning/MainTerm/BadTypes | PoincareMap:PoincareMap.SecondMoment.BadTypes | PoincareMap..PoincareMap | ○ |  |
| 115 | `Filling.besselTranslate_mul_left` | Spanning/SecondMoment/Moments | PoincareMap:PoincareMap.SecondMoment.Moments | PoincareMap..PoincareMap | ○ |  |
| 116 | `Filling.isotropicRowsIndex_top` | Spanning/Unfolding/BorderedDeterminant | PoincareMap:PoincareMap.Terms.Cells.BorderedDeterminant | PoincareMap..PoincareMap | ○ |  |
| 117 | `Filling.finrank_link_add_finrank_commonIsotropic` | Spanning/Unfolding/Link | PoincareMap:PoincareMap.Terms.Cells.Link | PoincareMap..PoincareMap | ○ |  |
| 118 | `Filling.HasCellRank.normOnePairOccursFrom` | Spanning/Unfolding/Terms | PoincareMap:PoincareMap.Terms.Cells.Terms | PoincareMap..PoincareMap | ○ |  |
| 119 | `Filling.mainSecondMoment_nonneg` | Spanning/Unfolding/Terms | PoincareMap:PoincareMap.Terms.Cells.Terms | PoincareMap..PoincareMap | ○ |  |
| 120 | `Filling.tailScale_pow_mul_identitySecondMoment_le` | Spanning/Unfolding/Terms | PoincareMap:PoincareMap.Terms.Cells.Terms | PoincareMap..PoincareMap | ○ |  |
| 121 | `Filling.two_le_tailScale` | Spanning/Unfolding/Terms | PoincareMap:PoincareMap.Terms.Cells.Terms | PoincareMap..PoincareMap | ○ |  |
| 122 | `Filling.neg_mul_frameImage_mulVec_z_eq` | Spanning/Unfolding/Terms | PoincareMap:PoincareMap.Terms.Cells.Terms | PoincareMap..PoincareMap | ○ |  |
| 123 | `Filling.eq_of_forall_actionAt_eq` | Spanning/Unfolding/Climbing | PoincareMap:PoincareMap.Terms.Contributing.Climbing | PoincareMap..PoincareMap | ○ |  |
| 124 | `Filling.le_genIndex_det_of_le_meetNorm` | Spanning/Unfolding/Climbing | PoincareMap:PoincareMap.Terms.Contributing.Climbing | PoincareMap..PoincareMap | ○ |  |
| 125 | `Filling.mem_framePerp_iff_orthogonal` | Spanning/Unfolding/TermStructure | PoincareMap:PoincareMap.Terms.Contributing.TermStructure | PoincareMap..PoincareMap | ○ |  |
| 126 | `Filling.inv_mulVec_z_eq_of_pairOccursAt` | Spanning/Unfolding/TermStructure | PoincareMap:PoincareMap.Terms.Contributing.TermStructure | PoincareMap..PoincareMap | ○ |  |
| 127 | `Filling.colSpan_framePair` | Spanning/Unfolding/TermStructure | PoincareMap:PoincareMap.Terms.Contributing.TermStructure | PoincareMap..PoincareMap | ○ |  |
| 128 | `Filling.measurePreserving_pi_orbitMeasure` | Spanning/Unfolding/AmplitudeSums | PoincareMap:PoincareMap.Terms.Cutoffs.AmplitudeSums | PoincareMap..PoincareMap | ○ |  |
| 129 | `Filling.coe_isFreeEntry_ne_eStar` | Spanning/Unfolding/CutoffIntegral | PoincareMap:PoincareMap.Terms.Cutoffs.CutoffIntegral | Setting..PoincareMap | ○ |  |
| 130 | `Filling.freeLatticeDomain` | Spanning/Unfolding/CutoffIntegral | PoincareMap:PoincareMap.Terms.Cutoffs.CutoffIntegral | PoincareMap..PoincareMap | ○ |  |
| 131 | `Filling.norm_Φ_sub_mul_norm_basisScale_div_le` | Spanning/Unfolding/Packing | PoincareMap:PoincareMap.Terms.Cutoffs.Packing | PoincareMap..PoincareMap | ○ |  |
| 132 | `Filling.classEichlerRows_spec` | Spanning/Unfolding/ReducedPoints | PoincareMap:PoincareMap.Terms.Cutoffs.ReducedPoints | PoincareMap..PoincareMap | ○ |  |
| 133 | `Filling.classUnipotentApprox_spec` | Spanning/Unfolding/BesselLevelStructure | PoincareMap:PoincareMap.Terms.Setting.BesselLevelStructure | PoincareMap..PoincareMap | ○ |  |
| 134 | `Filling.besselApproxNeighborhood_mem_nhds` | Spanning/Unfolding/BesselLevelStructure | PoincareMap:PoincareMap.Terms.Setting.BesselLevelStructure | PoincareMap..PoincareMap | ○ |  |
| 135 | `_private.New.Spanning.Unfolding.BesselLevelStructure.0.map_besselWord` | Spanning/Unfolding/BesselLevelStructure | PoincareMap:PoincareMap.Terms.Setting.BesselLevelStructure | PoincareMap..PoincareMap | ○ |  |
| 136 | `Filling.selfDualChar_eq_one_of_mem` | Spanning/Unfolding/BesselLevelStructure | PoincareMap:PoincareMap.Terms.Setting.BesselLevelStructure | PoincareMap..PoincareMap | ○ |  |
| 137 | `Filling.instIsHermitianUnitMiddleIndexRatMiddle` | Spanning/Unfolding/BesselLevelStructure | PoincareMap:PoincareMap.Terms.Setting.BesselLevelStructure | PoincareMap..PoincareMap | ○ |  |
| 138 | `Filling.measurableSet_boxedPoints` | Spanning/RemainingTerms/Box | PoincareMap:PoincareMap.Terms.Setting.Box | PoincareMap..PoincareMap | ○ |  |
| 139 | `Filling.norm_basisScale_div_le_one` | Spanning/Unfolding/Box | PoincareMap:PoincareMap.Terms.Setting.Box | PoincareMap..PoincareMap | ○ |  |
| 140 | `Filling.isMulLeftInvariant_haar_inv` | Spanning/MainTerm/FillingLevel | PoincareMap:PoincareMap.Terms.Setting.FillingLevel | PoincareMap..PoincareMap | ○ |  |
| 141 | `Filling.mem_chosenPlacesAndConj` | Spanning/MainTerm/FixedLines | PoincareMap:PoincareMap.Terms.Setting.FillingLevel | PoincareMap..PoincareMap | ○ |  |
| 142 | `Filling.charOnPlaces_evalPlaces` | Spanning/MainTerm/GlobalSieve | PoincareMap:PoincareMap.Terms.Setting.FillingLevel | PoincareMap..PoincareMap | ○ |  |
| 143 | `Filling.BesselCoord` | Spanning/Unfolding/Setup | PoincareMap:PoincareMap.Terms.Setting.Setup | PoincareMap..PoincareMap | ○ |  |
| 144 | `Filling.k_le_f` | Spanning/Unfolding/Setup | PoincareMap:PoincareMap.Terms.Setting.Setup | PoincareMap..PoincareMap | ○ |  |
| 145 | `Filling` | Spanning/Unfolding/Setup | PoincareMap:PoincareMap.Terms.Setting.Setup | PoincareMap..PoincareMap | ○ |  |
| 146 | `Filling.isLevel_sourceLevel` | Spanning/Unfolding/Setup | PoincareMap:PoincareMap.Terms.Setting.Setup | PoincareMap..PoincareMap | ○ |  |
| 147 | `Filling.IsResidueDomain.add_mem_spec` | Spanning/Unfolding/Setup | PoincareMap:PoincareMap.Terms.Setting.Setup | PoincareMap..PoincareMap | ○ |  |
| 148 | `Filling.deltaE` | Spanning/Unfolding/Setup | PoincareMap:PoincareMap.Terms.Setting.Setup | PoincareMap..PoincareMap | ○ |  |
| 149 | `Filling.unipotentCovolume_pos` | Spanning/Unfolding/Setup | PoincareMap:PoincareMap.Terms.Setting.Setup | PoincareMap..PoincareMap | ○ |  |
| 150 | `Filling.classFixerCutoff` | Spanning/Unfolding/Setup | PoincareMap:PoincareMap.Terms.Setting.Setup | PoincareMap..PoincareMap | ○ |  |

### 10.4 Spanning から無作為に 60（○ 58、△ 2）

| # | 宣言 | 今のファイル | 案（まとまり：ファイル） | 置ける範囲 | 判定 | 注 |
|---:|---|---|---|---|:-:|---|
| 1 | `finrank_biSup_range_le` | Spanning/SecondMoment/FewTranslates | Spanning:Spanning.Abstract.FewTranslates | Spanning..Spanning | ○ |  |
| 2 | `Floors.Place.normFiberMeasure` | Spanning/Frames/FiberMeasures | Spanning:Spanning.LocalDensities.FinitePlaces.FiberMeasures | Setting..Spanning | ○ |  |
| 3 | `Floors.HyperbolicBasis.measurePreserving_inclMatrix_flatChart` | Spanning/Frames/FiberMeasures | Spanning:Spanning.LocalDensities.FinitePlaces.FiberMeasures | Setting..Spanning | ○ |  |
| 4 | `Floors.IntegralPlace.normFiberMeasure_eq_map_flatChart` | Spanning/Frames/FiberMeasures | Spanning:Spanning.LocalDensities.FinitePlaces.FiberMeasures | Spanning..Spanning | ○ |  |
| 5 | `Floors.flatChart_comp_sumAssoc` | Spanning/Frames/FiberMeasures | Spanning:Spanning.LocalDensities.FinitePlaces.FiberMeasures | Spanning..Spanning | ○ |  |
| 6 | `Floors.sum_sum_mul_integral_nonneg` | Spanning/Frames/TopCorrelation | Spanning:Spanning.LocalDensities.FinitePlaces.TopCorrelation | Spanning..Spanning | ○ |  |
| 7 | `Floors.PlaceData.scaledOrbitalIntegral` | Spanning/Frames/TopCorrelation | Spanning:Spanning.LocalDensities.FinitePlaces.TopCorrelation | PoincareMap..Spanning | ○ |  |
| 8 | `Floors.IntegralPlace.IsLargeLatticeData.integrable_inner_scaledOrbitalIntegral` | Spanning/Frames/TopCorrelation | Spanning:Spanning.LocalDensities.FinitePlaces.TopCorrelation | Spanning..Spanning | ○ |  |
| 9 | `Floors.IntegralPlace.IsLargeLatticeData.scaledOrbitalSupport_spec` | Spanning/Frames/TopCorrelation | Spanning:Spanning.LocalDensities.FinitePlaces.TopCorrelation | Spanning..Spanning | ○ |  |
| 10 | `Floors.besselOrbitalIntegral_congr` | Spanning/Frames/TopCorrelation | Spanning:Spanning.LocalDensities.FinitePlaces.TopCorrelation | Spanning..Spanning | ○ |  |
| 11 | `Floors.PlaceData.besselVector_mul_left` | Spanning/Frames/TopCorrelation | Spanning:Spanning.LocalDensities.FinitePlaces.TopCorrelation | Spanning..Spanning | △ | besselVector（PM の BesselVector）の直接の補題。_apply・continuous_・_mul_right と 4 個まとめて PM/…/BesselVector へ移せる（確認済み） |
| 12 | `Floors.IntegralPlace.IsLargeLatticeData.orbitPointSection` | Spanning/Frames/TopFloor | Spanning:Spanning.LocalDensities.FinitePlaces.TopFloor | Setting..Spanning | ○ |  |
| 13 | `Floors.IntegralPlace.IsLargeLatticeData.fiberPairingSupport_spec` | Spanning/Frames/TopFloor | Spanning:Spanning.LocalDensities.FinitePlaces.TopFloor | Spanning..Spanning | ○ |  |
| 14 | `Floors.IntegralPlace.IsLargeLatticeData.fiberPairingStepScale_of_mem` | Spanning/Frames/TopFloor | Spanning:Spanning.LocalDensities.FinitePlaces.TopFloor | Spanning..Spanning | ○ |  |
| 15 | `Floors.IntegralPlace.IsLargeLatticeData.orbitPointSection_spec` | Spanning/Frames/TopFloor | Spanning:Spanning.LocalDensities.FinitePlaces.TopFloor | Spanning..Spanning | ○ |  |
| 16 | `Floors.PlaceData.sum_lastEntryDensity_eq` | Spanning/Frames/TopFloor | Spanning:Spanning.LocalDensities.FinitePlaces.TopFloor | Spanning..Spanning | ○ |  |
| 17 | `Floors.IntegralPlace.IsLargeLatticeData.fiberPairingMultipliers_mem_nhds` | Spanning/Frames/TopFloor | Spanning:Spanning.LocalDensities.FinitePlaces.TopFloor | Spanning..Spanning | ○ |  |
| 18 | `Floors.IntegralPlace.IsLargeLatticeData.two_le_card` | Spanning/Frames/TopFloor | Spanning:Spanning.LocalDensities.FinitePlaces.TopFloor | PoincareMap..Spanning | ○ |  |
| 19 | `Filling.integralOffPlaces_spec` | Spanning/MainTerm/FillingLevel | Spanning:Spanning.MainTerm.CosetAmplitude | Spanning..Spanning | ○ |  |
| 20 | `Filling.ratToInf_weylElem_mul` | Spanning/MainTerm/FillingLevel | Spanning:Spanning.MainTerm.CosetAmplitude | Spanning..Spanning | ○ |  |
| 21 | `Filling.integralFrameMinor_spec` | Spanning/MainTerm/EnergyEstimate | Spanning:Spanning.MainTerm.EnergyEstimate | Spanning..Spanning | ○ |  |
| 22 | `Filling.one_add_pow_six_mul_add_pow_ten_le_one_add_pow_four` | Spanning/MainTerm/EnergyEstimate | Spanning:Spanning.MainTerm.EnergyEstimate | Setting..Spanning | ○ |  |
| 23 | `Filling.sum_norm_sum_cosetAmplitude_sq_le` | Spanning/MainTerm/EnergyEstimate | Spanning:Spanning.MainTerm.EnergyEstimate | Spanning..Spanning | ○ |  |
| 24 | `Filling.gramScalar_mul_headDensity` | Spanning/MainTerm/EnergyEstimate | Spanning:Spanning.MainTerm.EnergyEstimate | Spanning..Spanning | ○ |  |
| 25 | `Filling.v_ideleM_lt_one` | Spanning/MainTerm/FixedLines | Spanning:Spanning.MainTerm.FixedLines | PoincareMap..Spanning | ○ |  |
| 26 | `Filling.charOnPlaces_eq_prod_fibers` | Spanning/MainTerm/FixedLines | Spanning:Spanning.MainTerm.FixedLines | Spanning..Spanning | ○ |  |
| 27 | `Filling.index_comap_vectorFixer` | Spanning/MainTerm/FixedLines | Spanning:Spanning.MainTerm.FixedLines | PoincareMap..Spanning | ○ |  |
| 28 | `Filling.toFibers` | Spanning/MainTerm/FixedLines | Spanning:Spanning.MainTerm.FixedLines | Spanning..Spanning | ○ |  |
| 29 | `Filling.IsFillingData.reduction_eq_one` | Spanning/MainTerm/FixedLines | Spanning:Spanning.MainTerm.FixedLines | Spanning..Spanning | ○ |  |
| 30 | `_private.New.Spanning.MainTerm.FixedLines.0.New.Filling.conjugatePlaceBlock?_star` | Spanning/MainTerm/FixedLines | Spanning:Spanning.MainTerm.FixedLines | Spanning..Spanning | ○ |  |
| 31 | `denominatorCosetSubgroup_index` | Spanning/MainTerm/Frequencies | Spanning:Spanning.MainTerm.Frequencies | Spanning..Spanning | ○ |  |
| 32 | `sum_coset_weight_le` | Spanning/MainTerm/Frequencies | Spanning:Spanning.MainTerm.Frequencies | Spanning..Spanning | ○ |  |
| 33 | `squareIndex` | Spanning/MainTerm/Frequencies | Spanning:Spanning.MainTerm.Frequencies | Setting..Spanning | ○ |  |
| 34 | `denominatorCosetLabel` | Spanning/MainTerm/Frequencies | Spanning:Spanning.MainTerm.Frequencies | Spanning..Spanning | ○ |  |
| 35 | `integralDenominatorMul_spec` | Spanning/MainTerm/Frequencies | Spanning:Spanning.MainTerm.Frequencies | Spanning..Spanning | ○ |  |
| 36 | `mem_denominator` | Spanning/MainTerm/Frequencies | Spanning:Spanning.MainTerm.Frequencies | Spanning..Spanning | ○ |  |
| 37 | `Filling.densitySum_le` | Spanning/MainTerm/GlobalSieve | Spanning:Spanning.MainTerm.GlobalSieve | Spanning..Spanning | ○ |  |
| 38 | `Filling.prod_max_inv_norm_mul_sqrt_genIndex_le` | Spanning/MainTerm/GlobalSieve | Spanning:Spanning.MainTerm.GlobalSieve | Setting..Spanning | ○ |  |
| 39 | `Filling.BoundsDecay` | Spanning/MainTerm/GlobalSieve | Spanning:Spanning.MainTerm.GlobalSieve | Spanning..Spanning | ○ |  |
| 40 | `Filling.GlobalHead` | Spanning/MainTerm/GlobalSieve | Spanning:Spanning.MainTerm.GlobalSieve | Setting..Spanning | ○ |  |
| 41 | `Filling.frequencyDecay` | Spanning/MainTerm/GlobalSieve | Spanning:Spanning.MainTerm.GlobalSieve | PoincareMap..Spanning | ○ |  |
| 42 | `Filling.poissonConst` | Spanning/MainTerm/GlobalSieve | Spanning:Spanning.MainTerm.GlobalSieve | PoincareMap..Spanning | ○ |  |
| 43 | `Filling.extendToAdeles_sub_adeleOfLocal_add` | Spanning/MainTerm/GlobalSieve | Spanning:Spanning.MainTerm.GlobalSieve | Spanning..Spanning | ○ |  |
| 44 | `Filling.mem_termsOfLink_bigCell` | Spanning/MainTerm/GlobalToLocal | Spanning:Spanning.MainTerm.GlobalToLocal | PoincareMap..Spanning | ○ |  |
| 45 | `Filling.orbitPoint_top_translateByClassReps_inv` | Spanning/MainTerm/GlobalToLocal | Spanning:Spanning.MainTerm.GlobalToLocal | PoincareMap..Spanning | ○ |  |
| 46 | `Filling.IsFillingData.mem_termsOver_iff` | Spanning/MainTerm/GlobalToLocal | Spanning:Spanning.MainTerm.GlobalToLocal | PoincareMap..Spanning | ○ |  |
| 47 | `Filling.IsFillingData.modulus_levelUnit` | Spanning/MainTerm/GlobalToLocal | Spanning:Spanning.MainTerm.GlobalToLocal | Spanning..Spanning | ○ |  |
| 48 | `Filling.IsFillingData.extendedBesselChar_toPlaces_translateByClassReps` | Spanning/MainTerm/GlobalToLocal | Spanning:Spanning.MainTerm.GlobalToLocal | PoincareMap..Spanning | ○ |  |
| 49 | `Filling.NamesLink.frameProducts_top_top` | Spanning/MainTerm/GlobalToLocal | Spanning:Spanning.MainTerm.GlobalToLocal | Spanning..Spanning | ○ |  |
| 50 | `Floors.PlaceData.tsum_extendedBesselChar_mul_star_extendedBesselChar` | Spanning/MainTerm/KloostermanSum | Spanning:Spanning.MainTerm.KloostermanSum | Spanning..Spanning | ○ |  |
| 51 | `Floors.PlaceData.unipotentCoset` | Spanning/MainTerm/KloostermanSum | Spanning:Spanning.MainTerm.KloostermanSum | Spanning..Spanning | ○ |  |
| 52 | `Filling.localMultiplier_mem` | Spanning/MainTerm/SiegelTopBound | Spanning:Spanning.MainTerm.SiegelTopBound | Spanning..Spanning | ○ |  |
| 53 | `Filling.piNAt_mul_star` | Spanning/MainTerm/SiegelTopBound | Spanning:Spanning.MainTerm.SiegelTopBound | Spanning..Spanning | ○ |  |
| 54 | `Filling.localFrequency_adelicFrequency_add` | Spanning/MainTerm/SiegelTopBound | Spanning:Spanning.MainTerm.SiegelTopBound | Spanning..Spanning | ○ |  |
| 55 | `Filling.siegel_constant_eq` | Spanning/MainTerm/SiegelTopBound | Spanning:Spanning.MainTerm.SiegelTopBound | Spanning..Spanning | ○ |  |
| 56 | `Filling.IsFillingData.sum_sq_norm_sum_cosetAmplitude_le_headSumNormSq` | Spanning/MainTerm/SiegelTopBound | Spanning:Spanning.MainTerm.SiegelTopBound | Spanning..Spanning | ○ |  |
| 57 | `Filling.sum_secondMoment_inScalarCoset_le` | Spanning/SecondMoment/MomentBounds | Spanning:Spanning.SecondMoment.MomentBounds | Spanning..Spanning | ○ |  |
| 58 | `Filling.card_inScalarCoset_le` | Spanning/SecondMoment/MomentBounds | Spanning:Spanning.SecondMoment.MomentBounds | PoincareMap..Spanning | ○ |  |
| 59 | `Filling.sum_secondMoment_le` | Spanning/SecondMoment/MomentBounds | Spanning:Spanning.SecondMoment.MomentBounds | Spanning..Spanning | ○ |  |
| 60 | `Data.comap_scaledPoincare_eq_comap_goodPoincare` | Spanning/SecondMoment/SpanningTheorem | Spanning:Spanning.SecondMoment.SpanningTheorem | PoincareMap..Spanning | △ | PM の二つの定義 scaledPoincare と goodPoincare の比較。PM/NearIsometry の goodPoincare の隣に置ける |

### 10.5 そのほかから無作為に 110（○ 106、△ 4）

| # | 宣言 | 今のファイル | 案（まとまり：ファイル） | 置ける範囲 | 判定 | 注 |
|---:|---|---|---|---|:-:|---|
| 1 | `Data.commute_heckeAlgebra_principalRep` | Determinant/Multiplicities/HeckeEigensystems | AutomorphicForm:AutomorphicForm.HeckeEigensystems | AutomorphicForm..AutomorphicForm | ○ |  |
| 2 | `Data.heckeProjection` | Determinant/Multiplicities/HeckeEigensystems | AutomorphicForm:AutomorphicForm.HeckeEigensystems | AutomorphicForm..AutomorphicForm | ○ |  |
| 3 | `Data.levelY` | UpperBound/Objects/Rows | AutomorphicForm:AutomorphicForm.Levels | AutomorphicForm..AutomorphicForm | ○ |  |
| 4 | `Data.untwistedModulus` | OneLift/ExchangeData | AutomorphicForm:AutomorphicForm.Levels | AutomorphicForm..AutomorphicForm | ○ |  |
| 5 | `Data.places_twistModulus` | OneLift/ExchangeData | AutomorphicForm:AutomorphicForm.Levels | AutomorphicForm..AutomorphicForm | ○ |  |
| 6 | `Data.isStd_spaceY_last` | UpperBound/Objects/Rows | AutomorphicForm:AutomorphicForm.Spaces | AutomorphicForm..ThetaLift | ○ |  |
| 7 | `Parameters.exists_isThetaProduct_cmCurve` | Derivatives/Vacuum/IntegralVacuum | ThetaFunction:Derivatives.Vacuum.IntegralVacuum | ThetaFunction..Main | ○ |  |
| 8 | `Parameters.norm_gal_torsion_value_le` | Derivatives/Vacuum/IntegralVacuum | ThetaFunction:Derivatives.Vacuum.IntegralVacuum | Setting..ThetaFunction | ○ |  |
| 9 | `CMLattice.derivative_negLogTheta_mem_jetRing` | Derivatives/Vacuum/JetIntegrality | JetEstimates:Derivatives.Vacuum.JetIntegrality | JetEstimates..JetEstimates | ○ |  |
| 10 | `Exchange.poincareKernel` | Determinant/AuxiliaryForms/DeepLevelPoincarePeriod | LowerBound:Determinant.AuxiliaryForms.DeepLevelPoincarePeriod | Setting..LowerBound | ○ |  |
| 11 | `Space.rationalLineLastColumn` | Determinant/AuxiliaryForms/DeepLevelPoincarePeriod | LowerBound:Determinant.AuxiliaryForms.DeepLevelPoincarePeriod | LowerBound..LowerBound | ○ |  |
| 12 | `Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant` | Determinant/Chain/NormOfChain | LowerBound:Determinant.Chain.NormOfChain | LowerBound..LowerBound | ○ |  |
| 13 | `Data.isRamifiedRatio_of_mem_sigma` | Determinant/Chain/NormOfChain | LowerBound:Determinant.Chain.NormOfChain | LowerBound..LowerBound | ○ |  |
| 14 | `Data.hasSum_rescaled_rallisTerm` | Determinant/Multiplicities/EqualMultiplicities | LowerBound:Determinant.Multiplicities.EqualMultiplicities | ThetaLift..LowerBound | ○ |  |
| 15 | `Data.pairingCosetSum_mem` | Determinant/Multiplicities/EqualMultiplicities | LowerBound:Determinant.Multiplicities.EqualMultiplicities | LowerBound..LowerBound | ○ |  |
| 16 | `Rows.stackedDet` | OneLift/ExchangeData | Exchange:Exchange.DeterminantProducts | Setting..Exchange | ○ |  |
| 17 | `Rows.twoSidedSubst_firstColsCoord` | OneLift/ComparisonOperator/DeterminantProducts | Exchange:Exchange.DeterminantProducts | Exchange..LowerBound | ○ |  |
| 18 | `Exchange.pairWeil_inv_localDatum` | Determinant/Exchange/EquivariantDifference | Exchange:Exchange.EquivariantDifference | Exchange..Exchange | ○ |  |
| 19 | `Exchange.standardFrameDeterminantPoly` | OneLift/ComparisonOperator/ExplicitMatching | Exchange:Exchange.ExplicitMatching | Exchange..Exchange | ○ |  |
| 20 | `Exchange.posBlockEmb_mem_blockDiagAlg` | OneLift/ComparisonOperator/ExplicitMatching | Exchange:Exchange.ExplicitMatching | Exchange..Exchange | ○ |  |
| 21 | `Exchange.signedBlockDeterminantPoly_of_isEmpty` | OneLift/ComparisonOperator/ExplicitMatching | Exchange:Exchange.ExplicitMatching | Exchange..Exchange | ○ |  |
| 22 | `Exchange.centreCoeff_eq_mul_of_isPeriodIdentity` | Determinant/Exchange/LargeTriple | Exchange:Exchange.LargeTriple | Exchange..Exchange | ○ |  |
| 23 | `Exchange.exists_blockSumOne_mul_mem_stdLevel` | Determinant/Exchange/LargeTriple | Exchange:Exchange.LargeTriple | Exchange..Exchange | ○ |  |
| 24 | `Exchange.mem_sameSectionPairs_iff` | Determinant/Exchange/MatchingPartners | Exchange:Exchange.MatchingPartners | Exchange..Exchange | ○ |  |
| 25 | `Exchange.localSection` | Determinant/Exchange/MatchingPartners | Exchange:Exchange.MatchingPartners | Exchange..Exchange | ○ |  |
| 26 | `Exchange.lineRotation` | Determinant/Exchange/NegativeIndices | Exchange:Exchange.NegativeIndices | Exchange..Exchange | ○ |  |
| 27 | `Exchange.realSlice_eq_slice_placeMatrices_symm` | Determinant/Exchange/RealVectors | Exchange:Exchange.RealVectors | Exchange..Exchange | ○ |  |
| 28 | `Exchange.IsWittBump.contDiff_unitary` | Determinant/Exchange/RealVectors | Exchange:Exchange.RealVectors | Exchange..Exchange | ○ |  |
| 29 | `Exchange.gram_signMatrix_fromRows_one_zero` | Determinant/Exchange/RealVectors | Exchange:Exchange.RealVectors | Setting..Exchange | ○ |  |
| 30 | `Exchange.isSchwartzVector_removePlaneVector` | Determinant/Exchange/RemovingPlanes | Exchange:Exchange.RemovingPlanes | Exchange..Exchange | ○ |  |
| 31 | `Exchange.exists_planeExchange_size` | Determinant/Exchange/RemovingPlanes | Exchange:Exchange.RemovingPlanes | Exchange..Exchange | ○ |  |
| 32 | `Exchange.realSlice_zero_congr` | Determinant/Exchange/RemovingPlanes | Exchange:Exchange.RemovingPlanes | Setting..Exchange | ○ |  |
| 33 | `Exchange.ramifiedThetaIntegral` | Determinant/Exchange/Setup | Exchange:Exchange.Setup | Setting..Exchange | ○ |  |
| 34 | `Exchange.IsEquivariantLift.partialMeanLinearForm` | Determinant/Exchange/StableSpacesStandardData | Exchange:Exchange.StableSpacesStandardData | Setting..Exchange | ○ |  |
| 35 | `Exchange.IsEquivariantLift.partialMean_shear` | Determinant/Exchange/StableSpacesStandardData | Exchange:Exchange.StableSpacesStandardData | Setting..Exchange | ○ |  |
| 36 | `Data.Twist.toAutChar_one` | Determinant/Twist/FitTwists | NumberTheory:Foundation.Fields.LevelAndTwists | NumberTheory..NumberTheory | ○ |  |
| 37 | `Data.chosenGL` | Foundation/Objects/LabelsAndIndexTypes | YoungDiagram:Foundation.Objects.LabelsAndIndexTypes | YoungDiagram..AutomorphicForm | △ | 既存の規則（LabelsAndIndexTypes → YoungDiagram）による。中身は剰余体の GL の積で、ヤング図形ではない。今回の範囲外 |
| 38 | `Data.e₀` | Foundation/Objects/LabelsAndIndexTypes | YoungDiagram:Foundation.Objects.LabelsAndIndexTypes | YoungDiagram..YoungDiagram | △ | 同上。良い部分への射影の冪等元 |
| 39 | `Data.X` | Foundation/Objects/LabelsAndIndexTypes | YoungDiagram:Foundation.Objects.LabelsAndIndexTypes | YoungDiagram..YoungDiagram | ○ |  |
| 40 | `decEqBlockIndex` | Foundation/Objects/LabelsAndIndexTypes | YoungDiagram:Foundation.Objects.LabelsAndIndexTypes | YoungDiagram..YoungDiagram | ○ |  |
| 41 | `Data.m_eq_two_mul_varrho_add_two` | UpperBound/Objects/Columns | YoungDiagram:Foundation.Objects.LabelsAndIndexTypes | YoungDiagram..YoungDiagram | ○ |  |
| 42 | `sum_classPoints_succ` | Foundation/Objects/LiftChains | ThetaLift:Foundation.Objects.LiftChains | ThetaLift..ThetaLift | ○ |  |
| 43 | `kernelProduct_induction` | Foundation/Objects/LiftChains | ThetaLift:Foundation.Objects.LiftChains | ThetaLift..ThetaLift | ○ |  |
| 44 | `IsSplitLevel.LiftLaw.inclGL_lastColDatum` | Foundation/Objects/LiftLawsModuloN | ThetaLift:Foundation.Objects.LiftLawsModuloN | ThetaLift..ThetaLift | ○ |  |
| 45 | `IsSplitLevel.gluedDatum_eq_sum` | Foundation/Objects/LiftLawsModuloN | ThetaLift:Foundation.Objects.LiftLawsModuloN | ThetaLift..ThetaLift | ○ |  |
| 46 | `IsSplitLevel.lastRowColGL_smul_lastBasisVector` | Foundation/Objects/LiftLawsModuloN | ThetaLift:Foundation.Objects.LiftLawsModuloN | ThetaLift..ThetaLift | ○ |  |
| 47 | `Data.regularDenominatorBound` | Determinant/Twist/FitTwists | GoodTwists:GoodTwists.Statement | GoodTwists..GoodTwists | ○ |  |
| 48 | `Parameters.IsLargeScale.q₂_sq_le` | Reduction/Data/Existence | NumberTheory:NumberTheory.Fields.DataExistence | NumberTheory..NumberTheory | ○ |  |
| 49 | `AdmissibleFieldBounds.constantBound_le` | Reduction/Data/Existence | NumberTheory:NumberTheory.Fields.DataExistence | NumberTheory..NumberTheory | ○ |  |
| 50 | `lowerPowerExponent_spec` | Reduction/Data/Existence | NumberTheory:NumberTheory.Fields.DataExistence | NumberTheory..NumberTheory | ○ |  |
| 51 | `Parameters.IsLargeScale.pow_le` | Reduction/Data/Existence | NumberTheory:NumberTheory.Fields.DataExistence | NumberTheory..NumberTheory | ○ |  |
| 52 | `Data.norm_mul_modKernelStdSpace_twistedChiMPow_le_one` | OneLift/ComparisonOperator/FirstFactors | LowerBound:OneLift.ComparisonOperator.FirstFactors | LowerBound..LowerBound | ○ |  |
| 53 | `Data.weylGauge_stdClassSum_stdClassSum_le_one` | OneLift/ComparisonOperator/FirstFactors | LowerBound:OneLift.ComparisonOperator.FirstFactors | LowerBound..LowerBound | ○ |  |
| 54 | `Rows.mul_stdClassSum_eq_integral_mul_modKernel` | OneLift/ComparisonOperator/OneExchange | LowerBound:OneLift.ComparisonOperator.OneExchange | LowerBound..LowerBound | ○ |  |
| 55 | `Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn` | OneLift/ComparisonOperator/ThreeExchanges | LowerBound:OneLift.ComparisonOperator.ThreeExchanges | LowerBound..LowerBound | ○ |  |
| 56 | `Data.matchedPoly_constantRows` | OneLift/ComparisonOperator/ThreeExchanges | LowerBound:OneLift.ComparisonOperator.ThreeExchanges | LowerBound..LowerBound | ○ |  |
| 57 | `staircaseWeight_of_eq_one` | OneLift/ExchangeData | LowerBound:OneLift.ExchangeData | Setting..LowerBound | ○ |  |
| 58 | `Data.conjHolomorphicWeight` | OneLift/ExchangeData | LowerBound:OneLift.ExchangeData | YoungDiagram..LowerBound | ○ |  |
| 59 | `Data.carrierChar_hasWeight` | OneLift/ExchangeData | LowerBound:OneLift.ExchangeData | LowerBound..LowerBound | ○ |  |
| 60 | `Data.card_detIndex_add_firstFactorCharExp` | OneLift/ExchangeData | LowerBound:OneLift.ExchangeData | LowerBound..LowerBound | ○ |  |
| 61 | `DescentPair.cosetIndicator_leftMul_inv` | OneLift/FalseLifts/BottomOfTower | LowerBound:OneLift.FalseLifts.BottomOfTower | LowerBound..LowerBound | ○ |  |
| 62 | `DescentPair.HyperplaneSumsAnnihilate` | OneLift/FalseLifts/BottomOfTower | LowerBound:OneLift.FalseLifts.BottomOfTower | ThetaLift..LowerBound | ○ |  |
| 63 | `IsAnnihilatingRow.residue_ne_zero` | OneLift/FalseLifts/BottomOfTower | LowerBound:OneLift.FalseLifts.BottomOfTower | LowerBound..LowerBound | ○ |  |
| 64 | `DescentPair.residueDatum_of_eq_map` | OneLift/FalseLifts/BottomOfTower | LowerBound:OneLift.FalseLifts.BottomOfTower | LowerBound..LowerBound | ○ |  |
| 65 | `IsSchwartzBruhat.eventually_const` | OneLift/FalseLifts/BottomOfTower | LowerBound:OneLift.FalseLifts.BottomOfTower | LowerBound..LowerBound | ○ |  |
| 66 | `Data.CriticalPair.exists_norm_map_inner_jetScaledPairLift_eq_mul` | OneLift/HeckeValues/AlgebraicPartSize | JetEstimates:OneLift.HeckeValues.AlgebraicPartSize | JetEstimates..JetEstimates | ○ |  |
| 67 | `LValueData.centralRep_mem_range_groupAlgAction` | OneLift/HeckeValues/CentralAction | ThetaLift:OneLift.HeckeValues.CentralAction | ThetaLift..ThetaLift | ○ |  |
| 68 | `LValueData.normalizedCentralOp_inv_mem_integralForm` | OneLift/HeckeValues/CentralAction | ThetaLift:OneLift.HeckeValues.CentralAction | ThetaLift..ThetaLift | ○ |  |
| 69 | `LValueData.theta_pairThetaKernel_omega_fockDatum` | OneLift/HeckeValues/CharacterLift | ThetaLift:OneLift.HeckeValues.CharacterLift | ThetaLift..ThetaLift | ○ |  |
| 70 | `nonempty_unit_embedding` | OneLift/HeckeValues/CharacterLift | ThetaLift:OneLift.HeckeValues.CharacterLift | Setting..ThetaLift | ○ |  |
| 71 | `LValueData.schurJet_jetSeries_eq_kernelForm` | OneLift/HeckeValues/CharacterLift | ThetaLift:OneLift.HeckeValues.CharacterLift | ThetaLift..JetEstimates | ○ |  |
| 72 | `Data.heckeRatioSign` | OneLift/HeckeValues/TwistedValueHeights | LowerBound:OneLift.HeckeValues.TwistedValueHeights | LowerBound..LowerBound | ○ |  |
| 73 | `Data.inner_pointForm_kernelForm` | OneLift/HeckeValues/TwistedValueHeights | LowerBound:OneLift.HeckeValues.TwistedValueHeights | LowerBound..LowerBound | ○ |  |
| 74 | `Data.exp_logB` | Reduction/Data/AdmissibleData | Setting:Reduction.Data.AdmissibleData | Setting..Setting | ○ |  |
| 75 | `Data.b` | Reduction/Data/AdmissibleData | Setting:Reduction.Data.AdmissibleData | Setting..Setting | ○ |  |
| 76 | `Data.n` | Reduction/Data/AdmissibleData | Setting:Reduction.Data.AdmissibleData | Setting..Setting | ○ |  |
| 77 | `Parameters.cmCurve` | Derivatives/FormalGroup/CMCurve | Setting:Setting.CMConstants | Setting..Setting | ○ |  |
| 78 | `inclMatrix_apply_of_notMem_range` | OneLift/FalseLifts/BottomOfTower | ThetaLift:ThetaLift.Descent.ChosenGLRep | Setting..ThetaLift | ○ |  |
| 79 | `DescentPair.smul_chosenGLRep_eq_apply_of_triangular` | OneLift/FalseLifts/BottomOfTower | ThetaLift:ThetaLift.Descent.ChosenGLRep | ThetaLift..GoodTwists | ○ |  |
| 80 | `DescentPair.orthogonal_range_heckePolyOnForms_le_ker` | OneLift/TestedForms | ThetaLift:ThetaLift.Descent.FalseLifts | ThetaLift..ThetaLift | ○ |  |
| 81 | `DescentPair.innerAt_groupAlgAction` | OneLift/TestedForms | ThetaLift:ThetaLift.Descent.FalseLifts | ThetaLift..ThetaLift | ○ |  |
| 82 | `Rows.inner_eq_stdClassSum_gramForm` | OneLift/TestedForms | ThetaLift:ThetaLift.Descent.PointForms | ThetaLift..ThetaLift | ○ |  |
| 83 | `Data.CriticalPair.ratio_eq_algPart_div` | OneLift/TwistRatios/TwistedRatio | ThetaLift:ThetaLift.PairLifts.AlgebraicPart | ThetaLift..ThetaLift | ○ |  |
| 84 | `Data.weylNormSq_restrictToY_le` | UpperBound/Divisibility/ChainValuation | UpperBound:UpperBound.Divisibility.ChainValuation | ThetaLift..UpperBound | ○ |  |
| 85 | `Data.heckeScalingExponent` | UpperBound/Divisibility/MarkedPrimes | UpperBound:UpperBound.Divisibility.MarkedPrimes | UpperBound..UpperBound | ○ |  |
| 86 | `Data.placesInducingConj` | UpperBound/Divisibility/MarkedPrimes | UpperBound:UpperBound.Divisibility.MarkedPrimes | UpperBound..UpperBound | ○ |  |
| 87 | `Data.IsMarked.neg_pow_mul_mem_placesInducingConj_iff` | UpperBound/Divisibility/MarkedPrimes | UpperBound:UpperBound.Divisibility.MarkedPrimes | UpperBound..UpperBound | ○ |  |
| 88 | `Data.IsExceptional.hasExceptionalOrbits` | UpperBound/Divisibility/MarkedPrimes | UpperBound:UpperBound.Divisibility.MarkedPrimes | UpperBound..UpperBound | ○ |  |
| 89 | `Data.IsMarked.inducedPlace_placeOfInt_neg_mul` | UpperBound/Divisibility/MarkedPrimes | UpperBound:UpperBound.Divisibility.MarkedPrimes | UpperBound..UpperBound | ○ |  |
| 90 | `Data.IsSmallNonsplit.not_dvd_M_mul_N` | UpperBound/Divisibility/MarkedPrimes | UpperBound:UpperBound.Divisibility.MarkedPrimes | UpperBound..UpperBound | ○ |  |
| 91 | `Data.finrank_sourceForm_le_two_mul` | Reduction/ShortAndEnough | UpperBound:UpperBound.Divisibility.RamifiedSources | AutomorphicForm..UpperBound | △ | 分岐した源の次元の補題。le_finrank_ramifiedSourceForm の隣（AutomorphicForm/RamifiedSourceForms）に置ける。使い手は TheoremA だけなので今の案でも可 |
| 92 | `integral_exp_neg_inv_mul_normalizedVolume` | UpperBound/Kernels/JetConjugatesAndBounds | JetEstimates:UpperBound.Kernels.JetConjugatesAndBounds | Setting..JetEstimates | ○ |  |
| 93 | `Parameters.archSquaredLength_spec` | UpperBound/Kernels/JetConjugatesAndBounds | JetEstimates:UpperBound.Kernels.JetConjugatesAndBounds | JetEstimates..JetEstimates | ○ |  |
| 94 | `Parameters.jetSizeBound` | UpperBound/Kernels/JetConjugatesAndBounds | JetEstimates:UpperBound.Kernels.JetConjugatesAndBounds | Setting..JetEstimates | ○ |  |
| 95 | `Seesaw.div_mem_integralAway` | UpperBound/Objects/AdmissibleCombinations | ThetaLift:UpperBound.Objects.AdmissibleCombinations | ThetaLift..ThetaLift | △ | 前の確認で △ のもの（自然数の整除。NumberTheory でもよい） |
| 96 | `AutChar.HasWeight.norm_apply_detFin_eq_one` | UpperBound/Objects/AdmissibleCombinations | ThetaLift:UpperBound.Objects.AdmissibleCombinations | Setting..ThetaLift | ○ |  |
| 97 | `Data.restrictedChain` | UpperBound/Objects/Columns | ThetaLift:UpperBound.Objects.Columns | ThetaLift..UpperBound | ○ |  |
| 98 | `Data.IsChainDatum.isInvariant` | UpperBound/Objects/Columns | ThetaLift:UpperBound.Objects.Columns | ThetaLift..UpperBound | ○ |  |
| 99 | `Data.Translations` | UpperBound/Objects/Columns | ThetaLift:UpperBound.Objects.Columns | YoungDiagram..ThetaLift | ○ |  |
| 100 | `Data.branching` | UpperBound/Objects/Columns | ThetaLift:UpperBound.Objects.Columns | ThetaLift..ThetaLift | ○ |  |
| 101 | `IsSplitLevel.detCharAt` | UpperBound/Objects/Columns | ThetaLift:UpperBound.Objects.Columns | Setting..ThetaLift | ○ |  |
| 102 | `Data.lastPairData` | UpperBound/Seesaw/EdgePairEvaluation | UpperBound:UpperBound.Seesaw.EdgePairEvaluation | UpperBound..UpperBound | ○ |  |
| 103 | `Seesaw.zeroTermLattice_eq_map_of_le` | UpperBound/Seesaw/EdgePairEvaluation | UpperBound:UpperBound.Seesaw.EdgePairEvaluation | UpperBound..UpperBound | ○ |  |
| 104 | `Seesaw.DoubleLiftData.toHasConsecutiveStrings` | UpperBound/Seesaw/EdgePairEvaluation | UpperBound:UpperBound.Seesaw.EdgePairEvaluation | UpperBound..UpperBound | ○ |  |
| 105 | `Seesaw.eq_iFin_add_isotropicBasisFin_of_mulVec_eq_zero` | UpperBound/Seesaw/EdgePairEvaluation | UpperBound:UpperBound.Seesaw.EdgePairEvaluation | UpperBound..UpperBound | ○ |  |
| 106 | `Seesaw.conjTranspose_isotropicBasisFin_iFin_mulVec_finFrameVector` | UpperBound/Seesaw/EdgePairEvaluation | UpperBound:UpperBound.Seesaw.EdgePairEvaluation | UpperBound..UpperBound | ○ |  |
| 107 | `Data.absNorm_piM` | UpperBound/Seesaw/LevelIdeles | UpperBound:UpperBound.Seesaw.LevelIdeles | NumberTheory..UpperBound | ○ |  |
| 108 | `Data.diagramWeight_le_rowMainLength_add_rowSlack` | UpperBound/Size/Estimates | UpperBound:UpperBound.Size.Estimates | UpperBound..UpperBound | ○ |  |
| 109 | `Data.ceilLogLifts` | UpperBound/Size/ShortColumns | UpperBound:UpperBound.Size.ShortColumns | Setting..UpperBound | ○ |  |
| 110 | `Data.span_isShort_ramifiedSourceForm_eq_top` | UpperBound/Size/ShortColumns | UpperBound:UpperBound.Size.ShortColumns | UpperBound..UpperBound | ○ |  |
