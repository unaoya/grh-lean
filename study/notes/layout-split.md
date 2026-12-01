# New の組み替えの案：宣言の単位の表（三つの定理のまとまりを独立に）

> 文章はすべて Claude が作成した。人間は全部は理解していない。

版：grh-snapshot（印 snap-20261201-3。データ `study/data/grh-snapshot/`）。案の規則は `layout-plan.json`、宣言の単位の表は `layout-split.tsv`（5,663 行、今のファイル 164）。この文書はその説明。Lean のファイルは書き換えていない。決定の記録は `refactor-ideas.md` の末尾（「2026-12-01 の追記：New の組み替え（第一段）」から最後まで）。前の版の表（1,758 行）の説明は、この文書の前の版（git の履歴）にある。

## 印 snap-20261201-5：第一段が済んだ（2026-12-01）

印 `snap-20261201-5` で、下の対応表のとおりにフォルダが移った（365 モジュールを移し、読み込み口 57 を消した。宣言は一つも変わっていない）。新しい配置で、宣言の依存の上の検査は、順の違反 0、独立の違反 0。`layout-plan.json` の規則は、新しいフォルダ名そのもの（`^Setting\\.` など）に置き換えた。`layout-modules.tsv`、`layout-moves.tsv`、`layout-hubs.*`、`layout-imports.tsv` は、移動の前の名前から後の名前への記録として残す（「いまのモジュール名」は、印 snap-20261201-4 のもの）。

## 印 snap-20261201-4 への当て直し（2026-12-01）

段 0（主張の書き換え二つ）と段 S（ファイルを行き先ごとに分ける）が済んだ印 `snap-20261201-4` に、表を当て直した。**これより下の節は、印 snap-20261201-3 のときの説明で、宣言の単位の表 `layout-split.tsv` は役目を終えたので消した**（段 S の後は、どのファイルも行き先が一つなので、モジュールの単位で足りる。前の表は git の履歴にある）。

| ファイル | 中身 |
|---|---|
| `layout-modules.tsv` | 読み込み口でない全モジュール（403）：いまの名前、新しい名前、まとまり、決め方、宣言の数 |
| `layout-moves.tsv` | そのうち名前が変わる 365 を、道具 `move_modules.py` の対応表の形（二列）にしたもの |
| `layout-hubs.tsv`、`layout-hubs.txt` | 読み込み口 57（段 S の 42 と、前からある 15）と、開いた先。`.txt` は `--drop-hubs` に渡す一覧 |
| `layout-imports.tsv` | 読み込み口を import している 121 か所ごとに、実際に使う分けた先と、使わない分けた先 |
| `layout-plan.json` | まとまりの順と独立の組。規則は、モジュール名とまとまりの一対一（403 行）に置き換えた。`assume_removed` は空 |

- **検査**：`PYTHONHASHSEED=0 python3 -P -s study/tools/layout_check.py grh-snapshot study/notes/layout-plan.json [--drop-shared-proofs]`。順の違反 0、独立の違反 0（`--drop-shared-proofs` の有無によらない。書き換えの仮定も要らなくなった）。ファイルを合わせないので、ファイルの間の輪は起きない。
- **まとまりの決め方**：段 S の記録（`SPLIT_{A,B,D,E}_DONE.tsv`、117）、前の表の宣言の多数（122）、前の規則（164）。レーンが表と違う所に置いた宣言は 4 つ（`residueOverN_apply` は NumberTheory、`Floors.vectorOfLastEntry` と補題二つは PoincareMap）。どれも、検査は通る。
- **名前の決め方**：前の表の案が一つのモジュールだけの行き先なら、そのまま（139）。前の表で一つのファイルにまとめる案だった仲間（58。24 組）は、その名前のフォルダに並べる（まとめるかどうかは、後で決めてよい）。残り（202）は、今の下位フォルダのまま、まとまりの下へ（`Objects`、`Data`、`Lattices` という中間のフォルダは落とす）。Main の 4 つは直下。
- **同じファイル名**は、表の中に残っていない。`Count`、`Cut`、`Depth`、`Setup`、`SteepParameters`、`LevelAndTwists`、`RowChain`、`PrimeSums`、`TwistedValueHeights` は、片方か両方の名前を変えた（表の「名前の決め方」の列に書いてある）。
- **import**（`layout-imports.tsv`）：読み込み口を開くと入る余分な import のうち、残すと順か独立に反するものは 58 か所（185 個）。そのどれも、宣言の依存では使われていない（消せるはず）。読み込み口を通さない import の違反は一つ：`OneLift.HeckeValues.CentralAction`（ThetaLift）が `OneLift.ComparisonOperator.GluedLattices`（LowerBound）を import しているが、宣言は使っていない。「使う」は宣言の依存から数えたもので、記法や属性だけを使う import は見えない。
- **新しい名前が、今ある読み込み口の名前と同じ**ものが 11 ある（`Spanning.MainTerm.GlobalSieve`、`UpperBound.Size.ShortColumns` など。元の名前に戻る形）。道具の試し（`--dry --drop-hubs`）は通る：移すモジュール 365、消す読み込み口 57。
- 直下の `OneSidedBound` と `Criterion` を一つのファイルにまとめる所は、ファイルの移動ではないので、表では別々のまま。

## 0. 要点

- **形**：New の直下は 3 ファイル（`MainInequality`、`OneSidedBound`、`Main`）。その下に、互いに独立な三つの定理のまとまり UpperBound（定理 A）、Spanning（定理 B の「t がある」の部分）、GoodTwists + LowerBound（定理 C）。その下に基礎のまとまり（下から）Setting、NumberTheory、Lattice、YoungDiagram、AutomorphicForm、ThetaFunction、ThetaLift、JetEstimates、Exchange、**PoincareMap（新設。仮の名）**。
- **検査**（`--drop-shared-proofs`）：順の違反（逆向きの辺）0、独立の違反 0、分けた後のファイルの間の輪 0。ただし候補 81 の書き換え（定理 B を正規化の定数の無い形で述べる）を**仮定**して、辺 2 本を数えていない。仮定しなければ、独立の違反が 2 本（Spanning → UpperBound）残る。輪は仮定しなくても 0。
- **PoincareMap** は 3,219 宣言。ポアンカレ写像・ほぼ等長・dim 𝒯 > 0 の閉包（Spanning/Appendix の 3,082）に、Appendix の残り 15、閉包の外だが一緒にした 115（ファイルを割らないための 92、SieveSystem の残り 21、`goodPoincare` と `poincareScale_pos`）、ベッセル周期と `poincareAt` のファイル 6、`targetDim_pos` 1 を足したもの。**Spanning** は 380 宣言（閉包だけで切れば 519。§6 の 1）。
- 三つの定理のまとまりの間にあった辺（31 宣言ぶん）は、共通の対象を基礎のまとまりへ下ろして解消した（§4.3）。
- 表は前の版の 1,758 行をすべて含む。そのうち行き先を変えたのは 144 行。新しく載せたのは 3,905 行（Spanning/Appendix の全部、ShortColumns などの残り）。

## 1. 検査の結果

```
PYTHONHASHSEED=0 python3 -P -s study/tools/layout_check.py grh-snapshot study/notes/layout-plan.json \
    --split study/notes/layout-split.tsv --drop-shared-proofs [--decls]
```

（前の使い方どおり `--group Exchange=JetEstimates` を付けても動く。Exchange はもう案の順に入っているので、何もしない。）

| 検査 | `--drop-shared-proofs` あり | なし |
|---|---:|---:|
| 順の違反（逆向きの辺。ファイルと、使われる側のファイルの対の数） | **0** | 4 |
| 独立の違反（三つの定理のまとまりの間の辺。向きによらない） | **0** | 0 |
| 分けた後のファイルの間の輪 | **0** | 2 |
| 書き換えを仮定して数えなかった辺（候補 81） | 2 | 2 |
| 見かけの辺（import で届かない。いつも数えない） | 1 | 1 |

- `--drop-shared-proofs` なしで残る 4 対と輪 2 つは、すべて Lean が使い回す補助の証明 `P._proof_N` を通る見かけの辺：`IsSpread._proof_N`（PoincareMap の `hilbertSchmidtNorm` などから。`IsSpread` は Spanning へ出る）、`Seesaw.poleRow._proof_N`（NumberTheory の `IsSplitLevel.residueTranslation` などから）、`Data.shortRows._proof_N`（`Data.isTameFor_of_hasWeight` から。前の版から知られているもの）。ファイルを分ければ Lean は補助の証明を作り直すので、import は要らない。
- 見かけの辺 1 本は前の版と同じ（`blockNumber` → `TriangleNorms` の match の補題。`blockNumber.eq_1` が後のファイルで作られたもの）。
- 道具の注意（同じファイル名が二つ以上のまとまりにある）は 6 つ残る：`Basic`、`Count`、`Cut`、`Depth`、`Setup`、`SteepParameters`。どれも今のソースにもう二つずつある名前で、表が作ったものではない（§6 の 9）。
- 仮定しない場合（`assume_removed` を空にした案）：順の違反 0、**独立の違反 2**、輪 0。残る 2 本は §5 の 1。
- PoincareMap と Spanning の中の下のフォルダの順（Abstract < BesselFunctions < LocalDensities < Terms < PoincareSeries < RemainingTerms < MainTerm < SecondMoment < 直下の出口、かつ PoincareMap の全部 < Spanning の全部）も、宣言の辺で逆向きが 0 であることを、その場の一回限りの台本で確かめた（道具には入れていない）。

## 2. 新しい形の全体

### 2.1 まとまりごとの宣言の数（自動生成の補題は親に寄せた数）

| まとまり | 宣言 | 前の版 | 中身 |
|---|---:|---:|---|
| Setting | 252 | 251 | データ、尺度、CM 曲線の定数 |
| NumberTheory | 538 | 510 | 体、素点、素数の和、許容データの存在 |
| Lattice | 107 | 105 | ひねり付きの格子、高さ、次数付きの格子、整な行列の尺度 |
| YoungDiagram | 238 | 236 | 重さ、パラメータ、ヤング図形の恒等式 |
| AutomorphicForm | 166 | 124 | 空間と形式の空間、レベル、分岐した源の形式、短い形式 |
| ThetaFunction | 368 | 368 | |
| ThetaLift | 569 | 586 | 降下のデータ、反復持ち上げ Θ、目標の格子 |
| JetEstimates | 436 | 437 | |
| Exchange | 356 | 356 | |
| **PoincareMap** | **3,219** | — | ポアンカレ写像の構成、ほぼ等長、dim 𝒯 > 0 |
| UpperBound | 1,433 | 1,478 | 定理 A |
| Spanning | 380 | 3,601 | 定理 B（少ない平行移動で張る） |
| GoodTwists | 1,906 | 1,906 | |
| LowerBound | 1,428 | 1,435 | 定理 C |
| Main | 14 | 17 | 直下の 3 ファイル |

### 2.2 直下の 3 ファイル（Main）

| ファイル | 宣言 | 元 |
|---|---:|---|
| `MainInequality.lean` | 2 | `star_inequality`（今の `Reduction/MainInequality`）と、`enough_forms`（§5 の 1。書き換えの後は無くなる） |
| `OneSidedBound.lean` | 10 | `Reduction/OneSidedBound` の 9 と `Reduction/Zeros/Criterion` の 1 |
| `Main.lean` | 2 | 今の `New/Main.lean` のまま |

`src/` 直下の `Main.lean`、`Statements.lean` は New の外なので表に載せない（今のまま）。

### 2.3 三つの定理のまとまりの出口

| まとまり | 出口のファイル | ゴール |
|---|---|---|
| UpperBound | `UpperBound/TheoremA`（4）、`UpperBound/NormalizedPoincare`（7） | A(a) `span_short_integralRamified_eq_top`、A(b) `indexLe_normalizedPoincare`。正規化したポアンカレ写像 s𝔭（`normalizedPoincare`、`projectedPoincare`、`scaledInclusion`、`seesawConst`、`exists_lowerChain_poincare_eq`、`range_normalizedPoincare`、`normSqAt_normalizedPoincare`） |
| Spanning | `Spanning/EnoughForms`（4） | `exists_le_finrank_iSup_range_normalizedPoincare`（定理 B の「t がある」の部分。§5 の 1 の書き換えの後の形を仮定）と、t を選ぶ部品 |
| GoodTwists + LowerBound | 今のまま | 定理 C `integral_forms_long` |
| PoincareMap（基礎） | `PoincareMap/NearIsometry`（16） | `isNearIsometry_e₀_comp_scaledPoincare`、`finrank_targetForm_ne_zero`、`targetDim_pos`、`goodPoincare`（#Ḡ・e₀ s 𝒫） |

## 3. PoincareMap と Spanning の中の下のフォルダ

`spanning-survey.md` §6.2 の切り方を、二つのまとまりに割り振った。ファイルの名前は今の名前のまま（変えたものは注記）。数は宣言の数。

### 3.1 PoincareMap（3,219）

| 下のフォルダ | ファイル（宣言の数） |
|---|---|
| `Abstract`（48） | `HilbertSchmidt` 23（今の FewTranslates の前半：HS ノルム、直交射影、ほぼ等長）、`SieveSystem` 25（篩の系の公理。ファイルごと） |
| `BesselFunctions`（235） | `Basic` 115（＋ FrameDiscriminant の 1）、`Average` 19、`LargeFunction` 54、`CutTailBound` 28、`SchurBound` 12、`Orthonormality` 7 |
| `BesselFunctions/Periods`（320） | 今の `Appendix/DiscreteSeries` の 9 ファイル全部 |
| `LocalDensities/Places`（393） | Frames の一般の 11 ファイル（`Levels` は `PlaceData` に改名） |
| `LocalDensities/FinitePlaces`（158） | `StandardLevel` 60（＋ `isUnimodular_latticeMiddleGram`）、`BesselVector` 41、`FiniteDepth` 27（＋ `finHeadWeight`）、`FiniteShells` 30 |
| `LocalDensities/RealPlace`（145） | Archimedean の 3 ファイル |
| `Terms/Setting`（295） | `Setup` 152、`AdelicMatrices` 4、`BesselLevelStructure` 81、`Box` 16（＋ RemainingTerms/Box の 1）、**`FillingLevel` 42**（今の MainTerm/FillingLevel の 32 と、FixedLines 5・GlobalToLocal 3・GlobalSieve 2 の PoincareMap の部分） |
| `Terms/Cells`（186） | `Terms` 60、`Link` 78、`BorderedDeterminant` 48 |
| `Terms/Cutoffs`（128） | `ReducedPoints` 31、`Packing` 16、`CutoffIntegral` 43、`AmplitudeSums` 38 |
| `Terms/Contributing`（176） | `Climbing` 76、`TermStructure` 72、`ReducedGroups` 28 |
| `PoincareSeries`（226） | `PoincareSeries` 68、`BesselFormula` 27、`SeriesPeriod` 44、`FillingData` 34、`FillingAdmissible` 27、`FrameMass` 20、**`BesselPeriod` 6**（今の `UpperBound/Seesaw/PoincareMap`：ベッセル周期と `poincareAt`） |
| `RemainingTerms`（848） | `Lattices`（Discriminants、SiegelLemma）、`Data`（Data、OrbitSize）、`OpenCell`（今の Bessel の GramSection、MeanValue、SobolevBound、OpenCellBound、OpenCellPairing）、`Links`（LinkVectors、OrthogonalLifts、LinkLattice、Cut、Gain）、`Count`（FrameCount、FrameParts、FramesOverLattice、LatticesOfCorank、ColumnLattice、Count）、`Schur`（SchurTest、OneRealPlace、SchurOrbit、Size ＋ MomentBounds の 2）、直下に `Sum`、`SquareExpansion` |
| `SecondMoment`（45） | `Moments` 39（材料 2 だけの 3 つを除く）、`BadTypes` 6 |
| 直下（16） | **`NearIsometry`**（今の SpanningTheorem の前半 15 と `targetDim_pos`。出口） |

残りの項（RemainingTerms）がほぼ全部 PoincareMap に入るのは、材料 1（ほぼ等長）の証明が `‖P*P − 1‖ ≤ b⁻¹² D_X` のために平方の展開と残りの項の評価を使うから（`spanning-survey.md` §3 段 3）。

### 3.2 Spanning（380）

| 下のフォルダ | ファイル（宣言の数） |
|---|---|
| `Abstract`（18） | `FewTranslates` 10（今の FewTranslates の後半：広がる族 `IsSpread`、第二モーメントから広がりへ、少ない平行移動で張る）、`PositiveType` 8 |
| `LocalDensities/FinitePlaces`（90） | `TopCorrelation` 33、`TopFloor` 38、`FiberMeasures` 19（最後の成分の密度。主項だけが使う） |
| `MainTerm`（245） | `CosetAmplitude` 12（今の FillingLevel の残り：軌道の和 `cosetAmplitude`、`entrySet`、`integralOffPlaces` など）、`GlobalToLocal` 38、`KloostermanSum` 13、`FixedLines` 40、`SiegelTopBound` 31、`GlobalSieve` 63、`Frequencies` 22、`FiniteSieveSystem` 9、`EnergyEstimate` 17 |
| `SecondMoment`（23） | `MomentBounds` 17（＋ Moments の材料 2 の 3）、`SpanningTheorem` 6（目標の次元の上界 `targetDim_le_card_mul_besselDegree_mul_mass`、`finrank_principalForm_spaceW`、広がり `isSpread_goodPoincare` など） |
| 直下（4） | `EnoughForms`（出口） |

## 4. ファイルごとの分け方

表の列は前の版と同じ（今のファイル、宣言名、種類、行き先のまとまり、行き先のファイル名の案、理由）。今のファイルが表に載っているときは、そのファイルの宣言を全部載せた（動かないものは理由が「残る（…）」）。新しく載せた行の「種類」は、ソースの見出しの語を機械的に読んだもの。

数：表の 5,663 行のうち、ファイルが変わるもの 4,312（Spanning/Appendix の 3,589 が新しいフォルダの名前へ移るのが大部分）。まとまりがファイル単位の規則と違うもの 3,838（PoincareMap への 3,219 が大部分）。二つ以上の行き先に分かれる今のファイルは 42（そのうち二つ以上のまとまりに分かれるもの 41）。中身が全部出ていって空になる今のファイルは 123（Spanning/Appendix の全ファイルを含む）。

### 4.1 PoincareMap と Spanning の切り分け（機械的に決めた後、読んで直した）

1. **閉包で決める**：`isNearIsometry_e₀_comp_scaledPoincare`、`finrank_targetForm_ne_zero`、`targetDim_pos`、`poincare` の閉包に入る Spanning/Appendix の宣言 3,082 を PoincareMap に。
2. **ファイルを割らない**：PoincareMap の宣言が多数のファイル（Bessel、Frames、Archimedean、Unfolding、RemainingTerms の 29 ファイル）では、閉包の外の宣言も、PoincareMap の中だけを使うなら一緒に PoincareMap に置いた（92 個。ほとんどが使われていない補題、`ctorIdx`、`_apply` の補題、主項や MomentBounds だけが使う定義）。Appendix は全部 PoincareMap（閉包の外の 15 個は停留点の周期 `IsSteep.stationaryPeriodPoint` まわりで、下界 `DeepLevelVanishing` が使う）。
3. **読んで直したもの**：
   - `SecondMoment/FewTranslates`（33）：前半（HS ノルム、`orthoProj`、`IsNearIsometry`）23 → `PoincareMap/Abstract/HilbertSchmidt`、後半（`IsSpread`、`isSpread_of_second_moment`、`exists_few_le_finrank_iSup_range`、`finrank_biSup_*`）10 → `Spanning/Abstract/FewTranslates`。後半の 4 つ（`IsSpread` など）は機械的には PoincareMap に置けるが、定理 B の線形代数なので Spanning に残した。
   - `SecondMoment/SpanningTheorem`（22）：ほぼ等長・悪い型・dim 𝒯 > 0・`scaledPoincare`・`goodPoincare` の 15 → `PoincareMap/NearIsometry`（出口）。目標の次元の上界と広がり 6 → `Spanning/SecondMoment/SpanningTheorem`（`finrank_principalForm_spaceW` は機械的には下ろせるが、唯一の使い手の上界と一緒に）。`decreasingPosition_paramW` → ThetaLift の `UpperBound/Objects/Rows`（`paramW_lt_iff`・`card_filter_basisNumber` の隣。使うのは良いひねりだけ）。
   - `goodPoincare`（#Ḡ・e₀ s 𝒫）：定理 A の `projectedPoincare` と定理 B が共に使うので、PoincareMap の出口へ。
   - `SecondMoment/Moments`（42）：材料 2 だけが使う 3 つ（`hilbertSchmidtNorm_sq_eq_secondMoment`、`hilbertSchmidtNorm_adjoint_comp_sq_le`、`sum_hilbertSchmidtNorm_sq_le`）→ `Spanning/SecondMoment/MomentBounds`。2 つ目は機械的には下ろせるが、3 つを一緒にした。
   - `SecondMoment/MomentBounds`（16）：`secondMoment_singleton`、`secondMoment_eq_sum_secondMoment_singleton`（閉包に入る。`secondMoment` の定義の直接の補題）→ 定義の所 `PoincareMap/RemainingTerms/Schur/Size`。
   - `MainTerm/SieveSystem`（25）：構造体 `SieveSystem` と `dampedPower`、`headWeight` が閉包に入る（ベッセル系の欄 `HasLocalBounds` が使う）。ファイルは Lib だけを使う公理の束なので、残りの 21 も含めてファイルごと `PoincareMap/Abstract/SieveSystem`。
   - `MainTerm/FillingLevel`（44）：有限素点の充填の局所データ（`IsIntegralOff`、`IsFillingData`、`exists_isFillingData`、スキューのハール測度など）32 は閉包に入る（材料 1 の良い形式の残り `sum_norm_reducedCharMean_sq_le` が使う）→ `PoincareMap/Terms/Setting/FillingLevel`。主項の軌道の和 `cosetAmplitude` とそれを数える集合 12 → `Spanning/MainTerm/CosetAmplitude`（機械的には 5 つは下ろせるが、主項の概念なので Spanning に）。FillingLevel は Setup と BesselLevelStructure（Terms/Setting）を使うので、LocalDensities ではなく Terms/Setting に置いた。
   - `MainTerm/FixedLines`・`GlobalToLocal`・`GlobalSieve`：閉包に入る 5・3・2（`chosenPlacesAndConj`、`IsFillingData.reduction_eq_iff`、`charOnPlaces` など）を、同じ `PoincareMap/Terms/Setting/FillingLevel` へ。残り 40・38・63 は Spanning/MainTerm。
   - `Unfolding/BesselLevelStructure`：`finHeadWeight` → `PoincareMap/LocalDensities/FinitePlaces/FiniteDepth`、`isUnimodular_latticeMiddleGram` → `.../StandardLevel`（`spanning-survey.md` §6.2。LocalDensities → Terms の逆向きを消す）。
   - 1 個だけのファイル：`RemainingTerms/Box` の `measurableSet_boxedPoints` → 箱の定義の所 `Terms/Setting/Box`、`Bessel/FrameDiscriminant` の 1 個 → 判別式の定義の所 `BesselFunctions/Basic`。
   - `UpperBound/Seesaw/PoincareMap`（6。ベッセル周期、`poincareAt`）：規則で PoincareMap。ファイル名をまとまりの名前と重ならないように `PoincareMap/PoincareSeries/BesselPeriod` に。
   - `Frames/Levels` → `PoincareMap/LocalDensities/Places/PlaceData`（AutomorphicForm/Levels と同じ名前を避けた）。

### 4.2 `Reduction/ShortAndEnough`（32）

| 行き先 | 宣言 |
|---|---|
| `UpperBound/Divisibility/RamifiedSources`（15。前の案のまま） | 割り切れの誤差 `divisibilityError`、利得 `gainExponent`・`invGainFactor`、整な分岐した源 `integralRamified`、局所の加群、`finrank_sourceForm_le_two_mul` ほか |
| `UpperBound/NormalizedPoincare`（7） | `seesawConst`、`scaledInclusion`、`projectedPoincare`、`normalizedPoincare`、`exists_lowerChain_poincare_eq`、`range_normalizedPoincare`、`normSqAt_normalizedPoincare` |
| `UpperBound/TheoremA`（4） | A(a) `span_short_integralRamified_eq_top`、A(b) `indexLe_normalizedPoincare`、`indexLe_of_mem_image_normalizedPoincare`、`normalizedPoincare_mem_integralVectors` |
| `PoincareMap/NearIsometry`（1） | `targetDim_pos` |
| `Spanning/EnoughForms`（4） | `exists_le_finrank_iSup_range_normalizedPoincare`、`five_halves_mul_one_add_log_le`、`bestGoodTranslateSubset`（＋ spec） |
| `MainInequality`（1） | `enough_forms` |

### 4.3 三つの定理のまとまりの間の辺を消した移動（共通の対象を基礎へ）

| 宣言 | 今の場所 | 行き先 | 誰が使っていたか |
|---|---|---|---|
| `gradingY` | UpperBound/Seesaw/EdgePairEvaluation | AutomorphicForm/Spaces | 上界 52、PoincareMap 17、B 1 |
| 分岐した源の形式の一続き 30（`RamifiedSourceForm`、`centralRep`、尺度の生成元 `scalingGenerator`、`ramifyingOp`、`le_finrank_ramifiedSourceForm`、`f_div_N_sub_one_le` ほか）＋ `algFormCentralRep`（と rfl の補題）、`scalarFin_atPlace` | UpperBound/Size/ShortColumns の 488〜992 行、OneLift/HeckeValues/CentralAction、UpperBound/Objects/Columns | **AutomorphicForm/RamifiedSourceForms**（33） | 上界、B、PoincareMap、主不等式 |
| 短い形式 `IsShort`、`span_isShort_eq_top` と部品 5 | ShortColumns の 157〜366 行 | **AutomorphicForm/ShortForms**（7） | 上界、下界（SpanningForms） |
| `FitsRanks.sum_diagramWeight_eq_boxes`（ヤング図形の恒等式） | UpperBound/Kernels/JetConjugatesAndBounds（JetEstimates） | YoungDiagram/RegularParameters | 短い形式が使うので下へ |
| `Filling.isIntMatrix_scaleAt_*` 2（ファイルごと） | UpperBound/Seesaw/IntegralMatrixScaling | Lattice/IntegralMatrixScaling | PoincareMap（Climbing）、上界 |
| 下の反復持ち上げ `Θ` | Determinant/Chain/NormOfChain | ThetaLift（UpperBound/Objects/RowChain、`lowerChainAtLevel` の隣） | A の主張、C の主張 |
| 目標の格子 `targetLattice`、`mem_integralVectors_targetLattice`、`normSqAt_targetLattice` と補題 2 | Determinant/Twist/TargetLattice | **ThetaLift/TargetLattice**（5） | A(b)、C、主不等式 |
| 良い部分の平行移動の持ち上げ 3（`goodProjTranslate_mem_integralForm`、`normSqAt_goodProjTranslate_le` ほか） | UpperBound/Size/ArchimedeanSize | ThetaLift/GoodProjectionLifts | A、下界（LongForms） |
| `chosenLevel_inf_trivialOn_le` | UpperBound/Seesaw/LevelIdeles | AutomorphicForm/Levels | 上界、下界 |
| 局所の素数の和の 4（`sum_localPrimeSumTotal_mul_log_le` ほか） | UpperBound/Size/Estimates | NumberTheory（UpperBound/Size/PrimeSums） | 下界（TwistedValueHeights） |
| `jetSize_le_add` | UpperBound/Size/Estimates | NumberTheory/Fields/FieldSizes | 下界（LiftHeights） |
| `cyclotomicPlaceOrder` | UpperBound/Divisibility/MarkedPrimes | Setting（Reduction/Data/AdmissibleData） | 良いひねり（SelmerHypotheses） |
| `IsSteep.stationaryPeriodPoint`（＋ spec） | Appendix/DiscreteSeries/PositionGroup | PoincareMap（Appendix は全部） | 下界（DeepLevelVanishing） |
| `decreasingPosition_paramW` | SecondMoment/SpanningTheorem | ThetaLift（UpperBound/Objects/Rows） | 良いひねり |
| `finrank_targetForm_ne_zero`、`targetDim_pos` | SpanningTheorem、ShortAndEnough | PoincareMap/NearIsometry | 下界（GluingMaps）、主不等式 |
| s𝔭 の定義と `exists_lowerChain_poincare_eq` | ShortAndEnough | UpperBound/NormalizedPoincare | A（B は §5 の 1 の書き換えの後は使わない） |

目標の格子のファイルのうち、余体積 `volume_targetLattice`（鎖の行列式を使う）と `injective_lift_targetLattice` の 2 つは定理 C だけが使い、下界の宣言を使うので LowerBound に残し、ファイル名を `Determinant/Twist/TargetLatticeVolume` に変えた（ThetaLift/TargetLattice と同じ名前を避ける）。

### 4.4 前の確認（`layout-split-review.md`）の細かい点で、直したもの

- **寄せ集めの `NumberTheory/Fields/ChosenPlaceFacts`（50）を三つに**：(a) `NumberTheory/Fields/ChosenPlaces` 24（選んだ素点、GL の位数、剰余の指標、π_M）、(b) `NumberTheory/Fields/SplitLevel` 43（N の上の素点 π_N、`IsSplitLevel`、`IsSplitSquarefree` 20 と、次の剰余の算術 24）、(c) `NumberTheory/Fields/ChosenIdeles` 6（`chosenIdele`、`ideleA`、`piNIdele`）。
- **`IsSplitLevel` の剰余の算術を一まとめに**（(b) へ 24）：LiftLawsModuloN の `residueOverN`、`idem_mul_residueOverN`、`diagN`、`diagNInv`、`residueEquiv`、`reduction`（と `_eq_iff`、`_surjective`、`_eq_zero_iff`、`_eq_one_iff`、局所準同型のインスタンス）、`inclGL`、`reductionGL`、`liftGL`、`reductionGL_liftGL`。Columns の `isConjDisjoint`、`integralResidueInput`、`reduction_eq_iff_idem_mul_mem`、`residueTranslation`（＋ spec）、`star_residueOverN_mul_self`、`idem_add_star_eq`、`gluedResidueClass`（＋ spec）。持ち上げの法則（`LiftLaw`、`upOperator`、データ `lastRowDatum` など）とシュレーディンガー模型は ThetaLift に残した。境目は判断（§6 の 6）。
- **1 個だけのファイルを使い手へ**：`Exchange.boxes_le_card_mul_of_isHCParam` → YoungDiagram/RegularParameters（使う恒等式も同じ所へ下ろした）、`IsRegularFamily.heightLe_of_eq_zpow_mul` → OneLift/HeckeValues/TwistedValueHeights。`Parameters.latticeModule_cmCurve`、`heckePolyOnForms_liftHeckeRoot_singleLift_eq_zero` は前の版ですでに直してあった。`Exchange/FirstExchange` は、名前の付いた定理なので 1 個のまま（確認の勧めのとおり）。
- **同じファイル名が二つのまとまりにできるのを避ける**：`AutomorphicForm/EqualMultiplicities` → `AutomorphicForm/GoodFormMultiplicities`、`UpperBound/Objects/PoincareMap`（AutomorphicForm。リースの写像とレベルの跡）→ `AutomorphicForm/LevelTrace`、ほか §4.1 と §4.3 の改名。道具に、この検査を足した（§7）。

### 4.5 前の版の表から変えたもの（144 行）

§4.2〜§4.4 のほか、前の版で CentralAction に置いた `algFormCentralRep`、`coe_algFormCentralRep_apply` を AutomorphicForm へ（分岐した源の形式と一緒に）。それ以外の前の版の行（1,614 行）は、行き先も理由も変えていない。

## 5. Lean の主張の書き換えが要る点

1. **候補 81（仮定して置いた）**：定理 B を正規化の定数の無い形で述べる。今の `exists_le_finrank_iSup_range_normalizedPoincare` は主張が `normalizedPoincare` で書いてあり（主張の辺）、証明の最後に `range_normalizedPoincare` を使う（証明の辺）。`normalizedPoincare` は `seesawConst`（`seesaw_identity` から取る）と `invGainFactor` を含むので、そのままだと Spanning が UpperBound に依存する。書き換えの後の形：結論を `(1 − 4/b²) d_T ≤ dim ⨆_{s∈t} (goodPoincare s)(分岐した源)` にする（今の証明の `calc` の最後の行がこの形）。`range_normalizedPoincare` で `normalizedPoincare` の像に言い換えるのは、主不等式（または定理 A の側）で行う。表ではこの形を仮定して、`exists_le_…` を Spanning の出口に置き、2 本の辺を `layout-plan.json` の `assume_removed` に書いた。**仮定しなければ残る辺：独立の違反 2 本**（`exists_le_finrank_iSup_range_normalizedPoincare` → `normalizedPoincare`（主張）、→ `range_normalizedPoincare`（証明））。順の違反と輪は増えない（UpperBound は Spanning を使わないので）。
2. **`enough_forms` を二つに分ける**（人の決定。候補 82 の代わり）：dim 𝒯 > 0（`targetDim_pos`、PoincareMap の出口）と t の部分（Spanning の出口）。今のままでも、`enough_forms` を `MainInequality.lean` に置けば違反は出ない（そう置いた）。書き換えの後は `star_inequality` が二つを直接使い、`enough_forms` は消える。
3. ほかに、違反を消すために要る主張の書き換えは見つからなかった。残りはすべて置き場所の移動で解けた。
4. 書き換えではないが、Lean として分けるときに要ること：補助の証明 `_proof_N` を通る見かけの辺（§1）。名前空間とまとまりの食い違いが増える（候補 71 と同じ種類）：`New.Filling.isIntMatrix_scaleAt_*`（Lattice）、`Exchange.boxes_le_card_mul_of_isHCParam` と `FitsRanks.sum_diagramWeight_eq_boxes`（YoungDiagram）、`Seesaw.IsSplitSquarefree`（NumberTheory）など。機械的。
5. 候補（要らないが、読みやすくなる）：定理 B の出口を、分岐した源でなく全部の源の形式 `SourceForm` の上で述べ、分岐した源への制限の損（`le_finrank_ramifiedSourceForm`、`f_div_N_sub_one_le`）は主不等式の側で払う。今の証明はまず全部の源で t を取り、最後に制限の損を引いているので、二段に分けられる。そうすれば Spanning は分岐した源の形式を使わなくなる。数学の中身は変わらない。確かめていない。

## 6. 判断に迷った所（決めてもらうこと）

1. **閉包の外だが PoincareMap に入れた 115 個**（ファイルを割らないための 92、SieveSystem の残り 21、`goodPoincare` など 2。§4.1）。閉包だけで切れば PoincareMap 3,082（＋ Appendix の残り 15）、Spanning 519 になり、Spanning/Appendix の 40 ファイルが割れる（いまは 9）。いまはファイルのまとまりを優先した。中には主項や MomentBounds だけが使う定義もある：Climbing の `fixer`、`vectorFixer`、`IsOpenElement`、`FrameVector`（項の分類の言葉）、StandardLevel の `vectorOfLastEntry`（最後の成分の密度が 23 か所で使う）、FiniteDepth・FiniteShells の `formMajorantGaugeScale` など 18。
2. **`FillingLevel` の置き場所**：PoincareMap の部分（42）を `Terms/Setting` に置いた（`IsFillingData` は項の設定の一部として）。`spanning-survey.md` は MainTerm に置いていた。PoincareMap に MainTerm のフォルダを作らないための判断。
3. **分岐した源の形式を AutomorphicForm へ**：依存の上で、中心の作用 `algFormCentralRep`（前の版で ThetaLift の CentralAction へ動かしたもの）と `scalarFin_atPlace`（Columns）も一緒に下ろす必要があった。代わりに ThetaLift に置けば、この二つは動かさずに済む。
4. **短い形式を AutomorphicForm へ**：ヤング図形の恒等式 `sum_diagramWeight_eq_boxes` を JetEstimates から YoungDiagram へ下ろすことが条件。下ろさなければ、短い形式は JetEstimates 以上にしか置けない。
5. **`goodPoincare` を PoincareMap の出口に**：定理 A の s𝔭 は `goodPoincare ∘ scaledInclusion` のスカラー倍なので、A と B の共通の部品。
6. **`IsSplitLevel` の剰余の算術の境目**（§4.4）：依存の上では、持ち上げの法則 `LiftLaw` やシュレーディンガー作用素 `schrodingerOpAt` の多くも NumberTheory に置ける（ψ_N `psiN` を使うものだけが置けない）。内容で、剰余と還元と剰余体の GL までにした。
7. **`cyclotomicPlaceOrder` を Setting（データの定義の所）へ**：ラベル `placeMulEquiv` の隣（FieldsAndPlaces）はデータより下なので、輪ができて置けなかった。
8. **`enough_forms` を MainInequality に**：書き換えの前の暫定の置き場所。
9. **残る同じファイル名**：`Basic`（PoincareMap と GoodTwists）、`Count`（JetEstimates、PoincareMap、GoodTwists）、`Cut`、`Depth`（PoincareMap と UpperBound）、`Setup`（Exchange と PoincareMap）、`SteepParameters`（YoungDiagram と PoincareMap）。今のソースにもうある名前なので、表では変えていない。組み替えのときに揃えて改名するか。
10. **前の決定 3（A の最後の段は Main に残す、正規化したポアンカレ写像は Spanning）は、新しい決定で上書きした**：A は UpperBound の出口、s𝔭 は UpperBound。
11. **まとまりの名前 PoincareMap**（仮の名のまま）。中身の 4 分の 1 は残りの項の評価（ほぼ等長の証明が使う）なので、「ポアンカレ写像の構成とほぼ等長」と分かる名前のほうがよいかもしれない。

## 7. 道具の変え方（`study/tools/layout_check.py`）

- 案の JSON に二つの鍵を足せるようにした（どちらも任意。まとまりの名前は決め打ちしない）：
  - `"independent": [["UpperBound"], ["Spanning"], ["GoodTwists", "LowerBound"]]`：違う組に属するまとまりの間の辺を、向きによらず「独立の違反」として、まとまりの対とファイルごとに出す（`--decls` で宣言の対ごと）。同じ組の中の辺は数えない。逆向きの辺は、順の違反としても別に数える。
  - `"assume_removed": [[使う宣言, 使われる宣言, 注記], …]`：Lean の主張の書き換えで消える辺。順・独立・輪の検査から外し、「書き換えを仮定して数えなかった辺」として、仮定しなければどの検査の違反になるか（順／独立／輪の材料）と注記を出す。データに無い辺は注意を出す。
- `--group 新=旧` で、「新」が案にもう「旧」のすぐ上にあるときは、止まらずにそのまま進む（前の使い方 `--group Exchange=JetEstimates` がそのまま動く）。
- `--split` のとき、同じファイル名（最後の部分）が二つ以上のまとまりにある所を注意として出す。
- 前の使い方（引数なし、`--split`、`--group`、`--decls`、`--drop-shared-proofs`）は、出力の形も含めてそのまま。`README.md` の行を更新した。

## 8. 確かめていない所

- 表の行き先は依存の辺（主張・証明・定義の値）と、ソースの見出し・注釈・一部の本文を読んで決めた。Lean として分けた後に通るか（`open … in`、`variable`、`section`、インスタンスの見つかり方、`@[simp]` の集合、`private`）は確かめていない。ビルドもしていない。
- 読んだ本文：`ShortAndEnough.lean` の後半、`SpanningTheorem.lean` の前半、`IntegralMatrixScaling.lean`、`BesselLevelStructure.lean` の `finHeadWeight` まわり、`Columns.lean` の剰余の算術まわり、`LiftLawsModuloN.lean` の見出し。Spanning の多くのファイルは `spanning-survey.md` の要約と宣言の名前・使われ方で判断した。
- 「ファイルを割らない」で動かした 92 個の一つずつの中身は読んでいない（使われ方だけ見た）。
- 候補 81 の書き換えの後の主張は、今の証明の最後の行から読み取ったもので、書いて通したものではない。
