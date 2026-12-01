# 宣言の単位の分け方（layout-split.tsv）の検証

版：grh-snapshot（`study/data/grh-snapshot/`、印 snap-20261201-2）。対象：`study/notes/layout-split.tsv`（1,759 行）と説明 `layout-split.md`。読むだけの検証で、Lean のファイルと表は書き換えていない。書き手の言うことを前提にせず、宣言の定義・主張・注釈を読んで判定した。

判定の記号：**○** 合っている／**△** 判断が分かれる（勧める行き先を併記）／**×** 別のまとまりのほうが合う。

## 0. 結論

- 抜き取り：動かす宣言 155 個のうち ○ 149（96%）、△ 6、× 0。残る宣言 63 個のうち ○ 53（84%）、△ 6、× 4。主なファイル 6 つの全数（296 個）は ○ 278（94%）、△ 15、× 3。
- 動かす側（852 個）の行き先は、決まった境目によく合っている。誤りは「動かす側」より、**動かすものの相方が元のファイルに取り残された**所に集まっている（定義だけが動いて性質が残る、族の一部だけが動く）。
- 形式の誤りは無い（二重の行、今のファイルとの食い違い、表に載らない宣言、いずれも 0）。
- 交換（Exchange）の置き場所について、`layout-split.md` §5 の 1 の代わりの道 (a)「GoodTwists と LowerBound の間」は**成り立たない**（逆向きの辺が 6 本残る。§4 参照）。
- 全体として：**この表は依頼に使ってよい**。ただし §6 の直し（× の 7 件と、取り残された 3 件）を先に入れ、§5 の決めごと（特に 1、4）に利用者の判断をもらうこと。

## 1. 抜き取りの方法

- 道具：`study/tools/depgraph.py` の `Graph('grh-snapshot')`、表、`layout-plan.json`。抜き取りの台本はセッションの作業用の場所に置いた一回限りのもの（残していない）。
- 主なファイル 6 つ（Rows、Columns、FitTwists、TestedForms、ShortAndEnough、LiftChains）は全数を見るので、抜き取りはそれ以外の 43 ファイルから取った。主なファイルにしか無い行き先（GoodTwists 18、UpperBound 15、Spanning 12、Main 5 の全部）は全数の表で見ている。
- 種：`random.Random(20261201)`。行き先のまとまりごとに、宣言名を並べてから `sample` で取った。
  - 動かす側（155）：Exchange 30、NumberTheory 35、AutomorphicForm 30、ThetaLift 18、YoungDiagram 12、Lattice 10、JetEstimates 10、LowerBound 5（全部）、Setting 4（全部）、ThetaFunction 1（全部）。
  - 残る側（63）：今のファイルごとに、残る宣言の数に比例（最低 1）。
- 各宣言について、ソースの見出し（docstring と主張の冒頭）を読み、さらに依存のグラフから「置ける範囲」（使う宣言の行き先の最も上 = 下限、使われる宣言の行き先の最も下 = 上限。`--drop-shared-proofs` 相当）を出して、勧める行き先が Lean として置けるかを確かめた。

### まとまりごとの結果（動かす側の抜き取り）

| 行き先 | 数 | ○ | △ |
|---|---:|---:|---:|
| Exchange | 30 | 30 | 0 |
| NumberTheory | 35 | 35 | 0 |
| AutomorphicForm | 30 | 29 | 1 |
| ThetaLift | 18 | 18 | 0 |
| YoungDiagram | 12 | 12 | 0 |
| Lattice | 10 | 10 | 0 |
| JetEstimates | 10 | 9 | 1 |
| LowerBound | 5 | 5 | 0 |
| Setting | 4 | 0 | 4 |
| ThetaFunction | 1 | 1 | 0 |

## 2. 表の形式の検査（機械的）

| 検査 | 結果 |
|---|---|
| 列の数（6 列） | 全行で 6 |
| 同じ宣言名の二重の行 | 0 |
| 宣言名がデータに無い | 0 |
| 「今のファイル」とデータのモジュールの食い違い | 0 |
| 対象の 49 ファイルにあって表に無い宣言（親に寄せた後） | 0（`internal=0` の 223 個は `casesOn`・`congr_simp`・`eq_def` などの自動生成で、親に寄る） |
| `private` な宣言 | 表に 6 個あり、全部 `_private.…` の名前で載っている |
| 理由が「残る（…）」なのに、まとまりかファイルが変わる行／その逆 | 0（残る 907 行はまとまり・ファイルとも不変、動く 852 行はまとまりもファイルも変わる） |
| 道具の検査（`--group Exchange=JetEstimates --drop-shared-proofs`） | 逆向きの辺 0、見かけの辺 1（`blockNumber`、§1 の説明どおり） |

気づいた小さなこと：
- 種類の列の「自動生成」に `match_1.splitter` が単独の行で 6 個ある（`layout-split.md` は「自動生成の補題は親に寄せた」と言う）。親と同じ行き先なので害は無い。
- 「852 個」は、まとまりが変わる宣言の数として正しい（ファイルだけが変わり、まとまりが変わらない行は無い）。

## 3. 構造の問題

### 3.1 定義と直接の補題が離れる（表が新しく作るもの）

| 補題（残る） | 今の案 | 定義（動く） | 勧め |
|---|---|---|---|
| `Data.mem_levelX`（levelX の元の判定） | UpperBound（ShortColumns に残る） | `Data.levelX` → AutomorphicForm/Levels | Levels へ。下限は AutomorphicForm |
| `coe_algFormCentralRep_apply`（rfl の補題） | UpperBound（ShortColumns に残る） | `algFormCentralRep` → OneLift/HeckeValues/CentralAction（ThetaLift） | CentralAction へ。下限は ThetaLift |
| `Data.localPrimeSumTotal_nonneg` | UpperBound（Estimates に残る） | `Data.localPrimeSumTotal` → UpperBound/Size/PrimeSums（NumberTheory） | PrimeSums へ。下限は NumberTheory |
| `Parameters.latticeModule_cmCurve`（cmCurve・cmPeriod を定める性質） | ThetaFunction（CMCurve に 1 個だけ残る） | `cmCurve`、`cmPeriod` → Setting/CMConstants | CMConstants へ。下限は Setting。CMCurve.lean は空になる |

ほかに、離れるが理由があるもの（直さなくてよい）：`vacuumBoundConst_spec`（真空の評価そのもので ThetaFunction に残るのは自然）、`LValueData.map_pairLift`（jet の共役を使うので ThetaLift に置けない）、`Data.targetDim_pos`（Spanning の `finrank_targetForm_ne_zero` を使う）、`Data.coe_principalRep_apply`（同じ AutomorphicForm の隣のファイル）。

表の外のファイルに、動く定義の `_apply`・`_spec`・`mem_…` が取り残されている例は、名前の型で探した範囲では無かった。

### 3.2 族の一部だけが動く（線引きが恣意的）

- **`IsSplitLevel`**：類と直接の性質 5 個（LiftLawsModuloN）と `natCast_level_mem`（Columns）は NumberTheory へ出したが、同じ族の算術（`isConjDisjoint`、`idem_add_star_eq`、`residueTranslation`、`gluedResidueClass`、`star_residueOverN_mul_self`、`reduction_eq_iff_idem_mul_mem`、LiftLawsModuloN の `residueEquiv`・`reduction`・`residueOverN`・`reduction_eq_iff`・`reductionGL`・`integralMatrixLift` など）は ThetaLift に残る。どれも N の上の素点での剰余・整性の話で、シュレーディンガー模型や持ち上げの法則を使わない。勧め：これらを一まとめに `NumberTheory/Fields/SplitLevel`（仮）へ。依存の下限は Setting か NumberTheory で、一緒に動かせば置ける（△）。
- **ひねりの法**：`twistModulus`、`places_twistModulus` は Levels へ動くが、その自明なひねりの場合 `untwistedModulus` と `ideal_untwistedModulus_eq_span` は LowerBound（ExchangeData）に残る（×、Levels へ）。
- **持ち上げのヘッケ多項式**：`hasLiftHeckePolynomial_singleLift` は ThetaLift/GoodLifts へ出たのに、`heckePolyOnForms_liftHeckeRoot_singleLift_eq_zero` は LiftHeckePolynomials に 1 個で残る（×、GoodLifts へ）。
- **Rows の符号・番号付け**：`hasGap_paramW` などは「パラメータと符号だけの話」として YoungDiagram へ出したが、同じ種類の `negCount_signsW`、`paramW_lt_iff`、`card_filter_basisNumber`、`card_rowIndex_sum_fin`、`card_Y_le` は ThetaLift に残る（△）。

### 3.3 行き先のファイルの中身の一貫性

- `NumberTheory/Fields/ChosenPlaceFacts`（50）：選んだ素点（`chosenPlace` の定義そのものも LabelsAndIndexTypes から来る）、N の素点 `piNPlaces`、`IsSplitLevel`、`IsSplitSquarefree`、イデール（`chosenIdele`、`ideleA`、`piNIdele`）、剰余体の GL の位数、剰余の指標、`IsMainPair.isRamified`、さらに q₂ の大きさのインスタンスまで入る。寄せ集めに近い。書き手の §5 の 8 のとおり分けるのがよい：(a) 選んだ素点・剰余の指標・GL の位数、(b) N の素点（piN、IsSplitLevel、IsSplitSquarefree。3.2 の算術もここに）、(c) イデール。`instHasLogUpperCastRealQ₂TowerExpHDivLogBOfNat` は Setting（Sizes）へ（×）。
- `AutomorphicForm/Levels`（18）：主レベル、levelX・levelY、法 twistModulus、固定群が自明であること。まとまっている。`fact_piM_pow_ne_zero`（環の事実）と `isTameFor_of_hasWeight`（指標が法に対して tame）は数論寄り（△）。
- `NumberTheory/Fields/DataExistence`（129）：まとまっているが大きい。数値の選び方（`lowerPowerExponent`、`firstMultipleAboveExp`、`mul_rank_lt_two_pow`、`ite_mul_div_mem_Icc` など、下限が Setting のもの 26 個）と、素数・素点の構成（ベーレンドの集合、ノルム方程式、素数の窓）とに分けると読みやすい。
- `ThetaLift/GoodLifts`、`ThetaLift/Descent/PointForms`・`FalseLifts`、`AutomorphicForm/Spaces`・`Forms`・`HeckeEigensystems`・`EqualMultiplicities`、`Lattice/GradedLattices`、`YoungDiagram/RegularParameters`、`GoodTwists/Statement`、`Spanning/NormalizedPoincare`・`EnoughForms`、`UpperBound/Divisibility/RamifiedSources`、`UpperBound/Size/PrimeSums`：中身は一貫している。

### 3.4 一つの宣言だけのファイル、大きなファイル

一つだけ残る・できるファイル：
| ファイル | 宣言 | 勧め |
|---|---|---|
| Derivatives/FormalGroup/CMCurve | `latticeModule_cmCurve` | Setting/CMConstants へ（3.1）。ファイルは消える |
| Determinant/AuxiliaryForms/RegularParameters | `Exchange.boxes_le_card_mul_of_isHCParam` | 唯一の使い手 `Determinant/AuxiliaryForms/LastPath` に入れるか、`FitsRanks.sum_diagramWeight_eq_boxes`（JetConjugatesAndBounds にあるヤング図形の恒等式）と一緒に YoungDiagram へ |
| Determinant/Multiplicities/LiftHeckePolynomials | `heckePolyOnForms_liftHeckeRoot_singleLift_eq_zero` | ThetaLift/GoodLifts へ（3.2） |
| OneLift/TwistRatios/TwistedRatio | `IsRegularFamily.heightLe_of_eq_zpow_mul` | 唯一の使い手 `OneLift/HeckeValues/TwistedValueHeights` に入れる |
| Exchange/FirstExchange | `Rows.exists_mul_stdClassSum_modKernelStdSpace_eq_one` | 名前の付いた定理なので 1 個でもよい。PeriodAtOne と並べる手もある |

大きなファイル：DataExistence 129、BottomOfTower 115（不変）、LiftLawsModuloN 83、AdmissibleData 82、Columns 76。どれも元からの大きさで、表が極端に大きなファイルを作ってはいない。

### 3.5 名前の上の紛らわしさ

- 名前空間 `New.Exchange` が、新しいまとまり Exchange の外でも使われている：表の中だけで YoungDiagram 11 個（`Exchange.columnGaps`、`Exchange.regularParameterColumns` など）、LowerBound 13 個（`Exchange.poincareKernel_mul_inlLine` など）。逆に Exchange のまとまりには `Rows.*` が 18 個ある。名前空間を変えない前提（§6）なら、少なくとも YoungDiagram へ行く 11 個は名前空間を変えるほうが読みやすい（コード優先の方針で名前は変えてよい）。
- 同じファイル名が二つのまとまりにできる：`AutomorphicForm/EqualMultiplicities` と `Determinant/Multiplicities/EqualMultiplicities`（LowerBound に残る 18 個）。片方を改名するとよい。
- 新しいファイルの置き場所が混在：多くは新しいまとまりの名前のフォルダ（`NumberTheory/…`、`AutomorphicForm/…`）だが、`OneLift/HeckeValues/LiftHeights`（新しいファイル）は古い形のパス。NumberTheory の追加先も `Foundation/Fields/LevelAndTwists`、`UpperBound/Size/PrimeSums` と古いパス。フォルダの組み替えのときに揃える必要がある。

## 4. 辺を消すためだけの無理な移動

数学的には上のものを下に置いている例は、ほとんど無かった。検討したもの：

1. **CM 曲線と周期を Setting へ（§5 の 4）**：境目の決まりでは CM 曲線は ThetaFunction。ただし C_P（`Parameters.constantBound`、`Reduction/Data/Magnitudes`）は、すでに Chowla–Selberg の定数や円分多項式の導関数の和など、P だけで決まる解析的な定数を束ねる。テータのねじれ点の値の上界 `torsionValueBound` も同じ種類で、New のテータ関数の側（ThetaFunction の宣言）は使わず Lib だけを使う。無理な移動とまでは言えない（△）。
2. **Exchange を UpperBound より下へ（§5 の 1）**：良いひねりの証明（`detPeriodComparisonConstant_spec`、`ClassSums` の 5 宣言）が、最初の交換と周期 `detPeriod`・`detKernel` の補題を本当に使う（宣言の対で 11）。これは証明の向きそのもので、辺を消すための細工ではない。置ける範囲を道具で確かめた（`--group Exchange=X --drop-shared-proofs`）：

| Exchange を置く位置 | 逆向きの辺 |
|---|---:|
| ThetaLift のすぐ上 | 4（Exchange → JetEstimates：`twoSidedSubst` 3 本と `Rows.modKernelStdSpace_embFin_mul` 1 本） |
| JetEstimates のすぐ上（表の案） | 0 |
| UpperBound のすぐ上 | 0 |
| Spanning のすぐ上（GoodTwists の直下） | 0 |
| GoodTwists のすぐ上（= §5 の 1 の (a)） | 6（GoodTwists → Exchange、宣言の対で 11） |

   - §5 の 1 の (a)「GoodTwists と LowerBound の間」は、逆向きの辺が残るので成り立たない。
   - §5 の 1 の「`twoSidedSubst` を ThetaLift へ下ろせば ThetaLift のすぐ上にも置ける」は不完全：PeriodAtOne の `Rows.detKernel_stdEmbFin_mul` が JetEstimates の `Rows.modKernelStdSpace_embFin_mul`（UpperBound/Kernels/DefiniteKernelSize）も使う。§3.4 の「JetEstimates の `twoSidedSubst` しか使わない」も同じ点で言い過ぎ。
3. **`Exchange.boxes_le_card_mul_of_isHCParam` が LowerBound に残ること**：逆の向き（下のまとまりのものが上に留まる）。ヤング図形の恒等式 `FitsRanks.sum_diagramWeight_eq_boxes` が JetEstimates にあるせい（表の外）。

## 5. 書き手が自分で決めた点（layout-split.md §5）への賛否

1. **Exchange を新しいまとまりに**：賛成。良いひねりが交換の定理を使うのは証明の向きで、独立させるのが筋。置き場所は JetEstimates のすぐ上から Spanning のすぐ上までのどこでも辺は 0。読む順を考えると **Spanning のすぐ上（GoodTwists の直下）** を勧める：使うのは GoodTwists と LowerBound だけで、UpperBound と Spanning を読む人には要らない。ただし表の案（JetEstimates のすぐ上）でも Lean として問題は無い。代わりの道 (a) は成り立たない（§4）。(b)（最初の交換を別の証明にする）は Lean の書き換えで、表の範囲の外。
2. **良いひねりの主張を `GoodTwists/Statement` に**：賛成。主張は GoodTwists が証明し LowerBound が使うので、GoodTwists の一番下が読みやすい。`IsNegligible`、`denominatorBudget` は下限が Setting で一般的だが、主張の部品として同じ場所でよい。
3. **許容データの存在を NumberTheory へ**：おおむね賛成。中身（ベーレンドの集合、ノルム方程式、素数の窓）は数論。唯一の使い手は Main の `eventually_exists_data_scales`（Reduction/OneSidedBound）なので、Main に置く手も同等に成り立つ。どちらでも、129 宣言を数値の選び方と素数・素点の構成に分けることを勧める（§3.3）。
4. **CM 曲線と周期を Setting へ**：条件付きで賛成（§4 の 1）。条件は `latticeModule_cmCurve` も一緒に動かすこと（§3.1）。代わりの道（C_P から `vacuumBoundConst` を外す Lean の書き換え）を取るなら、境目の決まりどおり CM 曲線は ThetaFunction に残せる。どちらを取るかは利用者の判断。
5. **代数的な部分の整性を JetEstimates に**：賛成。内容は組の持ち上げ（ThetaLift の側）の整性だが、jet の整性（③）を使うので ThetaLift には置けず、使い手は ② と良いひねり。JetEstimates の中に「評価の帰結」用のフォルダを切るのがよい。
6. **A の最後の段を Main に残す**：賛成。`Θ`（LowerBound）と正規化したポアンカレ写像（Spanning）を使い、利用者の決定とも合う。
7. **辺の解消に要らないが意味で動かしたもの**：賛成。levelY、X_j のレベルと形式、ShortAndEnough の分割は、どれも境目の決まりどおり。
8. **ファイル名の案**：`ChosenPlaceFacts` は分けるべき（§3.3）。

## 6. 行き先を変えるべき宣言

× と、取り残された補題（構造の問題として直すもの）：

| 宣言 | 今の案 | 勧める行き先 | 理由 |
|---|---|---|---|
| `Parameters.latticeModule_cmCurve` | ThetaFunction（CMCurve） | Setting/CMConstants | cmCurve・cmPeriod を定める性質。下限は Setting |
| `Data.instHasLogUpperCastRealQ₂TowerExpHDivLogBOfNat` | NumberTheory/ChosenPlaceFacts | Setting（Foundation/Fields/Sizes） | パラメータ q₂ の大きさ。下限は Setting |
| `PadicPlace.ofIso`、`PadicPlace.ιₚ_ofIso` | ThetaLift/Descent/FalseLifts | NumberTheory | ℓ 進の素点。New の何も使わない |
| `Data.untwistedModulus`、`Data.ideal_untwistedModulus_eq_span` | LowerBound（ExchangeData に残る） | AutomorphicForm/Levels | twistModulus の自明なひねりの場合 |
| `Data.heckePolyOnForms_liftHeckeRoot_singleLift_eq_zero` | LowerBound（1 個のファイル） | ThetaLift/GoodLifts | 相方と同じ種類。下限は ThetaLift |
| `Data.mem_levelX` | UpperBound（ShortColumns に残る） | AutomorphicForm/Levels | levelX の元の判定 |
| `coe_algFormCentralRep_apply` | UpperBound（ShortColumns に残る） | OneLift/HeckeValues/CentralAction | 定義の rfl の補題 |
| `Data.localPrimeSumTotal_nonneg` | UpperBound（Estimates に残る） | UpperBound/Size/PrimeSums（NumberTheory） | 定義の直接の性質 |

△（利用者の判断に任せるもの）：IsSplitLevel の算術の一まとめ（§3.2）、Rows の符号・番号付けの 5 個（§3.2）、`piN_mul_star_eq_N_mul_one`（Setting）、`fact_piM_pow_ne_zero`（NumberTheory）、`Seesaw.div_mem_integralAway`・`card_residueRing_pi_dvd`（NumberTheory）、`Exchange.boxes_le_card_mul_of_isHCParam`（§3.4）、CM の定数 4 個（§5 の 4）、`map_pairLift`。

## 7. 確かめていない範囲

- 抜き取りの外の動かす宣言 697 個（852 − 155）と、残る宣言の約 610 個は読んでいない。Exchange の 356 個は 30 個だけ読んだ（ファイルごと動かすので、ファイル単位の判断としては見ている）。
- 判定は docstring と主張の冒頭を読んだもの。証明の中身までは読んでいない（依存の下限・上限はグラフから出した）。
- Lean として分けた後に通るか（`open … in`、`variable`、`section`、インスタンスの見つかり方、`@[simp]` の集合、`private` の扱い）は確かめていない。ビルドもしていない。
- 表の外のファイル（例：JetEstimates にあるヤング図形の恒等式、Spanning の中のポアンカレ写像・ベッセル周期）の行き先は見ていない。
- 依存の下限・上限は `drop_shared_proofs=True` のグラフで計算した。

## 8. 判定の表

（以下、表の自動の部分。行き先の欄は「まとまり／ファイル」。理由の空欄は ○。）

### 8.1 抜き取り：動かす宣言（155）

| # | 宣言 | 今のファイル | 案（まとまり／ファイル） | 判定 | 勧める行き先 | 理由・注記 |
|---|---|---|---|---|---|---|
| 1 | `Data.det_heckeOnGood_eq` | Determinant/Multiplicities/EqualMultiplicities | AutomorphicForm／AutomorphicForm/EqualMultiplicities | ○ |  |  |
| 2 | `Data.finrank_goodForm_inf_eigenPart_eq` | Determinant/Multiplicities/EqualMultiplicities | AutomorphicForm／AutomorphicForm/EqualMultiplicities | ○ |  |  |
| 3 | `Data.goodForm_inf_eigenPart_eq_bot_of_eq_bot` | Determinant/Multiplicities/EqualMultiplicities | AutomorphicForm／AutomorphicForm/EqualMultiplicities | ○ |  |  |
| 4 | `Data.trace_heckeOnGood_eq_sum` | Determinant/Multiplicities/EqualMultiplicities | AutomorphicForm／AutomorphicForm/EqualMultiplicities | ○ |  |  |
| 5 | `Data.IsSplitOffLevel.notMem_conjClosure` | Determinant/Multiplicities/HeckeEigensystems | AutomorphicForm／AutomorphicForm/HeckeEigensystems | ○ |  |  |
| 6 | `Data.IsSplitOffLevel.star` | Determinant/Multiplicities/HeckeEigensystems | AutomorphicForm／AutomorphicForm/HeckeEigensystems | ○ |  |  |
| 7 | `Data.coe_heckeOnGood_apply` | Determinant/Multiplicities/HeckeEigensystems | AutomorphicForm／AutomorphicForm/HeckeEigensystems | ○ |  |  |
| 8 | `Data.coe_principalHeckeSplit_apply` | Determinant/Multiplicities/HeckeEigensystems | AutomorphicForm／AutomorphicForm/HeckeEigensystems | ○ |  |  |
| 9 | `Data.coe_principalRep_apply` | Determinant/Multiplicities/HeckeEigensystems | AutomorphicForm／AutomorphicForm/HeckeEigensystems | ○ |  |  |
| 10 | `Data.coe_principalRep_asAlgebraHom_apply` | Determinant/Multiplicities/HeckeEigensystems | AutomorphicForm／AutomorphicForm/HeckeEigensystems | ○ |  |  |
| 11 | `Data.exists_heckeProjection_coordinates` | Determinant/Multiplicities/HeckeEigensystems | AutomorphicForm／AutomorphicForm/HeckeEigensystems | ○ |  |  |
| 12 | `Data.finite_setOf_inf_eigenPart_ne_bot` | Determinant/Multiplicities/HeckeEigensystems | AutomorphicForm／AutomorphicForm/HeckeEigensystems | ○ |  |  |
| 13 | `Data.heckeEigenvalue_spec` | Determinant/Multiplicities/HeckeEigensystems | AutomorphicForm／AutomorphicForm/HeckeEigensystems | ○ |  |  |
| 14 | `Data.heckeSplit_mem_principalForm` | Determinant/Multiplicities/HeckeEigensystems | AutomorphicForm／AutomorphicForm/HeckeEigensystems | ○ |  |  |
| 15 | `Data.iSup_eigenPart_eq_top` | Determinant/Multiplicities/HeckeEigensystems | AutomorphicForm／AutomorphicForm/HeckeEigensystems | ○ |  |  |
| 16 | `Data.liftGroupAlgebra_add` | Determinant/Multiplicities/HeckeEigensystems | AutomorphicForm／AutomorphicForm/HeckeEigensystems | ○ |  |  |
| 17 | `Data.liftGroupAlgebra_mem_universalLevelAlgebra` | Determinant/Multiplicities/HeckeEigensystems | AutomorphicForm／AutomorphicForm/HeckeEigensystems | ○ |  |  |
| 18 | `Data.mem_heckeAlgebra` | Determinant/Multiplicities/HeckeEigensystems | AutomorphicForm／AutomorphicForm/HeckeEigensystems | ○ |  |  |
| 19 | `Data.mem_sphericalAlgebra` | Determinant/Multiplicities/HeckeEigensystems | AutomorphicForm／AutomorphicForm/HeckeEigensystems | ○ |  |  |
| 20 | `Data.offLevelGroup` | Determinant/Multiplicities/HeckeEigensystems | AutomorphicForm／AutomorphicForm/HeckeEigensystems | ○ |  |  |
| 21 | `Data.principalForm_le_sphericalAt` | Determinant/Multiplicities/HeckeEigensystems | AutomorphicForm／AutomorphicForm/HeckeEigensystems | ○ |  |  |
| 22 | `Data.splitHeckeElement` | Determinant/Multiplicities/HeckeEigensystems | AutomorphicForm／AutomorphicForm/HeckeEigensystems | ○ |  |  |
| 23 | `commute_asAlgebraHom_mapDomain_trivialOn` | Determinant/Multiplicities/HeckeEigensystems | AutomorphicForm／AutomorphicForm/HeckeEigensystems | ○ |  |  |
| 24 | `Data.normQ_mul_M_pow_mem_modulus` | OneLift/ComparisonOperator/FirstFactors | AutomorphicForm／AutomorphicForm/Levels | ○ |  |  |
| 25 | `Data.fact_piM_pow_ne_zero` | OneLift/ExchangeData | AutomorphicForm／AutomorphicForm/Levels | △ | NumberTheory（ChosenPlaceFacts） | ϖ^c ≠ 0 という環の事実。レベルの性質ではない（依存の下限は NumberTheory） |
| 26 | `Data.places_twistModulus` | OneLift/ExchangeData | AutomorphicForm／AutomorphicForm/Levels | ○ |  |  |
| 27 | `Space.norm_gram_apply_le_cube` | UpperBound/Size/ClassCount | AutomorphicForm／AutomorphicForm/ClassCounts | ○ |  |  |
| 28 | `Space.stdClasses_eq_of_gram_eq` | UpperBound/Size/ClassCount | AutomorphicForm／AutomorphicForm/ClassCounts | ○ |  |  |
| 29 | `Data.card_stdClasses_le_exp` | UpperBound/Size/Estimates | AutomorphicForm／AutomorphicForm/ClassCounts | ○ |  |  |
| 30 | `Data.card_stdClasses_le_exp_mul_log` | UpperBound/Size/Estimates | AutomorphicForm／AutomorphicForm/ClassCounts | ○ |  |  |
| 31 | `Exchange.coneMellin` | Determinant/Exchange/ConeImage | Exchange／Exchange/ConeImage | ○ |  |  |
| 32 | `Exchange.ramifiedThetaIntegral_realPairWeil` | Determinant/Exchange/ConeImage | Exchange／Exchange/ConeImage | ○ |  |  |
| 33 | `Exchange.exists_linear_ramifiedThetaIntegral` | Determinant/Exchange/EquivariantDifference | Exchange／Exchange/EquivariantDifference | ○ |  |  |
| 34 | `Exchange.coordMatrix_mul_fromBlocks_eq_fromCols` | Determinant/Exchange/LargeTriple | Exchange／Exchange/LargeTriple | ○ |  |  |
| 35 | `Exchange.finiteLevelPeriodWeight_re_ne_near_one` | Determinant/Exchange/LargeTriple | Exchange／Exchange/LargeTriple | ○ |  |  |
| 36 | `Exchange.gram_sum_fromRows_one_zero` | Determinant/Exchange/LargeTriple | Exchange／Exchange/LargeTriple | ○ |  |  |
| 37 | `Exchange.periodExchangeCoefficient` | Determinant/Exchange/LargeTriple | Exchange／Exchange/LargeTriple | ○ |  |  |
| 38 | `Exchange.standardExchangeAt_of_periodIdentity` | Determinant/Exchange/LargeTriple | Exchange／Exchange/LargeTriple | ○ |  |  |
| 39 | `Exchange.thetaTerm_eq_and_centreCoeff_eq_zero` | Determinant/Exchange/LargeTriple | Exchange／Exchange/LargeTriple | ○ |  |  |
| 40 | `Exchange.IsCommonCosetRep.coe_eq` | Determinant/Exchange/MatchingPartners | Exchange／Exchange/MatchingPartners | ○ |  |  |
| 41 | `Exchange.isOpen_setOf_isIntegralUnit` | Determinant/Exchange/MatchingPartners | Exchange／Exchange/MatchingPartners | ○ |  |  |
| 42 | `Exchange.primitiveCosetSection` | Determinant/Exchange/MatchingPartners | Exchange／Exchange/MatchingPartners | ○ |  |  |
| 43 | `Exchange.sameSectionPairs.recovery_spec` | Determinant/Exchange/MatchingPartners | Exchange／Exchange/MatchingPartners | ○ |  |  |
| 44 | `Exchange.lineRotationMatrix` | Determinant/Exchange/NegativeIndices | Exchange／Exchange/NegativeIndices | ○ |  |  |
| 45 | `Exchange.frameComplementMatrix` | Determinant/Exchange/RealVectors | Exchange／Exchange/RealVectors | ○ |  |  |
| 46 | `Exchange.mul_mul_inv_eq_and_gram_eq` | Determinant/Exchange/RealVectors | Exchange／Exchange/RealVectors | ○ |  |  |
| 47 | `Exchange.unitaryMovedFrame` | Determinant/Exchange/RealVectors | Exchange／Exchange/RealVectors | ○ |  |  |
| 48 | `Exchange.StandardExchangeAt.exists_of_same_signs` | Determinant/Exchange/RemovingPlanes | Exchange／Exchange/RemovingPlanes | ○ |  |  |
| 49 | `Exchange.hyperbolicExtensionSplitting_adapted` | Determinant/Exchange/RemovingPlanes | Exchange／Exchange/RemovingPlanes | ○ |  |  |
| 50 | `Exchange.theta_zeroTerm_stdColDatum_eq_zero` | Determinant/Exchange/RemovingPlanes | Exchange／Exchange/RemovingPlanes | ○ |  |  |
| 51 | `Exchange.IntegralFrame.stdColDatum_mul_sub_smul` | Determinant/Exchange/StableSpacesStandardData | Exchange／Exchange/StableSpacesStandardData | ○ |  |  |
| 52 | `Exchange.adjointIntegralPhase` | Determinant/Exchange/TheoremForPartners | Exchange／Exchange/TheoremForPartners | ○ |  |  |
| 53 | `Exchange.matchedColFn_eq_detChar_mul_scalarTranslate` | Determinant/Exchange/TheoremForPartners | Exchange／Exchange/TheoremForPartners | ○ |  |  |
| 54 | `Exchange.matchedIntegralSection` | Determinant/Exchange/TheoremForPartners | Exchange／Exchange/TheoremForPartners | ○ |  |  |
| 55 | `Exchange.ramifiedThetaIntegral_eq_smul_of_areMatched` | Determinant/Exchange/TheoremForPartners | Exchange／Exchange/TheoremForPartners | ○ |  |  |
| 56 | `Rows.inFirstCols` | OneLift/ComparisonOperator/DeterminantProducts | Exchange／Exchange/DeterminantProducts | ○ |  |  |
| 57 | `Rows.twoSidedSubst_stackedDetProd` | OneLift/ComparisonOperator/DeterminantProducts | Exchange／Exchange/DeterminantProducts | ○ |  |  |
| 58 | `Exchange.det_frameTorus` | OneLift/ComparisonOperator/ExplicitMatching | Exchange／Exchange/ExplicitMatching | ○ |  |  |
| 59 | `Exchange.modDatumThetaFunctional` | OneLift/ComparisonOperator/ExplicitMatching | Exchange／Exchange/ExplicitMatching | ○ |  |  |
| 60 | `Exchange.standardFrameDeterminantPoly_classSum` | OneLift/ComparisonOperator/ExplicitMatching | Exchange／Exchange/ExplicitMatching | ○ |  |  |
| 61 | `Data.CriticalPair.isIntegralMeasure_integralAlgebraicPart` | OneLift/HeckeValues/AlgebraicPartIntegrality | JetEstimates／JetEstimates/AlgebraicPartIntegrality | ○ |  |  |
| 62 | `Data.CriticalPair.kernelPairing` | OneLift/HeckeValues/AlgebraicPartIntegrality | JetEstimates／JetEstimates/AlgebraicPartIntegrality | ○ |  |  |
| 63 | `Data.CriticalPair.liftPoint` | OneLift/HeckeValues/AlgebraicPartIntegrality | JetEstimates／JetEstimates/AlgebraicPartIntegrality | ○ |  |  |
| 64 | `Data.CriticalPair.normalizedPairLift_apply` | OneLift/HeckeValues/AlgebraicPartIntegrality | JetEstimates／JetEstimates/AlgebraicPartIntegrality | ○ |  |  |
| 65 | `Data.CriticalPair.normalizedPairLift_apply_eq_sum_smul` | OneLift/HeckeValues/AlgebraicPartIntegrality | JetEstimates／JetEstimates/AlgebraicPartIntegrality | ○ |  |  |
| 66 | `Data.CriticalPair.pointKernel` | OneLift/HeckeValues/AlgebraicPartIntegrality | JetEstimates／JetEstimates/AlgebraicPartIntegrality | ○ |  |  |
| 67 | `Data.CriticalPair.smul_kernelForm_apply` | OneLift/HeckeValues/AlgebraicPartIntegrality | JetEstimates／JetEstimates/AlgebraicPartIntegrality | ○ |  |  |
| 68 | `Data.TameChar.IsIntegralMeasure` | OneLift/HeckeValues/AlgebraicPartIntegrality | JetEstimates／JetEstimates/AlgebraicPartIntegrality | ○ |  |  |
| 69 | `Data.TameChar.IsIntegralMeasure.norm_sq` | OneLift/HeckeValues/AlgebraicPartIntegrality | JetEstimates／JetEstimates/AlgebraicPartIntegrality | ○ |  |  |
| 70 | `LValueData.map_pairLift` | OneLift/HeckeValues/CharacterLift | JetEstimates／OneLift/HeckeValues/AlgebraicPartSize | △ | JetEstimates で可 | 持ち上げのガロア共役。jet の共役を使うので ThetaLift には置けない。定義 pairLift（CharacterLift）から離れることは注記が要る |
| 71 | `Grading.SpansLattice` | UpperBound/Objects/AdmissibleCombinations | Lattice／Lattice/GradedLattices | ○ |  |  |
| 72 | `Seesaw.exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix` | UpperBound/Objects/AdmissibleCombinations | Lattice／Lattice/GradedLattices | ○ |  |  |
| 73 | `Seesaw.gluedGram` | UpperBound/Objects/AdmissibleCombinations | Lattice／Lattice/GradedLattices | ○ |  |  |
| 74 | `Seesaw.gluedGram_mul_eq_one` | UpperBound/Objects/AdmissibleCombinations | Lattice／Lattice/GradedLattices | ○ |  |  |
| 75 | `Seesaw.gradedGramFrame_spec` | UpperBound/Objects/AdmissibleCombinations | Lattice／Lattice/GradedLattices | ○ |  |  |
| 76 | `Seesaw.gradedGramSignMatching` | UpperBound/Objects/AdmissibleCombinations | Lattice／Lattice/GradedLattices | ○ |  |  |
| 77 | `Seesaw.isHermitian_map_gradedGram_natCast` | UpperBound/Objects/AdmissibleCombinations | Lattice／Lattice/GradedLattices | ○ |  |  |
| 78 | `Seesaw.map_gradedGram` | UpperBound/Objects/AdmissibleCombinations | Lattice／Lattice/GradedLattices | ○ |  |  |
| 79 | `Seesaw.ne_rev_of_not_odd` | UpperBound/Objects/AdmissibleCombinations | Lattice／Lattice/GradedLattices | ○ |  |  |
| 80 | `Seesaw.stringSign` | UpperBound/Objects/AdmissibleCombinations | Lattice／Lattice/GradedLattices | ○ |  |  |
| 81 | `Data.CriticalPair.HasEmptyRow.hasLiftRank` | OneLift/HeckeValues/AlgebraicPartSize | LowerBound／OneLift/HeckeValues/LiftHeights | ○ |  |  |
| 82 | `Data.CriticalPair.IsMainPair.negWeight_sub_z_mem_Icc` | OneLift/HeckeValues/AlgebraicPartSize | LowerBound／OneLift/HeckeValues/LiftHeights | ○ |  |  |
| 83 | `Data.emptyRowPair` | OneLift/HeckeValues/AlgebraicPartSize | LowerBound／OneLift/HeckeValues/LiftHeights | ○ |  |  |
| 84 | `Data.emptyRowPair_spec` | OneLift/HeckeValues/AlgebraicPartSize | LowerBound／OneLift/HeckeValues/LiftHeights | ○ |  |  |
| 85 | `Data.heightLe_norm_normalizedPairLift_sq` | OneLift/HeckeValues/AlgebraicPartSize | LowerBound／OneLift/HeckeValues/LiftHeights | ○ |  |  |
| 86 | `Data.jetSize_mem_Icc` | Foundation/Fields/Sizes | NumberTheory／NumberTheory/Fields/FieldSizes | ○ |  |  |
| 87 | `Data.log_classNumber_le` | Foundation/Fields/Sizes | NumberTheory／NumberTheory/Fields/FieldSizes | ○ |  |  |
| 88 | `IsSplitLevel` | Foundation/Objects/LiftLawsModuloN | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 89 | `Data.CriticalPair.L_mul_ne_zero` | OneLift/TwistRatios/TwistedRatio | NumberTheory／NumberTheory/LValues/TwistRatio | ○ |  |  |
| 90 | `Data.CriticalPair.one_le_cast_z` | OneLift/TwistRatios/TwistedRatio | NumberTheory／NumberTheory/LValues/TwistRatio | ○ |  |  |
| 91 | `Data.CriticalPair.ratio_ne_zero` | OneLift/TwistRatios/TwistedRatio | NumberTheory／NumberTheory/LValues/TwistRatio | ○ |  |  |
| 92 | `Data.CriticalPair.star_ratio` | OneLift/TwistRatios/TwistedRatio | NumberTheory／NumberTheory/LValues/TwistRatio | ○ |  |  |
| 93 | `AdmissibleFieldBounds.exp_logX` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 94 | `Data.HasFields.bPlaces_heq` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 95 | `Data.HasFields.levelPrime_eq` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 96 | `Data.HasFields.piMBar_eq` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 97 | `Parameters.IsAdmissibleData.N_modEq_one` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 98 | `Parameters.IsAdmissibleData.isLeast_b` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 99 | `Parameters.IsAdmissibleData.isLeast_r` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 100 | `Parameters.IsAdmissibleData.levelPrime_injective` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 101 | `Parameters.IsLargeScale.const_le` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 102 | `Parameters.IsLargeScale.exists_isAdmissibleData` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 103 | `Parameters.IsLargeScale.hundred_le` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 104 | `Parameters.IsLargeScale.le_mul_log_W` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 105 | `Parameters.levelPrimeInLogWindow_spec` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 106 | `Parameters.primeNormElement_spec` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 107 | `Parameters.sparsePlaces` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 108 | `(private) exists_intCoordinates_betaK` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 109 | `firstMultipleAboveExp` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 110 | `firstMultipleAboveExp_spec` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 111 | `ite_mul_div_mem_Icc` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 112 | `lowerPowerExponent_spec` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 113 | `mul_rank_lt_two_pow` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 114 | `primePairNormElement` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 115 | `reductionTowerExponent` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 116 | `sparseBoxExponent` | Reduction/Data/Existence | NumberTheory／NumberTheory/Fields/DataExistence | ○ |  |  |
| 117 | `Data.norm_star_piMBar_le_one` | UpperBound/Divisibility/ChainValuation | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 118 | `Seesaw.IsSplitSquarefree.algebraMap_eq_mul_star` | UpperBound/Objects/AdmissibleCombinations | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 119 | `Seesaw.IsSplitSquarefree.v_apply` | UpperBound/Objects/AdmissibleCombinations | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 120 | `Data.localPrimeSum` | UpperBound/Size/ShortColumns | NumberTheory／UpperBound/Size/PrimeSums | ○ |  |  |
| 121 | `Parameters.cmCurve` | Derivatives/FormalGroup/CMCurve | Setting／Setting/CMConstants | △ | Setting で可（条件付き） | 境目の決まりでは CM 曲線は ThetaFunction。ただし C_P はすでに Chowla–Selberg の定数など P だけで決まる解析的な定数を束ねており、テータのねじれ点の値の上界も同じ種類。Setting に置くなら latticeModule_cmCurve も一緒に（下記） |
| 122 | `Parameters.cmPeriod` | Derivatives/FormalGroup/CMCurve | Setting／Setting/CMConstants | △ | Setting で可（条件付き） | 境目の決まりでは CM 曲線は ThetaFunction。ただし C_P はすでに Chowla–Selberg の定数など P だけで決まる解析的な定数を束ねており、テータのねじれ点の値の上界も同じ種類。Setting に置くなら latticeModule_cmCurve も一緒に（下記） |
| 123 | `Parameters.torsionValueBound` | Derivatives/Vacuum/IntegralVacuum | Setting／Setting/CMConstants | △ | Setting で可（条件付き） | 境目の決まりでは CM 曲線は ThetaFunction。ただし C_P はすでに Chowla–Selberg の定数など P だけで決まる解析的な定数を束ねており、テータのねじれ点の値の上界も同じ種類。Setting に置くなら latticeModule_cmCurve も一緒に（下記） |
| 124 | `Parameters.vacuumBoundConst` | Derivatives/Vacuum/IntegralVacuum | Setting／Setting/CMConstants | △ | Setting で可（条件付き） | 境目の決まりでは CM 曲線は ThetaFunction。ただし C_P はすでに Chowla–Selberg の定数など P だけで決まる解析的な定数を束ねており、テータのねじれ点の値の上界も同じ種類。Setting に置くなら latticeModule_cmCurve も一緒に（下記） |
| 125 | `Parameters.integralAfter.stdLattice_le` | Derivatives/Vacuum/JetIntegrality | ThetaFunction／Derivatives/Vacuum/IntegralVacuum | ○ |  |  |
| 126 | `Data.range_goodLift_le` | Determinant/Chain/NormOfChain | ThetaLift／ThetaLift/GoodLifts | ○ |  |  |
| 127 | `Data.range_tupleIdem_le` | Determinant/Chain/NormOfChain | ThetaLift／ThetaLift/GoodLifts | ○ |  |  |
| 128 | `Data.hasLiftHeckePolynomial_singleLift` | Determinant/Multiplicities/LiftHeckePolynomials | ThetaLift／ThetaLift/GoodLifts | ○ |  |  |
| 129 | `DescentPair.smul_chosenGLRep_eq_apply_of_triangular` | OneLift/FalseLifts/BottomOfTower | ThetaLift／ThetaLift/Descent/ChosenGLRep | ○ |  |  |
| 130 | `apply_eq_zero_of_transpose_mul_inclMatrix` | OneLift/FalseLifts/BottomOfTower | ThetaLift／ThetaLift/Descent/ChosenGLRep | ○ |  |  |
| 131 | `inclMatrix_apply_of_notMem_range` | OneLift/FalseLifts/BottomOfTower | ThetaLift／ThetaLift/Descent/ChosenGLRep | ○ |  |  |
| 132 | `submatrix_eq_of_transpose_mul_inclMatrix` | OneLift/FalseLifts/BottomOfTower | ThetaLift／ThetaLift/Descent/ChosenGLRep | ○ |  |  |
| 133 | `Data.CriticalPair.algPartMultiplier` | OneLift/TwistRatios/TwistedRatio | ThetaLift／ThetaLift/PairLifts/AlgebraicPart | ○ |  |  |
| 134 | `Data.CriticalPair.algPartMultiplier_spec` | OneLift/TwistRatios/TwistedRatio | ThetaLift／ThetaLift/PairLifts/AlgebraicPart | ○ |  |  |
| 135 | `Data.CriticalPair.cast_chosenGroupOrder_mul_denomBound_sq_ne_zero` | OneLift/TwistRatios/TwistedRatio | ThetaLift／ThetaLift/PairLifts/AlgebraicPart | ○ |  |  |
| 136 | `Data.CriticalPair.integralAlgPartMultiplier` | OneLift/TwistRatios/TwistedRatio | ThetaLift／ThetaLift/PairLifts/AlgebraicPart | ○ |  |  |
| 137 | `Data.CriticalPair.pairLiftNormFactor` | OneLift/TwistRatios/TwistedRatio | ThetaLift／ThetaLift/PairLifts/AlgebraicPart | ○ |  |  |
| 138 | `Data.CriticalPair.pairLiftNormFactor_spec` | OneLift/TwistRatios/TwistedRatio | ThetaLift／ThetaLift/PairLifts/AlgebraicPart | ○ |  |  |
| 139 | `Data.CriticalPair.ratio_eq_algPart_div` | OneLift/TwistRatios/TwistedRatio | ThetaLift／ThetaLift/PairLifts/AlgebraicPart | ○ |  |  |
| 140 | `Data.CriticalPair.ratio_eq_integralAlgebraicPart_div` | OneLift/TwistRatios/TwistedRatio | ThetaLift／ThetaLift/PairLifts/AlgebraicPart | ○ |  |  |
| 141 | `Data.CriticalPair.vacuumScale_pow_mul_pow_rowLengthSum_ne_zero` | OneLift/TwistRatios/TwistedRatio | ThetaLift／ThetaLift/PairLifts/AlgebraicPart | ○ |  |  |
| 142 | `LValueData.formAction_pairLift` | OneLift/TwistRatios/TwistedRatio | ThetaLift／ThetaLift/PairLifts/AlgebraicPart | ○ |  |  |
| 143 | `algFormCentralRep` | UpperBound/Size/ShortColumns | ThetaLift／OneLift/HeckeValues/CentralAction | ○ |  |  |
| 144 | `Data.abs_targetParameter_sub_lowestKType_le_and_eq` | Determinant/AuxiliaryForms/DeepLevelPoincarePeriod | YoungDiagram／YoungDiagram/SteepNumbering | ○ |  |  |
| 145 | `Data.steepNumbering` | Determinant/AuxiliaryForms/DeepLevelPoincarePeriod | YoungDiagram／YoungDiagram/SteepNumbering | ○ |  |  |
| 146 | `Data.steepNumbering_spec` | Determinant/AuxiliaryForms/DeepLevelPoincarePeriod | YoungDiagram／YoungDiagram/SteepNumbering | ○ |  |  |
| 147 | `Exchange.abs_hcParameter_le_of_isHCParam` | Determinant/AuxiliaryForms/RegularParameters | YoungDiagram／YoungDiagram/RegularParameters | ○ |  |  |
| 148 | `Exchange.columnGaps` | Determinant/AuxiliaryForms/RegularParameters | YoungDiagram／YoungDiagram/RegularParameters | ○ |  |  |
| 149 | `Exchange.columnsFromHalves` | Determinant/AuxiliaryForms/RegularParameters | YoungDiagram／YoungDiagram/RegularParameters | ○ |  |  |
| 150 | `Exchange.natAbs_le_of_isHCParam` | Determinant/AuxiliaryForms/RegularParameters | YoungDiagram／YoungDiagram/RegularParameters | ○ |  |  |
| 151 | `Exchange.regularParameterColumns` | Determinant/AuxiliaryForms/RegularParameters | YoungDiagram／YoungDiagram/RegularParameters | ○ |  |  |
| 152 | `Exchange.regularParameterDetExp` | Determinant/AuxiliaryForms/RegularParameters | YoungDiagram／YoungDiagram/RegularParameters | ○ |  |  |
| 153 | `Exchange.regularParameterMinimum` | Determinant/AuxiliaryForms/RegularParameters | YoungDiagram／YoungDiagram/RegularParameters | ○ |  |  |
| 154 | `Exchange.weightsOfRegularParameter_spec` | Determinant/AuxiliaryForms/RegularParameters | YoungDiagram／YoungDiagram/RegularParameters | ○ |  |  |
| 155 | `Data.rowIndexOfNumber` | OneLift/ExchangeData | YoungDiagram／Foundation/Objects/LabelsAndIndexTypes | ○ |  |  |

判定の数：○ 149、△ 6、× 0（合わせて 155）

### 8.2 抜き取り：残る宣言（63）

| # | 宣言 | 今のファイル | 案（まとまり／ファイル） | 判定 | 勧める行き先 | 理由・注記 |
|---|---|---|---|---|---|---|
| 1 | `CMLattice.norm_jet_thetaProd_pow_mul_le_one` | Derivatives/Vacuum/JetIntegrality | JetEstimates／Derivatives/Vacuum/JetIntegrality | ○ |  |  |
| 2 | `Data.CriticalPair.sqrt_weylNormSq_pointKernel_le` | OneLift/HeckeValues/AlgebraicPartSize | JetEstimates／OneLift/HeckeValues/AlgebraicPartSize | ○ |  |  |
| 3 | `Exchange.poincareKernel_mul_inlLine` | Determinant/AuxiliaryForms/DeepLevelPoincarePeriod | LowerBound／Determinant/AuxiliaryForms/DeepLevelPoincarePeriod | ○ |  |  |
| 4 | `Space.lineLastColumn` | Determinant/AuxiliaryForms/DeepLevelPoincarePeriod | LowerBound／Determinant/AuxiliaryForms/DeepLevelPoincarePeriod | ○ |  |  |
| 5 | `Exchange.boxes_le_card_mul_of_isHCParam` | Determinant/AuxiliaryForms/RegularParameters | LowerBound／Determinant/AuxiliaryForms/RegularParameters | △ | YoungDiagram（RegularParameters）、または使う側の LastPath へ | 重さの箱の数の上界で、内容はヤング図形。下限が JetEstimates なのは、使う FitsRanks.sum_diagramWeight_eq_boxes（ヤング図形の恒等式）が JetConjugatesAndBounds にあるため。それも下ろすか、1 宣言のファイルを避けて LastPath に入れる |
| 6 | `Data.HasSmallRatios.heightLe_inv_rpow_mul_prod_quotientRatio` | Determinant/Chain/NormOfChain | LowerBound／Determinant/Chain/NormOfChain | ○ |  |  |
| 7 | `Data.isRamifiedRatio_of_mem_sigma` | Determinant/Chain/NormOfChain | LowerBound／Determinant/Chain/NormOfChain | ○ |  |  |
| 8 | `Data.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm` | Determinant/Multiplicities/EqualMultiplicities | LowerBound／Determinant/Multiplicities/EqualMultiplicities | ○ |  |  |
| 9 | `Data.heckePolyOnForms_liftHeckeRoot_singleLift_eq_zero` | Determinant/Multiplicities/LiftHeckePolynomials | LowerBound／Determinant/Multiplicities/LiftHeckePolynomials | × | ThetaLift（ThetaLift/GoodLifts） | 相方の hasLiftHeckePolynomial_singleLift は GoodLifts へ出たのに、これだけが 1 宣言のファイルに残る。内容（ヘッケ多項式が持ち上げを消す）は同じ種類で、依存の下限は ThetaLift |
| 10 | `Data.leftSidePhase_spec` | OneLift/ComparisonOperator/FirstFactors | LowerBound／OneLift/ComparisonOperator/FirstFactors | ○ |  |  |
| 11 | `Data.sqrt_weylNormSq_smul_eval_stackedDetProdCoords_le` | OneLift/ComparisonOperator/FirstFactors | LowerBound／OneLift/ComparisonOperator/FirstFactors | ○ |  |  |
| 12 | `Rows.integrable_and_mul_stdClassSum_eq_integral_mul` | OneLift/ComparisonOperator/OneExchange | LowerBound／OneLift/ComparisonOperator/OneExchange | ○ |  |  |
| 13 | `Data.stdClassSum_thirdExchangeKernel_eq_productDatum` | OneLift/ComparisonOperator/ThreeExchanges | LowerBound／OneLift/ComparisonOperator/ThreeExchanges | ○ |  |  |
| 14 | `Rows.carrierForm_mem_rapidOfLevel_and_isAdelicHol` | OneLift/ComparisonOperator/ThreeExchanges | LowerBound／OneLift/ComparisonOperator/ThreeExchanges | ○ |  |  |
| 15 | `Rows.stdClassSumNegPhase` | OneLift/ComparisonOperator/ThreeExchanges | LowerBound／OneLift/ComparisonOperator/ThreeExchanges | ○ |  |  |
| 16 | `Data.ideal_untwistedModulus_eq_span` | OneLift/ExchangeData | LowerBound／OneLift/ExchangeData | × | AutomorphicForm（AutomorphicForm/Levels） | untwistedModulus は twistModulus（Levels へ動く）の自明なひねりの場合。レベルの決まりに従えば Levels。依存の下限は AutomorphicForm（後者は NumberTheory の span_piM も使う） |
| 17 | `Data.isTameFor_twistedChiMPow` | OneLift/ExchangeData | LowerBound／OneLift/ExchangeData | ○ |  |  |
| 18 | `Data.nStar_pos` | OneLift/ExchangeData | LowerBound／OneLift/ExchangeData | ○ |  |  |
| 19 | `Data.untwistedModulus` | OneLift/ExchangeData | LowerBound／OneLift/ExchangeData | × | AutomorphicForm（AutomorphicForm/Levels） | untwistedModulus は twistModulus（Levels へ動く）の自明なひねりの場合。レベルの決まりに従えば Levels。依存の下限は AutomorphicForm（後者は NumberTheory の span_piM も使う） |
| 20 | `DescentPair.HyperplaneSumsAnnihilate` | OneLift/FalseLifts/BottomOfTower | LowerBound／OneLift/FalseLifts/BottomOfTower | ○ |  |  |
| 21 | `DescentPair.blockAction_mulSingle_inl` | OneLift/FalseLifts/BottomOfTower | LowerBound／OneLift/FalseLifts/BottomOfTower | ○ |  |  |
| 22 | `DescentPair.cosetIndicator_leftMul_inv_of_fixed` | OneLift/FalseLifts/BottomOfTower | LowerBound／OneLift/FalseLifts/BottomOfTower | ○ |  |  |
| 23 | `DescentPair.descentPairing_apply` | OneLift/FalseLifts/BottomOfTower | LowerBound／OneLift/FalseLifts/BottomOfTower | ○ |  |  |
| 24 | `DescentPair.mem_levelGroup_of_reduceAt` | OneLift/FalseLifts/BottomOfTower | LowerBound／OneLift/FalseLifts/BottomOfTower | ○ |  |  |
| 25 | `DescentPair.translatedBlockEntries_spec` | OneLift/FalseLifts/BottomOfTower | LowerBound／OneLift/FalseLifts/BottomOfTower | ○ |  |  |
| 26 | `IsAnnihilatingRow` | OneLift/FalseLifts/BottomOfTower | LowerBound／OneLift/FalseLifts/BottomOfTower | ○ |  |  |
| 27 | `cosetIndicator_factorialIdele` | OneLift/FalseLifts/BottomOfTower | LowerBound／OneLift/FalseLifts/BottomOfTower | ○ |  |  |
| 28 | `hyperplaneSum_zero` | OneLift/FalseLifts/BottomOfTower | LowerBound／OneLift/FalseLifts/BottomOfTower | ○ |  |  |
| 29 | `Data.IsRegularFamily.heightLe_of_eq_zpow_mul` | OneLift/TwistRatios/TwistedRatio | LowerBound／OneLift/TwistRatios/TwistedRatio | ○ |  |  |
| 30 | `Data.towerExp_ne_zero` | Foundation/Fields/Sizes | Setting／Foundation/Fields/Sizes | ○ |  |  |
| 31 | `Data.instFactPrimeLevelPrime` | Reduction/Data/AdmissibleData | Setting／Reduction/Data/AdmissibleData | ○ |  |  |
| 32 | `Data.m_mem` | Reduction/Data/AdmissibleData | Setting／Reduction/Data/AdmissibleData | ○ |  |  |
| 33 | `Data.piN_mul_star` | Reduction/Data/AdmissibleData | Setting／Reduction/Data/AdmissibleData | ○ |  |  |
| 34 | `Data.r_mem` | Reduction/Data/AdmissibleData | Setting／Reduction/Data/AdmissibleData | ○ |  |  |
| 35 | `Data.towerExp` | Reduction/Data/AdmissibleData | Setting／Reduction/Data/AdmissibleData | ○ |  |  |
| 36 | `Data.towerExp_le` | Reduction/Data/AdmissibleData | Setting／Reduction/Data/AdmissibleData | ○ |  |  |
| 37 | `Parameters.latticeModule_cmCurve` | Derivatives/FormalGroup/CMCurve | ThetaFunction／Derivatives/FormalGroup/CMCurve | × | Setting（Setting/CMConstants） | cmCurve・cmPeriod を定める性質（格子が Ω₀𝓞_K）。定義が Setting へ行くのに、その性質だけが ThetaFunction の 1 宣言のファイルに残る。依存の下限は Setting |
| 38 | `Parameters.exists_isThetaProduct_of_fourierRepresentatives` | Derivatives/Vacuum/IntegralVacuum | ThetaFunction／Derivatives/Vacuum/IntegralVacuum | ○ |  |  |
| 39 | `Parameters.exists_smul_vac_eq_sum_of_fourierRepresentatives` | Derivatives/Vacuum/IntegralVacuum | ThetaFunction／Derivatives/Vacuum/IntegralVacuum | ○ |  |  |
| 40 | `Parameters.firstNonzeroFourierIndex` | Derivatives/Vacuum/IntegralVacuum | ThetaFunction／Derivatives/Vacuum/IntegralVacuum | ○ |  |  |
| 41 | `Parameters.zetaCoord_smul` | Derivatives/Vacuum/IntegralVacuum | ThetaFunction／Derivatives/Vacuum/IntegralVacuum | ○ |  |  |
| 42 | `IsSplitLevel.integralMatrixLift` | Foundation/Objects/LiftLawsModuloN | ThetaLift／Foundation/Objects/LiftLawsModuloN | △ | NumberTheory（IsSplitLevel の算術としてまとめる） | N の上の素点での剰余・整性の算術。類 IsSplitLevel と直接の性質 5 つは NumberTheory へ出したのに、同じ族の算術が ThetaLift に残り、線引きが恣意的。LiftLawsModuloN の residueEquiv・reduction・residueOverN と一緒なら下ろせる |
| 43 | `IsSplitLevel.lastRowDatum_conj_diagNInv` | Foundation/Objects/LiftLawsModuloN | ThetaLift／Foundation/Objects/LiftLawsModuloN | ○ |  |  |
| 44 | `IsSplitLevel.liftFn_indicator_apply` | Foundation/Objects/LiftLawsModuloN | ThetaLift／Foundation/Objects/LiftLawsModuloN | ○ |  |  |
| 45 | `IsSplitLevel.primitiveLastColumnGL_smul` | Foundation/Objects/LiftLawsModuloN | ThetaLift／Foundation/Objects/LiftLawsModuloN | ○ |  |  |
| 46 | `IsSplitLevel.reductionGL` | Foundation/Objects/LiftLawsModuloN | ThetaLift／Foundation/Objects/LiftLawsModuloN | △ | NumberTheory（IsSplitLevel の算術としてまとめる） | N の上の素点での剰余・整性の算術。類 IsSplitLevel と直接の性質 5 つは NumberTheory へ出したのに、同じ族の算術が ThetaLift に残り、線引きが恣意的。LiftLawsModuloN の residueEquiv・reduction・residueOverN と一緒なら下ろせる |
| 47 | `IsSplitLevel.reduction_eq_iff` | Foundation/Objects/LiftLawsModuloN | ThetaLift／Foundation/Objects/LiftLawsModuloN | △ | NumberTheory（IsSplitLevel の算術としてまとめる） | N の上の素点での剰余・整性の算術。類 IsSplitLevel と直接の性質 5 つは NumberTheory へ出したのに、同じ族の算術が ThetaLift に残り、線引きが恣意的。LiftLawsModuloN の residueEquiv・reduction・residueOverN と一緒なら下ろせる |
| 48 | `LValueData.isWeightedHomogeneous_schur_at_place` | OneLift/HeckeValues/CharacterLift | ThetaLift／OneLift/HeckeValues/CharacterLift | ○ |  |  |
| 49 | `LValueData.toLevelPlaces` | OneLift/HeckeValues/CharacterLift | ThetaLift／OneLift/HeckeValues/CharacterLift | ○ |  |  |
| 50 | `stdLineHom` | OneLift/HeckeValues/CharacterLift | ThetaLift／OneLift/HeckeValues/CharacterLift | ○ |  |  |
| 51 | `Seesaw.IsAdmissibleCombination.pure` | UpperBound/Objects/AdmissibleCombinations | ThetaLift／UpperBound/Objects/AdmissibleCombinations | ○ |  |  |
| 52 | `Seesaw.card_residueRing_pi_dvd` | UpperBound/Objects/AdmissibleCombinations | ThetaLift／UpperBound/Objects/AdmissibleCombinations | △ | NumberTheory | 分母と剰余環の位数の算術（後者は New の何も使わない）。許される組合せの道具箱にあってもよいが、数論の事実 |
| 53 | `Seesaw.div_mem_integralAway` | UpperBound/Objects/AdmissibleCombinations | ThetaLift／UpperBound/Objects/AdmissibleCombinations | △ | NumberTheory | 分母と剰余環の位数の算術（後者は New の何も使わない）。許される組合せの道具箱にあってもよいが、数論の事実 |
| 54 | `Data.restrictTranslation` | UpperBound/Divisibility/ChainValuation | UpperBound／UpperBound/Divisibility/ChainValuation | ○ |  |  |
| 55 | `Data.liftQuotient` | UpperBound/Size/Estimates | UpperBound／UpperBound/Size/Estimates | ○ |  |  |
| 56 | `Data.RamifiedSourceForm` | UpperBound/Size/ShortColumns | UpperBound／UpperBound/Size/ShortColumns | ○ |  |  |
| 57 | `Data.algFormCentralRep_scalingGenerator_pow` | UpperBound/Size/ShortColumns | UpperBound／UpperBound/Size/ShortColumns | ○ |  |  |
| 58 | `Data.cast_N_sub_one_ne_zero` | UpperBound/Size/ShortColumns | UpperBound／UpperBound/Size/ShortColumns | ○ |  |  |
| 59 | `Data.scalarFin_scalingGenerator_mem_maxCompactAt` | UpperBound/Size/ShortColumns | UpperBound／UpperBound/Size/ShortColumns | ○ |  |  |
| 60 | `span_setOf_mem_eq_top_of_eq_range` | UpperBound/Size/ShortColumns | UpperBound／UpperBound/Size/ShortColumns | ○ |  |  |
| 61 | `Data.X` | Foundation/Objects/LabelsAndIndexTypes | YoungDiagram／Foundation/Objects/LabelsAndIndexTypes | ○ |  |  |
| 62 | `Data.paramW` | Foundation/Objects/LabelsAndIndexTypes | YoungDiagram／Foundation/Objects/LabelsAndIndexTypes | ○ |  |  |
| 63 | `IsAllowedPolynomial.isLabel` | Foundation/Objects/LabelsAndIndexTypes | YoungDiagram／Foundation/Objects/LabelsAndIndexTypes | ○ |  |  |

判定の数：○ 53、△ 6、× 4（合わせて 63）

### 全数：Rows.lean

| # | 宣言 | 今のファイル | 案（まとまり／ファイル） | 判定 | 勧める行き先 | 理由・注記 |
|---|---|---|---|---|---|---|
| 1 | `Shape.besselIndexEquiv` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Spaces | ○ |  |  |
| 2 | `Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg` | UpperBound/Objects/Rows | YoungDiagram／YoungDiagram/TargetParameter | ○ |  |  |
| 3 | `Data.normQ_mem_and_notMem_of_mem_Q` | UpperBound/Objects/Rows | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 4 | `Data.levelPlaces` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Levels | ○ |  |  |
| 5 | `Data.twistModulus` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Levels | ○ |  |  |
| 6 | `Data.nonempty_modulus_places` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Levels | ○ |  |  |
| 7 | `Data.chosenIdele` | UpperBound/Objects/Rows | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 8 | `Data.valued_chosenIdele` | UpperBound/Objects/Rows | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 9 | `Data.chosenIdele_apply_of_not_isChosen` | UpperBound/Objects/Rows | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 10 | `Data.ideleA` | UpperBound/Objects/Rows | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 11 | `Data.piNIdele` | UpperBound/Objects/Rows | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 12 | `Data.isSplitSquarefree_piNIdele` | UpperBound/Objects/Rows | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 13 | `Data.latticeScale` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Spaces | ○ |  |  |
| 14 | `Data.indexEquivY` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Spaces | ○ |  |  |
| 15 | `Data.exists_space_isStd_of_le_and_gram_eq_of_lt` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Spaces | ○ |  |  |
| 16 | `Data.spaceY` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Spaces | ○ |  |  |
| 17 | `Data.isStd_spaceY_of_le` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Spaces | ○ |  |  |
| 18 | `Data.spaceY_gram_eq` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Spaces | ○ |  |  |
| 19 | `Data.isUnit_gradedLatticeBasis` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Spaces | ○ |  |  |
| 20 | `Data.spaceYFiniteChange` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Spaces | ○ |  |  |
| 21 | `Data.spaceY_xFin_eq` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Spaces | ○ |  |  |
| 22 | `(private) Data.spaceYFiniteChange_eq_of_xFin_eq` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Spaces | ○ |  |  |
| 23 | `Data.spaceYFiniteChange_mem` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Spaces | ○ |  |  |
| 24 | `Data.spaceYFiniteChange_spec` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Spaces | ○ |  |  |
| 25 | `Data.isStd_spaceY_last` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Spaces | ○ |  |  |
| 26 | `Data.spaceW` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Spaces | ○ |  |  |
| 27 | `Data.PrincipalForm` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Forms | ○ |  |  |
| 28 | `Data.principalForm_eq_levelSpace` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Forms | ○ |  |  |
| 29 | `Data.principalRep` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Forms | ○ |  |  |
| 30 | `Data.GoodForm` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Forms | ○ |  |  |
| 31 | `Data.TargetForm` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Forms | ○ |  |  |
| 32 | `Data.targetDim` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Forms | ○ |  |  |
| 33 | `Data.descentPair` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | ○ |  |  |
| 34 | `Data.inclY` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | ○ |  |  |
| 35 | `Data.liftTamePart_eq_of_mem_Q` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | ○ |  |  |
| 36 | `Data.levelY` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Levels | ○ |  |  |
| 37 | `Data.levelY_le_chosenLevel` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Levels | ○ |  |  |
| 38 | `Data.LevelReductionsY` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | ○ |  |  |
| 39 | `Data.pointDatumY` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | ○ |  |  |
| 40 | `Data.thetaKernelY` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | ○ |  |  |
| 41 | `Data.chainTamePart` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | ○ |  |  |
| 42 | `Data.thetaKernelY_omega_pointDatumY_eq_smul` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | ○ |  |  |
| 43 | `Data.instIsStdERowIndexSpaceWM` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Spaces | ○ |  |  |
| 44 | `Data.hasGap_signsY_paramW` | UpperBound/Objects/Rows | YoungDiagram／YoungDiagram/TargetParameter | ○ |  |  |
| 45 | `Data.hasGap_paramW` | UpperBound/Objects/Rows | YoungDiagram／YoungDiagram/TargetParameter | ○ |  |  |
| 46 | `Data.isCuspKernel_typeKernel_paramW` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Forms | ○ |  |  |
| 47 | `Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForm` | UpperBound/Objects/Rows | AutomorphicForm／AutomorphicForm/Forms | ○ |  |  |
| 48 | `Data.card_Y_le` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | △ | YoungDiagram（TargetParameter か LabelsAndIndexTypes） | 符号・番号付け・添字の数え上げで、降下の組を使わない。hasGap_paramW などを「パラメータと符号だけの話」として YoungDiagram に出した理由がそのまま当てはまる（依存の下限は YoungDiagram） |
| 49 | `Data.isHCParam_paramY` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | ○ |  |  |
| 50 | `Data.card_rowIndex_sum_fin` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | △ | YoungDiagram（TargetParameter か LabelsAndIndexTypes） | 符号・番号付け・添字の数え上げで、降下の組を使わない。hasGap_paramW などを「パラメータと符号だけの話」として YoungDiagram に出した理由がそのまま当てはまる（依存の下限は YoungDiagram） |
| 51 | `Data.card_filter_basisNumber` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | △ | YoungDiagram（TargetParameter か LabelsAndIndexTypes） | 符号・番号付け・添字の数え上げで、降下の組を使わない。hasGap_paramW などを「パラメータと符号だけの話」として YoungDiagram に出した理由がそのまま当てはまる（依存の下限は YoungDiagram） |
| 52 | `Data.paramW_lt_iff` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | △ | YoungDiagram（TargetParameter か LabelsAndIndexTypes） | 符号・番号付け・添字の数え上げで、降下の組を使わない。hasGap_paramW などを「パラメータと符号だけの話」として YoungDiagram に出した理由がそのまま当てはまる（依存の下限は YoungDiagram） |
| 53 | `Data.negCount_signsW` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | △ | YoungDiagram（TargetParameter か LabelsAndIndexTypes） | 符号・番号付け・添字の数え上げで、降下の組を使わない。hasGap_paramW などを「パラメータと符号だけの話」として YoungDiagram に出した理由がそのまま当てはまる（依存の下限は YoungDiagram） |
| 54 | `Data.sum_Ioo_posRank_columnCount_descentPair` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | ○ |  |  |
| 55 | `Data.hcParameter_descentPair` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | ○ |  |  |
| 56 | `Data.descentCentres` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | ○ |  |  |
| 57 | `Data.descentCentres_centre` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | ○ |  |  |
| 58 | `Data.sign_descentCentres` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | ○ |  |  |
| 59 | `Data.isParam_paramW` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | ○ |  |  |
| 60 | `Data.hcParameter_descentPair_sub` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | ○ |  |  |
| 61 | `Data.isParam_paramV` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | ○ |  |  |
| 62 | `Data.paramsCorrespond_descentPair` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | ○ |  |  |
| 63 | `Data.fitsParams_descentPair` | UpperBound/Objects/Rows | ThetaLift／UpperBound/Objects/Rows | ○ |  |  |

判定の数：○ 58、△ 5、× 0（合わせて 63）

### 全数：Columns.lean

| # | 宣言 | 今のファイル | 案（まとまり／ファイル） | 判定 | 勧める行き先 | 理由・注記 |
|---|---|---|---|---|---|---|
| 1 | `scalarFin_atPlace` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 2 | `Seesaw.pairWeilFinite_scalarFin` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 3 | `Seesaw.poleColumn` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 4 | `Seesaw.poleRow` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 5 | `Seesaw.poleColumn_apply_eq_zero` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 6 | `Seesaw.poleRow_apply_eq_zero` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 7 | `Seesaw.doubleLiftGluing` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 8 | `Space.vacuumProjFinPart` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 9 | `IsSplitLevel.detCharAt` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 10 | `IsSplitLevel.schrodingerOpAt` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 11 | `IsSplitLevel.embedGL` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 12 | `IsSplitLevel.atPlaces_embedGL` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 13 | `IsSplitLevel.atPlace_embedGL_diagN` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 14 | `IsSplitLevel.embedGL_mem_supportedOn` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 15 | `IsSplitLevel.isConjDisjoint` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | △ | NumberTheory（IsSplitLevel の算術としてまとめる） | N の上の素点での剰余・整性の算術。類 IsSplitLevel と直接の性質 5 つは NumberTheory へ出したのに、同じ族の算術が ThetaLift に残り、線引きが恣意的。LiftLawsModuloN の residueEquiv・reduction・residueOverN と一緒なら下ろせる |
| 16 | `IsSplitLevel.natCast_level_mem` | UpperBound/Objects/Columns | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 17 | `IsSplitLevel.mem_integralAbove_of_inclGL_eq` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 18 | `IsSplitLevel.reduction_eq_iff_idem_mul_mem` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | △ | NumberTheory（IsSplitLevel の算術としてまとめる） | N の上の素点での剰余・整性の算術。類 IsSplitLevel と直接の性質 5 つは NumberTheory へ出したのに、同じ族の算術が ThetaLift に残り、線引きが恣意的。LiftLawsModuloN の residueEquiv・reduction・residueOverN と一緒なら下ろせる |
| 19 | `IsSplitLevel.splitScalarUnit` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 20 | `IsSplitLevel.splitScalarUnit_spec` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 21 | `IsSplitLevel.liftFn_eq_residueDatum` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 22 | `IsSplitLevel.isSchwartzBruhat_liftFn` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 23 | `IsSplitLevel.isSchwartzBruhat_liftFn_mul` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 24 | `IsSplitLevel.pairWeilFinite_schrodingerOpAt` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 25 | `IsSplitLevel.detCharAt_inclGL` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 26 | `IsSplitLevel.norm_detCharAt_diagN_anti` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 27 | `IsSplitLevel.diagN_eq_sdiff_mul` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 28 | `IsSplitLevel.integralResidueInput` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | △ | NumberTheory（IsSplitLevel の算術としてまとめる） | N の上の素点での剰余・整性の算術。類 IsSplitLevel と直接の性質 5 つは NumberTheory へ出したのに、同じ族の算術が ThetaLift に残り、線引きが恣意的。LiftLawsModuloN の residueEquiv・reduction・residueOverN と一緒なら下ろせる |
| 29 | `IsSplitLevel.residueTranslation` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | △ | NumberTheory（IsSplitLevel の算術としてまとめる） | N の上の素点での剰余・整性の算術。類 IsSplitLevel と直接の性質 5 つは NumberTheory へ出したのに、同じ族の算術が ThetaLift に残り、線引きが恣意的。LiftLawsModuloN の residueEquiv・reduction・residueOverN と一緒なら下ろせる |
| 30 | `IsSplitLevel.residueTranslation_spec` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | △ | NumberTheory（IsSplitLevel の算術としてまとめる） | N の上の素点での剰余・整性の算術。類 IsSplitLevel と直接の性質 5 つは NumberTheory へ出したのに、同じ族の算術が ThetaLift に残り、線引きが恣意的。LiftLawsModuloN の residueEquiv・reduction・residueOverN と一緒なら下ろせる |
| 31 | `IsSplitLevel.star_residueOverN_mul_self` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | △ | NumberTheory（IsSplitLevel の算術としてまとめる） | N の上の素点での剰余・整性の算術。類 IsSplitLevel と直接の性質 5 つは NumberTheory へ出したのに、同じ族の算術が ThetaLift に残り、線引きが恣意的。LiftLawsModuloN の residueEquiv・reduction・residueOverN と一緒なら下ろせる |
| 32 | `IsSplitLevel.idem_add_star_eq` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | △ | NumberTheory（IsSplitLevel の算術としてまとめる） | N の上の素点での剰余・整性の算術。類 IsSplitLevel と直接の性質 5 つは NumberTheory へ出したのに、同じ族の算術が ThetaLift に残り、線引きが恣意的。LiftLawsModuloN の residueEquiv・reduction・residueOverN と一緒なら下ろせる |
| 33 | `IsSplitLevel.gluedResidueClass` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | △ | NumberTheory（IsSplitLevel の算術としてまとめる） | N の上の素点での剰余・整性の算術。類 IsSplitLevel と直接の性質 5 つは NumberTheory へ出したのに、同じ族の算術が ThetaLift に残り、線引きが恣意的。LiftLawsModuloN の residueEquiv・reduction・residueOverN と一緒なら下ろせる |
| 34 | `IsSplitLevel.gluedResidueClass_spec` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | △ | NumberTheory（IsSplitLevel の算術としてまとめる） | N の上の素点での剰余・整性の算術。類 IsSplitLevel と直接の性質 5 つは NumberTheory へ出したのに、同じ族の算術が ThetaLift に残り、線引きが恣意的。LiftLawsModuloN の residueEquiv・reduction・residueOverN と一緒なら下ろせる |
| 35 | `IsSplitLevel.sum_translate_eq_gluedDatum` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 36 | `IsSplitLevel.doubleLiftGluing_eq_sum_schrodingerOpAt` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 37 | `Data.piN_ne_zero` | UpperBound/Objects/Columns | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 38 | `Data.piNPlaces` | UpperBound/Objects/Columns | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 39 | `Data.mem_piNPlaces` | UpperBound/Objects/Columns | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 40 | `Data.star_mem_piNPlaces_iff` | UpperBound/Objects/Columns | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 41 | `Data.isSplitLevel_piNPlaces` | UpperBound/Objects/Columns | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 42 | `Data.card_piNPlaces` | UpperBound/Objects/Columns | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 43 | `Data.levelX` | UpperBound/Objects/Columns | AutomorphicForm／AutomorphicForm/Levels | ○ |  |  |
| 44 | `Data.principalLevel_le_levelX` | UpperBound/Objects/Columns | AutomorphicForm／AutomorphicForm/Levels | ○ |  |  |
| 45 | `Data.isLevel_levelX` | UpperBound/Objects/Columns | AutomorphicForm／AutomorphicForm/Levels | ○ |  |  |
| 46 | `Data.lastIndexEquiv` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 47 | `Data.card_X` | UpperBound/Objects/Columns | YoungDiagram／Foundation/Objects/LabelsAndIndexTypes | ○ |  |  |
| 48 | `Data.card_Y_m` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 49 | `Data.cast_diagramWeight_columnCount` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 50 | `Data.IsBranchingMap` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 51 | `Data.IsBranchingMap.mul_weylRep` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 52 | `Data.IsBranchingMap.weylNormSq_le` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 53 | `Data.IsBranchingMap.spans` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 54 | `Data.tallColumnBoxBound` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 55 | `Data.tallColumnBoxBound_spec` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 56 | `Data.branchingColumnSplit` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 57 | `Data.branching` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 58 | `Data.isBranchingMap_branching` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 59 | `Data.classAut_levelX_zero_eq_bot` | UpperBound/Objects/Columns | AutomorphicForm／AutomorphicForm/Levels | ○ |  |  |
| 60 | `Data.FormX` | UpperBound/Objects/Columns | AutomorphicForm／AutomorphicForm/SourceForms | ○ |  |  |
| 61 | `Data.LevelFormX` | UpperBound/Objects/Columns | AutomorphicForm／AutomorphicForm/SourceForms | ○ |  |  |
| 62 | `Data.SourceForm` | UpperBound/Objects/Columns | AutomorphicForm／AutomorphicForm/SourceForms | ○ |  |  |
| 63 | `Data.borderU` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 64 | `Data.restrictToY` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 65 | `Data.isLiftWeight_columnCount` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 66 | `Data.homX` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 67 | `Data.liftKernel` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 68 | `Data.liftKernel_ω` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 69 | `Data.Translations` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 70 | `Data.translateDatum` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 71 | `Data.chainCombination` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 72 | `Data.restrictedChain` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 73 | `Data.m_eq_two_mul_varrho_add_two` | UpperBound/Objects/Columns | YoungDiagram／Foundation/Objects/LabelsAndIndexTypes | ○ |  |  |
| 74 | `Data.gluedDoubleLiftDatum` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 75 | `Data.admissibleTranslations` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 76 | `Data.ChainTensor` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 77 | `Data.ChainTensor.IsInvariant` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 78 | `Data.gluedVacuum` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 79 | `Data.plainTensor` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 80 | `Data.gluedTensor` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 81 | `Data.supportedTranslations` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 82 | `Data.IsChainDatum` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 83 | `Data.IsChainDatum.toIsAdmissibleCoeffs` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 84 | `Data.IsChainDatum.isInvariant` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 85 | `Data.IsChainDatum.mem_admissibleTranslations` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 86 | `Data.restrictToYOfEq` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 87 | `Data.restrictToYOfEq_apply` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 88 | `Data.chainOfTensor` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 89 | `Data.compositeLift` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 90 | `Data.IsWeakChainDatum` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 91 | `Data.IsWeakChainDatum.toIsAdmissibleCoeffs` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |
| 92 | `Data.IsWeakChainDatum.isJointlyInvariant` | UpperBound/Objects/Columns | ThetaLift／UpperBound/Objects/Columns | ○ |  |  |

判定の数：○ 83、△ 9、× 0（合わせて 92）

### 全数：FitTwists.lean

| # | 宣言 | 今のファイル | 案（まとまり／ファイル） | 判定 | 勧める行き先 | 理由・注記 |
|---|---|---|---|---|---|---|
| 1 | `Data.Twist.toAutChar_one` | Determinant/Twist/FitTwists | NumberTheory／Foundation/Fields/LevelAndTwists | ○ |  |  |
| 2 | `Data.Twist.Q_one` | Determinant/Twist/FitTwists | NumberTheory／Foundation/Fields/LevelAndTwists | ○ |  |  |
| 3 | `Data.MFoldTwist.toTwist_one` | Determinant/Twist/FitTwists | NumberTheory／Foundation/Fields/LevelAndTwists | ○ |  |  |
| 4 | `Data.toAutChar_one_and_toTwist_one_and_Q_one` | Determinant/Twist/FitTwists | NumberTheory／Foundation/Fields/LevelAndTwists | ○ |  |  |
| 5 | `Data.CriticalPair.ratio` | Determinant/Twist/FitTwists | NumberTheory／NumberTheory/LValues/TwistRatio | ○ |  |  |
| 6 | `Data.goodLift` | Determinant/Twist/FitTwists | ThetaLift／ThetaLift/GoodLifts | ○ |  |  |
| 7 | `Data.CriticalPair.IsMainPair.isRamified` | Determinant/Twist/FitTwists | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 8 | `Data.denominatorBudget` | Determinant/Twist/FitTwists | GoodTwists／GoodTwists/Statement | ○ |  |  |
| 9 | `Data.ClearsProjection` | Determinant/Twist/FitTwists | GoodTwists／GoodTwists/Statement | ○ |  |  |
| 10 | `Data.HasDenominatorsLe` | Determinant/Twist/FitTwists | GoodTwists／GoodTwists/Statement | ○ |  |  |
| 11 | `Data.HasDenominatorsLe.clearsProjection` | Determinant/Twist/FitTwists | GoodTwists／GoodTwists/Statement | ○ |  |  |
| 12 | `Data.HasDenominatorsLe.mainPair` | Determinant/Twist/FitTwists | GoodTwists／GoodTwists/Statement | ○ |  |  |
| 13 | `Data.IsDenominatorBound` | Determinant/Twist/FitTwists | GoodTwists／GoodTwists/Statement | ○ |  |  |
| 14 | `Data.IsDenominatorBound.sum_le` | Determinant/Twist/FitTwists | GoodTwists／GoodTwists/Statement | ○ |  |  |
| 15 | `Data.IsDenominatorBound.hasDenominatorsLe` | Determinant/Twist/FitTwists | GoodTwists／GoodTwists/Statement | ○ |  |  |
| 16 | `Data.IsNegligible` | Determinant/Twist/FitTwists | GoodTwists／GoodTwists/Statement | ○ |  |  |
| 17 | `Data.IsNegligible.nonneg` | Determinant/Twist/FitTwists | GoodTwists／GoodTwists/Statement | ○ |  |  |
| 18 | `Data.IsNegligible.sum_mul_log_le` | Determinant/Twist/FitTwists | GoodTwists／GoodTwists/Statement | ○ |  |  |
| 19 | `Data.HasSmallRatios` | Determinant/Twist/FitTwists | GoodTwists／GoodTwists/Statement | ○ |  |  |
| 20 | `Data.HasSmallRatios.coprime` | Determinant/Twist/FitTwists | GoodTwists／GoodTwists/Statement | ○ |  |  |
| 21 | `Data.HasSmallRatios.height_le` | Determinant/Twist/FitTwists | GoodTwists／GoodTwists/Statement | ○ |  |  |
| 22 | `Data.regularDenominatorBound` | Determinant/Twist/FitTwists | GoodTwists／GoodTwists/Statement | ○ |  |  |
| 23 | `Data.IsRegularFamily` | Determinant/Twist/FitTwists | GoodTwists／GoodTwists/Statement | ○ |  |  |
| 24 | `Data.IsRegularFamily.toHasSmallRatios` | Determinant/Twist/FitTwists | GoodTwists／GoodTwists/Statement | ○ |  |  |
| 25 | `Data.IsRegularFamily.denominatorBound_spec` | Determinant/Twist/FitTwists | GoodTwists／GoodTwists/Statement | ○ |  |  |

判定の数：○ 25、△ 0、× 0（合わせて 25）

### 全数：TestedForms.lean

| # | 宣言 | 今のファイル | 案（まとまり／ファイル） | 判定 | 勧める行き先 | 理由・注記 |
|---|---|---|---|---|---|---|
| 1 | `Rows.IsPointLift` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/PointForms | ○ |  |  |
| 2 | `Rows.IsPointLift.mem_supportedOn` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/PointForms | ○ |  |  |
| 3 | `Rows.IsPointLift.columns_eq` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/PointForms | ○ |  |  |
| 4 | `Rows.IsPointLift.rows_eq` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/PointForms | ○ |  |  |
| 5 | `Rows.pointLiftResidueFamily` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/PointForms | ○ |  |  |
| 6 | `Rows.pointLiftResidueFamily_spec` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/PointForms | ○ |  |  |
| 7 | `Rows.exists_isPointLift` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/PointForms | ○ |  |  |
| 8 | `Rows.classForm` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/PointForms | ○ |  |  |
| 9 | `Rows.inner_eq_stdClassSum_gramForm` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/PointForms | ○ |  |  |
| 10 | `Rows.inner_classForm` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/PointForms | ○ |  |  |
| 11 | `Rows.normalizedDescent_classForm` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/PointForms | ○ |  |  |
| 12 | `Rows.pointLift` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/PointForms | ○ |  |  |
| 13 | `Rows.isPointLift_pointLift` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/PointForms | ○ |  |  |
| 14 | `Rows.pointForm` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/PointForms | ○ |  |  |
| 15 | `Rows.inner_pointForm` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/PointForms | ○ |  |  |
| 16 | `Rows.pointFormDatum` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/PointForms | ○ |  |  |
| 17 | `Rows.residueBlockDatum_inv_pointLift_mul` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/PointForms | ○ |  |  |
| 18 | `Rows.normalizedDescent_pointForm` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/PointForms | ○ |  |  |
| 19 | `DescentPair.invariantFormPairing` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | ○ |  |  |
| 20 | `DescentPair.invariantFormPairing_spec` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | ○ |  |  |
| 21 | `LevelPlaces.LevelForm.innerAt_heckePolyOnForms` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | ○ |  |  |
| 22 | `DescentPair.groupAlgAction` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | ○ |  |  |
| 23 | `DescentPair.falseLiftsAt` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | ○ |  |  |
| 24 | `DescentPair.IsOrthogonalToFalseLifts` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | ○ |  |  |
| 25 | `DescentPair.IsTestForm` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | ○ |  |  |
| 26 | `PadicPlace.ofIso` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | × | NumberTheory | ℂ ≃ ℚ̄_ℓ から作る ℓ 進の素点。New の何も使わず、降下・試験形式と関係が無い |
| 27 | `PadicPlace.ιₚ_ofIso` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | × | NumberTheory | ℂ ≃ ℚ̄_ℓ から作る ℓ 進の素点。New の何も使わず、降下・試験形式と関係が無い |
| 28 | `Selmer.DenominatorLe` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | ○ |  |  |
| 29 | `DescentPair.isOfFinOrder_prod_tamePart_det` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | ○ |  |  |
| 30 | `DescentPair.innerAt_formAction` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | ○ |  |  |
| 31 | `DescentPair.range_groupAlgAction_mem_invtSubmodule` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | ○ |  |  |
| 32 | `DescentPair.heckePolyOnForms_comm` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | ○ |  |  |
| 33 | `DescentPair.innerAt_groupAlgAction` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | ○ |  |  |
| 34 | `DescentPair.adjointHeckePolyOnForms` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | ○ |  |  |
| 35 | `DescentPair.adjointHeckePolyOnForms_spec` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | ○ |  |  |
| 36 | `DescentPair.innerAt_heckePolyOnForms_eq_zero` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | ○ |  |  |
| 37 | `DescentPair.orthogonal_range_heckePolyOnForms_le_ker` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | ○ |  |  |
| 38 | `DescentPair.normSqAt_eq_re_innerAt` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | ○ |  |  |
| 39 | `DescentPair.normSqAt_le_add_of_innerAt_eq_zero` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | ○ |  |  |
| 40 | `DescentPair.mem_sup_ker_sup_range_of_isOrthogonalToFalseLifts` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | ○ |  |  |
| 41 | `DescentPair.normSqAt_starProjection_le` | OneLift/TestedForms | ThetaLift／ThetaLift/Descent/FalseLifts | ○ |  |  |

判定の数：○ 39、△ 0、× 2（合わせて 41）

### 全数：ShortAndEnough.lean

| # | 宣言 | 今のファイル | 案（まとまり／ファイル） | 判定 | 勧める行き先 | 理由・注記 |
|---|---|---|---|---|---|---|
| 1 | `Data.divisibilityError` | Reduction/ShortAndEnough | UpperBound／UpperBound/Divisibility/RamifiedSources | ○ |  |  |
| 2 | `Data.divisibilityError_nonneg` | Reduction/ShortAndEnough | UpperBound／UpperBound/Divisibility/RamifiedSources | ○ |  |  |
| 3 | `Data.divisibilityError_eq_zero` | Reduction/ShortAndEnough | UpperBound／UpperBound/Divisibility/RamifiedSources | ○ |  |  |
| 4 | `Data.sum_divisibilityError_mul_log_le` | Reduction/ShortAndEnough | UpperBound／UpperBound/Divisibility/RamifiedSources | ○ |  |  |
| 5 | `Data.localRamifiedSourceModule` | Reduction/ShortAndEnough | UpperBound／UpperBound/Divisibility/RamifiedSources | ○ |  |  |
| 6 | `Data.localRamifiedSourceModule_spec` | Reduction/ShortAndEnough | UpperBound／UpperBound/Divisibility/RamifiedSources | ○ |  |  |
| 7 | `Data.gainExponent` | Reduction/ShortAndEnough | UpperBound／UpperBound/Divisibility/RamifiedSources | ○ |  |  |
| 8 | `Data.invGainFactor` | Reduction/ShortAndEnough | UpperBound／UpperBound/Divisibility/RamifiedSources | ○ |  |  |
| 9 | `Data.prime_of_mem_smallNonsplitPrimes_union` | Reduction/ShortAndEnough | UpperBound／UpperBound/Divisibility/RamifiedSources | ○ |  |  |
| 10 | `Data.invGainFactor_pos` | Reduction/ShortAndEnough | UpperBound／UpperBound/Divisibility/RamifiedSources | ○ |  |  |
| 11 | `Data.sum_log_smallNonsplitPrimes_union_le` | Reduction/ShortAndEnough | UpperBound／UpperBound/Divisibility/RamifiedSources | ○ |  |  |
| 12 | `Data.log_invGainFactor_le` | Reduction/ShortAndEnough | UpperBound／UpperBound/Divisibility/RamifiedSources | ○ |  |  |
| 13 | `Data.norm_invGainFactor` | Reduction/ShortAndEnough | UpperBound／UpperBound/Divisibility/RamifiedSources | ○ |  |  |
| 14 | `Data.seesawConst` | Reduction/ShortAndEnough | Spanning／Spanning/NormalizedPoincare | ○ |  |  |
| 15 | `Data.scaledInclusion` | Reduction/ShortAndEnough | Spanning／Spanning/NormalizedPoincare | ○ |  |  |
| 16 | `Data.projectedPoincare` | Reduction/ShortAndEnough | Spanning／Spanning/NormalizedPoincare | ○ |  |  |
| 17 | `Data.normalizedPoincare` | Reduction/ShortAndEnough | Spanning／Spanning/NormalizedPoincare | ○ |  |  |
| 18 | `Data.integralRamified` | Reduction/ShortAndEnough | UpperBound／UpperBound/Divisibility/RamifiedSources | ○ |  |  |
| 19 | `Data.exists_lowerChain_poincare_eq` | Reduction/ShortAndEnough | Spanning／Spanning/NormalizedPoincare | ○ |  |  |
| 20 | `Data.normSqAt_normalizedPoincare` | Reduction/ShortAndEnough | Main／Reduction/ShortAndEnough | ○ |  |  |
| 21 | `Data.span_short_integralRamified_eq_top` | Reduction/ShortAndEnough | Main／Reduction/ShortAndEnough | ○ |  |  |
| 22 | `Data.finrank_sourceForm_le_two_mul` | Reduction/ShortAndEnough | UpperBound／UpperBound/Divisibility/RamifiedSources | ○ |  |  |
| 23 | `Data.normalizedPoincare_mem_integralVectors` | Reduction/ShortAndEnough | Main／Reduction/ShortAndEnough | ○ |  |  |
| 24 | `Data.indexLe_of_mem_image_normalizedPoincare` | Reduction/ShortAndEnough | Main／Reduction/ShortAndEnough | ○ |  |  |
| 25 | `Data.indexLe_normalizedPoincare` | Reduction/ShortAndEnough | Main／Reduction/ShortAndEnough | ○ |  |  |
| 26 | `Data.range_normalizedPoincare` | Reduction/ShortAndEnough | Spanning／Spanning/NormalizedPoincare | ○ |  |  |
| 27 | `Data.five_halves_mul_one_add_log_le` | Reduction/ShortAndEnough | Spanning／Spanning/EnoughForms | ○ |  |  |
| 28 | `Data.targetDim_pos` | Reduction/ShortAndEnough | Spanning／Spanning/EnoughForms | ○ |  |  |
| 29 | `Data.bestGoodTranslateSubset` | Reduction/ShortAndEnough | Spanning／Spanning/EnoughForms | ○ |  |  |
| 30 | `Data.bestGoodTranslateSubset_spec` | Reduction/ShortAndEnough | Spanning／Spanning/EnoughForms | ○ |  |  |
| 31 | `Data.exists_le_finrank_iSup_range_normalizedPoincare` | Reduction/ShortAndEnough | Spanning／Spanning/EnoughForms | ○ |  |  |
| 32 | `Data.enough_forms` | Reduction/ShortAndEnough | Spanning／Spanning/EnoughForms | ○ |  |  |

判定の数：○ 32、△ 0、× 0（合わせて 32）

### 全数：LiftChains.lean

| # | 宣言 | 今のファイル | 案（まとまり／ファイル） | 判定 | 勧める行き先 | 理由・注記 |
|---|---|---|---|---|---|---|
| 1 | `chain` | Foundation/Objects/LiftChains | ThetaLift／Foundation/Objects/LiftChains | ○ |  |  |
| 2 | `TensorChain.lift_kernelLift_map_omega` | Foundation/Objects/LiftChains | ThetaLift／Foundation/Objects/LiftChains | ○ |  |  |
| 3 | `TensorChain.lift_algFormRep_of_map_eq` | Foundation/Objects/LiftChains | ThetaLift／Foundation/Objects/LiftChains | ○ |  |  |
| 4 | `chain_equivariant` | Foundation/Objects/LiftChains | ThetaLift／Foundation/Objects/LiftChains | ○ |  |  |
| 5 | `doubleLiftChain` | Foundation/Objects/LiftChains | ThetaLift／Foundation/Objects/LiftChains | ○ |  |  |
| 6 | `twoKernelAction` | Foundation/Objects/LiftChains | ThetaLift／Foundation/Objects/LiftChains | ○ |  |  |
| 7 | `tensorChainEvaluation` | Foundation/Objects/LiftChains | ThetaLift／Foundation/Objects/LiftChains | ○ |  |  |
| 8 | `tensorChainEvaluation_spec` | Foundation/Objects/LiftChains | ThetaLift／Foundation/Objects/LiftChains | ○ |  |  |
| 9 | `IsJointlyInvariant` | Foundation/Objects/LiftChains | ThetaLift／Foundation/Objects/LiftChains | ○ |  |  |
| 10 | `classPoints` | Foundation/Objects/LiftChains | ThetaLift／Foundation/Objects/LiftChains | ○ |  |  |
| 11 | `classPoints_of_le` | Foundation/Objects/LiftChains | ThetaLift／Foundation/Objects/LiftChains | ○ |  |  |
| 12 | `kernelProduct` | Foundation/Objects/LiftChains | ThetaLift／Foundation/Objects/LiftChains | ○ |  |  |
| 13 | `sum_classPoints_succ` | Foundation/Objects/LiftChains | ThetaLift／Foundation/Objects/LiftChains | ○ |  |  |
| 14 | `IsJointlyInvariant.sum_chain_eq_sum_kernelProduct` | Foundation/Objects/LiftChains | ThetaLift／Foundation/Objects/LiftChains | ○ |  |  |
| 15 | `kernelProduct_induction` | Foundation/Objects/LiftChains | ThetaLift／Foundation/Objects/LiftChains | ○ |  |  |
| 16 | `apply_kernelProduct_le_prod_mul` | Foundation/Objects/LiftChains | ThetaLift／Foundation/Objects/LiftChains | ○ |  |  |
| 17 | `IsJointlyInvariant.sum_chain_mem_nsmul` | Foundation/Objects/LiftChains | ThetaLift／Foundation/Objects/LiftChains | ○ |  |  |
| 18 | `Data.nonempty_infinitePlace_equiv_chosenPlace` | Foundation/Objects/LiftChains | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 19 | `Data.chosenEquiv` | Foundation/Objects/LiftChains | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 20 | `Data.card_chosenPlace` | Foundation/Objects/LiftChains | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 21 | `Data.v_N_eq_exp_neg_one` | Foundation/Objects/LiftChains | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 22 | `Data.piN_mul_star_eq_N_mul_one` | Foundation/Objects/LiftChains | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | △ | Setting（Reduction/Data/AdmissibleData、欄 piN_mul_star の隣） | データの欄 piN_mul_star の書き直し（因子 1 を書き出しただけ）。素点を使わない |
| 23 | `Data.intValuation_piN` | Foundation/Objects/LiftChains | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 24 | `Data.intValuation_piM` | Foundation/Objects/LiftChains | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 25 | `Data.chosenGroupOrder` | Foundation/Objects/LiftChains | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 26 | `Data.instNeZeroNatChosenGroupOrder` | Foundation/Objects/LiftChains | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 27 | `Data.prod_q_chosenPlace` | Foundation/Objects/LiftChains | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 28 | `Data.card_GL_resField_eq_card_GL_zmod` | Foundation/Objects/LiftChains | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 29 | `Data.card_pi_GL_chosenPlace` | Foundation/Objects/LiftChains | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 30 | `Data.chosenLevel` | Foundation/Objects/LiftChains | AutomorphicForm／AutomorphicForm/Levels | ○ |  |  |
| 31 | `Data.isChosen_star_iff` | Foundation/Objects/LiftChains | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 32 | `Data.card_GL_dvd_chosenGroupOrder` | Foundation/Objects/LiftChains | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 33 | `Data.isConjApart_chosenPlace` | Foundation/Objects/LiftChains | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 34 | `Data.range_chosenPlace` | Foundation/Objects/LiftChains | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 35 | `Data.principalLevel_le_chosenLevel` | Foundation/Objects/LiftChains | AutomorphicForm／AutomorphicForm/Levels | ○ |  |  |
| 36 | `Data.classAut_eq_bot_of_le_levelOf_chosenPlace` | Foundation/Objects/LiftChains | AutomorphicForm／AutomorphicForm/Levels | ○ |  |  |
| 37 | `Data.classAut_eq_bot_of_le_chosenLevel` | Foundation/Objects/LiftChains | AutomorphicForm／AutomorphicForm/Levels | ○ |  |  |
| 38 | `Data.card_classAut_dvd_chosenGroupOrder` | Foundation/Objects/LiftChains | AutomorphicForm／AutomorphicForm/Levels | ○ |  |  |
| 39 | `Data.IsChosen.not_star` | Foundation/Objects/LiftChains | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 40 | `Data.chiMLocal_zpow_ne_one_iff_isChosen` | Foundation/Objects/LiftChains | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 41 | `Data.instHasLogUpperCastRealQ₂TowerExpHDivLogBOfNat` | Foundation/Objects/LiftChains | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | × | Setting（Foundation/Fields/Sizes） | q₂ = (q₀d)^(s+6) ≤ exp(log b / 9) という、パラメータとデータの大きさの比べ。素点を使わない（依存の下限は Setting）。尺度の評価の置き場所は Sizes |
| 42 | `Data.log_chosenGroupOrder_le` | Foundation/Objects/LiftChains | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |
| 43 | `Data.instHasLogUpperLogCastRealChosenGroupOrderHMulOfNatLogX` | Foundation/Objects/LiftChains | NumberTheory／NumberTheory/Fields/ChosenPlaceFacts | ○ |  |  |

判定の数：○ 41、△ 1、× 1（合わせて 43）
