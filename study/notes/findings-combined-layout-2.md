# 配置の対応表（案）の更新：いまの版への付け替えと、層の切り直し

作業場：`/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/map2/`
リポジトリ、Lean、git には触っていません。ビルドもしていません。

## 1. 結論

1. **切り直しは成り立ちます。** 層の順「…→ 保型形式とテータの一般論 → ガロア表現の理論 → 鍵になる定理 → 持ち上げの塔 → 主な証明」で検査しました。(イ) は 65 本です。同じ版で前の切り方にしたときと同じ数で、増えません。
2. ガロア表現の理論の層は、交換・ポアンカレ写像・ヘッケの余長を使いません（0 辺）。
3. 良いひねりも、ほかの三つの鍵の定理を使いません（0 辺）。
4. 鍵の定理どうしの辺は、ポアンカレ写像 → 交換の 3 辺だけです。`firstCols` と `exists_firstCols_iff`（Lib/General/LinearAlgebra/PartnerAlgebra）の 2 宣言を線形代数（1）へ下ろせば、四つは互いに独立に並びます。
5. 交換・ポアンカレ写像・余長は、ガロア表現の理論も使いません（0 辺）。ガロア表現の理論を使う鍵の定理は、良いひねりだけです。
6. 辺はガロア表現の理論 → 保型形式とテータの一般論の向きだけで、1,705 辺あります。逆向きは 0 辺です。
7. **線は Lib と New の境目に引きました。**
   - Lib のガロアの部分（5,836 宣言）は「ガロア表現の理論」に置きました。
   - New/GoodTwists の全部（1,828 宣言）は「良いひねり」に置きました。
8. 迷った所は三つです。
   - Lifting（481 宣言）と LocalLoss（69 宣言）は、ガロアの側へ置いても (イ) が増えません。
   - Selmer・PrimeTriangles・AuxiliaryHecke をガロアの側へ置くと、(イ) が 5〜9 本増えます。
   - Periods（10 宣言）はガロア表現の話ではありません。テータ持ち上げ（15）へ置いても (イ) は増えません。
9. **いまの版（snap-20261203-3）へ付け替えた結果です。**
   - (ア) は 19,751 本 → 20,440 本です（+689 本）。主な理由は、上界・下界（22）で D を使う宣言が 1,289 個 → 1,351 個に増えたことです。
   - (イ) は 78 本 → 65 本です（−13 本）。消えた 13 本は、どれもレーンの移動で消えました。
   - 増えた (イ) は 0 本です。
10. ファイルの輪は 1 つ → 0 です。前の輪は、ファイルの分け方の案（FlatBaseChange）から出たものでした。その案は持ち越していません（7 節）。
11. ガロア表現の理論の層の 5,836 宣言のうち 5,597 宣言（96%）は、良いひねりと主な証明からしか使われません。この層は、良いひねりのための既知の理論の箱です。
12. 依存のデータの上だけで確かめました。Lean では試していません。

## 2. いまの版での検査（頼むこと 1）

読み方：機械の集計です（`carry.py`、`check2.py plan8 p8new`、`diffI.py`）。数え方は前と同じです。共有の `_proof_N` だけを通る辺は除き、自動生成の補題は親に寄せました。

**付け替えの方法**

- snap-20261203-1 と -2 の表は `study/private` にしかありませんでした。そのため読んでいません。
- 代わりに、前の版のグラフ（作業場 map の `graph.pkl`、snap-20261202-13）と、いまのグラフを宣言の名前で対応させました。
- いまの宣言 29,271 個のうち、28,631 個を前の宣言と対応させました。
  - 名前が同じもの：28,348 個。
  - snap-3 の `renamed.tsv` で引けたもの：198 個。
  - `private` で、モジュールの部分を除いた名前で引けたもの：85 個。
- 引けなかった 640 個は、いまのモジュールの多数決で割り当てました。
- 前の版に対応する宣言が 1 つも無いモジュールは 19 個ありました。依存を見て手で割り当てました（`fill.py` の `FILL`）。
- 宣言ごとの規則は次のとおりです。
  - 前の案で上書きされていた宣言（主題の違う所へ動かす予定のもの）が、前のモジュールの主な後継のモジュールに残っている場合：前の行き先のままにしました（まだ動いていない、とみなしました）。
  - それ以外の宣言：いまのモジュールの多数決の行き先にしました。
- レーンが下へ動かしたのに、多数決では前の行き先が残ったモジュールが 6 つありました。これらは、レーンの置き場所に合わせました（`fill.py` の `LANE`）。どれも (イ) は増えません。
  - `General/NumberTheory/CMBase` → 4。
  - `Adelic/UnitaryArithmetic/{SignedFrames,ClassStabilisers}` → 9。
  - `Adelic/AdelicMatrixSpaces/AdelicTorsion` → 4。
  - `Adelic/Adeles/Modulus` → 4。
  - `GaloisRep/QuadraticDescent/GrunwaldSteps` → 21。
- 前の案で主題を変える上書きは 284 宣言ありました。いまの状態は次のとおりです。
  - 103 宣言：レーンがもう動かしました。いまのモジュールの行き先と一致します。
  - 177 宣言：まだ動いていません。
  - 4 宣言：行き先が変わりました（`Modulus.primAddChar` の系。下を見てください）。
- ファイルだけを変える上書き（主題は同じ）は 53 宣言ありました。これは持ち越していません。

**数**（宣言の対）

| | 前（snap-20261202-13） | いま（snap-20261203-3） |
|---|---:|---:|
| 逆向きの辺 | 19,829 | 20,505 |
| (ア) D と大きさの仕組み、NT・YD の D つきの宣言へ | 19,751 | 20,440 |
| 　うち Setting へ | 19,383 | 20,104 |
| 　うち NT・YD の D つきの宣言へ | 368 | 336 |
| (イ) | 78 | 65 |
| ファイルの輪 | 1 | 0 |
| D を使う宣言 | 2,683 | 2,741 |

**(ア) の使う側ごとの変化**（前の数は、同じ規則で前のデータから数え直したものです。前の報告の表と少し違います）

| 使う側 | (ア) 前 | (ア) いま | D を使う宣言 前 → いま |
|---|---:|---:|---|
| 16a 添字と重さ | 1,529 | 1,528 | 172 → 172 |
| 16b レベルとひねり | 1,047 | 1,052 | 190 → 189 |
| 16c AF の D の層 | 1,937 | 1,962 | 224 → 230 |
| 16d ThetaLift の D の層 | 2,478 | 2,461 | 315 → 308 |
| 16e BesselPoincare | 1,382 | 1,354 | 104 → 102 |
| 22 上界・下界 | 10,210 | 10,920 | 1,289 → 1,351 |
| 23 素数の和と損失 | 1,114 | 1,114 | 125 → 125 |
| 6・14・15・18 | 54 | 49 | 12 → 11 |

- 増えた分のほとんどは 22 です。モジュールで見ると、LowerBound が +477 辺、UpperBound が +204 辺です。
- これは snap-20261203-1（HeightLe を除いた書き換え）で、D を使うモジュールが増えたためと読みました。新しくできたモジュールの例は `LowerBound/TheoremC` と `UpperBound/ProjectedPoincare*` です。推測を含みます。

**(イ) の主題の対ごとの比べ**

| 対 | 前 | いま | 変わった理由 |
|---|---:|---:|---|
| 4→6 | 9 | 0 | レーンが `Modulus` を `Adelic/Adeles/Modulus` へ動かしました。`primAddChar` の系の 4 宣言は `Weil/DualPair/Defs` に残り、13 になりました |
| 9→20 | 2 | 0 | HeckeData の private 2 宣言が、`eq_one_of_reduceAt_eq_one` と一緒に `Adelic/UnitaryArithmetic/ClassStabilisers` へ動きました |
| 5→9 | 4 | 2 | Grunwald の 2 宣言が `GaloisRep/QuadraticDescent/GrunwaldSteps` へ動きました |
| ほかの 18 対 | 63 | 63 | 変わっていません |

- 増えた (イ) は 0 本です。
- 残りのうち、レーンが動かしたのに消えなかったものは、次の三つです。
  - `Exchange.residueAt` の系 3 宣言：レーンはファイルを Weil/ExchangeCharacters（13）へ動かしました。12 に置いた `NumberTheory/Levels/LevelN` が、まだこれを使っています。
  - Avatar/HeckeBaseChange：ファイルごと GaloisRep/LocalGlobal へ動きました。中のヘッケ指標の 8 宣言は、まだ割っていません。
  - `symPowMatrix`：SchurModule はファイルごと General/LinearAlgebra へ動きました。`symPowMatrix` は、3 へ下ろす案の外でした。

**(イ) の残り 65 本**（主題の番号は前の報告と同じ。全部の一覧は `i_edges.tsv`）

| 対 | 辺 | 使われる側（代表） | 消す案（前の報告と同じ。試していない） |
|---|---:|---|---|
| 3→4、1→4 | 11＋6 | `valRingCp`、`PadicField` の instance 2（AdicCompletion）、`Exchange.negCount` | Mathlib の `PadicComplexInt` へ寄せる（候補 136）。寄せないなら 3 へ。`negCount` は 1 へ |
| 4→5 | 7 | EulerProduct の対数の評価 6 | 4 へ |
| 5→6 | 7 | Grunwald が使う `artinMap_star`・`conjGal` の系・`IsStep`。HeckeBaseChange の 3 宣言 | 5 へ |
| 12→13 | 7 | `idem_mul_star`、`Seesaw.commute_scalarFin`、`AutChar.spaceChar`、`Exchange.residueAt` の系 3 | 5・9・12 へ |
| 4→9、5→9、6→9 | 5＋2＋3 | `denseRange_Φ`、`ψf` の補題、`Gf`、`Weil.normNegOne`、`exists_unit_star_mul_self_eq`、`Set.Finite.conjClosure` | StrongApproximation の ψf・Φ の部分と Witt の 2 宣言を 4 へ |
| 1→2 | 3 | `measurePreserving_curry`・`_flip`、`one_le_re_of_mem_roots_charpoly_inv_mul` | 1 へ |
| 9→15、12→15 | 2＋2 | `Grading.unipotentChar`、`IsEquivariant.continuous`・`rat_mul`、private 1 | 9 へ |
| 10→9 | 2 | `wittTransportOrdered`（`_mul`） | 1 へ |
| 14→22 | 2 | NearPairs の `padicValNat_*` 2 | 3 か 4 へ |
| 3→1、3→2、3→11、4→21、9→18、10→12 | 各 1 | `instFactPrimeRingChar_lib`、`integral_integral_skew_product`、`symPowMatrix`、`Selmer.mem_span_row_mul_diagonal_mul_iff`、`mem_stdRatPoints_iff`、`hcParameter_strictAnti` | 使う側の主題へ下ろす |

## 3. 切り直しの線と検査（頼むこと 2）

読み方：線は、冒頭の注釈を読んで、依存のデータで確かめました。数は機械の集計です（`check2.py plan10`、`matrix.py`、`gtfiles.py`、`gtonly.py`、`plan10x.py`）。

**線の引き方**

基準は二つです。
- 既知の理論か、この証明のために新しく示したものか。注釈で判断しました。
- 依存のデータで、層の順が成り立つか。

Lib の部分は、人の挙げた範囲どおり、すべて既知の側に置きました。New/GoodTwists は、すべて良いひねりに置きました。Lib のガロアの部分で、New/GoodTwists を使う宣言は 0 個です。そのため、この線は依存の上で自然に成り立ちます。

**良いひねり（鍵になる定理の側）に置いたもの**

| フォルダ | 宣言 | 中身（注釈） | ガロアの側へ移した時の (イ) |
|---|---:|---|---|
| GoodTwists/Lifting | 481 | キュンマーの座標の上の辺、カップ積の評価、長い隙間の補題、安全な動き | 0 本増（LocalLoss も一緒に動かす場合も 0） |
| GoodTwists/LocalLoss | 69 | p の上の素点での結晶的コサイクルの局所評価、テイト双対 | 21 へなら 0 本増。19 へなら +20 本 |
| GoodTwists/Selmer | 463 | セルマーの組、結ばれたセルマー群、降下、ひねりの定理 `exists_anticyclotomic_twist` | Lifting・LocalLoss・PrimeTriangles・Auxiliary と一緒に移すと +5 本 |
| GoodTwists/PrimeTriangles | 151 | クンマー写像、三角の補助素点 | 同上 |
| GoodTwists/AuxiliaryHecke | 141 | 補助素点での作用素の族、結ばれた跡 | さらに加えると +9 本 |
| GoodTwists/Ribet | 157 | 代数的なリベの方法、Amitsur の公式 | さらに加えると +3 本 |
| GoodTwists/LiftRepresentations | 244 | 持ち上げの設定、主な和因子、ラベルからの基本レベル（ThetaLift・保型形式を使う） | AttachedRepresentations と LatticeMatrices だけ移しても +20 本 |
| GoodTwists/Denominators | 111 | 分母の評価（リベの方法の当てはめ）、TW の素点 | 移さない（ThetaLift を 151 辺使う） |
| GoodTwists/Periods | 10 | 行列式のテータ核の周期 | ガロアの話ではない。15 へ移しても 0 本増 |
| GoodTwists/Auxiliary | 1 | 補助素点の集合の条件 | — |

**ガロア表現の理論（既知の側）に置いたもの**

| 主題 | 中身 | 宣言 |
|---|---|---:|
| 19 p 進ホッジとガロア表現の定義 | PadicHodge（PeriodRings、Crystalline、Kisin（`CrystallineDuality` を含む）、KummerCharts、Characters、BlochKato など）、GaloisRep/Main の定義 4 ファイル、`Cohomology/Etale/PadicTestAlgebras` | 1,204 |
| 20 ガロア表現の存在の機械 | Shimura、Cohomology、PadicComparison、General/Geometry、General/Algebra の点の関手 | 3,491 |
| 21 ガロア表現・セルマー加群・TW・円分体 | GaloisRep（Main の残り、BaseChange、LocalGlobal、Pseudocharacter、QuadraticDescent、TaylorWiles）、GreenbergWiles、SelmerConditions、Cyclotomic、PadicHodge/Limit、General/Algebra の `BlockFittingBound`・`SharpMinors` | 1,141 |

**迷った所と理由**

- **Lifting と Lib の Kisin**（名前空間はどちらも `New.Lift`）
  - 下調べの見立てどおり、主題は同じです。
  - Lifting の注釈には「長い隙間の補題」「安全な動き」「歩み」があります。この証明のための新しい評価と読みました。そのため良いひねりに置きました。
  - Lifting と LocalLoss をガロアの側（19・21）へ移しても、(イ) は増えません。どちらでも依存の上では成り立ちます。
  - 逆に、Lib の Kisin を良いひねりへ上げると +17 本増えます。KummerCharts も一緒に上げると +193 本増えます。PadicHodge のほかの部分が使っているためです。
- **AuxiliaryHecke と Lib の TaylorWiles**（`New.Patching`）
  - Lib の `TaylorWiles.lean` は、基本レベルと整なヘッケ環の一般の設定です。既知の側に置きました。
  - TaylorWiles を良いひねりへ上げても、(イ) は増えません。
- **Selmer・PrimeTriangles と Lib の SelmerModules**（`New.Selmer`）
  - GoodTwists/Selmer には、ひねりの定理（`exists_anticyclotomic_twist`）があります。人が出口に挙げた定理なので、良いひねりに置きました。
  - ガロアの側へ移すと、`LiftRepresentations/SelmerHypotheses` と `Ribet/TriangleFitting` の定義を使うため、(イ) が 5〜14 本出ます。
- **Lib のうち、良いひねりのためだけの部分**
  - Cyclotomic（使い手は LowerBound の当てはめ）と TaylorWiles は、良いひねりへ上げても (イ) は増えません。人の挙げた範囲に合わせて、既知の側に残しました。
  - `CMFieldWithRoot5040`（GaloisRep/Main/SelmerModules）と `HasPrimitiveRoot5040` は、この証明に固有の束ねです。今回は動かしていません。
- **良いひねりの D への当てはめ**
  - `New.exists_isRegularFamily` と `exists_mFoldTwist_hasDenominatorsLe` は D を取ります。そのため主な証明（22、LowerBound/RegularFamily）に残しました。
  - LowerBound/RegularFamily の 188 宣言のうち、D なしは 10 宣言です。良いひねりへ移す候補です（試していない）。

**検査の数**（宣言の対）

- 逆向きの辺：20,505 本。(ア) は 20,440 本、(イ) は 65 本です。ファイルの輪は 0 です。
- `layout_check_lib.py` でも同じ数（20,505 本、輪 0）になることを確かめました（`layout_check.out`）。

**層の間の辺**（行が使う側、列が使われる側。辺の数）

| | 12 | 13 | 14 | 15 | 19 | 20 | 21 | 交換 | ポアンカレ | 余長 | 良いひねり | L1 | L2 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 19 | 31 | 0 | 0 | 0 | — | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 20 | 99 | 0 | 840 | 0 | 1,794 | — | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 21 | 579 | 129 | 0 | 27 | 1,091 | 94 | — | 0 | 0 | 0 | 0 | 0 | 0 |
| 交換 | 118 | 5,027 | 1 | 78 | 0 | 0 | 0 | — | 0 | 0 | 0 | 0 | 0 |
| ポアンカレ | 109 | 118 | 0 | 61 | 0 | 0 | 0 | 3 | — | 0 | 0 | 0 | 0 |
| 余長 | 29 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | — | 0 | 0 | 0 |
| 良いひねり | 729 | 78 | 0 | 740 | 13,688 | 0 | 1,955 | 0 | 0 | 0 | — | 0 | 0 |
| L2 | 2,372 | 1,115 | 135 | 1,452 | 0 | 0 | 0 | 0 | 525 | 55 | 0 | 3,255 | — |

- 12〜15 がガロアの層（19〜21）を使う辺は 0 本です。保型形式とテータの一般論の側に、逆向きの辺はありません。
- ガロアの層が保型形式の側を使う所の主な例です。
  - 20 → 14 の 840 辺：Shimura が ComplexTheta（`LatticeForm`、`riemannForm`）を使います。
  - 21 → 12 の 579 辺：TaylorWiles、PrimeDegreeTransfer、AllRanks が `Space.AlgebraicForm` を使います。
  - 21 → 13 の 129 辺：`GaloisRep/Main/ThetaLift` がヴェイユ表現を使います。
- 良いひねりは機械（20）を直接使いません。21 を通して使います。
- ポアンカレ → 交換の 3 辺は、`New.firstCols` と `ValuationPairOps.exists_firstCols_iff` の 2 宣言から出ます。この 2 宣言が使うのは 1 だけです。

## 4. 鍵になる定理の四つ（頼むこと 3）

読み方：機械の集計です（`stats10.py`）。「出口」は、持ち上げの塔（L）と主な証明（H）から直接使われる宣言です。

| 鍵の定理 | Lib から | New から | D を使う | 出口の宣言 | 出口への辺（使う層） | 出口（辺の多い順に 5 つ） | 使う下の主題（辺の多い順） |
|---|---:|---:|---:|---:|---|---|---|
| 交換 | 456（SiegelWeil/Tower・SingularForms・LineParabolics、Weil/LineSlices・TameGaussSum、PartnerAlgebra） | 498 | 0 | 45 | 153（22 だけ） | `Exchange.pointDatum` 17、`rowStabilizer` 15、`blockInlGL` 14、`AreMatched` 11、`columnDatum` 11 | 4（6,475）、13（5,027）、9（4,849）、1（1,853）、6、2、5、12、15、10、3、11、14 |
| ポアンカレ写像 | 744（DiscreteSeries/Bruhat・Bessel・ArchimedeanCells、SiegelWeil/OneVector・Mass、QuadricDisintegration、Adelic/Reduction） | 3,137 | 1 | 151 | 601（L2 525、24 57、22 19） | `BesselSeriesData.besselSystem` 26、`BesselSeriesData.b` 26、`BesselSystem.Index` 25、`BesselSystem.fintype` 23、`BesselSeriesData.chosenPlaces` 23 | 1（32,249）、4（12,464）、9（2,201）、10、2、6、13、11、12、15、3、5、交換（3） |
| ヘッケの余長 | 0 | 369 | 0 | 43 | 65（L2 55、22 10） | `Columns.valuationRingAt` 5、`FrobeniusCycle.IsLargeDegree` 4、`divisorConstant` 4、`Columns.localGL` 4、`FrobeniusCycle.deepIndicator` 2 | 4（1,063）、3（362）、1（215）、9（142）、11、12、7、8 |
| 良いひねり | 0 | 1,828 | 0 | 183 | 533（22 だけ） | `Selmer.LiftWeightSchedule` 20、`LiftRankBounds` 18、`LiftLevel` 17、`LiftGeneratorData` 16、`HasDivisibleSelmerLengthLe` 14 | 19（13,688）、4（12,233）、21（1,955）、5（1,108）、15（740）、12（729）、9、6、1、3、11、13、8、2 |

- 良いひねりの出口の上位 5 つは、どれも定義です。存在定理の出口（D なし）は次のとおりで、どれも LowerBound/RegularFamily から使われます。
  - `Selmer.exists_anticyclotomic_twist`（Selmer/GeneralTheorem、ひねりの定理）。
  - `exists_operator_ellVal_le_liftValuationBound`、`exists_linearMap_eq_smul_mem_integralForm`、`denominatorLe_projectionDenominatorValuationBound`（Denominators/DenominatorBound、リベの方法の当てはめ）。
  - `exists_ellVal_le_and_diagOp_mem_ellIntegralForm`（RibetOperators）。
  - `exists_isMainSummand_of_eigenform`（RowsFromEigensystems）。
  - `eventually_exists_inClass_sum_dualDefect_le`（TraceRelations）。
- ポアンカレ写像の D を使う 1 宣言は、`PoincareMap/MainTerm/Constants` のものです。
- ポアンカレ写像は、エルミート空間とユニタリ群（9）から 1 辺使われています（`mem_stdRatPoints_iff`。(イ) の 9→K2）。

## 5. 持ち上げの塔の二つの主題（頼むこと 4）

読み方：機械の集計です。数は宣言の数です。L1 は「塔の添字・レベル・指標」（前の 16a＋16b）、L2 は「塔の上の形式と持ち上げ」（前の 16c＋16d＋16e）です。

**NumberTheory・YoungDiagram・Setting のサブフォルダ**

| サブフォルダ | 宣言 | D を使う | 行き先の内訳 |
|---|---:|---:|---|
| NumberTheory/Levels | 189 | 102 | L1:102（LevelM 73 全部、LevelN の D 29）、12:87（LevelN の D なし） |
| NumberTheory/Twists | 82 | 70 | L1:71、5:10（LValues の HeckeValueNormRatios・ModulusNormPowers）、交換:1（SpaceCharacters） |
| NumberTheory/Field | 216 | 0 | 6:130、14:86（CyclotomicFrames、FiniteImageTrace、QuadraticPrimeValuations） |
| NumberTheory/General | 89 | 0 | 4:81、1:8 |
| NumberTheory/Places | 8 | 8 | 6:8（誘導された素点） |
| NumberTheory/Marked | 59 | 55 | 23:58、6:1 |
| NumberTheory/PrimeSums | 125 | 110 | 23:72、22:43（NearPairs）、14:6、5:4 |
| NumberTheory/Sizes | 10 | 10 | 24:10 |
| NumberTheory/DataExistence | 130 | 30 | 25:130 |
| NumberTheory/Polynomials、Zeros | 32、38 | 0 | 3、5 |
| YoungDiagram/Grids | 83 | 81 | L1:71、L2:5（DescentCentres）、22:7（CornerCounts） |
| YoungDiagram/Indices | 26 | 26 | L1:23、L2:3（IndexCounts） |
| YoungDiagram/Weights | 56 | 56 | L1:56 |
| YoungDiagram/Sizes | 26 | 25 | L1:24、L2:1、22:1 |
| YoungDiagram/General | 53 | 0 | 10:29、11:22、14:2 |
| YoungDiagram/Parameters | 45 | 0 | 13:41（CentreSystem）、10:4 |
| YoungDiagram/FiniteGL | 16 | 0 | 8:16 |
| Setting/Data、Setting/Sizes | 85、126 | 78、124 | 24（塔の外。主な証明の層） |
| Setting/Parameters | 68 | 0 | 6 |

**ほかの New のフォルダで塔に入るもの**

| サブフォルダ | 塔に入る宣言 | D を使う | 主題 | ほかへ |
|---|---:|---:|---|---|
| ThetaLift/Characters | 17 | 17 | L1 | — |
| AutomorphicForm/FormSpaces、Levels、SourceForms | 86、40、91 | 80、35、84 | L2 | — |
| AutomorphicForm/Spaces | 31 | 31 | L2 | 12:56、1:1 |
| AutomorphicForm/PoincareMap、BesselPoincare（全部） | 6、95 | 6、95 | L2 | — |
| ThetaLift/SingleLifts、UpperRow、LowerRow、PairLifts | 42、154、72、168 | 42、125、64、58 | L2 | — |
| ThetaLift/Kernels | 23 | 11 | L2 | 15:15 |

- 計：L1 は 364 宣言（D を使う 361）、L2 は 817 宣言（D を使う 640）です。
- L1 → L2 の辺は 0 本です。L2 → L1 は 3,255 辺です。二つの主題の順は、L1 → L2 で成り立ちます。
- L2 は、ポアンカレ写像を 525 辺、余長を 55 辺使います。L1 は鍵の定理を使いません。どちらの主題も、良いひねりとガロアの層を使いません。

## 6. 層と主題の一覧（更新後）

読み方：機械の集計です（`stats10.py`）。「D を使う」は、Setting の D 側のモジュールを直接使う宣言か、主張に `New.Data` が出る宣言です。

| 層 | 主題 | Lib 宣言 | New 宣言 | D を使う宣言 |
|---|---|---:|---:|---:|
| Foundations | 3 可換環・冪級数・多項式 | 186 | 32 | 0 |
| | 1 線形代数 | 761 | 130 | 0 |
| | 2 解析と測度 | 324 | 0 | 0 |
| NumberTheory | 4 数体・素点・アデール・ヒルベルト 90 | 1,494 | 81 | 0 |
| | 5 類体論・ヘッケ指標・ヘッケ L 関数 | 717 | 52 | 0 |
| | 6 虚二次体とその上の円分体 | 77 | 207 | 8 |
| | 7 積公式と高さ | 0 | 128 | 0 |
| Representations | 8 有限体上の GL の指標 | 248 | 16 | 0 |
| | 11 シューア加群 | 338 | 107 | 0 |
| | 10 実のユニタリ群の調和解析・離散系列 | 710 | 358 | 0 |
| | 9 エルミート空間とユニタリ群 | 1,028 | 0 | 0 |
| AutomorphicTheory | 12 保型形式とヘッケ | 1,223 | 239 | 0 |
| | 13 ヴェイユ表現・局所テータ対応 | 1,454 | 41 | 0 |
| | 14 テータ関数と jet | 895 | 683 | 2 |
| | 15 テータ持ち上げ（一般論） | 655 | 558 | 0 |
| （名前は未定）ガロア表現の理論 | 19 p 進ホッジとガロア表現の定義 | 1,204 | 0 | 0 |
| | 20 ガロア表現の存在の機械 | 3,491 | 0 | 0 |
| | 21 ガロア表現・セルマー加群・TW・円分体 | 1,141 | 0 | 0 |
| KeyTheorems | K1 交換 | 456 | 498 | 0 |
| | K2 ポアンカレ写像 | 744 | 3,137 | 1 |
| | K3 ヘッケの余長 | 0 | 369 | 0 |
| | K4 良いひねり | 0 | 1,828 | 0 |
| LiftTower | L1 塔の添字・レベル・指標 | 0 | 364 | 361 |
| | L2 塔の上の形式と持ち上げ | 0 | 817 | 640 |
| MainProof | 22 上界・下界 | 0 | 1,885 | 1,351 |
| | 23 素数の和と損失 | 0 | 130 | 125 |
| | 24 設定（D、大きさ）と主不等式 | 0 | 229 | 220 |
| | 25 主不等式の後 | 85 | 151 | 33 |
| 計 | | 17,231 | 12,040 | 2,741 |

層ごとの計（Lib／New／D を使う）は次のとおりです。

| 層 | Lib | New | D を使う |
|---|---:|---:|---:|
| Foundations | 1,271 | 162 | 0 |
| NumberTheory | 2,288 | 468 | 8 |
| Representations | 2,324 | 481 | 0 |
| AutomorphicTheory | 4,227 | 1,521 | 2 |
| ガロア表現の理論 | 5,836 | 0 | 0 |
| KeyTheorems | 1,200 | 5,832 | 1 |
| LiftTower | 0 | 1,181 | 1,001 |
| MainProof | 85 | 2,395 | 1,729 |

**作業場に置いた機械が読む表**（`.../scratchpad/map2/`）

- `module_map.tsv`：全 1,352 モジュールについて、宣言の数、D を使う宣言の数、行き先、層、割れる時の内訳を並べたものです。
- `decl_overrides.tsv`：モジュールの多数決と違う所へ行く 116 宣言です。出どころの列は「上書き（前の案のまま）」か「モジュール」です。
- `layout.json`、`layout_split.tsv`：layout_check の形です。
  - `study/drafts/lib-layout/galois/layout_check_lib.py grh-snapshot <map2>/layout.json --split <map2>/layout_split.tsv --drop-shared-proofs` で、20,505 本、輪 0 を確かめました（出力は `layout_check.out`）。
- `i_edges.tsv`：(イ) の 65 本を宣言の単位で並べたものです。
- 道具：
  - `dump.py`、`dinfo.py`：グラフと D の判定を作ります。
  - `carry.py`、`fill.py`：前の案を付け替えます。
  - `check2.py <案> <名>`：(ア)・(イ) を分けて数え、輪も調べます。
  - `plan9.py`、`plan10.py`（推す案）、`plan10x.py`（環境変数 XMOVE で試し移し）。
  - `stats10.py`、`matrix.py`、`diffI.py`、`emit10.py`、`gtfiles.py`、`gtonly.py`。
- 出力：`out_p8new.txt`、`out_p10.txt`、`stats10.out`。

## 7. 確かでない所

- **2 節（機械の集計）**
  - snap-20261203-1 と -2 の `moved.tsv`・`renamed.tsv` は `study/private` にあるため、読んでいません。名前で対応させました。
  - その二つの印で名前が変わった宣言のうち、private でないものは、新しい宣言として多数決で割り当てました（640 個）。
  - 「前のモジュールの主な後継」の規則は機械的なものです。レーンの意図と違う所が残っている可能性があります。多数決が前の行き先に引かれた 6 モジュールは、目で見て `LANE` で直しました。ほかに見落としがあるかは確かめていません。
  - ファイルだけを変える前の案（53 宣言。FlatBaseChange の 16 など）は持ち越していません。輪が 0 になったのは、そのためです。案を戻せば、前の輪がまた出る見込みです（推測）。
  - 「D を使う」の判定は、前と同じく直接の依存だけです。D のモジュールは、名前の変わった 7 つ（`Setting.Data`、`Setting.Sizes.{Magnitudes,LiftIndices,ScaleAndTowerBounds,ResidueCharacterOrder,RegularFamilyBudget}`、`Setting.Data.CyclotomicPlaceOrder`）にしました。新しい `Setting.Sizes.{Field,Weights}` は D 側に入れていません。
  - (ア) が 22 で増えた理由は、モジュールの名前から推測しました。証明は読んでいません。
- **3 節（注釈を読んだ判断と、機械の集計）**
  - 「既知か新しいか」は、冒頭の注釈で判断しました。文献の引用は確かめていません。
  - Lib の Kisin・KummerCharts（名前空間 `New.Lift`）が本当に既知の結果かは分かりません。新しい結果なら、鍵の側へ上げる方が筋です。ただし、上げると (イ) が +17〜+193 本出ます。
  - 移した時の (イ) の増減は、サブフォルダを丸ごと動かして数えたものです。宣言を選んで動かす案は試していません。
  - Periods を 15 へ置く案は、依存だけで見た推測です。
- **4・5・6 節（機械の集計）**
  - 出口は直接の辺だけで数えました。D を取る当てはめ（LowerBound/RegularFamily）を通る道は、出口に入れていません。
  - 主題 11（シューア加群）は、層の表では Representations に置いています。レーンは `GLn/SchurModule` を `General/LinearAlgebra/SchurModule` へ動かしました。そのフォルダ（上書きを除く 266 宣言）を Foundations へ置いても、(イ) は増えません（試し移しで確かめた）。どちらに置くかは決めていません。
- **全体**：Lean では試していません。import の書き換え、名前空間、`private`・instance・`variable` の移動は見ていません。動かした宣言の証明が、移した先の import で閉じるかも見ていません。
