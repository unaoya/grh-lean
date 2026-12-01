# ファイルを宣言の単位で分ける案（候補 61 の続き）

版：grh-snapshot（印 snap-20261201-2 のデータ `study/data/grh-snapshot/`）。案の規則は `layout-plan.json`、分け方の表は `layout-split.tsv`（1759 行、49 ファイル）。この文書はその説明。Lean のファイルは書き換えていない。

## 1. 結果

```
PYTHONHASHSEED=0 python3 -P -s study/tools/layout_check.py grh-snapshot study/notes/layout-plan.json \
    --split study/notes/layout-split.tsv --group Exchange=JetEstimates [--drop-shared-proofs]
```

| | 分ける前 | 分けた後 |
|---|---:|---:|
| 逆向きの辺（ファイルと、使われる側のファイルの対の数） | 126（見かけの 1 本を除くと 125） | 1 |
| 同上、`--drop-shared-proofs` | 124 | **0** |
| 分けた後のファイルの間の輪 | — | 1（`--drop-shared-proofs` で 0） |

- 残る 1 本（と、それが作る輪 1 つ）は見かけ：`Data.isTameFor_of_hasWeight` → `Data.shortRows`。`isTameFor_of_hasWeight` の証明の中身は `shortRows` を使っておらず、Lean が使い回す補助の証明 `Data.shortRows._proof_N` を経由しているだけ（`Graph(..., drop_shared_proofs=True)` では辺が消える。ソースは `OneLift/ExchangeData.lean:650` 付近で、証明は法の素点と穏やかな部分の比べ）。ファイルを分ければ、Lean は補助の証明を作り直すので、import は要らない。
- もう 1 本、分ける前から数えていない見かけの辺がある：`blockNumber`（`UpperBound/Objects/RowChain`）→ `Determinant/Chain/TriangleNorms` の match の補題。`blockNumber.eq_1` が後のファイル（TriangleNorms）で作られ、データが親の `blockNumber` に寄せたためにできたもの。道具は、使う側から import で届かないモジュールへの辺を「見かけ」として別に出す。
- まとまりごとの宣言の数（分けた後）：Setting 247、NumberTheory 508、Lattice 106、YoungDiagram 236、AutomorphicForm 121、ThetaFunction 369、ThetaLift 586、JetEstimates 438、**Exchange 356（新）**、UpperBound 1481、Spanning 3601、GoodTwists 1906、LowerBound 1438、Main 17。
- まとまりかファイルが変わる宣言：852。中身が全部出ていって空になる今のファイル：21（`Determinant/Exchange/` の 11、`FitTwists`、`TestedForms`、`HeckeEigensystems`、`AlgebraicPartIntegrality`、`PeriodAtOne`、`DeterminantProducts`、`ExplicitMatching`、`Reduction/Data/Existence`、`LiftChainIdeals`、`UpperBound/Size/ClassCount`）。

表の列：今のファイル、宣言名（New. を除く。自動生成の補題は親に寄せた名前）、種類（ソースの見出しの語。`構造体の欄` は構造体の欄の射影、`自動生成` は match の補題）、行き先のまとまり、行き先のファイル名の案、理由。対象のファイルは全部の宣言を載せた（動かさない宣言は「残る（…）」と、今のファイルのまま）。

## 2. 新しいまとまりと新しいファイル

**新しいまとまり Exchange**（JetEstimates のすぐ上。§5 の 1 で、置き場所を決めてもらう）。交換の等式の道具 332 宣言と、周期 `detPeriod` の 10、最初の交換 1。

新しいファイル（行き先のまとまりの中の名前は案）：

| まとまり | ファイル | 宣言 | 元 |
|---|---|---:|---|
| Setting | `Setting/CMConstants` | 4 | CMCurve 2、IntegralVacuum 2 |
| NumberTheory | `NumberTheory/Fields/FieldSizes` | 6 | Sizes |
| NumberTheory | `NumberTheory/Fields/DataExistence` | 129 | Existence 全部、AdmissibleData 1 |
| NumberTheory | `NumberTheory/Fields/ChosenPlaceFacts` | 50 | LiftChains 21、Rows 7、Columns 7、LiftLawsModuloN 5、AdmissibleCombinations 4、ほか 6 |
| NumberTheory | `NumberTheory/LValues/TwistRatio` | 11 | TwistedRatio 10、FitTwists 1 |
| Lattice | `Lattice/GradedLattices` | 22 | AdmissibleCombinations |
| YoungDiagram | `YoungDiagram/RegularParameters` | 12 | RegularParameters |
| YoungDiagram | `YoungDiagram/SteepNumbering` | 3 | DeepLevelPoincarePeriod |
| YoungDiagram | `YoungDiagram/TargetParameter` | 3 | Rows |
| AutomorphicForm | `AutomorphicForm/Spaces` | 16 | Rows |
| AutomorphicForm | `AutomorphicForm/Levels` | 18 | Rows 5、LiftChains 5、Columns 4、ExchangeData 3、FirstFactors 1 |
| AutomorphicForm | `AutomorphicForm/Forms` | 8 | Rows |
| AutomorphicForm | `AutomorphicForm/SourceForms` | 3 | Columns |
| AutomorphicForm | `AutomorphicForm/HeckeEigensystems` | 46 | HeckeEigensystems 全部 |
| AutomorphicForm | `AutomorphicForm/EqualMultiplicities` | 10 | EqualMultiplicities |
| AutomorphicForm | `AutomorphicForm/ClassCounts` | 7 | ClassCount 全部、Estimates 2 |
| ThetaLift | `ThetaLift/Descent/PointForms` | 18 | TestedForms 前半 |
| ThetaLift | `ThetaLift/Descent/FalseLifts` | 23 | TestedForms 後半 |
| ThetaLift | `ThetaLift/Descent/ChosenGLRep` | 4 | BottomOfTower |
| ThetaLift | `ThetaLift/GoodLifts` | 5 | NormOfChain 3、FitTwists 1、LiftHeckePolynomials 1 |
| ThetaLift | `ThetaLift/PairLifts/AlgebraicPart` | 16 | TwistedRatio |
| JetEstimates | `JetEstimates/AlgebraicPartIntegrality` | 18 | AlgebraicPartIntegrality 全部 |
| Exchange | `Exchange/…`（今の名前のまま 13 ファイル、と `FirstExchange`、`PeriodAtOne`） | 367 | Determinant/Exchange 11 ファイル、DeterminantProducts、ExplicitMatching、PeriodAtOne、OneExchange 1、ThreeExchanges 1、ExchangeData 1 |
| UpperBound | `UpperBound/Divisibility/RamifiedSources` | 15 | ShortAndEnough |
| Spanning | `Spanning/NormalizedPoincare`、`Spanning/EnoughForms` | 6、6 | ShortAndEnough |
| GoodTwists | `GoodTwists/Statement` | 18 | FitTwists |
| LowerBound | `OneLift/HeckeValues/LiftHeights` | 5 | AlgebraicPartSize |

既存のファイルへ足すもの：`Foundation/Fields/LevelAndTwists`（自明なひねりの rfl の補題 4）、`UpperBound/Size/PrimeSums`（NumberTheory。素数の和 4）、`Derivatives/Vacuum/IntegralVacuum`（1）、`OneLift/HeckeValues/CentralAction`（1）、`OneLift/HeckeValues/AlgebraicPartSize`（1）、`Foundation/Objects/LabelsAndIndexTypes`（3）。

## 3. ファイルごとの分け方

数は「行き先：宣言の数」。理由の詳しいものは表の「理由」の列。

### 3.1 下の段（Setting、NumberTheory、ThetaFunction）

- **`Foundation/Fields/Sizes`（13）**：尺度と次数の大きさ（Setting のまま 7）と、体の大きさ（類数、根判別式、Ω、素数 p_i。NumberTheory の体のインスタンスを使う 6 → `NumberTheory/Fields/FieldSizes`）が混ざっていた。Setting のほうは Setting の中で閉じる。
- **`Reduction/Data/Existence`（128）**：許容データの存在の証明。素数の分解（PrimeDecomposition）を使うので、全部を NumberTheory へ（`DataExistence`）。分けても、最後の `eventually_exists_data` が全部を使うので、分けずにファイルごと動かした。`AdmissibleData` の `logLevelMin_mem_Icc`（使うのは存在の証明だけ）も一緒に。
- **`Reduction/Data/AdmissibleData`（85）**：データの定義（残る 82）と、素数の和 `primeSum`、`directionAmount`（Λ_K を使う。素数の和のまとまり `UpperBound/Size/PrimeSums` へ 2）。
- **`Derivatives/FormalGroup/CMCurve`（3）と `Derivatives/Vacuum/IntegralVacuum`（52）**：Setting の定数 C_P（`constantBound`）が、真空の上界の定数 `vacuumBoundConst` を足している。`vacuumBoundConst` は、K だけで決まる CM 曲線 `cmCurve`・周期 `cmPeriod` と `torsionValueBound` から作る。この 4 つは P だけに依る、一度だけ選ぶ定数なので、Setting の新しいファイル `Setting/CMConstants` へ。これで Setting → ThetaFunction の 2 本、NumberTheory → ThetaFunction の 2 本が消える。
- **`Derivatives/Vacuum/JetIntegrality`（19）**：`integralAfter.stdLattice_le` だけを、定義 `integralAfter` のある IntegralVacuum へ下ろす（ThetaFunction → JetEstimates の 1 本）。

### 3.2 空間と形式の空間（AutomorphicForm への切り出し）

境目の決まり（空間・形式の空間 → AutomorphicForm、降下のデータ → ThetaLift）を当てると、空間 Y_j の構成が、数論の事実と次数付きの格子を引きずる。それを下へ配った。

- **`UpperBound/Objects/Rows`（63）**：
  - 空間 Y_j・W_j の構成と性質 16 → `AutomorphicForm/Spaces`
  - 形式の空間（`PrincipalForm`、`principalRep`、`GoodForm`、`TargetForm`、`targetDim`、有限次元性とカスプ核）8 → `AutomorphicForm/Forms`
  - レベル（`levelPlaces`、`twistModulus`、`levelY` ほか）5 → `AutomorphicForm/Levels`
  - イデール（`chosenIdele`、`ideleA`、`piNIdele`）と Q の素点の事実 7 → NumberTheory
  - ς の隙間と ϱ の大きさ 3 → `YoungDiagram/TargetParameter`
  - 残る 24（ThetaLift）：降下の組 `descentPair`、点のデータ、テータ核、降下の組のパラメータの対応（`fitsParams_descentPair` など）、`inclY`、`card_Y_le`、`isHCParam_paramY`。
- **`UpperBound/Objects/Columns`（92）**：X_j のレベル 4 → `Levels`、X_j の形式と源の形式 3 → `SourceForms`、N の素点 7 → NumberTheory、`m = 2ϱ + 2` と `card_X` 2 → LabelsAndIndexTypes。残る 76：N での貼り合わせ（シュレーディンガー模型）、核、平行移動、持ち上げの列のデータ、分岐（ThetaLift）。
- **`Foundation/Objects/LiftChains`（43）**：ファイルの後半（「Chosen places, the chosen group order and free levels」）は、反復持ち上げと関係が無い。選んだ素点・N の素点・GL の位数・剰余の指標 21 → NumberTheory、主レベル `chosenLevel` とレベルが自由であること 5 → `Levels`。前半の反復持ち上げ 17 は残る。
- **`Foundation/Objects/LiftLawsModuloN`（88）**：述語 `IsSplitLevel` とその直接の性質 5 → NumberTheory。残る 83。
- **`Foundation/Objects/LabelsAndIndexTypes`（39）**：`chosenPlace` と `instFintypeChosenPlace` 2 → NumberTheory（素点の事実が使う）。
- **`UpperBound/Objects/AdmissibleCombinations`（59）**：New の何も使わない道具箱。次数付きの格子の基底とグラム行列 22 → `Lattice/GradedLattices`、`IsSplitSquarefree` 4 → NumberTheory。許される組合せ 33 は残る。
- **`Determinant/Multiplicities/HeckeEigensystems`（46）**：全部が主レベルの形式の上のヘッケ環・固有空間で、分ける所が無い。ファイルごと `AutomorphicForm/HeckeEigensystems` へ。
- **`Determinant/Multiplicities/EqualMultiplicities`（28）**：跡公式の比較による跡と重複度の一致 10 → `AutomorphicForm/EqualMultiplicities`（B と良いひねりが使う）。ラリス級数の作用素の部分 18（テータの随伴を使う）は LowerBound に残る。
- **`UpperBound/Size/ClassCount`（5）と `UpperBound/Size/Estimates`（20）**：標準の空間の類の数の上界 7 → `AutomorphicForm/ClassCounts`（② が使う）。`norm_map_star_piMBar_sq` 1 → NumberTheory。
- **`UpperBound/Divisibility/ChainValuation`、`UpperBound/Objects/LiftChainIdeals`**：素点の補題 1 ずつ → NumberTheory。

### 3.3 良いひねりと ② が使う、下界の側の定義（LowerBound からの切り出し）

- **`Determinant/Twist/FitTwists`（25）**：四つが混ざっていた。
  - 自明なひねりの rfl の補題 4 → `LevelAndTwists`、L 値の比 `ratio` 1 → `NumberTheory/LValues/TwistRatio`
  - `IsMainPair.isRamified` 1 → NumberTheory（剰余の指標の事実だけを使う）
  - `goodLift` 1 → `ThetaLift/GoodLifts`
  - 良いひねりの主張を作る定義（`ClearsProjection`、`HasDenominatorsLe`、`IsDenominatorBound`、`IsNegligible`、`HasSmallRatios`、`regularDenominatorBound`、`IsRegularFamily`、`denominatorBudget`）18 → `GoodTwists/Statement`（§5 の 2）。
  - ファイルは空になる。
- **`OneLift/TestedForms`（41）**：ThetaLift しか使わない。節の境で二つに分ける：点の形式と降下 18 → `ThetaLift/Descent/PointForms`、ヘッケ多項式の随伴・偽の持ち上げ・試験形式・`DenominatorLe` 23 → `ThetaLift/Descent/FalseLifts`。中心の作用（CentralAction、ThetaLift）が使っていた 7 本も、これで消える。
- **`OneLift/TwistRatios/TwistedRatio`（27）**：L 値だけの比の性質 10 → `NumberTheory/LValues/TwistRatio`、持ち上げの代数的な部分と比の関係 16 → `ThetaLift/PairLifts/AlgebraicPart`、正則な族の高さ 1 は残る。
- **`OneLift/HeckeValues/AlgebraicPartIntegrality`（18）**：代数的な部分の整性。jet の整性（JetIntegrality、ThetaLiftGauge）を使い、② と良いひねりが使うので、ファイルごと JetEstimates へ（§5 の 5）。
- **`OneLift/HeckeValues/AlgebraicPartSize`（20）**：② の本体 15 は JetEstimates に残る。空の行を持つ組と、主な組の高さの定理 5 → LowerBound の新しいファイル `LiftHeights`。`CharacterLift` の `map_pairLift`（持ち上げのガロア共役。jet の共役を使い、② だけが使う）を、ここへ上げる。
- **`UpperBound/Size/ShortColumns`（65）**：局所の素数の和 2 → `PrimeSums`（④ が使う）、`algFormCentralRep` 1 → CentralAction。
- **`Determinant/Chain/NormOfChain`（28）、`Determinant/Multiplicities/LiftHeckePolynomials`（2）**：goodLift の像がヘッケの固有空間・冪等元の像に入ること、持ち上げのヘッケ多項式 4 → `ThetaLift/GoodLifts`。
- **`OneLift/FalseLifts/BottomOfTower`（119）**：選んだ素点での GL の表現が三角行列で変わらないこと（と行列の補題 3）4 → `ThetaLift/Descent/ChosenGLRep`。
- **`OneLift/ExchangeData`（62）**：ひねりの法の素点と tame であること 3 → `Levels`、`rowIndexOfNumber` 1 → LabelsAndIndexTypes、`stackedDet` 1 → Exchange。残る 57。
- **`OneLift/ComparisonOperator/FirstFactors`（23）**：`normQ_mul_M_pow_mem_modulus` 1 → `Levels`。
- **`Determinant/AuxiliaryForms/RegularParameters`（13）**：正則なパラメータから重さを作る組合せ 12 → `YoungDiagram/RegularParameters`（Spanning と良いひねりが使う）。箱の数の上界 1（jet の補題を使う）は残る。
- **`Determinant/AuxiliaryForms/DeepLevelPoincarePeriod`（29）**：急なパラメータの番号付け 3 → `YoungDiagram/SteepNumbering`（B の FillingData が使う）。

### 3.4 Exchange（新しいまとまり）

良いひねりの証明の `Data.CriticalPair.detPeriodComparisonConstant_spec`（`Congruences/Selmer/ClassSums.lean:180`）が、ThreeExchanges の「最初の交換」`Rows.exists_mul_stdClassSum_modKernelStdSpace_eq_one`（L 値の積を、周期の逆数の二乗ノルムで書く）を使う。これは `exists_classSum_eq_thetaIntegral_up_to_scale` を通して、交換の等式の道具 332 宣言（`Determinant/Exchange/` の 11 ファイルと、`DeterminantProducts`、`ExplicitMatching` のほぼ全部）を引きずる。この 332 は、LowerBound の外では JetEstimates の `twoSidedSubst`（`UpperBound/Kernels/Substitutions`）しか使わない。そこで、これらと周期 `detPeriod`（`PeriodAtOne` 全部）、最初の交換を、新しいまとまり Exchange にまとめた。ほぼ全部が入るファイルは、残りの数個（使う先は Exchange の中だけ）も含めてファイルごと移した。`OneExchange` と `ThreeExchanges` と `ExchangeData` からは 1 つずつ。

### 3.5 `Reduction/ShortAndEnough`（32）

- 割り切れの誤差、利得の因子、整な分岐した源、源の次元 15 → `UpperBound/Divisibility/RamifiedSources`
- 正規化したポアンカレ写像（シーソーの定数、尺度付きの包含、良い部分への射影）6 → `Spanning/NormalizedPoincare`
- B の最後の段 6 → `Spanning/EnoughForms`
- A の最後の段（短い持ち上げ、小さい指数）5 は Main に残る。

## 4. 残る辺

- `--drop-shared-proofs` を付けると 0。付けないと 1（§1 の補助の証明の見かけ）。定義の向きが本当に逆の辺は残っていない。
- ただし 0 にできたのは、新しいまとまり Exchange を足したから。足さない（表の Exchange の行を LowerBound・今のファイルに戻す）と、GoodTwists → LowerBound が 6 本（宣言の対で 11）残る：`detPeriodComparisonConstant_spec` → 最初の交換の 1 本と、`ClassSums` の 5 つの宣言 → 周期 `detPeriod`・`detKernel` とその補題。周期の定義 `detPeriod`、`detKernel` は New の何も使わないので ThetaLift へ下ろせるが、その補題（`detKernel_stdEmbFin_mul` など）が交換の道具を使う。これは定義の置き場所ではなく、**良いひねりの証明が下界の交換の定理を使う**という、証明の向きそのもの。まとまりの順を見直すか、交換の道具を独立させるかの判断（§5 の 1）。

## 5. 決めてもらうこと

1. **Exchange を新しいまとまりにしてよいか、どこに置くか。**いまは JetEstimates のすぐ上（使うのは JetEstimates の `twoSidedSubst` だけ）。`twoSidedSubst`（核の置き換えの定義）を ThetaLift へ下ろせば、ThetaLift のすぐ上にも置ける。交換の等式は定理 C の中心なので、LowerBound から抜くことになる。代わりの道は二つ：(a) GoodTwists と LowerBound の間に置く（順は変わらず、LowerBound から交換だけが下へ出る）、(b) 最初の交換だけを別の証明にして、良いひねりが交換の道具を使わないようにする（Lean の書き換え）。
2. **良いひねりの主張の定義を `GoodTwists/Statement` に置いたこと。**利用者の決めた行き先（ThetaLift、NumberTheory など）ではなく、GoodTwists の一番下にした。`regularDenominatorBound` が GoodTwists の `Selmer.clearingBound` を使うので、`IsRegularFamily` は GoodTwists より下に置けない。`clearingBound` も下ろせば、`HasSmallRatios`（高さ、Lattice）や `HasDenominatorsLe`（試験形式、ThetaLift）は ThetaLift に置ける。主張は GoodTwists が証明し LowerBound が使うので、主張のファイルは GoodTwists にあるのが読みやすい、というのがこちらの判断。
3. **許容データの存在（`Reduction/Data/Existence`）を NumberTheory へ動かしたこと。**内容（ベーレンドの集合、素数の組、素点の選び方）は数論。組み立て（Main）に置く手もある。
4. **CM 曲線と周期を Setting に下ろしたこと。**定数 C_P の材料なので Setting にした。代わりに C_P の定義から `vacuumBoundConst` を外す（Lean の書き換え）道もある。
5. **代数的な部分の整性を JetEstimates に入れたこと。**JetEstimates は「jet の四つの評価」のまとまりで、整性は ③ の評価を使う定理。① 〜 ④ の外のものが一つ入る。JetEstimates の下に別のフォルダを切るか。
6. **ShortAndEnough の A の最後の段は Main に残した。**「A の最後の段 → UpperBound」はできない：下の反復持ち上げ `Θ` と目標の格子 `targetLattice`（いまは LowerBound の NormOfChain、TargetLattice）と、正規化したポアンカレ写像（Spanning の `goodPoincare`、`besselForm` を使う）を使う。`Θ`、`chainDeterminant`、`targetLattice` は ThetaLift まで下ろせる（使うのは ThetaLift まで）が、それでも A は Spanning より上。また、正規化したポアンカレ写像は、境目の決まりでは AutomorphicForm だが、Spanning の `goodPoincare` と `besselForm` を使うので、Spanning に置いた。Spanning の中のポアンカレ写像・ベッセル周期を AutomorphicForm へ下ろすかは、この表の外（Spanning のファイルを見ていない）。
7. **辺の解消に要らないが、意味で動かしたもの。**`levelY`、`levelY_le_chosenLevel`（Y_j の上のレベル）、X_j のレベルと形式（Columns の 7）、ShortAndEnough の全部。動かさなくても逆向きの辺は出ない。
8. **ファイル名の案。**`NumberTheory/Fields/ChosenPlaceFacts`（選んだ素点の事実、50）は大きいので、素点・イデール・GL の位数に分けてもよい。名前はどれも仮。

## 6. Lean として成り立つか

- 道具の検査は、宣言の依存（型と値）だけを見ている。分けた後のファイルの間に輪は無く（`--drop-shared-proofs`）、各宣言は自分のまとまり以下のものしか使わない。
- 見ていないこと：`private` な宣言（`spaceYFiniteChange_eq_of_xFin_eq` など）は、使う宣言と同じファイルに入れたが、`open … in`、`variable`、`section` の構造、インスタンスの見つかり方、`@[simp]` の集合が分かれ目で変わることは確かめていない。名前空間（`New.Data`、`New.Rows` など）は変えない前提。
- 実際に分けるときは、空になる 21 ファイルを消し、新しいファイルの import を、表の行き先から作る。
