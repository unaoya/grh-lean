# Lib と New を通した配置の対応表（案）

作業用フォルダ（以下「作業場」）：`/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/map/`
リポジトリ、Lean、git には触れていません。ビルドもしていません。

## 1. 結論

1. 対応表を作りました。データは grh-snapshot の 1,244 モジュールで、宣言は Lib 17,231、New 11,768 です。自動生成の補題は親に寄せ、共有の `_proof_N` だけを通る辺は除きました。完全な表は作業場の `module_map.tsv` にあります。
2. 主題の案は、途中で届いた人の案（8 層 25 主題）に合わせました。直したのは 4 点で、どれも依存のデータから決めました。
   - 層の中の順を 2 か所入れ替えました（土台の層、群と表現の層）。
   - E（持ち上げの塔）を 5 つの段に分けました。
   - 単因子（ElementaryDivisors）を F に移しました。
   - E を F・G の上（H のすぐ下）に置きました。
3. 逆向きの辺は、宣言の対で 19,829 本です。
   - (ア) 19,751 本：D と大きさの仕組み、または NumberTheory・YoungDiagram の D つきの宣言へ向かう辺です。このうち 19,383 本は `New/Setting` へ向かいます。
   - (イ) 78 本：本当の問題です。主題の対で 20 組あり、どれも宣言 1〜11 個を動かす種類のものです。
4. (イ) は、最初の割り当て（依頼文の主題の案をそのまま当てたもの）では 3,522 本ありました。それを 78 本に減らすために使ったのは、次の二つです。
   - 下調べの宣言の移動の一覧 245 宣言（五つの案の split）。
   - 新しく見つけた移動 92 宣言と、モジュール単位の付け替え約 30 件。
5. 分けた後のファイルの輪は 1 つです（FlatBaseChange、下調べで既知）。下調べの案のままでは 4 つありました。
6. 人の確かめたい点への答えです。
   - (1) ヒルベルト 90 とアデールを主題 4 に入れても、4 は 5（類体論）と 9（エルミート）の下に置けます。H90 の 2 ファイルが使うのは 1 と 4 だけです（`IsTameAtLevel`・`IsProfiniteRing` を一緒に入れた場合）。残るのは 4→5 が 7 本、4→9 が 5 本で、どれも数本の補題です。
   - (2) E を D の上・F の下に置いても、E から上への (イ) は 3 宣言を動かせば 0 です。ただし F→E の辺が 149 本あり、F が E の上にいるのが前提です。その辺はすべて BesselPoincare（D つき）と AF/PoincareMap から出ています。そこでこれらを E に移し、順を D → F → G → E → H にしました。この順でも (イ) は 78 本で、増えません。E を「この状況の話」として組み立てのすぐ下に置けるので、こちらを勧めます。
   - (3) 主題の数については 6 節に書きました。
7. 宣言の依存のデータの上だけで確かめました。Lean では試していません。

## 2. 主題の一覧

読み方：機械の集計です（作業場の `stats.py`、`check.py`）。
- 番号は人の案の番号です。「D を使う」は、Setting の D 側のモジュールを直接使う宣言か、主張に `New.Data` が出る宣言です。
- 「すぐ上の使い手」は、この主題を使うほかの主題を、辺の多い順に 4 つまで挙げたものです。
- 判定の目安：使い手が 10 主題以上なら「広い土台」、3 以下なら「特定」としました。

推す順（下から）：3 → 1 → 2 → 4 → 5 → 6 → 7 → 8 → 11 → 10 → 9 → 12 → 13 → 14 → 15 → 17 → 18 → 18b → 19 → 20 → 21 → 16a → 16b → 16c → 16d → 16e → 22 → 23 → 24 → 25

| 番号 | 層 | 主題 | Lib 宣言 | New 宣言 | D を使う宣言 | (ア) 辺 | すぐ上の使い手（辺の数） | 使い手の主題の数 | 判定 |
|---|---|---|---:|---:|---:|---:|---|---:|---|
| 3 | A 土台 | 冪級数と多項式（整閉の可換環を含む） | 186 | 32 | 0 | 0 | 20（1707）、14（606）、18b（358）、21（298） | 25 | 広い |
| 1 | A 土台 | 線形代数（区分行列の群 BesselGroups を含む） | 761 | 129 | 0 | 0 | 18（32064）、10（3046）、12（1847）、17（1839） | 27 | 広い |
| 2 | A 土台 | 解析と測度 | 324 | 0 | 0 | 0 | 18（728）、13（701）、17（582）、15（423） | 19 | 広い |
| 4 | B 数論 | 数体・素点（p 進の素点、アデールとイデール、ヒルベルト 90） | 1480 | 81 | 0 | 0 | 21（20364）、18（12285）、22（7275）、15（6956） | 26 | 広い |
| 5 | B 数論 | 類体論・ヘッケ指標・ヘッケ L 関数（L の零点と素数定理を含む） | 730 | 52 | 0 | 0 | 21（2799）、19（1147）、22（754）、15（534） | 19 | 広い |
| 6 | B 数論 | 虚二次体とその上の円分体（P） | 77 | 207 | 8 | 46 | 22（4434）、14（2323）、16d（1286）、13（1014） | 17 | 広い |
| 7 | B 数論 | 積公式と高さ | 0 | 91 | 0 | 0 | 22（164）、16d（15）、16c（11）、18b（9） | 5 | 特定に近い |
| 8 | C 群と表現 | 有限体上の GL の指標 | 248 | 16 | 0 | 0 | 21（168）、22（62）、12（47）、16c（29） | 8 | 中 |
| 11 | C 群と表現 | シューア加群 | 338 | 107 | 0 | 0 | 22（899）、12（784）、16d（399）、15（333） | 17 | 広い |
| 10 | C 群と表現 | 実のユニタリ群の調和解析・離散系列 | 710 | 358 | 0 | 0 | 22（882）、18（774）、15（388）、12（369） | 14 | 広い |
| 9 | C 群と表現 | エルミート空間とユニタリ群（次数付きの格子を含む） | 989 | 0 | 0 | 0 | 15（6264）、17（4826）、12（4010）、22（3955） | 17 | 広い |
| 12 | D 一般論 | 保型形式とヘッケ（跡公式、局所ヘッケ・岩堀、一般のレベル） | 1223 | 215 | 0 | 0 | 22（3265）、15（1758）、16d（1556）、21（1286） | 15 | 広い |
| 13 | D 一般論 | ヴェイユ表現・フォック模型・局所テータ対応 | 1452 | 41 | 0 | 0 | 17（5026）、15（4867）、22（2799）、14（1258） | 11 | 広い |
| 14 | D 一般論 | テータ関数と jet | 895 | 672 | 2 | 2 | 20（840）、22（269）、16d（134）、15（51） | 7 | 中 |
| 15 | D 一般論 | テータ持ち上げ（一般論） | 655 | 545 | 1 | 5 | 22（2513）、16d（1395）、21（742）、17（77） | 7 | 中 |
| 17 | F D なし | 交換 | 456 | 475 | 0 | 0 | 22（153）、18（3） | 2 | 特定 |
| 18 | F D なし | ポアンカレ写像 | 744 | 3112 | 1 | 1 | 16e（525）、24（57）、22（19） | 3 | 特定 |
| 18b | F D なし | ヘッケの余長と単因子（New/ElementaryDivisors） | 0 | 365 | 0 | 0 | 16c（55）、22（4） | 2 | 特定 |
| 19 | G 良いひねり | p 進ホッジとガロア表現の定義 | 1204 | 476 | 0 | 0 | 21（2020）、20（1794）、22（92） | 3 | 特定 |
| 20 | G 良いひねり | ガロア表現の存在の機械 | 3545 | 0 | 0 | 0 | 21（150） | 1 | 特定 |
| 21 | G 良いひねり | ガロア表現・補助素点のヘッケ環・セルマー加群・New/GoodTwists | 1129 | 1330 | 0 | 0 | 22（669） | 1 | 特定 |
| 16a | E 持ち上げの塔 | 空間の添字と重さ（YoungDiagram の D の部分） | 0 | 174 | 172 | 1529 | 22（3390）、16d（831）、16c（579）、16e（355） | 5 | 特定 |
| 16b | E 持ち上げの塔 | レベル M・N とひねり・指標 | 0 | 191 | 190 | 1047 | 22（3390）、16d（897）、16c（457）、16e（68） | 7 | 特定 |
| 16c | E 持ち上げの塔 | 保型形式の空間とレベル（AF の D の層） | 0 | 240 | 224 | 1937 | 22（1351）、16d（437）、16e（146）、24（54） | 4 | 特定 |
| 16d | E 持ち上げの塔 | 持ち上げ（ThetaLift の D の層） | 0 | 437 | 315 | 2478 | 22（843）、24（5）、16e（1） | 3 | 特定 |
| 16e | E 持ち上げの塔 | ポアンカレ写像の当てはめ（BesselPoincare、AF/PoincareMap） | 0 | 104 | 104 | 1382 | 24（30）、22（11） | 2 | 特定 |
| 22 | H 組み立て | 上界・下界 | 0 | 1809 | 1289 | 10210 | 24（24） | 1 | 特定 |
| 23 | H 組み立て | 素数の和と損失 | 0 | 130 | 125 | 1114 | 24（9）、25（4） | 2 | 特定 |
| 24 | H 組み立て | 設定（D、大きさの仕組み）と主不等式 | 0 | 228 | 219 | 0 | 25（121） | 1 | 特定 |
| 25 | H 組み立て | 主不等式の後（D の存在、判定法、Main ほか） | 85 | 151 | 33 | 0 | — | 0 | — |

Main（5 宣言）と Statements（4 宣言）は 25 に入れました。

**すでに主題ごとになっている New のフォルダの、上の段と下の段**（読み方：機械の集計。D を使う宣言の数で分けました）

| フォルダ | 下の段（D なしの一般論）→ 行き先 | 上の段（D の当てはめ）→ 行き先 |
|---|---|---|
| AutomorphicForm | General（75）、Spaces の GradedLattices・StandardLines（56）→ 12 | FormSpaces、Levels、SourceForms、Spaces の Forms・GradedLiftSpaces・LiftTowerGrading → 16c。PoincareMap（6）→ 16e。SourceForms/HeckeEdgeCoordinates → 16c（単因子を使う） |
| ThetaLift | DescentPair、EdgePairs、Chains、Kernels の 5 ファイル → 15。D を使う宣言は 1 | SingleLifts、UpperRow、LowerRow、PairLifts、Kernels/DefiniteKernel{Scale,Size} → 16d。この中にも D なしが 122 宣言ある（例：PairLifts/CriticalCharacterPairLift 43、UpperRow/LiftLawsModuloN 24） |
| ThetaFunction | 全部 → 14。D を使う宣言は 2（Galois） | — |
| JetEstimates | Divisibility、Size、Sharpness の 5 ファイル → 14 | Sharpness/{AdmissibleData,LevelFrame} と NT/Size/NearPairs → 22 |
| LowerBound | D なしは 464 宣言（FalseLifts 154 は全部 D なし） | D は 1,048 宣言。フォルダ全体を 22 に置いた |
| UpperBound | D なしは 53 宣言 | D は 170 宣言。全体を 22 に置いた |
| GoodTwists | 全部 D なし（1,806）。Lifting → 19、残り → 21 | — |
| ElementaryDivisors | 全部 D なし（365）→ 18b | — |
| PoincareMap | D は 1 宣言（MainTerm/Constants）だけ → 18 | — |
| Exchange、DiscreteSeries、ProductFormula、LinearAlgebra | 全部 D なし | — |

## 3. 対応表

読み方：機械の集計です（作業場の `table2.md` と同じ内容）。
- 表の数は宣言の数です。行き先の列は 2 節の番号です。
- 「下は例外」の行は、主な行き先と違うファイルを右の列に挙げています。「宣言の単位で割る」ファイルは、宣言ごとの行き先を `decl_overrides.tsv` に書きました。

**Lib**

| いまの場所 | 宣言 | 行き先 | 例外・割れる所 |
|---|---:|---|---|
| Adelic/Adeles、AdelicMatrixSpaces、FiniteAdeles | 313 | 4 | FiniteAdeles/AdditiveCharacter の U(n) の位相の instance 2 → 1 |
| Adelic/Hecke | 125 | 4（Basic、ClassSums、SpanProducts） | WeightsAndPolynomials、MatrixWeightsAndSubstitutions → 1。HeckePolynomialCoefficients、IntegralLatticeFunctions → 12 |
| Adelic/QuotientMeasure | 153 | 2 | IwasawaUnfolding → 12 |
| Adelic/SemilocalAnalysis | 87 | 4 | LocalFactors の upsilon の補題 4 → 5 |
| Adelic/Unitary、UnitaryArithmetic、HermitianIsometries、Reduction | 712 | 9 | Reduction/LatticeCovolumes → 18。StrongApproximation・ComponentsAndBlockSums・CongruenceLevels の 9 宣言 → 4。WittTheorem の 1 宣言 → 1 |
| Adelic/AutomorphicForms | 372 | 12 | PAdicGauge の `embValRing` → 4。SmoothAlgebraicForms の HC パラメータの補題 7 → 10 |
| Adelic/TraceFormula | 484 | 12 | — |
| Analytic | 151 | 25（判定法の解析） | EntireLFunction、PrimeNumberTheorem、ZeroSymmetry → 5 |
| Base、Speed | 3 | 1 | — |
| CM（全部） | 647 | 14 | — |
| ClassField/GaloisActions | 49 | 4 | — |
| ClassField/Places | 374 | 4 | CMExtensions、KummerCyclicClasses → 5。CMBaseChangeSteps → 6 |
| ClassField/GaloisCohomology | 194 | 5 | ContinuousCocycles などにある局所体の語彙 17 → 4 |
| ClassField/Global | 171 | 5 | CMSplittingCharacters、NormOneCharacters → 6。CMConjugation → 5 |
| ClassField/HeckeCharacter | 176 | 5（Basic、AlgebraicValues） | SplitTameCharacters、TameModulus、SplittingCharacters → 13。SplitTameCharacters の局所成分 4 → 5 |
| ClassField/HeckeL、CyclicIndex、SplittingCharacters | 101 | 5 | EulerProduct の 3 → 4 |
| ClassField/Local | 62 | 5（ArtinMap） | AdelesAtPlaces、AdelicDeterminantComponents → 9 |
| ClassField/LocalDuality | 88 | 5 | CrystallineDuality → 19 |
| ClassField/Grunwald | 40 | 5 | `IsStepOfLocalChar` の 13 → 21 |
| ClassField/Avatar | 24 | 21 | HeckeBaseChange のヘッケ指標の補題 7 → 5、1 → 6 |
| ClassField/GreenbergWiles、SelmerConditions | 210 | 21 | — |
| Cohomology | 1145 | 20 | Etale/PadicTestAlgebras → 19。FlatBaseChange の 16 は新しいファイルへ（galois の案） |
| Cyclotomic（全部） | 148 | 21 | — |
| DiscreteSeries | 1399 | 10 | Bessel、Bruhat、ArchimedeanCells → 18。CuspKernel → 12。OscillatorActions、Theta → 13。Holomorphic → 15 |
| GLn/SchurModule、Branching | 385 | 11 | Polarisation、SchurOrthogonality → 10。SchurNorm、WeightRepresentation → 12。Basic の `Monomials` ほか 4 → 3 |
| GLn/Dual | 71 | 12 | — |
| GaloisRep/Hilbert90 | 78 | 4 | `unitary_hilbert90_at_level` → 9 |
| GaloisRep/Main | 290 | 21 | Defs、LocalConditions、AttachedRepresentations、GoodReductionCriterion → 19 |
| GaloisRep/BaseChange、LocalGlobal、Pseudocharacter、QuadraticDescent、TaylorWiles | 474 | 21 | BaseChange/Defs の `IsProfiniteRing` → 4 |
| General/Algebra | 382 | 4（AdicCompletion、FittingIdealsAndLengths） | 冪級数・多項式・整閉 → 3。ResidueSums → 10。点の関手の 9 ファイル → 20。BlockFittingBound、SharpMinors → 21 |
| General/Analysis | 82 | 2 | MeanValueAndTaylor → 3。RealComplexForms → 1 |
| General/Combinatorics | 15 | 3 | — |
| General/ComplexGaussians | 19 | 2 | 行列の補題 4 → 1 |
| General/FullRankLattices、Groups、Topology、MatrixMinors | 296 | 1 | — |
| General/Geometry | 454 | 20 | HolomorphicJets の `ValuativeArc` 10、LineBundles の `specMap`、GaloisCovers の 2 → 3・1 |
| General/LinearAlgebra | 458 | 1 | PartnerAlgebra（28）→ 17 |
| General/Measure | 199 | 2 | QuadricDisintegration → 18 |
| General/NumberTheory | 282 | 4 | FiniteFieldCharacters → 1 |
| LocalGL/Green、Shintani | 248 | 8 | — |
| LocalGL/Iwahori、SphericalChainLemma | 174 | 12 | `IsTameAtLevel` ほか 3 → 4 |
| PadicComparison（全部） | 581 | 20 | — |
| PadicHodge | 1079 | 19 | Limit → 21 |
| Shimura | 1468 | 20 | ComplexTheta → 14。Uniformisation/AdelicFrames の `AdelicTorsion` 系 21 → 4。HeckeData の `numberedRoots` ほか 3 → 12、2 → 9 |
| SiegelWeil/Formula、RallisInner、UnramifiedSeries、LatticeNeighbours | 259 | 15 | Formula/StrongApproximation → 17 |
| SiegelWeil/Tower、SingularForms、LineParabolics | 344 | 17 | Tower の `Exchange.lValueProd` → 5 |
| SiegelWeil/OneVector、Mass | 123 | 18 | Mass の 1 → 9 |
| Weil/HeisenbergRepresentation、OscillatorData、ThetaFunctionals、Fock、DualPairIntegrals | 377 | 13 | HeisenbergModel の ℂ の instance 2 → 2、`frameCoords` → 4 |
| Weil/Construction | 389 | 13 | WeilData → 6。MatrixRepresentations → 10。AlgebraicMultiplier、TightFrames → 14。FiniteMultiplier の `selfDualAddChar` 2 → 6。`traceOneAdele` 3 と AdelicRepresentation の 2 → 9 |
| Weil/DualPair | 408 | 13 | Defs の `Modulus` 38 → 4。GaloisLaw → 14。`scalarFin` → 9 |
| Weil/MixedModel | 259 | 13 | IsotropicSplitting の前半（123）→ 9 |
| Weil/Lift、Seesaw、CompactLift、HolomorphicTheta | 149 | 15 | CompactLift/ThetaKernelDefs の `IsLiftWeight`・`schurCoeffPoly` ほか 4 → 11 |
| Weil/Periods | 373 | 9（Grading、GradedLattice、LatticeBounds、PointLattice、RealAndFinitePoints、StringPowers） | ConstantTerm、DescentVanishing、Unfolding と、BesselIntegral・Equivariant の残り → 15 |
| Weil/Unramified | 93 | 12 | HeckeTransfer → 15 |
| Weil/LineSlices、TameGaussSum | 82 | 17 | — |
| Weil/ThetaExpansions | 112 | 14 | ThetaJets の `boxes` → 1、`schurJet` → 11 |

**New**

| いまの場所 | 宣言 | 行き先 | 例外・割れる所 |
|---|---:|---|---|
| AutomorphicForm/General | 75 | 12 | — |
| AutomorphicForm/Spaces | 88 | 12（GradedLattices、StandardLines） | Forms、GradedLiftSpaces、LiftTowerGrading → 16c（`Shape.besselIndexEquiv` → 1） |
| AutomorphicForm/FormSpaces、Levels、SourceForms | 203 | 16c | — |
| AutomorphicForm/PoincareMap、BesselPoincare（全部） | 104 | 16e | — |
| Criterion、Main、OneSidedBound | 12 | 25 | — |
| DiscreteSeries（全部） | 319 | 10 | — |
| ElementaryDivisors（全部） | 365 | 18b | — |
| Exchange（全部） | 474 | 17 | — |
| GoodTwists | 1806 | 21 | Lifting（476）→ 19 |
| JetEstimates | 172 | 14 | Sharpness/AdmissibleData、LevelFrame → 22 |
| LinearAlgebra | 205 | 1 | LeviSchur → 11 |
| LowerBound、UpperBound（全部） | 1735 | 22 | — |
| MainInequality（全部） | 8 | 24 | — |
| NumberTheory/Fields | 697 | 下の内訳 | 一般（AdelicMatrices、AdelicNorms、AdelicRepresentatives、FrequencySums、FrobeniusCycles、FrobeniusCycleArithmetic、IntegralVectorCounts、IntegralMatrixScaling、PadicPlaces）→ 4。体の算術（CyclotomicDifferent、PrimeDecomposition、SplitPrimePlaces、InfinitePlacePermutation、PrimePartners、ModulusCardinality、WeilData）と誘導された素点 → 6（`vacuumRoot` 3 → 14）。SplitLevel の D なし 5 ファイルと Residues の D なし 11 → 12。ChosenPlaces、ChosenIdeles、SplitLevel の D、LevelPrimePlaces、LevelPrimeCharacters、LiftWeightsLevelsAndTwists、CriticalPairs、DataExistence/LevelRange → 16b（liftChar の類は 16b の新しいファイル）。targetParameter 3 → 16a。重さの大きさ 14 と FieldSizes → 24。MarkedPlaces の残り 55 → 23。DataExistence の残り 4 → 25 |
| NumberTheory/LValues | 20 | 16b | HeckeValueNormRatios、ModulusNormPowers → 5 |
| NumberTheory/Polynomials | 32 | 3 | — |
| NumberTheory/Size | 132 | 23 | ValuationRingRowOperations、FactorialValuation → 1。VonMangoldtSums → 5。PartnerWeightSums → 14。NearPairs → 22 |
| NumberTheory/Twist | 5 | 16b | SpaceCharacters → 17 |
| NumberTheory/Zeros、PrimeValuationSums | 40 | 5 | — |
| NumberTheory/PrimeSums | 2 | 23 | — |
| PoincareMap（全部） | 3112 | 18 | — |
| ProductFormula（全部） | 91 | 7 | — |
| Setting | 265 | 24 | FieldTower、FieldsAndPlaces → 6。CMConstants → 14 |
| ThetaFunction（全部） | 520 | 14 | — |
| ThetaLift/Chains、DescentPair、EdgePairs、Kernels の 5 ファイル | 545 | 15 | — |
| ThetaLift/SingleLifts、UpperRow、LowerRow、PairLifts、Kernels の 2 ファイル | 437 | 16d | — |
| YoungDiagram | 295 | 16a（添字・符号・重さ・大きさ・グリッド） | SteepParameters、RegularParameters と、BlockIndex・entrySign・gridBlocks ほか 16 → 10。InsertBlock → 13。ProductsOfMinors、DeterminantProducts、列の数え上げ 8 → 11。BadTypeCoefficients と多項式のラベル 10 → 8。`chosenGL`・`e₀` の系 6 → 16c |

**作業場に置いた機械が読む表**

- `module_map.tsv`：全 1,244 モジュールについて、宣言の数、D を使う宣言の数、行き先、層、段、割れる時の内訳。
- `decl_overrides.tsv`：モジュールの規則と違う所へ行く 337 宣言。出どころの列で、五つの案のどれか、新しく挙げた移動（`new`、`new5`〜`new7`）かが分かります。
- `layout.json` と `layout_split.tsv`：layout_check の形です。
  - `study/tools/layout_check.py` は Lib に規則を当てないので、Lib を含む検査には写しの `study/drafts/lib-layout/galois/layout_check_lib.py` を使います。
  - `layout_check_lib.py grh-snapshot layout.json --split layout_split.tsv --drop-shared-proofs` を流し、逆向きの辺が宣言の対で 19,829 本、ファイルの輪が 1 つになることを確かめました（出力は `layout_check.out`）。
  - この道具は (ア) と (イ) を分けません。分けて数えるのは作業場の `check.py` です（`python3 -P -s check.py plan8`）。
- `i_edges.tsv`：(イ) の 78 本を宣言の単位で並べたもの。

## 4. 検査の結果

読み方：機械の集計です（`check.py`。`--drop-shared-proofs` と同じ数え方で、import で届かない見かけの辺 2 本は除きました）。

**逆向きの辺**：宣言の対で 19,829 本。(ア) が 19,751 本、(イ) が 78 本です。

**(ア) の、使う側の主題ごとの表**（書き換えの大きさの目安）

| 使う側 | → Setting（D と大きさ） | → NT・YD の D つきの宣言 | 使う宣言 |
|---|---:|---:|---:|
| 6 虚二次体（誘導された素点など） | 46 | 0 | 8 |
| 14 テータ関数と jet | 2 | 0 | 2 |
| 15 テータ持ち上げ | 5 | 0 | 1 |
| 18 ポアンカレ写像 | 1 | 0 | 1 |
| 16a 添字と重さ | 1,489 | 40 | 172 |
| 16b レベルとひねり | 1,044 | 3 | 190 |
| 16c AF の D の層 | 1,921 | 16 | 224 |
| 16d ThetaLift の D の層 | 2,433 | 45 | 315 |
| 16e BesselPoincare | 1,369 | 13 | 104 |
| 22 上界・下界 | 9,740 | 238 | 1,289 |
| 23 素数の和と損失 | 1,105 | 9 | 125 |
| 計 | 19,383 | 368 | — |

- P（体の塔）だけへの辺は、逆向きになりません（P は 6 に置きました）。
- 6 の 8 宣言は、MarkedPlaces と PrimePartners から下ろした `Data.inducedPlace` の系です。D を取っていますが、中身は体の素点の話です。
- 14・15・18 の (ア) は計 8 本で、宣言は 4 個（Galois の 2、DescentPairSplitPlaces、MainTerm/Constants）です。

**(イ) の 78 本**（主題の対ごと。代表と、消すための移動の案）

案はどれも依存のデータで見ただけで、試していません。

| 対 | 辺 | 代表（使われる側） | 案 |
|---|---:|---|---|
| 3→4、1→4 | 11＋5 | `valRingCp`、`PadicField` の instance（General/Algebra/AdicCompletion） | Mathlib の `PadicComplexInt` に寄せる（候補 136）。寄せないなら、この 3 宣言を 3 へ |
| 4→6 | 9 | `stdLattice.selfDualAddChar`、`WeilData` | 4 に下ろした `Modulus` のうち、`primAddChar` 系の 4 宣言を 6 へ戻す |
| 12→13 | 7 | `idem_mul_star`（SchwartzBruhat）、`isUnit_iff_residueAt_ne_zero` ほか、`Seesaw.commute_scalarFin`、`AutChar.spaceChar` | 6 宣言を 5・9 へ |
| 4→5 | 7 | EulerProduct の対数の評価 5 | 4 へ（`eulerProd` と一緒に） |
| 5→6 | 7 | `IsStep`（CMBaseChangeSteps）、`conjGal` の補題 4 | 5（CM 体の語彙）へ |
| 4→9、5→9、6→9 | 5＋4＋3 | `denseRange_Φ`、`ψf` の補題、`Gf`、`Weil.normNegOne`、`exists_unit_star_mul_self_eq` | Unitary/StrongApproximation の ψf・Φ の部分（約 5 宣言）と、Witt の 2 宣言を 4 へ。`Gf` は 9 に残して、使う側の 1 宣言を上げる |
| 1→2 | 3 | `measurePreserving_curry`・`_flip`、`one_le_re_of_mem_roots_charpoly_inv_mul` | 1 へ。Mathlib に同名があるかは見ていない |
| 10→9 | 2 | `wittTransportOrdered`（`_mul`） | WittTheorem の `wittColumnStep`、`wittTransportOrdered_spec` と一緒に 1 へ（automorphic の案の意図どおり） |
| 9→15、12→15 | 2＋2 | `Grading.unipotentChar`、`IsEquivariant.continuous`・`rat_mul`、private 1 | 9 へ（もう 7 宣言を 9 に移した残り） |
| 9→20 | 2 | HeckeData の private 2 | 9 へ |
| 14→22 | 2 | NearPairs の `padicValNat_*` 2 | 3 か 4 へ |
| 3→1、3→2、3→11、1→4（1）、4→21、9→18、10→12 | 各 1 | `instFactPrimeRingChar_lib`、`integral_integral_skew_product`、`symPowMatrix`、`Exchange.negCount`、`Selmer.mem_span_row_mul_diagonal_mul_iff`、`mem_stdRatPoints_iff`、`hcParameter_strictAnti` | それぞれ使う側の主題へ下ろす |

- 上の案を全部行うと、動かすのは約 35 宣言です。(イ) はほぼ 0 になる見込みです（推測。数え直していません）。

**ファイルの輪**：1 つです。`Cohomology/Etale/FlatBaseChange` ↔ `PadicComparison/Descent/{CohomologyBaseChange,TestCategory}`。下調べのとおり、CohomologyBaseChange をファイルごと関手のコホモロジーへ移せば消える見込みです。

ほかの輪は、次のようにして消しました。
- Adelic と H90 の輪：`Weil.normNegOne` ほか 1 を WittTheorem 側へ置きました。
- IsotropicSplitting ↔ MixedLaw の輪：`isOrthoIntegral_hyperbolicSpace_x` の 2 宣言を 9 に残しました。
- LiftWeightsLevelsAndTwists ↔ ThetaLift/LiftCharacters の輪：liftChar の類を 16b の新しいファイルへ置き、`liftTamePart_eq_one` も一緒に動かしました。

**新しく挙げた移動**（下調べの一覧に無いもの。92 宣言とモジュール単位の付け替え）

主なものは次のとおりです。
- `General/Topology`、`RealComplexForms`、`FullRankLattices`、`Groups/BesselGroups`（全部）→ 1。BesselGroups は 9・8・12・15・16 も使っていて、ポアンカレ写像専用ではありません。
- `AbsIntegrallyClosed`（＋LocalInstances）、`ValuativeArc` の 10、`specMap`、`Variety.CommAlg` → 3。整閉の instance は 17 の主題が使っていて、点の関手の主題の外です。
- `FiniteFourier`、`FourierTransforms`、`FibreMeasure` → 2。
- `ImaginaryQuadraticField`、`CMRootsOfUnity`、`FittingIdealsAndLengths`（DVR、`PadicIntegerRing`）→ 4。
- `ClassField/Local/AdelesAtPlaces`（`G.det`）→ 9。`HeckeCharacter/{SplitTameCharacters,TameModulus,SplittingCharacters}` → 13 の上の段。13・15・16 が使っていて、交換専用ではありません。
- `Analytic/EntireLFunction`、`ZeroSymmetry`、`NumberTheory/Zeros`、`VonMangoldtSums`、`PrimeValuationSums` → 5。
- `Twist/SpaceCharacters` → 17。`YoungDiagram/InsertBlock` → 13（DS/Theta/BlockRule の上にあるため）。`RegularParameters` → 10（HC パラメータを使うため）。
- `Weil/Periods` の格子の 6 ファイル → 9。`GaloisRep/Main/ThetaLift` → 21。
- ElementaryDivisors → 18b。BesselPoincare → 16e。NearPairs と Sharpness の D の 2 ファイル → 22。

## 5. 五つの案の食い違いと、どう決めたか

読み方：五つの案の rules と split を読み、依存のデータで判断しました。数学として自然かは、名前と冒頭の注釈で見ただけです。

| 対象 | 案ごとの行き先 | 採ったもの | 理由 |
|---|---|---|---|
| `Weil/HeisenbergRepresentation` | galois：Lib の下（LibLow）。automorphic：ヴェイユ表現 | 13（`frameCoords`、ℂ の instance だけ下へ） | 下が使うのはその 3 宣言だけ |
| `GaloisRep/Main/ThetaLift` | automorphic：テータ持ち上げ。galois：存在 | 21 | Avatar と GaloisRep の定義を使う（5 本） |
| `LocalGL/Iwahori`、`Weil/Unramified/HeckeGL` | galois：岩堀を周期環の下に。automorphic：HeckeGL を保型形式へ。候補 135：HeckeGL を LocalGL へ | 両方 12（局所ヘッケ） | 依頼の主題に岩堀の置き場所が無かった。使い手は跡公式、志村、ガロア表現で、どれも 12 より上 |
| Adelic の Unitary.Defs、StrongApproximation、ComponentsAndBlockSums、CongruenceLevels | general（案 A）：類体論より下の「Adelic の基礎」。automorphic：エルミート空間 | 9。下が使う 9 宣言だけ 4 へ | ファイル全体を 4 に下ろすと 9 の主題が 4 に混ざる。下から使われるのは少数 |
| ClassField の C7（U(1) の指標） | general：Weil の上か Exchange。automorphic：交換（L16） | AdelesAtPlaces → 9、Tame 系 → 13 の上の段 | 13・15・16 が使う（交換専用ではない） |
| `General/Groups/BesselGroups` | general：ポアンカレ写像（一般部だけ線形代数へ）。split_clusters4：ベッセルの補題を BesselGroups へ | ファイルごと 1。ベッセルの補題 4 も 1 | 使うのは 1 だけ。使い手は 9 の主題 |
| `FibreMeasure`、`QuadricDisintegration` | general：ポアンカレ写像 | FibreMeasure → 2、Quadric → 18 | FibreMeasure は DS/Haar が使う |
| `FiniteFourier` | general：交換の道具 | 2 | 4 の LocalFactors と Modulus が使う |
| `Weil/Construction/WeilData` | automorphic：数体のアデール。候補 135：数体とアデールの層 | 6 | 5（類体論）を使う（8 本）。4 に置くと 4→5 が逆向きになる |
| `ImaginaryQuadraticField` | 依頼の案：9（虚二次体）。general：G1（土台） | 4 | 4・5 が使う（51＋42 本） |
| `FittingIdealsAndLengths` | 依頼の案：23。general：G2（良いひねり） | 4 | 4（35）、7（13）、19（672）が使う |
| `NumberTheory/Zeros`、`Analytic/PrimeNumberTheorem` | 依頼の案：27（主不等式の後）。sn：NT の土台 | 5 | 23（素数の和）が Zeros を使う（21 本） |
| `Setting/CMConstants` | sn：Set.P。候補 137：ThetaFunction | 14 | 使い手は ThetaFunction と JetEstimates |
| liftChar の類、`LevelPrimeCharacters` | sn：ThetaLift へ | 16b（ひねりと指標） | ThetaLift へ移すとファイルの輪が残る。指標の話なので 16b が合う |
| `isOrthoIntegral_hyperbolicSpace_x`（＿inv） | automorphic：MixedLaw（13） | 9 | 9 の IsotropicSplitting が使う。ツールが「食い違い」として出した唯一の宣言 |
| `wittTransportOrdered`（＿mul） | automorphic：WittOverFields（1） | 9 | WittTheorem の補題を使う。1 に置くとファイルの輪ができた |
| `InsertBlock`（中心の系） | yd：YD の Parameters。候補 137：離散系列 | 13 | DS/Theta/BlockRule を使い、BlockRule は Fock を使う |
| `RegularParameters`、`ProductsOfMinors` | yd：YD の General。候補 137：シューア加群の側 | RegularParameters → 10、ProductsOfMinors → 11 | RegularParameters は HC パラメータ（10）を使う |
| `Twist/SpaceCharacters` | sn：NT の一般。automorphic：「下ろす」 | 17 | Weil の `spaceChar` を使う |
| `Avatar/HeckeBaseChange` | galois：存在。general：GaloisRep の中 | 21。ヘッケ指標の補題 7 → 5、1 → 6 | 下の主題が使うのはその 8 宣言 |

- galois の split2 で機械的に足された FlatBaseChange の 16 宣言と AdelicTorsion の 20 宣言は、案のまま採りました。数学として自然かは見ていません。

## 6. 主題の案を直した所

読み方：依存のデータから決めました（作業場の `perm.py`：層の中の並べ方を全部試して、逆向きの辺の少ないものを選んだ）。

1. **土台の順を 3 → 1 → 2 にしました**（人の案は 1 → 2 → 3）。
   - 逆向きの辺は 30 本から 14 本に減ります。
   - 3（冪級数）が 1（線形代数）を使う辺は 0 本、1 が 3 を使う辺は 17 本でした。
   - 3 には整閉の可換環（AbsIntegrallyClosed）も入れました。名前は「可換環・冪級数・多項式」の方が合います。
2. **群と表現の順を 8 → 11（シューア）→ 10（調和解析）→ 9（エルミート）にしました**（人の案は 9 → 10 → 11）。
   - 逆向きの辺は 52 本から 22 本に減ります。
   - 調和解析がシューア加群を使う辺は 181 本、逆は 14 本です。
   - エルミート空間が DS/Haar（`measureSpaceU`）を使う辺は 38 本、逆は 8 本です。
3. **E を 5 つの段に分けました。** 段の間の辺（下調べで言う (ア) を含む全部）は次のとおりです。
   - 「レベル」と「ひねり・指標」は互いに使い合っていました（16 本と 28 本）。下調べの N6⇄N8 の輪と同じものなので、一つ（16b）にしました。
   - 順は 16a 添字と重さ → 16b レベルとひねり → 16c 保型形式の空間 → 16d 持ち上げ → 16e ポアンカレ写像の当てはめ です。
   - 16c は 16a を 554 本、16b を 407 本使います。16d は 16a、16b、16c を計 1,686 本使います。
   - 主題としてまとめるなら、二つが自然です。「塔の添字・レベル・指標」（16a＋16b、365 宣言）と、「塔の上の形式と持ち上げ」（16c〜16e、781 宣言）。
4. **E を F・G の上に置きました（人の確かめたい点 (2)）。**
   - F・G から E への辺は、BesselPoincare と AF/PoincareMap（どちらも D つき）から出るものだけでした（149 本）。この 2 つを E（16e）に入れると、F と G は E を使いません。
   - E→F・G は、3 宣言（`Exchange.lValueProd`、`classSum_stdRatPoints_eq_mass`、`classAut_eq_bot`）を 5・9 へ下ろすと 0 本です。
   - 「D と E の間」に置いても、「G と H の間」に置いても、(イ) は同じ 78 本です。後者の方が「一般論 → この状況 → 組み立て」が読めるので勧めます。
5. **単因子（ElementaryDivisors）を H から F へ移しました（18b）。** 全 365 宣言が D なしで、使うのは 12 までです。
6. **依頼の主題の案（27 主題）から変えた所**（主なもの）
   - 主題 5（ヒルベルト 90）と 7（アデールとイデール）は、人の案のとおり 4 の中の段にしました。
   - 4 の中の順は、数体・素点 → アデール → ヒルベルト 90 です。H90/UnitaryGroups がアデールを使うためです。
   - 零点と素数定理は 25 でなく 5 に入れました（5 節）。
   - 「ガロア表現の定義」は 21 でなく 19 に入れました。キシン加群が使うためです（galois の案の順と同じ）。
7. **主題の数についての意見（人の確かめたい点 (3)）**
   - 8 層 25 主題は、多すぎないと見ます。各主題の中身がまとまっていて、層の中の逆向きの辺はほとんど 0 です。
   - まとめる候補が三つあります。
     - 7（積公式、91 宣言）は、4 の段にできます。使うのは 1 と 4 だけです。
     - 8（有限体上の GL、264 宣言）は、11 と並べて一つの「GL の表現論」にできます。互いの辺は 0 本です。
     - E は上の 3 のとおり二つにします。
   - 逆に、4（1,561 宣言）と 20（3,545 宣言）は大きいです。それぞれ中に段（サブフォルダ）が要ります。

## 7. 段取りの案

読み方：推測です。「動かせる」は、フォルダの移動で逆向きの辺が増えない、という意味です。フォルダの移動そのものは、Lean ではいつでもできます。

**候補 135・137 の後、D を外す書き換えを待たずにフォルダごと動かせるもの**（(ア) が 0 か、ほぼ 0）

1. **20 機械**：Shimura（ComplexTheta と下へ出す約 25 宣言を除く）、Cohomology、PadicComparison、General/Geometry。外から使うのは 21 だけで、まとまった 1 つの箱です。
2. **19・21 良いひねり**：PadicHodge＋Kisin＋CrystallineDuality＋GoodTwists/Lifting で 19。GaloisRep＋GreenbergWiles＋Cyclotomic＋GoodTwists の残りで 21。どれも D なしです。
3. **17 交換**：Lib の L16＋New/Exchange。全部 D なしで、使い手は 22 だけです。
4. **18 ポアンカレ写像・18b 単因子**：L17＋New/PoincareMap（D は 1 宣言）と、New/ElementaryDivisors。
5. **10 調和解析**：Lib/DiscreteSeries の解析の部分＋New/DiscreteSeries＋SteepParameters・RegularParameters。
6. **14 テータ関数と jet**：CM、ComplexTheta、ThetaExpansions、New/ThetaFunction、JetEstimates の D なしの部分（D は 2 宣言）。
7. **12・13・15**：Lib から割るファイルが多いので、135 の取り込みの後に主題ごとに頼みます。15 は D が 1 宣言です。
8. **1〜9・11 の土台**：General を割るのが中心です。135 で動く部品と重なるので、135 の報告を見てから頼みます。

**D を外す書き換えを待つもの**（Setting を上に置く形が成り立つのは、書き換えの後）

- 16a〜16e と 22・23。D を使う宣言はそれぞれ 104〜1,289 個あります。
- フォルダを E・H の位置に集める移動は今でもできます。ただし、Setting への逆向きの辺は残ります。
- 書き換えの順は、(ア) の多い所より、使い手の多い所からが効く見込みです。16a（172 宣言、5 主題が使う）と 16b（190 宣言）が先です。
- 6 の 8 宣言（誘導された素点）は、D を外すか、16b に置くかを決める必要があります。

## 8. 確かでない所

- **1・3・4 節（機械の集計）**
  - 辺は宣言の依存のデータの上の数です。import の実際の変更、名前空間、`private`・instance・`variable` の移動、ビルドは確かめていません。
  - 動かす宣言の証明が、移した先の import で閉じるかは見ていません。
  - private の宣言（`_private...`）も 1 宣言として数えています。
- **「D を使う」の判定**：直接の依存だけを見ました（閉包ではありません）。(ア) の (NT・YD の D つき) もこの判定によります。
- **2 節の判定**（広い／特定）：使い手の主題の数による目安です。大きな定義（`U`、`Space`）を通るだけの使い手も数えています。
- **4 節の (イ) を消す案**：数え直していません。約 35 宣言で 0 になるというのは推測です。
- **5・6 節（判断）**
  - 数学として自然かは、名前・冒頭の注釈・依存で判断しました。証明は読んでいません。
  - 特に次の三つは主題の名前と合わない可能性があります。
    - BesselGroups を線形代数に入れたこと。
    - 整閉の可換環を土台の 3 に入れたこと。
    - `Weil/Periods` の格子のファイルを 9 に入れたこと。
- **下調べの案との対応**
  - 下調べの split は印 snap-20261202-12 で作られています。いまのデータで名前が解決できない宣言はありませんでした。
  - ただし `targetParameter` などは、split の「今のファイル」とデータのモジュールがずれている所があります（検査には影響しない）。
- **New の名前空間**：名前空間が「使い道の名前」のもの（`Exchange.`、`Floors.`、`Variety.` など）は、行き先と合いません。名前の付け替えは対象にしていません。
