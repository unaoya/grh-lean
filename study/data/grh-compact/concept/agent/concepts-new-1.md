# 概念の一覧（New 前半：Data, Seesaw, Columns, TwistedHecke, Curve, Core, Endgame, Heights, Forms, Trace, Patching, Lift, Selmer, GaloisRep, Weil, SiegelWeil, Statements）

入力：`input-new-1.tsv`（510 定義）。割り当ては `assign-new-1.csv`。概念は 31 個。括弧内は定義の数。
GaloisRep・Weil・SiegelWeil のフォルダの定義は入力に入っていなかった（instance を除いた結果と思われる）。

## C1 固定パラメータと体 E（N₀・d・K・E=K(ζ)・差積）（21）
固定した N₀、素数 d と、そこから作る虚二次体 K = ℚ(√−d)、E = K(ζ)（ζ は位数 N₁）とその特別な整数。
- 固定パラメータ N₀・d：構造体 `Parameters` とその成分
- 体 K・E と円分体：K、E、N₁ = 3^c 2^s N₀、`towerDeg`、円分体への埋め込み
- E の特別な整数（ζ・√−d）：ζ、c₀ = (1+√−d)/2、√−d
- 差積（different）：P′(ζ)、純虚な生成元 ϖ、イデール α
- 判別式：根判別式 rd_E
- 定数 c：N₀・d だけで決まる定数 `Parameters.c`
代表：`Parameters`、`Parameters.E`、`Parameters.ϖ`
基礎として使う概念：なし（最も基礎）

## C2 E の無限素点とガロア群（Φ・CM 型・tops・thick）（14）
E の無限素点の集合 Φ。Gal(E/K) ≅ (ℤ/N₁)^× と同一視され、tops（≡ 1 mod N₀ の素点）と thick（データで選ぶ素点）という部分集合をもつ。
- 無限素点の群 Φ ≅ Gal(E/K)：`galOfPlace`、`placeMulEquiv`、`placeOfInt`、`placeClass`、`placePerm`
- tops と thick
- フロベニウス元：Gal(E/ℚ) = Φ × {±1} の中のフロベニウス `frobElem`
- CM 型：`cmSign`
代表：`Parameters.Φ`、`Data.tops`、`Parameters.galOfPlace`
基礎：C1

## C3 許容データとスケール（x・x₁・b・m・r・k・t・a）（20）
証明の「データ」：スケール x ≪ x₁ ≪ b と、そこから決まる整数（持ち上げの数 m、階数 r, k、t = 5r、n_j、長さ a）、および対数尺度での大きさの比較。
- 許容データの構造：構造体 `Data`
- スケール x・x₁・b：`logX` など
- 個数と階数（m・r・k・t・n_j・ϱ・s）
- 長さ a：`Data.a`、`roundUp`
- 対数尺度での大きさの比較：`HasLogBound`、`HasLogUpper`、`HasLogLower`
代表：`Data`、`Data.m`、`Data.HasLogBound`
基礎：C1, C2

## C4 重みとパラメータ（無限素点での重み・ヤング図形・行パラメータ）（14）
各無限素点での保型形式の重み。ヤング図形（高さ h の列の数 κ）、行列式指数、重みの間隔 h = 2h₂、ハリシュ＝チャンドラパラメータ。
- 各無限素点での重み：w_j(σ)、名目上の重み a/x, a/x₁、b₁, b₂
- 重みの間隔（gap）：h, h₂
- ヤング図形（高さ h の列の数）：`Data.κ`
- 行列式指数：`Data.lastEntry`
- 分岐での重みの変化：`keptColumns`、`columnsY`
- 行パラメータ：`rowParameter`、`paramW`
- ハリシュ＝チャンドラパラメータ：`AuxPair.paramV`（補助対との関係）
代表：`Data.κ`、`Data.w`、`Data.lastEntry`
基礎：C2, C3

## C5 ディリクレ L 関数と素数の誤差項（GRH の主張・R_M）（8）
最終定理の主張と、等差数列中の（K で分解しない）素数の重み付き和の誤差 R_M(x)。
- 定理の主張（RH・GRH）：`Statements` の 4 つの命題
- 素数和の誤差項 R_M：λ(ν) = Λ(ν)(1 − (ν/d))、L′/L の平均、`primeError`
代表：`DirichletLNonvanishingRightOfHalf`、`primeError`、`logDerivMean`
基礎：（Mathlib の L 関数）

## C6 高さの主項と誤差予算（h_main・余り・budget）（14）
主不等式の両辺に出る実数：主項 h_main = m k 𝖴、一方向のコスト 𝖴、素数和 Ask、余り rem、誤差予算 f a log³ b、合同の予算 B₀、ℓ での損失の単位。
- 主項と余り：`mainHeight`、`mainAsk`、`remainder`、`heightPerRow`
- 素数和 Ask：`primeSum`
- ジェットの大きさと方向のコスト：`jetSize`、`dirCost`
- 誤差予算：`budget`、`B₀`、`cutBound`
- ℓ での損失の単位：`crudeUnit`、`loss`、`lambdaLoss`、`rowBudget`（セルマー側の予算）
代表：`Data.mainHeight`、`Data.remainder`、`Data.budget`
基礎：C3, C4, C5（素数和）

## C7 素数 p ごとの整除性の勘定（ask・gain・loss・served・collision）（20）
テータ持ち上げの連鎖の値が各素数 p でどれだけ割り切れるべきか（要求 ask・利得 gain）と、許される損失（loss）の数値。
- 要求と損失（ask・gain・loss）：`localAsk`、`forcedPart`、`gain`、`loss`、`allowedLoss`
- 非分解素数・短い素数・served な素数
- 素数ごとの補助的な整数（𝔯・δ_p・j_p・o₀）
- 衝突（collision）
- ジェット指数と結合数：`jetExponent`、`couplingCount`、`liftLoss`
- 対の選び方（depth pairs）：`IsFrobPacking`、`depthLossInt`
代表：`Data.gain`、`Data.IsServed`、`Data.jetExponent`
基礎：C2, C3, C4

## C8 有限素点・レベル・イデール（g・N・π・選ばれた素点・合同部分群）（31）
証明で使う有限素点とレベル：二つの素数 g₀, g₁ とその上の「選ばれた」素点、レベルの素数 N = ππ̄、合同部分群（レベル）、選んだ有限イデール。
- 素数 g₀・g₁ と選ばれた素点：`piG`、`IsChosen`、`ChosenPlace`、`levelPlaces`、`badPlaces`
- レベル N と π：`Data.N`、`Data.π`、`piPlaces`、`logLevelTarget`
- 合同部分群（レベル）：`columnLevel`、`chosenLevel`、`levelY`、`lastResLevel`、モジュラス 𝔪
- 剰余体上の GL の積：`LevelPlaces.TwistGL`
- 選んだイデール：`centralGen`、`chosenIdele`、`ideleA`、`latticeScale`
代表：`Data.N`、`Data.IsChosen`、`Data.levelPlaces`
基礎：C1, C3

## C9 U(1) の保型指標とひねり（tame 指標・twist ϑ・pair）（28）
U(1)(𝔸) の指標（ヘッケ指標）と、その tame 部分（剰余体の指標の族）。ひねり ϑ、固定した指標 μ♭, χ, μ_j⁰、対 pair = (z, ν)。
- tame 指標とひねり ϑ：`TameChar`、`Twist`
- 剰余指標 ω：`Data.ω`、その位数 M_ω
- 固定した指標 μ♭・χ・μ_j⁰
- 持ち上げの指標とその tame 部分：`liftChar`、`liftTamePart`
- pair（整数 z と指標 ν）：`Data.Pair`、`IsRamified`、`IsRankOne`
- レベル上の指標：`lastLevelChar`
代表：`Data.TameChar`、`Data.Twist`、`Data.Pair`
基礎：C8

## C10 エルミート空間と基底の添字（X_j・Y_j・W_j・符号）（20）
証明に出る E 上のエルミート空間 X_j, Y_j, W_j と、その基底の添字集合・符号（signature）。
- エルミート空間 Y_j・W_j：`spaceY`、`spaceW`
- 基底の添字と対応：`X`、`Y`、`RowIndex`、`BlockIndex`、`shape`、`indexEquivY`
- 符号（signature）：`signsW`、`entrySign`、`posRank`
代表：`Data.spaceY`、`Data.RowIndex`、`Data.Y`
基礎：C3, C8

## C11 次数付けと格子基底（grading・旗・次数 0 の部分）（14）
エルミート空間を「次数 0 の部分＋紐（string）」に分ける次数付け（grading）と、旗に適合した格子基底。
- 空間 Y_k の次数付け：`gradingY`、`lastGrading`
- 次数 0 の部分：`GradeZeroPart`
- 旗に適合した格子基底：`flagOrder`、`IsAdaptedBasis`、`gradedLatticeBasis`、`HasNearLines`
代表：`GradeZeroPart`、`Data.gradingY`、`gradedLatticeBasis`
基礎：C10

## C12 ヴェイユ表現と有限データ（真空・平行移動・零項・名付け）（17）
ヴェイユ表現のシュワルツ空間 𝒮(V) の元（真空 vac とその平行移動）、有限部分、零項、関数から作用素への「名付け」。
- テータ関数とテータ核：`detKernel`
- 整な真空と標準データ：`intVacuum`、`vacuumScale`、`standardData`
- 平行移動和 τ_N：`translateSum`、`pairTranslates`
- 許容される平行移動：`admissibleTranslations`、`translations`
- 許容評価：`IsAdmissibleEval`
- 零項（定数項）：`zeroTermFin`
- 有限部分への射影・名付け・テータ核の p 進ゲージ
代表：`Parameters.intVacuum`、`translateSum`、`zeroTermFin`
基礎：C8, C10

## C13 テータ持ち上げとその連鎖（lifts）（17）
ユニタリ群の対の間のテータ持ち上げと、それを m 回つないだ連鎖 ι。
- 一般の持ち上げの連鎖：`chain`、`chain₂`、`IsJointlyInvariant`
- 行の側の持ち上げの連鎖（Y_j）：`liftY`、`liftChainY`、`Data.ι`
- 持ち上げのテータデータ：`datumY`、`upsilonY`、`thetaKernelY`
- 持ち上げの各段の形式空間・添字
- 補助対への持ち上げ：`auxLift`、`goodLift`（C24 との関係）
代表：`Data.ι`、`Data.liftY`、`chain`
基礎：C9, C10, C12

## C14 シーソー（seesaw）：連続する持ち上げの対と格子状の空間（29）
シーソー恒等式のための構成：連続する二つの持ち上げ Y → Y′ → Y″ の対（arrow pair）と、二つの格子（grid）に並べた空間・持ち上げ・降下。
- 連続する二つの持ち上げ（arrow pair）：`ArrowPair`、`middlePair`、`lastPair`、`stackedT`
- 格子状の空間（grid）：`gridSpace`、`Node`、`GridForm`
- 格子上の持ち上げと降下：`descentMove`、`liftMove`、`pointDescent`
- 格子上の指標・レベルと位数
代表：`ArrowPair`、`Data.gridSpace`、`Data.descentMove`
基礎：C11, C12, C13

## C15 周期とポアンカレ級数（展開・行列式周期）（3）
保型形式の周期：行列式テータの類和、ポアンカレ級数による射影、展開（unfolding）の各段の関数。
- 行列式周期（類和）：`detPeriod`
- ポアンカレ級数：`projectedPoincare`
- 展開（unfolding）：`unfoldStage`
基礎：C12, C13, C16, C17

## C16 列：定値ユニタリ群上の代数的保型形式（columns）（13）
定値な U(k)（X_0）上の重み (κ, 0) の代数的保型形式の空間と、その分岐則・中心の作用・分岐した列。
- 列の空間：`Data.Column`、`Data.Stage`
- 分岐則（GL_{n+1} から GL_n への制限）：`branching`、`restrictToY`、`branchExp`
- 中心の作用と分岐した列：`centralRep`、`ramifyingOp`、`ramifiedColumns`
- 列の整性・列の座標
代表：`Data.Column`、`Data.ramifiedColumns`、`Data.restrictToY`
基礎：C4, C8, C10

## C17 行：よい形式と有限群 𝖦 の冪等元・ラベル（rows）（15）
不定値な U(r)（Y_0）上の主レベル g の形式のうち、有限群 𝖦 = ∏ GL_r(𝔽_w) の冪等元 e₀ の像（よい形式）。冪等元は有限体上の多項式（ラベル）で決まる。
- 主レベルの形式：`principalForms`、`principalRep`
- よい冪等元 e₀ と 𝖦：`Data.G`、`e₀`、`goodForms`
- 行の空間と次元：`rows`、`rowDim`
- ラベル（有限体上の多項式）：`IsPrimitiveLabel`、`goodTuples`、`twistedLabel`
- ラベルの冪等元・ラベルの剛性（ヘッケ固有系との関係）
代表：`Data.rows`、`Data.e₀`、`Data.goodForms`
基礎：C8, C10

## C18 分裂素数 N での局所理論（GL_n・ミラボリック・ガウス和作用素）（26）
N で分裂するときの局所群 GL_n(∏_{w|N} E_w)、N を法とする還元、ミラボリック部分群、ガウス和作用素、行列上の有限データと持ち上げ則。
- 分裂レベルの条件：`IsSplitLevel`、`IsSplitSquarefree`
- 局所群の元と埋め込み：`embedGL`、`diagN`、`detCharAt`
- 剰余と還元：`reduction`、`residueOverN`
- ガウス和作用素とミラボリック：`fourierOp`、`mirabolic`、`psiN`
- 行列上の有限データ・局所表現・持ち上げ則（lift law）
代表：`IsSplitLevel`、`IsSplitLevel.fourierOp`、`IsSplitLevel.LiftLaw`
基礎：C8, C12

## C19 ヘッケ代数と固有系（5）
g を避けたヘッケ代数、ヘッケ作用素 T_{w,j}、固有部分、列上のスケールしたヘッケ作用素。
代表：`Data.heckeAlgebra`、`Data.eigenPart`、`Data.IsMarked.markOperator`
基礎：C8, C17

## C20 フロベニウスでひねったヘッケ作用素（twisted Hecke：文字・深さ・超過）（27）
ℤ/N で番号付けた「文字」ι_s（フロベニウスでつながる環の写像）による GL_k(W) の多項式への作用と、その単因子を評価するための深さ・超過。
- ひねりのデータ（twisting data）：`TwistingData` とその成分
- 文字の輪（letters）と行列：`letterMatrix`、`polyAction`、`letterRep`
- 深さ（depth）：`deepIndicator`、`depth`、`deepForms`
- 超過（excess）：`excessWeight`、`excessCond`、`excessCone`
- フロベニウス因子・大きさの条件
代表：`TwistingData`、`TwistingData.letterRep`、`TwistingData.deepForms`
基礎：C30（フィルトレーション・凸錐）

## C21 CM 楕円曲線とテータ関数のジェット（周期・Chowla–Selberg）（9）
CM 楕円曲線 ℂ/Ω₀𝓞_K、その周期（Chowla–Selberg）とテータ関数の Taylor 係数（ジェット）をとるスケール、テータ積の p 進整性。
- CM 楕円曲線：`cmCurve`、`Ω₀`
- 周期とスケール：`jetScale`、`periodFactor`、`bigOmega`
- テータ積・テータ級数の p 進整性
代表：`Parameters.cmCurve`、`Parameters.jetScale`、`Parameters.thetaProducts`
基礎：C1, C2

## C22 高さと整性（積公式・ℂ ≅ ℚ̄_l）（7）
複素数の族の高さ（ℂ ≅ ℚ̄_l で添字付けた族）と、ℓ 進整性・共役の大きさの制御。
- ℂ と ℚ̄_l の同型：`PrimePadicIso`、`complexEmbOf`
- 高さ：`HeightLe`
- 整性と大きさを制御した一次結合：`integralAway`、`IsAdmissibleCoeffs`、`IsAdmissibleComb`
- 短い形式：`IsShort`（代数的保型形式との関係）
代表：`HeightLe`、`PrimePadicIso`、`integralAway`
基礎：なし（一般）

## C23 部分加群の指数（index）（3）
部分加群の指数の行列式による定義と、行のテータ持ち上げが整になる指数の上界。
代表：`IndexDvd`、`HasType`、`Data.IndexLe`
基礎：C13, C17（`IndexLe` のみ）

## C24 補助対（auxiliary pair）上の形式（7）
テータ対応の対 (W, V)（W = W_j、V = I_{r+t}）と、その上の形式・群環の作用・中心の作用。
- 補助対上の形式と作用：`Data.auxPair`、`groupAlgAction`、`LValueData.centralRep`
- 補助対の有限データ・パラメータの適合・適切な補助対（apt）
代表：`Data.auxPair`、`AuxPair.FitsParams`、`IsApt`
基礎：C4, C8, C9, C10

## C25 合同の分母とひねりの族（test form・fit family）（4）
補助対の形式の Petersson 積の行列式の分母の評価と、それを満たすひねりの族。
代表：`DenominatorLe`、`Data.IsFitFamily`、`AuxPair.IsTestForm`
基礎：C22, C24, C9

## C26 ℓ 進ガロア表現（行・列・自己双対性・ジャンプ）（14）
E の絶対ガロア群の ℓ 進表現。共役自己双対、ジャンプ（ホッジ＝テイト重み）の型、ここでいう「行」「列」（ガロア表現としての）、ヘッケ指標の ℓ 進化身による正規化。
- 行と列のガロア表現：`IsColumn`、`IsRow`、`HasRow`、`IsLabelledColumn`
- 共役自己双対性・ジャンプ（ホッジ＝テイト重み）：`IsConjSelfDual`、`IsRowType`
- ヘッケ指標の ℓ 進化身と正規化：`chiOneInv`、`normalisedRep`、`invAvatar`
- ブロック（行＋紐）・絶対ガロア群・係数環と埋め込み・ヘッケ代数との関係（トレース）
代表：`IsRow`、`IsColumn`、`IsConjSelfDual`
基礎：C2, C9, C22

## C27 セルマー群とガロアコホモロジー（コサイクル・補助素数・反円分指標）（27）
連続コサイクルとセルマー条件、その長さの評価、補助素数（Taylor–Wiles 型）、反円分指標、偶類、相互法則、クリスタリン条件（Bloch–Kato）。
- セルマー群の長さ：`SelmerLengthLe`
- コサイクルの関係式：`obeyingCocycles`
- 補助素数（Taylor–Wiles 型）：`AuxPrimeData`、`IsAuxiliary`、`IsNewPlaces`
- 反円分指標：`IsAnticyclotomicAt`、`IsAuxTwist`
- 偶類（even classes）：`evenClasses`、`IsPrimeTriangle`
- 釣り合った表現と結び（ties）：`IsBalanced`、`IsPencil`、`tieRelations`
- クリスタリン条件（Bloch–Kato）：`ZfAt`、`crysRels`、`blockLoss`
- 相互法則・L 値の族
代表：`SelmerLengthLe`、`evenClasses`、`IsBalanced`
基礎：C26, C29

## C28 リベの方法（合同ブロック・フィッティングイデアル）（4）
合同なブロックと結ばれた補助素数によるリベの方法：トレースイデアル、リベの元、三角形のコスト。
代表：`IsRibetElement`、`IsTraceIdeal`、`HasTriangleCost`
基礎：C26, C27

## C29 p 進ホッジ理論（Kisin 格子・ジャンプ格子・カップ積）（52）
ℤ_p 上のガロア格子とその Kisin 格子（Breuil–Kisin 加群）、A_inf・W(C^♭) 係数への拡張、ジャンプ集合と指数系、クリスタリン・コサイクルのカップ積が余境界になる条件。
- ガロア格子：`matrixLattice`
- 対の片側と拡大格子：`PairingSide`、`extLattice`、`trivLattice`、`tateLattice`
- 指数系・指数を指定した Kisin 格子：`withExponents`、`locLetterPart`、`frobExponent`
- 深い元：`deepElements`、`HasDeepPoint`、`Reaches`
- ペアリングとカップ積：`Pairing.wittPairing`、`ScaledCupBounds`
- 余核を殺す元・ヴィット環 W(C^♭) 係数への拡張
- ジャンプ集合の窓：`IsInJumpWindow`、`twoWindows`
- 馴分岐の型（tame chart）：`TameChart`、`IsTameType`
代表：`Lift.KummerChart.PairingSide`、`Lift.KummerChart.JumpLattice.withExponents`、`Lift.Pairing.ScaledCupBounds`
基礎：C30（一般の加群）

## C30 一般の代数・線形代数・凸幾何（フィルトレーション・凸錐・群環）（15）
特定の場面のために書かれたが主張は一般の対象だけの定義。
- 多項式とフィルトレーション：`IsRealFiltration`、`adicFiltration`、`gaussFiltration`、`ClassMean.conjSubst`
- 凸錐（インターレース錐）：`pieriCone`、`slab`、`permStep`
- 線形代数（テンソル・行列）：`dyadSum`、`IsSpread`、`blockFlattenAlgEquiv`
- 群の指標・表現の一般的操作：`weightedSum`、`pointChar`、`twistAtPoint`、`reduceModPow`、`coverMultiplicity`
基礎：なし

## C31 添字と記法（自動生成の定義）（12）
Lean が自動生成した定義（`_auto` の構文、`match` の splitter）。数学的内容はない。
- 自動生成の構文：`_private.New.Data.Magnitudes.0._auto_*`
- 自動生成の補助関数：`*.match_1.splitter`

## 分類に迷ったもの・判断の規則
- **構造体の `ctorIdx` と成分（`Data.m`、`TwistingData.p` など）**：構造体そのものの概念に入れた。自動生成の `_auto`・`splitter` だけを C31 にした。
- **レベル（合同部分群）**：列・行・grid のどこで使うかによらず、主張が「〜の部分群でこう還元される元」なら C8 に入れた（`columnLevel`、`levelY`、`lastResLevel`）。ただし grid の節点ごとのレベル（`nodeLevel`、`levelIndex`）は grid の構成の一部なので C14 に入れ、C8 との関係と書いた。基準がそろっていない点。
- **重みと列の高さ**：`Data.κ`（高さ h の列の数）は「列」（C16）ではなくヤング図形として重み（C4）に入れた。GUIDE の column（保型形式）と、ヤング図形の列は別のもの。
- **ガロア表現としての row/column**：Selmer の `IsRow`・`IsColumn` はガロア表現の条件なので C26。保型形式としての rows/columns（C17・C16）とは分けた。
- **ジェットと誤差の勘定**：`jetSize`・`dirCost`（実数の式）は C6、素数ごとの整除性（`gain`、`jetExponent`）は C7、テータ関数のジェットそのもの（`thetaProducts`、`jetScale`）は C21 と分けた。`bigOmega`（L′/L(1,χ_K) と rd_E で決まる Ω）は周期のスケールとして C21 にしたが、C6 にも入りうる（推測）。
- **ℓ での損失の数（`crudeUnit`、`lambdaLoss`、`loss`、`rowBudget`）**：セルマー群の評価に使うが、主張は数だけなので予算（C6）に入れた（推測）。
- **ℓ 進化身（`chiOneInv`、`invAvatar`）**：指標（C9）とガロア表現（C26）のどちらにも入りうる。値がガロア群の指標なので C26 とし、C9 との関係と書いた。
- **ヘッケ代数とガロア表現（`BaseLevel.traceElem`）**：ガロア表現のトレースからヘッケ代数の元を作る定義。ヘッケ代数を基礎側とみて C26 に入れた（推測）。
- **規則 4 で一般の概念に入れたもの**：フィルトレーション、インターレース錐、`coverMultiplicity`、`weightedSum`、`pointChar`、`twistAtPoint`、`reduceModPow`、`ClassMean.conjSubst` は C30。`IndexDvd`・`HasType` は一般の加群の指数だが、証明の中で中心的なので独立の概念 C23 にした。`integralAway`・`IsAdmissibleCoeffs`・`IsAdmissibleComb` は一般の整性と大きさの条件として C22 にした。
- **ジャンプ集合の窓（`IsInJumpWindow`、`twoWindows`、`NoMultipleNear`）**：主張は整数の有限集合だけで規則 4 なら C30 になる。docstring が jump の用語で書かれているので C29 にした（推測）。
- **`translations`・`weightedTranslations`**：主張は有限アデールのベクトルの部分群で一般的。ヴェイユ表現の平行移動のための群として C12 にした（推測）。
- **シーソー（C14）とテータ持ち上げ（C13）**：一本の連鎖（`liftY`、`chain`）は C13、二つの持ち上げの対または grid 上の持ち上げ・降下は C14 とした。
