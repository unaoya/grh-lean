# 候補の分類のしかた

`study/notes/refactor-survey/` の報告（一巡目 5 本、二巡目 14 本）の候補を、内容の関連で組に分けるための決まり。書いたのは Claude。

候補一つにつき、**主題**（何についての話か）を一つと、**型**（どういう種類の問題か）を一つ以上付ける。組分けの第一の軸は主題である。

## 主題（T）

| 記号 | 主題 | 入るもの |
|---|---|---|
| T01 | データとパラメータ | `Parameters`、`Data` とその周りの構造体、尺度 x・x₁・b、本数と階数 m・r・k・t、塔の指数、体 E と素点、`HasLogBound`（大きさの比較の仕組み）、レベルの素数の選び方 |
| T02 | 重さ・パラメータ・ヤング図形 | `weight`、`liftWeight`、`targetParameter`、`paramX`・`paramW`・`gridParam` などの表し方、ヤング図形 c、行と列、長い行・短い行、`diagramWeight`、ハリッシュ＝チャンドラ・パラメータ、ホッジ・テイトの跳びの式 |
| T03 | 主な量と素数の和 | main、rem、dir、s_∞、s_fin、s_p、`gain`、`loss`、`errorUnit`、`denominatorBudget`、素数の和の理論、主不等式とその組み立て |
| T04 | 上界：大きさ | jet の評価 ①（jet の共役を含む）、核一本の大きさ、行の大きさの和、類数、鎖の大きさ、制限の大きさ |
| T05 | 上界：整除性 | jet の評価 ③、予測される整除性、衝突、例外的な素数と印、分解しない素数での付値、レベル N での付値、単因子定理、余長 |
| T06 | jet・真空・枠・尺度 | テータ関数の真空、整な真空、枠（tight frame、resolution）、短いベクトル、形式群、`vacuumScale`・`jetScale` などの尺度、体の分解と素点（Derivatives/Field） |
| T07 | ④ と試験形式 | jet の評価 ④（Sharpness）、12 個・6 個の写し、試験形式 `IsTestForm`、四つの塊 |
| T08 | 上の鎖・シーソー・ポアンカレ写像 | 上の鎖の作り方（`chain`、`compositeLift` など）、鎖のデータ `IsChainDatum`、シーソー恒等式と展開、ポアンカレ写像の定義（UpperBound 側）、制限 |
| T09 | 下の鎖・三角形・補助の形式 | 下の鎖 `lowerChain`、三角形と四角形の法則、二つの格子 Y と Ỹ、道と曲がり角、補助の形式、鎖のグラム行列式の分解 |
| T10 | 一本の持ち上げ | 降下のデータ `DescentPair`、補助の持ち上げ W_j → V_j、Rallis の級数、比較の作用素、貼り合わせ、偽の持ち上げ |
| T11 | 交換・L 値・ひねり | 交換の恒等式とその定数、`lValueProd`、L 値の比（`ratio`、`quotientRatio`、`turnRatio`）、組 `CriticalPair`、U(1) からの持ち上げとそのノルム、ひねり（`TameChar`・`Twist`・`MFoldTwist`）、指標 |
| T12 | p 進・整・高さ・格子 | 埋め込みと同型（`PadicPlace`・`PadicIso`・`PrimePadicIso`）、整な形式、高さ `HeightLe`、指数と余長（`IndexLe`、`ColengthDvd`）、ひねり付きの格子、共役 σ の型 |
| T13 | 良いひねり：分母と合同 | `IsRegularFamily` などの述語、分母を払う作用素、`clearingBound`、Ribet の方法、跡の関係、ヘッケの紐（Congruences/FirstOrder と出口） |
| T14 | セルマー群・ガロア表現・局所の損失 | セルマー群、ひねりの定理、補助の素点、主成分、ガロア表現、結晶的な損失、Lifting（位数の関数、切り口） |
| T15 | 定理 B：ベッセル関数 | 実素点のベッセル関数と系（Spanning/Bessel）、停留点と離散系列（Appendix） |
| T16 | 定理 B：ポアンカレ級数とモーメント | 抽象データ `Filling`、ポアンカレ級数、項の分類、モーメント、残りの項、主項、篩、少ない平行移動、重複度（Spanning の Unfolding・RemainingTerms・MainTerm・SecondMoment・Multiplicities） |
| T17 | 定理 B：素点の理論（Frames） | `Place`、`PlaceData`、`Gauge`、殻、階、密度、相関 |
| T18 | 全体にわたるもの | 特定の主題に属さないもの：説明文の書き方、ファイル名、置き場所、使われていない宣言、同じ段落のくり返し、技術的な回避策 |

迷ったら、その候補が指す宣言が、数学として何の話かで決める。フォルダの名前では決めない（たとえば、UpperBound/Objects にある下の鎖の定義は T09）。

## 型（F）

| 記号 | 型 |
|---|---|
| F1 | 具体的な数の直書き（誤差、指数、定数） |
| F2 | 定数や対象が名無しのまま `∃` で出る |
| F3 | 真偽値・符号・`Option`・`if` で場合を選ぶ |
| F4 | 構造体や述語に、証明用のデータ・決まる量・結論が入っている |
| F5 | 同じ対象が別の名前で何度も定義されている、ほぼ同じ補題が複数ある |
| F6 | 同じ語や名前が別の意味で使われている、名前が中身を表さない、記号の不統一 |
| F7 | 存在を「最小の添字」「choose」「`_spec` の束」に置き換えた跡、証明の都合で決まった定義 |
| F8 | 数の型の行き来 |
| F9 | そのほか（説明文と中身のずれ、置き場所、使われていない宣言、読みにくい構造） |
