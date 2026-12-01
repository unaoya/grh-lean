## grh-snapshot：データ D の成分：何のためにあるか

列の意味：「使う宣言」は、その成分を直接使う宣言の数（かっこ内は、主張にその成分が現れるもの）。「フォルダ」は、使う宣言の New のフォルダごとの数。「閉包に含む」は、その成分が、jet の評価 ①〜④ と定理 A(a)・A(b)・B・C のどの閉包に入るか。

### 尺度：x、x₁、b、a

大きさの順は (log b)^100 ≤ x、x^(10^6) ≤ x₁、x₁^(10^6) ≤ b。どれも自然数（natX など）と、その対数（logX など）の両方を持つ。対数の方が使う宣言が多いのは、尺度どうしの不等式を、対数の一次式の比較として機械的に処理する仕組み（HasLogBound、le_of_hasLogBound）を通すからである。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| x | `x`、`natX`、`logX` | Setting.AdmissibleData:178 | 素数の和の長さ。一番小さい尺度で、ほかの数の範囲を決める：m ∈ [√x, 2√x]、r ∈ [x^5, 3x^5]、a = x·b。主不等式の後では、算術級数の素数の和の誤差 R_{q₀}(x) の変数になる。証明の中の誤差の指数（x^34、x^99、x^200 など）は、どれも x の冪。 | 311（88） | LowerBound 52、NumberTheory 51、UpperBound 39、PoincareMap 39、Setting 35 | ④ A(a) A(b) B C |
| x₁ | `x₁`、`natX₁`、`logX₁` | Setting.AdmissibleData:181 | 二つ目の切れ目。(1) b-place 以外の素点の重さが a/x₁。(2) 素数の和 s_fin に効くのは ν ≤ x₁ だけで、上界の例外的な素数も p < x₁。(3) 良いひねりの族で、分岐した組の L 値の比の高さの上界が x₁。(4) rem の式に R(x₁) が現れる。 | 293（59） | LowerBound 55、NumberTheory 47、UpperBound 43、GoodTwists 34、PoincareMap 30 | ④ A(a) A(b) B C |
| b | `b`、`natB`、`logB` | Setting.AdmissibleData:184 | b-place の重さ。一番大きい尺度で、誤差の単位 f·a·(log b)^k を決める。レベルの素数 p₀、p₁ は b^10〜b^11。自然数 natB の使い手が Determinant に多いのは、補助の保型形式のモジュラスが ϖ^b だから（格子の経路）。 | 396（184） | LowerBound 109、NumberTheory 53、Setting 43、PoincareMap 43、UpperBound 42 | ② ④ A(a) A(b) B C |
| a = x·b | `a` | Setting.AdmissibleData:221 | 長い行の長さ（a-place の一行目）で、素数の和の範囲 1 ≤ ν ≤ a。使う宣言の半分以上が上界（UpperBound）にある。下界には長い行が無いので、下界の側では誤差の単位 f·a·(log b)^k の中にだけ現れる。 | 136（65） | UpperBound 58、NumberTheory 27、PoincareMap 13、YoungDiagram 12、Setting 9 | ④ A(a) A(b) B C |
| 尺度の条件 | `constantBound_le`、`mul_log_logB_le_logX`、`logX_le_logX₁`、`logX₁_le_logB`、`log_logX₁_le_log_logB`、`dvd_natB` | Setting.AdmissibleData:105 | 尺度の間の不等式と、b が q₁·x₁ の倍数であること。直接使う宣言はそれぞれ数個で、どれもフォルダ Reduction/Data の中。そこで HasLogBound の形に直してから、全体で使う。b が q₁·x₁ の倍数なのは、重さ a/x₁ を q₁ の倍数の自然数にするため。 | 4（0） | Setting 4 | ④ A(a) A(b) B C |

- 尺度の条件 を直接使う宣言（4）：`scale_inequalities`（Setting.Magnitudes）、`q₁_mul_natX₁_dvd_a`（Setting.Magnitudes）、`q₁_dvd_weight`（Setting.Magnitudes）、`q₂_le`（Setting.ScaleAndTowerBounds）

### 本数と階数：m、r、k、t、n_j

鎖の形を決める自然数。r は「回数」ではなく階数（エルミート空間の次元）である。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| m | `m` | Setting.AdmissibleData:115 | 鎖の中のテータ持ち上げの本数。X_0 → … → X_m、Y_0 → … → Y_m の長さ。主不等式 m·rem ≤ … の m で、大きいほど強い。m ∈ [√x, 2√x] で、2 の冪（2^s = m^22 が体 E を決める）。使う宣言は UpperBound・Determinant・OneLift にほぼ同じ数ずつあり、鎖を扱う所のどこにでも現れる。 | 836（552） | LowerBound 458、UpperBound 103、ThetaLift 69、YoungDiagram 51、GoodTwists 46 | ④ A(a) A(b) B C |
| r | `r` | Setting.AdmissibleData:117 | 目標の階数。目標の保型形式が載る空間 Y_0 と、一本ずつの持ち上げの空間 W_j の階数。r ∈ [x^5, 3x^5] で、3 の冪（奇数であることを使う）。 | 349（117） | LowerBound 151、GoodTwists 55、YoungDiagram 50、PoincareMap 33、ThetaLift 19 | ② ④ A(a) A(b) B C |
| k = r + 1 − m | `k` | Setting.AdmissibleData:206 | 源の階数（X_0 の階数 n_0）。main = m·k·dir の k で、短い行が各素点に k 本あることから来る。主な組が k/2 個であることにも現れる。 | 314（121） | LowerBound 76、YoungDiagram 66、PoincareMap 47、UpperBound 41、GoodTwists 25 | ④ A(a) A(b) B C |
| t = 5r | `t` | Setting.AdmissibleData:209 | 隣り合う空間の階数の差が t + 1（n_{j+1} − n_j）。一本の持ち上げ W_j → V_j の行き先の階数は r + t。組 (ν, z) の z の上限。b-place の疎さの条件の範囲 k·t にも入る。 | 787（475） | LowerBound 324、UpperBound 144、ThetaLift 99、YoungDiagram 81、GoodTwists 79 | ② ④ A(a) A(b) B C |
| n_j = k + j(t+1) | `n` | Setting.AdmissibleData:231 | 上の鎖の空間 X_j の階数。使う宣言の七割が上界（UpperBound）。 | 542（344） | UpperBound 214、LowerBound 86、ThetaLift 71、AutomorphicForm 54、YoungDiagram 49 | A(a) A(b) B C |
| k + j − 1 | `posRank` | Setting.AdmissibleData:241 | W_j の符号（正の個数）。一本の持ち上げと比較作用素（OneLift）でだけ使う。 | 71（33） | LowerBound 54、ThetaLift 7、YoungDiagram 7、PoincareMap 2、AutomorphicForm 1 | A(a) A(b) B C |
| Δ = 2r^8 | `gap`、`halfGap`、`reducedHalfGap`、`liftWeight`、`shiftedWeight` | Setting.AdmissibleData:215 | 持ち上げの指標の重さ w_j(τ) = w(τ) + (j + 1/2)Δ を、j ごとに離すための間隔。図形の列の高さの違いを分けて、持ち上げが消えないようにする（解釈）。reducedHalfGap は比較作用素（OneLift/ComparisonOperator）でだけ使う。 | 359（175） | LowerBound 135、YoungDiagram 79、GoodTwists 43、UpperBound 31、NumberTheory 23 | A(a) A(b) B C |
| m、r の条件 | `m_mem`、`r_mem`、`binaryPowerIndex_spec`、`ternaryPowerIndex_spec`、`towerExp_le` | Setting.AdmissibleData:121 | m、r の範囲と、2 の冪・3 の冪であること。m が 2 の冪であることは、体 E の決め方のほか、上界の整除性（例外的な素数でのフロベニウスの位数が m で割れる）で使う。r が 3 の冪であることは、r が奇数で t が奇数であることに使う。 | 14（0） | Setting 10、UpperBound 2、GoodTwists 1、OneSidedBound 1 | ④ A(a) A(b) B C |

### 体と無限素点：E、Φ、f、q₁

E と Φ は、ほとんどすべての対象の型に入っているので、使う宣言の数は「どこにでもある」ことを表すだけである。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| s | `towerExp` | Setting.AdmissibleData:119 | 2^s = m^22 となる指数。体 E = P.E s を選ぶ。体が m とともに大きくなる（無限素点の数 f が増える）。 | 2156（1785） | LowerBound 668、GoodTwists 371、UpperBound 363、ThetaLift 182、NumberTheory 165 | ② ④ A(a) A(b) B C |
| E = K(ζ_{q₁}) | `E` | Setting.AdmissibleData:187 | 虚二次体 K の上の円分拡大（CM 体）。エルミート空間、ユニタリ群、保型形式、テータ核は、すべて E の上で定義される。使う宣言 約 2,000 のうち、八割は主張に E が現れる。 | 2042（1709） | LowerBound 668、GoodTwists 370、UpperBound 352、ThetaLift 181、AutomorphicForm 143 | ② ④ A(a) A(b) B C |
| Φ | `Φ` | Setting.AdmissibleData:190 | E の無限素点の集合。Gal(E/K) ≅ (ℤ/q₁)^× と同一視され、群になる。重さ・ヤング図形・jet の微分の階数は、どれも Φ の元ごとに与える。素点を整数の類で動かす操作（相手の素点 −ντ）ができるのは、Φ が群だからである。 | 869（675） | UpperBound 225、LowerBound 223、YoungDiagram 89、NumberTheory 71、JetEstimates 69 | ② ④ A(a) A(b) B C |
| f = #Φ | `f` | Setting.AdmissibleData:197 | 無限素点の数。誤差の単位 f·a·(log b)^k と、主不等式の右辺に現れる。 | 210（108） | UpperBound 54、LowerBound 49、PoincareMap 25、GoodTwists 21、NumberTheory 20 | ② ④ A(a) A(b) B C |
| q₁ | `q₁` | Setting.AdmissibleData:193 | ζ の位数。q₁ = q₀·(3·l₀·m^22)。使う宣言は Derivatives（テータ関数の体、指標の存在）と Congruences（円分指標）に集まる。 | 39（11） | GoodTwists 11、ThetaFunction 7、Setting 5、LowerBound 5、JetEstimates 5 | ④ A(a) A(b) B C |
| rd_E | `rootDisc` | Setting.AdmissibleData:203 | E の根判別式。s_∞ の中の周期 Ω、レベル N の下端 N₋、定理 B の側の質量の計算（Spanning/Unfolding）に現れる。 | 13（7） | PoincareMap 6、NumberTheory 5、UpperBound 2 | A(a) A(b) B C |
| −ν ↦ 素点 | `placeOfInt` | Setting.AdmissibleData:227 | 整数の類を素点に直す写像。素数の和の「相手の素点」−ντ を作る。使うのは、素数の和の式（Reduction/PrimeSums）、③ の側の勘定（UpperBound/Divisibility）、④（Derivatives/Sharpness）。 | 59（28） | UpperBound 36、NumberTheory 13、JetEstimates 10 | ④ A(a) A(b) C |

### a-place、b-place と、重さ

無限素点を、q₀ を法とする類で分ける。重さが素点によって違うことが、主項 main と誤差項 rem を分ける仕組みである。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| w(τ) | `weight`、`offWeight` | Setting.AdmissibleData:143 | 素点の重さ。b-place で b、それ以外で a/x₁。短い行の長さで、main の中の s_∞(w(τ))、s_fin(w(τ), τ) の引数。素数の和では、相手の素点の重さ w(−ντ) を引くので、相手が b-place かどうかで項の大きさが変わる。 | 145（59） | NumberTheory 39、UpperBound 25、JetEstimates 23、LowerBound 22、YoungDiagram 16 | ④ A(a) A(b) B C |
| Φ_a | `aPlaces` | Setting.AdmissibleData:251 | 類が 1 mod q₀ の素点。長い行（長さ a）を置く素点で、rem の和の範囲。使う宣言の八割が上界（UpperBound）。② と ④ の閉包には入らない：下界の jet の評価は a-place を知らない。 | 86（37） | UpperBound 57、NumberTheory 13、YoungDiagram 12、PoincareMap 3、OneSidedBound 1 | A(a) A(b) B C |
| Φ_b | `bPlaces` | Setting.AdmissibleData:133 | 重さが b の素点の集合（データとして選ぶ）。使い手は四か所：(1) rem の式（a-place τ の相手 −ντ が b-place になるのは ν ≡ −1 mod q₀ のときで、ここから算術級数の素数の和 R_{q₀} が出る）、(2) ④（Derivatives/Sharpness：近い組 IsNearPair）、(3) 良いひねりの存在（Congruences/LocalLoss）、(4) 上界の整除性の勘定。 | 44（26） | JetEstimates 12、NumberTheory 12、Setting 8、GoodTwists 8、UpperBound 3 | ④ A(a) A(b) B C |
| Φ_b の類は −1 | `placeClass_of_mem_bPlaces` | Setting.AdmissibleData:135 | b-place は類が −1 mod q₀。a-place（類 1）の相手 −ντ が b-place になる ν を、ν ≡ −1·(−1)… の合同条件で言えるようにする。使う宣言は 5 個（rem の式、④、良いひねり、上界の勘定）。 | 5（0） | UpperBound 2、GoodTwists 1、JetEstimates 1、NumberTheory 1 | ④ A(b) C |
| Φ_b は疎 | `sparse` | Setting.AdmissibleData:141 | b-place の間に、小さい素数の冪による関係が二つ同時には無い、という条件。直接使う宣言は二つだけ：④ の「相手が二つとも b-place にはならない」（notMem_bPlaces_of_two_partners）と、良いひねりの存在の側（notMem_bPlaces_of_short_arc）。 | 2（0） | JetEstimates 1、GoodTwists 1 | ④ C |
| Φ_b は十分多い | `towerDeg_le_card_bPlaces_mul` | Setting.AdmissibleData:139 | #Φ_b·log b ≥ #Φ_a。直接使う宣言は二つ：dir の下からの評価（main が大きいこと）と、主不等式の後の片側評価（rem の式から R_{q₀}(x) を取り出すとき、係数 #Φ_b で割る）。 | 2（0） | OneSidedBound 1、NumberTheory 1 | — |

- Φ_b の類は −1 を直接使う宣言（5）：`Selmer.cmSign_eq_of_mem_bPlaces`（GoodTwists.LocalLoss）、`IsNearPair.ne_d`（JetEstimates.Sharpness）、`mem_aPlaces_iff_of_mul_mem_bPlaces`（NumberTheory.Size）、`min_longRow_add_lowColumns_add_min_lowBoxes_le`（UpperBound.Divisibility）、`IsMarked.notMem_bPlaces`（UpperBound.Divisibility）
- Φ_b は疎 を直接使う宣言（2）：`Selmer.notMem_bPlaces_of_short_arc`（GoodTwists.LocalLoss）、`notMem_bPlaces_of_two_partners`（JetEstimates.Sharpness）
- Φ_b は十分多い を直接使う宣言（2）：`directionAmount_mem_Icc`（NumberTheory.Size）、`primeRemainder_le`（OneSidedBound）

### レベル：p₀、p₁、M、π_M と、N、π_N

素数が三つある。p₀、p₁ は主レベル（どの保型形式にも付く）、N は上の鎖のためのレベルである。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| M = p₀·p₁ | `M`、`levelPrime`、`piMBar` | Setting.AdmissibleData:248 | 主レベル。p₀、p₁ は b^10〜b^11 の素数、π_M は K の整数でノルムが M。役割は四つ：(1) 保型形式のレベル（選んだ素点＝π_M を割る素点。有限群 ∏ GL_r(𝔽_w)）、(2) 組と持ち上げの指標の分岐の部分 χ_M、(3) jet の変数の尺度 π̄_M·jetScale、(4) s_∞ の中の log(M/Ω)。使う宣言は Congruences・UpperBound・OneLift・Derivatives に広がる。 | 320（128） | LowerBound 61、GoodTwists 55、NumberTheory 49、JetEstimates 46、UpperBound 37 | ② ④ A(a) A(b) B C |
| N | `N`、`piN`、`log_N_mem` | Setting.AdmissibleData:161 | 上の鎖のためのレベル（素数）。π_N は E の整数でノルムが N。使う宣言の七割が上界（UpperBound）。役割：上の鎖を Y_m に制限するときの節約 #Φ_a·a·log N が、長い行の超過 m·(s_∞(a) − s_main) を打ち消す。N の大きさ（log N が log N₋ から √(log b) 以内）は、このために選んである。整除性の側では、N での失う分が 2mfb。π_N は ② と ④ の閉包に入らない。 | 304（195） | UpperBound 139、AutomorphicForm 41、NumberTheory 38、PoincareMap 34、ThetaLift 29 | ② A(a) A(b) B C |
| p₀、p₁、N ≡ 1 mod q₂² | `levelPrime_modEq_one_q₂_sq`、`N_modEq_one_q₂_sq`、`levelPrime_mem`、`levelPrime_injective` | Setting.AdmissibleData:151 | レベルの素数の合同条件と大きさ。直接使う宣言はそれぞれ 1〜3 個で、Reduction/Data の中で、E で完全分解すること・剰余体の指標があることなどに直してから使う。 | 11（0） | Setting 4、GoodTwists 3、NumberTheory 3、PoincareMap 1 | ② ④ A(a) A(b) B C |

### パラメータ P：q₀、d、K

データ D より前に決める、x によらない数。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| q₀ | `Parameters.q₀` | Setting.FieldsAndPlaces:69 | 法。18480 の倍数。算術級数の法で、a-place・b-place を分ける類の法。主不等式の後の R_{q₀} の q₀。 | 383（42） | NumberTheory 80、Setting 54、LowerBound 53、GoodTwists 42、ThetaFunction 36 | ① ② ③ ④ A(a) A(b) B C |
| d | `Parameters.d` | Setting.FieldsAndPlaces:71 | 素数で、d ≡ q₀/2 − 1 mod q₀。虚二次体 K = ℚ(√−d) を決める。使う宣言は Derivatives（テータ関数と CM）に一番多い。 | 551（185） | NumberTheory 114、ThetaFunction 80、JetEstimates 72、UpperBound 66、LowerBound 59 | ① ② ③ ④ A(a) A(b) B C |
| K | `Parameters.K` | Setting.FieldsAndPlaces:173 | 虚二次体。テータ関数の CM、χ_K、Λ_K の「分解しない素数」を決める。 | 292（167） | NumberTheory 86、JetEstimates 66、ThetaFunction 57、Setting 26、UpperBound 21 | ① ② ③ ④ A(a) A(b) B C |
| q₂ = (q₀d)^(s+6) | `Parameters.q₂` | Setting.FieldsAndPlaces:176 | レベルの素数の合同条件の法。 | 47（23） | NumberTheory 23、Setting 9、GoodTwists 6、PoincareMap 5、YoungDiagram 3 | ② ④ A(a) A(b) B C |
| c_P | `Parameters.constantBound` | Setting.AdmissibleData:50 | q₀ と d だけで決まる定数をまとめた上界。log log b ≥ 10^12·c_P の条件で、どの定数も尺度に吸収される。 | 249（13） | LowerBound 48、NumberTheory 39、GoodTwists 31、PoincareMap 30、UpperBound 29 | ① ② ④ A(a) A(b) B C |
| Ω | `Parameters.bigOmega` | Setting.FieldsAndPlaces:205 | 周期。exp(γ − Re L′/L(1, χ_K))·2π/rd_E。s_∞ の中と、jet の評価 ① の指数に現れる。 | 29（16） | JetEstimates 14、NumberTheory 5、UpperBound 4、LowerBound 2、ThetaFunction 2 | ① ② A(a) C |

### 成分は、何を通して主張に入るか

成分が主張（型）に現れる宣言について、同じ主張に、決めた対象（かっこ内の定義のどれか）も現れるものを数えた。一つの宣言が、いくつもの区分に入ることがある。かっこ内は割合（%）。

| 成分 | 主張に現れる宣言 | 一緒に現れるもの | 数 |
|---|---:|---:|---:|
| m | 552 | 持ち上げの番号 1 ≤ j ≤ m（LiftIndex） | 139（25） |
| m | 552 | m 重のひねり（MFoldTwist） | 139（25） |
| m | 552 | 鎖の空間の添字（Y、X、GridIndex、PadIndex） | 319（58） |
| m | 552 | 尺度の量（a、b、f、logB、k など。不等式の中の m） | 111（20） |
| m | 552 | どれとも一緒でない | 71（13） |
| r | 117 | 階数 r の空間の基底の添字（RowIndex） | 52（44） |
| r | 117 | W_j と一本の持ち上げ（signsW、spaceW、descentPair、paramW） | 36（31） |
| r | 117 | 尺度の量（不等式の中の r） | 21（18） |
| r | 117 | どれとも一緒でない | 48（41） |
| k = r + 1 − m | 121 | 図形（columnCount、shape）と X_j の階数（n、X） | 38（31） |
| k = r + 1 − m | 121 | W_j の符号（posRank、signsW） | 0（0） |
| k = r + 1 − m | 121 | 尺度の量（不等式の中の k） | 61（50） |
| k = r + 1 − m | 121 | どれとも一緒でない | 44（36） |
| t = 5r | 475 | Y_j の添字のブロック（Y、BlockIndex、GridIndex、spaceY） | 244（51） |
| t = 5r | 475 | X_j の階数（n、X、InitIndex） | 127（27） |
| t = 5r | 475 | 尺度の量（不等式の中の t） | 40（8） |
| t = 5r | 475 | どれとも一緒でない | 180（38） |
| E = K(ζ_{q₁}) | 1709 | ユニタリ群・エルミート空間・保型形式（Gf、Space、Form、stdSpace、Kernel、WeylIndex） | 737（43） |
| E = K(ζ_{q₁}) | 1709 | 有限素点・剰余体・指標（FinPlace、ResField、AutChar、TameChar、Twist） | 1130（66） |
| E = K(ζ_{q₁}) | 1709 | 無限素点（Φ） | 409（24） |
| E = K(ζ_{q₁}) | 1709 | どれとも一緒でない | 233（14） |

### 成分 × 概念：成分を使う宣言は、どの概念の宣言か

成分を直接使う宣言のうち、各概念に属するものの数。概念に属する宣言とは、その概念のフォルダの宣言と、芯の宣言を直接使う宣言である（一つの宣言が、いくつもの概念に属することがある）。「どれでもない」は、どの概念にも属さない宣言の数。かっこ内は、使う宣言全体に対する割合（%）。

| 成分 | 使う宣言 | テータ持ち上げ | テータ関数（ヴェイユ表現の側） | jet | ヤング図形（一般の図形） | ヤング図形（Alpöge の証明の図形 c） | CM（虚数乗法） | 格子と高さ | 代数的保型形式 | L 値と内積公式 | ベッセル周期と、周期の移り方 | 離散系列 | 張る理論（定理 B の側） | ガロア表現と数論幾何 | どれでもない |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| x | 311 | 3（1） | 5（2） | 2（1） | 51（16） | 49（16） | 2（1） | 6（2） | 25（8） | 4（1） | 1（0） |  | 5（2） |  | 232（75） |
| x₁ | 293 | 2（1） | 3（1） | 4（1） | 40（14） | 35（12） | 1（0） | 12（4） | 20（7） | 4（1） |  |  | 5（2） |  | 223（76） |
| b | 396 | 4（1） | 4（1） | 2（1） | 50（13） | 40（10） | 3（1） | 7（2） | 27（7） | 4（1） | 1（0） |  | 7（2） |  | 316（80） |
| a = x·b | 136 |  | 1（1） | 1（1） | 27（20） | 50（37） |  | 7（5） | 9（7） | 1（1） |  |  |  |  | 79（58） |
| m | 836 | 17（2） | 10（1） | 2（0） | 174（21） | 89（11） | 1（0） | 10（1） | 91（11） | 4（0） | 7（1） |  | 2（0） |  | 619（74） |
| r | 349 |  | 1（0） | 1（0） | 46（13） | 15（4） |  | 2（1） | 16（5） | 1（0） |  |  | 3（1） |  | 290（83） |
| k = r + 1 − m | 314 | 1（0） | 4（1） | 1（0） | 28（9） | 50（16） | 5（2） | 7（2） | 8（3） | 2（1） |  |  | 1（0） |  | 241（77） |
| t = 5r | 787 | 15（2） | 20（3） | 1（0） | 168（21） | 104（13） |  | 9（1） | 79（10） | 3（0） | 13（2） |  |  |  | 572（73） |
| n_j = k + j(t+1) | 542 | 32（6） | 17（3） | 3（1） | 210（39） | 241（44） |  |  | 99（18） | 3（1） | 14（3） |  | 7（1） |  | 266（49） |
| k + j − 1 | 71 |  |  |  | 10（14） |  |  |  |  |  |  |  |  |  | 61（86） |
| Δ = 2r^8 | 359 | 3（1） | 6（2） | 3（1） | 41（11） | 45（13） |  |  | 13（4） |  |  |  | 2（1） |  | 281（78） |
| s | 2156 | 42（2） | 37（2） | 11（1） | 369（17） | 235（11） | 10（0） | 8（0） | 164（8） | 23（1） | 14（1） |  | 9（0） |  | 1669（77） |
| E = K(ζ_{q₁}) | 2042 | 42（2） | 37（2） | 11（1） | 369（18） | 235（12） | 10（0） | 8（0） | 164（8） | 23（1） | 14（1） |  | 9（0） |  | 1555（76） |
| Φ | 869 | 32（4） | 17（2） | 6（1） | 253（29） | 235（27） | 9（1） | 2（0） | 112（13） | 7（1） | 14（2） |  | 7（1） |  | 540（62） |
| f = #Φ | 210 | 7（3） | 7（3） | 1（0） | 41（20） | 39（19） | 3（1） | 7（3） | 20（10） | 4（2） | 1（0） |  | 1（0） |  | 145（69） |
| q₁ | 39 |  | 2（5） |  | 2（5） | 1（3） | 1（3） |  |  |  |  |  |  |  | 35（90） |
| −ν ↦ 素点 | 59 |  |  |  | 2（3） | 2（3） | 1（2） |  | 1（2） |  |  |  |  |  | 56（95） |
| w(τ) | 145 |  | 3（2） |  | 3（2） | 12（8） | 3（2） | 2（1） |  | 2（1） |  |  |  |  | 123（85） |
| Φ_a | 86 |  |  |  | 15（17） | 36（42） |  |  | 5（6） |  |  |  |  |  | 50（58） |
| Φ_b | 44 |  |  |  |  |  |  |  |  |  |  |  |  |  | 44（100） |
| M = p₀·p₁ | 320 | 8（2） | 15（5） | 8（2） | 42（13） | 18（6） | 9（3） | 2（1） | 28（9） | 10（3） | 2（1） |  |  |  | 246（77） |
| N | 304 | 17（6） | 12（4） | 1（0） | 90（30） | 90（30） |  |  | 51（17） | 1（0） | 8（3） |  | 1（0） |  | 200（66） |
| q₀ | 383 | 2（1） | 11（3） | 4（1） | 35（9） | 31（8） | 8（2） | 5（1） | 18（5） | 4（1） |  |  | 5（1） |  | 317（83） |
| d | 551 | 6（1） | 29（5） | 27（5） | 52（9） | 40（7） | 61（11） | 5（1） | 22（4） | 4（1） |  |  | 5（1） |  | 409（74） |
| K | 292 | 10（3） | 43（15） | 30（10） | 22（8） | 10（3） | 25（9） | 2（1） | 13（4） | 12（4） |  |  |  |  | 203（70） |
| q₂ = (q₀d)^(s+6) | 47 |  |  |  |  |  |  |  |  |  |  |  |  |  | 47（100） |
| c_P | 249 | 2（1） | 6（2） | 5（2） | 36（14） | 32（13） | 1（0） | 5（2） | 18（7） | 4（2） |  |  | 5（2） |  | 187（75） |

