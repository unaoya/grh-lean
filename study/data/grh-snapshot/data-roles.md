## grh-snapshot：データ D の成分：何のためにあるか

列の意味：「使う宣言」は、その成分を直接使う宣言の数（かっこ内は、主張にその成分が現れるもの）。「フォルダ」は、使う宣言の New のフォルダごとの数。「閉包に含む」は、その成分が、jet の評価 ①〜④ と定理 A(a)・A(b)・B・C のどの閉包に入るか。

### 尺度：x、x₁、b、a

大きさの順は (log b)^100 ≤ x、x^(10^6) ≤ x₁、x₁^(10^6) ≤ b。どれも自然数（natX など）と、その対数（logX など）の両方を持つ。対数の方が使う宣言が多いのは、尺度どうしの不等式を、対数の一次式の比較として機械的に処理する仕組み（HasLogBound、le_of_hasLogBound）を通すからである。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| x | `x`、`natX`、`logX` | Setting.AdmissibleData:178 | 素数の和の長さ。一番小さい尺度で、ほかの数の範囲を決める：m ∈ [√x, 2√x]、r ∈ [x^5, 3x^5]、a = x·b。主不等式の後では、算術級数の素数の和の誤差 R_{q₀}(x) の変数になる。証明の中の誤差の指数（x^34、x^99、x^200 など）は、どれも x の冪。 | 298（106） | LowerBound 64、NumberTheory 64、BesselPoincare 39、Setting 35、ThetaLift 27 | ④ A(a) A(b) C |
| x₁ | `x₁`、`natX₁`、`logX₁` | Setting.AdmissibleData:181 | 二つ目の切れ目。(1) b-place 以外の素点の重さが a/x₁。(2) 素数の和 s_fin に効くのは ν ≤ x₁ だけで、上界の例外的な素数も p < x₁。(3) 良いひねりの族で、分岐した組の L 値の比の高さの上界が x₁。(4) rem の式に R(x₁) が現れる。 | 280（59） | NumberTheory 74、LowerBound 68、BesselPoincare 31、Setting 23、UpperBound 19 | ④ A(a) A(b) C |
| b | `b`、`natB`、`logB` | Setting.AdmissibleData:184 | b-place の重さ。一番大きい尺度で、誤差の単位 f·a·(log b)^k を決める。レベルの素数 p₀、p₁ は b^10〜b^11。自然数 natB の使い手が Determinant に多いのは、補助の保型形式のモジュラスが ϖ^b だから（格子の経路）。 | 373（167） | LowerBound 126、NumberTheory 78、BesselPoincare 41、Setting 39、YoungDiagram 18 | ② ④ A(a) A(b) C |
| a = x·b | `a` | Setting.AdmissibleData:221 | 長い行の長さ（a-place の一行目）で、素数の和の範囲 1 ≤ ν ≤ a。使う宣言の半分以上が上界（UpperBound）にある。下界には長い行が無いので、下界の側では誤差の単位 f·a·(log b)^k の中にだけ現れる。 | 142（62） | NumberTheory 54、YoungDiagram 22、UpperBound 20、BesselPoincare 13、AutomorphicForm 12 | ④ A(a) A(b) C |
| 尺度の条件 | `constantBound_le`、`mul_log_logB_le_logX`、`logX_le_logX₁`、`logX₁_le_logB`、`log_logX₁_le_log_logB`、`dvd_natB` | Setting.AdmissibleData:105 | 尺度の間の不等式と、b が q₁·x₁ の倍数であること。直接使う宣言はそれぞれ数個で、どれもフォルダ Reduction/Data の中。そこで HasLogBound の形に直してから、全体で使う。b が q₁·x₁ の倍数なのは、重さ a/x₁ を q₁ の倍数の自然数にするため。 | 5（0） | Setting 5 | ④ A(a) A(b) C |

- 尺度の条件 を直接使う宣言（5）：`scale_inequalities`（Setting.Magnitudes）、`_private.New.Setting.Magnitudes.0.New.Data.logX_ge_constantBound`（Setting.Magnitudes）、`q₁_mul_natX₁_dvd_a`（Setting.Magnitudes）、`q₁_dvd_weight`（Setting.Magnitudes）、`q₂_le`（Setting.ScaleAndTowerBounds）

### 本数と階数：m、r、k、t、n_j

鎖の形を決める自然数。r は「回数」ではなく階数（エルミート空間の次元）である。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| m | `m` | Setting.AdmissibleData:115 | 鎖の中のテータ持ち上げの本数。X_0 → … → X_m、Y_0 → … → Y_m の長さ。主不等式 m·rem ≤ … の m で、大きいほど強い。m ∈ [√x, 2√x] で、2 の冪（2^s = m^22 が体 E を決める）。使う宣言は UpperBound・Determinant・OneLift にほぼ同じ数ずつあり、鎖を扱う所のどこにでも現れる。 | 878（576） | LowerBound 516、ThetaLift 96、NumberTheory 61、UpperBound 59、YoungDiagram 58 | ④ A(a) A(b) C |
| r | `r` | Setting.AdmissibleData:117 | 目標の階数。目標の保型形式が載る空間 Y_0 と、一本ずつの持ち上げの空間 W_j の階数。r ∈ [x^5, 3x^5] で、3 の冪（奇数であることを使う）。 | 355（127） | LowerBound 195、YoungDiagram 61、BesselPoincare 34、Setting 22、ThetaLift 19 | ② ④ A(a) A(b) C |
| k = r + 1 − m | `k` | Setting.AdmissibleData:206 | 源の階数（X_0 の階数 n_0）。main = m·k·dir の k で、短い行が各素点に k 本あることから来る。主な組が k/2 個であることにも現れる。 | 330（113） | LowerBound 111、YoungDiagram 77、BesselPoincare 46、NumberTheory 22、AutomorphicForm 20 | ④ A(a) A(b) C |
| t = 5r | `t` | Setting.AdmissibleData:209 | 隣り合う空間の階数の差が t + 1（n_{j+1} − n_j）。一本の持ち上げ W_j → V_j の行き先の階数は r + t。組 (ν, z) の z の上限。b-place の疎さの条件の範囲 k·t にも入る。 | 793（478） | LowerBound 388、ThetaLift 130、UpperBound 114、YoungDiagram 87、AutomorphicForm 39 | ② ④ A(a) A(b) C |
| n_j = k + j(t+1) | `n` | Setting.AdmissibleData:231 | 上の鎖の空間 X_j の階数。使う宣言の七割が上界（UpperBound）。 | 570（361） | UpperBound 128、AutomorphicForm 116、ThetaLift 107、LowerBound 92、YoungDiagram 71 | A(a) A(b) C |
| k + j − 1 | `posRank` | Setting.AdmissibleData:241 | W_j の符号（正の個数）。一本の持ち上げと比較作用素（OneLift）でだけ使う。 | 73（33） | LowerBound 56、ThetaLift 7、YoungDiagram 7、BesselPoincare 2、AutomorphicForm 1 | A(a) A(b) C |
| Δ = 2r^8 | `gap`、`halfGap`、`reducedHalfGap`、`liftWeight`、`shiftedWeight` | Setting.AdmissibleData:215 | 持ち上げの指標の重さ w_j(τ) = w(τ) + (j + 1/2)Δ を、j ごとに離すための間隔。図形の列の高さの違いを分けて、持ち上げが消えないようにする（解釈）。reducedHalfGap は比較作用素（OneLift/ComparisonOperator）でだけ使う。 | 360（160） | LowerBound 174、YoungDiagram 87、NumberTheory 28、ThetaLift 24、AutomorphicForm 17 | A(a) A(b) C |
| m、r の条件 | `m_mem`、`r_mem`、`binaryPowerIndex_spec`、`ternaryPowerIndex_spec`、`towerExp_le` | Setting.AdmissibleData:121 | m、r の範囲と、2 の冪・3 の冪であること。m が 2 の冪であることは、体 E の決め方のほか、上界の整除性（例外的な素数でのフロベニウスの位数が m で割れる）で使う。r が 3 の冪であることは、r が奇数で t が奇数であることに使う。 | 18（0） | Setting 14、NumberTheory 2、LowerBound 1、OneSidedBound 1 | ④ A(a) A(b) C |

### 体と無限素点：E、Φ、f、q₁

E と Φ は、ほとんどすべての対象の型に入っているので、使う宣言の数は「どこにでもある」ことを表すだけである。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| s | `towerExp` | Setting.AdmissibleData:119 | 2^s = m^22 となる指数。体 E = P.E s を選ぶ。体が m とともに大きくなる（無限素点の数 f が増える）。 | 1946（1555） | LowerBound 823、NumberTheory 293、ThetaLift 278、AutomorphicForm 214、UpperBound 152 | ② ④ A(a) A(b) C |
| E = K(ζ_{q₁}) | `E` | Setting.AdmissibleData:187 | 虚二次体 K の上の円分拡大（CM 体）。エルミート空間、ユニタリ群、保型形式、テータ核は、すべて E の上で定義される。使う宣言 約 2,000 のうち、八割は主張に E が現れる。 | 1831（1482） | LowerBound 821、ThetaLift 275、NumberTheory 234、AutomorphicForm 214、UpperBound 151 | ② ④ A(a) A(b) C |
| Φ | `Φ` | Setting.AdmissibleData:190 | E の無限素点の集合。Gal(E/K) ≅ (ℤ/q₁)^× と同一視され、群になる。重さ・ヤング図形・jet の微分の階数は、どれも Φ の元ごとに与える。素点を整数の類で動かす操作（相手の素点 −ντ）ができるのは、Φ が群だからである。 | 843（651） | LowerBound 244、NumberTheory 176、YoungDiagram 106、AutomorphicForm 79、UpperBound 76 | ② ④ A(a) A(b) C |
| f = #Φ | `f` | Setting.AdmissibleData:197 | 無限素点の数。誤差の単位 f·a·(log b)^k と、主不等式の右辺に現れる。 | 206（100） | LowerBound 65、NumberTheory 36、ThetaLift 27、BesselPoincare 26、UpperBound 19 | ② ④ A(a) A(b) C |
| q₁ | `q₁` | Setting.AdmissibleData:193 | ζ の位数。q₁ = q₀·(3·l₀·m^22)。使う宣言は Derivatives（テータ関数の体、指標の存在）と Congruences（円分指標）に集まる。 | 41（10） | LowerBound 18、ThetaFunction 7、Setting 5、NumberTheory 4、AutomorphicForm 3 | ④ A(a) A(b) C |
| rd_E | `rootDisc` | Setting.AdmissibleData:203 | E の根判別式。s_∞ の中の周期 Ω、レベル N の下端 N₋、定理 B の側の質量の計算（Spanning/Unfolding）に現れる。 | 13（7） | NumberTheory 7、BesselPoincare 6 | A(a) A(b) C |
| −ν ↦ 素点 | `placeOfInt` | Setting.AdmissibleData:227 | 整数の類を素点に直す写像。素数の和の「相手の素点」−ντ を作る。使うのは、素数の和の式（Reduction/PrimeSums）、③ の側の勘定（UpperBound/Divisibility）、④（Derivatives/Sharpness）。 | 53（24） | NumberTheory 47、UpperBound 4、YoungDiagram 1、JetEstimates 1 | ④ A(a) A(b) C |

### a-place、b-place と、重さ

無限素点を、q₀ を法とする類で分ける。重さが素点によって違うことが、主項 main と誤差項 rem を分ける仕組みである。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| w(τ) | `weight`、`offWeight` | Setting.AdmissibleData:143 | 素点の重さ。b-place で b、それ以外で a/x₁。短い行の長さで、main の中の s_∞(w(τ))、s_fin(w(τ), τ) の引数。素数の和では、相手の素点の重さ w(−ντ) を引くので、相手が b-place かどうかで項の大きさが変わる。 | 139（56） | NumberTheory 59、LowerBound 24、YoungDiagram 24、Setting 11、JetEstimates 11 | ④ A(a) A(b) C |
| Φ_a | `aPlaces` | Setting.AdmissibleData:251 | 類が 1 mod q₀ の素点。長い行（長さ a）を置く素点で、rem の和の範囲。使う宣言の八割が上界（UpperBound）。② と ④ の閉包には入らない：下界の jet の評価は a-place を知らない。 | 82（36） | NumberTheory 40、YoungDiagram 20、AutomorphicForm 9、UpperBound 9、BesselPoincare 3 | A(a) A(b) C |
| Φ_b | `bPlaces` | Setting.AdmissibleData:133 | 重さが b の素点の集合（データとして選ぶ）。使い手は四か所：(1) rem の式（a-place τ の相手 −ντ が b-place になるのは ν ≡ −1 mod q₀ のときで、ここから算術級数の素数の和 R_{q₀} が出る）、(2) ④（Derivatives/Sharpness：近い組 IsNearPair）、(3) 良いひねりの存在（Congruences/LocalLoss）、(4) 上界の整除性の勘定。 | 40（25） | NumberTheory 24、Setting 8、LowerBound 4、JetEstimates 2、UpperBound 1 | ④ A(a) A(b) C |
| Φ_b の類は −1 | `placeClass_of_mem_bPlaces` | Setting.AdmissibleData:135 | b-place は類が −1 mod q₀。a-place（類 1）の相手 −ντ が b-place になる ν を、ν ≡ −1·(−1)… の合同条件で言えるようにする。使う宣言は 5 個（rem の式、④、良いひねり、上界の勘定）。 | 5（0） | NumberTheory 3、UpperBound 1、LowerBound 1 | ④ A(b) C |
| Φ_b は疎 | `sparse` | Setting.AdmissibleData:141 | b-place の間に、小さい素数の冪による関係が二つ同時には無い、という条件。直接使う宣言は二つだけ：④ の「相手が二つとも b-place にはならない」（notMem_bPlaces_of_two_partners）と、良いひねりの存在の側（notMem_bPlaces_of_short_arc）。 | 2（0） | NumberTheory 1、LowerBound 1 | ④ C |
| Φ_b は十分多い | `towerDeg_le_card_bPlaces_mul` | Setting.AdmissibleData:139 | #Φ_b·log b ≥ #Φ_a。直接使う宣言は二つ：dir の下からの評価（main が大きいこと）と、主不等式の後の片側評価（rem の式から R_{q₀}(x) を取り出すとき、係数 #Φ_b で割る）。 | 2（0） | OneSidedBound 1、NumberTheory 1 | — |

- Φ_b の類は −1 を直接使う宣言（5）：`Selmer.cmSign_eq_of_mem_bPlaces`（LowerBound.RegularFamily）、`IsMarked.notMem_bPlaces`（NumberTheory.Fields）、`IsNearPair.ne_d`（NumberTheory.Size）、`mem_aPlaces_iff_of_mul_mem_bPlaces`（NumberTheory.Size）、`min_longRow_add_lowColumns_add_min_lowBoxes_le`（UpperBound.Divisibility）
- Φ_b は疎 を直接使う宣言（2）：`Selmer.notMem_bPlaces_of_short_arc`（LowerBound.RegularFamily）、`notMem_bPlaces_of_two_partners`（NumberTheory.Size）
- Φ_b は十分多い を直接使う宣言（2）：`directionAmount_mem_Icc`（NumberTheory.Size）、`primeRemainder_le`（OneSidedBound）

### レベル：p₀、p₁、M、π_M と、N、π_N

素数が三つある。p₀、p₁ は主レベル（どの保型形式にも付く）、N は上の鎖のためのレベルである。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| M = p₀·p₁ | `M`、`levelPrime`、`piMBar` | Setting.AdmissibleData:248 | 主レベル。p₀、p₁ は b^10〜b^11 の素数、π_M は K の整数でノルムが M。役割は四つ：(1) 保型形式のレベル（選んだ素点＝π_M を割る素点。有限群 ∏ GL_r(𝔽_w)）、(2) 組と持ち上げの指標の分岐の部分 χ_M、(3) jet の変数の尺度 π̄_M·jetScale、(4) s_∞ の中の log(M/Ω)。使う宣言は Congruences・UpperBound・OneLift・Derivatives に広がる。 | 314（103） | LowerBound 114、NumberTheory 61、ThetaLift 54、AutomorphicForm 22、UpperBound 20 | ② ④ A(a) A(b) C |
| N | `N`、`piN`、`log_N_mem` | Setting.AdmissibleData:161 | 上の鎖のためのレベル（素数）。π_N は E の整数でノルムが N。使う宣言の七割が上界（UpperBound）。役割：上の鎖を Y_m に制限するときの節約 #Φ_a·a·log N が、長い行の超過 m·(s_∞(a) − s_main) を打ち消す。N の大きさ（log N が log N₋ から √(log b) 以内）は、このために選んである。整除性の側では、N での失う分が 2mfb。π_N は ② と ④ の閉包に入らない。 | 307（196） | UpperBound 77、AutomorphicForm 69、NumberTheory 62、ThetaLift 52、BesselPoincare 28 | ② A(a) A(b) C |
| p₀、p₁、N ≡ 1 mod q₂² | `levelPrime_modEq_one_q₂_sq`、`N_modEq_one_q₂_sq`、`levelPrime_mem`、`levelPrime_injective` | Setting.AdmissibleData:151 | レベルの素数の合同条件と大きさ。直接使う宣言はそれぞれ 1〜3 個で、Reduction/Data の中で、E で完全分解すること・剰余体の指標があることなどに直してから使う。 | 11（0） | Setting 4、LowerBound 3、NumberTheory 3、BesselPoincare 1 | ② ④ A(a) A(b) C |

### パラメータ P：q₀、d、K

データ D より前に決める、x によらない数。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| q₀ | `Parameters.q₀` | Setting.FieldTower:34 | 法。18480 の倍数。算術級数の法で、a-place・b-place を分ける類の法。主不等式の後の R_{q₀} の q₀。 | 366（42） | NumberTheory 101、LowerBound 73、Setting 51、ThetaFunction 40、BesselPoincare 30 | ① ② ③ ④ A(a) A(b) C |
| d | `Parameters.d` | Setting.FieldTower:36 | 素数で、d ≡ q₀/2 − 1 mod q₀。虚二次体 K = ℚ(√−d) を決める。使う宣言は Derivatives（テータ関数と CM）に一番多い。 | 555（190） | NumberTheory 167、ThetaFunction 87、LowerBound 81、Setting 49、ThetaLift 34 | ① ② ③ ④ A(a) A(b) C |
| K | `Parameters.K` | Setting.FieldTower:138 | 虚二次体。テータ関数の CM、χ_K、Λ_K の「分解しない素数」を決める。 | 305（186） | NumberTheory 94、ThetaFunction 80、ThetaLift 39、JetEstimates 32、Setting 26 | ① ② ③ ④ A(a) A(b) C |
| q₂ = (q₀d)^(s+6) | `Parameters.q₂` | Setting.FieldTower:141 | レベルの素数の合同条件の法。 | 48（24） | NumberTheory 23、Setting 9、LowerBound 6、BesselPoincare 5、YoungDiagram 3 | ② ④ A(a) A(b) C |
| c_P | `Parameters.constantBound` | Setting.AdmissibleData:50 | q₀ と d だけで決まる定数をまとめた上界。log log b ≥ 10^12·c_P の条件で、どの定数も尺度に吸収される。 | 222（9） | LowerBound 57、NumberTheory 50、BesselPoincare 30、Setting 18、YoungDiagram 16 | ① ② ④ A(a) A(b) C |
| Ω | `Parameters.bigOmega` | Setting.FieldTower:170 | 周期。exp(γ − Re L′/L(1, χ_K))·2π/rd_E。s_∞ の中と、jet の評価 ① の指数に現れる。 | 35（17） | ThetaLift 10、NumberTheory 6、ThetaFunction 6、YoungDiagram 4、JetEstimates 3 | ① ② A(a) C |

### 成分は、何を通して主張に入るか

成分が主張（型）に現れる宣言について、同じ主張に、決めた対象（かっこ内の定義のどれか）も現れるものを数えた。一つの宣言が、いくつもの区分に入ることがある。かっこ内は割合（%）。

| 成分 | 主張に現れる宣言 | 一緒に現れるもの | 数 |
|---|---:|---:|---:|
| m | 576 | 持ち上げの番号 1 ≤ j ≤ m（LiftIndex） | 149（26） |
| m | 576 | m 重のひねり（MFoldTwist） | 145（25） |
| m | 576 | 鎖の空間の添字（Y、X、GridIndex、PadIndex） | 336（58） |
| m | 576 | 尺度の量（a、b、f、logB、k など。不等式の中の m） | 119（21） |
| m | 576 | どれとも一緒でない | 71（12） |
| r | 127 | 階数 r の空間の基底の添字（RowIndex） | 70（55） |
| r | 127 | W_j と一本の持ち上げ（signsW、spaceW、descentPair、paramW） | 44（35） |
| r | 127 | 尺度の量（不等式の中の r） | 23（18） |
| r | 127 | どれとも一緒でない | 39（31） |
| k = r + 1 − m | 113 | 図形（columnCount、shape）と X_j の階数（n、X） | 39（35） |
| k = r + 1 − m | 113 | W_j の符号（posRank、signsW） | 0（0） |
| k = r + 1 − m | 113 | 尺度の量（不等式の中の k） | 57（50） |
| k = r + 1 − m | 113 | どれとも一緒でない | 39（35） |
| t = 5r | 478 | Y_j の添字のブロック（Y、BlockIndex、GridIndex、spaceY） | 261（55） |
| t = 5r | 478 | X_j の階数（n、X、InitIndex） | 137（29） |
| t = 5r | 478 | 尺度の量（不等式の中の t） | 45（9） |
| t = 5r | 478 | どれとも一緒でない | 167（35） |
| E = K(ζ_{q₁}) | 1482 | ユニタリ群・エルミート空間・保型形式（Gf、Space、Form、stdSpace、Kernel、WeylIndex） | 703（47） |
| E = K(ζ_{q₁}) | 1482 | 有限素点・剰余体・指標（FinPlace、ResField、AutChar、TameChar、Twist） | 994（67） |
| E = K(ζ_{q₁}) | 1482 | 無限素点（Φ） | 382（26） |
| E = K(ζ_{q₁}) | 1482 | どれとも一緒でない | 151（10） |

### 成分 × 概念：成分を使う宣言は、どの概念の宣言か

成分を直接使う宣言のうち、各概念に属するものの数。概念に属する宣言とは、その概念のフォルダの宣言と、芯の宣言を直接使う宣言である（一つの宣言が、いくつもの概念に属することがある）。「どれでもない」は、どの概念にも属さない宣言の数。かっこ内は、使う宣言全体に対する割合（%）。

| 成分 | 使う宣言 | テータ持ち上げ | テータ関数（ヴェイユ表現の側） | jet | ヤング図形（一般の図形） | ヤング図形（Alpöge の証明の図形 c） | CM（虚数乗法） | 格子と高さ | 代数的保型形式 | L 値と内積公式 | ベッセル周期と、周期の移り方 | 離散系列 | 張る理論（定理 B の側） | ガロア表現と数論幾何 | どれでもない |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| x | 298 | 8（3） | 3（1） | 1（0） | 51（17） | 54（18） |  | 2（1） | 33（11） | 4（1） | 1（0） |  |  |  | 220（74） |
| x₁ | 280 | 3（1） | 2（1） | 1（0） | 32（11） | 34（12） |  | 7（2） | 17（6） | 4（1） |  |  |  |  | 220（79） |
| b | 373 | 5（1） | 3（1） | 1（0） | 42（11） | 33（9） |  | 3（1） | 24（6） | 4（1） | 1（0） |  |  |  | 308（83） |
| a = x·b | 142 | 1（1） | 2（1） | 1（1） | 20（14） | 50（35） |  | 2（1） | 6（4） | 1（1） |  |  |  |  | 89（63） |
| m | 878 | 19（2） | 8（1） | 1（0） | 183（21） | 94（11） |  | 10（1） | 97（11） | 5（1） | 7（1） |  |  |  | 648（74） |
| r | 355 |  | 1（0） | 1（0） | 47（13） | 16（5） |  | 3（1） | 16（5） | 3（1） |  |  |  |  | 294（83） |
| k = r + 1 − m | 330 | 1（0） | 3（1） |  | 32（10） | 53（16） |  | 4（1） | 11（3） | 3（1） |  |  |  |  | 258（78） |
| t = 5r | 793 | 16（2） | 18（2） |  | 175（22） | 109（14） |  | 9（1） | 84（11） | 4（1） | 16（2） |  |  |  | 567（72） |
| n_j = k + j(t+1) | 570 | 35（6） | 15（3） | 2（0） | 210（37） | 244（43） |  |  | 101（18） | 3（1） | 18（3） |  |  |  | 290（51） |
| k + j − 1 | 73 |  |  |  | 11（15） |  |  |  |  |  |  |  |  |  | 62（85） |
| Δ = 2r^8 | 360 | 5（1） | 5（1） | 1（0） | 44（12） | 45（12） |  |  | 16（4） | 1（0） |  |  |  |  | 277（77） |
| s | 1946 | 46（2） | 31（2） | 6（0） | 329（17） | 238（12） |  | 9（0） | 161（8） | 25（1） | 18（1） |  |  |  | 1505（77） |
| E = K(ζ_{q₁}) | 1831 | 46（3） | 31（2） | 6（0） | 329（18） | 238（13） |  | 9（0） | 161（9） | 25（1） | 18（1） |  |  |  | 1390（76） |
| Φ | 843 | 35（4） | 13（2） | 4（0） | 254（30） | 239（28） |  | 2（0） | 113（13） | 9（1） | 18（2） |  |  |  | 514（61） |
| f = #Φ | 206 | 10（5） | 5（2） |  | 36（17） | 32（16） |  | 4（2） | 16（8） | 5（2） | 1（0） |  |  |  | 152（74） |
| q₁ | 41 |  | 1（2） |  | 3（7） |  |  |  | 1（2） |  |  |  |  |  | 37（90） |
| −ν ↦ 素点 | 53 | 1（2） | 1（2） |  | 1（2） | 5（9） |  |  |  |  |  |  |  |  | 47（89） |
| w(τ) | 139 | 1（1） | 3（2） |  | 4（3） | 17（12） |  | 2（1） | 1（1） | 2（1） |  |  |  |  | 114（82） |
| Φ_a | 82 | 1（1） |  |  | 12（15） | 37（45） |  |  | 4（5） |  |  |  |  |  | 45（55） |
| Φ_b | 40 |  |  |  |  | 1（2） |  |  |  |  |  |  |  |  | 39（98） |
| M = p₀·p₁ | 314 | 11（4） | 10（3） | 4（1） | 44（14） | 17（5） |  | 1（0） | 29（9） | 11（4） | 2（1） |  |  |  | 248（79） |
| N | 307 | 17（6） | 10（3） | 1（0） | 89（29） | 89（29） |  |  | 50（16） | 1（0） | 8（3） |  |  |  | 206（67） |
| q₀ | 366 | 2（1） | 11（3） | 3（1） | 30（8） | 30（8） | 8（2） | 1（0） | 15（4） | 4（1） |  |  |  |  | 306（84） |
| d | 555 | 13（2） | 28（5） | 25（5） | 46（8） | 39（7） | 61（11） | 2（0） | 18（3） | 4（1） |  |  |  |  | 412（74） |
| K | 305 | 15（5） | 45（15） | 28（9） | 20（7） | 9（3） | 33（11） | 1（0） | 12（4） | 12（4） |  |  |  |  | 205（67） |
| q₂ = (q₀d)^(s+6) | 48 |  |  |  | 1（2） |  |  |  | 1（2） |  |  |  |  |  | 47（98） |
| c_P | 222 | 2（1） | 2（1） | 1（0） | 27（12） | 28（13） |  | 1（0） | 15（7） | 4（2） |  |  |  |  | 175（79） |
| Ω | 35 |  | 7（20） | 9（26） | 6（17） | 2（6） | 3（9） | 1（3） | 3（9） | 4（11） |  |  |  |  | 18（51） |

