## grh-snapshot：データ D の成分：何のためにあるか

列の意味：「使う宣言」は、その成分を直接使う宣言の数（かっこ内は、主張にその成分が現れるもの）。「フォルダ」は、使う宣言の New のフォルダごとの数。「閉包に含む」は、その成分が、jet の評価 ①〜④ と定理 A(a)・A(b)・B・C のどの閉包に入るか。

### 尺度：x、x₁、b、a

大きさの順は (log b)^100 ≤ x、x^(10^6) ≤ x₁、x₁^(10^6) ≤ b。どれも自然数（natX など）と、その対数（logX など）の両方を持つ。対数の方が使う宣言が多いのは、尺度どうしの不等式を、対数の一次式の比較として機械的に処理する仕組み（HasLogBound、le_of_hasLogBound）を通すからである。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| x | `x`、`natX`、`logX` | Setting.Data:180 | 素数の和の長さ。一番小さい尺度で、ほかの数の範囲を決める：m ∈ [√x, 2√x]、r ∈ [x^5, 3x^5]、a = x·b。主不等式の後では、算術級数の素数の和の誤差 R_{q₀}(x) の変数になる。証明の中の誤差の指数（x^34、x^99、x^200 など）は、どれも x の冪。 | 267（88） | LowerBound 68、NumberTheory 50、Setting 48、BesselPoincare 22、UpperBound 21 | ④ A(a) C |
| x₁ | `x₁`、`natX₁`、`logX₁` | Setting.Data:183 | 二つ目の切れ目。(1) b-place 以外の素点の重さが a/x₁。(2) 素数の和 s_fin に効くのは ν ≤ x₁ だけで、上界の例外的な素数も p < x₁。(3) 良いひねりの族で、分岐した組の L 値の比の高さの上界が x₁。(4) rem の式に R(x₁) が現れる。 | 256（61） | LowerBound 65、NumberTheory 63、Setting 31、UpperBound 24、YoungDiagram 18 | ④ A(a) C |
| b | `b`、`natB`、`logB` | Setting.Data:186 | b-place の重さ。一番大きい尺度で、誤差の単位 f·a·(log b)^k を決める。レベルの素数 p₀、p₁ は b^10〜b^11。自然数 natB の使い手が Determinant に多いのは、補助の保型形式のモジュラスが ϖ^b だから（格子の経路）。 | 328（141） | LowerBound 122、NumberTheory 61、Setting 49、YoungDiagram 21、BesselPoincare 20 | ② ④ A(a) C |
| a = x·b | `a` | Setting.Data:223 | 長い行の長さ（a-place の一行目）で、素数の和の範囲 1 ≤ ν ≤ a。使う宣言の半分以上が上界（UpperBound）にある。下界には長い行が無いので、下界の側では誤差の単位 f·a·(log b)^k の中にだけ現れる。 | 133（66） | NumberTheory 47、YoungDiagram 26、UpperBound 20、Setting 12、AutomorphicForm 11 | ④ A(a) C |
| 尺度の条件 | `constantBound_le`、`mul_log_logB_le_logX`、`logX_le_logX₁`、`logX₁_le_logB`、`log_logX₁_le_log_logB`、`dvd_natB` | Setting.Data:107 | 尺度の間の不等式と、b が q₁·x₁ の倍数であること。直接使う宣言はそれぞれ数個で、どれもフォルダ Reduction/Data の中。そこで HasLogBound の形に直してから、全体で使う。b が q₁·x₁ の倍数なのは、重さ a/x₁ を q₁ の倍数の自然数にするため。 | 6（0） | Setting 5、UpperBound 1 | ④ A(a) C |

- 尺度の条件 を直接使う宣言（6）：`scale_inequalities`（Setting.Sizes）、`_private.New.Setting.Sizes.Magnitudes.0.New.Data.logX_ge_constantBound`（Setting.Sizes）、`q₁_mul_natX₁_dvd_a`（Setting.Sizes）、`q₁_dvd_weight`（Setting.Sizes）、`q₂_le`（Setting.Sizes）、`exists_sourceCoordinates_at_levelPrime`（UpperBound.Divisibility）

### 本数と階数：m、r、k、t、n_j

鎖の形を決める自然数。r は「回数」ではなく階数（エルミート空間の次元）である。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| m | `m` | Setting.Data:117 | 鎖の中のテータ持ち上げの本数。X_0 → … → X_m、Y_0 → … → Y_m の長さ。主不等式 m·rem ≤ … の m で、大きいほど強い。m ∈ [√x, 2√x] で、2 の冪（2^s = m^22 が体 E を決める）。使う宣言は UpperBound・Determinant・OneLift にほぼ同じ数ずつあり、鎖を扱う所のどこにでも現れる。 | 807（510） | LowerBound 476、ThetaLift 74、YoungDiagram 69、NumberTheory 51、UpperBound 41 | ④ A(a) C |
| r | `r` | Setting.Data:119 | 目標の階数。目標の保型形式が載る空間 Y_0 と、一本ずつの持ち上げの空間 W_j の階数。r ∈ [x^5, 3x^5] で、3 の冪（奇数であることを使う）。 | 349（122） | LowerBound 197、YoungDiagram 76、Setting 22、ThetaLift 15、BesselPoincare 14 | ② ④ A(a) C |
| k = r + 1 − m | `k` | Setting.Data:208 | 源の階数（X_0 の階数 n_0）。main = m·k·dir の k で、短い行が各素点に k 本あることから来る。主な組が k/2 個であることにも現れる。 | 298（97） | LowerBound 108、YoungDiagram 92、AutomorphicForm 18、NumberTheory 18、BesselPoincare 16 | ④ A(a) C |
| t = 5r | `t` | Setting.Data:211 | 隣り合う空間の階数の差が t + 1（n_{j+1} − n_j）。一本の持ち上げ W_j → V_j の行き先の階数は r + t。組 (ν, z) の z の上限。b-place の疎さの条件の範囲 k·t にも入る。 | 703（402） | LowerBound 377、YoungDiagram 110、ThetaLift 107、UpperBound 38、AutomorphicForm 36 | ② ④ A(a) C |
| n_j = k + j(t+1) | `n` | Setting.Data:233 | 上の鎖の空間 X_j の階数。使う宣言の七割が上界（UpperBound）。 | 481（290） | AutomorphicForm 107、ThetaLift 98、LowerBound 87、YoungDiagram 75、UpperBound 66 | A(a) C |
| k + j − 1 | `posRank` | Setting.Data:243 | W_j の符号（正の個数）。一本の持ち上げと比較作用素（OneLift）でだけ使う。 | 78（38） | LowerBound 61、ThetaLift 7、YoungDiagram 7、BesselPoincare 2、AutomorphicForm 1 | A(a) C |
| Δ = 2r^8 | `gap`、`halfGap`、`reducedHalfGap`、`liftWeight`、`shiftedWeight` | Setting.Data:217 | 持ち上げの指標の重さ w_j(τ) = w(τ) + (j + 1/2)Δ を、j ごとに離すための間隔。図形の列の高さの違いを分けて、持ち上げが消えないようにする（解釈）。reducedHalfGap は比較作用素（OneLift/ComparisonOperator）でだけ使う。 | 380（174） | LowerBound 175、YoungDiagram 107、ThetaLift 23、NumberTheory 19、AutomorphicForm 17 | A(a) C |
| m、r の条件 | `m_mem`、`r_mem`、`binaryPowerIndex_spec`、`ternaryPowerIndex_spec`、`towerExp_le` | Setting.Data:123 | m、r の範囲と、2 の冪・3 の冪であること。m が 2 の冪であることは、体 E の決め方のほか、上界の整除性（例外的な素数でのフロベニウスの位数が m で割れる）で使う。r が 3 の冪であることは、r が奇数で t が奇数であることに使う。 | 18（0） | Setting 14、NumberTheory 2、LowerBound 1、OneSidedBound 1 | ④ A(a) C |

### 体と無限素点：E、Φ、f、q₁

E と Φ は、ほとんどすべての対象の型に入っているので、使う宣言の数は「どこにでもある」ことを表すだけである。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| s | `towerExp` | Setting.Data:121 | 2^s = m^22 となる指数。体 E = P.E s を選ぶ。体が m とともに大きくなる（無限素点の数 f が増える）。 | 1635（1305） | LowerBound 721、NumberTheory 269、ThetaLift 227、AutomorphicForm 216、UpperBound 69 | ② ④ A(a) C |
| E = K(ζ_{q₁}) | `E` | Setting.Data:189 | 虚二次体 K の上の円分拡大（CM 体）。エルミート空間、ユニタリ群、保型形式、テータ核は、すべて E の上で定義される。使う宣言 約 2,000 のうち、八割は主張に E が現れる。 | 1532（1236） | LowerBound 721、ThetaLift 225、AutomorphicForm 216、NumberTheory 212、UpperBound 68 | ② ④ A(a) C |
| Φ | `Φ` | Setting.Data:192 | E の無限素点の集合。Gal(E/K) ≅ (ℤ/q₁)^× と同一視され、群になる。重さ・ヤング図形・jet の微分の階数は、どれも Φ の元ごとに与える。素点を整数の類で動かす操作（相手の素点 −ντ）ができるのは、Φ が群だからである。 | 714（522） | LowerBound 239、NumberTheory 141、YoungDiagram 133、ThetaLift 62、AutomorphicForm 42 | ② ④ A(a) C |
| f = #Φ | `f` | Setting.Data:199 | 無限素点の数。誤差の単位 f·a·(log b)^k と、主不等式の右辺に現れる。 | 151（71） | LowerBound 49、NumberTheory 32、UpperBound 18、ThetaLift 16、BesselPoincare 12 | ④ A(a) C |
| q₁ | `q₁` | Setting.Data:195 | ζ の位数。q₁ = q₀·(3·l₀·m^22)。使う宣言は Derivatives（テータ関数の体、指標の存在）と Congruences（円分指標）に集まる。 | 32（7） | LowerBound 16、Setting 5、NumberTheory 4、AutomorphicForm 3、JetEstimates 2 | ④ A(a) C |
| rd_E | `rootDisc` | Setting.Data:205 | E の根判別式。s_∞ の中の周期 Ω、レベル N の下端 N₋、定理 B の側の質量の計算（Spanning/Unfolding）に現れる。 | 8（4） | NumberTheory 5、Setting 2、BesselPoincare 1 | A(a) C |
| −ν ↦ 素点 | `placeOfInt` | Setting.Data:229 | 整数の類を素点に直す写像。素数の和の「相手の素点」−ντ を作る。使うのは、素数の和の式（Reduction/PrimeSums）、③ の側の勘定（UpperBound/Divisibility）、④（Derivatives/Sharpness）。 | 61（25） | NumberTheory 42、UpperBound 17、YoungDiagram 1、JetEstimates 1 | ④ A(a) C |

- rd_E を直接使う宣言（8）：`abs_log_mainSecondMoment_div_identitySecondMoment_sub_le`（BesselPoincare.LevelAndVolume）、`logLevelTarget`（NumberTheory.Levels）、`mul_jetSize_sub_mainPrimeSum_sub_le`（NumberTheory.PrimeSums）、`jetSize_sub_mainPrimeSum_le`（NumberTheory.PrimeSums）、`abs_log_M_mul_rootDisc_le`（NumberTheory.Sizes）、`log_classNumber_le`（NumberTheory.Sizes）、`hasLogBound_rootDisc`（Setting.Sizes）、`rootDisc_mem_Icc`（Setting.Sizes）

### a-place、b-place と、重さ

無限素点を、q₀ を法とする類で分ける。重さが素点によって違うことが、主項 main と誤差項 rem を分ける仕組みである。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| w(τ) | `weight`、`offWeight` | Setting.Data:145 | 素点の重さ。b-place で b、それ以外で a/x₁。短い行の長さで、main の中の s_∞(w(τ))、s_fin(w(τ), τ) の引数。素数の和では、相手の素点の重さ w(−ντ) を引くので、相手が b-place かどうかで項の大きさが変わる。 | 139（61） | NumberTheory 46、YoungDiagram 29、LowerBound 27、Setting 22、JetEstimates 6 | ④ A(a) C |
| Φ_a | `aPlaces` | Setting.Data:253 | 類が 1 mod q₀ の素点。長い行（長さ a）を置く素点で、rem の和の範囲。使う宣言の八割が上界（UpperBound）。② と ④ の閉包には入らない：下界の jet の評価は a-place を知らない。 | 91（39） | NumberTheory 38、YoungDiagram 22、UpperBound 18、AutomorphicForm 9、BesselPoincare 3 | A(a) C |
| Φ_b | `bPlaces` | Setting.Data:135 | 重さが b の素点の集合（データとして選ぶ）。使い手は四か所：(1) rem の式（a-place τ の相手 −ντ が b-place になるのは ν ≡ −1 mod q₀ のときで、ここから算術級数の素数の和 R_{q₀} が出る）、(2) ④（Derivatives/Sharpness：近い組 IsNearPair）、(3) 良いひねりの存在（Congruences/LocalLoss）、(4) 上界の整除性の勘定。 | 41（25） | NumberTheory 23、Setting 9、LowerBound 4、UpperBound 2、JetEstimates 2 | ④ A(a) C |
| Φ_b の類は −1 | `placeClass_of_mem_bPlaces` | Setting.Data:137 | b-place は類が −1 mod q₀。a-place（類 1）の相手 −ντ が b-place になる ν を、ν ≡ −1·(−1)… の合同条件で言えるようにする。使う宣言は 5 個（rem の式、④、良いひねり、上界の勘定）。 | 5（0） | NumberTheory 3、LowerBound 1、UpperBound 1 | ④ C |
| Φ_b は疎 | `sparse` | Setting.Data:143 | b-place の間に、小さい素数の冪による関係が二つ同時には無い、という条件。直接使う宣言は二つだけ：④ の「相手が二つとも b-place にはならない」（notMem_bPlaces_of_two_partners）と、良いひねりの存在の側（notMem_bPlaces_of_short_arc）。 | 2（0） | NumberTheory 1、LowerBound 1 | ④ C |
| Φ_b は十分多い | `towerDeg_le_card_bPlaces_mul` | Setting.Data:141 | #Φ_b·log b ≥ #Φ_a。直接使う宣言は二つ：dir の下からの評価（main が大きいこと）と、主不等式の後の片側評価（rem の式から R_{q₀}(x) を取り出すとき、係数 #Φ_b で割る）。 | 3（0） | OneSidedBound 1、UpperBound 1、NumberTheory 1 | C |

- Φ_b の類は −1 を直接使う宣言（5）：`Selmer.cmSign_eq_of_mem_bPlaces`（LowerBound.RegularFamily）、`IsMarked.notMem_bPlaces`（NumberTheory.Marked）、`IsNearPair.ne_d`（NumberTheory.PrimeSums）、`mem_aPlaces_iff_of_mul_mem_bPlaces`（NumberTheory.PrimeSums）、`liftDiagramLoss_le`（UpperBound.Divisibility）
- Φ_b は疎 を直接使う宣言（2）：`Selmer.notMem_bPlaces_of_short_arc`（LowerBound.RegularFamily）、`notMem_bPlaces_of_two_partners`（NumberTheory.PrimeSums）
- Φ_b は十分多い を直接使う宣言（3）：`directionAmount_mem_Icc`（NumberTheory.PrimeSums）、`primeRemainder_le`（OneSidedBound）、`exists_sourceCoordinates_at_levelPrime`（UpperBound.Divisibility）

### レベル：p₀、p₁、M、π_M と、N、π_N

素数が三つある。p₀、p₁ は主レベル（どの保型形式にも付く）、N は上の鎖のためのレベルである。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| M = p₀·p₁ | `M`、`levelPrime`、`piMBar` | Setting.Data:250 | 主レベル。p₀、p₁ は b^10〜b^11 の素数、π_M は K の整数でノルムが M。役割は四つ：(1) 保型形式のレベル（選んだ素点＝π_M を割る素点。有限群 ∏ GL_r(𝔽_w)）、(2) 組と持ち上げの指標の分岐の部分 χ_M、(3) jet の変数の尺度 π̄_M·jetScale、(4) s_∞ の中の log(M/Ω)。使う宣言は Congruences・UpperBound・OneLift・Derivatives に広がる。 | 297（100） | LowerBound 107、ThetaLift 58、NumberTheory 58、AutomorphicForm 27、UpperBound 16 | ② ④ A(a) C |
| N | `N`、`piN`、`log_N_mem` | Setting.Data:163 | 上の鎖のためのレベル（素数）。π_N は E の整数でノルムが N。使う宣言の七割が上界（UpperBound）。役割：上の鎖を Y_m に制限するときの節約 #Φ_a·a·log N が、長い行の超過 m·(s_∞(a) − s_main) を打ち消す。N の大きさ（log N が log N₋ から √(log b) 以内）は、このために選んである。整除性の側では、N での失う分が 2mfb。π_N は ② と ④ の閉包に入らない。 | 251（156） | AutomorphicForm 65、NumberTheory 57、ThetaLift 50、UpperBound 46、LowerBound 16 | ② A(a) C |
| p₀、p₁、N ≡ 1 mod q₂² | `levelPrime_modEq_one_q₂_sq`、`N_modEq_one_q₂_sq`、`levelPrime_mem`、`levelPrime_injective` | Setting.Data:153 | レベルの素数の合同条件と大きさ。直接使う宣言はそれぞれ 1〜3 個で、Reduction/Data の中で、E で完全分解すること・剰余体の指標があることなどに直してから使う。 | 11（0） | Setting 4、LowerBound 3、NumberTheory 3、BesselPoincare 1 | ② ④ A(a) C |

### パラメータ P：q₀、d、K

データ D より前に決める、x によらない数。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| q₀ | `CyclotomicTower.Parameters.q₀` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower:36 | 法。18480 の倍数。算術級数の法で、a-place・b-place を分ける類の法。主不等式の後の R_{q₀} の q₀。 | 341（43） | LowerBound 71、NumberTheory 69、Setting 30、YoungDiagram 18、AutomorphicForm 15 | ① ② ③ ④ A(a) C |
| d | `CyclotomicTower.Parameters.d` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower:38 | 素数で、d ≡ q₀/2 − 1 mod q₀。虚二次体 K = ℚ(√−d) を決める。使う宣言は Derivatives（テータ関数と CM）に一番多い。 | 547（200） | NumberTheory 105、LowerBound 80、UpperBound 38、ThetaLift 33、Setting 27 | ① ② ③ ④ A(a) C |
| K | `CyclotomicTower.Parameters.K` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower:142 | 虚二次体。テータ関数の CM、χ_K、Λ_K の「分解しない素数」を決める。 | 313（192） | NumberTheory 55、ThetaLift 35、LowerBound 17、UpperBound 12、AutomorphicForm 4 | ① ② ③ ④ A(a) C |
| q₂ = (q₀d)^(s+6) | `CyclotomicTower.Parameters.q₂` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower:145 | レベルの素数の合同条件の法。 | 46（25） | NumberTheory 23、Setting 7、LowerBound 6、AutomorphicForm 5、BesselPoincare 3 | ② ④ A(a) C |
| c_P | `CyclotomicTower.Parameters.constantBound` | Setting.Data:52 | q₀ と d だけで決まる定数をまとめた上界。log log b ≥ 10^12·c_P の条件で、どの定数も尺度に吸収される。 | 204（10） | LowerBound 58、NumberTheory 41、Setting 26、YoungDiagram 18、BesselPoincare 15 | ① ② ④ A(a) C |
| Ω | `CyclotomicTower.Parameters.bigOmega` | NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower:174 | 周期。exp(γ − Re L′/L(1, χ_K))·2π/rd_E。s_∞ の中と、jet の評価 ① の指数に現れる。 | 36（18） | ThetaLift 10、NumberTheory 5、YoungDiagram 5、UpperBound 2、Setting 2 | ① ② A(a) C |

### 成分は、何を通して主張に入るか

成分が主張（型）に現れる宣言について、同じ主張に、決めた対象（かっこ内の定義のどれか）も現れるものを数えた。一つの宣言が、いくつもの区分に入ることがある。かっこ内は割合（%）。

| 成分 | 主張に現れる宣言 | 一緒に現れるもの | 数 |
|---|---:|---:|---:|
| m | 510 | 持ち上げの番号 1 ≤ j ≤ m（LiftIndex） | 161（32） |
| m | 510 | m 重のひねり（MFoldTwist） | 117（23） |
| m | 510 | 鎖の空間の添字（Y、X、GridIndex、PadIndex） | 294（58） |
| m | 510 | 尺度の量（a、b、f、logB、k など。不等式の中の m） | 98（19） |
| m | 510 | どれとも一緒でない | 67（13） |
| r | 122 | 階数 r の空間の基底の添字（RowIndex） | 74（61） |
| r | 122 | W_j と一本の持ち上げ（signsW、spaceW、descentPair、paramW） | 45（37） |
| r | 122 | 尺度の量（不等式の中の r） | 13（11） |
| r | 122 | どれとも一緒でない | 39（32） |
| k = r + 1 − m | 97 | 図形（columnCount、shape）と X_j の階数（n、X） | 31（32） |
| k = r + 1 − m | 97 | W_j の符号（posRank、signsW） | 1（1） |
| k = r + 1 − m | 97 | 尺度の量（不等式の中の k） | 44（45） |
| k = r + 1 − m | 97 | どれとも一緒でない | 35（36） |
| t = 5r | 402 | Y_j の添字のブロック（Y、BlockIndex、GridIndex、spaceY） | 177（44） |
| t = 5r | 402 | X_j の階数（n、X、InitIndex） | 85（21） |
| t = 5r | 402 | 尺度の量（不等式の中の t） | 28（7） |
| t = 5r | 402 | どれとも一緒でない | 180（45） |
| E = K(ζ_{q₁}) | 1236 | ユニタリ群・エルミート空間・保型形式（Gf、Space、Form、stdSpace、Kernel、WeylIndex） | 546（44） |
| E = K(ζ_{q₁}) | 1236 | 有限素点・剰余体・指標（FinPlace、ResField、AutChar、TameChar、Twist） | 842（68） |
| E = K(ζ_{q₁}) | 1236 | 無限素点（Φ） | 261（21） |
| E = K(ζ_{q₁}) | 1236 | どれとも一緒でない | 143（12） |

### 成分 × 概念：成分を使う宣言は、どの概念の宣言か

成分を直接使う宣言のうち、各概念に属するものの数。概念に属する宣言とは、その概念のフォルダの宣言と、芯の宣言を直接使う宣言である（一つの宣言が、いくつもの概念に属することがある）。「どれでもない」は、どの概念にも属さない宣言の数。かっこ内は、使う宣言全体に対する割合（%）。

| 成分 | 使う宣言 | テータ持ち上げ | テータ関数（ヴェイユ表現の側） | jet | ヤング図形（一般の図形） | ヤング図形（Alpöge の証明の図形 c） | CM（虚数乗法） | 格子と高さ | 代数的保型形式 | L 値と内積公式 | ベッセル周期と、周期の移り方 | 離散系列 | 張る理論（定理 B の側） | ガロア表現と数論幾何 | どれでもない |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| x | 267 | 3（1） | 8（3） | 2（1） | 36（13） | 51（19） |  |  | 26（10） | 4（1） | 4（1） |  |  |  | 193（72） |
| x₁ | 256 | 3（1） | 5（2） | 2（1） | 34（13） | 44（17） |  |  | 23（9） | 4（2） | 2（1） |  |  |  | 191（75） |
| b | 328 | 2（1） | 8（2） | 2（1） | 36（11） | 35（11） |  |  | 21（6） | 4（1） | 2（1） |  |  |  | 262（80） |
| a = x·b | 133 | 3（2） | 3（2） | 1（1） | 20（15） | 54（41） |  |  | 12（9） |  | 2（2） |  |  |  | 77（58） |
| m | 807 | 18（2） | 13（2） | 2（0） | 145（18） | 81（10） |  | 1（0） | 84（10） | 5（1） | 8（1） |  |  |  | 610（76） |
| r | 349 |  | 2（1） | 1（0） | 46（13） | 16（5） |  |  | 16（5） | 2（1） |  |  |  |  | 290（83） |
| k = r + 1 − m | 298 | 2（1） | 8（3） | 1（0） | 28（9） | 52（17） |  |  | 12（4） | 2（1） | 1（0） |  |  |  | 229（77） |
| t = 5r | 703 | 14（2） | 12（2） | 1（0） | 122（17） | 72（10） |  | 1（0） | 68（10） | 2（0） | 12（2） |  |  |  | 539（77） |
| n_j = k + j(t+1) | 481 | 30（6） | 9（2） | 2（0） | 160（33） | 192（40） |  |  | 124（26） | 4（1） | 14（3） |  |  |  | 251（52） |
| k + j − 1 | 78 |  |  |  | 11（14） |  |  |  |  |  |  |  |  |  | 67（86） |
| Δ = 2r^8 | 380 | 6（2） | 3（1） | 1（0） | 49（13） | 52（14） |  |  | 20（5） | 1（0） | 1（0） |  |  |  | 292（77） |
| s | 1635 | 41（3） | 24（1） | 4（0） | 244（15） | 192（12） |  | 1（0） | 165（10） | 20（1） | 14（1） |  |  |  | 1288（79） |
| E = K(ζ_{q₁}) | 1532 | 41（3） | 24（2） | 4（0） | 244（16） | 192（13） |  | 1（0） | 165（11） | 20（1） | 14（1） |  |  |  | 1185（77） |
| Φ | 714 | 28（4） | 7（1） | 3（0） | 159（22） | 154（22） |  |  | 104（15） | 8（1） | 12（2） |  |  |  | 484（68） |
| f = #Φ | 151 | 8（5） | 9（6） | 1（1） | 27（18） | 31（21） |  |  | 17（11） | 2（1） | 2（1） |  |  |  | 102（68） |
| q₁ | 32 | 1（3） | 3（9） | 1（3） | 4（12） | 1（3） |  |  | 3（9） |  | 1（3） |  |  |  | 26（81） |
| −ν ↦ 素点 | 61 | 1（2） | 1（2） |  | 8（13） | 18（30） |  |  | 8（13） |  | 1（2） |  |  |  | 42（69） |
| w(τ) | 139 | 1（1） | 5（4） | 1（1） | 5（4） | 16（12） |  |  | 2（1） | 1（1） | 1（1） |  |  |  | 116（83） |
| Φ_a | 91 | 3（3） | 1（1） | 1（1） | 15（16） | 47（52） |  |  | 9（10） |  | 1（1） |  |  |  | 44（48） |
| Φ_b | 41 |  |  |  | 1（2） | 2（5） |  |  | 1（2） |  |  |  |  |  | 39（95） |
| M = p₀·p₁ | 297 | 10（3） | 10（3） | 3（1） | 44（15） | 19（6） |  |  | 31（10） | 14（5） | 3（1） |  |  |  | 227（76） |
| N | 251 | 24（10） | 6（2） | 2（1） | 75（30） | 81（32） |  |  | 69（27） | 1（0） | 7（3） |  |  |  | 157（63） |
| q₀ | 341 | 2（1） | 14（4） | 4（1） | 27（8） | 32（9） | 8（2） |  | 17（5） | 4（1） | 1（0） |  |  |  | 279（82） |
| d | 547 | 15（3） | 32（6） | 27（5） | 51（9） | 49（9） | 62（11） |  | 28（5） | 6（1） | 3（1） |  |  |  | 392（72） |
| K | 313 | 15（5） | 49（16） | 28（9） | 20（6） | 8（3） | 35（11） |  | 13（4） | 15（5） | 1（0） |  |  |  | 209（67） |
| q₂ = (q₀d)^(s+6) | 46 |  |  |  | 1（2） | 1（2） |  |  | 1（2） |  |  |  |  |  | 44（96） |
| c_P | 204 | 2（1） | 6（3） | 2（1） | 27（13） | 32（16） |  |  | 17（8） | 4（2） | 1（0） |  |  |  | 151（74） |
| Ω | 36 | 1（3） | 7（19） | 9（25） | 6（17） | 3（8） | 3（8） |  | 4（11） | 4（11） | 1（3） |  |  |  | 19（53） |

