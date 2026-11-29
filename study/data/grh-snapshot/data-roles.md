## grh-snapshot：データ D の成分：何のためにあるか

列の意味：「使う宣言」は、その成分を直接使う宣言の数（かっこ内は、主張にその成分が現れるもの）。「フォルダ」は、使う宣言の New のフォルダごとの数。「閉包に含む」は、その成分が、jet の評価 ①〜④ と定理 A(a)・A(b)・B・C のどの閉包に入るか。

### 尺度：x、x₁、b、a

大きさの順は (log b)^100 ≤ x、x^(10^6) ≤ x₁、x₁^(10^6) ≤ b。どれも自然数（natX など）と、その対数（logX など）の両方を持つ。対数の方が使う宣言が多いのは、尺度どうしの不等式を、対数の一次式の比較として機械的に処理する仕組み（HasLogBound、le_of_hasLogBound）を通すからである。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| x | `x`、`natX`、`logX` | Reduction.Data.AdmissibleData:184 | 素数の和の長さ。一番小さい尺度で、ほかの数の範囲を決める：m ∈ [√x, 2√x]、r ∈ [x^5, 3x^5]、a = x·b。主不等式の後では、算術級数の素数の和の誤差 R_{q₀}(x) の変数になる。証明の中の誤差の指数（x^34、x^99、x^200 など）は、どれも x の冪。 | 308（88） | Reduction 80、UpperBound 73、Spanning 41、OneLift 37、Congruences 31 | ④ A(a) A(b) B C |
| x₁ | `x₁`、`natX₁`、`logX₁` | Reduction.Data.AdmissibleData:187 | 二つ目の切れ目。(1) b-place 以外の素点の重さが a/x₁。(2) 素数の和 s_fin に効くのは ν ≤ x₁ だけで、上界の例外的な素数も p < x₁。(3) 良いひねりの族で、分岐した組の L 値の比の高さの上界が x₁。(4) rem の式に R(x₁) が現れる。 | 291（59） | UpperBound 75、Reduction 71、OneLift 37、Spanning 32、Congruences 31 | ④ A(a) A(b) B C |
| b | `b`、`natB`、`logB` | Reduction.Data.AdmissibleData:190 | b-place の重さ。一番大きい尺度で、誤差の単位 f·a·(log b)^k を決める。レベルの素数 p₀、p₁ は b^10〜b^11。自然数 natB の使い手が Determinant に多いのは、補助の保型形式のモジュラスが ϖ^b だから（格子の経路）。 | 395（183） | Reduction 89、UpperBound 74、OneLift 62、Determinant 56、Spanning 47 | ② ④ A(a) A(b) B C |
| a = x·b | `a` | Reduction.Data.AdmissibleData:227 | 長い行の長さ（a-place の一行目）で、素数の和の範囲 1 ≤ ν ≤ a。使う宣言の半分以上が上界（UpperBound）にある。下界には長い行が無いので、下界の側では誤差の単位 f·a·(log b)^k の中にだけ現れる。 | 129（62） | UpperBound 74、Reduction 31、Spanning 10、Derivatives 6、OneLift 4 | ④ A(a) A(b) B C |
| 尺度の条件 | `constantBound_le`、`mul_log_logB_le_logX`、`logX_le_logX₁`、`logX₁_le_logB`、`log_logX₁_le_log_logB`、`dvd_natB` | Reduction.Data.AdmissibleData:106 | 尺度の間の不等式と、b が q₁·x₁ の倍数であること。直接使う宣言はそれぞれ数個で、どれもフォルダ Reduction/Data の中。そこで HasLogBound の形に直してから、全体で使う。b が q₁·x₁ の倍数なのは、重さ a/x₁ を q₁ の倍数の自然数にするため。 | 4（0） | Reduction 4 | ④ A(a) A(b) B C |

- 尺度の条件 を直接使う宣言（4）：`q₁_mul_natX₁_dvd_a`（Reduction.Data）、`q₁_dvd_weight`（Reduction.Data）、`scale_inequalities`（Reduction.Data）、`q₂_le`（Reduction.Data）

### 本数と階数：m、r、k、t、n_j

鎖の形を決める自然数。r は「回数」ではなく階数（エルミート空間の次元）である。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| m | `m` | Reduction.Data.AdmissibleData:116 | 鎖の中のテータ持ち上げの本数。X_0 → … → X_m、Y_0 → … → Y_m の長さ。主不等式 m·rem ≤ … の m で、大きいほど強い。m ∈ [√x, 2√x] で、2 の冪（2^s = m^22 が体 E を決める）。使う宣言は UpperBound・Determinant・OneLift にほぼ同じ数ずつあり、鎖を扱う所のどこにでも現れる。 | 813（535） | UpperBound 233、Determinant 227、OneLift 225、Reduction 57、Congruences 45 | ④ A(a) A(b) B C |
| r | `r` | Reduction.Data.AdmissibleData:118 | 目標の階数。目標の保型形式が載る空間 Y_0 と、一本ずつの持ち上げの空間 W_j の階数。r ∈ [x^5, 3x^5] で、3 の冪（奇数であることを使う）。 | 342（115） | OneLift 120、UpperBound 76、Congruences 54、Determinant 35、Spanning 34 | ② ④ A(a) A(b) B C |
| k = r + 1 − m | `k` | Reduction.Data.AdmissibleData:212 | 源の階数（X_0 の階数 n_0）。main = m·k·dir の k で、短い行が各素点に k 本あることから来る。主な組が k/2 個であることにも現れる。 | 291（117） | UpperBound 115、OneLift 57、Spanning 46、Congruences 23、Derivatives 21 | ④ A(a) A(b) B C |
| t = 5r | `t` | Reduction.Data.AdmissibleData:215 | 隣り合う空間の階数の差が t + 1（n_{j+1} − n_j）。一本の持ち上げ W_j → V_j の行き先の階数は r + t。組 (ν, z) の z の上限。b-place の疎さの条件の範囲 k·t にも入る。 | 768（459） | UpperBound 300、OneLift 207、Determinant 140、Congruences 77、Reduction 22 | ② ④ A(a) A(b) B C |
| n_j = k + j(t+1) | `n` | Reduction.Data.AdmissibleData:237 | 上の鎖の空間 X_j の階数。使う宣言の七割が上界（UpperBound）。 | 511（321） | UpperBound 353、OneLift 66、Spanning 37、Determinant 28、Reduction 21 | A(a) A(b) B C |
| k + j − 1 | `posRank` | Reduction.Data.AdmissibleData:240 | W_j の符号（正の個数）。一本の持ち上げと比較作用素（OneLift）でだけ使う。 | 71（33） | OneLift 54、UpperBound 15、Spanning 2 | A(a) A(b) B C |
| Δ = 2r^8 | `gap`、`halfGap`、`reducedHalfGap`、`liftWeight`、`shiftedWeight` | Reduction.Data.AdmissibleData:221 | 持ち上げの指標の重さ w_j(τ) = w(τ) + (j + 1/2)Δ を、j ごとに離すための間隔。図形の列の高さの違いを分けて、持ち上げが消えないようにする（解釈）。reducedHalfGap は比較作用素（OneLift/ComparisonOperator）でだけ使う。 | 355（175） | UpperBound 131、OneLift 114、Congruences 41、Spanning 24、Determinant 22 | A(a) A(b) B C |
| m、r の条件 | `m_mem`、`r_mem`、`binaryPowerIndex_spec`、`ternaryPowerIndex_spec`、`towerExp_le` | Reduction.Data.AdmissibleData:122 | m、r の範囲と、2 の冪・3 の冪であること。m が 2 の冪であることは、体 E の決め方のほか、上界の整除性（例外的な素数でのフロベニウスの位数が m で割れる）で使う。r が 3 の冪であることは、r が奇数で t が奇数であることに使う。 | 14（0） | Reduction 12、UpperBound 2 | ④ A(a) A(b) B C |

### 体と無限素点：E、Φ、f、q₁

E と Φ は、ほとんどすべての対象の型に入っているので、使う宣言の数は「どこにでもある」ことを表すだけである。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| s | `towerExp` | Reduction.Data.AdmissibleData:120 | 2^s = m^22 となる指数。体 E = P.E s を選ぶ。体が m とともに大きくなる（無限素点の数 f が増える）。 | 2085（1727） | UpperBound 604、Determinant 426、Congruences 360、OneLift 325、Spanning 140 | ② ④ A(a) A(b) B C |
| E = K(ζ_{q₁}) | `E` | Reduction.Data.AdmissibleData:193 | 虚二次体 K の上の円分拡大（CM 体）。エルミート空間、ユニタリ群、保型形式、テータ核は、すべて E の上で定義される。使う宣言 約 2,000 のうち、八割は主張に E が現れる。 | 1973（1651） | UpperBound 582、Determinant 425、Congruences 359、OneLift 325、Spanning 140 | ② ④ A(a) A(b) B C |
| Φ | `Φ` | Reduction.Data.AdmissibleData:196 | E の無限素点の集合。Gal(E/K) ≅ (ℤ/q₁)^× と同一視され、群になる。重さ・ヤング図形・jet の微分の階数は、どれも Φ の元ごとに与える。素点を整数の類で動かす操作（相手の素点 −ντ）ができるのは、Φ が群だからである。 | 785（585） | UpperBound 344、OneLift 152、Determinant 87、Derivatives 71、Spanning 57 | ② ④ A(a) A(b) B C |
| f = #Φ | `f` | Reduction.Data.AdmissibleData:203 | 無限素点の数。誤差の単位 f·a·(log b)^k と、主不等式の右辺に現れる。 | 211（107） | UpperBound 73、OneLift 40、Spanning 28、Reduction 21、Congruences 21 | ② ④ A(a) A(b) B C |
| q₁ | `q₁` | Reduction.Data.AdmissibleData:199 | ζ の位数。q₁ = q₀·(3·l₀·m^22)。使う宣言は Derivatives（テータ関数の体、指標の存在）と Congruences（円分指標）に集まる。 | 39（11） | Derivatives 15、Congruences 11、Reduction 7、Determinant 4、OneLift 1 | ④ A(a) A(b) B C |
| rd_E | `rootDisc` | Reduction.Data.AdmissibleData:209 | E の根判別式。s_∞ の中の周期 Ω、レベル N の下端 N₋、定理 B の側の質量の計算（Spanning/Unfolding）に現れる。 | 13（7） | Spanning 6、Reduction 3、Derivatives 2、UpperBound 2 | A(a) A(b) B C |
| −ν ↦ 素点 | `placeOfInt` | Reduction.Data.AdmissibleData:233 | 整数の類を素点に直す写像。素数の和の「相手の素点」−ντ を作る。使うのは、素数の和の式（Reduction/PrimeSums）、③ の側の勘定（UpperBound/Divisibility）、④（Derivatives/Sharpness）。 | 59（28） | UpperBound 42、Derivatives 10、Reduction 7 | ④ A(a) A(b) B C |

### a-place、b-place と、重さ

無限素点を、q₀ を法とする類で分ける。重さが素点によって違うことが、主項 main と誤差項 rem を分ける仕組みである。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| w(τ) | `weight`、`offWeight` | Reduction.Data.AdmissibleData:144 | 素点の重さ。b-place で b、それ以外で a/x₁。短い行の長さで、main の中の s_∞(w(τ))、s_fin(w(τ), τ) の引数。素数の和では、相手の素点の重さ w(−ντ) を引くので、相手が b-place かどうかで項の大きさが変わる。 | 145（59） | UpperBound 48、Reduction 39、Derivatives 24、OneLift 19、Congruences 7 | ④ A(a) A(b) B C |
| Φ_a | `aPlaces` | Reduction.Data.AdmissibleData:250 | 類が 1 mod q₀ の素点。長い行（長さ a）を置く素点で、rem の和の範囲。使う宣言の八割が上界（UpperBound）。② と ④ の閉包には入らない：下界の jet の評価は a-place を知らない。 | 81（32） | UpperBound 66、Reduction 12、Spanning 3 | A(a) A(b) B C |
| Φ_b | `bPlaces` | Reduction.Data.AdmissibleData:134 | 重さが b の素点の集合（データとして選ぶ）。使い手は四か所：(1) rem の式（a-place τ の相手 −ντ が b-place になるのは ν ≡ −1 mod q₀ のときで、ここから算術級数の素数の和 R_{q₀} が出る）、(2) ④（Derivatives/Sharpness：近い組 IsNearPair）、(3) 良いひねりの存在（Congruences/LocalLoss）、(4) 上界の整除性の勘定。 | 44（26） | Reduction 21、Derivatives 12、Congruences 8、UpperBound 3 | ④ A(a) A(b) B C |
| Φ_b の類は −1 | `placeClass_of_mem_bPlaces` | Reduction.Data.AdmissibleData:136 | b-place は類が −1 mod q₀。a-place（類 1）の相手 −ντ が b-place になる ν を、ν ≡ −1·(−1)… の合同条件で言えるようにする。使う宣言は 5 個（rem の式、④、良いひねり、上界の勘定）。 | 5（0） | UpperBound 2、Congruences 1、Reduction 1、Derivatives 1 | ④ A(b) C |
| Φ_b は疎 | `sparse` | Reduction.Data.AdmissibleData:142 | b-place の間に、小さい素数の冪による関係が二つ同時には無い、という条件。直接使う宣言は二つだけ：④ の「相手が二つとも b-place にはならない」（notMem_bPlaces_of_two_partners）と、良いひねりの存在の側（notMem_bPlaces_of_short_arc）。 | 2（0） | Derivatives 1、Congruences 1 | ④ C |
| Φ_b は十分多い | `towerDeg_le_card_bPlaces_mul` | Reduction.Data.AdmissibleData:140 | #Φ_b·log b ≥ #Φ_a。直接使う宣言は二つ：dir の下からの評価（main が大きいこと）と、主不等式の後の片側評価（rem の式から R_{q₀}(x) を取り出すとき、係数 #Φ_b で割る）。 | 2（0） | Reduction 2 | — |

- Φ_b の類は −1 を直接使う宣言（5）：`Selmer.cmSign_eq_of_mem_bPlaces`（Congruences.LocalLoss）、`IsNearPair.ne_d`（Derivatives.Sharpness）、`mem_aPlaces_iff_of_mul_mem_bPlaces`（Reduction.PrimeSums）、`min_longRow_add_lowColumns_add_min_lowBoxes_le`（UpperBound.Divisibility）、`IsMarked.notMem_bPlaces`（UpperBound.Divisibility）
- Φ_b は疎 を直接使う宣言（2）：`Selmer.notMem_bPlaces_of_short_arc`（Congruences.LocalLoss）、`notMem_bPlaces_of_two_partners`（Derivatives.Sharpness）
- Φ_b は十分多い を直接使う宣言（2）：`primeRemainder_le`（Reduction.OneSidedBound）、`directionAmount_mem_Icc`（Reduction.PrimeSums）

### レベル：p₀、p₁、M、π_M と、N、π_N

素数が三つある。p₀、p₁ は主レベル（どの保型形式にも付く）、N は上の鎖のためのレベルである。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| M = p₀·p₁ | `M`、`levelPrime`、`piMBar` | Reduction.Data.AdmissibleData:247 | 主レベル。p₀、p₁ は b^10〜b^11 の素数、π_M は K の整数でノルムが M。役割は四つ：(1) 保型形式のレベル（選んだ素点＝π_M を割る素点。有限群 ∏ GL_r(𝔽_w)）、(2) 組と持ち上げの指標の分岐の部分 χ_M、(3) jet の変数の尺度 π̄_M·jetScale、(4) s_∞ の中の log(M/Ω)。使う宣言は Congruences・UpperBound・OneLift・Derivatives に広がる。 | 317（128） | UpperBound 91、OneLift 63、Congruences 56、Derivatives 38、Reduction 31 | ② ④ A(a) A(b) B C |
| N | `N`、`piN`、`log_N_mem` | Reduction.Data.AdmissibleData:162 | 上の鎖のためのレベル（素数）。π_N は E の整数でノルムが N。使う宣言の七割が上界（UpperBound）。役割：上の鎖を Y_m に制限するときの節約 #Φ_a·a·log N が、長い行の超過 m·(s_∞(a) − s_main) を打ち消す。N の大きさ（log N が log N₋ から √(log b) 以内）は、このために選んである。整除性の側では、N での失う分が 2mfb。π_N は ② と ④ の閉包に入らない。 | 292（188） | UpperBound 213、Spanning 29、Reduction 28、Congruences 11、OneLift 10 | ② A(a) A(b) B C |
| p₀、p₁、N ≡ 1 mod q₂² | `levelPrime_modEq_one_q₂_sq`、`N_modEq_one_q₂_sq`、`levelPrime_mem`、`levelPrime_injective` | Reduction.Data.AdmissibleData:152 | レベルの素数の合同条件と大きさ。直接使う宣言はそれぞれ 1〜3 個で、Reduction/Data の中で、E で完全分解すること・剰余体の指標があることなどに直してから使う。 | 11（0） | Reduction 5、Congruences 3、UpperBound 1、Spanning 1、Derivatives 1 | ② ④ A(a) A(b) B C |

### パラメータ P：q₀、d、K

データ D より前に決める、x によらない数。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| q₀ | `Parameters.q₀` | Reduction.Data.FieldsAndPlaces:70 | 法。18480 の倍数。算術級数の法で、a-place・b-place を分ける類の法。主不等式の後の R_{q₀} の q₀。 | 380（42） | Reduction 108、Derivatives 69、UpperBound 67、Congruences 42、OneLift 39 | ① ② ③ ④ A(a) A(b) B C |
| d | `Parameters.d` | Reduction.Data.FieldsAndPlaces:72 | 素数で、d ≡ q₀/2 − 1 mod q₀。虚二次体 K = ℚ(√−d) を決める。使う宣言は Derivatives（テータ関数と CM）に一番多い。 | 548（182） | Derivatives 185、UpperBound 112、Reduction 103、OneLift 49、Congruences 42 | ① ② ③ ④ A(a) A(b) B C |
| K | `Parameters.K` | Reduction.Data.FieldsAndPlaces:174 | 虚二次体。テータ関数の CM、χ_K、Λ_K の「分解しない素数」を決める。 | 287（160） | Derivatives 127、Reduction 64、UpperBound 58、OneLift 32、Congruences 3 | ① ② ③ ④ A(a) A(b) B C |
| q₂ = (q₀d)^(s+6) | `Parameters.q₂` | Reduction.Data.FieldsAndPlaces:177 | レベルの素数の合同条件の法。 | 46（23） | Reduction 20、Derivatives 9、Spanning 6、Congruences 6、UpperBound 5 | ② ④ A(a) A(b) B C |
| c_P | `Parameters.constantBound` | Reduction.Data.AdmissibleData:50 | q₀ と d だけで決まる定数をまとめた上界。log log b ≥ 10^12·c_P の条件で、どの定数も尺度に吸収される。 | 246（13） | UpperBound 62、Reduction 53、OneLift 36、Spanning 31、Congruences 31 | ① ② ④ A(a) A(b) B C |
| Ω | `Parameters.bigOmega` | Reduction.Data.FieldsAndPlaces:206 | 周期。exp(γ − Re L′/L(1, χ_K))·2π/rd_E。s_∞ の中と、jet の評価 ① の指数に現れる。 | 30（17） | UpperBound 14、Reduction 5、OneLift 5、Derivatives 5、Determinant 1 | ① ② A(a) C |

### 成分は、何を通して主張に入るか

成分が主張（型）に現れる宣言について、同じ主張に、決めた対象（かっこ内の定義のどれか）も現れるものを数えた。一つの宣言が、いくつもの区分に入ることがある。かっこ内は割合（%）。

| 成分 | 主張に現れる宣言 | 一緒に現れるもの | 数 |
|---|---:|---:|---:|
| m | 535 | 持ち上げの番号 1 ≤ j ≤ m（LiftIndex） | 136（25） |
| m | 535 | m 重のひねり（MFoldTwist） | 135（25） |
| m | 535 | 鎖の空間の添字（Y、X、GridIndex、PadIndex） | 310（58） |
| m | 535 | 尺度の量（a、b、f、logB、k など。不等式の中の m） | 110（21） |
| m | 535 | どれとも一緒でない | 69（13） |
| r | 115 | 階数 r の空間の基底の添字（RowIndex） | 49（43） |
| r | 115 | W_j と一本の持ち上げ（signsW、spaceW、descentPair、paramW） | 35（30） |
| r | 115 | 尺度の量（不等式の中の r） | 22（19） |
| r | 115 | どれとも一緒でない | 49（43） |
| k = r + 1 − m | 117 | 図形（columnCount、shape）と X_j の階数（n、X） | 34（29） |
| k = r + 1 − m | 117 | W_j の符号（posRank、signsW） | 0（0） |
| k = r + 1 − m | 117 | 尺度の量（不等式の中の k） | 59（50） |
| k = r + 1 − m | 117 | どれとも一緒でない | 44（38） |
| t = 5r | 459 | Y_j の添字のブロック（Y、BlockIndex、GridIndex、spaceY） | 233（51） |
| t = 5r | 459 | X_j の階数（n、X、InitIndex） | 121（26） |
| t = 5r | 459 | 尺度の量（不等式の中の t） | 41（9） |
| t = 5r | 459 | どれとも一緒でない | 176（38） |
| E = K(ζ_{q₁}) | 1651 | ユニタリ群・エルミート空間・保型形式（Gf、Space、Form、stdSpace、Kernel、WeylIndex） | 709（43） |
| E = K(ζ_{q₁}) | 1651 | 有限素点・剰余体・指標（FinPlace、ResField、AutChar、TameChar、Twist） | 1105（67） |
| E = K(ζ_{q₁}) | 1651 | 無限素点（Φ） | 328（20） |
| E = K(ζ_{q₁}) | 1651 | どれとも一緒でない | 218（13） |

### 成分 × 概念：成分を使う宣言は、どの概念の宣言か

成分を直接使う宣言のうち、各概念に属するものの数。概念に属する宣言とは、その概念のフォルダの宣言と、芯の宣言を直接使う宣言である（一つの宣言が、いくつもの概念に属することがある）。「どれでもない」は、どの概念にも属さない宣言の数。かっこ内は、使う宣言全体に対する割合（%）。

| 成分 | 使う宣言 | テータ持ち上げ | テータ関数（ヴェイユ表現の側） | jet | ヤング図形（一般の図形） | ヤング図形（Alpöge の証明の図形 c） | CM（虚数乗法） | 格子と高さ | 代数的保型形式 | L 値と内積公式 | ベッセル周期と、周期の移り方 | 離散系列 | 張る理論（定理 B の側） | ガロア表現と数論幾何 | どれでもない |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| x | 308 | 3（1） | 9（3） | 2（1） | 50（16） | 47（15） | 2（1） | 6（2） | 16（5） | 14（5） | 4（1） |  | 41（13） | 31（10） | 171（56） |
| x₁ | 291 | 3（1） | 7（2） | 4（1） | 39（13） | 34（12） | 1（0） | 12（4） | 14（5） | 13（4） |  |  | 32（11） | 31（11） | 164（56） |
| b | 395 | 5（1） | 10（3） | 2（1） | 49（12） | 41（10） | 3（1） | 7（2） | 19（5） | 13（3） | 1（0） |  | 47（12） | 37（9） | 238（60） |
| a = x·b | 129 | 1（1） | 1（1） | 1（1） | 22（17） | 43（33） |  | 7（5） | 9（7） | 3（2） |  |  | 10（8） | 1（1） | 72（56） |
| m | 813 | 17（2） | 10（1） | 2（0） | 171（21） | 87（11） | 1（0） | 10（1） | 70（9） | 17（2） | 9（1） |  | 22（3） | 45（6） | 545（67） |
| r | 342 |  | 1（0） | 1（0） | 41（12） | 12（4） |  | 2（1） | 5（1） | 5（1） |  |  | 34（10） | 54（16） | 208（61） |
| k = r + 1 − m | 291 | 1（0） | 4（1） | 1（0） | 21（7） | 45（15） | 5（2） | 7（2） | 3（1） | 7（2） |  |  | 46（16） | 23（8） | 161（55） |
| t = 5r | 768 | 15（2） | 18（2） | 1（0） | 168（22） | 107（14） |  | 9（1） | 63（8） | 13（2） | 15（2） |  | 18（2） | 77（10） | 463（60） |
| n_j = k + j(t+1) | 511 | 33（6） | 15（3） | 3（1） | 195（38） | 223（44） |  |  | 72（14） | 7（1） | 16（3） |  | 37（7） | 6（1） | 234（46） |
| k + j − 1 | 71 |  |  |  | 10（14） |  |  |  |  |  |  |  | 2（3） |  | 59（83） |
| Δ = 2r^8 | 355 | 3（1） | 5（1） | 3（1） | 41（12） | 44（12） |  |  | 6（2） | 2（1） |  |  | 24（7） | 41（12） | 221（62） |
| s | 2085 | 43（2） | 43（2） | 11（1） | 350（17） | 218（10） | 10（0） | 8（0） | 104（5） | 93（4） | 16（1） |  | 140（7） | 360（17） | 1144（55） |
| E = K(ζ_{q₁}) | 1973 | 43（2） | 38（2） | 11（1） | 350（18） | 218（11） | 10（1） | 8（0） | 104（5） | 91（5） | 16（1） |  | 140（7） | 359（18） | 1040（53） |
| Φ | 785 | 31（4） | 16（2） | 6（1） | 185（24） | 161（21） | 9（1） | 2（0） | 71（9） | 34（4） | 13（2） |  | 57（7） | 28（4） | 439（56） |
| f = #Φ | 211 | 8（4） | 9（4） | 1（0） | 40（19） | 41（19） | 3（1） | 7（3） | 17（8） | 12（6） | 2（1） |  | 28（13） | 21（10） | 95（45） |
| q₁ | 39 |  | 9（23） |  | 2（5） | 1（3） | 1（3） |  |  |  |  |  |  | 11（28） | 17（44） |
| −ν ↦ 素点 | 59 |  |  |  | 2（3） | 2（3） | 1（2） |  | 1（2） |  |  |  |  |  | 56（95） |
| w(τ) | 145 |  | 3（2） |  | 3（2） | 12（8） | 3（2） | 2（1） |  | 5（3） |  |  | 3（2） | 7（5） | 111（77） |
| Φ_a | 81 | 1（1） |  |  | 12（15） | 32（40） |  |  | 5（6） |  |  |  | 3（4） |  | 49（60） |
| Φ_b | 44 |  |  |  |  |  |  |  |  |  |  |  |  | 8（18） | 36（82） |
| M = p₀·p₁ | 317 | 7（2） | 15（5） | 8（3） | 41（13） | 19（6） | 9（3） | 2（1） | 12（4） | 26（8） | 2（1） |  | 15（5） | 56（18） | 167（53） |
| N | 292 | 16（5） | 10（3） | 1（0） | 83（28） | 85（29） |  |  | 31（11） | 7（2） | 8（3） |  | 29（10） | 11（4） | 160（55） |
| q₀ | 380 | 3（1） | 40（11） | 4（1） | 34（9） | 30（8） | 6（2） | 5（1） | 12（3） | 13（3） |  |  | 31（8） | 42（11） | 222（58） |
| d | 548 | 7（1） | 91（17） | 27（5） | 51（9） | 39（7） | 62（11） | 5（1） | 16（3） | 18（3） |  |  | 31（6） | 42（8） | 303（55） |
| K | 287 | 9（3） | 87（30） | 28（10） | 21（7） | 10（3） | 23（8） | 2（1） | 4（1） | 24（8） |  |  | 1（0） | 3（1） | 159（55） |
| q₂ = (q₀d)^(s+6) | 46 |  |  |  |  | 1（2） |  |  |  |  |  |  | 6（13） | 6（13） | 34（74） |
| c_P | 246 | 3（1） | 10（4） | 5（2） | 34（14） | 30（12） | 1（0） | 5（2） | 12（5） | 13（5） |  |  | 31（13） | 31（13） | 128（52） |
| Ω | 30 |  | 9（30） | 8（27） | 5（17） | 2（7） | 3（10） | 1（3） |  | 5（17） |  |  |  |  | 13（43） |

