## grh-snapshot：データ D の成分：何のためにあるか

列の意味：「使う宣言」は、その成分を直接使う宣言の数（かっこ内は、主張にその成分が現れるもの）。「フォルダ」は、使う宣言の New のフォルダごとの数。「閉包に含む」は、その成分が、jet の評価 ①〜④ と定理 A(a)・A(b)・B・C のどの閉包に入るか。

### 尺度：x、x₁、b、a

大きさの順は (log b)^100 ≤ x、x^(10^6) ≤ x₁、x₁^(10^6) ≤ b。どれも自然数（natX など）と、その対数（logX など）の両方を持つ。対数の方が使う宣言が多いのは、尺度どうしの不等式を、対数の一次式の比較として機械的に処理する仕組み（HasLogBound、le_of_hasLogBound）を通すからである。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| x | `x`、`natX`、`logX` | Reduction.Data.AdmissibleData:183 | 素数の和の長さ。一番小さい尺度で、ほかの数の範囲を決める：m ∈ [√x, 2√x]、r ∈ [x^5, 3x^5]、a = x·b。主不等式の後では、算術級数の素数の和の誤差 R_{q₀}(x) の変数になる。証明の中の誤差の指数（x^34、x^99、x^200 など）は、どれも x の冪。 | 307（91） | Reduction 85、UpperBound 74、OneLift 37、Spanning 34、Congruences 31 | ② ④ A(a) A(b) B C |
| x₁ | `x₁`、`natX₁`、`logX₁` | Reduction.Data.AdmissibleData:186 | 二つ目の切れ目。(1) b-place 以外の素点の重さが a/x₁。(2) 素数の和 s_fin に効くのは ν ≤ x₁ だけで、上界の例外的な素数も p < x₁。(3) 良いひねりの族で、分岐した組の L 値の比の高さの上界が x₁。(4) rem の式に R(x₁) が現れる。 | 298（63） | Reduction 76、UpperBound 75、OneLift 37、Spanning 34、Congruences 31 | ② ④ A(a) A(b) B C |
| b | `b`、`natB`、`logB` | Reduction.Data.AdmissibleData:189 | b-place の重さ。一番大きい尺度で、誤差の単位 f·a·(log b)^k を決める。レベルの素数 p₀、p₁ は b^10〜b^11。自然数 natB の使い手が Determinant に多いのは、補助の保型形式のモジュラスが ϖ^b だから（格子の経路）。 | 402（189） | Reduction 94、UpperBound 74、OneLift 62、Determinant 56、Spanning 49 | ② ④ A(a) A(b) B C |
| a = x·b | `a` | Reduction.Data.AdmissibleData:226 | 長い行の長さ（a-place の一行目）で、素数の和の範囲 1 ≤ ν ≤ a。使う宣言の半分以上が上界（UpperBound）にある。下界には長い行が無いので、下界の側では誤差の単位 f·a·(log b)^k の中にだけ現れる。 | 131（64） | UpperBound 75、Reduction 32、Spanning 10、Derivatives 6、OneLift 4 | ② ④ A(a) A(b) B C |
| 尺度の条件 | `constantBound_le`、`mul_log_logB_le_logX`、`logX_le_logX₁`、`logX₁_le_logB`、`log_logX₁_le_log_logB`、`dvd_natB` | Reduction.Data.AdmissibleData:106 | 尺度の間の不等式と、b が q₁·x₁ の倍数であること。直接使う宣言はそれぞれ数個で、どれもフォルダ Reduction/Data の中。そこで HasLogBound の形に直してから、全体で使う。b が q₁·x₁ の倍数なのは、重さ a/x₁ を q₁ の倍数の自然数にするため。 | 9（0） | Reduction 9 | ② ④ A(a) A(b) B C |

### 本数と階数：m、r、k、t、n_j

鎖の形を決める自然数。r は「回数」ではなく階数（エルミート空間の次元）である。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| m | `m` | Reduction.Data.AdmissibleData:116 | 鎖の中のテータ持ち上げの本数。X_0 → … → X_m、Y_0 → … → Y_m の長さ。主不等式 m·rem ≤ … の m で、大きいほど強い。m ∈ [√x, 2√x] で、2 の冪（2^s = m^22 が体 E を決める）。使う宣言は UpperBound・Determinant・OneLift にほぼ同じ数ずつあり、鎖を扱う所のどこにでも現れる。 | 796（526） | UpperBound 231、Determinant 227、OneLift 222、Reduction 60、Congruences 41 | ② ④ A(a) A(b) B C |
| r | `r` | Reduction.Data.AdmissibleData:118 | 目標の階数。目標の保型形式が載る空間 Y_0 と、一本ずつの持ち上げの空間 W_j の階数。r ∈ [x^5, 3x^5] で、3 の冪（奇数であることを使う）。 | 344（118） | OneLift 119、UpperBound 76、Congruences 54、Determinant 35、Spanning 35 | ② ④ A(a) A(b) B C |
| k = r + 1 − m | `k` | Reduction.Data.AdmissibleData:211 | 源の階数（X_0 の階数 n_0）。main = m·k·dir の k で、短い行が各素点に k 本あることから来る。主な組が k/2 個であることにも現れる。 | 295（119） | UpperBound 117、OneLift 56、Spanning 47、Congruences 23、Derivatives 21 | ② ④ A(a) A(b) B C |
| t = 5r | `t` | Reduction.Data.AdmissibleData:214 | 隣り合う空間の階数の差が t + 1（n_{j+1} − n_j）。一本の持ち上げ W_j → V_j の行き先の階数は r + t。組 (ν, z) の z の上限。b-place の疎さの条件の範囲 k·t にも入る。 | 771（460） | UpperBound 298、OneLift 209、Determinant 140、Congruences 77、Reduction 23 | ② ④ A(a) A(b) B C |
| n_j = k + j(t+1) | `n` | Reduction.Data.AdmissibleData:236 | 上の鎖の空間 X_j の階数。使う宣言の七割が上界（UpperBound）。 | 512（325） | UpperBound 352、OneLift 66、Spanning 38、Determinant 28、Reduction 22 | ② ④ A(a) A(b) B C |
| k + j − 1 | `posRank` | Reduction.Data.AdmissibleData:239 | W_j の符号（正の個数）。一本の持ち上げと比較作用素（OneLift）でだけ使う。 | 72（34） | OneLift 55、UpperBound 15、Spanning 2 | ② ④ A(a) A(b) B C |
| Δ = 2r^8 | `gap`、`halfGap`、`reducedHalfGap`、`liftWeight`、`shiftedWeight` | Reduction.Data.AdmissibleData:220 | 持ち上げの指標の重さ w_j(τ) = w(τ) + (j + 1/2)Δ を、j ごとに離すための間隔。図形の列の高さの違いを分けて、持ち上げが消えないようにする（解釈）。reducedHalfGap は比較作用素（OneLift/ComparisonOperator）でだけ使う。 | 356（176） | UpperBound 132、OneLift 114、Congruences 41、Spanning 24、Determinant 21 | ② ④ A(a) A(b) B C |
| m、r の条件 | `m_mem`、`r_mem`、`binaryPowerIndex_spec`、`ternaryPowerIndex_spec`、`towerExp_le` | Reduction.Data.AdmissibleData:122 | m、r の範囲と、2 の冪・3 の冪であること。m が 2 の冪であることは、体 E の決め方のほか、上界の整除性（例外的な素数でのフロベニウスの位数が m で割れる）で使う。r が 3 の冪であることは、r が奇数で t が奇数であることに使う。 | 15（0） | Reduction 13、UpperBound 2 | ② ④ A(a) A(b) B C |

### 体と無限素点：E、Φ、f、q₁

E と Φ は、ほとんどすべての対象の型に入っているので、使う宣言の数は「どこにでもある」ことを表すだけである。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| s | `towerExp` | Reduction.Data.AdmissibleData:120 | 2^s = m^22 となる指数。体 E = P.E s を選ぶ。体が m とともに大きくなる（無限素点の数 f が増える）。 | 2072（1714） | UpperBound 601、Determinant 428、Congruences 342、OneLift 325、Spanning 143 | ② ④ A(a) A(b) B C |
| E = K(ζ_{q₁}) | `E` | Reduction.Data.AdmissibleData:192 | 虚二次体 K の上の円分拡大（CM 体）。エルミート空間、ユニタリ群、保型形式、テータ核は、すべて E の上で定義される。使う宣言 約 2,000 のうち、八割は主張に E が現れる。 | 1959（1638） | UpperBound 579、Determinant 427、Congruences 341、OneLift 325、Spanning 143 | ② ④ A(a) A(b) B C |
| Φ | `Φ` | Reduction.Data.AdmissibleData:195 | E の無限素点の集合。Gal(E/K) ≅ (ℤ/q₁)^× と同一視され、群になる。重さ・ヤング図形・jet の微分の階数は、どれも Φ の元ごとに与える。素点を整数の類で動かす操作（相手の素点 −ντ）ができるのは、Φ が群だからである。 | 790（591） | UpperBound 349、OneLift 153、Determinant 86、Derivatives 71、Spanning 60 | ② ④ A(a) A(b) B C |
| f = #Φ | `f` | Reduction.Data.AdmissibleData:202 | 無限素点の数。誤差の単位 f·a·(log b)^k と、主不等式の右辺に現れる。 | 211（107） | UpperBound 73、OneLift 40、Spanning 28、Reduction 21、Congruences 21 | ② ④ A(a) A(b) B C |
| q₁ | `q₁` | Reduction.Data.AdmissibleData:198 | ζ の位数。q₁ = q₀·(3·l₀·m^22)。使う宣言は Derivatives（テータ関数の体、指標の存在）と Congruences（円分指標）に集まる。 | 40（12） | Derivatives 15、Congruences 11、Reduction 8、Determinant 4、UpperBound 1 | ② ④ A(a) A(b) B C |
| rd_E | `rootDisc` | Reduction.Data.AdmissibleData:208 | E の根判別式。s_∞ の中の周期 Ω、レベル N の下端 N₋、定理 B の側の質量の計算（Spanning/Unfolding）に現れる。 | 13（7） | Spanning 6、Reduction 3、UpperBound 2、Derivatives 2 | A(a) A(b) B C |
| −ν ↦ 素点 | `placeOfInt` | Reduction.Data.AdmissibleData:232 | 整数の類を素点に直す写像。素数の和の「相手の素点」−ντ を作る。使うのは、素数の和の式（Reduction/PrimeSums）、③ の側の勘定（UpperBound/Divisibility）、④（Derivatives/Sharpness）。 | 59（28） | UpperBound 42、Derivatives 10、Reduction 7 | ④ A(a) A(b) B C |

### a-place、b-place と、重さ

無限素点を、q₀ を法とする類で分ける。重さが素点によって違うことが、主項 main と誤差項 rem を分ける仕組みである。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| w(τ) | `weight`、`offWeight` | Reduction.Data.AdmissibleData:144 | 素点の重さ。b-place で b、それ以外で a/x₁。短い行の長さで、main の中の s_∞(w(τ))、s_fin(w(τ), τ) の引数。素数の和では、相手の素点の重さ w(−ντ) を引くので、相手が b-place かどうかで項の大きさが変わる。 | 146（60） | UpperBound 49、Reduction 39、Derivatives 24、OneLift 19、Congruences 7 | ② ④ A(a) A(b) B C |
| Φ_a | `aPlaces` | Reduction.Data.AdmissibleData:249 | 類が 1 mod q₀ の素点。長い行（長さ a）を置く素点で、rem の和の範囲。使う宣言の八割が上界（UpperBound）。② と ④ の閉包には入らない：下界の jet の評価は a-place を知らない。 | 82（33） | UpperBound 67、Reduction 12、Spanning 3 | A(a) A(b) B C |
| Φ_b | `bPlaces` | Reduction.Data.AdmissibleData:134 | 重さが b の素点の集合（データとして選ぶ）。使い手は四か所：(1) rem の式（a-place τ の相手 −ντ が b-place になるのは ν ≡ −1 mod q₀ のときで、ここから算術級数の素数の和 R_{q₀} が出る）、(2) ④（Derivatives/Sharpness：近い組 IsNearPair）、(3) 良いひねりの存在（Congruences/LocalLoss）、(4) 上界の整除性の勘定。 | 44（26） | Reduction 21、Derivatives 12、Congruences 8、UpperBound 3 | ② ④ A(a) A(b) B C |
| Φ_b の類は −1 | `placeClass_of_mem_bPlaces` | Reduction.Data.AdmissibleData:136 | b-place は類が −1 mod q₀。a-place（類 1）の相手 −ντ が b-place になる ν を、ν ≡ −1·(−1)… の合同条件で言えるようにする。使う宣言は 5 個（rem の式、④、良いひねり、上界の勘定）。 | 5（0） | UpperBound 2、Reduction 1、Derivatives 1、Congruences 1 | ④ A(b) C |
| Φ_b は疎 | `sparse` | Reduction.Data.AdmissibleData:142 | b-place の間に、小さい素数の冪による関係が二つ同時には無い、という条件。直接使う宣言は二つだけ：④ の「相手が二つとも b-place にはならない」（notMem_bPlaces_of_two_partners）と、良いひねりの存在の側（notMem_bPlaces_of_short_arc）。 | 2（0） | Congruences 1、Derivatives 1 | ④ C |
| Φ_b は十分多い | `towerDeg_le_card_bPlaces_mul` | Reduction.Data.AdmissibleData:140 | #Φ_b·log b ≥ #Φ_a。直接使う宣言は二つ：dir の下からの評価（main が大きいこと）と、主不等式の後の片側評価（rem の式から R_{q₀}(x) を取り出すとき、係数 #Φ_b で割る）。 | 2（0） | Reduction 2 | — |

- Φ_b の類は −1 を直接使う宣言（5）：`Selmer.cmSign_eq_of_mem_bPlaces`（Congruences.LocalLoss）、`IsNearPair.ne_d`（Derivatives.Sharpness）、`mem_aPlaces_iff_of_mul_mem_bPlaces`（Reduction.PrimeSums）、`min_longRow_add_lowColumns_add_min_lowBoxes_le`（UpperBound.Divisibility）、`IsMarked.notMem_bPlaces`（UpperBound.Divisibility）
- Φ_b は疎 を直接使う宣言（2）：`Selmer.notMem_bPlaces_of_short_arc`（Congruences.LocalLoss）、`notMem_bPlaces_of_two_partners`（Derivatives.Sharpness）
- Φ_b は十分多い を直接使う宣言（2）：`primeRemainder_le`（Reduction.OneSidedBound）、`directionAmount_mem_Icc`（Reduction.PrimeSums）

### レベル：p₀、p₁、M、π_M と、N、π_N

素数が三つある。p₀、p₁ は主レベル（どの保型形式にも付く）、N は上の鎖のためのレベルである。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| M = p₀·p₁ | `M`、`levelPrime`、`piMBar` | Reduction.Data.AdmissibleData:246 | 主レベル。p₀、p₁ は b^10〜b^11 の素数、π_M は K の整数でノルムが M。役割は四つ：(1) 保型形式のレベル（選んだ素点＝π_M を割る素点。有限群 ∏ GL_r(𝔽_w)）、(2) 組と持ち上げの指標の分岐の部分 χ_M、(3) jet の変数の尺度 π̄_M·jetScale、(4) s_∞ の中の log(M/Ω)。使う宣言は Congruences・UpperBound・OneLift・Derivatives に広がる。 | 321（130） | UpperBound 91、OneLift 64、Congruences 59、Derivatives 38、Reduction 31 | ② ④ A(a) A(b) B C |
| N | `N`、`piN`、`log_N_mem` | Reduction.Data.AdmissibleData:162 | 上の鎖のためのレベル（素数）。π_N は E の整数でノルムが N。使う宣言の七割が上界（UpperBound）。役割：上の鎖を Y_m に制限するときの節約 #Φ_a·a·log N が、長い行の超過 m·(s_∞(a) − s_main) を打ち消す。N の大きさ（log N が log N₋ から √(log b) 以内）は、このために選んである。整除性の側では、N での失う分が 2mfb。π_N は ② と ④ の閉包に入らない。 | 293（189） | UpperBound 212、Spanning 31、Reduction 28、Congruences 11、OneLift 10 | ② ④ A(a) A(b) B C |
| p₀、p₁、N ≡ 1 mod q₂² | `levelPrime_modEq_one_q₂_sq`、`N_modEq_one_q₂_sq`、`levelPrime_mem`、`levelPrime_injective` | Reduction.Data.AdmissibleData:152 | レベルの素数の合同条件と大きさ。直接使う宣言はそれぞれ 1〜3 個で、Reduction/Data の中で、E で完全分解すること・剰余体の指標があることなどに直してから使う。 | 11（0） | Reduction 5、Congruences 3、Spanning 1、Derivatives 1、UpperBound 1 | ② ④ A(a) A(b) B C |

### パラメータ P：q₀、d、K

データ D より前に決める、x によらない数。

| 記号 | Lean の宣言 | 場所 | 役割（注記） | 使う宣言 | フォルダ | 閉包に含む |
|---|---:|---:|---:|---:|---:|---:|
| q₀ | `Parameters.q₀` | Reduction.Data.FieldsAndPlaces:70 | 法。18480 の倍数。算術級数の法で、a-place・b-place を分ける類の法。主不等式の後の R_{q₀} の q₀。 | 384（42） | Reduction 110、Derivatives 69、UpperBound 67、Congruences 42、OneLift 39 | ① ② ③ ④ A(a) A(b) B C |
| d | `Parameters.d` | Reduction.Data.FieldsAndPlaces:72 | 素数で、d ≡ q₀/2 − 1 mod q₀。虚二次体 K = ℚ(√−d) を決める。使う宣言は Derivatives（テータ関数と CM）に一番多い。 | 553（182） | Derivatives 186、UpperBound 112、Reduction 105、OneLift 49、Congruences 42 | ① ② ③ ④ A(a) A(b) B C |
| K | `Parameters.K` | Reduction.Data.FieldsAndPlaces:174 | 虚二次体。テータ関数の CM、χ_K、Λ_K の「分解しない素数」を決める。 | 287（160） | Derivatives 127、Reduction 64、UpperBound 58、OneLift 32、Congruences 3 | ① ② ③ ④ A(a) A(b) B C |
| q₂ = (q₀d)^(s+6) | `Parameters.q₂` | Reduction.Data.FieldsAndPlaces:177 | レベルの素数の合同条件の法。 | 46（23） | Reduction 20、Derivatives 9、Spanning 6、Congruences 6、UpperBound 5 | ② ④ A(a) A(b) B C |
| c_P | `Parameters.constantBound` | Reduction.Data.AdmissibleData:50 | q₀ と d だけで決まる定数をまとめた上界。log log b ≥ 10^12·c_P の条件で、どの定数も尺度に吸収される。 | 251（14） | UpperBound 62、Reduction 55、OneLift 36、Spanning 33、Congruences 31 | ① ② ④ A(a) A(b) B C |
| Ω | `Parameters.bigOmega` | Reduction.Data.FieldsAndPlaces:206 | 周期。exp(γ − Re L′/L(1, χ_K))·2π/rd_E。s_∞ の中と、jet の評価 ① の指数に現れる。 | 30（17） | UpperBound 14、OneLift 5、Derivatives 5、Reduction 5、Determinant 1 | ① ② A(a) C |

