## grh-snapshot：主要な量 main・rem・s_∞・s_fin・s_main の位置づけ

### 量の一覧

| 記号 | 名前 | Lean の定義 | 場所 | 式 | 主張に現れる宣言 | 証明・定義の中だけ |
|---|---:|---:|---:|---:|---:|---:|
| main | 主項 | `mainAmount` | NumberTheory.PrimeSums.PrimeSumRemainder:70 | main = m·k·dir = m·k·Σ_{τ∈Φ} ( s_∞(w(τ)) − s_fin(w(τ), τ) ) | 13 | 1 |
| rem | 誤差項 | `totalRemainder` | NumberTheory.PrimeSums.PrimeSumRemainder:82 | rem = Σ_{τ∈Φ_a} ( s_fin(a, τ) − s_main ) | 11 | 1 |
| s_∞ | jet の大きさ | `jetSize` | Setting.Data:266 | s_∞(j) = log j! + j·log(M/Ω) | 14 | 12 |
| s_fin | 素数の和 | `primeSum` | NumberTheory.PrimeSums.PrimeSums:21 | s_fin(y, τ) = Σ_{1≤ν≤a} Λ_K(ν)·( y/ν − w(−ντ) )₊、Λ_K(ν) = Λ(ν)(1 − χ_K(ν)) | 7 | 6 |
| s_main | 素数の和の期待値 | `mainPrimeSum` | NumberTheory.PrimeSums.PrimeSumRemainder:75 | s_main = a·( log a − (1/f)·Σ_{τ∈Φ} log w(τ) + c₁ ) | 5 | 5 |
| dir | 一方向分（main = m·k·dir） | `directionAmount` | NumberTheory.PrimeSums.PrimeSums:27 | dir = Σ_{τ∈Φ} ( s_∞(w(τ)) − s_fin(w(τ), τ) ) | 1 | 4 |

関係する量（定義の値に、上の量や同じ材料を使うもの）：

| 記号 | Lean の定義 | 場所 | 中身 | 直接使う宣言の数 |
|---|---:|---:|---:|---:|
| s_p(y, τ) | `localPrimeSum` | NumberTheory.PrimeSums.LocalPrimeSums:20 | 素数 p ごとの素数の和。s_fin(y, τ) = Σ_p 2·s_p(y, τ)·log p | 11 |
| F(p) = S_p | `localPrimeSumTotal` | NumberTheory.PrimeSums.LocalPrimeSums:30 | Σ_τ s_p(w(τ), τ)。素数 p で、短い行の jet に予測される整除性。④ の主張に現れる | 13 |
| gain_p | `gain` | NumberTheory.PrimeSums.PrimeLossBounds:37 | m·( Σ_{τ∈Φ_a} s_p(a, τ) + k·F(p) )。鎖 m 本に素数 p で求める整除性。③ の側の主張に現れる | 26 |
| chainSize | `chainSize` | NumberTheory.PrimeSums.PrimeSumRemainder:299 | m·( #Φ_a·s_∞(a) + k·Σ_τ s_∞(w(τ)) )。鎖 m 本の大きさの主要部 | 3 |
| rowSizeSum_j | `rowSizeSum` | YoungDiagram.Sizes.RowSize:91 | j 本目の持ち上げの図形の、行の長さについての s_∞ の和。① を一本の核に当てたときの指数 | 8 |
| R_q(y) | `primeRemainder` | NumberTheory.Zeros.PrimeError:75 | Σ_{n≤y} λ(n)(1/n − 1/y) − log y/φ(q) − c_q。算術級数の素数の和の誤差。rem はこれで書ける | 21 |

### 宣言どうしの依存（全体）

```mermaid
flowchart TD
  subgraph g0["下界の側（C へ）"]
    n0["log_norm_map_norm_sq_normalizedPairLift_sub_eq"]
    n7["integral_forms_long_of_targetIndexNorm_le"]
    n20["norm_map_normalizedLiftVolumeReciprocal_one_le"]
    n23["norm_padic_normalizedChainVolumeReciprocal_le"]
    n24["norm_padic_normalizedHeckeValueReciprocal_le"]
    n25["norm_padic_normalizedLiftVolumeReciprocal_le"]
    n26["norm_padic_normalizedMainPairReciprocal_le"]
    n27["norm_padic_untwistedNormMultiplier_mul_norm_sq_le_one"]
    n34["sum_localPrimeSumTotal_mul_log_le"]
  end
  subgraph g1["上界の側（A(a) へ）"]
    n1["card_aPlaces_mul_excess_le"]
    n3["chainSize_sub_le"]
    n11["jetSize_sub_mainPrimeSum_le"]
    n16["mainAmount_sub_add_two_mul_sum_gain"]
    n17["mul_jetSize_sub_mainPrimeSum_sub_le"]
    n32["span_setOf_normSqAt_projectedPoincare_le_eq_top"]
    n35["sum_range_jetSize_add_eq"]
    n37["two_mul_sum_gain_mul_log"]
    n38["weylNormSq_compositeLift_le"]
    n39["weylNormSq_restrictedChain_le"]
  end
  subgraph g2["主不等式の後（GRH へ）"]
    n2["card_aPlaces_mul_mainPrimeSum"]
    n28["primeRemainder_le"]
    n33["sum_aPlaces_primeSum"]
    n36["totalRemainder_eq"]
  end
  subgraph g3["式についての初等的な評価"]
    n4["directionAmount_mem_Icc"]
    n8["jetSize_le_add"]
    n9["jetSize_mem_Icc"]
    n12["jetSize_sub_primeSum_mem_Icc"]
    n13["jetSize_zero"]
    n14["le_mainAmount"]
    n15["mainAmount_nonneg"]
    n29["primeSum_eq_sum_localPrimeSum"]
    n30["primeSum_le"]
    n31["primeSum_mem_Icc"]
  end
  subgraph g4["注記なし"]
    n5["iSup_weylNormSq_compositeLift_le"]
    n6["iSup_weylNormSq_restrictedChain_le"]
    n10["jetSize_rowMainLength_zero_le"]
    n18["normSqAt_projectedPoincare_le"]
    n19["normSqAt_projectedPoincare_le_of_iSup_le"]
    n21["norm_map_normalizedMainPairReciprocal_one_le"]
    n22["norm_map_untwistedNormMultiplier_le"]
    n41["chainReciprocalExponent_add_sum_le"]
    n42["exists_common_log_norm_term"]
  end
  subgraph g5["主不等式"]
    n40["star_inequality"]
  end
  n0 --> n42
  n1 --> n17
  n3 --> n1
  n3 --> n16
  n4 --> n12
  n5 --> n38
  n6 --> n39
  n7 --> n20
  n7 --> n21
  n7 --> n23
  n7 --> n25
  n7 --> n26
  n7 --> n41
  n10 --> n8
  n10 --> n9
  n12 --> n9
  n12 --> n31
  n14 --> n4
  n15 --> n14
  n16 --> n37
  n17 --> n11
  n18 --> n38
  n19 --> n18
  n21 --> n22
  n22 --> n0
  n22 --> n8
  n25 --> n24
  n28 --> n36
  n28 --> n40
  n31 --> n30
  n32 --> n18
  n34 --> n29
  n35 --> n13
  n36 --> n2
  n36 --> n33
  n37 --> n29
  n38 --> n39
  n39 --> n10
  n39 --> n16
  n39 --> n35
  n40 --> n1
  n40 --> n7
  n40 --> n15
  n40 --> n32
  n41 --> n34
```

図：矢印 A → B は「A の証明が、B を（間の宣言を通して）使う」。量が主張に現れる宣言と、注記のある宣言だけを節点にした。推移的な辺は省いた。

### main（主項）：`mainAmount`

定義（NumberTheory.PrimeSums.PrimeSumRemainder:70）：main = m·k·dir = m·k·Σ_{τ∈Φ} ( s_∞(w(τ)) − s_fin(w(τ), τ) )

**主張に main が現れる宣言（13）**

| 宣言 | 場所 | 種類 | 組 | 主張（式） | 役割 | 直接使う宣言 | 閉包に含む主な定理 |
|---|---:|---:|---:|---:|---:|---:|---:|
| `le_mainAmount` | NumberTheory.PrimeSums.PrimeSumRemainder:273 | thm | 式についての初等的な評価 | x⁴·f·a ≤ main | main は誤差の単位 f·a·(log b)^5 よりずっと大きい（x ≥ (log b)^100）。符号の評価へ | `mainAmount_nonneg` | 主不等式 |
| `mainAmount_nonneg` | NumberTheory.PrimeSums.PrimeSumRemainder:282 | thm | 式についての初等的な評価 | 0 ≤ main | 主不等式の最後の初等計算が直接使う：族の本数 n ≤ d から n·(main + loss) ≤ d·(main + loss) を出す所 | `star_inequality` | 主不等式 |
| `mainAmount_sub_add_two_mul_sum_gain` | NumberTheory.PrimeSums.PrimeSumRemainder:407 | thm | 上界の側（A(a) へ） | main − m·rem + 2·Σ_p gain_p·log p = m·#Φ_a·s_main + m·k·Σ_τ s_∞(w(τ))（等式） | 五つの量が全部現れる、ただ一つの等式。左辺の素数の和 s_fin は、main・rem・gain の中で打ち消し、右辺には s_∞ と s_main だけが残る。main と rem が「この形」で定義されている理由にあたる | `chainSize_sub_le`、`weylNormSq_restrictedChain_le` | 主不等式、A(a) |
| `chainSize_sub_le` | NumberTheory.PrimeSums.PrimeSumRemainder:423 | thm | 上界の側（A(a) へ） | chainSize − #Φ_a·a·log N ≤ main − m·rem + 2·Σ_p gain_p·log p + 32·f·a·log b | 大きさの主要部 chainSize（s_∞ だけの式）を、main と rem の形に書き直す。レベル N による節約を引いておく。次の等式と、長い行の超過の評価を合わせる | （無い） | — |
| `weylNormSq_restrictedChain_le` | UpperBound.Size.CompositeLiftSize:125 | thm | 上界の側（A(a) へ） | 制限した鎖について、同じ形の評価：指数は B + main − m·rem + 2·Σ_p gain_p·log p + f·a·(log b)^3 | 鎖の値を核の積の有限和に展開し、一本ずつ ① で抑えて足す。s_∞ はここで ① の指数（rowSizeSum）から入る | `iSup_weylNormSq_restrictedChain_le`、`weylNormSq_compositeLift_le` | 主不等式、A(a) |
| `weylNormSq_compositeLift_le` | UpperBound.Size.CompositeLiftSize:173 | thm | 上界の側（A(a) へ） | σφ の値のノルム² ≤ e^B なら、合成持ち上げの σ 共役の値のノルム² ≤ exp( B + main − m·rem + 2·Σ_p gain_p·log p + f·a·(log b)^3 ) | 合成持ち上げの大きさ。指数の 2·Σ gain_p·log p は、③ の側の整除性（c_B で割る分）と打ち消して、A(a) の指数になる | `iSup_weylNormSq_compositeLift_le`、`normSqAt_projectedPoincare_le` | 主不等式、A(a) |
| `span_setOf_normSqAt_projectedPoincare_le_eq_top` | UpperBound.TheoremASpanning:28 | thm | 上界の側（A(a) へ） | 源の保型形式は、整で、すべての s、σ で ‖Θ₁ s𝔭φ‖²_σ ≤ exp( main − m·rem + f·a·(log b)^4 ) となる φ で張られる | 定理 A(a)。main と rem が、主不等式の直前で一緒に現れる所 | `star_inequality` | 主不等式、A(a) |
| `integral_forms_long_of_targetIndexNorm_le` | LowerBound.TheoremC:104 | thm | 下界の側（C へ） | 一次独立な族（本数 n ≥ (1 − 4/b²)·d、余体積 ≤ c、指数 ≤ δ）について c + 2δ ≥ d·( main − 3·f·a·(log b)^4 ) | 定理 C。main が下界として現れる。rem は現れない | `star_inequality` | 主不等式、下界 |
| `_private.New.LowerBound.TheoremC.0.New.Data.chainReciprocalExponent_add_sum_le` | LowerBound.TheoremC:78 | thm |  | （注記なし）Sum the finite-place costs and combine the prime sum with the archimedean jet sizes. |  | `integral_forms_long_of_targetIndexNorm_le` | 主不等式、下界 |
| `normSqAt_projectedPoincare_le` | UpperBound.ProjectedPoincareNorm:46 | thm |  | （注記なし）For a ramified source form bounded pointwise by `exp B` after applying `σ`, the squared norm of its projected lift is at most the exponential of the main term, prime gains, `B`, `compositeLiftLogError` and `log projectedPoincareClassFactor` |  | `normSqAt_projectedPoincare_le_of_iSup_le`、`span_setOf_normSqAt_projectedPoincare_le_eq_top` | 主不等式、A(a) |
| `normSqAt_projectedPoincare_le_of_iSup_le` | UpperBound.ProjectedPoincareNorm:89 | thm |  | （注記なし）The projected lift bound with the size assumption stated as an extended supremum. |  | （無い） | — |
| `iSup_weylNormSq_restrictedChain_le` | UpperBound.Size.CompositeLiftSize:159 | thm |  | （注記なし）The supremum bound for a restricted chain with coefficient norm sum at most `exp C`. |  | （無い） | — |
| `iSup_weylNormSq_compositeLift_le` | UpperBound.Size.CompositeLiftSize:194 | thm |  | （注記なし）The supremum bound for the composite lift with its four explicit error terms. |  | （無い） | — |

**証明や定義の値の中だけで main を使う宣言（1）**：`star_inequality`（thm）

### rem（誤差項）：`totalRemainder`

定義（NumberTheory.PrimeSums.PrimeSumRemainder:82）：rem = Σ_{τ∈Φ_a} ( s_fin(a, τ) − s_main )

**主張に rem が現れる宣言（11）**

| 宣言 | 場所 | 種類 | 組 | 主張（式） | 役割 | 直接使う宣言 | 閉包に含む主な定理 |
|---|---:|---:|---:|---:|---:|---:|---:|
| `mainAmount_sub_add_two_mul_sum_gain` | NumberTheory.PrimeSums.PrimeSumRemainder:407 | thm | 上界の側（A(a) へ） | main − m·rem + 2·Σ_p gain_p·log p = m·#Φ_a·s_main + m·k·Σ_τ s_∞(w(τ))（等式） | 五つの量が全部現れる、ただ一つの等式。左辺の素数の和 s_fin は、main・rem・gain の中で打ち消し、右辺には s_∞ と s_main だけが残る。main と rem が「この形」で定義されている理由にあたる | `chainSize_sub_le`、`weylNormSq_restrictedChain_le` | 主不等式、A(a) |
| `chainSize_sub_le` | NumberTheory.PrimeSums.PrimeSumRemainder:423 | thm | 上界の側（A(a) へ） | chainSize − #Φ_a·a·log N ≤ main − m·rem + 2·Σ_p gain_p·log p + 32·f·a·log b | 大きさの主要部 chainSize（s_∞ だけの式）を、main と rem の形に書き直す。レベル N による節約を引いておく。次の等式と、長い行の超過の評価を合わせる | （無い） | — |
| `weylNormSq_restrictedChain_le` | UpperBound.Size.CompositeLiftSize:125 | thm | 上界の側（A(a) へ） | 制限した鎖について、同じ形の評価：指数は B + main − m·rem + 2·Σ_p gain_p·log p + f·a·(log b)^3 | 鎖の値を核の積の有限和に展開し、一本ずつ ① で抑えて足す。s_∞ はここで ① の指数（rowSizeSum）から入る | `iSup_weylNormSq_restrictedChain_le`、`weylNormSq_compositeLift_le` | 主不等式、A(a) |
| `weylNormSq_compositeLift_le` | UpperBound.Size.CompositeLiftSize:173 | thm | 上界の側（A(a) へ） | σφ の値のノルム² ≤ e^B なら、合成持ち上げの σ 共役の値のノルム² ≤ exp( B + main − m·rem + 2·Σ_p gain_p·log p + f·a·(log b)^3 ) | 合成持ち上げの大きさ。指数の 2·Σ gain_p·log p は、③ の側の整除性（c_B で割る分）と打ち消して、A(a) の指数になる | `iSup_weylNormSq_compositeLift_le`、`normSqAt_projectedPoincare_le` | 主不等式、A(a) |
| `span_setOf_normSqAt_projectedPoincare_le_eq_top` | UpperBound.TheoremASpanning:28 | thm | 上界の側（A(a) へ） | 源の保型形式は、整で、すべての s、σ で ‖Θ₁ s𝔭φ‖²_σ ≤ exp( main − m·rem + f·a·(log b)^4 ) となる φ で張られる | 定理 A(a)。main と rem が、主不等式の直前で一緒に現れる所 | `star_inequality` | 主不等式、A(a) |
| `star_inequality` | MainInequality.MainInequality:102 | thm | 主不等式 | m·rem ≤ f·a·(log b)^5 | 主不等式。A(a) の上界（main − m·rem を含む）と C の下界（main を含む）を比べて、main が消える | `primeRemainder_le` | 主不等式 |
| `totalRemainder_eq` | NumberTheory.PrimeSums.PrimeSumRemainder:186 | thm | 主不等式の後（GRH へ） | rem = a·( #Φ_b·(R_{q₀}(x) − R_{q₀}(x₁)) + #Φ_a·R₁(x₁) ) | rem を、算術級数の素数の和の誤差 R_q で書く。上の二つの差。主不等式を R_{q₀}(x) の片側評価に直すのに使う。主不等式の証明（閉包）には入らない | `primeRemainder_le` | — |
| `normSqAt_projectedPoincare_le` | UpperBound.ProjectedPoincareNorm:46 | thm |  | （注記なし）For a ramified source form bounded pointwise by `exp B` after applying `σ`, the squared norm of its projected lift is at most the exponential of the main term, prime gains, `B`, `compositeLiftLogError` and `log projectedPoincareClassFactor` |  | `normSqAt_projectedPoincare_le_of_iSup_le`、`span_setOf_normSqAt_projectedPoincare_le_eq_top` | 主不等式、A(a) |
| `normSqAt_projectedPoincare_le_of_iSup_le` | UpperBound.ProjectedPoincareNorm:89 | thm |  | （注記なし）The projected lift bound with the size assumption stated as an extended supremum. |  | （無い） | — |
| `iSup_weylNormSq_restrictedChain_le` | UpperBound.Size.CompositeLiftSize:159 | thm |  | （注記なし）The supremum bound for a restricted chain with coefficient norm sum at most `exp C`. |  | （無い） | — |
| `iSup_weylNormSq_compositeLift_le` | UpperBound.Size.CompositeLiftSize:194 | thm |  | （注記なし）The supremum bound for the composite lift with its four explicit error terms. |  | （無い） | — |

**証明や定義の値の中だけで rem を使う宣言（1）**：`primeRemainder_le`（thm）

### s_∞（jet の大きさ）：`jetSize`

定義（Setting.Data:266）：s_∞(j) = log j! + j·log(M/Ω)

**主張に s_∞ が現れる宣言（14）**

| 宣言 | 場所 | 種類 | 組 | 主張（式） | 役割 | 直接使う宣言 | 閉包に含む主な定理 |
|---|---:|---:|---:|---:|---:|---:|---:|
| `jetSize_sub_primeSum_mem_Icc` | NumberTheory.PrimeSums.PrimeSumRemainder:239 | thm | 式についての初等的な評価 | y = w(τ) として y·log b ≤ s_∞(y) − s_fin(y, τ) ≤ 25·y·log b | 短い行一本の「大きさ − 整除性」は正で、大きさは y·log b 程度。dir の評価へ | `directionAmount_mem_Icc` | 主不等式 |
| `jetSize_mem_Icc` | NumberTheory.Sizes.ArithmeticScaleBounds:99 | thm | 式についての初等的な評価 | 自然数 y ≤ a について 20·y·log b ≤ s_∞(y) ≤ 25·y·log b | s_∞ の大きさの目安。M = p₀p₁ が b¹⁰〜b¹¹ の大きさであることから。main の下からの評価と、行の余りの費用の見積もりに使う | `jetSize_rowMainLength_zero_le`、`jetSize_sub_primeSum_mem_Icc` | 主不等式、A(a) |
| `jetSize_le_add` | NumberTheory.Sizes.JetSizeBound:23 | thm | 式についての初等的な評価 | l ≤ r + e なら s_∞(l) ≤ s_∞(r) + e·( log(r+e+1) + log(M/Ω) ) | 行の長さが少しずれたときの s_∞ の変化。上界では行の余り（slack）の費用、下界では主な組の行の長さ ℓ_τ ≥ w(τ) を w(τ) に直す所（② を高さにする定理）で使う。上界と下界の両方が使う数少ない補題 | `jetSize_rowMainLength_zero_le`、`norm_map_untwistedNormMultiplier_le`、`sum_rowSizeSum_le` | 主不等式、A(a)、下界 |
| `jetSize_zero` | YoungDiagram.Sizes.RowSize:98 | thm | 式についての初等的な評価 | s_∞(0) = 0 | 行の長さ 0 の行は大きさに寄与しない。行ごとの和の計算で使う | `sum_range_jetSize_add_eq`、`sum_rowSizeSum_le` | 主不等式、A(a) |
| `jetSize_sub_mainPrimeSum_le` | NumberTheory.PrimeSums.PrimeSumRemainder:307 | thm | 上界の側（A(a) へ） | s_∞(a) − s_main ≤ a·( (1/f)·Σ_τ log w(τ) + log(M·rd_E/2π) ) + 1 + (log a)/2 | 長い行一本の超過。s_∞(a) の log a! と s_main の a·log a が打ち消し、Ω の中の定数 γ − Re L′/L(1, χ_K) と c₁ が打ち消す（スターリングの公式） | `mul_jetSize_sub_mainPrimeSum_sub_le` | 主不等式 |
| `mul_jetSize_sub_mainPrimeSum_sub_le` | NumberTheory.PrimeSums.PrimeSumRemainder:337 | thm | 上界の側（A(a) へ） | m·( s_∞(a) − s_main ) − a·log N ≤ 32·a·log b | 長い行の超過 m 本分を、レベル N が打ち消す。N の大きさはこのために選んである | `card_aPlaces_mul_excess_le` | 主不等式 |
| `card_aPlaces_mul_excess_le` | NumberTheory.PrimeSums.PrimeSumRemainder:366 | thm | 上界の側（A(a) へ） | #Φ_a·( m·(s_∞(a) − s_main) − a·log N ) ≤ 32·f·a·log b | 上を a-place について足したもの | `chainSize_sub_le`、`compositeLiftLogError_le_errorUnit` | 主不等式 |
| `mainAmount_sub_add_two_mul_sum_gain` | NumberTheory.PrimeSums.PrimeSumRemainder:407 | thm | 上界の側（A(a) へ） | main − m·rem + 2·Σ_p gain_p·log p = m·#Φ_a·s_main + m·k·Σ_τ s_∞(w(τ))（等式） | 五つの量が全部現れる、ただ一つの等式。左辺の素数の和 s_fin は、main・rem・gain の中で打ち消し、右辺には s_∞ と s_main だけが残る。main と rem が「この形」で定義されている理由にあたる | `chainSize_sub_le`、`weylNormSq_restrictedChain_le` | 主不等式、A(a) |
| `sum_range_jetSize_add_eq` | YoungDiagram.Sizes.RowSize:100 | thm | 上界の側（A(a) へ） | j 本目の図形の、素点 τ の行についての和：Σ_i ( s_∞(主な長さ_i) + 25·log b·余り_i ) = s_∞(一行目の長さ) + (k−1)·s_∞(w(τ)) + 25·log b·( b + a/x₁ + n_j·r^16 ) | 図形の行を、主な長さ（一行目と、次の k−1 行の w(τ)）と余りに分けて数える。chainSize の形が出る | `sum_rowSizeSum_le` | 主不等式、A(a) |
| `CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq` | ThetaLift.PairLifts.PairLiftConjugateNorm:325 | thm | 下界の側（C へ） | σ ごとに定数 c_σ があって、組 p = (ν, z) の持ち上げ φ について log∣σ‖φ‖²∣ = c_σ + r + Σ_τ s_∞(c(τ) − z)、r ≥ −4f（空の行を持つ組では r ≤ 4f） | ②。s_∞ が、階数 1 の持ち上げのノルム（L 値）の大きさとして、等式で現れる | `norm_map_untwistedNormMultiplier_le` | 主不等式、下界 |
| `norm_map_normalizedMainPairReciprocal_one_le` | LowerBound.HeckeValues.MainPairReciprocal:105 | thm |  | （注記なし）The archimedean bound for the reciprocal at the trivial twist. |  | `integral_forms_long_of_targetIndexNorm_le` | 主不等式、下界 |
| `norm_map_untwistedNormMultiplier_le` | LowerBound.HeckeValues.UntwistedPairNorm:119 | thm |  | （注記なし）The bound at infinity for the multiplier of the untwisted main lift. |  | `norm_map_normalizedMainPairReciprocal_one_le` | 主不等式、下界 |
| `_private.New.ThetaLift.PairLifts.PairLiftConjugateNorm.0.New.Data.CriticalPair.exists_common_log_norm_term` | ThetaLift.PairLifts.PairLiftConjugateNorm:279 | thm |  | （注記なし）The additive term common to the logarithms for one embedding, rank and level. |  | `log_norm_map_norm_sq_normalizedPairLift_sub_eq` | 主不等式、下界 |
| `jetSize_rowMainLength_zero_le` | YoungDiagram.Sizes.RowSize:126 | thm |  | （注記なし）Putting the long row and one short row side by side in row zero costs at most `D.rowSizeBoxCost` times the actual short row length at `τ`, in addition to their separate jet sizes. |  | `sum_rowSizeSum_le` | 主不等式、A(a) |

**証明や定義の値の中だけで s_∞ を使う宣言（12）**：`chainSize`（def）、`chainSize_sub_le`（thm）、`directionAmount`（def）、`directionAmount_mem_Icc`（thm）、`integral_forms_long_of_targetIndexNorm_le`（thm）、`rowSizeSum`（def）、`stirlingLevelExcess`（def）、`sum_rowSizeSum_le`（thm）、`translateDatum_mem_conjGrowth`（thm）、`weylNormSq_restrictedChain_le`（thm）、`_private.New.LowerBound.TheoremC.0.New.Data.chainReciprocalArchExponent`（def）、`_private.New.LowerBound.TheoremC.0.New.Data.chainReciprocalExponent_add_sum_le`（thm）

### s_fin（素数の和）：`primeSum`

定義（NumberTheory.PrimeSums.PrimeSums:21）：s_fin(y, τ) = Σ_{1≤ν≤a} Λ_K(ν)·( y/ν − w(−ντ) )₊、Λ_K(ν) = Λ(ν)(1 − χ_K(ν))

**主張に s_fin が現れる宣言（7）**

| 宣言 | 場所 | 種類 | 組 | 主張（式） | 役割 | 直接使う宣言 | 閉包に含む主な定理 |
|---|---:|---:|---:|---:|---:|---:|---:|
| `primeSum_eq_sum_localPrimeSum` | NumberTheory.PrimeSums.PrimeSumBounds:54 | thm | 式についての初等的な評価 | y ≤ a、U ≥ x₁ なら s_fin(y, τ) = Σ_{p<U、素数} 2·s_p(y, τ)·log p | s_fin を素数ごとの和 s_p に分ける。上界（gain の和）と下界（S_p の和）の両方が使う | `sum_localPrimeSumTotal_mul_log_le`、`two_mul_sum_gain_mul_log` | 主不等式、A(a)、下界 |
| `primeSum_le` | NumberTheory.PrimeSums.PrimeSumRemainder:212 | thm | 式についての初等的な評価 | 0 ≤ y ≤ a なら s_fin(y, τ) ≤ 4·y·log x₁ | 和に効くのは ν ≤ x₁ だけ、ということから。次の評価へ | `primeSum_mem_Icc` | 主不等式 |
| `primeSum_mem_Icc` | NumberTheory.PrimeSums.PrimeSumRemainder:229 | thm | 式についての初等的な評価 | 0 ≤ y ≤ a なら 0 ≤ s_fin(y, τ) ≤ y·log b | s_fin は s_∞ よりずっと小さい（log b の係数が 1 対 20）。次の評価へ | `jetSize_sub_primeSum_mem_Icc` | 主不等式 |
| `jetSize_sub_primeSum_mem_Icc` | NumberTheory.PrimeSums.PrimeSumRemainder:239 | thm | 式についての初等的な評価 | y = w(τ) として y·log b ≤ s_∞(y) − s_fin(y, τ) ≤ 25·y·log b | 短い行一本の「大きさ − 整除性」は正で、大きさは y·log b 程度。dir の評価へ | `directionAmount_mem_Icc` | 主不等式 |
| `two_mul_sum_gain_mul_log` | NumberTheory.PrimeSums.PrimeSumRemainder:377 | thm | 上界の側（A(a) へ） | 2·Σ_p gain_p·log p = m·Σ_{τ∈Φ_a} s_fin(a, τ) + m·k·Σ_τ s_fin(w(τ), τ)（p は x₁ 未満で K で分解しない素数） | 求める整除性 gain を素数について足すと、長い行と短い行の素数の和になる。③ の側（素数ごと）と s_fin（素数について足したもの）をつなぐ | `mainAmount_sub_add_two_mul_sum_gain` | 主不等式、A(a) |
| `sum_localPrimeSumTotal_mul_log_le` | NumberTheory.PrimeSums.PrimeSumBounds:101 | thm | 下界の側（C へ） | 素数の有限集合 T について Σ_{p∈T} 2·F(p)·log p ≤ Σ_τ s_fin(w(τ), τ) | ④ が素数ごとに与える S_p = F(p) を足すと、短い行の素数の和で抑えられる。main の整除性の部分がここで出る | `chainReciprocalExponent_add_sum_le` | 主不等式、下界 |
| `sum_aPlaces_primeSum` | NumberTheory.PrimeSums.PrimeSumRemainder:143 | thm | 主不等式の後（GRH へ） | Σ_{τ∈Φ_a} s_fin(a, τ) = a·( #Φ_b·(R_{q₀}(x) − R_{q₀}(x₁)) + #Φ_a·R₁(x₁) ) + a·( #Φ_a·(log x₁ + c₁) + #Φ_b·log(x/x₁)/φ(q₀) ) | a-place の素数の和を、算術級数の素数の和の誤差 R_q と主要部に分ける。相手の素点 −ντ の重さが b か a/x₁ かで、ν の類（mod q₀）による場合分けになる | `totalRemainder_eq` | — |

**証明や定義の値の中だけで s_fin を使う宣言（6）**：`directionAmount`（def）、`directionAmount_mem_Icc`（thm）、`mainAmount_sub_add_two_mul_sum_gain`（thm）、`totalRemainder`（def）、`totalRemainder_eq`（thm）、`_private.New.LowerBound.TheoremC.0.New.Data.chainReciprocalExponent_add_sum_le`（thm）

### s_main（素数の和の期待値）：`mainPrimeSum`

定義（NumberTheory.PrimeSums.PrimeSumRemainder:75）：s_main = a·( log a − (1/f)·Σ_{τ∈Φ} log w(τ) + c₁ )

**主張に s_main が現れる宣言（5）**

| 宣言 | 場所 | 種類 | 組 | 主張（式） | 役割 | 直接使う宣言 | 閉包に含む主な定理 |
|---|---:|---:|---:|---:|---:|---:|---:|
| `jetSize_sub_mainPrimeSum_le` | NumberTheory.PrimeSums.PrimeSumRemainder:307 | thm | 上界の側（A(a) へ） | s_∞(a) − s_main ≤ a·( (1/f)·Σ_τ log w(τ) + log(M·rd_E/2π) ) + 1 + (log a)/2 | 長い行一本の超過。s_∞(a) の log a! と s_main の a·log a が打ち消し、Ω の中の定数 γ − Re L′/L(1, χ_K) と c₁ が打ち消す（スターリングの公式） | `mul_jetSize_sub_mainPrimeSum_sub_le` | 主不等式 |
| `mul_jetSize_sub_mainPrimeSum_sub_le` | NumberTheory.PrimeSums.PrimeSumRemainder:337 | thm | 上界の側（A(a) へ） | m·( s_∞(a) − s_main ) − a·log N ≤ 32·a·log b | 長い行の超過 m 本分を、レベル N が打ち消す。N の大きさはこのために選んである | `card_aPlaces_mul_excess_le` | 主不等式 |
| `card_aPlaces_mul_excess_le` | NumberTheory.PrimeSums.PrimeSumRemainder:366 | thm | 上界の側（A(a) へ） | #Φ_a·( m·(s_∞(a) − s_main) − a·log N ) ≤ 32·f·a·log b | 上を a-place について足したもの | `chainSize_sub_le`、`compositeLiftLogError_le_errorUnit` | 主不等式 |
| `mainAmount_sub_add_two_mul_sum_gain` | NumberTheory.PrimeSums.PrimeSumRemainder:407 | thm | 上界の側（A(a) へ） | main − m·rem + 2·Σ_p gain_p·log p = m·#Φ_a·s_main + m·k·Σ_τ s_∞(w(τ))（等式） | 五つの量が全部現れる、ただ一つの等式。左辺の素数の和 s_fin は、main・rem・gain の中で打ち消し、右辺には s_∞ と s_main だけが残る。main と rem が「この形」で定義されている理由にあたる | `chainSize_sub_le`、`weylNormSq_restrictedChain_le` | 主不等式、A(a) |
| `card_aPlaces_mul_mainPrimeSum` | NumberTheory.PrimeSums.PrimeSumRemainder:172 | thm | 主不等式の後（GRH へ） | #Φ_a·s_main = a·( #Φ_a·(log x₁ + c₁) + #Φ_b·log(x/x₁)/φ(q₀) ) | 期待値 s_main が、a-place の素数の和の主要部に等しいこと。s_main の式（重さの対数の平均）を、尺度 x、x₁ の式に直す | `totalRemainder_eq` | — |

**証明や定義の値の中だけで s_main を使う宣言（5）**：`chainSize_sub_le`（thm）、`stirlingLevelExcess`（def）、`totalRemainder`（def）、`totalRemainder_eq`（thm）、`weylNormSq_restrictedChain_le`（thm）

### dir（一方向分（main = m·k·dir））：`directionAmount`

定義（NumberTheory.PrimeSums.PrimeSums:27）：dir = Σ_{τ∈Φ} ( s_∞(w(τ)) − s_fin(w(τ), τ) )

**主張に dir が現れる宣言（1）**

| 宣言 | 場所 | 種類 | 組 | 主張（式） | 役割 | 直接使う宣言 | 閉包に含む主な定理 |
|---|---:|---:|---:|---:|---:|---:|---:|
| `directionAmount_mem_Icc` | NumberTheory.PrimeSums.PrimeSumRemainder:253 | thm | 式についての初等的な評価 | b·#Φ_a ≤ dir ≤ 25·f·b·log b | dir の大きさ。main の下からの評価へ | `le_mainAmount` | 主不等式 |

**証明や定義の値の中だけで dir を使う宣言（4）**：`le_mainAmount`（thm）、`mainAmount`（def）、`mainAmount_sub_add_two_mul_sum_gain`（thm）、`_private.New.LowerBound.TheoremC.0.New.Data.chainReciprocalExponent_add_sum_le`（thm）

### 量が主張に現れないが、つながりの上にある宣言

| 宣言 | 場所 | 組 | 主張（式） | 役割 | 直接使う宣言 |
|---|---:|---:|---:|---:|---:|
| `primeRemainder_le` | OneSidedBound:31 | 主不等式の後（GRH へ） | R_{q₀}(x) ≤ φ(q₀)·(log b)^6/m + ∣R_{q₀}(x₁)∣ + log b·∣R₁(x₁)∣ | 主不等式と rem の式から出る、素数の和の誤差の片側評価。ここから GRH へ（文書「主不等式からリーマン予想まで」）。主張に五つの量は現れないが、rem の出口 | `eventually_primeRemainder_natCast_le` |
| `norm_padic_untwistedNormMultiplier_mul_norm_sq_le_one` | LowerBound.HeckeValues.UntwistedPairNorm:175 | 下界の側（C へ） | 主な組について、μ·‖φ₁‖² は、すべての ι で整（μ = 整な代数的部分/‖φ₁‖²） | ひねらない持ち上げのノルムの分母を払う数 μ。無限素点の評価（x^33 + 8f − Σ_τ s_∞(w(τ))）は norm_map_untwistedNormMultiplier_le。main の大きさの部分がここで出る | （無い） |
| `norm_padic_normalizedMainPairReciprocal_le` | LowerBound.HeckeValues.MainPairReciprocal:120 | 下界の側（C へ） | 主な組の正規化した逆数 G について、一つの ι とひねりで ∣ι G(ϑ)∣_p ≤ exp(β′ + 2ρ + 2·fin_p·log p) | ④ の側（割り切れ方）。fin_p = Σ_τ s_p(w(τ),τ)。無限素点の側（②）は norm_map_normalizedMainPairReciprocal_one_le | `integral_forms_long_of_targetIndexNorm_le` |
| `norm_padic_normalizedHeckeValueReciprocal_le` | LowerBound.HeckeValues.HeckeValueFactors:207 | 下界の側（C へ） | L 値の積の逆数に当たる数 H_j について、一つの ι とひねりでの評価 | 主な組の G と、分岐した組の比の逆数を掛けたもの | `norm_padic_normalizedLiftVolumeReciprocal_le` |
| `norm_padic_normalizedLiftVolumeReciprocal_le` | LowerBound.SingleLiftVolumeReciprocal:123 | 下界の側（C へ） | 持ち上げ一本の正規化した逆体積 F_j について、∣ι F_j(ϑ)∣_p ≤ exp(d(rβ + k·a′ + 10mρ)) | 射影の分母 β、主な組 a′、分岐した組 ρ。素数について足して丸めると d(E_lift − k·dir) の有限素点の側 | `integral_forms_long_of_targetIndexNorm_le` |
| `norm_map_normalizedLiftVolumeReciprocal_one_le` | LowerBound.SingleLiftVolumeReciprocal:107 | 下界の側（C へ） | ∣σ F_j(1)∣ ≤ exp(d(3fmb·log²b + k·α)) | 持ち上げ一本の、無限素点の側。比較作用素の行列式の大きさと、主な組の分 | `integral_forms_long_of_targetIndexNorm_le` |
| `norm_padic_normalizedChainVolumeReciprocal_le` | LowerBound.ChainVolumeReciprocal:112 | 下界の側（C へ） | 鎖の正規化した逆体積 F について、∣ι F(ψ)∣_p ≤ exp(d·C(m,2)·tρ + m·a) | m 本分を掛けたもの。F(ψ)Z(ψ) = F(1)Z(1)。定理 C の中で、素数について足して、m·k·dir = main になる | `integral_forms_long_of_targetIndexNorm_le` |

注記の無い宣言：`iSup_weylNormSq_compositeLift_le`、`iSup_weylNormSq_restrictedChain_le`、`jetSize_rowMainLength_zero_le`、`normSqAt_projectedPoincare_le`、`normSqAt_projectedPoincare_le_of_iSup_le`、`norm_map_normalizedMainPairReciprocal_one_le`、`norm_map_untwistedNormMultiplier_le`、`_private.New.LowerBound.TheoremC.0.New.Data.chainReciprocalExponent_add_sum_le`、`_private.New.ThetaLift.PairLifts.PairLiftConjugateNorm.0.New.Data.CriticalPair.exists_common_log_norm_term`

