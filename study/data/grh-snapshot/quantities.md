## grh-snapshot：主要な量 main・rem・s_∞・s_fin・s_main の位置づけ

### 量の一覧

| 記号 | 名前 | Lean の定義 | 場所 | 式 | 主張に現れる宣言 | 証明・定義の中だけ |
|---|---:|---:|---:|---:|---:|---:|
| main | 主項 | `mainAmount` | NumberTheory.Size.PrimeSumRemainder:71 | main = m·k·dir = m·k·Σ_{τ∈Φ} ( s_∞(w(τ)) − s_fin(w(τ), τ) ) | 17 | 1 |
| rem | 誤差項 | `totalRemainder` | NumberTheory.Size.PrimeSumRemainder:83 | rem = Σ_{τ∈Φ_a} ( s_fin(a, τ) − s_main ) | 14 | 1 |
| s_∞ | jet の大きさ | `jetSize` | Setting.AdmissibleData:265 | s_∞(j) = log j! + j·log(M/Ω) | 11 | 8 |
| s_fin | 素数の和 | `primeSum` | NumberTheory.PrimeSums:21 | s_fin(y, τ) = Σ_{1≤ν≤a} Λ_K(ν)·( y/ν − w(−ντ) )₊、Λ_K(ν) = Λ(ν)(1 − χ_K(ν)) | 7 | 6 |
| s_main | 素数の和の期待値 | `mainPrimeSum` | NumberTheory.Size.PrimeSumRemainder:76 | s_main = a·( log a − (1/f)·Σ_{τ∈Φ} log w(τ) + c₁ ) | 5 | 3 |
| dir | 一方向分（main = m·k·dir） | `directionAmount` | NumberTheory.PrimeSums:27 | dir = Σ_{τ∈Φ} ( s_∞(w(τ)) − s_fin(w(τ), τ) ) | 6 | 4 |

関係する量（定義の値に、上の量や同じ材料を使うもの）：

| 記号 | Lean の定義 | 場所 | 中身 | 直接使う宣言の数 |
|---|---:|---:|---:|---:|
| s_p(y, τ) | `localPrimeSum` | NumberTheory.Size.LocalPrimeSums:26 | 素数 p ごとの素数の和。s_fin(y, τ) = Σ_p 2·s_p(y, τ)·log p | 16 |
| F(p) = S_p | `localPrimeSumTotal` | NumberTheory.Size.LocalPrimeSums:36 | Σ_τ s_p(w(τ), τ)。素数 p で、短い行の jet に予測される整除性。④ の主張に現れる | 14 |
| gain_p | `gain` | NumberTheory.Size.PrimeLossBounds:36 | m·( Σ_{τ∈Φ_a} s_p(a, τ) + k·F(p) )。鎖 m 本に素数 p で求める整除性。③ の側の主張に現れる | 31 |
| chainSize | `chainSize` | NumberTheory.Size.PrimeSumRemainder:303 | m·( #Φ_a·s_∞(a) + k·Σ_τ s_∞(w(τ)) )。鎖 m 本の大きさの主要部 | 5 |
| rowSizeSum_j | `rowSizeSum` | YoungDiagram.RowSize:98 | j 本目の持ち上げの図形の、行の長さについての s_∞ の和。① を一本の核に当てたときの指数 | 8 |
| R_q(y) | `primeRemainder` | NumberTheory.Zeros.PrimeError:64 | Σ_{n≤y} λ(n)(1/n − 1/y) − log y/φ(q) − c_q。算術級数の素数の和の誤差。rem はこれで書ける | 21 |

### 宣言どうしの依存（全体）

```mermaid
flowchart TD
  subgraph g0["下界の側（C へ）"]
    n0["exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize"]
    n5["exists_hasSmallRatios_heightLe_liftDeterminant_div"]
    n6["heightLe_chainDeterminant_one_div"]
    n7["heightLe_inv_heckeValueProd_div"]
    n8["heightLe_inv_ratio"]
    n9["heightLe_liftDeterminant_ratio"]
    n10["heightLe_norm_normalizedPairLift_sq"]
    n13["integral_forms_long"]
    n35["sum_localPrimeSumTotal_mul_log_le"]
  end
  subgraph g1["上界の側（A(a) へ）"]
    n1["card_aPlaces_mul_excess_le"]
    n3["chainSize_sub_le"]
    n17["jetSize_sub_mainPrimeSum_le"]
    n22["mainAmount_sub_add_two_mul_sum_gain"]
    n23["mul_jetSize_sub_mainPrimeSum_sub_le"]
    n32["span_short_integralRamified_eq_top"]
    n36["sum_range_jetSize_add_eq"]
    n38["two_mul_sum_gain_mul_log"]
    n39["weylNormSq_compositeLift_le"]
    n40["weylNormSq_restrictedChain_le"]
  end
  subgraph g2["主不等式の後（GRH へ）"]
    n2["card_aPlaces_mul_mainPrimeSum"]
    n26["primeRemainder_le"]
    n34["sum_aPlaces_primeSum"]
    n37["totalRemainder_eq"]
  end
  subgraph g3["式についての初等的な評価"]
    n4["directionAmount_mem_Icc"]
    n15["jetSize_le_add"]
    n16["jetSize_mem_Icc"]
    n18["jetSize_sub_primeSum_mem_Icc"]
    n19["jetSize_zero"]
    n20["le_mainAmount"]
    n21["mainAmount_nonneg"]
    n27["primeSum_eq_sum_localPrimeSum"]
    n28["primeSum_le"]
    n29["primeSum_mem_Icc"]
  end
  subgraph g4["注記なし"]
    n11["iSup_weylNormSq_compositeLift_le"]
    n12["iSup_weylNormSq_restrictedChain_le"]
    n14["integral_forms_long_of_signedIndexAtLe"]
    n24["normSqAt_projectedPoincare_le"]
    n25["normSqAt_projectedPoincare_le_of_iSup_le"]
    n30["span_setOf_normSqAt_projectedPoincare_le_eq_top"]
    n31["span_setOf_normSqAt_projectedPoincare_le_eq_top_of_errorUnit"]
    n33["span_short_integralRamified_eq_top_of_errorUnit"]
  end
  subgraph g5["主不等式"]
    n41["star_inequality"]
  end
  n1 --> n23
  n3 --> n1
  n3 --> n22
  n4 --> n18
  n5 --> n9
  n7 --> n8
  n8 --> n10
  n8 --> n35
  n9 --> n7
  n10 --> n0
  n10 --> n15
  n11 --> n39
  n12 --> n40
  n13 --> n14
  n14 --> n5
  n14 --> n6
  n18 --> n16
  n18 --> n29
  n20 --> n4
  n21 --> n20
  n22 --> n38
  n23 --> n17
  n24 --> n39
  n25 --> n24
  n26 --> n37
  n26 --> n41
  n29 --> n28
  n30 --> n24
  n31 --> n30
  n32 --> n30
  n33 --> n31
  n35 --> n27
  n36 --> n19
  n37 --> n2
  n37 --> n34
  n38 --> n27
  n39 --> n40
  n40 --> n3
  n40 --> n15
  n40 --> n16
  n40 --> n36
  n41 --> n14
  n41 --> n21
  n41 --> n30
```

図：矢印 A → B は「A の証明が、B を（間の宣言を通して）使う」。量が主張に現れる宣言と、注記のある宣言だけを節点にした。推移的な辺は省いた。

### main（主項）：`mainAmount`

定義（NumberTheory.Size.PrimeSumRemainder:71）：main = m·k·dir = m·k·Σ_{τ∈Φ} ( s_∞(w(τ)) − s_fin(w(τ), τ) )

**主張に main が現れる宣言（17）**

| 宣言 | 場所 | 種類 | 組 | 主張（式） | 役割 | 直接使う宣言 | 閉包に含む主な定理 |
|---|---:|---:|---:|---:|---:|---:|---:|
| `le_mainAmount` | NumberTheory.Size.PrimeSumRemainder:277 | thm | 式についての初等的な評価 | x⁴·f·a ≤ main | main は誤差の単位 f·a·(log b)^5 よりずっと大きい（x ≥ (log b)^100）。符号の評価へ | `mainAmount_nonneg` | 主不等式 |
| `mainAmount_nonneg` | NumberTheory.Size.PrimeSumRemainder:286 | thm | 式についての初等的な評価 | 0 ≤ main | 主不等式の最後の初等計算が直接使う：族の本数 n ≤ d から n·(main + loss) ≤ d·(main + loss) を出す所 | `star_inequality` | 主不等式 |
| `mainAmount_sub_add_two_mul_sum_gain` | NumberTheory.Size.PrimeSumRemainder:409 | thm | 上界の側（A(a) へ） | main − m·rem + 2·Σ_p gain_p·log p = m·#Φ_a·s_main + m·k·Σ_τ s_∞(w(τ))（等式） | 五つの量が全部現れる、ただ一つの等式。左辺の素数の和 s_fin は、main・rem・gain の中で打ち消し、右辺には s_∞ と s_main だけが残る。main と rem が「この形」で定義されている理由にあたる | `chainSize_sub_le` | 主不等式、A(a) |
| `chainSize_sub_le` | NumberTheory.Size.PrimeSumRemainder:425 | thm | 上界の側（A(a) へ） | chainSize − #Φ_a·a·log N ≤ main − m·rem + 2·Σ_p gain_p·log p + 32·f·a·log b | 大きさの主要部 chainSize（s_∞ だけの式）を、main と rem の形に書き直す。レベル N による節約を引いておく。次の等式と、長い行の超過の評価を合わせる | `weylNormSq_restrictedChain_le` | 主不等式、A(a) |
| `span_short_integralRamified_eq_top` | UpperBound.NormalizedPoincare:123 | thm | 上界の側（A(a) へ） | 源の保型形式は、整で、すべての s、σ で ‖Θ₁ s𝔭φ‖²_σ ≤ exp( main − m·rem + f·a·(log b)^4 ) となる φ で張られる | 定理 A(a)。main と rem が、主不等式の直前で一緒に現れる所 | （無い） | A(a) |
| `weylNormSq_compositeLift_le` | UpperBound.Size.CompositeLiftSize:149 | thm | 上界の側（A(a) へ） | σφ の値のノルム² ≤ e^B なら、合成持ち上げの σ 共役の値のノルム² ≤ exp( B + main − m·rem + 2·Σ_p gain_p·log p + f·a·(log b)^3 ) | 合成持ち上げの大きさ。指数の 2·Σ gain_p·log p は、③ の側の整除性（c_B で割る分）と打ち消して、A(a) の指数になる | `iSup_weylNormSq_compositeLift_le`、`normSqAt_projectedPoincare_le` | 主不等式、A(a) |
| `weylNormSq_restrictedChain_le` | UpperBound.Size.CompositeLiftSize:93 | thm | 上界の側（A(a) へ） | 制限した鎖について、同じ形の評価：指数は B + main − m·rem + 2·Σ_p gain_p·log p + f·a·(log b)^3 | 鎖の値を核の積の有限和に展開し、一本ずつ ① で抑えて足す。s_∞ はここで ① の指数（rowSizeSum）から入る | `iSup_weylNormSq_restrictedChain_le`、`weylNormSq_compositeLift_le` | 主不等式、A(a) |
| `heightLe_chainDeterminant_one_div` | LowerBound.Twist.LongForms:184 | thm | 下界の側（C へ） | （上を仮定して）鎖の体積の比 Z(1)/Z(ϑ_ι) の高さ ≤ d·( b + f·a·(log b)^4 − main ) | m 本分を足して、m·k·dir = main になる | `integral_forms_long_of_signedIndexAtLe` | 主不等式、下界 |
| `integral_forms_long` | LowerBound.Twist.LongForms:266 | thm | 下界の側（C へ） | 一次独立な族（本数 n ≥ (1 − 4/b²)·d、余体積 ≤ c、指数 ≤ δ）について c + 2δ ≥ d·( main − 3·f·a·(log b)^4 ) | 定理 C。main が下界として現れる。rem は現れない | （無い） | 下界 |
| `integral_forms_long_of_signedIndexAtLe` | LowerBound.Twist.LongForms:221 | thm |  | （注記なし）Theorem C with a signed local index. |  | `integral_forms_long`、`star_inequality` | 主不等式、下界 |
| `span_short_integralRamified_eq_top_of_errorUnit` | UpperBound.NormalizedPoincare:144 | thm |  | （注記なし）The rounded form of `span_short_integralRamified_eq_top` bounds the normalized lifts by the main amount minus the remainder plus `D.f * D.a * D.logB ^ 4`. |  | （無い） | — |
| `normSqAt_projectedPoincare_le` | UpperBound.ProjectedPoincareNorm:42 | thm |  | （注記なし）For a ramified source form bounded pointwise by `exp B` after applying `σ`, the squared norm of its projected lift is bounded by the main term, the prime gains, and the errors from the source, chain, and projection. |  | `normSqAt_projectedPoincare_le_of_iSup_le`、`span_setOf_normSqAt_projectedPoincare_le_eq_top` | 主不等式、A(a) |
| `normSqAt_projectedPoincare_le_of_iSup_le` | UpperBound.ProjectedPoincareNorm:79 | thm |  | （注記なし）The projected lift bound with the size assumption stated as an extended supremum. |  | （無い） | — |
| `iSup_weylNormSq_restrictedChain_le` | UpperBound.Size.CompositeLiftSize:138 | thm |  | （注記なし）The supremum bound after combining the restricted chains for a weak chain datum. |  | （無い） | — |
| `iSup_weylNormSq_compositeLift_le` | UpperBound.Size.CompositeLiftSize:169 | thm |  | （注記なし）The supremum bound for the composite lift with a chain datum for the trivial twist. |  | （無い） | — |
| `span_setOf_normSqAt_projectedPoincare_le_eq_top` | UpperBound.TheoremASpanning:24 | thm |  | （注記なし）The integral ramified forms whose projected lifts satisfy the squared norm bound for every translate and complex conjugate span the ramified source when `exp B` covers the short-basis threshold. |  | `span_setOf_normSqAt_projectedPoincare_le_eq_top_of_errorUnit`、`span_short_integralRamified_eq_top`、`star_inequality` | 主不等式、A(a) |
| `span_setOf_normSqAt_projectedPoincare_le_eq_top_of_errorUnit` | UpperBound.TheoremASpanning:41 | thm |  | （注記なし）The projected short spanning bound with the source threshold rounded by `D.errorUnit`. |  | `span_short_integralRamified_eq_top_of_errorUnit` | — |

**証明や定義の値の中だけで main を使う宣言（1）**：`star_inequality`（thm）

### rem（誤差項）：`totalRemainder`

定義（NumberTheory.Size.PrimeSumRemainder:83）：rem = Σ_{τ∈Φ_a} ( s_fin(a, τ) − s_main )

**主張に rem が現れる宣言（14）**

| 宣言 | 場所 | 種類 | 組 | 主張（式） | 役割 | 直接使う宣言 | 閉包に含む主な定理 |
|---|---:|---:|---:|---:|---:|---:|---:|
| `mainAmount_sub_add_two_mul_sum_gain` | NumberTheory.Size.PrimeSumRemainder:409 | thm | 上界の側（A(a) へ） | main − m·rem + 2·Σ_p gain_p·log p = m·#Φ_a·s_main + m·k·Σ_τ s_∞(w(τ))（等式） | 五つの量が全部現れる、ただ一つの等式。左辺の素数の和 s_fin は、main・rem・gain の中で打ち消し、右辺には s_∞ と s_main だけが残る。main と rem が「この形」で定義されている理由にあたる | `chainSize_sub_le` | 主不等式、A(a) |
| `chainSize_sub_le` | NumberTheory.Size.PrimeSumRemainder:425 | thm | 上界の側（A(a) へ） | chainSize − #Φ_a·a·log N ≤ main − m·rem + 2·Σ_p gain_p·log p + 32·f·a·log b | 大きさの主要部 chainSize（s_∞ だけの式）を、main と rem の形に書き直す。レベル N による節約を引いておく。次の等式と、長い行の超過の評価を合わせる | `weylNormSq_restrictedChain_le` | 主不等式、A(a) |
| `span_short_integralRamified_eq_top` | UpperBound.NormalizedPoincare:123 | thm | 上界の側（A(a) へ） | 源の保型形式は、整で、すべての s、σ で ‖Θ₁ s𝔭φ‖²_σ ≤ exp( main − m·rem + f·a·(log b)^4 ) となる φ で張られる | 定理 A(a)。main と rem が、主不等式の直前で一緒に現れる所 | （無い） | A(a) |
| `weylNormSq_compositeLift_le` | UpperBound.Size.CompositeLiftSize:149 | thm | 上界の側（A(a) へ） | σφ の値のノルム² ≤ e^B なら、合成持ち上げの σ 共役の値のノルム² ≤ exp( B + main − m·rem + 2·Σ_p gain_p·log p + f·a·(log b)^3 ) | 合成持ち上げの大きさ。指数の 2·Σ gain_p·log p は、③ の側の整除性（c_B で割る分）と打ち消して、A(a) の指数になる | `iSup_weylNormSq_compositeLift_le`、`normSqAt_projectedPoincare_le` | 主不等式、A(a) |
| `weylNormSq_restrictedChain_le` | UpperBound.Size.CompositeLiftSize:93 | thm | 上界の側（A(a) へ） | 制限した鎖について、同じ形の評価：指数は B + main − m·rem + 2·Σ_p gain_p·log p + f·a·(log b)^3 | 鎖の値を核の積の有限和に展開し、一本ずつ ① で抑えて足す。s_∞ はここで ① の指数（rowSizeSum）から入る | `iSup_weylNormSq_restrictedChain_le`、`weylNormSq_compositeLift_le` | 主不等式、A(a) |
| `star_inequality` | MainInequality:96 | thm | 主不等式 | m·rem ≤ f·a·(log b)^5 | 主不等式。A(a) の上界（main − m·rem を含む）と C の下界（main を含む）を比べて、main が消える | `primeRemainder_le` | 主不等式 |
| `totalRemainder_eq` | NumberTheory.Size.PrimeSumRemainder:187 | thm | 主不等式の後（GRH へ） | rem = a·( #Φ_b·(R_{q₀}(x) − R_{q₀}(x₁)) + #Φ_a·R₁(x₁) ) | rem を、算術級数の素数の和の誤差 R_q で書く。上の二つの差。主不等式を R_{q₀}(x) の片側評価に直すのに使う。主不等式の証明（閉包）には入らない | `primeRemainder_le` | — |
| `span_short_integralRamified_eq_top_of_errorUnit` | UpperBound.NormalizedPoincare:144 | thm |  | （注記なし）The rounded form of `span_short_integralRamified_eq_top` bounds the normalized lifts by the main amount minus the remainder plus `D.f * D.a * D.logB ^ 4`. |  | （無い） | — |
| `normSqAt_projectedPoincare_le` | UpperBound.ProjectedPoincareNorm:42 | thm |  | （注記なし）For a ramified source form bounded pointwise by `exp B` after applying `σ`, the squared norm of its projected lift is bounded by the main term, the prime gains, and the errors from the source, chain, and projection. |  | `normSqAt_projectedPoincare_le_of_iSup_le`、`span_setOf_normSqAt_projectedPoincare_le_eq_top` | 主不等式、A(a) |
| `normSqAt_projectedPoincare_le_of_iSup_le` | UpperBound.ProjectedPoincareNorm:79 | thm |  | （注記なし）The projected lift bound with the size assumption stated as an extended supremum. |  | （無い） | — |
| `iSup_weylNormSq_restrictedChain_le` | UpperBound.Size.CompositeLiftSize:138 | thm |  | （注記なし）The supremum bound after combining the restricted chains for a weak chain datum. |  | （無い） | — |
| `iSup_weylNormSq_compositeLift_le` | UpperBound.Size.CompositeLiftSize:169 | thm |  | （注記なし）The supremum bound for the composite lift with a chain datum for the trivial twist. |  | （無い） | — |
| `span_setOf_normSqAt_projectedPoincare_le_eq_top` | UpperBound.TheoremASpanning:24 | thm |  | （注記なし）The integral ramified forms whose projected lifts satisfy the squared norm bound for every translate and complex conjugate span the ramified source when `exp B` covers the short-basis threshold. |  | `span_setOf_normSqAt_projectedPoincare_le_eq_top_of_errorUnit`、`span_short_integralRamified_eq_top`、`star_inequality` | 主不等式、A(a) |
| `span_setOf_normSqAt_projectedPoincare_le_eq_top_of_errorUnit` | UpperBound.TheoremASpanning:41 | thm |  | （注記なし）The projected short spanning bound with the source threshold rounded by `D.errorUnit`. |  | `span_short_integralRamified_eq_top_of_errorUnit` | — |

**証明や定義の値の中だけで rem を使う宣言（1）**：`primeRemainder_le`（thm）

### s_∞（jet の大きさ）：`jetSize`

定義（Setting.AdmissibleData:265）：s_∞(j) = log j! + j·log(M/Ω)

**主張に s_∞ が現れる宣言（11）**

| 宣言 | 場所 | 種類 | 組 | 主張（式） | 役割 | 直接使う宣言 | 閉包に含む主な定理 |
|---|---:|---:|---:|---:|---:|---:|---:|
| `jetSize_mem_Icc` | NumberTheory.Fields.FieldSizes.ArithmeticScaleBounds:100 | thm | 式についての初等的な評価 | 自然数 y ≤ a について 20·y·log b ≤ s_∞(y) ≤ 25·y·log b | s_∞ の大きさの目安。M = p₀p₁ が b¹⁰〜b¹¹ の大きさであることから。main の下からの評価と、行の余りの費用の見積もりに使う | `jetSize_sub_primeSum_mem_Icc`、`sum_rowSizeSum_le` | 主不等式、A(a) |
| `jetSize_le_add` | NumberTheory.Fields.FieldSizes.JetSizeBound:23 | thm | 式についての初等的な評価 | l ≤ r + e なら s_∞(l) ≤ s_∞(r) + e·( log(r+e+1) + log(M/Ω) ) | 行の長さが少しずれたときの s_∞ の変化。上界では行の余り（slack）の費用、下界では主な組の行の長さ ℓ_τ ≥ w(τ) を w(τ) に直す所（② を高さにする定理）で使う。上界と下界の両方が使う数少ない補題 | `heightLe_norm_normalizedPairLift_sq`、`sum_rowSizeSum_le` | 主不等式、A(a)、下界 |
| `jetSize_sub_primeSum_mem_Icc` | NumberTheory.Size.PrimeSumRemainder:243 | thm | 式についての初等的な評価 | y = w(τ) として y·log b ≤ s_∞(y) − s_fin(y, τ) ≤ 25·y·log b | 短い行一本の「大きさ − 整除性」は正で、大きさは y·log b 程度。dir の評価へ | `directionAmount_mem_Icc` | 主不等式 |
| `jetSize_zero` | YoungDiagram.RowSize:105 | thm | 式についての初等的な評価 | s_∞(0) = 0 | 行の長さ 0 の行は大きさに寄与しない。行ごとの和の計算で使う | `sum_range_jetSize_add_eq`、`sum_rowSizeSum_le` | 主不等式、A(a) |
| `jetSize_sub_mainPrimeSum_le` | NumberTheory.Size.PrimeSumRemainder:309 | thm | 上界の側（A(a) へ） | s_∞(a) − s_main ≤ a·( (1/f)·Σ_τ log w(τ) + log(M·rd_E/2π) ) + 1 + (log a)/2 | 長い行一本の超過。s_∞(a) の log a! と s_main の a·log a が打ち消し、Ω の中の定数 γ − Re L′/L(1, χ_K) と c₁ が打ち消す（スターリングの公式） | `mul_jetSize_sub_mainPrimeSum_sub_le` | 主不等式、A(a) |
| `mul_jetSize_sub_mainPrimeSum_sub_le` | NumberTheory.Size.PrimeSumRemainder:339 | thm | 上界の側（A(a) へ） | m·( s_∞(a) − s_main ) − a·log N ≤ 32·a·log b | 長い行の超過 m 本分を、レベル N が打ち消す。N の大きさはこのために選んである | `card_aPlaces_mul_excess_le` | 主不等式、A(a) |
| `card_aPlaces_mul_excess_le` | NumberTheory.Size.PrimeSumRemainder:368 | thm | 上界の側（A(a) へ） | #Φ_a·( m·(s_∞(a) − s_main) − a·log N ) ≤ 32·f·a·log b | 上を a-place について足したもの | `chainSize_sub_le` | 主不等式、A(a) |
| `mainAmount_sub_add_two_mul_sum_gain` | NumberTheory.Size.PrimeSumRemainder:409 | thm | 上界の側（A(a) へ） | main − m·rem + 2·Σ_p gain_p·log p = m·#Φ_a·s_main + m·k·Σ_τ s_∞(w(τ))（等式） | 五つの量が全部現れる、ただ一つの等式。左辺の素数の和 s_fin は、main・rem・gain の中で打ち消し、右辺には s_∞ と s_main だけが残る。main と rem が「この形」で定義されている理由にあたる | `chainSize_sub_le` | 主不等式、A(a) |
| `sum_range_jetSize_add_eq` | YoungDiagram.RowSize:107 | thm | 上界の側（A(a) へ） | j 本目の図形の、素点 τ の行についての和：Σ_i ( s_∞(主な長さ_i) + 25·log b·余り_i ) = s_∞(一行目の長さ) + (k−1)·s_∞(w(τ)) + 25·log b·( b + a/x₁ + n_j·r^16 ) | 図形の行を、主な長さ（一行目と、次の k−1 行の w(τ)）と余りに分けて数える。chainSize の形が出る | `sum_rowSizeSum_le` | 主不等式、A(a) |
| `heightLe_norm_normalizedPairLift_sq` | LowerBound.HeckeValues.LiftHeights:91 | thm | 下界の側（C へ） | 主な組について、‖φ₁‖² の高さ ≤ budget − Σ_τ s_∞(w(τ)) | ② を高さの評価にする。main の大きさの部分がここで出る | `heightLe_inv_ratio` | 主不等式、下界 |
| `CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize` | ThetaLift.HeckeValues.PairLiftConjugateNorm:277 | thm | 下界の側（C へ） | σ ごとに定数 c_σ があって、組 p = (ν, z) の持ち上げ φ について log∣σ‖φ‖²∣ = c_σ + r + Σ_τ s_∞(c(τ) − z)、r ≥ −4f（空の行を持つ組では r ≤ 4f） | ②。s_∞ が、階数 1 の持ち上げのノルム（L 値）の大きさとして、等式で現れる | `heightLe_norm_normalizedPairLift_sq` | 主不等式、下界 |

**証明や定義の値の中だけで s_∞ を使う宣言（8）**：`chainSize`（def）、`chainSize_sub_le`（thm）、`directionAmount`（def）、`directionAmount_mem_Icc`（thm）、`heightLe_inv_ratio`（thm）、`rowSizeSum`（def）、`sum_rowSizeSum_le`（thm）、`translateDatum_mem_conjGrowth`（thm）

### s_fin（素数の和）：`primeSum`

定義（NumberTheory.PrimeSums:21）：s_fin(y, τ) = Σ_{1≤ν≤a} Λ_K(ν)·( y/ν − w(−ντ) )₊、Λ_K(ν) = Λ(ν)(1 − χ_K(ν))

**主張に s_fin が現れる宣言（7）**

| 宣言 | 場所 | 種類 | 組 | 主張（式） | 役割 | 直接使う宣言 | 閉包に含む主な定理 |
|---|---:|---:|---:|---:|---:|---:|---:|
| `primeSum_eq_sum_localPrimeSum` | NumberTheory.Size.PrimeSumBounds:53 | thm | 式についての初等的な評価 | y ≤ a、U ≥ x₁ なら s_fin(y, τ) = Σ_{p<U、素数} 2·s_p(y, τ)·log p | s_fin を素数ごとの和 s_p に分ける。上界（gain の和）と下界（S_p の和）の両方が使う | `sum_localPrimeSumTotal_mul_log_le`、`two_mul_sum_gain_mul_log` | 主不等式、A(a)、下界 |
| `primeSum_le` | NumberTheory.Size.PrimeSumRemainder:216 | thm | 式についての初等的な評価 | 0 ≤ y ≤ a なら s_fin(y, τ) ≤ 4·y·log x₁ | 和に効くのは ν ≤ x₁ だけ、ということから。次の評価へ | `primeSum_mem_Icc` | 主不等式 |
| `primeSum_mem_Icc` | NumberTheory.Size.PrimeSumRemainder:233 | thm | 式についての初等的な評価 | 0 ≤ y ≤ a なら 0 ≤ s_fin(y, τ) ≤ y·log b | s_fin は s_∞ よりずっと小さい（log b の係数が 1 対 20）。次の評価へ | `jetSize_sub_primeSum_mem_Icc` | 主不等式 |
| `jetSize_sub_primeSum_mem_Icc` | NumberTheory.Size.PrimeSumRemainder:243 | thm | 式についての初等的な評価 | y = w(τ) として y·log b ≤ s_∞(y) − s_fin(y, τ) ≤ 25·y·log b | 短い行一本の「大きさ − 整除性」は正で、大きさは y·log b 程度。dir の評価へ | `directionAmount_mem_Icc` | 主不等式 |
| `two_mul_sum_gain_mul_log` | NumberTheory.Size.PrimeSumRemainder:379 | thm | 上界の側（A(a) へ） | 2·Σ_p gain_p·log p = m·Σ_{τ∈Φ_a} s_fin(a, τ) + m·k·Σ_τ s_fin(w(τ), τ)（p は x₁ 未満で K で分解しない素数） | 求める整除性 gain を素数について足すと、長い行と短い行の素数の和になる。③ の側（素数ごと）と s_fin（素数について足したもの）をつなぐ | `mainAmount_sub_add_two_mul_sum_gain` | 主不等式、A(a) |
| `sum_localPrimeSumTotal_mul_log_le` | NumberTheory.Size.PrimeSumBounds:100 | thm | 下界の側（C へ） | 素数の有限集合 T について Σ_{p∈T} 2·F(p)·log p ≤ Σ_τ s_fin(w(τ), τ) | ④ が素数ごとに与える S_p = F(p) を足すと、短い行の素数の和で抑えられる。main の整除性の部分がここで出る | `heightLe_inv_ratio` | 主不等式、下界 |
| `sum_aPlaces_primeSum` | NumberTheory.Size.PrimeSumRemainder:144 | thm | 主不等式の後（GRH へ） | Σ_{τ∈Φ_a} s_fin(a, τ) = a·( #Φ_b·(R_{q₀}(x) − R_{q₀}(x₁)) + #Φ_a·R₁(x₁) ) + a·( #Φ_a·(log x₁ + c₁) + #Φ_b·log(x/x₁)/φ(q₀) ) | a-place の素数の和を、算術級数の素数の和の誤差 R_q と主要部に分ける。相手の素点 −ντ の重さが b か a/x₁ かで、ν の類（mod q₀）による場合分けになる | `totalRemainder_eq` | — |

**証明や定義の値の中だけで s_fin を使う宣言（6）**：`directionAmount`（def）、`directionAmount_mem_Icc`（thm）、`heightLe_inv_ratio`（thm）、`mainAmount_sub_add_two_mul_sum_gain`（thm）、`totalRemainder`（def）、`totalRemainder_eq`（thm）

### s_main（素数の和の期待値）：`mainPrimeSum`

定義（NumberTheory.Size.PrimeSumRemainder:76）：s_main = a·( log a − (1/f)·Σ_{τ∈Φ} log w(τ) + c₁ )

**主張に s_main が現れる宣言（5）**

| 宣言 | 場所 | 種類 | 組 | 主張（式） | 役割 | 直接使う宣言 | 閉包に含む主な定理 |
|---|---:|---:|---:|---:|---:|---:|---:|
| `jetSize_sub_mainPrimeSum_le` | NumberTheory.Size.PrimeSumRemainder:309 | thm | 上界の側（A(a) へ） | s_∞(a) − s_main ≤ a·( (1/f)·Σ_τ log w(τ) + log(M·rd_E/2π) ) + 1 + (log a)/2 | 長い行一本の超過。s_∞(a) の log a! と s_main の a·log a が打ち消し、Ω の中の定数 γ − Re L′/L(1, χ_K) と c₁ が打ち消す（スターリングの公式） | `mul_jetSize_sub_mainPrimeSum_sub_le` | 主不等式、A(a) |
| `mul_jetSize_sub_mainPrimeSum_sub_le` | NumberTheory.Size.PrimeSumRemainder:339 | thm | 上界の側（A(a) へ） | m·( s_∞(a) − s_main ) − a·log N ≤ 32·a·log b | 長い行の超過 m 本分を、レベル N が打ち消す。N の大きさはこのために選んである | `card_aPlaces_mul_excess_le` | 主不等式、A(a) |
| `card_aPlaces_mul_excess_le` | NumberTheory.Size.PrimeSumRemainder:368 | thm | 上界の側（A(a) へ） | #Φ_a·( m·(s_∞(a) − s_main) − a·log N ) ≤ 32·f·a·log b | 上を a-place について足したもの | `chainSize_sub_le` | 主不等式、A(a) |
| `mainAmount_sub_add_two_mul_sum_gain` | NumberTheory.Size.PrimeSumRemainder:409 | thm | 上界の側（A(a) へ） | main − m·rem + 2·Σ_p gain_p·log p = m·#Φ_a·s_main + m·k·Σ_τ s_∞(w(τ))（等式） | 五つの量が全部現れる、ただ一つの等式。左辺の素数の和 s_fin は、main・rem・gain の中で打ち消し、右辺には s_∞ と s_main だけが残る。main と rem が「この形」で定義されている理由にあたる | `chainSize_sub_le` | 主不等式、A(a) |
| `card_aPlaces_mul_mainPrimeSum` | NumberTheory.Size.PrimeSumRemainder:173 | thm | 主不等式の後（GRH へ） | #Φ_a·s_main = a·( #Φ_a·(log x₁ + c₁) + #Φ_b·log(x/x₁)/φ(q₀) ) | 期待値 s_main が、a-place の素数の和の主要部に等しいこと。s_main の式（重さの対数の平均）を、尺度 x、x₁ の式に直す | `totalRemainder_eq` | — |

**証明や定義の値の中だけで s_main を使う宣言（3）**：`chainSize_sub_le`（thm）、`totalRemainder`（def）、`totalRemainder_eq`（thm）

### dir（一方向分（main = m·k·dir））：`directionAmount`

定義（NumberTheory.PrimeSums:27）：dir = Σ_{τ∈Φ} ( s_∞(w(τ)) − s_fin(w(τ), τ) )

**主張に dir が現れる宣言（6）**

| 宣言 | 場所 | 種類 | 組 | 主張（式） | 役割 | 直接使う宣言 | 閉包に含む主な定理 |
|---|---:|---:|---:|---:|---:|---:|---:|
| `directionAmount_mem_Icc` | NumberTheory.Size.PrimeSumRemainder:257 | thm | 式についての初等的な評価 | b·#Φ_a ≤ dir ≤ 25·f·b·log b | dir の大きさ。main の下からの評価へ | `le_mainAmount` | 主不等式 |
| `heightLe_liftDeterminant_ratio` | LowerBound.ComparisonHeights.LiftVolumeHeight:784 | thm | 下界の側（C へ） | 一本の持ち上げの体積の比 Z_j(1)/Z_j(ϑ_ι^j) の高さ ≤ d·k·( log b·budget − dir ) | dir が d 倍になる | `exists_hasSmallRatios_heightLe_liftDeterminant_div` | 主不等式、下界 |
| `heightLe_inv_heckeValueProd_div` | LowerBound.HeckeValues.HeckeRatioHeightBounds:1175 | thm | 下界の側（C へ） | L 値の積の比の逆数の族の高さ ≤ 10·m·x₁ + k·(6·budget − dir) | dir が k 倍になる | `heightLe_liftDeterminant_ratio` | 主不等式、下界 |
| `heightLe_inv_ratio` | LowerBound.HeckeValues.HeckeRatioHeightBounds:931 | thm | 下界の側（C へ） | 主な組の L 値の比の逆数の族の高さ ≤ 6·budget − dir | ② と ④ を合わせて、dir（短い行の「大きさ − 整除性」）を一つの組について出す | `heightLe_inv_heckeValueProd_div` | 主不等式、下界 |
| `exists_hasSmallRatios_heightLe_liftDeterminant_div` | LowerBound.Twist.LongForms:147 | thm | 下界の側（C へ） | 良いひねりの族があって、Z_j(1)/Z_j(ϑ_ι^j) の高さ ≤ d·( f·a·(log b)^4/m − k·dir ) | 良いひねりの族に当てはめた形 | `integral_forms_long_of_signedIndexAtLe` | 主不等式、下界 |
| `heightLe_chainDeterminant_one_div` | LowerBound.Twist.LongForms:184 | thm | 下界の側（C へ） | （上を仮定して）鎖の体積の比 Z(1)/Z(ϑ_ι) の高さ ≤ d·( b + f·a·(log b)^4 − main ) | m 本分を足して、m·k·dir = main になる | `integral_forms_long_of_signedIndexAtLe` | 主不等式、下界 |

**証明や定義の値の中だけで dir を使う宣言（4）**：`integral_forms_long_of_signedIndexAtLe`（thm）、`le_mainAmount`（thm）、`mainAmount`（def）、`mainAmount_sub_add_two_mul_sum_gain`（thm）

### 量が主張に現れないが、つながりの上にある宣言

| 宣言 | 場所 | 組 | 主張（式） | 役割 | 直接使う宣言 |
|---|---:|---:|---:|---:|---:|
| `primeRemainder_le` | OneSidedBound:31 | 主不等式の後（GRH へ） | R_{q₀}(x) ≤ φ(q₀)·(log b)^6/m + ∣R_{q₀}(x₁)∣ + log b·∣R₁(x₁)∣ | 主不等式と rem の式から出る、素数の和の誤差の片側評価。ここから GRH へ（文書「主不等式からリーマン予想まで」）。主張に五つの量は現れないが、rem の出口 | `eventually_primeRemainder_natCast_le` |

注記の無い宣言：`iSup_weylNormSq_compositeLift_le`、`iSup_weylNormSq_restrictedChain_le`、`integral_forms_long_of_signedIndexAtLe`、`normSqAt_projectedPoincare_le`、`normSqAt_projectedPoincare_le_of_iSup_le`、`span_setOf_normSqAt_projectedPoincare_le_eq_top`、`span_setOf_normSqAt_projectedPoincare_le_eq_top_of_errorUnit`、`span_short_integralRamified_eq_top_of_errorUnit`

