## grh

主不等式 `New.star_inequality`（`New/Reduction/MainInequality.lean:87`）：m·rem ≤ fa(log b)⁵。

- 上界の不等式は**一つの宣言になっていない**。主不等式の証明の中で、A(a) `span_short_integralRamified_eq_top`（短い形式が張る）、A(b) `indexLe_normalizedPoincare`（指数）、B `enough_forms`（十分な数の形式）を組み合わせ、族を選び（Mathlib の `exists_fun_fin_finrank_span_eq`）、余体積と指数に直す（`TwistedLattice.covolumeLe_of_normSqAt_le`、`TwistedLattice.IndexLe.mono`）。
- 下界の不等式は `New.Data.integral_forms_long`（`New/Determinant/Twist/LongForms.lean:214`）：一次独立な族 y が n ≥ (1−4/b²)d、指数 ≤ δ、余体積 ≤ c を満たせば d(main − 3L) ≤ c + 2δ。
- 比べると main が消える。足りない次元の分 n(main+L) ≤ d(main+L) に main ≥ 0（`mainAmount_nonneg`）を使う。この段だけが使う宣言の多くは、その証明（素数の和の粗い評価）。

上界・下界の不等式の中には入らない。上界の側は下界の根を使わず、下界の側も上界の根を使わない

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。）

### 主不等式が直接使う定理

| 定理 | モジュール | 役割 |
|---|---:|---:|
| `New.CMType.toIsCMField` | Lib.Adelic.Adeles.Basic | 共有（上界・下界） |
| `New.CMType.toNumberField` | Lib.Adelic.Adeles.Basic | 共有（上界・下界） |
| `New.Data.HasLogBound.pos` | New.Reduction.Data.Magnitudes | 共有（上界・下界） |
| `New.Data.enough_forms` | New.Reduction.ShortAndEnough | 上界の根 |
| `New.Data.hasGap_signsY_paramW` | New.UpperBound.Objects.Rows | 共有（上界・下界） |
| `New.Data.hasLogBound_add` | New.Reduction.Data.Magnitudes | 共有（上界・下界） |
| `New.Data.hasLogBound_f` | New.Reduction.Data.Magnitudes | 共有（上界・下界） |
| `New.Data.hasLogBound_mul` | New.Reduction.Data.Magnitudes | 共有（上界・下界） |
| `New.Data.indexLe_normalizedPoincare` | New.Reduction.ShortAndEnough | 上界の根 |
| `New.Data.integral_forms_long` | New.Determinant.Twist.LongForms | 下界の根 |
| `New.Data.le_constantBound` | New.Reduction.Data.Magnitudes | 共有（上界・下界） |
| `New.Data.le_of_hasLogBound` | New.Reduction.Data.Magnitudes | 共有（上界・下界） |
| `New.Data.mainAmount_nonneg` | New.Reduction.PrimeSums | 推論の段だけ |
| `New.Data.normSqAt_targetLattice` | New.Reduction.IntegralTargetForms | 共有（下界） |
| `New.Data.scale_inequalities` | New.Reduction.Data.Magnitudes | 共有（上界・下界） |
| `New.Data.span_short_integralRamified_eq_top` | New.Reduction.ShortAndEnough | 上界の根 |
| `New.TwistedLattice.IndexLe.mono` | New.Reduction.Lattices.TwistedLattice | 推論の段だけ |
| `New.TwistedLattice.covolumeLe_of_normSqAt_le` | New.Reduction.Lattices.TwistedLattice | 共有（下界） |
| `New.isIntegral_rat` | Lib.Adelic.Adeles.Basic | 共有（上界・下界） |

### 推論の段だけが使う宣言（上界・下界の閉包の外）

| 宣言 | モジュール | 種類 | 使う（この中の） |
|---|---:|---:|---:|
| `New.Data.card_aPlaces` | New.Reduction.PrimeSums | thm | `Parameters.card_placeClass_eq_one_eq_towerDeg` |
| `New.Data.directionAmount_mem_Icc` | New.Reduction.PrimeSums | thm | `card_aPlaces`、`jetSize_sub_primeSum_mem_Icc`、`towerDeg_le_card_bPlaces_mul` |
| `New.Data.jetSize_sub_primeSum_mem_Icc` | New.Reduction.PrimeSums | thm | `primeSum_mem_Icc` |
| `New.Data.lambdaKResidueClass_mul_posPart_le_ite` | New.Reduction.PrimeSums | thm | `lambdaKResidueClass_le_two_mul_vonMangoldt` |
| `New.Data.le_mainAmount` | New.Reduction.PrimeSums | thm | `card_aPlaces`、`directionAmount_mem_Icc` |
| `New.Data.mainAmount_nonneg` | New.Reduction.PrimeSums | thm | `le_mainAmount` |
| `New.Data.primeSum_le` | New.Reduction.PrimeSums | thm | `lambdaKResidueClass_mul_posPart_le_ite`、`sum_vonMangoldt_div_le` |
| `New.Data.primeSum_mem_Icc` | New.Reduction.PrimeSums | thm | `primeSum_le`、`lambdaKResidueClass_nonneg` |
| `New.Data.towerDeg_le_card_bPlaces_mul` | New.Reduction.Data.AdmissibleData | thm | — |
| `New.Parameters.card_placeClass_eq_one_eq_towerDeg` | New.Reduction.Data.FieldsAndPlaces | thm | — |
| `New.TwistedLattice.IndexLe.mono` | New.Reduction.Lattices.TwistedLattice | thm | — |
| `New.lambdaKResidueClass_le_two_mul_vonMangoldt` | New.Reduction.Zeros.PrimeError | thm | `one_sub_chiK_mem_Icc` |
| `New.lambdaKResidueClass_nonneg` | New.Reduction.Zeros.PrimeError | thm | `one_sub_chiK_mem_Icc` |
| `New.one_sub_chiK_mem_Icc` | New.Reduction.Zeros.PrimeError | thm | — |
| `New.star_inequality` | New.Reduction.MainInequality | thm | `mainAmount_nonneg`、`TwistedLattice.IndexLe.mono` |
| `New.sum_vonMangoldt_div_le` | New.Reduction.Zeros.PrimeError | thm | — |

### 図

主不等式（二重枠）から、上界の根・下界の根（台形）と、推論の段だけが使う補題へ。尺度の比較（`le_of_hasLogBound` など）とインスタンスは省いた（上の表にはある）。

```mermaid
flowchart TD
  n0["card_aPlaces"]
  n1["directionAmount_mem_Icc"]
  n2[/"enough_forms"/]
  n3["exp_logB"]
  n4["hasGap_signsY_paramW"]
  n5[/"indexLe_normalizedPoincare"/]
  n6[\"integral_forms_long"\]
  n7["jetSize_mem_Icc"]
  n8["jetSize_sub_primeSum_mem_Icc"]
  n9["lambdaKResidueClass_mul_posPart_le_ite"]
  n10["le_mainAmount"]
  n11["mainAmount_nonneg"]
  n12["normSqAt_targetLattice"]
  n13["primeSum_le"]
  n14["primeSum_mem_Icc"]
  n15[/"span_short_integralRamified_eq_top"/]
  n16["towerDeg_le_card_bPlaces_mul"]
  n17["weight_eq"]
  n18["weight_le_b"]
  n19["weight_mem_Icc"]
  n20["Parameters.card_placeClass_eq_one_eq_towerDeg"]
  n21["Parameters.numInfPlaces_E"]
  n22["TwistedLattice.IndexLe.mono"]
  n23["TwistedLattice.covolumeLe_of_normSqAt_le"]
  n24["lambdaKResidueClass_le_two_mul_vonMangoldt"]
  n25["lambdaKResidueClass_nonneg"]
  n26["one_sub_chiK_mem_Icc"]
  n27[["star_inequality"]]
  n28["sum_vonMangoldt_div_le"]
  n0 --> n20
  n1 --> n0
  n1 --> n3
  n1 --> n8
  n1 --> n16
  n1 --> n17
  n1 --> n18
  n8 --> n7
  n8 --> n14
  n9 --> n19
  n9 --> n24
  n10 --> n0
  n10 --> n1
  n11 --> n10
  n13 --> n9
  n13 --> n28
  n14 --> n13
  n14 --> n25
  n20 --> n21
  n24 --> n26
  n25 --> n26
  n27 --> n2
  n27 --> n4
  n27 --> n5
  n27 --> n6
  n27 --> n11
  n27 --> n12
  n27 --> n15
  n27 --> n22
  n27 --> n23
  class n0 ded
  class n1 ded
  class n2 up
  class n3 shared
  class n4 shared
  class n5 up
  class n6 lo
  class n7 shared
  class n8 ded
  class n9 ded
  class n10 ded
  class n11 ded
  class n12 shared
  class n13 ded
  class n14 ded
  class n15 up
  class n16 ded
  class n17 shared
  class n18 shared
  class n19 shared
  class n20 ded
  class n21 shared
  class n22 ded
  class n23 shared
  class n24 ded
  class n25 ded
  class n26 ded
  class n27 star
  class n28 ded
  classDef star stroke-width:3px
  classDef up stroke-dasharray:4 2
  classDef lo stroke-dasharray:1 2
  classDef shared opacity:0.7
```

## grh-compact

主不等式 `star_inequality`（`New/Main.lean:121`）：m·rem ≤ (log b)²·fa(log b)³。

- 上界の不等式は `Data.exists_family_covolumeSq_le`（`New/Endgame/LongForms.lean:78`）：A（`Data.short_forms`）と B（`Data.enough_forms`）をまとめ、n ≥ (1−4/b²)d 個の一次独立な族で、指数 ≤ 5d log(1+b²)·fa log³b、余体積 ≤ exp(n(main − m·rem + L)) のものがある。
- 下界の不等式は `Data.integral_forms_long`（`New/Endgame/LongForms.lean:63`）：同じ形の族について d(main − 3L) ≤ V + 2δ。
- 主不等式の証明は算数だけ。足りない次元の分は、main ≥ 0 ではなく粗い評価 |main| + m|rem| ≤ b²x⁹⁹（`abs_mainHeight_add_remainder_le`）で処理する。

上界・下界の不等式の中には入らない。上界の側は下界の根を使わず、下界の側も上界の根を使わない

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。）

### 主不等式が直接使う定理

| 定理 | モジュール | 役割 |
|---|---:|---:|
| `Data.HasLogBound.pos` | New.Data.Magnitudes | 共有（上界・下界） |
| `Data.abs_mainHeight_add_remainder_le` | New.Endgame.ShortAndEnough | 推論の段だけ |
| `Data.c_ge` | New.Data.Magnitudes | 共有（上界・下界） |
| `Data.exists_family_covolumeSq_le` | New.Endgame.LongForms | 上界の根 |
| `Data.finrank_rows_ne_zero` | New.Filling.FillingTheorem | 共有（上界・下界） |
| `Data.hasGap_signsY_paramW` | New.Trace.GoodIdempotent | 共有（上界・下界） |
| `Data.hasLogBound_add` | New.Data.Magnitudes | 共有（上界・下界） |
| `Data.hasLogBound_f` | New.Data.Magnitudes | 共有（上界・下界） |
| `Data.hasLogBound_mul` | New.Data.Magnitudes | 共有（上界・下界） |
| `Data.integral_forms_long` | New.Endgame.LongForms | 下界の根 |
| `Data.le_of_hasLogBound` | New.Data.Magnitudes | 共有（上界・下界） |
| `Data.scale` | New.Data.AdmissibleData | 共有（上界・下界） |

### 推論の段だけが使う宣言（上界・下界の閉包の外）

| 宣言 | モジュール | 種類 | 使う（この中の） |
|---|---:|---:|---:|
| `Data.abs_mainHeight_add_remainder_le` | New.Endgame.ShortAndEnough | thm | `lambdaClass_nonneg_and_abs_le` |
| `lambdaClass_nonneg_and_abs_le` | New.Endgame.PrimeError | thm | — |
| `star_inequality` | New.Main | thm | `abs_mainHeight_add_remainder_le` |

### 図

主不等式（二重枠）から、上界の根・下界の根（台形）と、推論の段だけが使う補題へ。尺度の比較（`le_of_hasLogBound` など）とインスタンスは省いた（上の表にはある）。

```mermaid
flowchart TD
  n0["abs_mainHeight_add_remainder_le"]
  n1[/"exists_family_covolumeSq_le"/]
  n2["finrank_rows_ne_zero"]
  n3["hasGap_signsY_paramW"]
  n4[\"integral_forms_long"\]
  n5["nominalWeight_nonneg"]
  n6["scale"]
  n7["Parameters.exists_isJetConjugate_generator"]
  n8["lambdaClass_nonneg_and_abs_le"]
  n9[["star_inequality"]]
  n0 --> n5
  n0 --> n6
  n0 --> n7
  n0 --> n8
  n9 --> n0
  n9 --> n1
  n9 --> n2
  n9 --> n3
  n9 --> n4
  n9 --> n6
  class n0 ded
  class n1 up
  class n2 shared
  class n3 shared
  class n4 lo
  class n5 shared
  class n6 shared
  class n7 shared
  class n8 ded
  class n9 star
  classDef star stroke-width:3px
  classDef up stroke-dasharray:4 2
  classDef lo stroke-dasharray:1 2
  classDef shared opacity:0.7
```

