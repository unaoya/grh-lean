## grh-snapshot

主不等式 `New.star_inequality`（`New/Reduction/MainInequality.lean:87`）：m·rem ≤ fa(log b)⁵。

- 上界の不等式は**一つの宣言になっていない**。主不等式の証明の中で、A(a) `span_short_integralRamified_eq_top`（短い形式が張る）、A(b) `indexLe_normalizedPoincare`（指数）、B `enough_forms`（十分な数の形式）を組み合わせ、族を選び（Mathlib の `exists_fun_fin_finrank_span_eq`）、余体積と指数に直す（`TwistedLattice.covolumeLe_of_normSqAt_le`、`TwistedLattice.IndexLe.mono`）。
- 下界の不等式は `New.Data.integral_forms_long`（`New/Determinant/Twist/LongForms.lean:214`）：一次独立な族 y が n ≥ (1−4/b²)d、指数 ≤ δ、余体積 ≤ c を満たせば d(main − 3L) ≤ c + 2δ。
- 比べると main が消える。足りない次元の分 n(main+L) ≤ d(main+L) に main ≥ 0（`mainAmount_nonneg`）を使う。この段だけが使う宣言の多くは、その証明（素数の和の粗い評価）。

上界・下界の不等式の中には入らない。上界の側は下界の根を使わず、下界の側も上界の根を使わない

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。）

### 主不等式が直接使う定理

| 定理 | モジュール | 役割 |
|---|---:|---:|
| `New.Data.HasLogBound.pos` | New.Setting.Magnitudes | 共有（上界・下界） |
| `New.Data.exists_le_finrank_iSup_map_goodPoincare` | New.Spanning.EnoughForms | 上界の根 |
| `New.Data.hasGap_signsY_paramW` | New.YoungDiagram.TargetParameter | 共有（上界・下界） |
| `New.Data.hasLogBound_add` | New.Setting.Magnitudes | 共有（上界・下界） |
| `New.Data.hasLogBound_f` | New.Setting.Magnitudes | 共有（上界・下界） |
| `New.Data.hasLogBound_mul` | New.Setting.Magnitudes | 共有（上界・下界） |
| `New.Data.indexLe_normalizedPoincare` | New.UpperBound.NormalizedPoincare | 上界の根 |
| `New.Data.integral_forms_long` | New.LowerBound.Twist.LongForms | 下界の根 |
| `New.Data.le_constantBound` | New.Setting.Magnitudes | 共有（上界・下界） |
| `New.Data.le_of_hasLogBound` | New.Setting.Magnitudes | 共有（上界・下界） |
| `New.Data.mainAmount_nonneg` | New.NumberTheory.Size.PrimeSumRemainder | 推論の段だけ |
| `New.Data.normSqAt_targetLattice` | New.ThetaLift.TargetLattice | 共有（下界） |
| `New.Data.range_normalizedPoincare` | New.UpperBound.NormalizedPoincare | 推論の段だけ |
| `New.Data.scale_inequalities` | New.Setting.Magnitudes | 共有（上界・下界） |
| `New.Data.span_short_integralRamified_eq_top` | New.UpperBound.NormalizedPoincare | 上界の根 |
| `New.Data.targetDim_pos` | New.PoincareMap.NearIsometry.ReductionNearIsometry | 共有（上界） |
| `New.TwistedLattice.IndexLe.mono` | New.Lattice.TwistedLattice | 推論の段だけ |
| `New.TwistedLattice.covolumeLe_of_normSqAt_le` | New.Lattice.TwistedLattice | 共有（下界） |

### 推論の段だけが使う宣言（上界・下界の閉包の外）

| 宣言 | モジュール | 種類 | 使う（この中の） |
|---|---:|---:|---:|
| `New.Data.card_aPlaces` | New.NumberTheory.Size.PrimeSumRemainder | thm | `Parameters.card_placeClass_eq_one_eq_towerDeg` |
| `New.Data.directionAmount_mem_Icc` | New.NumberTheory.Size.PrimeSumRemainder | thm | `card_aPlaces`、`jetSize_sub_primeSum_mem_Icc`、`towerDeg_le_card_bPlaces_mul` |
| `New.Data.jetSize_sub_primeSum_mem_Icc` | New.NumberTheory.Size.PrimeSumRemainder | thm | `primeSum_mem_Icc` |
| `New.Data.lambdaKResidueClass_mul_posPart_le_ite` | New.NumberTheory.Size.PrimeSumRemainder | thm | `lambdaKResidueClass_le_two_mul_vonMangoldt` |
| `New.Data.le_mainAmount` | New.NumberTheory.Size.PrimeSumRemainder | thm | `card_aPlaces`、`directionAmount_mem_Icc` |
| `New.Data.mainAmount_nonneg` | New.NumberTheory.Size.PrimeSumRemainder | thm | `le_mainAmount` |
| `New.Data.primeSum_le` | New.NumberTheory.Size.PrimeSumRemainder | thm | `lambdaKResidueClass_mul_posPart_le_ite`、`sum_vonMangoldt_div_le` |
| `New.Data.primeSum_mem_Icc` | New.NumberTheory.Size.PrimeSumRemainder | thm | `primeSum_le`、`lambdaKResidueClass_nonneg` |
| `New.Data.range_normalizedPoincare` | New.UpperBound.NormalizedPoincare | thm | — |
| `New.Data.towerDeg_le_card_bPlaces_mul` | New.Setting.AdmissibleData | thm | — |
| `New.Parameters.card_placeClass_eq_one_eq_towerDeg` | New.Setting.FieldsAndPlaces | thm | — |
| `New.TwistedLattice.IndexLe.mono` | New.Lattice.TwistedLattice | thm | — |
| `New.lambdaKResidueClass_le_two_mul_vonMangoldt` | New.NumberTheory.Zeros.PrimeError | thm | `one_sub_chiK_mem_Icc` |
| `New.lambdaKResidueClass_nonneg` | New.NumberTheory.Zeros.PrimeError | thm | `one_sub_chiK_mem_Icc` |
| `New.one_sub_chiK_mem_Icc` | New.NumberTheory.Zeros.PrimeError | thm | — |
| `New.star_inequality` | New.MainInequality | thm | `mainAmount_nonneg`、`range_normalizedPoincare`、`TwistedLattice.IndexLe.mono` |
| `New.sum_vonMangoldt_div_le` | New.NumberTheory.Zeros.PrimeError | thm | — |

### 図

主不等式（二重枠）から、上界の根・下界の根（台形）と、推論の段だけが使う補題へ。尺度の比較（`le_of_hasLogBound` など）とインスタンスは省いた（上の表にはある）。

```mermaid
flowchart TD
  n0["card_aPlaces"]
  n1["directionAmount_mem_Icc"]
  n2[/"exists_le_finrank_iSup_map_goodPoincare"/]
  n3["exp_logB"]
  n4["hasGap_signsY_paramW"]
  n5[/"indexLe_normalizedPoincare"/]
  n6[\"integral_forms_long"\]
  n7["invGainFactor_pos"]
  n8["jetSize_mem_Icc"]
  n9["jetSize_sub_primeSum_mem_Icc"]
  n10["lambdaKResidueClass_mul_posPart_le_ite"]
  n11["le_mainAmount"]
  n12["mainAmount_nonneg"]
  n13["normSqAt_targetLattice"]
  n14["primeSum_le"]
  n15["primeSum_mem_Icc"]
  n16["range_normalizedPoincare"]
  n17[/"span_short_integralRamified_eq_top"/]
  n18["targetDim_pos"]
  n19["towerDeg_le_card_bPlaces_mul"]
  n20["weight_eq"]
  n21["weight_le_b"]
  n22["weight_mem_Icc"]
  n23["Parameters.card_placeClass_eq_one_eq_towerDeg"]
  n24["Parameters.numInfPlaces_E"]
  n25["TwistedLattice.IndexLe.mono"]
  n26["TwistedLattice.covolumeLe_of_normSqAt_le"]
  n27["lambdaKResidueClass_le_two_mul_vonMangoldt"]
  n28["lambdaKResidueClass_nonneg"]
  n29["one_sub_chiK_mem_Icc"]
  n30[["star_inequality"]]
  n31["sum_vonMangoldt_div_le"]
  n0 --> n23
  n1 --> n0
  n1 --> n3
  n1 --> n9
  n1 --> n19
  n1 --> n20
  n1 --> n21
  n9 --> n8
  n9 --> n15
  n10 --> n22
  n10 --> n27
  n11 --> n0
  n11 --> n1
  n12 --> n11
  n14 --> n10
  n14 --> n31
  n15 --> n14
  n15 --> n28
  n16 --> n7
  n23 --> n24
  n27 --> n29
  n28 --> n29
  n30 --> n2
  n30 --> n4
  n30 --> n5
  n30 --> n6
  n30 --> n12
  n30 --> n13
  n30 --> n16
  n30 --> n17
  n30 --> n18
  n30 --> n25
  n30 --> n26
  class n0 ded
  class n1 ded
  class n2 up
  class n3 shared
  class n4 shared
  class n5 up
  class n6 lo
  class n7 shared
  class n8 shared
  class n9 ded
  class n10 ded
  class n11 ded
  class n12 ded
  class n13 shared
  class n14 ded
  class n15 ded
  class n16 ded
  class n17 up
  class n18 shared
  class n19 ded
  class n20 shared
  class n21 shared
  class n22 shared
  class n23 ded
  class n24 shared
  class n25 ded
  class n26 shared
  class n27 ded
  class n28 ded
  class n29 ded
  class n30 star
  class n31 ded
  classDef star stroke-width:3px
  classDef up stroke-dasharray:4 2
  classDef lo stroke-dasharray:1 2
  classDef shared opacity:0.7
```

