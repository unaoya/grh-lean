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

