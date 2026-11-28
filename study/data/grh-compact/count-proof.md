## grh-compact：勘定（零錐の上で整 ⇒ シューア jet の付値）

根 `norm_schurJet_le`（New.Curve.JetDivisibility:58）。閉包：New の宣言 6（定理 3、行数の合計 113）、Lib の宣言 103、New のモジュール：`Core.ModuleIndex`、`Curve.FormalParameter`、`Curve.JetDivisibility`、`Curve.LiveSum`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["JetDivisibility：準備"]
    d0["exists_null_coupling_frames"]
    d1[["norm_schurJet_le"]]
  end
  d1 --> d0
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。15 行未満の定理、定義と構造体と、モジュール `New.Data` の宣言（合わせて 4 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `exists_null_coupling_frames` | Curve.JetDivisibility:20 | thm | 34 | For Y over 𝔬, any θ ∈ 𝔬 (θ = 0 allowed) and q = ｜θ｜ there are M_{σ,h} ∈ M_h(𝔬), with ∏｜det M｜ over all columns ≥ q^{∑`couplingCount`}, such that the pairings ∑_a m_a^{p^j} m′_a (j ∈ S, m of M_{σ,h}Y_σ, m′ of M_{pr_jσ,h′}Y_{pr_jσ}) vanish mo |
| `norm_schurJet_le` | Curve.JetDivisibility:58 | thm | 54 | Divisibility of Schur jets. |

Lib の入り口：New の宣言が直接使う Lib の宣言 37。フォルダごと：`Lib.General.Algebra`（20）、`Lib.CM.LocalHeight`（3）、`Lib.General.LinearAlgebra`（3）、`Lib.CM.Sigma`（3）、`Lib.Adelic.Witt`（2）、`Lib.Weil.Construction`（2）、`Lib.GLn.SchurModule`（2）、`Lib.General.Groups`（2）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `isValuationPair_top` | Lib.Adelic.Witt.FrameAction:50 | 1 |
| `det_fromBlocks_zero₂₁'` | Lib.General.LinearAlgebra.Base:122 | 1 |
| `det_fromBlocks_zero₁₂'` | Lib.General.LinearAlgebra.Base:120 | 1 |
| `IsValuationPair.hermite` | Lib.Adelic.Witt.FrameAction:55 | 1 |
| `IsAIC.exists_pow_eq` | Lib.General.Algebra.AdicRingHomExt:38 | 1 |
| `IsAIC.of_isIntegrallyClosedIn` | Lib.General.Algebra.AdicRingHomExt:30 | 1 |
| `padicValNat_factorial_mem_Icc` | Lib.CM.LocalHeight.IntegralParameter:49 | 1 |
| `norm_natCast_eq_inv_pow_padicValNat` | Lib.CM.LocalHeight.IntegralParameter:46 | 1 |
| `PolyRep.coord_mem_of_coeff_mem` | Lib.GLn.SchurModule.SchurMatrix:96 | 1 |
| `entrywise` | Lib.General.Groups.ValuationPair:36 | 1 |
| `det_classical` | Lib.General.LinearAlgebra.Base:119 | 1 |
| `exists_val_coeff_le_val_eval` | Lib.CM.LocalHeight.IsogenyIntegrality:64 | 1 |
| `jet_monomial` | Lib.General.Algebra.ZerosCostDegree:162 | 1 |
| `norm_p_eq_inv` | Lib.General.Algebra.AdicRingHomExt:98 | 1 |
| `sum_schur_smul_nablaBasis` | Lib.GLn.SchurModule.SchurMatrix:145 | 1 |

