## grh-compact：① の証明（New の部分）

根 `Parameters.norm_jet_le_of_isAdmissibleComb`（New.Rows.MemberKernels:42）。閉包：New の宣言 107（定理 70、行数の合計 646）、Lib の宣言 2147、New のモジュール：`Curve.ConjugateGenerator`、`Curve.ConjugatesOfJets`、`Curve.FrameSections`、`Curve.IntegralVacuum`、`Curve.PeriodDefs`、`Curve.TightFrameExists`、`Data.AdmissibleData`、`Data.Different`、`Data.WeilDataOfE`、`Rows.MemberKernels`、`Seesaw.AdmissibleComb`、`Seesaw.LatticeAndTorsionDefs`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["ConjugateGenerator：準備"]
    d1["exists_isJetConjugate_generator"]
  end
  subgraph s1["ConjugatesOfJets：準備"]
    d2["exists_semilinear_isJetConjugate"]
  end
  subgraph s2["FrameSections：準備"]
    d0["exists_finitePart_of_isTightFrame"]
    d10["Space.eq_zero_of_jetSeries_eq_zero"]
    d11["Space.jetSeries_eq_prod"]
    d12["Space.taylor_line_eq_subst_jetSeries"]
  end
  subgraph s3["IntegralVacuum：準備"]
    d4["intVacuum_finVec_eq_prod"]
    d6["norm_dataInner_le"]
    d8["norm_intVacuum_le"]
  end
  subgraph s4["PeriodDefs：準備"]
    d7["norm_gal_vacuumRoot"]
  end
  subgraph s5["TightFrameExists：準備"]
    d3["herm_mem_quadInt"]
    d5["isTightFrame_zeta_pow"]
  end
  subgraph s6["MemberKernels：準備"]
    d9[["norm_jet_le_of_isAdmissibleComb"]]
  end
  d0 --> d3
  d0 --> d11
  d1 --> d0
  d1 --> d5
  d1 --> d7
  d2 --> d6
  d2 --> d8
  d2 --> d10
  d4 --> d1
  d8 --> d4
  d9 --> d2
  d10 --> d12
  d11 --> d12
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。5 行未満の定理、定義と構造体と、モジュール `New.Data` の宣言（合わせて 94 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `exists_isJetConjugate_generator` | Curve.ConjugateGenerator:22 | thm | 64 | Some C and, for each s, adeles b_σ serve all standard V of rank n: some c ≠ 0 makes the values of c·vac integral, with K-conjugates ≤ e^{CN₁²n}; translates of some F ∈ 𝒲_f, θF = 1, span 𝒲_f; and σT_per ϱ(x)F = T_t ϱ(b_σx)F′ (places permuted |
| `exists_semilinear_isJetConjugate` | Curve.ConjugatesOfJets:157 | thm | 69 | Conjugates of jets. |
| `Space.taylor_line_eq_subst_jetSeries` | Curve.FrameSections:20 | thm | 19 | For V with all signs 1 and f in the finite part, the Taylor series at 0 of u ↦ Θ_f(u·a·v) is obtained from T_a f by substituting v_i·u for each variable z_i. |
| `Space.eq_zero_of_jetSeries_eq_zero` | Curve.FrameSections:42 | thm | 5 |  |
| `Space.jetSeries_eq_prod` | Curve.FrameSections:48 | thm | 20 | Let all signs be +, f ∈ 𝒲_f, G_i entire, and Θ_f(cz) = ∏G_i(μ_{c,i}·z) for all c, z. |
| `exists_finitePart_of_isTightFrame` | Curve.FrameSections:83 | thm | 44 | For V standard, (w, m) a tight frame of length M, δδ̄ = N ≠ 0, a ∈ Λ, area(C) = ｜a｜²M√d/(2N): a product of degree-m_i monomials at (a/δ̄)w_i†z_k comes from some F ∈ 𝒲_f, compatibly with rational translations (theta values, Taylor series), i |
| `intVacuum_finVec_eq_prod` | Curve.IntegralVacuum:67 | thm | 6 | For a standard space V, the value of the scaled vacuum θ° at a finite adelic point is the product, over its coordinates, of κ₀ times the value of the rank-one vacuum. |
| `norm_intVacuum_le` | Curve.IntegralVacuum:74 | thm | 7 | For a standard space V of rank ｜n｜, a finite adelic vector x and σ ∈ Aut(ℂ/K): ｜σ(κ₀^{｜n｜}·vac(x))｜ (x read in V_𝔸 by `finVec`) ≤ exp(C·N₁²)^{｜n｜}, with C the constant chosen from `Parameters.exists_isJetConjugate_generator`. |
| `norm_dataInner_le` | Curve.IntegralVacuum:90 | thm | 6 |  |
| `norm_gal_vacuumRoot` | Curve.PeriodDefs:17 | thm | 14 | Every automorphism σ of ℂ over K preserves the absolute value of s₀ = `Parameters.vacuumRoot`: ｜σ(s₀)｜² = rootDiscr(E)/√d. |
| `herm_mem_quadInt` | Curve.TightFrameExists:15 | thm | 9 |  |
| `isTightFrame_zeta_pow` | Curve.TightFrameExists:57 | thm | 10 | The powers ζ^i, 0 ≤ i < N₁, of the primitive N₁-th root of unity ζ in E, each taken k times, form a tight frame of length kN₁ in the sense of `IsTightFrame`. |
| `norm_jet_le_of_isAdmissibleComb` | Rows.MemberKernels:42 | thm | 47 | Crude bounds for σ-conjugates of jets of ω(g,h)f, g, h finite, f a combination of translated vacua of size B: at most B_L·A·e^w along Q if ｜σQ(z)｜ ≤ A·e^{w+LR} on balls of squared radius (2L+2)R·e^u, u = log(｜σc｜²/Ω); likewise an operator b |

Lib の入り口：New の宣言が直接使う Lib の宣言 377。フォルダごと：`Lib.Weil.Construction`（96）、`Lib.Adelic.Adeles`（56）、`Lib.CM.Sigma`（37）、`Lib.General.NumberTheory`（33）、`Lib.Shimura.Uniformisation`（17）、`Lib.General.LinearAlgebra`（17）、`Lib.General.Algebra`（16）、`Lib.Adelic.Unitary`（11）、`Lib.Weil.Fock`（11）、`Lib.ClassField.Places`（11）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `map_star_complex` | Lib.Adelic.Adeles.CoprimeValuation:211 | 6 |
| `one_classical` | Lib.General.LinearAlgebra.Base:114 | 4 |
| `Space.projReal_of_mem_finitePart` | Lib.Weil.Construction.FinitePart:31 | 4 |
| `Space.rho_finVec_mem_finitePart` | Lib.Weil.Construction.FinitePart:28 | 4 |
| `Space.smul_apply` | Lib.Weil.Construction.PairDefs:165 | 4 |
| `PlaceEmbedding.mk_Φ` | Lib.Adelic.Adeles.CoprimeValuation:18 | 4 |
| `QuadField.sqrtNegD_coe` | Lib.General.NumberTheory.QuadField:57 | 4 |
| `chowla_selberg` | Lib.CM.FormalGroup.FormalHeight:78 | 3 |
| `rootDiscr_pos` | Lib.General.Analysis.ZpowSum:39 | 3 |
| `mem_Ô` | Lib.Adelic.Adeles.CoprimeValuation:98 | 3 |
| `toAdele_apply_fst` | Lib.Adelic.Adeles.CoprimeValuation:46 | 3 |
| `Space.θ_ϱ` | Lib.Weil.Construction.PairDefs:216 | 3 |
| `Space.dataInner_vacElem_vacElem` | Lib.Weil.Construction.PairDefs:199 | 3 |
| `Space.IsStd.signs_eq_one` | Lib.Weil.Construction.DataProduct:23 | 3 |
| `QuadField.different_eq_span_and_adjoin_c₀` | Lib.General.NumberTheory.QuadField:132 | 2 |

