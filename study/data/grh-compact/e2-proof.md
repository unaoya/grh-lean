## grh-compact：② の証明（New の部分）

根 `Data.Pair.log_norm_map_norm_sq_trivialLift`（New.Exchange.AlgebraicPartConjugates:49）。閉包：New の宣言 333（定理 188、行数の合計 1385）、Lib の宣言 3094、New のモジュール：`Columns.SizeEstimates`、`Curve.ConjugateGenerator`、`Curve.ConjugatesOfJets`、`Curve.FrameSections`、`Curve.IntegralVacuum`、`Curve.PeriodDefs`、`Curve.TightFrameExists`、`Data.AdmissibleData`、`Data.ChosenPlaceLevels`、`Data.Different`、`Data.Magnitudes`、`Data.Weights`、`Data.WeilDataOfE`、`Exchange.AlgebraicPartConjugates`、`Exchange.AlgebraicPartDefs`、`Exchange.CharacterLiftNorm`、`Exchange.LValueRatio`、`Forms.AuxiliaryPair`、`Rows.StackedDeterminants`、`Seesaw.GradingsOfY`、`Seesaw.IndexTypes`、`Trace.GoodIdempotent`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["ConjugateGenerator：準備"]
    d9["exists_isJetConjugate_generator"]
  end
  subgraph s1["ConjugatesOfJets：準備"]
    d10["exists_semilinear_isJetConjugate"]
  end
  subgraph s2["FrameSections：準備"]
    d8["exists_finitePart_of_isTightFrame"]
    d13["Space.jetSeries_eq_prod"]
    d14["Space.taylor_line_eq_subst_jetSeries"]
  end
  subgraph s3["PeriodDefs：準備"]
    d12["norm_gal_vacuumRoot"]
  end
  subgraph s4["TightFrameExists：準備"]
    d11["isTightFrame_zeta_pow"]
  end
  subgraph s5["AlgebraicPartConjugates：準備"]
    d4[["Data.Pair.log_norm_map_norm_sq_trivialLift"]]
    d6["LValueData.map_trivialLift"]
  end
  subgraph s6["AlgebraicPartDefs：準備"]
    d7["LevelPlaces.LevelForm.inner_eq_petersson"]
  end
  subgraph s7["CharacterLiftNorm：準備"]
    d0["AuxPair.levelIndicator_support_and_normSq"]
    d1["AuxPair.lift_auxDatum_eq_lift_modDatum"]
    d5["LValueData.inner_trivialLift_self_eq_L"]
  end
  subgraph s8["AuxiliaryPair：準備"]
    d2["AuxPair.pairWeil_upsilon"]
    d3["AuxPair.upsilon_eq_sum"]
  end
  d1 --> d3
  d4 --> d5
  d4 --> d6
  d5 --> d0
  d5 --> d1
  d5 --> d2
  d5 --> d7
  d6 --> d2
  d6 --> d10
  d8 --> d13
  d9 --> d8
  d9 --> d11
  d9 --> d12
  d10 --> d9
  d13 --> d14
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。10 行未満の定理、定義と構造体と、モジュール `New.Data` の宣言（合わせて 318 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `exists_isJetConjugate_generator` | Curve.ConjugateGenerator:22 | thm | 64 | Some C and, for each s, adeles b_σ serve all standard V of rank n: some c ≠ 0 makes the values of c·vac integral, with K-conjugates ≤ e^{CN₁²n}; translates of some F ∈ 𝒲_f, θF = 1, span 𝒲_f; and σT_per ϱ(x)F = T_t ϱ(b_σx)F′ (places permuted |
| `exists_semilinear_isJetConjugate` | Curve.ConjugatesOfJets:157 | thm | 69 | Conjugates of jets. |
| `Space.taylor_line_eq_subst_jetSeries` | Curve.FrameSections:20 | thm | 19 | For V with all signs 1 and f in the finite part, the Taylor series at 0 of u ↦ Θ_f(u·a·v) is obtained from T_a f by substituting v_i·u for each variable z_i. |
| `Space.jetSeries_eq_prod` | Curve.FrameSections:48 | thm | 20 | Let all signs be +, f ∈ 𝒲_f, G_i entire, and Θ_f(cz) = ∏G_i(μ_{c,i}·z) for all c, z. |
| `exists_finitePart_of_isTightFrame` | Curve.FrameSections:83 | thm | 44 | For V standard, (w, m) a tight frame of length M, δδ̄ = N ≠ 0, a ∈ Λ, area(C) = ｜a｜²M√d/(2N): a product of degree-m_i monomials at (a/δ̄)w_i†z_k comes from some F ∈ 𝒲_f, compatibly with rational translations (theta values, Taylor series), i |
| `norm_gal_vacuumRoot` | Curve.PeriodDefs:17 | thm | 14 | Every automorphism σ of ℂ over K preserves the absolute value of s₀ = `Parameters.vacuumRoot`: ｜σ(s₀)｜² = rootDiscr(E)/√d. |
| `isTightFrame_zeta_pow` | Curve.TightFrameExists:57 | thm | 10 | The powers ζ^i, 0 ≤ i < N₁, of the primitive N₁-th root of unity ζ in E, each taken k times, form a tight frame of length kN₁ in the sense of `IsTightFrame`. |
| `LValueData.map_trivialLift` | Exchange.AlgebraicPartConjugates:8 | thm | 40 | Galois action on Ξ. |
| `Data.Pair.log_norm_map_norm_sq_trivialLift` | Exchange.AlgebraicPartConjugates:49 | thm | 33 | For σ in Aut(ℂ/K) and fixed n, one c serves all pairs (ν, z) with ｜n｜ = 2z ≥ 4: untwisted, log｜σ(‖Ξ‖²)｜ = c + r + ∑_τ (log λ_τ! − λ_τ log(Ω/g)), λ_τ = c_τ − z, with r ≥ −4f, and r ≤ 4f if all λ_τ = 0. |
| `LevelPlaces.LevelForm.inner_eq_petersson` | Exchange.AlgebraicPartDefs:73 | thm | 10 | On a standard space V, with l the parameter of the weight (κ,e), the class sum inner product of two algebraic forms is the index of the level in K₀, times the cardinality of `WeylIndex` n κ, times the Petersson product of the associated fun |
| `AuxPair.lift_auxDatum_eq_lift_modDatum` | Exchange.CharacterLiftNorm:46 | thm | 11 | Let y be automorphic and rapidly decreasing on U(W), fixed by the principal level at the places M. |
| `AuxPair.levelIndicator_support_and_normSq` | Exchange.CharacterLiftNorm:59 | thm | 17 | Let F be γ times `AuxPair.levelIndicator`, γ = ∏_{w∈Q} #GL_r(𝔽_w), on n × r matrices modulo the product of the places of M and Q. |
| `LValueData.inner_trivialLift_self_eq_L` | Exchange.CharacterLiftNorm:186 | thm | 67 | For even rank n ≥ 4, ⟨Ξ, Ξ⟩ = C·`hookNumber`·d·L^S(n/2, μ⁻¹)·(∏_{w ∈ Q} Nw)^{n−1}, where d is the dimension of the weight, S the set of the places of M and Q, and C ≠ 0 depends on X only through the places of M. |
| `AuxPair.upsilon_eq_sum` | Forms.AuxiliaryPair:36 | thm | 15 | The datum Υ of an auxiliary pair (W, V) is the sum, over A in ∏_{w∈Q} GL(k_w) of rank rk W, of the datum `modDatum` of `AuxPair.levelIndicator` with Gaussian real part, moved by the point `LevelPlaces.twistLift` A of U(W), a lift of A⁻¹. |
| `AuxPair.pairWeil_upsilon` | Forms.AuxiliaryPair:52 | thm | 16 | Let k, k' lie in K₀ for W, V, with k' reducing to diag(k, 1) at M, 1 at Q, times j in `auxLevel` (first block 1 at M). |

Lib の入り口：New の宣言が直接使う Lib の宣言 664。フォルダごと：`Lib.Weil.Construction`（101）、`Lib.Adelic.Adeles`（70）、`Lib.Adelic.Unitary`（50）、`Lib.General.NumberTheory`（39）、`Lib.CM.Sigma`（37）、`Lib.Adelic.CuspForms`（36）、`Lib.General.Algebra`（33）、`Lib.GLn.SchurModule`（31）、`Lib.General.LinearAlgebra`（27）、`Lib.ClassField.HeckeCharacter`（26）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `map_star_complex` | Lib.Adelic.Adeles.CoprimeValuation:211 | 8 |
| `one_classical` | Lib.General.LinearAlgebra.Base:114 | 8 |
| `IsConjApart.injective` | Lib.Adelic.Unitary.CongruenceLevel:108 | 6 |
| `PlaceEmbedding.mk_Φ` | Lib.Adelic.Adeles.CoprimeValuation:18 | 4 |
| `Space.smul_apply` | Lib.Weil.Construction.PairDefs:165 | 4 |
| `Space.IsStd.signs_eq_one` | Lib.Weil.Construction.DataProduct:23 | 4 |
| `rootDiscr_pos` | Lib.General.Analysis.ZpowSum:39 | 4 |
| `QuadField.sqrtNegD_coe` | Lib.General.NumberTheory.QuadField:57 | 4 |
| `Space.projReal_of_mem_finitePart` | Lib.Weil.Construction.FinitePart:31 | 4 |
| `mem_Ô` | Lib.Adelic.Adeles.CoprimeValuation:98 | 3 |
| `chowla_selberg` | Lib.CM.FormalGroup.FormalHeight:78 | 3 |
| `IsConjApart.star_ne` | Lib.Adelic.Unitary.CongruenceLevel:109 | 3 |
| `places_levelModulus` | Lib.ClassField.HeckeCharacter.LevelModulus:144 | 3 |
| `rep_apply_apply` | Lib.General.Analysis.OstrowskiTaussky:65 | 3 |
| `modDatum_vacVector` | Lib.Weil.Lift.Staircase:144 | 3 |

