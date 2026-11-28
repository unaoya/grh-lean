## grh-compact：④ の証明（New の部分）

根 `Data.depth_indicator_jet`（New.Rows.GluedFormTheta:27）。閉包：New の宣言 240（定理 164、行数の合計 1430）、Lib の宣言 2000、New のモジュール：`Curve.ConjugateGenerator`、`Curve.DepthPairs`、`Curve.FormalParameter`、`Curve.FrameSections`、`Curve.IntegralVacuum`、`Curve.KatzDivisibility`、`Curve.LiveSum`、`Curve.PeriodDefs`、`Curve.ThetaProducts`、`Curve.TightFrameExists`、`Data.AdmissibleData`、`Data.Different`、`Data.Magnitudes`、`Data.Weights`、`Data.WeilDataOfE`、`Rows.GluedFormTheta`、`Rows.MemberKernels`、`Seesaw.IndexTypes`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["ConjugateGenerator：準備"]
    d7["exists_isJetConjugate_generator"]
  end
  subgraph s1["DepthPairs：準備"]
    d3["Data.exists_isFrobPacking"]
    d14["exists_hasLargeSplit_of_pairs"]
  end
  subgraph s2["FormalParameter：準備"]
    d0["exists_formal_parameter"]
    d15["norm_coeff_le_of_deriv"]
  end
  subgraph s3["FrameSections：準備"]
    d5["exists_finitePart_of_isTightFrame"]
    d11["Space.jetSeries_eq_prod"]
    d12["Space.taylor_line_eq_subst_jetSeries"]
  end
  subgraph s4["KatzDivisibility：準備"]
    d1["katz_divisibility_limit"]
  end
  subgraph s5["PeriodDefs：準備"]
    d9["norm_gal_vacuumRoot"]
  end
  subgraph s6["ThetaProducts：準備"]
    d6["exists_frame_rows_frob"]
    d10["thetaProducts_normal_form"]
    d13["coeff_sum_frob_ne_zero_iff"]
  end
  subgraph s7["TightFrameExists：準備"]
    d4["exists_cyclotomic_different_factor"]
    d8["exists_isTightFrame"]
  end
  subgraph s8["GluedFormTheta：準備"]
    d2[["Data.depth_indicator_jet"]]
  end
  d0 --> d15
  d1 --> d0
  d2 --> d1
  d2 --> d3
  d2 --> d8
  d2 --> d14
  d3 --> d7
  d5 --> d11
  d7 --> d5
  d7 --> d9
  d8 --> d4
  d10 --> d0
  d10 --> d6
  d10 --> d13
  d11 --> d12
  d14 --> d10
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。12 行未満の定理、定義と構造体と、モジュール `New.Data` の宣言（合わせて 224 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `exists_isJetConjugate_generator` | Curve.ConjugateGenerator:22 | thm | 64 | Some C and, for each s, adeles b_σ serve all standard V of rank n: some c ≠ 0 makes the values of c·vac integral, with K-conjugates ≤ e^{CN₁²n}; translates of some F ∈ 𝒲_f, θF = 1, span 𝒲_f; and σT_per ϱ(x)F = T_t ϱ(b_σx)F′ (places permuted |
| `Data.exists_isFrobPacking` | Curve.DepthPairs:31 | thm | 62 | Let w(σ) ≤ n_σ ≤ w(σ) + x^42, p prime, (p/d) ≠ 1, L = F(p) + ∑v_p(`Data.depthLossInt`). |
| `exists_hasLargeSplit_of_pairs` | Curve.DepthPairs:96 | thm | 51 | Let (p/d) ≠ 1, Θ in `Parameters.thetaProducts` (δ = r = 1, one copy), Θ(0) = 1, Θ carried by one copy and Θ⁻¹ by five (`IsCarriedBy`), (i, y) admissible for n (`IsFrobPacking`). |
| `norm_coeff_le_of_deriv` | Curve.FormalParameter:68 | thm | 28 | Let p ≥ 13, q = p^e = Q + 1, e ∈ {1, 2}, ｜ϖ^Q｜² = p^{−e}, m′ = nZ′ with n′, Z′ integral, n(0) = 0, m = O(X³), Z (beyond its constant) in degrees ≡ 1 mod Q, Z_q = −ϖ^{−Q}. |
| `exists_formal_parameter` | Curve.FormalParameter:125 | thm | 124 | Let p ≥ 13 if (p/d) ≠ 1. |
| `Space.taylor_line_eq_subst_jetSeries` | Curve.FrameSections:20 | thm | 19 | For V with all signs 1 and f in the finite part, the Taylor series at 0 of u ↦ Θ_f(u·a·v) is obtained from T_a f by substituting v_i·u for each variable z_i. |
| `Space.jetSeries_eq_prod` | Curve.FrameSections:48 | thm | 20 | Let all signs be +, f ∈ 𝒲_f, G_i entire, and Θ_f(cz) = ∏G_i(μ_{c,i}·z) for all c, z. |
| `exists_finitePart_of_isTightFrame` | Curve.FrameSections:83 | thm | 44 | For V standard, (w, m) a tight frame of length M, δδ̄ = N ≠ 0, a ∈ Λ, area(C) = ｜a｜²M√d/(2N): a product of degree-m_i monomials at (a/δ̄)w_i†z_k comes from some F ∈ 𝒲_f, compatibly with rational translations (theta values, Taylor series), i |
| `katz_divisibility_limit` | Curve.KatzDivisibility:11 | thm | 32 | A limit to Katz's divisibility of jets (superadditivity). |
| `norm_gal_vacuumRoot` | Curve.PeriodDefs:17 | thm | 14 | Every automorphism σ of ℂ over K preserves the absolute value of s₀ = `Parameters.vacuumRoot`: ｜σ(s₀)｜² = rootDiscr(E)/√d. |
| `coeff_sum_frob_ne_zero_iff` | Curve.ThetaProducts:27 | thm | 13 | Over a commutative ring of prime characteristic p, let power series t_i have t_i(0) = 0, t_i − t_i^{p²} = ∑_v r_{v,i}X_{v,c}. |
| `exists_frame_rows_frob` | Curve.ThetaProducts:53 | thm | 25 | Let (p/d) ≠ 1, (w_i) a tight frame of length M, β ∈ 𝔬. |
| `thetaProducts_normal_form` | Curve.ThetaProducts:79 | thm | 65 | For (p/d) ≠ 1, some ϖ, π with ｜ϖ｜ = p^{−ρ_p} (ρ_p = `nonsplitWeight`), ｜π｜ = p^{((p/d)−1)/2} serve all r ≤ 1 and Θ in `Parameters.thetaProducts` (δ = 1): `IsIntegralOnNullCone` holds for each B, with couplings j ≤ log_p B, j odd or p = d. |
| `exists_cyclotomic_different_factor` | Curve.TightFrameExists:68 | thm | 18 | Let ζ be a primitive N-th root of unity in a domain R of characteristic 0, l a prime factor of N = lr. |
| `exists_isTightFrame` | Curve.TightFrameExists:87 | thm | 62 | Tight frames: for m ≥ (dN₁)⁶(R + 1) and ι: ℂ → ℂ_p there is a finite tight frame (v_i) of length m with multiplicities c_i ≥ R (`IsTightFrame`) in which, for some i, ι(s₁·conj τ(v_i)) is a p-adic unit at every place τ; s₁ = `Parameters.peri |
| `Data.depth_indicator_jet` | Rows.GluedFormTheta:27 | thm | 117 | Let w(σ) ≤ m_σ ≤ w(σ) + x^42. |

Lib の入り口：New の宣言が直接使う Lib の宣言 406。フォルダごと：`Lib.Weil.Construction`（77）、`Lib.Adelic.Adeles`（54）、`Lib.CM.Sigma`（47）、`Lib.General.NumberTheory`（41）、`Lib.CM.LocalHeight`（38）、`Lib.General.Algebra`（29）、`Lib.ClassField.Places`（22）、`Lib.Shimura.Uniformisation`（17）、`Lib.Weil.MixedModel`（11）、`Lib.General.LinearAlgebra`（10）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `map_star_complex` | Lib.Adelic.Adeles.CoprimeValuation:211 | 10 |
| `constantCoeff_linearSeries` | Lib.General.Algebra.JetChainRule:23 | 4 |
| `Space.smul_apply` | Lib.Weil.Construction.PairDefs:165 | 4 |
| `mem_Ô` | Lib.Adelic.Adeles.CoprimeValuation:98 | 4 |
| `chiK_cases` | Lib.General.NumberTheory.QuadFieldSplitting:69 | 4 |
| `norm_p_eq_inv` | Lib.General.Algebra.AdicRingHomExt:98 | 4 |
| `PlaceEmbedding.mk_Φ` | Lib.Adelic.Adeles.CoprimeValuation:18 | 4 |
| `QuadField.sqrtNegD_coe` | Lib.General.NumberTheory.QuadField:57 | 4 |
| `isUnit_integer_iff_norm_eq_one` | Lib.General.Algebra.JetChainRule:20 | 3 |
| `isSeriesGenerator_translatedWpDeriv` | Lib.CM.LocalHeight.IntegralParameter:290 | 3 |
| `QuadField.different_eq_span_and_adjoin_c₀` | Lib.General.NumberTheory.QuadField:132 | 3 |
| `algebraMap_mem_Ô` | Lib.Adelic.Adeles.AdeleTopology:78 | 3 |
| `norm_natCast_eq_inv_pow_padicValNat` | Lib.CM.LocalHeight.IntegralParameter:46 | 3 |
| `norm_ringOfIntegers_le` | Lib.ClassField.Places.UnramifiedCharacters:24 | 3 |
| `mem_placeOfEmb` | Lib.ClassField.Places.UnramifiedCharacters:34 | 3 |

