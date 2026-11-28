## grh：勘定（正規形 ⇒ jet の付値）

根 `New.Parameters.norm_jet_minorProd_le_of_hasNormalForm`（New.Derivatives.Divisibility.Count:690）。閉包：New の宣言 117（定理 65、行数の合計 1295）、Lib の宣言 151、New のモジュール：`Derivatives.Divisibility.Count`、`Derivatives.Divisibility.NormalForm`、`Derivatives.Divisibility.NullFrames`、`Derivatives.FormalGroup.ThetaProducts`、`Reduction.Data.FieldsAndPlaces`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["Count：準備"]
    d2["norm_jet_minorProd_le_of_charges"]
    d3[["norm_jet_minorProd_le_of_hasNormalForm"]]
    d4["norm_jet_minorProd_le_of_isChargeExponent"]
    d7["dvd_subst_coupling"]
    d8["dvd_subst_coupling_directionSubst"]
    d9["dvd_subst_coupling_directionSubst_of_charges"]
    d14["jet_columnDetProd_subst"]
    d15["mul_sum_deductionTerm_le"]
    d16["mul_tsum_deductionAt"]
    d17["norm_jet_columnDetProd_subst"]
    d18["norm_jet_le_of_isHomogeneous"]
    d19["norm_prod_factorial_le"]
    d21["summable_deductionAt"]
  end
  subgraph s1["NormalForm：準備"]
    d0["HasNormalForm.exists_subst_eq_mul_expSubst"]
    d1["HasNormalForm.norm_coeff_subst_le_one"]
    d6["dvd_coeff_subst_couplingSum"]
  end
  subgraph s2["NullFrames：Changing the directions"]
    d10["exists_congruenceChoice_cost_eq_and_covers"]
    d11["exists_det_dvd_and_dvd_mulVec"]
    d12["exists_det_dvd_prod_and_dvd_mulVec"]
    d13["exists_newDirection_dvd"]
    d20["norm_rpow_sum_cost_eq_prod_congruenceModulus"]
  end
  subgraph s3["ThetaProducts：Partners of places and couplings"]
    d5["norm_pow_succ_div_mul_piPrimeInt"]
  end
  d1 --> d0
  d1 --> d6
  d2 --> d4
  d2 --> d15
  d3 --> d2
  d4 --> d1
  d4 --> d5
  d4 --> d9
  d4 --> d13
  d4 --> d17
  d4 --> d18
  d8 --> d7
  d9 --> d8
  d12 --> d11
  d13 --> d10
  d13 --> d12
  d13 --> d20
  d15 --> d16
  d16 --> d21
  d17 --> d14
  d18 --> d19
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。15 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data` の宣言（合わせて 95 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `norm_prod_factorial_le` | Derivatives.Divisibility.Count:66 | thm | 24 | Legendre's bound for a multi-index `d`, of degree `l = d.degree`: the valuation of `∏ (d x)!` is at least `l / (p - 1) - card σ * (1 + ⌊log_p l⌋)`. |
| `norm_jet_le_of_isHomogeneous` | Derivatives.Divisibility.Count:91 | thm | 17 | If the coefficients of degree `l` of the series `G` are integral and `Q` is a homogeneous polynomial of degree `l` with integral coefficients, then the jet `(Q(∂) G)(0)` has valuation at least `l / (p - 1) - card σ * (1 + ⌊log_p l⌋)`. |
| `jet_columnDetProd_subst` | Derivatives.Divisibility.Count:200 | thm | 40 | The chain rule for the substitution `z(s)` along the polynomial `P_* = columnDetProd R i'`. |
| `dvd_subst_coupling` | Derivatives.Divisibility.Count:248 | thm | 29 | Let `π` divide `p`, let `α` be the index type of the entries at one place, and substitute linear forms `∑_o z x o * s_o` for the variables `X_x`, `x = (τ, a) ∈ Φ × α`, of the coupling `Γ_e = ∑ X_(τ, a) ^ p ^ e * X_(pr e τ, a)`. |
| `dvd_subst_coupling_directionSubst` | Derivatives.Divisibility.Count:278 | thm | 28 | Let `π` divide `p`. |
| `dvd_subst_coupling_directionSubst_of_charges` | Derivatives.Divisibility.Count:334 | thm | 25 | Let `π` divide `p` and let `marked` be a set of places. |
| `norm_jet_columnDetProd_subst` | Derivatives.Divisibility.Count:360 | thm | 31 | The chain rule in norms for `F(ϖ z)`. |
| `summable_deductionAt` | Derivatives.Divisibility.Count:482 | thm | 18 | The sums of deduction terms are summable over `e`: they are bounded by a constant times `p⁻ᵉ`. |
| `mul_tsum_deductionAt` | Derivatives.Divisibility.Count:501 | thm | 39 | The deduction is `γ_p B` less the predicted divisibility. |
| `mul_sum_deductionTerm_le` | Derivatives.Divisibility.Count:541 | thm | 18 | Let `d` and `p` be primes, `pr e τ` the partner of the place `τ` and `κ τ h` the number of columns of height `h` at `τ`; only heights below `N` count. |
| `norm_jet_minorProd_le_of_isChargeExponent` | Derivatives.Divisibility.Count:567 | thm | 77 | The count with charges, with the deduction cut at `⌊log_p B⌋`. |
| `norm_jet_minorProd_le_of_charges` | Derivatives.Divisibility.Count:645 | thm | 44 | **The count with charges.** Here `P` fixes the prime `d` of `K = ℚ(√-d)`, `P.Φ s` is the set of infinite places of the field of level `s`, the instance `PadicPlace p` is an embedding of `ℂ` into `ℂ_[p]`, and `κ τ h` is the number of columns |
| `norm_jet_minorProd_le_of_hasNormalForm` | Derivatives.Divisibility.Count:690 | thm | 28 | **The count.** Here `P` fixes the prime `d` of `K = ℚ(√-d)`, `P.Φ s` is the set of infinite places of the field of level `s`, and the instance `PadicPlace p` is an embedding of `ℂ` into `ℂ_[p]`. |
| `HasNormalForm.exists_subst_eq_mul_expSubst` | Derivatives.Divisibility.NormalForm:166 | thm | 19 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `dvd_coeff_subst_couplingSum` | Derivatives.Divisibility.NormalForm:238 | thm | 19 | Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. |
| `HasNormalForm.norm_coeff_subst_le_one` | Derivatives.Divisibility.NormalForm:258 | thm | 27 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)`. |
| `exists_det_dvd_and_dvd_mulVec` | Derivatives.Divisibility.NullFrames:38 | thm | 26 | One step of elimination over the integers `valRingCp p` of `ℂ_p`. |
| `exists_det_dvd_prod_and_dvd_mulVec` | Derivatives.Divisibility.NullFrames:65 | thm | 21 | For finitely many linear forms with coefficient vectors `A i` and moduli `α i` over the integers `valRingCp p` of `ℂ_p`, there is a square matrix `g`, with determinant dividing the product of the moduli, such that `α i` divides the value of |
| `exists_congruenceChoice_cost_eq_and_covers` | Derivatives.Divisibility.NullFrames:217 | thm | 56 | For a place `σ`, a partner `σ'` and an exponent `e` there is a choice of congruences (`CongruenceChoice`): for each height, whether a row at `σ`, and a row at `σ'`, gets one congruence on its pairing with direction `0` at the other place, o |
| `norm_rpow_sum_cost_eq_prod_congruenceModulus` | Derivatives.Divisibility.NullFrames:286 | thm | 60 | Let `c e σ` be a choice of congruences for each exponent `e ∈ S`, place `σ` and partner `pr e σ`, let `κ τ h` be the number of columns of height `h` at the place `τ`, and let `root e` be a `p ^ e`-th root of `π`. |
| `exists_newDirection_dvd` | Derivatives.Divisibility.NullFrames:353 | thm | 93 | **Changing the directions.** Let `π` divide `p` in the integers `valRingCp p` of `ℂ_p`, and let `y τ a k'` be coordinate `a` of direction `k'` at the place `τ`. |
| `norm_pow_succ_div_mul_piPrimeInt` | Derivatives.FormalGroup.ThetaProducts:110 | thm | 21 | Let `p` be non-split in `K = ℚ(√-d)` (`χ_K(p) ≠ 1`) and let `ϖ` have valuation `ρ_p = varpiValuation P.d p`, which is `1 / (p² - 1)` if `p` is inert and `1 / (2 p - 2)` if `p = d`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 75。フォルダごと：`Lib.General.Algebra`（20）、`Lib.CM.FormalGroup`（18）、`Lib.General.NumberTheory`（14）、`Lib.ClassField.Places`（11）、`Lib.GLn.SchurModule`（7）、`Lib.Cohomology.Etale`（2）、`Lib.Adelic.Adeles`（1）、`Lib.Weil.Construction`（1）、`Lib.CM.Sigma`（1）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `dvd_iff_norm_le` | Lib.General.Algebra.SeriesCongruences:328 | 3 |
| `norm_p_eq_inv` | Lib.General.Algebra.AdicCompletion:89 | 2 |
| `norm_piPrimeInt` | Lib.CM.FormalGroup.PrimeNotation:325 | 2 |
| `dvd_sum_pow_sub_sum` | Lib.General.Algebra.SeriesCongruences:246 | 2 |
| `PrimeSevenModEight.mod_eight` | Lib.General.NumberTheory.ImaginaryQuadraticField:94 | 2 |
| `chiK_cases` | Lib.General.NumberTheory.ImaginaryQuadraticField:427 | 1 |
| `varpiValuation_of_inert` | Lib.CM.FormalGroup.PrimeNotation:108 | 1 |
| `piPrimeValuation_of_ne` | Lib.CM.FormalGroup.PrimeNotation:78 | 1 |
| `varpiValuation_self` | Lib.CM.FormalGroup.PrimeNotation:113 | 1 |
| `piPrimeValuation_self` | Lib.CM.FormalGroup.PrimeNotation:76 | 1 |
| `hasSum_div_pow_positivePartnerExponents` | Lib.CM.FormalGroup.PrimeNotation:249 | 1 |
| `mem_positivePartnerExponents` | Lib.CM.FormalGroup.PrimeNotation:173 | 1 |
| `mem_partnerExponents` | Lib.CM.FormalGroup.PrimeNotation:170 | 1 |
| `piPrimeValuation_pos` | Lib.CM.FormalGroup.PrimeNotation:80 | 1 |
| `C_dvd_iff_forall_dvd_coeff` | Lib.General.Algebra.SeriesCongruences:256 | 1 |

