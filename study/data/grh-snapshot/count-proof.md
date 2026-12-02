## grh-snapshot：勘定（正規形 ⇒ jet の付値）

根 `New.Parameters.norm_jet_minorProd_le_of_hasNormalForm`（New.JetEstimates.Divisibility.MinorJetDivisibility:663）。閉包：New の宣言 127（定理 67、行数の合計 1402）、Lib の宣言 156、New のモジュール：`JetEstimates.Divisibility.MinorJetDivisibility`、`JetEstimates.Divisibility.NullFrames`、`Setting.FieldsAndPlaces`、`ThetaFunction.FormalGroup.NormalForm`、`ThetaFunction.FormalGroup.ThetaProducts`、`YoungDiagram.TruncatedDiagramCounts`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["MinorJetDivisibility：準備"]
    d5["norm_jet_minorProd_le_of_charges"]
    d6[["norm_jet_minorProd_le_of_hasNormalForm"]]
    d7["norm_jet_minorProd_le_of_isChargeExponent"]
    d13["dvd_subst_coupling"]
    d14["dvd_subst_coupling_directionSubst"]
    d15["dvd_subst_coupling_directionSubst_of_charges"]
    d17["jet_columnDetProd_subst"]
    d18["mul_sum_deductionTerm_le"]
    d19["mul_tsum_deductionAt"]
    d20["norm_jet_columnDetProd_subst"]
    d21["norm_jet_le_of_isHomogeneous"]
    d22["norm_prod_factorial_le"]
    d24["summable_deductionAt"]
  end
  subgraph s1["NullFrames：Changing the directions"]
    d9["coveringCongruenceChoice_spec"]
    d10["directionRowOperation_spec"]
    d11["directionRowOperations_spec"]
    d16["exists_congruenceDirectionInputs"]
    d23["norm_rpow_sum_cost_eq_prod_congruenceModulus"]
  end
  subgraph s2["FieldsAndPlaces：The parameters q₀, d, the field E and its group Φ of infinite places"]
    d2["chiK_eq_one_of_dvd"]
    d3["dvd_d_add_one_div_four_of_dvd_q₁"]
    d4["irreducible_cyclotomic"]
  end
  subgraph s3["NormalForm：準備"]
    d0["HasNormalForm.norm_coeff_subst_le_one"]
    d1["HasNormalForm.substFactor_spec"]
    d12["dvd_coeff_subst_couplingSum"]
  end
  subgraph s4["ThetaProducts：Partners of places and couplings"]
    d8["norm_pow_succ_div_mul_piPrimeInt"]
  end
  d0 --> d1
  d0 --> d12
  d2 --> d3
  d4 --> d2
  d5 --> d7
  d5 --> d18
  d6 --> d5
  d7 --> d0
  d7 --> d4
  d7 --> d8
  d7 --> d15
  d7 --> d16
  d7 --> d20
  d7 --> d21
  d11 --> d10
  d14 --> d13
  d15 --> d14
  d16 --> d9
  d16 --> d11
  d16 --> d23
  d18 --> d19
  d19 --> d24
  d20 --> d17
  d21 --> d22
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。15 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data` の宣言（合わせて 102 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `norm_prod_factorial_le` | JetEstimates.Divisibility.MinorJetDivisibility:72 | thm | 24 | Legendre's bound for a multi-index `d`, of degree `l = d.degree`: the valuation of `∏ (d x)!` is at least `l / (p - 1) - card σ * (1 + ⌊log_p l⌋)`. |
| `norm_jet_le_of_isHomogeneous` | JetEstimates.Divisibility.MinorJetDivisibility:97 | thm | 17 | If the coefficients of degree `l` of the series `G` are integral and `Q` is a homogeneous polynomial of degree `l` with integral coefficients, then the jet `(Q(∂) G)(0)` has valuation at least `l / (p - 1) - card σ * (1 + ⌊log_p l⌋)`. |
| `jet_columnDetProd_subst` | JetEstimates.Divisibility.MinorJetDivisibility:206 | thm | 40 | The chain rule for the substitution `z(s)` along the polynomial `P_* = columnDetProd R i'`. |
| `dvd_subst_coupling` | JetEstimates.Divisibility.MinorJetDivisibility:254 | thm | 29 | Let `π` divide `p`, let `α` be the index type of the entries at one place, and substitute linear forms `∑_o z x o * s_o` for the variables `X_x`, `x = (τ, a) ∈ Φ × α`, of the coupling `Γ_e = ∑ X_(τ, a) ^ p ^ e * X_(pr e τ, a)`. |
| `dvd_subst_coupling_directionSubst` | JetEstimates.Divisibility.MinorJetDivisibility:284 | thm | 28 | Let `π` divide `p`. |
| `dvd_subst_coupling_directionSubst_of_charges` | JetEstimates.Divisibility.MinorJetDivisibility:340 | thm | 25 | Let `π` divide `p` and let `marked` be a set of places. |
| `norm_jet_columnDetProd_subst` | JetEstimates.Divisibility.MinorJetDivisibility:366 | thm | 31 | The chain rule in norms for `F(ϖ z)`. |
| `summable_deductionAt` | JetEstimates.Divisibility.MinorJetDivisibility:455 | thm | 18 | The sums of deduction terms are summable over `e`: they are bounded by a constant times `p⁻ᵉ`. |
| `mul_tsum_deductionAt` | JetEstimates.Divisibility.MinorJetDivisibility:474 | thm | 39 | The deduction is `γ_p B` less the predicted divisibility. |
| `mul_sum_deductionTerm_le` | JetEstimates.Divisibility.MinorJetDivisibility:514 | thm | 18 | Let `d` and `p` be primes, `pr e τ` the partner of the place `τ` and `κ τ h` the number of columns of height `h` at `τ`; only heights below `N` count. |
| `norm_jet_minorProd_le_of_isChargeExponent` | JetEstimates.Divisibility.MinorJetDivisibility:540 | thm | 77 | The count with charges, with the deduction cut at `⌊log_p B⌋`. |
| `norm_jet_minorProd_le_of_charges` | JetEstimates.Divisibility.MinorJetDivisibility:618 | thm | 44 | **The count with charges.** Here `P` fixes the prime `d` of `K = ℚ(√-d)`, `P.Φ s` is the set of infinite places of the field of level `s`, the instance `PadicPlace p` is an embedding of `ℂ` into `ℂ_[p]`, and `κ τ h` is the number of columns |
| `norm_jet_minorProd_le_of_hasNormalForm` | JetEstimates.Divisibility.MinorJetDivisibility:663 | thm | 28 | **The count.** Here `P` fixes the prime `d` of `K = ℚ(√-d)`, `P.Φ s` is the set of infinite places of the field of level `s`, and the instance `PadicPlace p` is an embedding of `ℂ` into `ℂ_[p]`. |
| `directionRowOperation_spec` | JetEstimates.Divisibility.NullFrames:55 | thm | 51 | The row operation has determinant dividing the modulus and imposes divisibility on the form. |
| `directionRowOperations_spec` | JetEstimates.Divisibility.NullFrames:113 | thm | 21 | The composed operations impose every congruence on the list. |
| `coveringCongruenceChoice_spec` | JetEstimates.Divisibility.NullFrames:284 | thm | 53 | The cost of `coveringCongruenceChoice` equals `deductionTerm`, and the chosen congruences cover every pair of heights that is not exempt. |
| `norm_rpow_sum_cost_eq_prod_congruenceModulus` | JetEstimates.Divisibility.NullFrames:350 | thm | 60 | Let `c e σ` be a choice of congruences for each exponent `e ∈ S`, place `σ` and partner `pr e σ`, let `κ τ h` be the number of columns of height `h` at the place `τ`, and let `root e` be a `p ^ e`-th root of `π`. |
| `exists_congruenceDirectionInputs` | JetEstimates.Divisibility.NullFrames:437 | thm | 99 | **Changing the directions.** Let `π` divide `p` in the integers `valRingCp p` of `ℂ_p`, and let `y τ a k'` be coordinate `a` of direction `k'` at the place `τ`. |
| `dvd_d_add_one_div_four_of_dvd_q₁` | Setting.FieldsAndPlaces:119 | thm | 18 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d ≡ q₀/2 - 1 mod q₀`. |
| `chiK_eq_one_of_dvd` | Setting.FieldsAndPlaces:144 | thm | 19 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d ≡ q₀/2 - 1 mod q₀`. |
| `irreducible_cyclotomic` | Setting.FieldsAndPlaces:211 | thm | 25 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d`, and let `s` be a natural number. |
| `HasNormalForm.substFactor_spec` | ThetaFunction.FormalGroup.NormalForm:197 | thm | 25 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `dvd_coeff_subst_couplingSum` | ThetaFunction.FormalGroup.NormalForm:252 | thm | 19 | Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. |
| `HasNormalForm.norm_coeff_subst_le_one` | ThetaFunction.FormalGroup.NormalForm:272 | thm | 25 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)`. |
| `norm_pow_succ_div_mul_piPrimeInt` | ThetaFunction.FormalGroup.ThetaProducts:115 | thm | 21 | Let `p` be non-split in `K = ℚ(√-d)` (`χ_K(p) ≠ 1`) and let `ϖ` have valuation `ρ_p = varpiValuation P.d p`, which is `1 / (p² - 1)` if `p` is inert and `1 / (2 p - 2)` if `p = d`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 76。フォルダごと：`Lib.General.Algebra`（28）、`Lib.CM.FormalGroup`（18）、`Lib.General.NumberTheory`（15）、`Lib.ClassField.Places`（7）、`Lib.ClassField.GaloisActions`（4）、`Lib.GLn.SchurModule`（3）、`Lib.Weil.ThetaExpansions`（1）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `dvd_iff_norm_le` | Lib.General.Algebra.SeriesCongruences:332 | 3 |
| `dvd_sum_pow_sub_sum` | Lib.General.Algebra.SeriesCongruences:250 | 2 |
| `PrimeSevenModEight.mod_eight` | Lib.General.NumberTheory.ImaginaryQuadraticField:100 | 2 |
| `norm_piPrimeInt` | Lib.CM.FormalGroup.PrimeNotation:341 | 2 |
| `norm_p_eq_inv` | Lib.General.Algebra.AdicCompletion:126 | 2 |
| `summable_smul_pow_pow` | Lib.General.Algebra.SeriesCongruences:311 | 1 |
| `jet_monomial` | Lib.General.Algebra.FockPolynomialOperations:44 | 1 |
| `C_dvd_iff_forall_dvd_coeff` | Lib.General.Algebra.SeriesCongruences:260 | 1 |
| `dvd_of_hasSum` | Lib.General.Algebra.SeriesCongruences:342 | 1 |
| `chiK_eq_legendreSym` | Lib.General.NumberTheory.ImaginaryQuadraticField:66 | 1 |
| `piPrimeValuation_pos` | Lib.CM.FormalGroup.PrimeNotation:96 | 1 |
| `piPrimeInt_dvd_natCast` | Lib.CM.FormalGroup.PrimeNotation:345 | 1 |
| `varpiValuation_self` | Lib.CM.FormalGroup.PrimeNotation:129 | 1 |
| `piPrimeValuation_self` | Lib.CM.FormalGroup.PrimeNotation:92 | 1 |
| `chiK_cases` | Lib.General.NumberTheory.ImaginaryQuadraticField:462 | 1 |

