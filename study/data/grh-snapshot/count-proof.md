## grh-snapshot：勘定（正規形 ⇒ jet の付値）

根 `New.Parameters.norm_jet_minorProd_le_of_charges`（New.JetEstimates.Divisibility.MinorJetDivisibility:310）。閉包：New の宣言 129（定理 69、行数の合計 1359）、Lib の宣言 145、New のモジュール：`JetEstimates.Divisibility.CongruenceCover`、`JetEstimates.Divisibility.DeductionSum`、`JetEstimates.Divisibility.MinorDirectionJets`、`JetEstimates.Divisibility.MinorJetDivisibility`、`JetEstimates.Divisibility.NullFrames`、`JetEstimates.Divisibility.PredictedDivisibility`、`NumberTheory.Field.PrimePartners`、`NumberTheory.General.FactorialValuation`、`NumberTheory.General.ValuationRingRowOperations`、`Setting.Parameters.FieldTower`、`Setting.Parameters.FieldsAndPlaces`、`ThetaFunction.General.CouplingNormalForm`、`ThetaFunction.ThetaProducts.NormalForm`、`YoungDiagram.General.ColumnCounts`、`YoungDiagram.General.DiagramWeightBounds`、`YoungDiagram.General.ProductsOfMinors`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["CongruenceCover：準備"]
    d8["coveringCongruenceChoice_spec"]
    d22["norm_rpow_sum_cost_eq_prod_congruenceModulus"]
  end
  subgraph s1["DeductionSum：準備"]
    d18["mul_sum_columnBoxOverlapBound_le"]
    d23["summable_deductionAt"]
  end
  subgraph s2["MinorDirectionJets：準備"]
    d17["jet_columnDetProd_subst"]
    d20["norm_jet_le_of_isHomogeneous"]
  end
  subgraph s3["MinorJetDivisibility：準備"]
    d5[["norm_jet_minorProd_le_of_charges"]]
    d6["norm_jet_minorProd_le_of_charges_factorialLoss"]
    d13["dvd_subst_coupling_directionSubst"]
    d14["dvd_subst_coupling_directionSubst_of_charges"]
    d15["dvd_sum_linearSeries_pow_mul_of_dvd_coefficients"]
    d19["norm_jet_columnDetProd_subst"]
  end
  subgraph s4["NullFrames：Changing the directions"]
    d10["directionRowOperations_congruence_spec"]
    d16["exists_congruenceDirectionInputs"]
  end
  subgraph s5["FactorialValuation：準備"]
    d21["norm_prod_factorial_le"]
  end
  subgraph s6["ValuationRingRowOperations：準備"]
    d9["directionRowOperation_spec"]
    d11["directionRowOperations_spec"]
  end
  subgraph s7["FieldTower：準備"]
    d2["chiK_eq_one_of_dvd"]
    d3["dvd_d_add_one_div_four_of_dvd_q₁"]
    d4["irreducible_cyclotomic"]
  end
  subgraph s8["CouplingNormalForm：準備"]
    d0["HasNormalForm.norm_coeff_subst_le_one"]
    d1["HasNormalForm.substFactor_spec"]
    d12["dvd_coeff_subst_couplingSum"]
  end
  subgraph s9["NormalForm：Partners of places and couplings"]
    d7["norm_pow_succ_div_mul_piPrimeInt"]
  end
  d0 --> d1
  d0 --> d12
  d2 --> d3
  d4 --> d2
  d5 --> d6
  d6 --> d0
  d6 --> d4
  d6 --> d7
  d6 --> d14
  d6 --> d16
  d6 --> d18
  d6 --> d19
  d6 --> d20
  d10 --> d8
  d10 --> d11
  d10 --> d22
  d11 --> d9
  d13 --> d15
  d14 --> d13
  d16 --> d10
  d18 --> d23
  d19 --> d17
  d20 --> d21
```

図は推移的な辺を省いた。枠はモジュールの中の節（見出し）ごと。二重枠が根。15 行未満の定理、定義と構造体と、モジュール `New.Reduction.Data` の宣言（合わせて 105 個）は図から省き、それを通る依存はつなぎ直した（下の表には全部ある）。

| 宣言 | 場所 | 種類 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `coveringCongruenceChoice_spec` | JetEstimates.Divisibility.CongruenceCover:133 | thm | 55 | The cost of `coveringCongruenceChoice` equals `columnBoxOverlapBound`, and the chosen congruences cover every pair of heights that is not exempt. |
| `norm_rpow_sum_cost_eq_prod_congruenceModulus` | JetEstimates.Divisibility.CongruenceCover:201 | thm | 60 | Let `c e σ` be a choice of congruences for each exponent `e ∈ S`, place `σ` and partner `pr e σ`, let `κ τ h` be the number of columns of height `h` at the place `τ`, and let `root e` be a `p ^ e`-th root of `π`. |
| `summable_deductionAt` | JetEstimates.Divisibility.DeductionSum:40 | thm | 18 | The sums of deduction terms are summable over `e`: they are bounded by a constant times `p⁻ᵉ`. |
| `mul_sum_columnBoxOverlapBound_le` | JetEstimates.Divisibility.DeductionSum:118 | thm | 18 | Let `d` and `p` be primes, `pr e τ` the partner of the place `τ` and `κ τ h` the number of columns of height `h` at `τ`; only heights below `N` count. |
| `norm_jet_le_of_isHomogeneous` | JetEstimates.Divisibility.MinorDirectionJets:27 | thm | 20 | If the coefficients of degree `l` of the series `G` are integral and `Q` is a homogeneous polynomial of degree `l` with integral coefficients, then the jet `(Q(∂) G)(0)` has valuation at least `l / (p - 1) - card σ * (1 + ⌊log_p l⌋)`. |
| `jet_columnDetProd_subst` | JetEstimates.Divisibility.MinorDirectionJets:149 | thm | 40 | The chain rule for the substitution `z(s)` along the polynomial `P_* = columnDetProd R i'`. |
| `dvd_sum_linearSeries_pow_mul_of_dvd_coefficients` | JetEstimates.Divisibility.MinorJetDivisibility:69 | thm | 28 | If the coefficients of `X_o ^ (p ^ e) * X_q` are divisible by `π` after replacing each `(∑_o z x o * X_o) ^ (p ^ e)` by the sum of its individual powers, then the original sum of products of linear forms is divisible by `π`. |
| `dvd_subst_coupling_directionSubst` | JetEstimates.Divisibility.MinorJetDivisibility:115 | thm | 28 | Let `π` divide `p`. |
| `dvd_subst_coupling_directionSubst_of_charges` | JetEstimates.Divisibility.MinorJetDivisibility:162 | thm | 25 | Let `π` divide `p` and let `marked` be a set of places. |
| `norm_jet_columnDetProd_subst` | JetEstimates.Divisibility.MinorJetDivisibility:188 | thm | 31 | The chain rule in norms for `F(ϖ z)`. |
| `norm_jet_minorProd_le_of_charges_factorialLoss` | JetEstimates.Divisibility.MinorJetDivisibility:227 | thm | 82 | **The count with charges.** Here `P` fixes the prime `d` of `K = ℚ(√-d)`, `P.Φ s` is the set of infinite places of the field of level `s`, the instance `PadicPlace p` is an embedding of `ℂ` into `ℂ_[p]`, and `κ τ h` is the number of columns |
| `norm_jet_minorProd_le_of_charges` | JetEstimates.Divisibility.MinorJetDivisibility:310 | thm | 18 | The bound for a product of minors with the numerical upper bound on the factorial loss. |
| `directionRowOperations_congruence_spec` | JetEstimates.Divisibility.NullFrames:59 | thm | 90 | For any choice of roots and an ordering of the congruence conditions, applying `directionRowOperations` makes the nonexempt pairings divisible by `π` and bounds the determinant cost by the sum of the corresponding `columnBoxOverlapBound` va |
| `exists_congruenceDirectionInputs` | JetEstimates.Divisibility.NullFrames:150 | thm | 25 | **Changing the directions.** Let `π` divide `p` in the integers `valRingCp p` of `ℂ_p`, and let `y τ a k'` be coordinate `a` of direction `k'` at the place `τ`. |
| `norm_prod_factorial_le` | NumberTheory.General.FactorialValuation:15 | thm | 24 | Legendre's bound for a multi-index `d`, of degree `l = d.degree`: the valuation of `∏ (d x)!` is at least `l / (p - 1) - card σ * (1 + ⌊log_p l⌋)`. |
| `directionRowOperation_spec` | NumberTheory.General.ValuationRingRowOperations:24 | thm | 51 | The row operation has determinant dividing the modulus and imposes divisibility on the form. |
| `directionRowOperations_spec` | NumberTheory.General.ValuationRingRowOperations:82 | thm | 21 | The composed operations impose every congruence on the list. |
| `dvd_d_add_one_div_four_of_dvd_q₁` | Setting.Parameters.FieldTower:84 | thm | 18 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d ≡ q₀/2 - 1 mod q₀`. |
| `chiK_eq_one_of_dvd` | Setting.Parameters.FieldTower:109 | thm | 19 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d ≡ q₀/2 - 1 mod q₀`. |
| `irreducible_cyclotomic` | Setting.Parameters.FieldTower:178 | thm | 25 | Let `P : Parameters` consist of the modulus `q₀` and the prime `d`, and let `s` be a natural number. |
| `HasNormalForm.substFactor_spec` | ThetaFunction.General.CouplingNormalForm:214 | thm | 20 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `dvd_coeff_subst_couplingSum` | ThetaFunction.General.CouplingNormalForm:264 | thm | 19 | Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. |
| `HasNormalForm.norm_coeff_subst_le_one` | ThetaFunction.General.CouplingNormalForm:284 | thm | 25 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)`. |
| `norm_pow_succ_div_mul_piPrimeInt` | ThetaFunction.ThetaProducts.NormalForm:68 | thm | 21 | Let `p` be non-split in `K = ℚ(√-d)` (`χ_K(p) ≠ 1`) and let `ϖ` have valuation `ρ_p = varpiValuation P.d p`, which is `1 / (p² - 1)` if `p` is inert and `1 / (2 p - 2)` if `p = d`. |

Lib の入り口：New の宣言が直接使う Lib の宣言 71。フォルダごと：`Lib.General.Algebra`（28）、`Lib.General.NumberTheory`（15）、`Lib.CM.FormalGroup`（13）、`Lib.ClassField.Places`（7）、`Lib.ClassField.GaloisActions`（4）、`Lib.General.LinearAlgebra`（3）、`Lib.Weil.ThetaExpansions`（1）

| よく使う Lib の定理 | 場所 | 使う New の宣言の数 |
|---|---:|---:|
| `dvd_iff_norm_le` | Lib.General.Algebra.SeriesCongruences:332 | 3 |
| `dvd_sum_pow_sub_sum` | Lib.General.Algebra.SeriesCongruences:250 | 2 |
| `PrimeSevenModEight.mod_eight` | Lib.General.NumberTheory.ImaginaryQuadraticField:100 | 2 |
| `norm_p_eq_inv` | Lib.General.Algebra.AdicCompletion:126 | 2 |
| `norm_piPrimeInt` | Lib.CM.FormalGroup.PrimeNotation:341 | 2 |
| `summable_smul_pow_pow` | Lib.General.Algebra.SeriesCongruences:311 | 1 |
| `jet_eq_sum` | Lib.General.Algebra.FockPolynomialOperations:29 | 1 |
| `piPrimeValuation_pos` | Lib.CM.FormalGroup.PrimeNotation:96 | 1 |
| `C_dvd_iff_forall_dvd_coeff` | Lib.General.Algebra.SeriesCongruences:260 | 1 |
| `dvd_of_hasSum` | Lib.General.Algebra.SeriesCongruences:342 | 1 |
| `chiK_eq_legendreSym` | Lib.General.NumberTheory.ImaginaryQuadraticField:66 | 1 |
| `varpiValuation_self` | Lib.CM.FormalGroup.PrimeNotation:129 | 1 |
| `piPrimeValuation_self` | Lib.CM.FormalGroup.PrimeNotation:92 | 1 |
| `chiK_cases` | Lib.General.NumberTheory.ImaginaryQuadraticField:462 | 1 |
| `varpiValuation_of_inert` | Lib.CM.FormalGroup.PrimeNotation:124 | 1 |

