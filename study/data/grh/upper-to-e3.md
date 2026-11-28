## grh：上界の不等式から標準データの jet の評価へ

根（上界の不等式）：`span_short_integralRamified_eq_top`、`indexLe_normalizedPoincare`、`enough_forms`。目標（箱）：`norm_jet_minorProd_jetSeries_le`（Derivatives.Vacuum.Divisibility:198）、`norm_schurJet_jetSeries_le_of_charges`（Derivatives.Vacuum.Divisibility:228）。

根の閉包（New の中の辺、目標は箱）：New の宣言 5743。そのうち**橋**（根から目標への道の上）30（行数 804）。目標に届く根：`span_short_integralRamified_eq_top`、`indexLe_normalizedPoincare`、`enough_forms`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["Reduction"]
    b7[["enough_forms"]]
    b9["exists_colengthDvd_gaugeLe_divisibilityError"]
    b11["exists_le_finrank_iSup_range_normalizedPoincare"]
    b12[["indexLe_normalizedPoincare"]]
    b13["indexLe_of_mem_image_normalizedPoincare"]
    b14["log_invGainFactor_le"]
    b15["norm_invGainFactor"]
    b16["normalizedPoincare_mem_integralVectors"]
    b17[["span_short_integralRamified_eq_top"]]
  end
  subgraph s1["UpperBound.Divisibility"]
    b0["IsChainDatum.gaugeLe_compositeLift_of_isFullMark"]
    b1["IsMarked.ω_ofSplitPlaces_mem_raises"]
    b2["IsWeakChainDatum.exists_lift_eq_chain_scaledHeckeOperator"]
    b3["IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul"]
    b4["IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum"]
    b5["IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark"]
    b6["IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow"]
    b8["exists_colengthDvd_gaugeLe_compositeLift"]
    b10["exists_err_gaugeLe_compositeLift"]
  end
  subgraph s2["UpperBound.Kernels"]
    b18["mem_raises_predictedDivisibility"]
  end
  subgraph tg["目標：標準データの jet の評価"]
    b19(["norm_jet_minorProd_jetSeries_le"])
    b20(["norm_schurJet_jetSeries_le_of_charges"])
  end
  b0 --> b3
  b0 --> b5
  b1 --> b20
  b2 --> b1
  b3 --> b4
  b4 --> b18
  b5 --> b6
  b6 --> b2
  b7 --> b11
  b8 --> b0
  b9 --> b10
  b10 --> b8
  b11 --> b10
  b12 --> b13
  b13 --> b9
  b13 --> b16
  b14 --> b10
  b15 --> b10
  b16 --> b15
  b17 --> b14
  b18 --> b19
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `Reduction.ShortAndEnough` | 10 | 4078 | enough_forms、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `Spanning.SecondMoment` | 4 | 3773 | enough_forms、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `Spanning.Unfolding` | 7 | 1947 | enough_forms、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `UpperBound.Divisibility` | 55 | 1610 | enough_forms、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `Spanning.Bessel` | 3 | 1436 | enough_forms、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `UpperBound.Size` | 22 | 994 | enough_forms、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `UpperBound.Objects` | 43 | 673 | enough_forms、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `Reduction.IntegralTargetForms` | 2 | 647 | indexLe_normalizedPoincare |
| `Determinant.Chain` | 1 | 601 | indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `Reduction.Data` | 69 | 346 | enough_forms、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `Reduction.PrimeSums` | 2 | 174 | span_short_integralRamified_eq_top |
| `UpperBound.Kernels` | 6 | 166 | enough_forms、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `Derivatives.Vacuum` | 2 | 148 | enough_forms、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `Derivatives.Field` | 1 | 79 | enough_forms、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `Derivatives.FormalGroup` | 1 | 33 | enough_forms、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `Reduction.Lattices` | 13 | 30 | enough_forms、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `Derivatives.Divisibility` | 4 | 7 | enough_forms、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `divisibilityError` | Reduction.ShortAndEnough:39 | def | 3 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges | A choice of the numbers `err_l` in the theorem on the divisibility of the composite lift, `New.Data.exists_err_gaugeLe_compositeLift`. |
| `divisibilityError_nonneg` | Reduction.ShortAndEnough:43 | thm | 2 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges |  |
| `divisibilityError_eq_zero` | Reduction.ShortAndEnough:46 | thm | 7 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges | The error `err_l` is zero if `l ≠ N` and either `l` splits in `K` (that is, the value at `l` of the character `chiK P.d` of the imaginary quadratic field `K = ℚ(√-d)` is `1`) or `l` is at least the cut-off `x₁`. |
| `sum_divisibilityError_mul_log_le` | Reduction.ShortAndEnough:54 | thm | 6 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges | For every finite set `U` of natural numbers, the sum over `l ∈ U` of `err_l log l`, with `err_l = D.divisibilityError l`, is at most the unit of loss `D.errorUnit = f a log³ b`. |
| `exists_colengthDvd_gaugeLe_divisibilityError` | Reduction.ShortAndEnough:61 | thm | 23 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges | Fix a prime `l` and an `l`-adic place of `ℂ`, with valuation ring `𝒪 = embValRing`. |
| `gainExponent` | Reduction.ShortAndEnough:87 | def | 3 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges | The integer `g_l = ⌊gain_l - err_l⌋`. |
| `invGainFactor` | Reduction.ShortAndEnough:91 | def | 3 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges | The positive rational number `c_B = ∏ l ^ (-g_l)`, the product taken over the non-split primes below `x₁` and the level `N`. |
| `invGainFactor_pos` | Reduction.ShortAndEnough:106 | thm | 2 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges |  |
| `log_invGainFactor_le` | Reduction.ShortAndEnough:125 | thm | 25 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges | The number `c_B = D.invGainFactor` satisfies `log c_B ≤ -∑ gain_l log l + f a log³ b + b`, the sum taken over the non-split primes `l` below the cut-off `x₁ = D.x₁`. |
| `norm_invGainFactor` | Reduction.ShortAndEnough:151 | thm | 16 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges | For a prime `l`, the absolute value in `ℂ_l` of `c_B = D.invGainFactor` is that of `l ^ (-g_l)`. |
| `normalizedPoincare` | Reduction.ShortAndEnough:183 | def | 4 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges | The map `φ ↦ c_B y`, with `y = #Ḡ · e₀ s c_ss⁻¹ 𝒫 φ`. |
| `normSqAt_normalizedPoincare` | Reduction.ShortAndEnough:227 | thm | 12 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges | The map `D.normalizedPoincare s` is `c_B = D.invGainFactor` times `D.projectedPoincare s`, the map `#Ḡ · e₀ s c_ss⁻¹ 𝒫` from ramified source forms to target forms. |
| `span_short_integralRamified_eq_top` | Reduction.ShortAndEnough:242 | thm | 45 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges | **Theorem A (a).** The source is spanned by the forms `φ` that are integral at every prime `l` and `l`-adic place of `ℂ` and satisfy `‖Θ₁ s 𝔭 φ‖_σ² ≤ exp (main - m rem + f a log⁴ b)` for all `s` in the finite group `D.chosenGL` and all auto |
| `normalizedPoincare_mem_integralVectors` | Reduction.ShortAndEnough:298 | thm | 39 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges | Let `l = ι.1` be the prime below `ι`, let `gain_l = D.gain l` be the divisibility asked of the chain of lifts at `l` and `err_l = D.divisibilityError l` the error allowed in it. |
| `indexLe_of_mem_image_normalizedPoincare` | Reduction.ShortAndEnough:338 | thm | 31 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges | Fix `s` in the finite group `D.chosenGL`. |
| `indexLe_normalizedPoincare` | Reduction.ShortAndEnough:370 | thm | 10 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges | **Theorem A (b).** A finite family `y` of target forms `s 𝔭 φ = D.normalizedPoincare s φ`, with `s` in a set `t` of translates and `φ` in the source `src = D.ramifiedSourceForms` integral at every `ι`, has logarithmic index at most `δ = #t  |
| `range_normalizedPoincare` | Reduction.ShortAndEnough:383 | thm | 7 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges | The range of `D.normalizedPoincare s` (the map `s 𝔭`) is the image of the ramified source forms `D.ramifiedSourceForms` under `D.goodPoincare s = #Ḡ · e₀ s 𝒫`, as the scalars `c_B` and `c_ss⁻¹` in `𝔭` do not vanish. |
| `exists_le_finrank_iSup_range_normalizedPoincare` | Reduction.ShortAndEnough:405 | thm | 37 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges | There is a set `t` of elements of the finite group `D.chosenGL = ∏ GL_r(𝔽_w)` (product over the chosen places `w` above the two level primes) with `#t · dim src ≤ 5 d_T log (1 + 2 b²)` such that the spaces `s 𝔭 src`, `s ∈ t`, span at least  |
| `enough_forms` | Reduction.ShortAndEnough:443 | thm | 11 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges | **Theorem B**, the bound on the dimension spanned by few translates. |
| `IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum` | UpperBound.Divisibility.LocalDivisibility:183 | thm | 34 | norm_jet_minorProd_jetSeries_le | Let `Ψ` be a weak chain datum for the twist `ϑ`, and `p < x₁` a non-split prime (`IsSmallNonsplit`) prime to the norm of the level of `ϑ`. |
| `IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul` | UpperBound.Divisibility.LocalDivisibility:218 | thm | 25 | norm_jet_minorProd_jetSeries_le | The crude bound. |
| `IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark` | UpperBound.Divisibility.LocalDivisibility:244 | thm | 40 | norm_schurJet_jetSeries_le_of_charges | **Valuation.** Let `Ψ` be a weak chain datum for the twist `ϑ` (`New.Data.IsWeakChainDatum`) and let `p` be prime to the norm of the level of `ϑ`. |
| `IsChainDatum.gaugeLe_compositeLift_of_isFullMark` | UpperBound.Divisibility.LocalDivisibility:372 | thm | 27 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges | Let `Ψ` be a chain datum for the twist `ϑ`, with `p` prime to the norm of the level of `ϑ`. |
| `exists_colengthDvd_gaugeLe_compositeLift` | UpperBound.Divisibility.LocalDivisibility:402 | thm | 79 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges | The divisibility at one prime. |
| `exists_err_gaugeLe_compositeLift` | UpperBound.Divisibility.LocalDivisibility:482 | thm | 45 | norm_jet_minorProd_jetSeries_le、norm_schurJet_jetSeries_le_of_charges | **Divisibility of the composite lift.** There are real numbers `err p` with these properties. |
| `mem_raises_neg_divisibilityBound` | UpperBound.Divisibility.ValuationAtNonSplitPrimes:62 | thm | 13 | norm_jet_minorProd_jetSeries_le | At a non-split prime `p` (`χ_K(p) ≠ 1`), a standard datum `φ` of level one for the kernel `D.liftKernel ϑ j` of the lift from `X_j` to `X_{j+1}` multiplies `p`-adic gauges by at most `p ^ (-D.divisibilityBound p j ∅)`. |
| `IsMarked.ω_ofSplitPlaces_mem_raises` | UpperBound.Divisibility.ValuationAtNonSplitPrimes:292 | thm | 68 | norm_schurJet_jetSeries_le_of_charges | **One lift, evaluated at a neighbor.** Let `Λ` be a marked set of primes of the CM field `E = D.E` above `p`, and let `ϑ` be a twist. |
| `IsWeakChainDatum.exists_lift_eq_chain_scaledHeckeOperator` | UpperBound.Divisibility.ValuationAtNonSplitPrimes:868 | thm | 106 | norm_schurJet_jetSeries_le_of_charges | Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the coefficients, on tuples `x = (x_j)` of finite adelic matrices, of a jointly invariant sum of the tensors `⊗_j D.translateDatum x j`. |
| `IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow` | UpperBound.Divisibility.ValuationAtNonSplitPrimes:975 | thm | 53 | norm_schurJet_jetSeries_le_of_charges | Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the coefficients, on tuples `x = (x_j)` of finite adelic matrices, of a jointly invariant sum of the tensors `⊗_j D.translateDatum x j`. |
| `mem_raises_predictedDivisibility` | UpperBound.Kernels.ThetaLiftGauge:327 | thm | 28 | norm_jet_minorProd_jetSeries_le | One lift at a prime `p` that is not split in `P.K = ℚ(√(-P.d))`. |

