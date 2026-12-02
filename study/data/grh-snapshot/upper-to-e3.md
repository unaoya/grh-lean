## grh-snapshot：上界の不等式から標準データの jet の評価へ

根（上界の不等式）：`span_short_integralRamified_eq_top`、`indexLe_normalizedPoincare`、`exists_le_finrank_iSup_map_goodPoincare`。目標（箱）：`norm_schurJet_jetSeries_le_of_charges`（JetEstimates.Vacuum.Divisibility:140）。

根の閉包（New の中の辺、目標は箱）：New の宣言 6342。そのうち**橋**（根から目標への道の上）16（行数 549）。目標に届く根：`indexLe_normalizedPoincare`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["JetEstimates.Divisibility"]
    b1["IsMarked.ω_ofSplitPlaces_mem_raises"]
  end
  subgraph s1["JetEstimates.Kernels"]
    b9["mem_raises_predictedDivisibility"]
  end
  subgraph s2["UpperBound"]
    b7[["indexLe_normalizedPoincare"]]
  end
  subgraph s3["UpperBound.Divisibility"]
    b3["IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul"]
    b4["IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum"]
    b8["localSourceModule_spec"]
  end
  subgraph s4["UpperBound.Divisibility.ExceptionalPrimes"]
    b0["IsChainDatum.gaugeLe_compositeLift_of_isFullMark"]
    b2["IsWeakChainDatum.datumTransfer_spec"]
    b5["IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark"]
    b6["IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow"]
  end
  subgraph tg["目標"]
    b10(["norm_schurJet_jetSeries_le_of_charges"])
  end
  b0 --> b3
  b0 --> b5
  b1 --> b10
  b2 --> b1
  b3 --> b4
  b4 --> b9
  b5 --> b6
  b6 --> b2
  b7 --> b8
  b8 --> b0
  b9 --> b10
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `UpperBound.TheoremAIndex` | 3 | 2577 | indexLe_normalizedPoincare |
| `UpperBound.NormalizedPoincare` | 1 | 2508 | indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `UpperBound.Divisibility` | 15 | 1670 | indexLe_normalizedPoincare |
| `ThetaLift.Chain` | 8 | 634 | indexLe_normalizedPoincare |
| `ThetaLift.TargetLattice` | 1 | 605 | indexLe_normalizedPoincare |
| `ThetaLift.ChainDatumExpansion` | 2 | 578 | indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `ThetaLift.ColumnLiftData` | 11 | 473 | indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `AutomorphicForm.RamifiedSourceForms` | 4 | 358 | exists_le_finrank_iSup_map_goodPoincare、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `NumberTheory.Fields` | 27 | 351 | exists_le_finrank_iSup_map_goodPoincare、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `JetEstimates.Divisibility` | 14 | 319 | indexLe_normalizedPoincare |
| `AutomorphicForm.Levels` | 6 | 307 | exists_le_finrank_iSup_map_goodPoincare、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `AutomorphicForm.Forms` | 2 | 305 | exists_le_finrank_iSup_map_goodPoincare、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `AutomorphicForm.Spaces` | 1 | 288 | exists_le_finrank_iSup_map_goodPoincare、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `YoungDiagram.MarkedDiagramCounts` | 1 | 243 | indexLe_normalizedPoincare |
| `AutomorphicForm.MarkedHeckeOperators` | 3 | 227 | indexLe_normalizedPoincare |
| `NumberTheory.Size` | 18 | 211 | indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `JetEstimates.Kernels` | 1 | 167 | indexLe_normalizedPoincare |
| `ThetaFunction.Vacuum` | 2 | 158 | indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `YoungDiagram.LiftIndicesAndLabels` | 8 | 125 | exists_le_finrank_iSup_map_goodPoincare、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `Setting.Magnitudes` | 17 | 121 | exists_le_finrank_iSup_map_goodPoincare、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `YoungDiagram.Parameters` | 1 | 113 | exists_le_finrank_iSup_map_goodPoincare、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `YoungDiagram.LiftRanks` | 1 | 97 | exists_le_finrank_iSup_map_goodPoincare、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `YoungDiagram.TargetParameter` | 1 | 83 | exists_le_finrank_iSup_map_goodPoincare、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `AutomorphicForm.SourceForms` | 2 | 80 | exists_le_finrank_iSup_map_goodPoincare、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `Setting.AdmissibleData` | 24 | 75 | exists_le_finrank_iSup_map_goodPoincare、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `YoungDiagram.Weights` | 3 | 68 | exists_le_finrank_iSup_map_goodPoincare、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `Setting.LiftIndices` | 3 | 53 | exists_le_finrank_iSup_map_goodPoincare、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `Lattice.TwistedLattice` | 9 | 29 | indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `Setting.FieldsAndPlaces` | 10 | 23 | exists_le_finrank_iSup_map_goodPoincare、indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `AutomorphicForm.DiagonalWeight` | 2 | 11 | indexLe_normalizedPoincare |
| `Lattice.Colength` | 6 | 6 | indexLe_normalizedPoincare |
| `AutomorphicForm.GaugeBounds` | 3 | 3 | indexLe_normalizedPoincare |
| `YoungDiagram.TruncatedDiagramCounts` | 3 | 3 | indexLe_normalizedPoincare |
| `Lattice.Heights` | 2 | 2 | indexLe_normalizedPoincare、span_short_integralRamified_eq_top |
| `ThetaLift.LiftChains` | 1 | 1 | indexLe_normalizedPoincare、span_short_integralRamified_eq_top |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `IsMarked.ω_ofSplitPlaces_mem_raises` | JetEstimates.Divisibility.NeighborLiftValuation:265 | thm | 68 | norm_schurJet_jetSeries_le_of_charges | **One lift, evaluated at a neighbor.** Let `Λ` be a marked set of primes of the CM field `E = D.E` above `p`, and let `ϑ` be a twist. |
| `mem_raises_neg_divisibilityBound` | JetEstimates.Divisibility.StandardLiftValuation:26 | thm | 13 | norm_schurJet_jetSeries_le_of_charges | At a non-split prime `p` (`χ_K(p) ≠ 1`), a standard datum `φ` of level one for the kernel `D.liftKernel ϑ j` of the lift from `X_j` to `X_{j+1}` multiplies `p`-adic gauges by at most `p ^ (-D.divisibilityBound p j ∅)`. |
| `mem_raises_predictedDivisibility` | JetEstimates.Kernels.ThetaLiftGauge:170 | thm | 28 | norm_schurJet_jetSeries_le_of_charges | One lift at a prime `p` that is not split in `P.K = ℚ(√(-P.d))`. |
| `IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark` | UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation:26 | thm | 35 | norm_schurJet_jetSeries_le_of_charges | **Valuation.** Let `Ψ` be a weak chain datum for the twist `ϑ` (`New.Data.IsWeakChainDatum`) and let `p` be prime to the norm of the level of `ϑ`. |
| `IsChainDatum.gaugeLe_compositeLift_of_isFullMark` | UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation:95 | thm | 25 | norm_schurJet_jetSeries_le_of_charges | Let `Ψ` be a chain datum for the twist `ϑ`, with `p` prime to the norm of the level of `ϑ`. |
| `IsWeakChainDatum.datumTransfer_spec` | UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes:154 | thm | 118 | norm_schurJet_jetSeries_le_of_charges | Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the coefficients, on tuples `x = (x_j)` of finite adelic matrices, of a jointly invariant sum of the tensors `⊗_j D.translateDatum x j`. |
| `IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow` | UpperBound.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes:273 | thm | 56 | norm_schurJet_jetSeries_le_of_charges | Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the coefficients, on tuples `x = (x_j)` of finite adelic matrices, of a jointly invariant sum of the tensors `⊗_j D.translateDatum x j`. |
| `localSourceModule_spec` | UpperBound.Divisibility.LocalDivisibility:109 | thm | 92 | norm_schurJet_jetSeries_le_of_charges | The divisibility at one prime. |
| `IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum` | UpperBound.Divisibility.RestrictedChainValuation:77 | thm | 28 | norm_schurJet_jetSeries_le_of_charges | Let `Ψ` be a weak chain datum for the twist `ϑ`, and `p < x₁` a non-split prime (`IsSmallNonsplit`) prime to the norm of the level of `ϑ`. |
| `IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul` | UpperBound.Divisibility.RestrictedChainValuation:106 | thm | 22 | norm_schurJet_jetSeries_le_of_charges | The crude bound. |
| `colengthDvd_comap_normalizedPoincare` | UpperBound.TheoremAIndex:108 | thm | 12 | norm_schurJet_jetSeries_le_of_charges | Pulling back the integral vectors by a normalized translate costs at most the local source colength at `ι ∣ p`. |
| `indexAtLe_of_mem_image_normalizedPoincare` | UpperBound.TheoremAIndex:121 | thm | 9 | norm_schurJet_jetSeries_le_of_charges | At `ι ∣ p`, a family in a single normalized translate of the ramified source integral at `ι` has index at most the local source exponent. |
| `indexAtLe_normalizedPoincare` | UpperBound.TheoremAIndex:131 | thm | 8 | norm_schurJet_jetSeries_le_of_charges | **Theorem A (b).** At `ι ∣ p`, a family of normalized Poincaré forms from the ramified source integral at `ι` and translates in `t` has index at most `#t * D.localSourceExponent p`. |
| `localSourceExponent_le_allowedLoss_mul_finrank` | UpperBound.TheoremAIndex:174 | thm | 5 | norm_schurJet_jetSeries_le_of_charges | The local source exponent at `ι ∣ p` is at most the permitted loss times the source dimension. |
| `indexAtLe_normalizedPoincare_le_allowedLoss` | UpperBound.TheoremAIndex:180 | thm | 11 | norm_schurJet_jetSeries_le_of_charges | A family from translates of the source integral everywhere has the numerical bound from Theorem A (b) at every finite place. |
| `indexLe_normalizedPoincare` | UpperBound.TheoremAIndex:192 | thm | 19 | norm_schurJet_jetSeries_le_of_charges | The summed index bound from Theorem A (b). |

