## grh-snapshot：正規形から ③ jet の付値 ≥ s_fin

評価の頂点 `New.Parameters.norm_schurJet_jetSeries_le_of_charges`（New.JetEstimates.Divisibility.VacuumJetBounds:185）。閉包（New の部分。正規形の存在定理と定義は箱）：426 宣言。そのうち**正規形の側** 12（箱を含む）、**ほかの入力** 414。正規形の側が直接使うほかの入力（入口）63。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph NF["正規形の側"]
    a0(["箱：HasNormalForm"])
    a1["性質：HasNormalForm.norm_coeff_subst_le_one"]
    a2["性質：HasNormalForm.prefactor_integral"]
    a3["性質：HasNormalForm.rescale"]
    a4["性質：HasNormalForm.seriesToCp_substFactor"]
    a5["性質：HasNormalForm.substFactor"]
    a6["性質：HasNormalForm.substFactor_spec"]
    a7(["箱：hasNormalForm_atRoot"])
    a8["hasNormalForm_jetSeries_atRoot"]
    a9["性質：norm_jet_minorProd_le_of_charges_factorialLoss"]
    a10[["norm_schurJet_jetSeries_le_of_charges"]]
    a11["norm_schurJet_jetSeries_le_of_charges_factorialLoss"]
  end
  subgraph OT["ほかの入力（入口のモジュール）"]
    subgraph f0["JetEstimates.Divisibility"]
      o0[/"DeductionSum（1、14）"/]
      o1[/"MinorDirectionJets（9、13）"/]
      o2[/"MinorJetDivisibility（4、17）"/]
      o3[/"NullFrames（2、42）"/]
      o4[/"PredictedDivisibility（2、8）"/]
      o5[/"SchurEntryBounds（2、6）"/]
    end
    subgraph f1["NumberTheory.Field"]
      o6[/"PrimePartners（1、33）"/]
      o7[/"WeilData（1、86）"/]
    end
    subgraph f2["Setting.Parameters"]
      o8[/"FieldTower（10、19）"/]
      o9[/"FieldsAndPlaces（1、23）"/]
    end
    subgraph f3["ThetaFunction"]
      o15[/"JetNormalForm（2、272）"/]
    end
    subgraph f4["ThetaFunction.CMConstants"]
      o10[/"CMCurve（2、8）"/]
    end
    subgraph f5["ThetaFunction.CurveTheta"]
      o11[/"Exponent（1、27）"/]
    end
    subgraph f6["ThetaFunction.General"]
      o12[/"CouplingNormalForm（9、15）"/]
      o13[/"DaggerForms（1、2）"/]
      o14[/"LinearSubstitution（1、1）"/]
    end
    subgraph f7["ThetaFunction.JetScale"]
      o16[/"Periods（4、111）"/]
    end
    subgraph f8["ThetaFunction.SpaceTheta"]
      o17[/"JetLines（1、1）"/]
      o18[/"VacuumData（1、161）"/]
      o19[/"VacuumLattice（1、11）"/]
    end
    subgraph f9["ThetaFunction.ThetaProducts"]
      o20[/"NormalForm（1、9）"/]
      o21[/"Resolution（3、4）"/]
    end
    subgraph f10["YoungDiagram.General"]
      o22[/"ColumnCounts（1、1）"/]
      o23[/"DiagramWeightBounds（1、5）"/]
      o24[/"ProductsOfMinors（1、1）"/]
    end
  end
  a1 --> a6
  a2 --> a0
  a3 --> a6
  a4 --> a5
  a5 --> a2
  a6 --> a4
  a7 --> a0
  a8 --> a3
  a8 --> a7
  a9 --> a1
  a10 --> a11
  a11 --> a8
  a11 --> a9
  NF -.-> o0
  NF -.-> o1
  NF -.-> o2
  NF -.-> o3
  NF -.-> o4
  NF -.-> o5
  NF -.-> o6
  NF -.-> o7
  NF -.-> o8
  NF -.-> o9
  NF -.-> o10
  NF -.-> o11
  NF -.-> o12
  NF -.-> o13
  NF -.-> o14
  NF -.-> o15
  NF -.-> o16
  NF -.-> o17
  NF -.-> o18
  NF -.-> o19
  NF -.-> o20
  NF -.-> o21
  NF -.-> o22
  NF -.-> o23
  NF -.-> o24
```

実線：正規形の側の中の依存（推移的な辺は省いた）。点線：正規形の側の宣言のどれかが、そのモジュールの入口を直接使う（どの宣言がどれを使うかは下の表）。二重枠が評価の頂点、丸が箱（正規形の存在定理と定義）、「性質：」は正規形の存在定理には届かず定義にだけ届く宣言（正規形を仮定にとる補題）。台形の括弧は（入口の数、入口から届く New の宣言の数。正規形の側は除く）。

### 正規形の側の宣言

| 宣言 | 場所 | 役割 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `norm_jet_minorProd_le_of_charges_factorialLoss` | JetEstimates.Divisibility.MinorJetDivisibility:227 | 性質（定義だけ） | 82 | For `P_y = minorProd i' y` and `κ° = eraseHeightOne κ marked`, the sum `v(jet P_y F) + fillingCharge w i'` is at least the predicted divisibility of `κ°` plus `gammaPrime P.d p * (B - boxes κ° N) - directionJetFactorialLoss p f N B`. |
| `norm_schurJet_jetSeries_le_of_charges_factorialLoss` | JetEstimates.Divisibility.VacuumJetBounds:140 | 存在定理を使う | 44 | **Divisibility of Schur entries at a non-split prime `p`.** Let `f` be standard data of level one on the space `Hom(stdSpace n, stdSpace n')` of `n' × n` matrices, and `c` a `p`-integral number. |
| `norm_schurJet_jetSeries_le_of_charges` | JetEstimates.Divisibility.VacuumJetBounds:185 | 評価の頂点 | 24 | The bound on each Schur jet with the factorial loss replaced by `card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max B 1))`, where `N` is the target rank and `B` counts the boxes below height `N` before columns are erased. |
| `HasNormalForm` | ThetaFunction.General.CouplingNormalForm:69 | 箱 | 8 | `F` has the normal form with the given numbers `ϖ` and `λ_{e j} = l e j`: `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral and `c_ϖ = ϖ ^ (p + 1) / p`. |
| `HasNormalForm.prefactor_integral` | ThetaFunction.General.CouplingNormalForm:207 | 性質（定義だけ） | 7 | In the normal form every coefficient of `F(ϖ z) * exp (-c_ϖ Ξ)` lies in the valuation ring. |
| `HasNormalForm.substFactor` | ThetaFunction.General.CouplingNormalForm:215 | 性質（定義だけ） | 5 | The integral factor after substituting the series `Z`. |
| `HasNormalForm.seriesToCp_substFactor` | ThetaFunction.General.CouplingNormalForm:221 | 性質（定義だけ） | 11 | Mapping the integral substituted factor into `ℂ_[p]` gives the substitution in the explicit prefactor `F(ϖ z) * exp (-c_ϖ Ξ)`. |
| `HasNormalForm.substFactor_spec` | ThetaFunction.General.CouplingNormalForm:233 | 性質（定義だけ） | 20 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `HasNormalForm.rescale` | ThetaFunction.General.CouplingNormalForm:254 | 性質（定義だけ） | 15 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `HasNormalForm.norm_coeff_subst_le_one` | ThetaFunction.General.CouplingNormalForm:303 | 性質（定義だけ） | 25 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)`. |
| `hasNormalForm_jetSeries_atRoot` | ThetaFunction.JetNormalForm:129 | 存在定理を使う | 40 | **Normal form at a non-split prime.** Let `V` be a standard hermitian space over the cyclotomic extension `E = P.E s` of `ℚ(√-d)` (`IsStd`: all signs are `+1` and the adelic point is the identity matrix), and let `p` be non-split: the chara |
| `hasNormalForm_atRoot` | ThetaFunction.ThetaProducts.NormalForm:374 | 箱 | 44 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be  |

### ほかの入力の入口（モジュール順）

| 入口の宣言 | 場所 | 種類 | 届く New の宣言 | 使う正規形の側の宣言 |
|---|---:|---:|---:|---:|
| `mul_sum_columnBoxOverlapBound_le` | JetEstimates.Divisibility.DeductionSum:118 | thm | 14 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `DirectionVar` | JetEstimates.Divisibility.MinorDirectionJets:55 | def | 1 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `card_directionVar` | JetEstimates.Divisibility.MinorDirectionJets:76 | thm | 2 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `columnDetProd` | JetEstimates.Divisibility.MinorDirectionJets:112 | def | 2 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `directionJetFactorialLoss` | JetEstimates.Divisibility.MinorDirectionJets:49 | def | 1 | norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `directionJetFactorialLoss_le` | JetEstimates.Divisibility.MinorDirectionJets:191 | thm | 5 | norm_schurJet_jetSeries_le_of_charges |
| `directionSubst` | JetEstimates.Divisibility.MinorDirectionJets:91 | def | 2 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `isHomogeneous_columnDetProd` | JetEstimates.Divisibility.MinorDirectionJets:138 | thm | 5 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `map_columnDetProd` | JetEstimates.Divisibility.MinorDirectionJets:120 | thm | 3 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `norm_jet_le_of_isHomogeneous` | JetEstimates.Divisibility.MinorDirectionJets:27 | thm | 2 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `IsChargeExponent` | JetEstimates.Divisibility.MinorJetDivisibility:144 | def | 1 | norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `dvd_subst_coupling_directionSubst_of_charges` | JetEstimates.Divisibility.MinorJetDivisibility:162 | thm | 10 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `fillingCharge` | JetEstimates.Divisibility.MinorJetDivisibility:153 | def | 1 | norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `norm_jet_columnDetProd_subst` | JetEstimates.Divisibility.MinorJetDivisibility:188 | thm | 9 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `directionRowCombination` | JetEstimates.Divisibility.NullFrames:43 | def | 1 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `exists_congruenceDirectionInputs` | JetEstimates.Divisibility.NullFrames:154 | thm | 42 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `IsExemptPair` | JetEstimates.Divisibility.PredictedDivisibility:13 | def | 1 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `predictedDivisibility` | JetEstimates.Divisibility.PredictedDivisibility:27 | def | 7 | norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `map_schurJet_apply_of_fitsRanks` | JetEstimates.Divisibility.SchurEntryBounds:25 | thm | 1 | norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `mul_norm_schurJet_le_of_minorProd_bound` | JetEstimates.Divisibility.SchurEntryBounds:76 | thm | 5 | norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `partner` | NumberTheory.Field.PrimePartners:13 | def | 33 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `instWeilDataE` | NumberTheory.Field.WeilData:309 | def | 86 | hasNormalForm_jetSeries_atRoot、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `Parameters` | Setting.Parameters.FieldTower:26 | inductive | 1 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `E` | Setting.Parameters.FieldTower:163 | def | 7 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `K` | Setting.Parameters.FieldTower:140 | def | 3 | hasNormalForm_jetSeries_atRoot、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `chiK_eq_one_of_dvd` | Setting.Parameters.FieldTower:109 | thm | 14 | hasNormalForm_jetSeries_atRoot |
| `d` | Setting.Parameters.FieldTower:36 | def | 2 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `instFieldE` | Setting.Parameters.FieldTower:166 | def | 8 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `instNumberFieldE` | Setting.Parameters.FieldTower:166 | thm | 9 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `instPrimeSevenModEight` | Setting.Parameters.FieldTower:50 | thm | 6 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `q₁` | Setting.Parameters.FieldTower:77 | def | 4 | hasNormalForm_jetSeries_atRoot |
| `Φ` | Setting.Parameters.FieldTower:168 | def | 9 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `instCMTypeE` | Setting.Parameters.FieldsAndPlaces:105 | def | 23 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `cmCurve` | ThetaFunction.CMConstants.CMCurve:21 | def | 7 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `cmPeriod` | ThetaFunction.CMConstants.CMCurve:27 | def | 7 | hasNormalForm_jetSeries_atRoot |
| `exponentCouplingCoefficient` | ThetaFunction.CurveTheta.Exponent:810 | def | 27 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot |
| `HasNormalForm.prefactor_eq` | ThetaFunction.General.CouplingNormalForm:194 | thm | 7 | HasNormalForm.prefactor_integral、HasNormalForm.substFactor_spec |
| `constantCoeff_couplingSum` | ThetaFunction.General.CouplingNormalForm:117 | thm | 5 | HasNormalForm.norm_coeff_subst_le_one、HasNormalForm.substFactor_spec |
| `coupling` | ThetaFunction.General.CouplingNormalForm:58 | def | 1 | HasNormalForm.norm_coeff_subst_le_one |
| `couplingSum` | ThetaFunction.General.CouplingNormalForm:63 | def | 2 | HasNormalForm、HasNormalForm.norm_coeff_subst_le_one、HasNormalForm.prefactor_integral、HasNormalForm.rescale、HasNormalForm.substFactor_spec、hasNormalForm_atRoot |
| `dvd_coeff_subst_couplingSum` | ThetaFunction.General.CouplingNormalForm:283 | thm | 7 | HasNormalForm.norm_coeff_subst_le_one |
| `norm_coeff_expSubst_smul_le_one` | ThetaFunction.General.CouplingNormalForm:150 | thm | 1 | HasNormalForm.norm_coeff_subst_le_one |
| `normalPrefactor` | ThetaFunction.General.CouplingNormalForm:188 | def | 3 | HasNormalForm.prefactor_integral、HasNormalForm.seriesToCp_substFactor、HasNormalForm.substFactor、HasNormalForm.substFactor_spec |
| `rescale_couplingSum` | ThetaFunction.General.CouplingNormalForm:136 | thm | 8 | HasNormalForm.rescale |
| `subst_expSubst` | ThetaFunction.General.CouplingNormalForm:81 | thm | 1 | HasNormalForm.substFactor_spec |
| `daggerForms` | ThetaFunction.General.DaggerForms:27 | def | 2 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot |
| `map_rescale` | ThetaFunction.General.LinearSubstitution:18 | thm | 1 | hasNormalForm_jetSeries_atRoot |
| `exists_jetSeries_map_eq_thetaProd_pow_mul` | ThetaFunction.JetNormalForm:23 | thm | 269 | hasNormalForm_jetSeries_atRoot |
| `isIntegralAbove_of_finiteImage_mem` | ThetaFunction.JetNormalForm:108 | thm | 90 | hasNormalForm_jetSeries_atRoot |
| `areaScale` | ThetaFunction.JetScale.Periods:46 | def | 7 | hasNormalForm_jetSeries_atRoot |
| `jetScale` | ThetaFunction.JetScale.Periods:56 | def | 93 | hasNormalForm_jetSeries_atRoot、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `norm_iota_periodFactor_eq_one` | ThetaFunction.JetScale.Periods:272 | thm | 108 | hasNormalForm_jetSeries_atRoot |
| `periodFactor` | ThetaFunction.JetScale.Periods:49 | def | 90 | hasNormalForm_jetSeries_atRoot |
| `Space.jetSeries_mul_eq_rescale` | ThetaFunction.SpaceTheta.JetLines:171 | thm | 1 | hasNormalForm_jetSeries_atRoot |
| `standardData` | ThetaFunction.SpaceTheta.VacuumData:227 | def | 161 | hasNormalForm_jetSeries_atRoot、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `integralAfter` | ThetaFunction.SpaceTheta.VacuumLattice:21 | def | 11 | hasNormalForm_jetSeries_atRoot |
| `norm_pow_succ_div_mul_piPrimeInt` | ThetaFunction.ThetaProducts.NormalForm:79 | thm | 9 | hasNormalForm_atRoot、norm_jet_minorProd_le_of_charges_factorialLoss |
| `thetaProd` | ThetaFunction.ThetaProducts.Resolution:168 | def | 1 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot |
| `IsIntegralAbove` | ThetaFunction.ThetaProducts.Resolution:65 | def | 1 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot |
| `IsResolution` | ThetaFunction.ThetaProducts.Resolution:56 | def | 2 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot |
| `eraseHeightOne` | YoungDiagram.General.ColumnCounts:29 | def | 1 | norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `columnBoxOverlapBound` | YoungDiagram.General.DiagramWeightBounds:11 | def | 5 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `minorProd` | YoungDiagram.General.ProductsOfMinors:18 | def | 1 | norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges_factorialLoss |

