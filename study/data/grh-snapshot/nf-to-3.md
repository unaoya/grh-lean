## grh-snapshot：正規形から ③ jet の付値 ≥ s_fin

評価の頂点 `New.Parameters.norm_schurJet_jetSeries_le_of_charges`（New.JetEstimates.Divisibility.VacuumJetBounds:185）。閉包（New の部分。正規形の存在定理と定義は箱）：417 宣言。そのうち**正規形の側** 11（箱を含む）、**ほかの入力** 406。正規形の側が直接使うほかの入力（入口）63。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph NF["正規形の側"]
    a0(["箱：HasNormalForm"])
    a1["性質：HasNormalForm.norm_coeff_subst_le_one"]
    a2["性質：HasNormalForm.prefactor_integral"]
    a3["性質：HasNormalForm.rescale"]
    a4["性質：HasNormalForm.substFactor"]
    a5["性質：HasNormalForm.substFactor_spec"]
    a6(["箱：hasNormalForm_atRoot"])
    a7["hasNormalForm_jetSeries_atRoot"]
    a8["性質：norm_jet_minorProd_le_of_charges_factorialLoss"]
    a9[["norm_schurJet_jetSeries_le_of_charges"]]
    a10["norm_schurJet_jetSeries_le_of_charges_factorialLoss"]
  end
  subgraph OT["ほかの入力（入口のモジュール）"]
    subgraph f0["JetEstimates.Divisibility"]
      o0[/"DeductionSum（1、14）"/]
      o1[/"MinorDirectionJets（9、13）"/]
      o2[/"MinorJetDivisibility（4、17）"/]
      o3[/"NullFrames（2、42）"/]
      o4[/"PredictedDivisibility（3、8）"/]
      o5[/"SchurEntryBounds（2、6）"/]
    end
    subgraph f1["NumberTheory.Fields"]
      o6[/"PrimePartners（1、33）"/]
      o7[/"WeilData（1、86）"/]
    end
    subgraph f2["Setting"]
      o9[/"FieldTower（10、19）"/]
      o10[/"FieldsAndPlaces（1、23）"/]
    end
    subgraph f3["Setting.CMConstants"]
      o8[/"CMCurve（2、8）"/]
    end
    subgraph f4["ThetaFunction.FormalGroup"]
      o11[/"Exponent（1、25）"/]
      o12[/"NormalForm（9、15）"/]
      o13[/"Resolution（6、7）"/]
      o14[/"ThetaProducts（1、7）"/]
    end
    subgraph f5["ThetaFunction.Vacuum"]
      o15[/"IntegralVacuum（2、159）"/]
      o16[/"StandardDataNormalForm（1、90）"/]
      o17[/"StandardDataProducts（1、266）"/]
      o18[/"TightFrames（4、110）"/]
    end
    subgraph f6["YoungDiagram"]
      o19[/"ProductsOfMinors（1、1）"/]
      o20[/"TruncatedDiagramCounts（1、1）"/]
    end
  end
  a1 --> a5
  a2 --> a0
  a3 --> a5
  a4 --> a2
  a5 --> a4
  a6 --> a0
  a7 --> a3
  a7 --> a6
  a8 --> a1
  a9 --> a10
  a10 --> a7
  a10 --> a8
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
```

実線：正規形の側の中の依存（推移的な辺は省いた）。点線：正規形の側の宣言のどれかが、そのモジュールの入口を直接使う（どの宣言がどれを使うかは下の表）。二重枠が評価の頂点、丸が箱（正規形の存在定理と定義）、「性質：」は正規形の存在定理には届かず定義にだけ届く宣言（正規形を仮定にとる補題）。台形の括弧は（入口の数、入口から届く New の宣言の数。正規形の側は除く）。

### 正規形の側の宣言

| 宣言 | 場所 | 役割 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `norm_jet_minorProd_le_of_charges_factorialLoss` | JetEstimates.Divisibility.MinorJetDivisibility:227 | 性質（定義だけ） | 82 | **The count with charges.** Here `P` fixes the prime `d` of `K = ℚ(√-d)`, `P.Φ s` is the set of infinite places of the field of level `s`, the instance `PadicPlace p` is an embedding of `ℂ` into `ℂ_[p]`, and `κ τ h` is the number of columns |
| `norm_schurJet_jetSeries_le_of_charges_factorialLoss` | JetEstimates.Divisibility.VacuumJetBounds:140 | 存在定理を使う | 44 | **Divisibility of Schur entries at a non-split prime `p`.** Let `f` be standard data of level one on the space `Hom(stdSpace n, stdSpace n')` of `n' × n` matrices, and `c` a `p`-integral number. |
| `norm_schurJet_jetSeries_le_of_charges` | JetEstimates.Divisibility.VacuumJetBounds:185 | 評価の頂点 | 22 | The bound for Schur entries with the numerical upper bound on the factorial loss. |
| `HasNormalForm` | ThetaFunction.FormalGroup.NormalForm:50 | 箱 | 8 | `F` has the normal form with the given numbers `ϖ` and `λ_{e j} = l e j`: `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral and `c_ϖ = ϖ ^ (p + 1) / p`. |
| `HasNormalForm.prefactor_integral` | ThetaFunction.FormalGroup.NormalForm:185 | 性質（定義だけ） | 5 |  |
| `HasNormalForm.substFactor` | ThetaFunction.FormalGroup.NormalForm:191 | 性質（定義だけ） | 5 | The integral factor after substituting the series `Z`. |
| `HasNormalForm.substFactor_spec` | ThetaFunction.FormalGroup.NormalForm:197 | 性質（定義だけ） | 25 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `HasNormalForm.rescale` | ThetaFunction.FormalGroup.NormalForm:223 | 性質（定義だけ） | 15 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `HasNormalForm.norm_coeff_subst_le_one` | ThetaFunction.FormalGroup.NormalForm:272 | 性質（定義だけ） | 25 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)`. |
| `hasNormalForm_atRoot` | ThetaFunction.FormalGroup.ThetaProducts:436 | 箱 | 44 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be  |
| `hasNormalForm_jetSeries_atRoot` | ThetaFunction.Vacuum.StandardDataNormalForm:38 | 存在定理を使う | 40 | **Normal form at a non-split prime.** Let `V` be a standard hermitian space over the cyclotomic extension `E = P.E s` of `ℚ(√-d)` (`IsStd`: all signs are `+1` and the adelic point is the identity matrix), and let `p` be non-split: the chara |

### ほかの入力の入口（モジュール順）

| 入口の宣言 | 場所 | 種類 | 届く New の宣言 | 使う正規形の側の宣言 |
|---|---:|---:|---:|---:|
| `mul_sum_columnBoxOverlapBound_le` | JetEstimates.Divisibility.DeductionSum:118 | thm | 14 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `DirectionVar` | JetEstimates.Divisibility.MinorDirectionJets:56 | def | 1 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `card_directionVar` | JetEstimates.Divisibility.MinorDirectionJets:77 | thm | 2 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `columnDetProd` | JetEstimates.Divisibility.MinorDirectionJets:113 | def | 2 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `directionJetFactorialLoss` | JetEstimates.Divisibility.MinorDirectionJets:50 | def | 1 | norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `directionJetFactorialLoss_le` | JetEstimates.Divisibility.MinorDirectionJets:192 | thm | 5 | norm_schurJet_jetSeries_le_of_charges |
| `directionSubst` | JetEstimates.Divisibility.MinorDirectionJets:92 | def | 2 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `isHomogeneous_columnDetProd` | JetEstimates.Divisibility.MinorDirectionJets:139 | thm | 5 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `map_columnDetProd` | JetEstimates.Divisibility.MinorDirectionJets:121 | thm | 3 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `norm_jet_le_of_isHomogeneous` | JetEstimates.Divisibility.MinorDirectionJets:27 | thm | 2 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `IsChargeExponent` | JetEstimates.Divisibility.MinorJetDivisibility:144 | def | 1 | norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `dvd_subst_coupling_directionSubst_of_charges` | JetEstimates.Divisibility.MinorJetDivisibility:162 | thm | 10 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `fillingCharge` | JetEstimates.Divisibility.MinorJetDivisibility:153 | def | 1 | norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `norm_jet_columnDetProd_subst` | JetEstimates.Divisibility.MinorJetDivisibility:188 | thm | 9 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `directionRowCombination` | JetEstimates.Divisibility.NullFrames:43 | def | 1 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `exists_congruenceDirectionInputs` | JetEstimates.Divisibility.NullFrames:150 | thm | 42 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `IsExemptPair` | JetEstimates.Divisibility.PredictedDivisibility:26 | def | 1 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `columnBoxOverlapBound` | JetEstimates.Divisibility.PredictedDivisibility:12 | def | 5 | norm_jet_minorProd_le_of_charges_factorialLoss |
| `predictedDivisibility` | JetEstimates.Divisibility.PredictedDivisibility:40 | def | 7 | norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `map_schurJet_apply_of_fitsRanks` | JetEstimates.Divisibility.SchurEntryBounds:25 | thm | 1 | norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `mul_norm_schurJet_le_of_minorProd_bound` | JetEstimates.Divisibility.SchurEntryBounds:76 | thm | 5 | norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `partner` | NumberTheory.Fields.PrimePartners:13 | def | 33 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `instWeilDataE` | NumberTheory.Fields.WeilData:311 | def | 86 | hasNormalForm_jetSeries_atRoot、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `cmCurve` | Setting.CMConstants.CMCurve:21 | def | 7 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `cmPeriod` | Setting.CMConstants.CMCurve:26 | def | 7 | hasNormalForm_jetSeries_atRoot |
| `Parameters` | Setting.FieldTower:26 | inductive | 1 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `E` | Setting.FieldTower:161 | def | 7 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `K` | Setting.FieldTower:138 | def | 3 | hasNormalForm_jetSeries_atRoot、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `chiK_eq_one_of_dvd` | Setting.FieldTower:109 | thm | 14 | hasNormalForm_jetSeries_atRoot |
| `d` | Setting.FieldTower:36 | def | 2 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `instFieldE` | Setting.FieldTower:164 | def | 8 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `instNumberFieldE` | Setting.FieldTower:164 | thm | 9 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `instPrimeSevenModEight` | Setting.FieldTower:50 | thm | 6 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `q₁` | Setting.FieldTower:77 | def | 4 | hasNormalForm_jetSeries_atRoot |
| `Φ` | Setting.FieldTower:166 | def | 9 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `instCMTypeE` | Setting.FieldsAndPlaces:105 | def | 23 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `exponentCouplingCoefficient` | ThetaFunction.FormalGroup.Exponent:838 | def | 25 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot |
| `HasNormalForm.prefactor_eq` | ThetaFunction.FormalGroup.NormalForm:174 | thm | 7 | HasNormalForm.prefactor_integral、HasNormalForm.substFactor_spec |
| `constantCoeff_couplingSum` | ThetaFunction.FormalGroup.NormalForm:98 | thm | 5 | HasNormalForm.norm_coeff_subst_le_one、HasNormalForm.substFactor_spec |
| `coupling` | ThetaFunction.FormalGroup.NormalForm:39 | def | 1 | HasNormalForm.norm_coeff_subst_le_one |
| `couplingSum` | ThetaFunction.FormalGroup.NormalForm:44 | def | 2 | HasNormalForm、HasNormalForm.norm_coeff_subst_le_one、HasNormalForm.prefactor_integral、HasNormalForm.rescale、HasNormalForm.substFactor_spec、hasNormalForm_atRoot |
| `dvd_coeff_subst_couplingSum` | ThetaFunction.FormalGroup.NormalForm:252 | thm | 7 | HasNormalForm.norm_coeff_subst_le_one |
| `norm_coeff_expSubst_smul_le_one` | ThetaFunction.FormalGroup.NormalForm:131 | thm | 1 | HasNormalForm.norm_coeff_subst_le_one |
| `normalPrefactor` | ThetaFunction.FormalGroup.NormalForm:169 | def | 3 | HasNormalForm.prefactor_integral、HasNormalForm.substFactor、HasNormalForm.substFactor_spec |
| `rescale_couplingSum` | ThetaFunction.FormalGroup.NormalForm:117 | thm | 8 | HasNormalForm.rescale |
| `subst_expSubst` | ThetaFunction.FormalGroup.NormalForm:62 | thm | 1 | HasNormalForm.substFactor_spec |
| `thetaProd` | ThetaFunction.FormalGroup.Resolution:165 | def | 1 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot |
| `IsIntegralAbove` | ThetaFunction.FormalGroup.Resolution:68 | def | 1 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot |
| `IsResolution` | ThetaFunction.FormalGroup.Resolution:59 | def | 2 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot |
| `Space.jetSeries_mul_eq_rescale` | ThetaFunction.FormalGroup.Resolution:206 | thm | 1 | hasNormalForm_jetSeries_atRoot |
| `daggerForms` | ThetaFunction.FormalGroup.Resolution:143 | def | 2 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot |
| `map_rescale` | ThetaFunction.FormalGroup.Resolution:197 | thm | 1 | hasNormalForm_jetSeries_atRoot |
| `norm_pow_succ_div_mul_piPrimeInt` | ThetaFunction.FormalGroup.ThetaProducts:108 | thm | 7 | hasNormalForm_atRoot、norm_jet_minorProd_le_of_charges_factorialLoss |
| `integralAfter` | ThetaFunction.Vacuum.IntegralVacuum:422 | def | 11 | hasNormalForm_jetSeries_atRoot |
| `standardData` | ThetaFunction.Vacuum.IntegralVacuum:432 | def | 159 | hasNormalForm_jetSeries_atRoot、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `isIntegralAbove_of_finiteImage_mem` | ThetaFunction.Vacuum.StandardDataNormalForm:17 | thm | 90 | hasNormalForm_jetSeries_atRoot |
| `exists_jetSeries_map_eq_thetaProd_pow_mul` | ThetaFunction.Vacuum.StandardDataProducts:573 | thm | 266 | hasNormalForm_jetSeries_atRoot |
| `areaScale` | ThetaFunction.Vacuum.TightFrames:104 | def | 7 | hasNormalForm_jetSeries_atRoot |
| `jetScale` | ThetaFunction.Vacuum.TightFrames:114 | def | 93 | hasNormalForm_jetSeries_atRoot、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `norm_iota_periodFactor_eq_one` | ThetaFunction.Vacuum.TightFrames:397 | thm | 107 | hasNormalForm_jetSeries_atRoot |
| `periodFactor` | ThetaFunction.Vacuum.TightFrames:107 | def | 90 | hasNormalForm_jetSeries_atRoot |
| `minorProd` | YoungDiagram.ProductsOfMinors:18 | def | 1 | norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges_factorialLoss |
| `eraseHeightOne` | YoungDiagram.TruncatedDiagramCounts:37 | def | 1 | norm_jet_minorProd_le_of_charges_factorialLoss、norm_schurJet_jetSeries_le_of_charges、norm_schurJet_jetSeries_le_of_charges_factorialLoss |

