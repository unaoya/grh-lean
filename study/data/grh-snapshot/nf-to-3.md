## grh-snapshot：正規形から ③ jet の付値 ≥ s_fin

評価の頂点 `New.Parameters.norm_jet_minorProd_jetSeries_le`（New.JetEstimates.Vacuum.Divisibility:212）。閉包（New の部分。正規形の存在定理と定義は箱）：402 宣言。そのうち**正規形の側** 12（箱を含む）、**ほかの入力** 390。正規形の側が直接使うほかの入力（入口）64。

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
    a8[["norm_jet_minorProd_jetSeries_le"]]
    a9["性質：norm_jet_minorProd_le_of_charges"]
    a10["性質：norm_jet_minorProd_le_of_hasNormalForm"]
    a11["性質：norm_jet_minorProd_le_of_isChargeExponent"]
  end
  subgraph OT["ほかの入力（入口のモジュール）"]
    subgraph f0["JetEstimates.Divisibility"]
      o0[/"MinorJetDivisibility（16、38）"/]
      o1[/"NullFrames（6、38）"/]
    end
    subgraph f1["JetEstimates.Vacuum"]
      o2[/"Divisibility（2、109）"/]
    end
    subgraph f2["NumberTheory.Fields"]
      o3[/"WeilData（1、85）"/]
    end
    subgraph f3["Setting"]
      o5[/"FieldsAndPlaces（11、29）"/]
    end
    subgraph f4["Setting.CMConstants"]
      o4[/"CMCurve（2、8）"/]
    end
    subgraph f5["ThetaFunction.FormalGroup"]
      o6[/"Exponent（1、25）"/]
      o7[/"NormalForm（9、15）"/]
      o8[/"Resolution（6、7）"/]
      o9[/"ThetaProducts（2、34）"/]
    end
    subgraph f6["ThetaFunction.Vacuum"]
      o10[/"IntegralVacuum（2、154）"/]
      o11[/"StandardDataProducts（1、257）"/]
      o12[/"TightFrames（3、92）"/]
    end
    subgraph f7["YoungDiagram"]
      o13[/"TruncatedDiagramCounts（2、2）"/]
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
  a8 --> a7
  a8 --> a10
  a9 --> a11
  a10 --> a9
  a11 --> a1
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
```

実線：正規形の側の中の依存（推移的な辺は省いた）。点線：正規形の側の宣言のどれかが、そのモジュールの入口を直接使う（どの宣言がどれを使うかは下の表）。二重枠が評価の頂点、丸が箱（正規形の存在定理と定義）、「性質：」は正規形の存在定理には届かず定義にだけ届く宣言（正規形を仮定にとる補題）。台形の括弧は（入口の数、入口から届く New の宣言の数。正規形の側は除く）。

### 正規形の側の宣言

| 宣言 | 場所 | 役割 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `norm_jet_minorProd_le_of_isChargeExponent` | JetEstimates.Divisibility.MinorJetDivisibility:540 | 性質（定義だけ） | 77 | The count with charges, with the deduction cut at `⌊log_p B⌋`. |
| `norm_jet_minorProd_le_of_charges` | JetEstimates.Divisibility.MinorJetDivisibility:618 | 性質（定義だけ） | 44 | **The count with charges.** Here `P` fixes the prime `d` of `K = ℚ(√-d)`, `P.Φ s` is the set of infinite places of the field of level `s`, the instance `PadicPlace p` is an embedding of `ℂ` into `ℂ_[p]`, and `κ τ h` is the number of columns |
| `norm_jet_minorProd_le_of_hasNormalForm` | JetEstimates.Divisibility.MinorJetDivisibility:663 | 性質（定義だけ） | 28 | **The count.** Here `P` fixes the prime `d` of `K = ℚ(√-d)`, `P.Φ s` is the set of infinite places of the field of level `s`, and the instance `PadicPlace p` is an embedding of `ℂ` into `ℂ_[p]`. |
| `hasNormalForm_jetSeries_atRoot` | JetEstimates.Vacuum.Divisibility:169 | 存在定理を使う | 39 | **Normal form at a non-split prime.** Let `V` be a standard hermitian space over the cyclotomic extension `E = P.E s` of `ℚ(√-d)` (`IsStd`: all signs are `+1` and the adelic point is the identity matrix), and let `p` be non-split: the chara |
| `norm_jet_minorProd_jetSeries_le` | JetEstimates.Vacuum.Divisibility:212 | 評価の頂点 | 30 | **Divisibility at non-split primes.** Let `f` be standard data of level one on the space of `n' × n` matrices (`hom` of the spaces `stdSpace`, whose forms are sums of norms of coordinates). |
| `HasNormalForm` | ThetaFunction.FormalGroup.NormalForm:50 | 箱 | 8 | `F` has the normal form with the given numbers `ϖ` and `λ_{e j} = l e j`: `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral and `c_ϖ = ϖ ^ (p + 1) / p`. |
| `HasNormalForm.prefactor_integral` | ThetaFunction.FormalGroup.NormalForm:185 | 性質（定義だけ） | 5 |  |
| `HasNormalForm.substFactor` | ThetaFunction.FormalGroup.NormalForm:191 | 性質（定義だけ） | 5 | The integral factor after substituting the series `Z`. |
| `HasNormalForm.substFactor_spec` | ThetaFunction.FormalGroup.NormalForm:197 | 性質（定義だけ） | 25 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `HasNormalForm.rescale` | ThetaFunction.FormalGroup.NormalForm:223 | 性質（定義だけ） | 15 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `HasNormalForm.norm_coeff_subst_le_one` | ThetaFunction.FormalGroup.NormalForm:272 | 性質（定義だけ） | 25 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)`. |
| `hasNormalForm_atRoot` | ThetaFunction.FormalGroup.ThetaProducts:443 | 箱 | 44 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be  |

### ほかの入力の入口（モジュール順）

| 入口の宣言 | 場所 | 種類 | 届く New の宣言 | 使う正規形の側の宣言 |
|---|---:|---:|---:|---:|
| `DirectionVar` | JetEstimates.Divisibility.MinorJetDivisibility:136 | def | 1 | norm_jet_minorProd_le_of_isChargeExponent |
| `IsChargeExponent` | JetEstimates.Divisibility.MinorJetDivisibility:313 | def | 1 | norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_isChargeExponent |
| `card_directionVar_le` | JetEstimates.Divisibility.MinorJetDivisibility:141 | thm | 2 | norm_jet_minorProd_le_of_isChargeExponent |
| `columnDetProd` | JetEstimates.Divisibility.MinorJetDivisibility:168 | def | 2 | norm_jet_minorProd_le_of_isChargeExponent |
| `directionSubst` | JetEstimates.Divisibility.MinorJetDivisibility:147 | def | 2 | norm_jet_minorProd_le_of_isChargeExponent |
| `dvd_subst_coupling_directionSubst_of_charges` | JetEstimates.Divisibility.MinorJetDivisibility:340 | thm | 9 | norm_jet_minorProd_le_of_isChargeExponent |
| `fillingCharge` | JetEstimates.Divisibility.MinorJetDivisibility:322 | def | 1 | norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `fillingCharge_congr` | JetEstimates.Divisibility.MinorJetDivisibility:332 | thm | 2 | norm_jet_minorProd_le_of_charges |
| `fillingCharge_zero` | JetEstimates.Divisibility.MinorJetDivisibility:328 | thm | 2 | norm_jet_minorProd_le_of_hasNormalForm |
| `isHomogeneous_columnDetProd` | JetEstimates.Divisibility.MinorJetDivisibility:196 | thm | 4 | norm_jet_minorProd_le_of_isChargeExponent |
| `map_columnDetProd` | JetEstimates.Divisibility.MinorJetDivisibility:176 | thm | 3 | norm_jet_minorProd_le_of_isChargeExponent |
| `minorProd` | JetEstimates.Divisibility.MinorJetDivisibility:121 | def | 1 | norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `mul_sum_deductionTerm_le` | JetEstimates.Divisibility.MinorJetDivisibility:514 | thm | 14 | norm_jet_minorProd_le_of_charges |
| `norm_jet_columnDetProd_subst` | JetEstimates.Divisibility.MinorJetDivisibility:366 | thm | 9 | norm_jet_minorProd_le_of_isChargeExponent |
| `norm_jet_le_of_isHomogeneous` | JetEstimates.Divisibility.MinorJetDivisibility:97 | thm | 2 | norm_jet_minorProd_le_of_isChargeExponent |
| `predictedDivisibility` | JetEstimates.Divisibility.MinorJetDivisibility:404 | def | 4 | norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm |
| `IsExemptPair` | JetEstimates.Divisibility.NullFrames:171 | def | 1 | norm_jet_minorProd_le_of_isChargeExponent |
| `PairingSide` | JetEstimates.Divisibility.NullFrames:188 | inductive | 2 | norm_jet_minorProd_le_of_isChargeExponent |
| `congruenceDirectionMatrices` | JetEstimates.Divisibility.NullFrames:426 | def | 17 | norm_jet_minorProd_le_of_isChargeExponent |
| `deductionTerm` | JetEstimates.Divisibility.NullFrames:158 | def | 1 | norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_isChargeExponent |
| `exists_congruenceDirectionInputs` | JetEstimates.Divisibility.NullFrames:437 | thm | 38 | norm_jet_minorProd_le_of_isChargeExponent |
| `newDirection` | JetEstimates.Divisibility.NullFrames:411 | def | 1 | norm_jet_minorProd_le_of_isChargeExponent |
| `isIntegralAbove_of_finiteImage_mem` | JetEstimates.Vacuum.Divisibility:140 | thm | 89 | hasNormalForm_jetSeries_atRoot |
| `jetCouplingScale` | JetEstimates.Vacuum.Divisibility:161 | def | 106 | hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le |
| `instWeilDataE` | NumberTheory.Fields.WeilData:443 | def | 85 | hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le |
| `cmCurve` | Setting.CMConstants.CMCurve:21 | def | 7 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le |
| `cmPeriod` | Setting.CMConstants.CMCurve:26 | def | 7 | hasNormalForm_jetSeries_atRoot |
| `Parameters` | Setting.FieldsAndPlaces:61 | inductive | 1 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `E` | Setting.FieldsAndPlaces:196 | def | 7 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `K` | Setting.FieldsAndPlaces:173 | def | 3 | hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le |
| `chiK_eq_one_of_dvd` | Setting.FieldsAndPlaces:144 | thm | 14 | hasNormalForm_jetSeries_atRoot |
| `d` | Setting.FieldsAndPlaces:71 | def | 2 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `instCMTypeE` | Setting.FieldsAndPlaces:306 | def | 23 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le |
| `instFieldE` | Setting.FieldsAndPlaces:199 | def | 8 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `instNumberFieldE` | Setting.FieldsAndPlaces:199 | thm | 9 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `instPrimeSevenModEight` | Setting.FieldsAndPlaces:85 | thm | 6 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `q₁` | Setting.FieldsAndPlaces:112 | def | 4 | hasNormalForm_jetSeries_atRoot |
| `Φ` | Setting.FieldsAndPlaces:201 | def | 9 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `exponentCouplingCoefficient` | ThetaFunction.FormalGroup.Exponent:836 | def | 25 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le |
| `HasNormalForm.prefactor_eq` | ThetaFunction.FormalGroup.NormalForm:174 | thm | 7 | HasNormalForm.prefactor_integral、HasNormalForm.substFactor_spec |
| `constantCoeff_couplingSum` | ThetaFunction.FormalGroup.NormalForm:98 | thm | 5 | HasNormalForm.norm_coeff_subst_le_one、HasNormalForm.substFactor_spec |
| `coupling` | ThetaFunction.FormalGroup.NormalForm:39 | def | 1 | HasNormalForm.norm_coeff_subst_le_one |
| `couplingSum` | ThetaFunction.FormalGroup.NormalForm:44 | def | 2 | HasNormalForm、HasNormalForm.norm_coeff_subst_le_one、HasNormalForm.prefactor_integral、HasNormalForm.rescale、HasNormalForm.substFactor_spec、hasNormalForm_atRoot |
| `dvd_coeff_subst_couplingSum` | ThetaFunction.FormalGroup.NormalForm:252 | thm | 7 | HasNormalForm.norm_coeff_subst_le_one |
| `norm_coeff_expSubst_smul_le_one` | ThetaFunction.FormalGroup.NormalForm:131 | thm | 1 | HasNormalForm.norm_coeff_subst_le_one |
| `normalPrefactor` | ThetaFunction.FormalGroup.NormalForm:169 | def | 3 | HasNormalForm.prefactor_integral、HasNormalForm.substFactor、HasNormalForm.substFactor_spec |
| `rescale_couplingSum` | ThetaFunction.FormalGroup.NormalForm:117 | thm | 8 | HasNormalForm.rescale |
| `subst_expSubst` | ThetaFunction.FormalGroup.NormalForm:62 | thm | 1 | HasNormalForm.substFactor_spec |
| `thetaProd` | ThetaFunction.FormalGroup.Resolution:158 | def | 1 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot |
| `IsIntegralAbove` | ThetaFunction.FormalGroup.Resolution:68 | def | 1 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot |
| `IsResolution` | ThetaFunction.FormalGroup.Resolution:59 | def | 2 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot |
| `Space.jetSeries_mul_eq_rescale` | ThetaFunction.FormalGroup.Resolution:199 | thm | 1 | hasNormalForm_jetSeries_atRoot |
| `daggerForms` | ThetaFunction.FormalGroup.Resolution:136 | def | 2 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot |
| `map_rescale` | ThetaFunction.FormalGroup.Resolution:190 | thm | 1 | hasNormalForm_jetSeries_atRoot |
| `norm_pow_succ_div_mul_piPrimeInt` | ThetaFunction.FormalGroup.ThetaProducts:115 | thm | 7 | hasNormalForm_atRoot、norm_jet_minorProd_le_of_isChargeExponent |
| `partner` | ThetaFunction.FormalGroup.ThetaProducts:107 | def | 33 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `integralAfter` | ThetaFunction.Vacuum.IntegralVacuum:420 | def | 11 | hasNormalForm_jetSeries_atRoot |
| `standardData` | ThetaFunction.Vacuum.IntegralVacuum:430 | def | 154 | hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le |
| `exists_jetSeries_map_eq_thetaProd_pow_mul` | ThetaFunction.Vacuum.StandardDataProducts:555 | thm | 257 | hasNormalForm_jetSeries_atRoot |
| `areaScale` | ThetaFunction.Vacuum.TightFrames:104 | def | 7 | hasNormalForm_jetSeries_atRoot |
| `jetScale` | ThetaFunction.Vacuum.TightFrames:114 | def | 92 | hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le |
| `periodFactor` | ThetaFunction.Vacuum.TightFrames:107 | def | 89 | hasNormalForm_jetSeries_atRoot |
| `eraseHeightOne` | YoungDiagram.TruncatedDiagramCounts:37 | def | 1 | norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm |
| `eraseHeightOne_empty` | YoungDiagram.TruncatedDiagramCounts:43 | thm | 2 | norm_jet_minorProd_le_of_hasNormalForm |

