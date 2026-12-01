## grh-snapshot：正規形から ③ jet の付値 ≥ s_fin

評価の頂点 `New.Parameters.norm_jet_minorProd_jetSeries_le`（New.Derivatives.Vacuum.Divisibility:211）。閉包（New の部分。正規形の存在定理と定義は箱）：402 宣言。そのうち**正規形の側** 12（箱を含む）、**ほかの入力** 390。正規形の側が直接使うほかの入力（入口）64。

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
    subgraph f0["Derivatives.Divisibility"]
      o0[/"Count（18、39）"/]
      o1[/"NullFrames（6、38）"/]
    end
    subgraph f1["Derivatives.FormalGroup"]
      o2[/"CMCurve（2、8）"/]
      o3[/"Exponent（1、25）"/]
      o4[/"NormalForm（9、15）"/]
      o5[/"Resolution（6、7）"/]
      o6[/"ThetaProducts（2、34）"/]
    end
    subgraph f2["Derivatives.Vacuum"]
      o7[/"Divisibility（2、109）"/]
      o8[/"IntegralVacuumCore（2、154）"/]
      o9[/"StandardDataProducts（1、257）"/]
      o10[/"TightFrames（3、92）"/]
    end
    subgraph f3["Foundation.Fields"]
      o11[/"WeilData（1、85）"/]
    end
    subgraph f4["Reduction.Data"]
      o12[/"FieldsAndPlaces（11、29）"/]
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
```

実線：正規形の側の中の依存（推移的な辺は省いた）。点線：正規形の側の宣言のどれかが、そのモジュールの入口を直接使う（どの宣言がどれを使うかは下の表）。二重枠が評価の頂点、丸が箱（正規形の存在定理と定義）、「性質：」は正規形の存在定理には届かず定義にだけ届く宣言（正規形を仮定にとる補題）。台形の括弧は（入口の数、入口から届く New の宣言の数。正規形の側は除く）。

### 正規形の側の宣言

| 宣言 | 場所 | 役割 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `norm_jet_minorProd_le_of_isChargeExponent` | Derivatives.Divisibility.Count:572 | 性質（定義だけ） | 77 | The count with charges, with the deduction cut at `⌊log_p B⌋`. |
| `norm_jet_minorProd_le_of_charges` | Derivatives.Divisibility.Count:650 | 性質（定義だけ） | 44 | **The count with charges.** Here `P` fixes the prime `d` of `K = ℚ(√-d)`, `P.Φ s` is the set of infinite places of the field of level `s`, the instance `PadicPlace p` is an embedding of `ℂ` into `ℂ_[p]`, and `κ τ h` is the number of columns |
| `norm_jet_minorProd_le_of_hasNormalForm` | Derivatives.Divisibility.Count:695 | 性質（定義だけ） | 28 | **The count.** Here `P` fixes the prime `d` of `K = ℚ(√-d)`, `P.Φ s` is the set of infinite places of the field of level `s`, and the instance `PadicPlace p` is an embedding of `ℂ` into `ℂ_[p]`. |
| `HasNormalForm` | Derivatives.FormalGroup.NormalForm:50 | 箱 | 8 | `F` has the normal form with the given numbers `ϖ` and `λ_{e j} = l e j`: `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral and `c_ϖ = ϖ ^ (p + 1) / p`. |
| `HasNormalForm.prefactor_integral` | Derivatives.FormalGroup.NormalForm:185 | 性質（定義だけ） | 5 |  |
| `HasNormalForm.substFactor` | Derivatives.FormalGroup.NormalForm:191 | 性質（定義だけ） | 5 | The integral factor after substituting the series `Z`. |
| `HasNormalForm.substFactor_spec` | Derivatives.FormalGroup.NormalForm:197 | 性質（定義だけ） | 25 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `HasNormalForm.rescale` | Derivatives.FormalGroup.NormalForm:223 | 性質（定義だけ） | 15 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `HasNormalForm.norm_coeff_subst_le_one` | Derivatives.FormalGroup.NormalForm:272 | 性質（定義だけ） | 25 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)`. |
| `hasNormalForm_atRoot` | Derivatives.FormalGroup.ThetaProducts:443 | 箱 | 44 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be  |
| `hasNormalForm_jetSeries_atRoot` | Derivatives.Vacuum.Divisibility:168 | 存在定理を使う | 39 | **Normal form at a non-split prime.** Let `V` be a standard hermitian space over the cyclotomic extension `E = P.E s` of `ℚ(√-d)` (`IsStd`: all signs are `+1` and the adelic point is the identity matrix), and let `p` be non-split: the chara |
| `norm_jet_minorProd_jetSeries_le` | Derivatives.Vacuum.Divisibility:211 | 評価の頂点 | 30 | **Divisibility at non-split primes.** Let `f` be standard data of level one on the space of `n' × n` matrices (`hom` of the spaces `stdSpace`, whose forms are sums of norms of coordinates). |

### ほかの入力の入口（モジュール順）

| 入口の宣言 | 場所 | 種類 | 届く New の宣言 | 使う正規形の側の宣言 |
|---|---:|---:|---:|---:|
| `DirectionVar` | Derivatives.Divisibility.Count:135 | def | 1 | norm_jet_minorProd_le_of_isChargeExponent |
| `IsChargeExponent` | Derivatives.Divisibility.Count:312 | def | 1 | norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_isChargeExponent |
| `card_directionVar_le` | Derivatives.Divisibility.Count:140 | thm | 2 | norm_jet_minorProd_le_of_isChargeExponent |
| `columnDetProd` | Derivatives.Divisibility.Count:167 | def | 2 | norm_jet_minorProd_le_of_isChargeExponent |
| `directionSubst` | Derivatives.Divisibility.Count:146 | def | 2 | norm_jet_minorProd_le_of_isChargeExponent |
| `dvd_subst_coupling_directionSubst_of_charges` | Derivatives.Divisibility.Count:339 | thm | 9 | norm_jet_minorProd_le_of_isChargeExponent |
| `eraseHeightOne` | Derivatives.Divisibility.Count:415 | def | 1 | norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm |
| `eraseHeightOne_empty` | Derivatives.Divisibility.Count:445 | thm | 2 | norm_jet_minorProd_le_of_hasNormalForm |
| `fillingCharge` | Derivatives.Divisibility.Count:321 | def | 1 | norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `fillingCharge_congr` | Derivatives.Divisibility.Count:331 | thm | 2 | norm_jet_minorProd_le_of_charges |
| `fillingCharge_zero` | Derivatives.Divisibility.Count:327 | thm | 2 | norm_jet_minorProd_le_of_hasNormalForm |
| `isHomogeneous_columnDetProd` | Derivatives.Divisibility.Count:195 | thm | 4 | norm_jet_minorProd_le_of_isChargeExponent |
| `map_columnDetProd` | Derivatives.Divisibility.Count:175 | thm | 3 | norm_jet_minorProd_le_of_isChargeExponent |
| `minorProd` | Derivatives.Divisibility.Count:120 | def | 1 | norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `mul_sum_deductionTerm_le` | Derivatives.Divisibility.Count:546 | thm | 14 | norm_jet_minorProd_le_of_charges |
| `norm_jet_columnDetProd_subst` | Derivatives.Divisibility.Count:365 | thm | 9 | norm_jet_minorProd_le_of_isChargeExponent |
| `norm_jet_le_of_isHomogeneous` | Derivatives.Divisibility.Count:96 | thm | 2 | norm_jet_minorProd_le_of_isChargeExponent |
| `predictedDivisibility` | Derivatives.Divisibility.Count:420 | def | 4 | norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm |
| `IsExemptPair` | Derivatives.Divisibility.NullFrames:171 | def | 1 | norm_jet_minorProd_le_of_isChargeExponent |
| `PairingSide` | Derivatives.Divisibility.NullFrames:188 | inductive | 2 | norm_jet_minorProd_le_of_isChargeExponent |
| `congruenceDirectionMatrices` | Derivatives.Divisibility.NullFrames:426 | def | 17 | norm_jet_minorProd_le_of_isChargeExponent |
| `deductionTerm` | Derivatives.Divisibility.NullFrames:158 | def | 1 | norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_isChargeExponent |
| `exists_congruenceDirectionInputs` | Derivatives.Divisibility.NullFrames:437 | thm | 38 | norm_jet_minorProd_le_of_isChargeExponent |
| `newDirection` | Derivatives.Divisibility.NullFrames:411 | def | 1 | norm_jet_minorProd_le_of_isChargeExponent |
| `cmCurve` | Derivatives.FormalGroup.CMCurve:21 | def | 7 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le |
| `cmPeriod` | Derivatives.FormalGroup.CMCurve:26 | def | 7 | hasNormalForm_jetSeries_atRoot |
| `exponentCouplingCoefficient` | Derivatives.FormalGroup.Exponent:836 | def | 25 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le |
| `HasNormalForm.prefactor_eq` | Derivatives.FormalGroup.NormalForm:174 | thm | 7 | HasNormalForm.prefactor_integral、HasNormalForm.substFactor_spec |
| `constantCoeff_couplingSum` | Derivatives.FormalGroup.NormalForm:98 | thm | 5 | HasNormalForm.norm_coeff_subst_le_one、HasNormalForm.substFactor_spec |
| `coupling` | Derivatives.FormalGroup.NormalForm:39 | def | 1 | HasNormalForm.norm_coeff_subst_le_one |
| `couplingSum` | Derivatives.FormalGroup.NormalForm:44 | def | 2 | HasNormalForm、HasNormalForm.norm_coeff_subst_le_one、HasNormalForm.prefactor_integral、HasNormalForm.rescale、HasNormalForm.substFactor_spec、hasNormalForm_atRoot |
| `dvd_coeff_subst_couplingSum` | Derivatives.FormalGroup.NormalForm:252 | thm | 7 | HasNormalForm.norm_coeff_subst_le_one |
| `norm_coeff_expSubst_smul_le_one` | Derivatives.FormalGroup.NormalForm:131 | thm | 1 | HasNormalForm.norm_coeff_subst_le_one |
| `normalPrefactor` | Derivatives.FormalGroup.NormalForm:169 | def | 3 | HasNormalForm.prefactor_integral、HasNormalForm.substFactor、HasNormalForm.substFactor_spec |
| `rescale_couplingSum` | Derivatives.FormalGroup.NormalForm:117 | thm | 8 | HasNormalForm.rescale |
| `subst_expSubst` | Derivatives.FormalGroup.NormalForm:62 | thm | 1 | HasNormalForm.substFactor_spec |
| `thetaProd` | Derivatives.FormalGroup.Resolution:158 | def | 1 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot |
| `IsIntegralAbove` | Derivatives.FormalGroup.Resolution:68 | def | 1 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot |
| `IsResolution` | Derivatives.FormalGroup.Resolution:59 | def | 2 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot |
| `Space.jetSeries_mul_eq_rescale` | Derivatives.FormalGroup.Resolution:199 | thm | 1 | hasNormalForm_jetSeries_atRoot |
| `daggerForms` | Derivatives.FormalGroup.Resolution:136 | def | 2 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot |
| `map_rescale` | Derivatives.FormalGroup.Resolution:190 | thm | 1 | hasNormalForm_jetSeries_atRoot |
| `norm_pow_succ_div_mul_piPrimeInt` | Derivatives.FormalGroup.ThetaProducts:115 | thm | 7 | hasNormalForm_atRoot、norm_jet_minorProd_le_of_isChargeExponent |
| `partner` | Derivatives.FormalGroup.ThetaProducts:107 | def | 33 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `isIntegralAbove_of_finiteImage_mem` | Derivatives.Vacuum.Divisibility:139 | thm | 89 | hasNormalForm_jetSeries_atRoot |
| `jetCouplingScale` | Derivatives.Vacuum.Divisibility:160 | def | 106 | hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le |
| `integralAfter` | Derivatives.Vacuum.IntegralVacuumCore:420 | def | 11 | hasNormalForm_jetSeries_atRoot |
| `standardData` | Derivatives.Vacuum.IntegralVacuumCore:430 | def | 154 | hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le |
| `exists_jetSeries_map_eq_thetaProd_pow_mul` | Derivatives.Vacuum.StandardDataProducts:548 | thm | 257 | hasNormalForm_jetSeries_atRoot |
| `areaScale` | Derivatives.Vacuum.TightFrames:104 | def | 7 | hasNormalForm_jetSeries_atRoot |
| `jetScale` | Derivatives.Vacuum.TightFrames:114 | def | 92 | hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le |
| `periodFactor` | Derivatives.Vacuum.TightFrames:107 | def | 89 | hasNormalForm_jetSeries_atRoot |
| `instWeilDataE` | Foundation.Fields.WeilData:443 | def | 85 | hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le |
| `Parameters` | Reduction.Data.FieldsAndPlaces:61 | inductive | 1 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `E` | Reduction.Data.FieldsAndPlaces:196 | def | 7 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `K` | Reduction.Data.FieldsAndPlaces:173 | def | 3 | hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le |
| `chiK_eq_one_of_dvd` | Reduction.Data.FieldsAndPlaces:144 | thm | 14 | hasNormalForm_jetSeries_atRoot |
| `d` | Reduction.Data.FieldsAndPlaces:71 | def | 2 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `instCMTypeE` | Reduction.Data.FieldsAndPlaces:306 | def | 23 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le |
| `instFieldE` | Reduction.Data.FieldsAndPlaces:199 | def | 8 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:199 | thm | 9 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `instPrimeSevenModEight` | Reduction.Data.FieldsAndPlaces:85 | thm | 6 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `q₁` | Reduction.Data.FieldsAndPlaces:112 | def | 4 | hasNormalForm_jetSeries_atRoot |
| `Φ` | Reduction.Data.FieldsAndPlaces:201 | def | 9 | hasNormalForm_atRoot、hasNormalForm_jetSeries_atRoot、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |

