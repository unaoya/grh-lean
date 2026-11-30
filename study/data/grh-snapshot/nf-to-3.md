## grh-snapshot：正規形から ③ jet の付値 ≥ s_fin

評価の頂点 `New.Parameters.norm_jet_minorProd_jetSeries_le`（New.Derivatives.Vacuum.Divisibility:202）。閉包（New の部分。正規形の存在定理と定義は箱）：364 宣言。そのうち**正規形の側** 12（箱を含む）、**ほかの入力** 352。正規形の側が直接使うほかの入力（入口）63。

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
    a6(["箱：exists_hasNormalForm"])
    a7["exists_hasNormalForm_jetSeries"]
    a8[["norm_jet_minorProd_jetSeries_le"]]
    a9["性質：norm_jet_minorProd_le_of_charges"]
    a10["性質：norm_jet_minorProd_le_of_hasNormalForm"]
    a11["性質：norm_jet_minorProd_le_of_isChargeExponent"]
  end
  subgraph OT["ほかの入力（入口のモジュール）"]
    subgraph f0["Derivatives.Divisibility"]
      o0[/"Count（18、39）"/]
      o1[/"NormalForm（9、15）"/]
      o2[/"NullFrames（6、38）"/]
    end
    subgraph f1["Derivatives.FormalGroup"]
      o3[/"Resolution（6、7）"/]
      o4[/"ThetaProducts（2、34）"/]
    end
    subgraph f2["Derivatives.Vacuum"]
      o5[/"Divisibility（1、89）"/]
      o6[/"IntegralVacuum（2、153）"/]
      o7[/"StandardDataProducts（1、246）"/]
      o8[/"TightFrames（6、103）"/]
    end
    subgraph f3["Foundation.Fields"]
      o9[/"WeilData（1、85）"/]
    end
    subgraph f4["Reduction.Data"]
      o10[/"FieldsAndPlaces（11、29）"/]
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
```

実線：正規形の側の中の依存（推移的な辺は省いた）。点線：正規形の側の宣言のどれかが、そのモジュールの入口を直接使う（どの宣言がどれを使うかは下の表）。二重枠が評価の頂点、丸が箱（正規形の存在定理と定義）、「性質：」は正規形の存在定理には届かず定義にだけ届く宣言（正規形を仮定にとる補題）。台形の括弧は（入口の数、入口から届く New の宣言の数。正規形の側は除く）。

### 正規形の側の宣言

| 宣言 | 場所 | 役割 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `norm_jet_minorProd_le_of_isChargeExponent` | Derivatives.Divisibility.Count:571 | 性質（定義だけ） | 77 | The count with charges, with the deduction cut at `⌊log_p B⌋`. |
| `norm_jet_minorProd_le_of_charges` | Derivatives.Divisibility.Count:649 | 性質（定義だけ） | 44 | **The count with charges.** Here `P` fixes the prime `d` of `K = ℚ(√-d)`, `P.Φ s` is the set of infinite places of the field of level `s`, the instance `PadicPlace p` is an embedding of `ℂ` into `ℂ_[p]`, and `κ τ h` is the number of columns |
| `norm_jet_minorProd_le_of_hasNormalForm` | Derivatives.Divisibility.Count:694 | 性質（定義だけ） | 28 | **The count.** Here `P` fixes the prime `d` of `K = ℚ(√-d)`, `P.Φ s` is the set of infinite places of the field of level `s`, and the instance `PadicPlace p` is an embedding of `ℂ` into `ℂ_[p]`. |
| `HasNormalForm` | Derivatives.Divisibility.NormalForm:50 | 箱 | 8 | `F` has the normal form with the given numbers `ϖ` and `λ_{e j} = l e j`: `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral and `c_ϖ = ϖ ^ (p + 1) / p`. |
| `HasNormalForm.prefactor_integral` | Derivatives.Divisibility.NormalForm:186 | 性質（定義だけ） | 5 |  |
| `HasNormalForm.substFactor` | Derivatives.Divisibility.NormalForm:192 | 性質（定義だけ） | 6 | The integral factor after substituting the series `Z`. |
| `HasNormalForm.substFactor_spec` | Derivatives.Divisibility.NormalForm:199 | 性質（定義だけ） | 25 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `HasNormalForm.rescale` | Derivatives.Divisibility.NormalForm:225 | 性質（定義だけ） | 15 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `HasNormalForm.norm_coeff_subst_le_one` | Derivatives.Divisibility.NormalForm:274 | 性質（定義だけ） | 25 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)`. |
| `exists_hasNormalForm` | Derivatives.FormalGroup.ThetaProducts:439 | 箱 | 39 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be  |
| `exists_hasNormalForm_jetSeries` | Derivatives.Vacuum.Divisibility:160 | 存在定理を使う | 38 | **Normal form at a non-split prime.** Let `V` be a standard hermitian space over the cyclotomic extension `E = P.E s` of `ℚ(√-d)` (`IsStd`: all signs are `+1` and the adelic point is the identity matrix), and let `p` be non-split: the chara |
| `norm_jet_minorProd_jetSeries_le` | Derivatives.Vacuum.Divisibility:202 | 評価の頂点 | 29 | **Divisibility at non-split primes.** Let `f` be standard data of level one on the space of `n' × n` matrices (`hom` of the spaces `stdSpace`, whose forms are sums of norms of coordinates). |

### ほかの入力の入口（モジュール順）

| 入口の宣言 | 場所 | 種類 | 届く New の宣言 | 使う正規形の側の宣言 |
|---|---:|---:|---:|---:|
| `DirectionVar` | Derivatives.Divisibility.Count:134 | def | 1 | norm_jet_minorProd_le_of_isChargeExponent |
| `IsChargeExponent` | Derivatives.Divisibility.Count:311 | def | 1 | norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_isChargeExponent |
| `card_directionVar_le` | Derivatives.Divisibility.Count:139 | thm | 2 | norm_jet_minorProd_le_of_isChargeExponent |
| `columnDetProd` | Derivatives.Divisibility.Count:166 | def | 2 | norm_jet_minorProd_le_of_isChargeExponent |
| `directionSubst` | Derivatives.Divisibility.Count:145 | def | 2 | norm_jet_minorProd_le_of_isChargeExponent |
| `dvd_subst_coupling_directionSubst_of_charges` | Derivatives.Divisibility.Count:338 | thm | 9 | norm_jet_minorProd_le_of_isChargeExponent |
| `eraseHeightOne` | Derivatives.Divisibility.Count:414 | def | 1 | norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm |
| `eraseHeightOne_empty` | Derivatives.Divisibility.Count:444 | thm | 2 | norm_jet_minorProd_le_of_hasNormalForm |
| `fillingCharge` | Derivatives.Divisibility.Count:320 | def | 1 | norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `fillingCharge_congr` | Derivatives.Divisibility.Count:330 | thm | 2 | norm_jet_minorProd_le_of_charges |
| `fillingCharge_zero` | Derivatives.Divisibility.Count:326 | thm | 2 | norm_jet_minorProd_le_of_hasNormalForm |
| `isHomogeneous_columnDetProd` | Derivatives.Divisibility.Count:194 | thm | 4 | norm_jet_minorProd_le_of_isChargeExponent |
| `map_columnDetProd` | Derivatives.Divisibility.Count:174 | thm | 3 | norm_jet_minorProd_le_of_isChargeExponent |
| `minorProd` | Derivatives.Divisibility.Count:119 | def | 1 | norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `mul_sum_deductionTerm_le` | Derivatives.Divisibility.Count:545 | thm | 14 | norm_jet_minorProd_le_of_charges |
| `norm_jet_columnDetProd_subst` | Derivatives.Divisibility.Count:364 | thm | 9 | norm_jet_minorProd_le_of_isChargeExponent |
| `norm_jet_le_of_isHomogeneous` | Derivatives.Divisibility.Count:95 | thm | 2 | norm_jet_minorProd_le_of_isChargeExponent |
| `predictedDivisibility` | Derivatives.Divisibility.Count:419 | def | 4 | norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm |
| `HasNormalForm.prefactor_eq` | Derivatives.Divisibility.NormalForm:175 | thm | 7 | HasNormalForm.prefactor_integral、HasNormalForm.substFactor_spec |
| `constantCoeff_couplingSum` | Derivatives.Divisibility.NormalForm:98 | thm | 5 | HasNormalForm.norm_coeff_subst_le_one、HasNormalForm.substFactor_spec |
| `coupling` | Derivatives.Divisibility.NormalForm:39 | def | 1 | HasNormalForm.norm_coeff_subst_le_one |
| `couplingSum` | Derivatives.Divisibility.NormalForm:44 | def | 2 | HasNormalForm、HasNormalForm.norm_coeff_subst_le_one、HasNormalForm.prefactor_integral、HasNormalForm.rescale、HasNormalForm.substFactor_spec、exists_hasNormalForm |
| `dvd_coeff_subst_couplingSum` | Derivatives.Divisibility.NormalForm:254 | thm | 7 | HasNormalForm.norm_coeff_subst_le_one |
| `norm_coeff_expSubst_smul_le_one` | Derivatives.Divisibility.NormalForm:131 | thm | 1 | HasNormalForm.norm_coeff_subst_le_one |
| `normalPrefactor` | Derivatives.Divisibility.NormalForm:169 | def | 3 | HasNormalForm.prefactor_integral、HasNormalForm.substFactor、HasNormalForm.substFactor_spec |
| `rescale_couplingSum` | Derivatives.Divisibility.NormalForm:117 | thm | 8 | HasNormalForm.rescale |
| `subst_expSubst` | Derivatives.Divisibility.NormalForm:62 | thm | 1 | HasNormalForm.substFactor_spec |
| `IsExemptPair` | Derivatives.Divisibility.NullFrames:175 | def | 1 | norm_jet_minorProd_le_of_isChargeExponent |
| `PairingSide` | Derivatives.Divisibility.NullFrames:192 | inductive | 2 | norm_jet_minorProd_le_of_isChargeExponent |
| `congruenceDirectionMatrices` | Derivatives.Divisibility.NullFrames:430 | def | 17 | norm_jet_minorProd_le_of_isChargeExponent |
| `deductionTerm` | Derivatives.Divisibility.NullFrames:162 | def | 1 | norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_isChargeExponent |
| `exists_congruenceDirectionInputs` | Derivatives.Divisibility.NullFrames:442 | thm | 38 | norm_jet_minorProd_le_of_isChargeExponent |
| `newDirection` | Derivatives.Divisibility.NullFrames:415 | def | 1 | norm_jet_minorProd_le_of_isChargeExponent |
| `thetaProd` | Derivatives.FormalGroup.Resolution:136 | def | 1 | exists_hasNormalForm、exists_hasNormalForm_jetSeries |
| `IsIntegralAbove` | Derivatives.FormalGroup.Resolution:68 | def | 1 | exists_hasNormalForm、exists_hasNormalForm_jetSeries |
| `IsResolution` | Derivatives.FormalGroup.Resolution:59 | def | 2 | exists_hasNormalForm、exists_hasNormalForm_jetSeries |
| `Space.jetSeries_mul_eq_rescale` | Derivatives.FormalGroup.Resolution:177 | thm | 1 | exists_hasNormalForm_jetSeries |
| `daggerForms` | Derivatives.FormalGroup.Resolution:114 | def | 2 | exists_hasNormalForm、exists_hasNormalForm_jetSeries |
| `map_rescale` | Derivatives.FormalGroup.Resolution:168 | thm | 1 | exists_hasNormalForm_jetSeries |
| `norm_pow_succ_div_mul_piPrimeInt` | Derivatives.FormalGroup.ThetaProducts:114 | thm | 7 | exists_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `partner` | Derivatives.FormalGroup.ThetaProducts:106 | def | 33 | exists_hasNormalForm、exists_hasNormalForm_jetSeries、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `isIntegralAbove_of_finiteImage_mem` | Derivatives.Vacuum.Divisibility:139 | thm | 89 | exists_hasNormalForm_jetSeries |
| `integralAfter` | Derivatives.Vacuum.IntegralVacuum:342 | def | 11 | exists_hasNormalForm_jetSeries |
| `standardData` | Derivatives.Vacuum.IntegralVacuum:352 | def | 153 | exists_hasNormalForm_jetSeries、norm_jet_minorProd_jetSeries_le |
| `exists_jetSeries_map_eq_thetaProd_pow_mul` | Derivatives.Vacuum.StandardDataProducts:532 | thm | 246 | exists_hasNormalForm_jetSeries |
| `areaScale` | Derivatives.Vacuum.TightFrames:118 | def | 7 | exists_hasNormalForm_jetSeries |
| `cmCurve` | Derivatives.Vacuum.TightFrames:85 | def | 7 | exists_hasNormalForm、exists_hasNormalForm_jetSeries |
| `cmPeriod` | Derivatives.Vacuum.TightFrames:90 | def | 7 | exists_hasNormalForm_jetSeries |
| `jetScale` | Derivatives.Vacuum.TightFrames:128 | def | 92 | exists_hasNormalForm_jetSeries、norm_jet_minorProd_jetSeries_le |
| `norm_iota_periodFactor_eq_one` | Derivatives.Vacuum.TightFrames:349 | thm | 100 | exists_hasNormalForm_jetSeries |
| `periodFactor` | Derivatives.Vacuum.TightFrames:121 | def | 89 | exists_hasNormalForm_jetSeries |
| `instWeilDataE` | Foundation.Fields.WeilData:442 | def | 85 | exists_hasNormalForm_jetSeries、norm_jet_minorProd_jetSeries_le |
| `Parameters` | Reduction.Data.FieldsAndPlaces:61 | inductive | 1 | exists_hasNormalForm、exists_hasNormalForm_jetSeries、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `E` | Reduction.Data.FieldsAndPlaces:196 | def | 7 | exists_hasNormalForm、exists_hasNormalForm_jetSeries、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `K` | Reduction.Data.FieldsAndPlaces:173 | def | 3 | exists_hasNormalForm_jetSeries、norm_jet_minorProd_jetSeries_le |
| `chiK_eq_one_of_dvd` | Reduction.Data.FieldsAndPlaces:144 | thm | 14 | exists_hasNormalForm_jetSeries |
| `d` | Reduction.Data.FieldsAndPlaces:71 | def | 2 | exists_hasNormalForm、exists_hasNormalForm_jetSeries、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `instCMTypeE` | Reduction.Data.FieldsAndPlaces:306 | def | 23 | exists_hasNormalForm、exists_hasNormalForm_jetSeries、norm_jet_minorProd_jetSeries_le |
| `instFieldE` | Reduction.Data.FieldsAndPlaces:199 | def | 8 | exists_hasNormalForm、exists_hasNormalForm_jetSeries、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:199 | thm | 9 | exists_hasNormalForm、exists_hasNormalForm_jetSeries、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `instPrimeSevenModEight` | Reduction.Data.FieldsAndPlaces:85 | thm | 6 | exists_hasNormalForm、exists_hasNormalForm_jetSeries、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |
| `q₁` | Reduction.Data.FieldsAndPlaces:112 | def | 4 | exists_hasNormalForm_jetSeries |
| `Φ` | Reduction.Data.FieldsAndPlaces:201 | def | 9 | exists_hasNormalForm、exists_hasNormalForm_jetSeries、norm_jet_minorProd_jetSeries_le、norm_jet_minorProd_le_of_charges、norm_jet_minorProd_le_of_hasNormalForm、norm_jet_minorProd_le_of_isChargeExponent |

