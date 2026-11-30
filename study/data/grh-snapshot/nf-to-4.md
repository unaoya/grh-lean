## grh-snapshot：正規形から ④ 付値 ≤ s_fin（鋭さ）

評価の頂点 `New.Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`（New.Derivatives.Sharpness.BoundAttained:382）。閉包（New の部分。正規形の存在定理と定義は箱）：633 宣言。そのうち**正規形の側** 14（箱を含む）、**ほかの入力** 619。正規形の側が直接使うほかの入力（入口）122。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph NF["正規形の側"]
    a0["性質：leastValLE_partnerDegree_of_isCouplingFamily"]
    a1["性質：leastValLE_six_of_isCouplingFamily"]
    a2["exists_hasNormalForm_resolutionForms"]
    a3[["exists_rpow_neg_localPrimeSumTotal_le_norm_coeff"]]
    a4["leastValLE_six_of_isNearPair"]
    a5["leastValLE_twelve"]
    a6["leastValLE_twelve_localPrimeSumTotal_of_le"]
    a7["leastValLE_twelve_of_lt"]
    a8(["箱：HasNormalForm"])
    a9["性質：HasNormalForm.prefactor_integral"]
    a10["性質：HasNormalForm.rescale"]
    a11["性質：HasNormalForm.substFactor"]
    a12["性質：HasNormalForm.substFactor_spec"]
    a13(["箱：exists_hasNormalForm"])
  end
  subgraph OT["ほかの入力（入口のモジュール）"]
    subgraph f0["Derivatives.Divisibility"]
      o0[/"NormalForm（6、12）"/]
    end
    subgraph f1["Derivatives.FormalGroup"]
      o1[/"Resolution（4、5）"/]
      o2[/"ThetaProducts（1、33）"/]
    end
    subgraph f2["Derivatives.Sharpness"]
      o3[/"BoundAttained（6、301）"/]
      o4[/"Cases（20、369）"/]
      o5[/"Couplings（17、75）"/]
      o6[/"LeastValuation（7、51）"/]
      o7[/"NearPairs（7、87）"/]
    end
    subgraph f3["Derivatives.Vacuum"]
      o8[/"IntegralVacuum（3、157）"/]
      o9[/"ShortVectors（9、270）"/]
      o10[/"TightFrames（1、7）"/]
    end
    subgraph f4["Foundation.Fields"]
      o11[/"ChosenPlaces（1、52）"/]
      o12[/"WeilData（1、85）"/]
    end
    subgraph f5["Reduction.Data"]
      o13[/"AdmissibleData（19、67）"/]
      o14[/"FieldsAndPlaces（12、31）"/]
      o15[/"LevelAndTwists（1、102）"/]
      o16[/"Magnitudes（5、91）"/]
    end
    subgraph f6["UpperBound.Size"]
      o17[/"ShortColumns（2、54）"/]
    end
  end
  a0 --> a8
  a1 --> a0
  a2 --> a10
  a2 --> a13
  a3 --> a5
  a4 --> a1
  a4 --> a2
  a5 --> a6
  a5 --> a7
  a6 --> a4
  a7 --> a1
  a7 --> a2
  a9 --> a8
  a10 --> a12
  a11 --> a9
  a12 --> a11
  a13 --> a8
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
```

実線：正規形の側の中の依存（推移的な辺は省いた）。点線：正規形の側の宣言のどれかが、そのモジュールの入口を直接使う（どの宣言がどれを使うかは下の表）。二重枠が評価の頂点、丸が箱（正規形の存在定理と定義）、「性質：」は正規形の存在定理には届かず定義にだけ届く宣言（正規形を仮定にとる補題）。台形の括弧は（入口の数、入口から届く New の宣言の数。正規形の側は除く）。

### 正規形の側の宣言

| 宣言 | 場所 | 役割 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `HasNormalForm` | Derivatives.Divisibility.NormalForm:50 | 箱 | 8 | `F` has the normal form with the given numbers `ϖ` and `λ_{e j} = l e j`: `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral and `c_ϖ = ϖ ^ (p + 1) / p`. |
| `HasNormalForm.prefactor_integral` | Derivatives.Divisibility.NormalForm:186 | 性質（定義だけ） | 5 |  |
| `HasNormalForm.substFactor` | Derivatives.Divisibility.NormalForm:192 | 性質（定義だけ） | 6 | The integral factor after substituting the series `Z`. |
| `HasNormalForm.substFactor_spec` | Derivatives.Divisibility.NormalForm:199 | 性質（定義だけ） | 25 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `HasNormalForm.rescale` | Derivatives.Divisibility.NormalForm:225 | 性質（定義だけ） | 15 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `exists_hasNormalForm` | Derivatives.FormalGroup.ThetaProducts:439 | 箱 | 39 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be  |
| `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff` | Derivatives.Sharpness.BoundAttained:382 | 評価の頂点 | 77 | Sharpness. |
| `exists_hasNormalForm_resolutionForms` | Derivatives.Sharpness.Cases:229 | 存在定理を使う | 29 | Let `D` be admissible data for the parameters `P` and `p` a prime that is inert in `K = ℚ(√-d)`. |
| `leastValLE_twelve_of_lt` | Derivatives.Sharpness.Cases:532 | 存在定理を使う | 39 | Let `D` be admissible data for the parameters `P` and `p` a prime above `k = D.k = r + 1 - m` that is inert in `ℚ(√-d)`, `d = P.d`. |
| `leastValLE_six_of_isNearPair` | Derivatives.Sharpness.Cases:577 | 存在定理を使う | 28 | Let `D` be admissible data for the parameters `P`, `p` a prime with `2 < p ≤ k = D.k` that does not split in `ℚ(√-d)`, `w` a tight frame of length `M = D.M` with multiplicities `c`, and `(τ, e τ)` a near pair for each `τ ∈ Φ₀`: `e τ` lies i |
| `leastValLE_twelve_localPrimeSumTotal_of_le` | Derivatives.Sharpness.Cases:606 | 存在定理を使う | 61 | Let `D` be admissible data for the parameters `P`, with the CM field `E = D.E` and its places `τ ∈ D.Φ`, and `p ≤ k = D.k` a prime that does not split in `ℚ(√-d)`, `d = P.d`, with `ℂ` read in `ℂ_p` by the homomorphism `ιₚ` of `PadicPlace p` |
| `leastValLE_twelve` | Derivatives.Sharpness.Cases:668 | 存在定理を使う | 18 | Let `w` be a tight frame of length `M = D.M` with multiplicities `c` such that the form of `w i₀` has unit coefficients, and let `l` be a degree between the weights `κ(τ) = D.weight τ` and `κ(τ) + x ^ 42`. |
| `leastValLE_partnerDegree_of_isCouplingFamily` | Derivatives.Sharpness.Couplings:536 | 性質（定義だけ） | 74 | Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, and let `θ`, `y` be the series over `ℂ_[p]` of the normalized theta function `C.θ` and of the function `C.translatedY` of `℘` and `℘'` at `z + t`. |
| `leastValLE_six_of_isCouplingFamily` | Derivatives.Sharpness.Couplings:613 | 性質（定義だけ） | 52 | Couplings. |

### ほかの入力の入口（モジュール順）

| 入口の宣言 | 場所 | 種類 | 届く New の宣言 | 使う正規形の側の宣言 |
|---|---:|---:|---:|---:|
| `HasNormalForm.prefactor_eq` | Derivatives.Divisibility.NormalForm:175 | thm | 7 | HasNormalForm.prefactor_integral、HasNormalForm.substFactor_spec |
| `constantCoeff_couplingSum` | Derivatives.Divisibility.NormalForm:98 | thm | 5 | HasNormalForm.substFactor_spec、leastValLE_partnerDegree_of_isCouplingFamily |
| `couplingSum` | Derivatives.Divisibility.NormalForm:44 | def | 2 | HasNormalForm、HasNormalForm.prefactor_integral、HasNormalForm.rescale、HasNormalForm.substFactor_spec、exists_hasNormalForm、leastValLE_partnerDegree_of_isCouplingFamily |
| `normalPrefactor` | Derivatives.Divisibility.NormalForm:169 | def | 3 | HasNormalForm.prefactor_integral、HasNormalForm.substFactor、HasNormalForm.substFactor_spec |
| `rescale_couplingSum` | Derivatives.Divisibility.NormalForm:117 | thm | 8 | HasNormalForm.rescale |
| `subst_expSubst` | Derivatives.Divisibility.NormalForm:62 | thm | 1 | HasNormalForm.substFactor_spec |
| `thetaProd` | Derivatives.FormalGroup.Resolution:136 | def | 1 | exists_hasNormalForm、exists_hasNormalForm_resolutionForms、leastValLE_partnerDegree_of_isCouplingFamily、leastValLE_six_of_isCouplingFamily、leastValLE_six_of_isNearPair、leastValLE_twelve_of_lt |
| `IsIntegralAbove` | Derivatives.FormalGroup.Resolution:68 | def | 1 | exists_hasNormalForm、exists_hasNormalForm_resolutionForms |
| `IsResolution` | Derivatives.FormalGroup.Resolution:59 | def | 2 | exists_hasNormalForm、exists_hasNormalForm_resolutionForms |
| `daggerForms` | Derivatives.FormalGroup.Resolution:114 | def | 2 | exists_hasNormalForm、exists_hasNormalForm_resolutionForms |
| `partner` | Derivatives.FormalGroup.ThetaProducts:106 | def | 33 | exists_hasNormalForm、exists_hasNormalForm_resolutionForms、leastValLE_six_of_isNearPair、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `exists_le_norm_coeff_indicatorDatum` | Derivatives.Sharpness.BoundAttained:283 | thm | 196 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `indicatorDatum` | Derivatives.Sharpness.BoundAttained:150 | def | 104 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `norm_map_mul_intVacuum_le` | Derivatives.Sharpness.BoundAttained:334 | thm | 274 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `norm_natCast_prod_eq_rpow_neg_sum` | Derivatives.Sharpness.BoundAttained:122 | thm | 1 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `twelveSpace` | Derivatives.Sharpness.BoundAttained:130 | def | 48 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `twelveTaylor` | Derivatives.Sharpness.BoundAttained:139 | def | 108 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `thetaProd_smul` | Derivatives.Sharpness.Cases:71 | thm | 4 | exists_hasNormalForm_resolutionForms |
| `IsNearWeights` | Derivatives.Sharpness.Cases:290 | inductive | 52 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add` | Derivatives.Sharpness.Cases:383 | thm | 164 | leastValLE_twelve_localPrimeSumTotal_of_le |
| `isCouplingFamily_of_isNearPair` | Derivatives.Sharpness.Cases:429 | thm | 84 | leastValLE_six_of_isNearPair |
| `isIntegralAbove_resolutionVectors` | Derivatives.Sharpness.Cases:156 | thm | 122 | exists_hasNormalForm_resolutionForms |
| `isResolution_resolutionVectors` | Derivatives.Sharpness.Cases:114 | thm | 113 | exists_hasNormalForm_resolutionForms |
| `leastValLE_six_zero_of_inert` | Derivatives.Sharpness.Cases:209 | thm | 158 | leastValLE_twelve_of_lt |
| `leastValLE_twelve_of_split` | Derivatives.Sharpness.Cases:514 | thm | 161 | leastValLE_twelve |
| `norm_resolutionForms_le_one` | Derivatives.Sharpness.Cases:259 | thm | 114 | leastValLE_six_of_isNearPair、leastValLE_twelve_of_lt |
| `norm_taylorScale` | Derivatives.Sharpness.Cases:203 | thm | 127 | exists_hasNormalForm_resolutionForms |
| `padicValNat_factorial_sub_min_le` | Derivatives.Sharpness.Cases:333 | thm | 146 | leastValLE_twelve_of_lt |
| `partner_bijective` | Derivatives.Sharpness.Cases:487 | thm | 49 | leastValLE_twelve_of_lt |
| `powerDegree_add_partnerDegree_le_of_isNearPair` | Derivatives.Sharpness.Cases:448 | thm | 146 | leastValLE_twelve_localPrimeSumTotal_of_le |
| `powerDegree_add_partnerDegree_le_of_k_lt` | Derivatives.Sharpness.Cases:491 | thm | 137 | leastValLE_twelve_of_lt |
| `resolutionForms_eq_smul` | Derivatives.Sharpness.Cases:134 | thm | 119 | exists_hasNormalForm_resolutionForms |
| `resolutionVectors` | Derivatives.Sharpness.Cases:93 | def | 49 | exists_hasNormalForm_resolutionForms |
| `sum_padicValNat_factorial_le_add` | Derivatives.Sharpness.Cases:364 | thm | 111 | leastValLE_twelve_localPrimeSumTotal_of_le |
| `taylorScale` | Derivatives.Sharpness.Cases:98 | def | 103 | exists_hasNormalForm_resolutionForms |
| `resolutionForms` | Derivatives.Sharpness.Cases:80 | def | 90 | exists_hasNormalForm_resolutionForms、exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `chiK_eq_neg_one_of_ne` | Derivatives.Sharpness.Cases:572 | thm | 1 | leastValLE_twelve |
| `exists_prod_rescale_rescale_thetaProd_eq` | Derivatives.Sharpness.Couplings:510 | thm | 16 | leastValLE_partnerDegree_of_isCouplingFamily |
| `isUnit_of_rescale_thetaProd_eq` | Derivatives.Sharpness.Couplings:496 | thm | 3 | leastValLE_partnerDegree_of_isCouplingFamily |
| `norm_pow_div_of_inert` | Derivatives.Sharpness.Couplings:470 | thm | 2 | leastValLE_partnerDegree_of_isCouplingFamily |
| `one_lt_norm_pow_div_of_inert` | Derivatives.Sharpness.Couplings:484 | thm | 3 | leastValLE_partnerDegree_of_isCouplingFamily |
| `varpiValuation_mul_add_one_of_inert` | Derivatives.Sharpness.Couplings:461 | thm | 1 | leastValLE_six_of_isCouplingFamily |
| `IsCouplingFamily` | Derivatives.Sharpness.Couplings:53 | inductive | 1 | leastValLE_partnerDegree_of_isCouplingFamily、leastValLE_six_of_isCouplingFamily、leastValLE_twelve_of_lt |
| `IsCouplingFamily.norm_coeff_pairExponent` | Derivatives.Sharpness.Couplings:390 | thm | 49 | leastValLE_partnerDegree_of_isCouplingFamily |
| `IsCouplingFamily.odd` | Derivatives.Sharpness.Couplings:58 | thm | 2 | leastValLE_six_of_isCouplingFamily |
| `coeff_prod_copySubst_rescale` | Derivatives.Sharpness.Couplings:337 | thm | 5 | leastValLE_partnerDegree_of_isCouplingFamily |
| `couplingSubst` | Derivatives.Sharpness.Couplings:305 | def | 1 | leastValLE_partnerDegree_of_isCouplingFamily |
| `degree_partnerDegree` | Derivatives.Sharpness.Couplings:89 | thm | 2 | leastValLE_six_of_isCouplingFamily |
| `degree_powerDegree` | Derivatives.Sharpness.Couplings:85 | thm | 2 | leastValLE_six_of_isCouplingFamily |
| `mapDomain_fst_pairExponent` | Derivatives.Sharpness.Couplings:201 | thm | 2 | leastValLE_partnerDegree_of_isCouplingFamily |
| `norm_couplingSubst_le_one` | Derivatives.Sharpness.Couplings:311 | thm | 2 | leastValLE_partnerDegree_of_isCouplingFamily |
| `pairExponent` | Derivatives.Sharpness.Couplings:197 | def | 1 | leastValLE_partnerDegree_of_isCouplingFamily |
| `partnerDegree` | Derivatives.Sharpness.Couplings:68 | def | 1 | leastValLE_partnerDegree_of_isCouplingFamily、leastValLE_six_of_isCouplingFamily、leastValLE_six_of_isNearPair、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `powerDegree` | Derivatives.Sharpness.Couplings:64 | def | 1 | leastValLE_partnerDegree_of_isCouplingFamily、leastValLE_six_of_isCouplingFamily、leastValLE_six_of_isNearPair、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `LeastValLE` | Derivatives.Sharpness.LeastValuation:255 | def | 2 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_partnerDegree_of_isCouplingFamily、leastValLE_six_of_isCouplingFamily、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `LeastValLE.add` | Derivatives.Sharpness.LeastValuation:298 | thm | 3 | leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `LeastValLE.mono` | Derivatives.Sharpness.LeastValuation:282 | thm | 3 | leastValLE_six_of_isCouplingFamily、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `leastValLE_of_copySubst` | Derivatives.Sharpness.LeastValuation:312 | thm | 9 | leastValLE_partnerDegree_of_isCouplingFamily |
| `leastValLE_of_unit_coefficients` | Derivatives.Sharpness.LeastValuation:524 | thm | 48 | leastValLE_twelve_localPrimeSumTotal_of_le |
| `leastValLE_zero` | Derivatives.Sharpness.LeastValuation:291 | thm | 4 | leastValLE_six_of_isNearPair |
| `copySubst` | Derivatives.Sharpness.LeastValuation:107 | def | 1 | leastValLE_partnerDegree_of_isCouplingFamily |
| `IsNearPair` | Derivatives.Sharpness.NearPairs:115 | inductive | 52 | leastValLE_six_of_isNearPair、leastValLE_twelve_localPrimeSumTotal_of_le |
| `IsNearPair.exponent_unique` | Derivatives.Sharpness.NearPairs:160 | thm | 81 | leastValLE_twelve_localPrimeSumTotal_of_le |
| `IsNearPair.inert` | Derivatives.Sharpness.NearPairs:141 | thm | 65 | leastValLE_six_of_isNearPair |
| `IsNearPair.two_mul_lt` | Derivatives.Sharpness.NearPairs:121 | thm | 53 | leastValLE_twelve_localPrimeSumTotal_of_le |
| `lossFactorCount` | Derivatives.Sharpness.NearPairs:232 | def | 51 | leastValLE_twelve_of_lt |
| `lossProduct` | Derivatives.Sharpness.NearPairs:236 | def | 52 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `lossProduct_ne_zero` | Derivatives.Sharpness.NearPairs:241 | thm | 53 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `exists_intVacuum_ne_zero` | Derivatives.Vacuum.IntegralVacuum:456 | thm | 157 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `intVacuum` | Derivatives.Vacuum.IntegralVacuum:339 | def | 151 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `vacuumScale` | Derivatives.Vacuum.IntegralVacuum:325 | def | 150 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `levelFrameCopies` | Derivatives.Vacuum.ShortVectors:882 | def | 76 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `levelFrameIndex` | Derivatives.Vacuum.ShortVectors:875 | def | 51 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `levelFrameVector` | Derivatives.Vacuum.ShortVectors:878 | def | 64 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `levelFrame_spec` | Derivatives.Vacuum.ShortVectors:890 | thm | 270 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `levelUnitIndex` | Derivatives.Vacuum.ShortVectors:886 | def | 57 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `HasUnitLinearForm` | Derivatives.Vacuum.ShortVectors:607 | def | 90 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `orbitFrameIndex` | Derivatives.Vacuum.ShortVectors:490 | def | 10 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `orbitFramePair` | Derivatives.Vacuum.ShortVectors:498 | def | 22 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `pairedOrbitIndex` | Derivatives.Vacuum.ShortVectors:503 | def | 23 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `cmCurve` | Derivatives.Vacuum.TightFrames:85 | def | 7 | exists_hasNormalForm、exists_hasNormalForm_resolutionForms、exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `piM` | Foundation.Fields.ChosenPlaces:66 | def | 52 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `instWeilDataE` | Foundation.Fields.WeilData:442 | def | 85 | exists_hasNormalForm_resolutionForms、exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `Data` | Reduction.Data.AdmissibleData:79 | inductive | 45 | exists_hasNormalForm_resolutionForms、exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `E` | Reduction.Data.AdmissibleData:188 | def | 47 | exists_hasNormalForm_resolutionForms、exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `M` | Reduction.Data.AdmissibleData:242 | def | 47 | exists_hasNormalForm_resolutionForms、exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `b` | Reduction.Data.AdmissibleData:185 | def | 47 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `f` | Reduction.Data.AdmissibleData:198 | def | 49 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_twelve_localPrimeSumTotal_of_le |
| `instIsCMFieldE` | Reduction.Data.AdmissibleData:189 | thm | 50 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `instNeZeroNatM` | Reduction.Data.AdmissibleData:243 | thm | 50 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `instNumberFieldE` | Reduction.Data.AdmissibleData:189 | thm | 48 | exists_hasNormalForm_resolutionForms、exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `k` | Reduction.Data.AdmissibleData:207 | def | 48 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `logB` | Reduction.Data.AdmissibleData:97 | def | 46 | leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le |
| `logX` | Reduction.Data.AdmissibleData:93 | def | 46 | leastValLE_twelve |
| `logX₁` | Reduction.Data.AdmissibleData:95 | def | 46 | leastValLE_twelve |
| `m` | Reduction.Data.AdmissibleData:116 | def | 46 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `q₁` | Reduction.Data.AdmissibleData:194 | def | 47 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `towerExp` | Reduction.Data.AdmissibleData:120 | def | 46 | exists_hasNormalForm_resolutionForms、exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `weight` | Reduction.Data.AdmissibleData:144 | def | 47 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_twelve_of_lt |
| `x` | Reduction.Data.AdmissibleData:179 | def | 47 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `Φ` | Reduction.Data.AdmissibleData:191 | def | 48 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `constantBound` | Reduction.Data.AdmissibleData:50 | def | 12 | leastValLE_twelve |
| `Parameters` | Reduction.Data.FieldsAndPlaces:61 | inductive | 1 | exists_hasNormalForm、exists_hasNormalForm_resolutionForms、exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `E` | Reduction.Data.FieldsAndPlaces:196 | def | 7 | exists_hasNormalForm、exists_hasNormalForm_resolutionForms、exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `d` | Reduction.Data.FieldsAndPlaces:71 | def | 2 | exists_hasNormalForm、exists_hasNormalForm_resolutionForms、exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `instCMTypeE` | Reduction.Data.FieldsAndPlaces:306 | def | 23 | exists_hasNormalForm、exists_hasNormalForm_resolutionForms、exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `instFieldE` | Reduction.Data.FieldsAndPlaces:199 | def | 8 | exists_hasNormalForm、exists_hasNormalForm_resolutionForms、exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:199 | thm | 9 | exists_hasNormalForm、exists_hasNormalForm_resolutionForms、exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `instPrimeSevenModEight` | Reduction.Data.FieldsAndPlaces:85 | thm | 6 | exists_hasNormalForm、exists_hasNormalForm_resolutionForms、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `q₀` | Reduction.Data.FieldsAndPlaces:69 | def | 2 | leastValLE_twelve |
| `q₁` | Reduction.Data.FieldsAndPlaces:112 | def | 4 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `thirteen_le_of_chiK_ne_one` | Reduction.Data.FieldsAndPlaces:164 | thm | 15 | leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `Φ` | Reduction.Data.FieldsAndPlaces:201 | def | 9 | exists_hasNormalForm、exists_hasNormalForm_resolutionForms、exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `l₀` | Reduction.Data.FieldsAndPlaces:92 | def | 1 | leastValLE_twelve_localPrimeSumTotal_of_le |
| `weight_add_x_pow_le_two_mul_b` | Reduction.Data.LevelAndTwists:76 | thm | 102 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff |
| `hasLogBound_natCast` | Reduction.Data.Magnitudes:219 | thm | 52 | leastValLE_twelve |
| `instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg` | Reduction.Data.Magnitudes:467 | thm | 91 | leastValLE_twelve |
| `le_constantBound` | Reduction.Data.Magnitudes:57 | thm | 16 | leastValLE_twelve |
| `nat_le_of_hasLogBound` | Reduction.Data.Magnitudes:425 | thm | 54 | leastValLE_twelve |
| `scale_inequalities` | Reduction.Data.Magnitudes:78 | thm | 54 | leastValLE_twelve |
| `localPrimeSum` | UpperBound.Size.ShortColumns:70 | def | 52 | leastValLE_twelve_of_lt |
| `localPrimeSumTotal` | UpperBound.Size.ShortColumns:80 | def | 54 | exists_rpow_neg_localPrimeSumTotal_le_norm_coeff、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |

