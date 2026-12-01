## grh-snapshot：正規形から ④ 付値 ≤ s_fin（鋭さ）

評価の頂点 `New.Data.sharpnessVacuumScale_spec`（New.Derivatives.Sharpness.BoundAttained:440）。閉包（New の部分。正規形の存在定理と定義は箱）：679 宣言。そのうち**正規形の側** 14（箱を含む）、**ほかの入力** 665。正規形の側が直接使うほかの入力（入口）129。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph NF["正規形の側"]
    a0["性質：leastValLE_partnerDegree_of_isCouplingFamily"]
    a1["性質：leastValLE_six_of_isCouplingFamily"]
    a2["hasNormalForm_resolutionForms_atRoot"]
    a3["leastValLE_six_of_isNearPair"]
    a4["leastValLE_twelve"]
    a5["leastValLE_twelve_localPrimeSumTotal_of_le"]
    a6["leastValLE_twelve_of_lt"]
    a7[["sharpnessVacuumScale_spec"]]
    a8(["箱：HasNormalForm"])
    a9["性質：HasNormalForm.prefactor_integral"]
    a10["性質：HasNormalForm.rescale"]
    a11["性質：HasNormalForm.substFactor"]
    a12["性質：HasNormalForm.substFactor_spec"]
    a13(["箱：hasNormalForm_atRoot"])
  end
  subgraph OT["ほかの入力（入口のモジュール）"]
    subgraph f0["Derivatives.FormalGroup"]
      o0[/"CMCurve（1、7）"/]
      o1[/"Exponent（1、25）"/]
      o2[/"NormalForm（6、12）"/]
      o3[/"Resolution（4、5）"/]
      o4[/"ThetaProducts（1、33）"/]
    end
    subgraph f1["Derivatives.Sharpness"]
      o5[/"BoundAttained（7、316）"/]
      o6[/"Cases（20、380）"/]
      o7[/"Couplings（19、73）"/]
      o8[/"LeastValuation（11、57）"/]
      o9[/"NearPairs（7、87）"/]
    end
    subgraph f2["Derivatives.Vacuum"]
      o10[/"IntegralVacuumCore（2、152）"/]
      o11[/"ShortVectors（9、270）"/]
    end
    subgraph f3["Foundation.Fields"]
      o12[/"ChosenPlaces（1、52）"/]
      o13[/"LevelAndTwists（1、102）"/]
      o14[/"WeilData（1、85）"/]
    end
    subgraph f4["Reduction.Data"]
      o15[/"AdmissibleDataCore（19、67）"/]
      o16[/"FieldsAndPlaces（12、31）"/]
      o17[/"Magnitudes（5、91）"/]
    end
    subgraph f5["UpperBound.Size"]
      o18[/"PrimeSumData（2、54）"/]
    end
  end
  a0 --> a8
  a1 --> a0
  a2 --> a10
  a2 --> a13
  a3 --> a1
  a3 --> a2
  a4 --> a5
  a4 --> a6
  a5 --> a3
  a6 --> a1
  a6 --> a2
  a7 --> a4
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
  NF -.-> o18
```

実線：正規形の側の中の依存（推移的な辺は省いた）。点線：正規形の側の宣言のどれかが、そのモジュールの入口を直接使う（どの宣言がどれを使うかは下の表）。二重枠が評価の頂点、丸が箱（正規形の存在定理と定義）、「性質：」は正規形の存在定理には届かず定義にだけ届く宣言（正規形を仮定にとる補題）。台形の括弧は（入口の数、入口から届く New の宣言の数。正規形の側は除く）。

### 正規形の側の宣言

| 宣言 | 場所 | 役割 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `HasNormalForm` | Derivatives.FormalGroup.NormalForm:50 | 箱 | 8 | `F` has the normal form with the given numbers `ϖ` and `λ_{e j} = l e j`: `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral and `c_ϖ = ϖ ^ (p + 1) / p`. |
| `HasNormalForm.prefactor_integral` | Derivatives.FormalGroup.NormalForm:185 | 性質（定義だけ） | 5 |  |
| `HasNormalForm.substFactor` | Derivatives.FormalGroup.NormalForm:191 | 性質（定義だけ） | 5 | The integral factor after substituting the series `Z`. |
| `HasNormalForm.substFactor_spec` | Derivatives.FormalGroup.NormalForm:197 | 性質（定義だけ） | 25 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `HasNormalForm.rescale` | Derivatives.FormalGroup.NormalForm:223 | 性質（定義だけ） | 15 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `hasNormalForm_atRoot` | Derivatives.FormalGroup.ThetaProducts:443 | 箱 | 44 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be  |
| `sharpnessVacuumScale_spec` | Derivatives.Sharpness.BoundAttained:440 | 評価の頂点 | 80 | Sharpness. |
| `hasNormalForm_resolutionForms_atRoot` | Derivatives.Sharpness.Cases:229 | 存在定理を使う | 33 | Let `D` be admissible data for the parameters `P` and `p` a prime that is inert in `K = ℚ(√-d)`. |
| `leastValLE_twelve_of_lt` | Derivatives.Sharpness.Cases:536 | 存在定理を使う | 39 | Let `D` be admissible data for the parameters `P` and `p` a prime above `k = D.k = r + 1 - m` that is inert in `ℚ(√-d)`, `d = P.d`. |
| `leastValLE_six_of_isNearPair` | Derivatives.Sharpness.Cases:581 | 存在定理を使う | 28 | Let `D` be admissible data for the parameters `P`, `p` a prime with `2 < p ≤ k = D.k` that does not split in `ℚ(√-d)`, `w` a tight frame of length `M = D.M` with multiplicities `c`, and `(τ, e τ)` a near pair for each `τ ∈ Φ₀`: `e τ` lies i |
| `leastValLE_twelve_localPrimeSumTotal_of_le` | Derivatives.Sharpness.Cases:610 | 存在定理を使う | 60 | Let `D` be admissible data for the parameters `P`, with the CM field `E = D.E` and its places `τ ∈ D.Φ`, and `p ≤ k = D.k` a prime that does not split in `ℚ(√-d)`, `d = P.d`, with `ℂ` read in `ℂ_p` by the homomorphism `ιₚ` of `PadicPlace p` |
| `leastValLE_twelve` | Derivatives.Sharpness.Cases:671 | 存在定理を使う | 18 | Let `w` be a tight frame of length `M = D.M` with multiplicities `c` such that the form of `w i₀` has unit coefficients, and let `l` be a degree between the weights `κ(τ) = D.weight τ` and `κ(τ) + x ^ 42`. |
| `leastValLE_partnerDegree_of_isCouplingFamily` | Derivatives.Sharpness.Couplings:544 | 性質（定義だけ） | 76 | Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, and let `θ`, `y` be the series over `ℂ_[p]` of the normalized theta function `C.θ` and of the function `C.translatedY` of `℘` and `℘'` at `z + t`. |
| `leastValLE_six_of_isCouplingFamily` | Derivatives.Sharpness.Couplings:623 | 性質（定義だけ） | 52 | Couplings. |

### ほかの入力の入口（モジュール順）

| 入口の宣言 | 場所 | 種類 | 届く New の宣言 | 使う正規形の側の宣言 |
|---|---:|---:|---:|---:|
| `cmCurve` | Derivatives.FormalGroup.CMCurve:21 | def | 7 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `exponentCouplingCoefficient` | Derivatives.FormalGroup.Exponent:836 | def | 25 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve_of_lt |
| `HasNormalForm.prefactor_eq` | Derivatives.FormalGroup.NormalForm:174 | thm | 7 | HasNormalForm.prefactor_integral、HasNormalForm.substFactor_spec |
| `constantCoeff_couplingSum` | Derivatives.FormalGroup.NormalForm:98 | thm | 5 | HasNormalForm.substFactor_spec、leastValLE_partnerDegree_of_isCouplingFamily |
| `couplingSum` | Derivatives.FormalGroup.NormalForm:44 | def | 2 | HasNormalForm、HasNormalForm.prefactor_integral、HasNormalForm.rescale、HasNormalForm.substFactor_spec、hasNormalForm_atRoot、leastValLE_partnerDegree_of_isCouplingFamily |
| `normalPrefactor` | Derivatives.FormalGroup.NormalForm:169 | def | 3 | HasNormalForm.prefactor_integral、HasNormalForm.substFactor、HasNormalForm.substFactor_spec |
| `rescale_couplingSum` | Derivatives.FormalGroup.NormalForm:117 | thm | 8 | HasNormalForm.rescale |
| `subst_expSubst` | Derivatives.FormalGroup.NormalForm:62 | thm | 1 | HasNormalForm.substFactor_spec |
| `thetaProd` | Derivatives.FormalGroup.Resolution:158 | def | 1 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_partnerDegree_of_isCouplingFamily、leastValLE_six_of_isCouplingFamily、leastValLE_six_of_isNearPair、leastValLE_twelve_of_lt |
| `IsIntegralAbove` | Derivatives.FormalGroup.Resolution:68 | def | 1 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot |
| `IsResolution` | Derivatives.FormalGroup.Resolution:59 | def | 2 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot |
| `daggerForms` | Derivatives.FormalGroup.Resolution:136 | def | 2 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot |
| `partner` | Derivatives.FormalGroup.ThetaProducts:107 | def | 33 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `exists_le_norm_coeff_indicatorDatum` | Derivatives.Sharpness.BoundAttained:329 | thm | 210 | sharpnessVacuumScale_spec |
| `indicatorDatum` | Derivatives.Sharpness.BoundAttained:151 | def | 104 | sharpnessVacuumScale_spec |
| `norm_map_mul_intVacuum_le` | Derivatives.Sharpness.BoundAttained:386 | thm | 275 | sharpnessVacuumScale_spec |
| `norm_natCast_prod_eq_rpow_neg_sum` | Derivatives.Sharpness.BoundAttained:123 | thm | 1 | sharpnessVacuumScale_spec |
| `sharpnessVacuumScale` | Derivatives.Sharpness.BoundAttained:434 | def | 176 | sharpnessVacuumScale_spec |
| `twelveSpace` | Derivatives.Sharpness.BoundAttained:131 | def | 48 | sharpnessVacuumScale_spec |
| `twelveTaylor` | Derivatives.Sharpness.BoundAttained:140 | def | 108 | sharpnessVacuumScale_spec |
| `thetaProd_smul` | Derivatives.Sharpness.Cases:71 | thm | 4 | hasNormalForm_resolutionForms_atRoot |
| `IsNearWeights` | Derivatives.Sharpness.Cases:294 | inductive | 52 | leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add` | Derivatives.Sharpness.Cases:387 | thm | 164 | leastValLE_twelve_localPrimeSumTotal_of_le |
| `isCouplingFamily_of_isNearPair` | Derivatives.Sharpness.Cases:433 | thm | 84 | leastValLE_six_of_isNearPair |
| `isIntegralAbove_resolutionVectors` | Derivatives.Sharpness.Cases:156 | thm | 122 | hasNormalForm_resolutionForms_atRoot |
| `isResolution_resolutionVectors` | Derivatives.Sharpness.Cases:114 | thm | 113 | hasNormalForm_resolutionForms_atRoot |
| `leastValLE_six_zero_of_inert` | Derivatives.Sharpness.Cases:209 | thm | 163 | leastValLE_twelve_of_lt |
| `leastValLE_twelve_of_split` | Derivatives.Sharpness.Cases:518 | thm | 167 | leastValLE_twelve |
| `norm_resolutionForms_le_one` | Derivatives.Sharpness.Cases:263 | thm | 114 | leastValLE_six_of_isNearPair、leastValLE_twelve_of_lt |
| `norm_taylorScale` | Derivatives.Sharpness.Cases:203 | thm | 132 | hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve_of_lt |
| `padicValNat_factorial_sub_min_le` | Derivatives.Sharpness.Cases:337 | thm | 146 | leastValLE_twelve_of_lt |
| `partner_bijective` | Derivatives.Sharpness.Cases:491 | thm | 49 | leastValLE_twelve_of_lt |
| `powerDegree_add_partnerDegree_le_of_isNearPair` | Derivatives.Sharpness.Cases:452 | thm | 146 | leastValLE_twelve_localPrimeSumTotal_of_le |
| `powerDegree_add_partnerDegree_le_of_k_lt` | Derivatives.Sharpness.Cases:495 | thm | 137 | leastValLE_twelve_of_lt |
| `resolutionForms_eq_smul` | Derivatives.Sharpness.Cases:134 | thm | 119 | hasNormalForm_resolutionForms_atRoot |
| `resolutionVectors` | Derivatives.Sharpness.Cases:93 | def | 49 | hasNormalForm_resolutionForms_atRoot |
| `sum_padicValNat_factorial_le_add` | Derivatives.Sharpness.Cases:368 | thm | 111 | leastValLE_twelve_localPrimeSumTotal_of_le |
| `taylorScale` | Derivatives.Sharpness.Cases:98 | def | 103 | hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve_of_lt |
| `resolutionForms` | Derivatives.Sharpness.Cases:80 | def | 90 | hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `chiK_eq_neg_one_of_ne` | Derivatives.Sharpness.Cases:576 | thm | 1 | leastValLE_twelve |
| `integralScaledThetaProd` | Derivatives.Sharpness.Couplings:519 | def | 4 | leastValLE_partnerDegree_of_isCouplingFamily |
| `integralScaledThetaProd_spec` | Derivatives.Sharpness.Couplings:528 | thm | 7 | leastValLE_partnerDegree_of_isCouplingFamily |
| `isUnit_of_rescale_thetaProd_eq` | Derivatives.Sharpness.Couplings:491 | thm | 3 | leastValLE_partnerDegree_of_isCouplingFamily |
| `norm_pow_div_of_inert` | Derivatives.Sharpness.Couplings:465 | thm | 2 | leastValLE_partnerDegree_of_isCouplingFamily |
| `one_lt_norm_pow_div_of_inert` | Derivatives.Sharpness.Couplings:479 | thm | 3 | leastValLE_partnerDegree_of_isCouplingFamily |
| `rescale_scaledThetaProd_mem_range` | Derivatives.Sharpness.Couplings:505 | thm | 9 | leastValLE_partnerDegree_of_isCouplingFamily |
| `varpiValuation_mul_add_one_of_inert` | Derivatives.Sharpness.Couplings:456 | thm | 1 | leastValLE_six_of_isCouplingFamily |
| `IsCouplingFamily` | Derivatives.Sharpness.Couplings:53 | inductive | 1 | leastValLE_partnerDegree_of_isCouplingFamily、leastValLE_six_of_isCouplingFamily、leastValLE_twelve_of_lt |
| `IsCouplingFamily.norm_coeff_pairExponent` | Derivatives.Sharpness.Couplings:385 | thm | 49 | leastValLE_partnerDegree_of_isCouplingFamily |
| `IsCouplingFamily.odd` | Derivatives.Sharpness.Couplings:58 | thm | 2 | leastValLE_six_of_isCouplingFamily |
| `coeff_prod_copySubst_rescale` | Derivatives.Sharpness.Couplings:333 | thm | 5 | leastValLE_partnerDegree_of_isCouplingFamily |
| `couplingSubst` | Derivatives.Sharpness.Couplings:301 | def | 1 | leastValLE_partnerDegree_of_isCouplingFamily |
| `degree_partnerDegree` | Derivatives.Sharpness.Couplings:89 | thm | 2 | leastValLE_six_of_isCouplingFamily |
| `degree_powerDegree` | Derivatives.Sharpness.Couplings:85 | thm | 2 | leastValLE_six_of_isCouplingFamily |
| `mapDomain_fst_pairExponent` | Derivatives.Sharpness.Couplings:197 | thm | 2 | leastValLE_partnerDegree_of_isCouplingFamily |
| `norm_couplingSubst_le_one` | Derivatives.Sharpness.Couplings:307 | thm | 2 | leastValLE_partnerDegree_of_isCouplingFamily |
| `pairExponent` | Derivatives.Sharpness.Couplings:193 | def | 1 | leastValLE_partnerDegree_of_isCouplingFamily |
| `partnerDegree` | Derivatives.Sharpness.Couplings:68 | def | 1 | leastValLE_partnerDegree_of_isCouplingFamily、leastValLE_six_of_isCouplingFamily、leastValLE_six_of_isNearPair、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `powerDegree` | Derivatives.Sharpness.Couplings:64 | def | 1 | leastValLE_partnerDegree_of_isCouplingFamily、leastValLE_six_of_isCouplingFamily、leastValLE_six_of_isNearPair、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `LeastValLE` | Derivatives.Sharpness.LeastValuation:336 | def | 2 | leastValLE_partnerDegree_of_isCouplingFamily、leastValLE_six_of_isCouplingFamily、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `LeastValLE.add` | Derivatives.Sharpness.LeastValuation:379 | thm | 3 | leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `LeastValLE.mono` | Derivatives.Sharpness.LeastValuation:363 | thm | 3 | leastValLE_six_of_isCouplingFamily、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `leastValLE_of_copySubst` | Derivatives.Sharpness.LeastValuation:393 | thm | 9 | leastValLE_partnerDegree_of_isCouplingFamily |
| `leastValLE_of_unit_coefficients` | Derivatives.Sharpness.LeastValuation:591 | thm | 54 | leastValLE_twelve_localPrimeSumTotal_of_le |
| `leastValLE_zero` | Derivatives.Sharpness.LeastValuation:372 | thm | 4 | leastValLE_six_of_isNearPair |
| `scaledThetaProd` | Derivatives.Sharpness.LeastValuation:510 | def | 2 | leastValLE_partnerDegree_of_isCouplingFamily |
| `copySubst` | Derivatives.Sharpness.LeastValuation:108 | def | 1 | leastValLE_partnerDegree_of_isCouplingFamily |
| `padicInt_neg_one_sum_four_squares` | Derivatives.Sharpness.LeastValuation:251 | thm | 1 | leastValLE_partnerDegree_of_isCouplingFamily |
| `sixSquareScales` | Derivatives.Sharpness.LeastValuation:314 | def | 1 | leastValLE_partnerDegree_of_isCouplingFamily |
| `sum_sq_sixSquareScales` | Derivatives.Sharpness.LeastValuation:322 | thm | 2 | leastValLE_partnerDegree_of_isCouplingFamily |
| `IsNearPair` | Derivatives.Sharpness.NearPairs:115 | inductive | 52 | leastValLE_six_of_isNearPair、leastValLE_twelve_localPrimeSumTotal_of_le |
| `IsNearPair.exponent_unique` | Derivatives.Sharpness.NearPairs:160 | thm | 81 | leastValLE_twelve_localPrimeSumTotal_of_le |
| `IsNearPair.inert` | Derivatives.Sharpness.NearPairs:141 | thm | 65 | leastValLE_six_of_isNearPair |
| `IsNearPair.two_mul_lt` | Derivatives.Sharpness.NearPairs:121 | thm | 53 | leastValLE_twelve_localPrimeSumTotal_of_le |
| `lossFactorCount` | Derivatives.Sharpness.NearPairs:232 | def | 51 | leastValLE_twelve_of_lt |
| `lossProduct` | Derivatives.Sharpness.NearPairs:236 | def | 52 | leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `lossProduct_ne_zero` | Derivatives.Sharpness.NearPairs:241 | thm | 53 | sharpnessVacuumScale_spec |
| `intVacuum` | Derivatives.Vacuum.IntegralVacuumCore:417 | def | 152 | sharpnessVacuumScale_spec |
| `vacuumScale` | Derivatives.Vacuum.IntegralVacuumCore:403 | def | 151 | sharpnessVacuumScale_spec |
| `levelFrameCopies` | Derivatives.Vacuum.ShortVectors:886 | def | 76 | sharpnessVacuumScale_spec |
| `levelFrameIndex` | Derivatives.Vacuum.ShortVectors:879 | def | 51 | sharpnessVacuumScale_spec |
| `levelFrameVector` | Derivatives.Vacuum.ShortVectors:882 | def | 64 | sharpnessVacuumScale_spec |
| `levelFrame_spec` | Derivatives.Vacuum.ShortVectors:894 | thm | 270 | sharpnessVacuumScale_spec |
| `levelUnitIndex` | Derivatives.Vacuum.ShortVectors:890 | def | 57 | sharpnessVacuumScale_spec |
| `HasUnitLinearForm` | Derivatives.Vacuum.ShortVectors:611 | def | 90 | sharpnessVacuumScale_spec |
| `orbitFrameIndex` | Derivatives.Vacuum.ShortVectors:491 | def | 10 | sharpnessVacuumScale_spec |
| `orbitFramePair` | Derivatives.Vacuum.ShortVectors:501 | def | 22 | sharpnessVacuumScale_spec |
| `pairedOrbitIndex` | Derivatives.Vacuum.ShortVectors:506 | def | 23 | sharpnessVacuumScale_spec |
| `piM` | Foundation.Fields.ChosenPlaces:65 | def | 52 | sharpnessVacuumScale_spec |
| `weight_add_x_pow_le_two_mul_b` | Foundation.Fields.LevelAndTwists:76 | thm | 102 | sharpnessVacuumScale_spec |
| `instWeilDataE` | Foundation.Fields.WeilData:443 | def | 85 | hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `Data` | Reduction.Data.AdmissibleDataCore:78 | inductive | 45 | hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `E` | Reduction.Data.AdmissibleDataCore:187 | def | 47 | hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `M` | Reduction.Data.AdmissibleDataCore:248 | def | 47 | hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `b` | Reduction.Data.AdmissibleDataCore:184 | def | 47 | sharpnessVacuumScale_spec |
| `f` | Reduction.Data.AdmissibleDataCore:197 | def | 49 | leastValLE_twelve_localPrimeSumTotal_of_le、sharpnessVacuumScale_spec |
| `instIsCMFieldE` | Reduction.Data.AdmissibleDataCore:188 | thm | 50 | sharpnessVacuumScale_spec |
| `instNeZeroNatM` | Reduction.Data.AdmissibleDataCore:249 | thm | 50 | sharpnessVacuumScale_spec |
| `instNumberFieldE` | Reduction.Data.AdmissibleDataCore:188 | thm | 48 | hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `k` | Reduction.Data.AdmissibleDataCore:206 | def | 48 | leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `logB` | Reduction.Data.AdmissibleDataCore:96 | def | 46 | leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le |
| `logX` | Reduction.Data.AdmissibleDataCore:92 | def | 46 | leastValLE_twelve |
| `logX₁` | Reduction.Data.AdmissibleDataCore:94 | def | 46 | leastValLE_twelve |
| `m` | Reduction.Data.AdmissibleDataCore:115 | def | 46 | sharpnessVacuumScale_spec |
| `q₁` | Reduction.Data.AdmissibleDataCore:193 | def | 47 | sharpnessVacuumScale_spec |
| `towerExp` | Reduction.Data.AdmissibleDataCore:119 | def | 46 | hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `weight` | Reduction.Data.AdmissibleDataCore:143 | def | 47 | leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `x` | Reduction.Data.AdmissibleDataCore:178 | def | 47 | sharpnessVacuumScale_spec |
| `Φ` | Reduction.Data.AdmissibleDataCore:190 | def | 48 | leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `constantBound` | Reduction.Data.AdmissibleDataCore:50 | def | 12 | leastValLE_twelve |
| `Parameters` | Reduction.Data.FieldsAndPlaces:61 | inductive | 1 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `E` | Reduction.Data.FieldsAndPlaces:196 | def | 7 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `d` | Reduction.Data.FieldsAndPlaces:71 | def | 2 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `instCMTypeE` | Reduction.Data.FieldsAndPlaces:306 | def | 23 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `instFieldE` | Reduction.Data.FieldsAndPlaces:199 | def | 8 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `instNumberFieldE` | Reduction.Data.FieldsAndPlaces:199 | thm | 9 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、sharpnessVacuumScale_spec |
| `instPrimeSevenModEight` | Reduction.Data.FieldsAndPlaces:85 | thm | 6 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `q₀` | Reduction.Data.FieldsAndPlaces:69 | def | 2 | leastValLE_twelve |
| `q₁` | Reduction.Data.FieldsAndPlaces:112 | def | 4 | sharpnessVacuumScale_spec |
| `thirteen_le_of_chiK_ne_one` | Reduction.Data.FieldsAndPlaces:164 | thm | 15 | leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `Φ` | Reduction.Data.FieldsAndPlaces:201 | def | 9 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `l₀` | Reduction.Data.FieldsAndPlaces:92 | def | 1 | leastValLE_twelve_localPrimeSumTotal_of_le |
| `hasLogBound_natCast` | Reduction.Data.Magnitudes:219 | thm | 52 | leastValLE_twelve |
| `instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg` | Reduction.Data.Magnitudes:467 | thm | 91 | leastValLE_twelve |
| `le_constantBound` | Reduction.Data.Magnitudes:57 | thm | 16 | leastValLE_twelve |
| `nat_le_of_hasLogBound` | Reduction.Data.Magnitudes:425 | thm | 54 | leastValLE_twelve |
| `scale_inequalities` | Reduction.Data.Magnitudes:78 | thm | 54 | leastValLE_twelve |
| `localPrimeSum` | UpperBound.Size.PrimeSumData:20 | def | 52 | leastValLE_twelve_of_lt |
| `localPrimeSumTotal` | UpperBound.Size.PrimeSumData:30 | def | 54 | leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |

