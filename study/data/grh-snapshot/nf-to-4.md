## grh-snapshot：正規形から ④ 付値 ≤ s_fin（鋭さ）

評価の頂点 `New.Data.sharpnessVacuumScale_spec`（New.JetEstimates.Sharpness.BoundAttained:193）。閉包（New の部分。正規形の存在定理と定義は箱）：702 宣言。そのうち**正規形の側** 15（箱を含む）、**ほかの入力** 687。正規形の側が直接使うほかの入力（入口）135。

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
    a8["sharpnessVacuumScale_spec_of_degreeConditions"]
    a9(["箱：HasNormalForm"])
    a10["性質：HasNormalForm.prefactor_integral"]
    a11["性質：HasNormalForm.rescale"]
    a12["性質：HasNormalForm.substFactor"]
    a13["性質：HasNormalForm.substFactor_spec"]
    a14(["箱：hasNormalForm_atRoot"])
  end
  subgraph OT["ほかの入力（入口のモジュール）"]
    subgraph f0["JetEstimates.Sharpness"]
      o0[/"BoundAttained（5、262）"/]
      o1[/"Cases（13、330）"/]
      o2[/"IndicatorValuations（4、214）"/]
      o3[/"ResolutionForms（10、172）"/]
    end
    subgraph f1["NumberTheory.Fields"]
      o4[/"ChosenPlaces（1、52）"/]
      o5[/"PrimePartners（1、33）"/]
      o6[/"WeilData（1、86）"/]
    end
    subgraph f2["NumberTheory.Size"]
      o7[/"LocalPrimeSums（2、54）"/]
      o8[/"NearPairs（7、87）"/]
    end
    subgraph f3["Setting"]
      o9[/"AdmissibleData（21、71）"/]
      o11[/"FieldTower（11、21）"/]
      o12[/"FieldsAndPlaces（1、23）"/]
      o13[/"Magnitudes（5、93）"/]
    end
    subgraph f4["Setting.CMConstants"]
      o10[/"CMCurve（1、7）"/]
    end
    subgraph f5["ThetaFunction.FormalGroup"]
      o14[/"Couplings（19、76）"/]
      o15[/"Exponent（1、25）"/]
      o16[/"LeastValuation（11、57）"/]
      o17[/"NormalForm（6、12）"/]
      o18[/"Resolution（4、5）"/]
    end
    subgraph f6["ThetaFunction.Vacuum"]
      o19[/"IntegralVacuum（2、157）"/]
      o20[/"ShortVectors（9、276）"/]
    end
  end
  a0 --> a9
  a1 --> a0
  a2 --> a11
  a2 --> a14
  a3 --> a1
  a3 --> a2
  a4 --> a5
  a4 --> a6
  a5 --> a3
  a6 --> a1
  a6 --> a2
  a7 --> a8
  a8 --> a4
  a10 --> a9
  a11 --> a13
  a12 --> a10
  a13 --> a12
  a14 --> a9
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
| `sharpnessVacuumScale_spec_of_degreeConditions` | JetEstimates.Sharpness.BoundAttained:120 | 存在定理を使う | 72 | Sharpness with explicit local degree conditions and the multiplicative conjugate bound. |
| `sharpnessVacuumScale_spec` | JetEstimates.Sharpness.BoundAttained:193 | 評価の頂点 | 29 | Sharpness. |
| `leastValLE_twelve_of_lt` | JetEstimates.Sharpness.Cases:326 | 存在定理を使う | 42 | Let `D` be admissible data for the parameters `P` and `p` a prime above `k = D.k = r + 1 - m` that is inert in `ℚ(√-d)`, `d = P.d`. |
| `leastValLE_six_of_isNearPair` | JetEstimates.Sharpness.Cases:374 | 存在定理を使う | 28 | Let `D` be admissible data for the parameters `P`, `p` a prime with `2 < p ≤ k = D.k` that does not split in `ℚ(√-d)`, `w` a tight frame of length `M = D.M` with multiplicities `c`, and `(τ, e τ)` a near pair for each `τ ∈ Φ₀`: `e τ` lies i |
| `leastValLE_twelve_localPrimeSumTotal_of_le` | JetEstimates.Sharpness.Cases:403 | 存在定理を使う | 70 | Let `D` be admissible data for the parameters `P`, with the CM field `E = D.E` and its places `τ ∈ D.Φ`, and `p ≤ k = D.k` a prime that does not split in `ℚ(√-d)`, `d = P.d`, with `ℂ` read in `ℂ_p` by the homomorphism `ιₚ` of `PadicPlace p` |
| `leastValLE_twelve` | JetEstimates.Sharpness.Cases:474 | 存在定理を使う | 17 | Let `w` be a tight frame of length `M = D.M` with multiplicities `c` such that the form of `w i₀` has unit coefficients, and let `l` satisfy the local sharpness conditions. |
| `hasNormalForm_resolutionForms_atRoot` | JetEstimates.Sharpness.ResolutionForms:200 | 存在定理を使う | 33 | Let `D` be admissible data for the parameters `P` and `p` a prime that is inert in `K = ℚ(√-d)`. |
| `leastValLE_partnerDegree_of_isCouplingFamily` | ThetaFunction.FormalGroup.Couplings:541 | 性質（定義だけ） | 76 | Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, and let `θ`, `y` be the series over `ℂ_[p]` of the normalized theta function `C.θ` and of the function `C.translatedY` of `℘` and `℘'` at `z + t`. |
| `leastValLE_six_of_isCouplingFamily` | ThetaFunction.FormalGroup.Couplings:620 | 性質（定義だけ） | 52 | Couplings. |
| `HasNormalForm` | ThetaFunction.FormalGroup.NormalForm:50 | 箱 | 8 | `F` has the normal form with the given numbers `ϖ` and `λ_{e j} = l e j`: `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral and `c_ϖ = ϖ ^ (p + 1) / p`. |
| `HasNormalForm.prefactor_integral` | ThetaFunction.FormalGroup.NormalForm:185 | 性質（定義だけ） | 5 |  |
| `HasNormalForm.substFactor` | ThetaFunction.FormalGroup.NormalForm:191 | 性質（定義だけ） | 5 | The integral factor after substituting the series `Z`. |
| `HasNormalForm.substFactor_spec` | ThetaFunction.FormalGroup.NormalForm:197 | 性質（定義だけ） | 25 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `HasNormalForm.rescale` | ThetaFunction.FormalGroup.NormalForm:223 | 性質（定義だけ） | 15 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `hasNormalForm_atRoot` | ThetaFunction.FormalGroup.ThetaProducts:436 | 箱 | 44 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be  |

### ほかの入力の入口（モジュール順）

| 入口の宣言 | 場所 | 種類 | 届く New の宣言 | 使う正規形の側の宣言 |
|---|---:|---:|---:|---:|
| `norm_map_sharpnessVacuumScale_le` | JetEstimates.Sharpness.BoundAttained:77 | thm | 192 | sharpnessVacuumScale_spec_of_degreeConditions |
| `norm_natCast_prod_eq_rpow_neg_sum` | JetEstimates.Sharpness.BoundAttained:56 | thm | 1 | sharpnessVacuumScale_spec_of_degreeConditions |
| `sharpnessVacuumConjugateBound` | JetEstimates.Sharpness.BoundAttained:72 | def | 60 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `sharpnessVacuumConjugateBound_le` | JetEstimates.Sharpness.BoundAttained:84 | thm | 133 | sharpnessVacuumScale_spec |
| `sharpnessVacuumScale` | JetEstimates.Sharpness.BoundAttained:65 | def | 181 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `IsDegreeInWeightInterval` | JetEstimates.Sharpness.Cases:56 | inductive | 52 | sharpnessVacuumScale_spec |
| `IsDegreeInWeightInterval.toSharpnessDegreeConditions` | JetEstimates.Sharpness.Cases:75 | thm | 147 | sharpnessVacuumScale_spec |
| `SharpnessDegreeConditions` | JetEstimates.Sharpness.Cases:65 | def | 62 | leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add` | JetEstimates.Sharpness.Cases:167 | thm | 149 | leastValLE_twelve_localPrimeSumTotal_of_le |
| `isCouplingFamily_of_isNearPair` | JetEstimates.Sharpness.Cases:213 | thm | 84 | leastValLE_six_of_isNearPair |
| `le_two_mul_b` | JetEstimates.Sharpness.Cases:83 | thm | 63 | sharpnessVacuumScale_spec_of_degreeConditions |
| `leastValLE_twelve_of_split` | JetEstimates.Sharpness.Cases:308 | thm | 169 | leastValLE_twelve |
| `padicValNat_factorial_sub_min_le` | JetEstimates.Sharpness.Cases:117 | thm | 84 | leastValLE_twelve_of_lt |
| `partnerEquiv` | JetEstimates.Sharpness.Cases:271 | def | 50 | leastValLE_twelve_of_lt |
| `powerDegree_add_partnerDegree_le_of_isNearPair` | JetEstimates.Sharpness.Cases:232 | thm | 118 | leastValLE_twelve_localPrimeSumTotal_of_le |
| `powerDegree_add_partnerDegree_le_of_k_lt` | JetEstimates.Sharpness.Cases:281 | thm | 81 | leastValLE_twelve_of_lt |
| `sum_padicValNat_factorial_le_add` | JetEstimates.Sharpness.Cases:148 | thm | 83 | leastValLE_twelve_localPrimeSumTotal_of_le |
| `chiK_eq_neg_one_of_ne` | JetEstimates.Sharpness.Cases:369 | thm | 1 | leastValLE_twelve |
| `exists_le_norm_coeff_indicatorDatum` | JetEstimates.Sharpness.IndicatorValuations:202 | thm | 214 | sharpnessVacuumScale_spec_of_degreeConditions |
| `indicatorDatum` | JetEstimates.Sharpness.IndicatorValuations:47 | def | 105 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `twelveSpace` | JetEstimates.Sharpness.IndicatorValuations:26 | def | 48 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `twelveTaylor` | JetEstimates.Sharpness.IndicatorValuations:35 | def | 109 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `thetaProd_smul` | JetEstimates.Sharpness.ResolutionForms:40 | thm | 4 | hasNormalForm_resolutionForms_atRoot |
| `divPiMBarVectors` | JetEstimates.Sharpness.ResolutionForms:62 | def | 49 | hasNormalForm_resolutionForms_atRoot |
| `isIntegralAbove_divPiMBarVectors` | JetEstimates.Sharpness.ResolutionForms:127 | thm | 123 | hasNormalForm_resolutionForms_atRoot |
| `isResolution_divPiMBarVectors` | JetEstimates.Sharpness.ResolutionForms:85 | thm | 114 | hasNormalForm_resolutionForms_atRoot |
| `leastValLE_six_zero_of_inert` | JetEstimates.Sharpness.ResolutionForms:180 | thm | 166 | leastValLE_twelve_of_lt |
| `norm_resolutionForms_le_one` | JetEstimates.Sharpness.ResolutionForms:234 | thm | 117 | leastValLE_six_of_isNearPair、leastValLE_twelve_of_lt |
| `norm_taylorScale` | JetEstimates.Sharpness.ResolutionForms:174 | thm | 134 | hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve_of_lt |
| `resolutionForms_eq_smul` | JetEstimates.Sharpness.ResolutionForms:105 | thm | 121 | hasNormalForm_resolutionForms_atRoot |
| `taylorScale` | JetEstimates.Sharpness.ResolutionForms:68 | def | 104 | hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve_of_lt |
| `resolutionForms` | JetEstimates.Sharpness.ResolutionForms:49 | def | 92 | hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec_of_degreeConditions |
| `piM` | NumberTheory.Fields.ChosenPlaces:65 | def | 52 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `partner` | NumberTheory.Fields.PrimePartners:13 | def | 33 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `instWeilDataE` | NumberTheory.Fields.WeilData:311 | def | 86 | hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `localPrimeSum` | NumberTheory.Size.LocalPrimeSums:20 | def | 52 | leastValLE_twelve_of_lt |
| `localPrimeSumTotal` | NumberTheory.Size.LocalPrimeSums:30 | def | 54 | leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `IsNearPair` | NumberTheory.Size.NearPairs:88 | inductive | 52 | leastValLE_six_of_isNearPair、leastValLE_twelve_localPrimeSumTotal_of_le |
| `IsNearPair.exponent_unique` | NumberTheory.Size.NearPairs:133 | thm | 81 | leastValLE_twelve_localPrimeSumTotal_of_le |
| `IsNearPair.inert` | NumberTheory.Size.NearPairs:114 | thm | 65 | leastValLE_six_of_isNearPair |
| `IsNearPair.two_mul_lt` | NumberTheory.Size.NearPairs:94 | thm | 53 | leastValLE_twelve_localPrimeSumTotal_of_le |
| `lossFactorCount` | NumberTheory.Size.NearPairs:205 | def | 51 | leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `lossProduct` | NumberTheory.Size.NearPairs:209 | def | 52 | leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `lossProduct_ne_zero` | NumberTheory.Size.NearPairs:214 | thm | 53 | sharpnessVacuumScale_spec_of_degreeConditions |
| `Data` | Setting.AdmissibleData:78 | inductive | 45 | hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `E` | Setting.AdmissibleData:187 | def | 47 | hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `M` | Setting.AdmissibleData:248 | def | 47 | hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec_of_degreeConditions |
| `a` | Setting.AdmissibleData:221 | def | 48 | sharpnessVacuumScale_spec |
| `b` | Setting.AdmissibleData:184 | def | 47 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `f` | Setting.AdmissibleData:197 | def | 49 | leastValLE_twelve_localPrimeSumTotal_of_le、sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `instIsCMFieldE` | Setting.AdmissibleData:188 | thm | 50 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `instNeZeroNatM` | Setting.AdmissibleData:249 | thm | 50 | sharpnessVacuumScale_spec_of_degreeConditions |
| `instNumberFieldE` | Setting.AdmissibleData:188 | thm | 48 | hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `k` | Setting.AdmissibleData:206 | def | 48 | leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `logB` | Setting.AdmissibleData:96 | def | 46 | leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、sharpnessVacuumScale_spec |
| `logX` | Setting.AdmissibleData:92 | def | 46 | leastValLE_twelve |
| `logX₁` | Setting.AdmissibleData:94 | def | 46 | leastValLE_twelve |
| `m` | Setting.AdmissibleData:115 | def | 46 | sharpnessVacuumScale_spec |
| `q₁` | Setting.AdmissibleData:193 | def | 47 | sharpnessVacuumScale_spec_of_degreeConditions |
| `towerExp` | Setting.AdmissibleData:119 | def | 46 | hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `weight` | Setting.AdmissibleData:143 | def | 47 | leastValLE_twelve_of_lt、sharpnessVacuumScale_spec |
| `x` | Setting.AdmissibleData:178 | def | 47 | sharpnessVacuumScale_spec |
| `x₁` | Setting.AdmissibleData:181 | def | 47 | sharpnessVacuumScale_spec |
| `Φ` | Setting.AdmissibleData:190 | def | 48 | leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `constantBound` | Setting.AdmissibleData:50 | def | 12 | leastValLE_twelve |
| `cmCurve` | Setting.CMConstants.CMCurve:21 | def | 7 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec_of_degreeConditions |
| `Parameters` | Setting.FieldTower:26 | inductive | 1 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `E` | Setting.FieldTower:161 | def | 7 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `d` | Setting.FieldTower:36 | def | 2 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec_of_degreeConditions |
| `instFieldE` | Setting.FieldTower:164 | def | 8 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `instNumberFieldE` | Setting.FieldTower:164 | thm | 9 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、sharpnessVacuumScale_spec_of_degreeConditions |
| `instPrimeSevenModEight` | Setting.FieldTower:50 | thm | 6 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `q₀` | Setting.FieldTower:34 | def | 2 | leastValLE_twelve |
| `q₁` | Setting.FieldTower:77 | def | 4 | sharpnessVacuumScale_spec_of_degreeConditions |
| `thirteen_le_of_chiK_ne_one` | Setting.FieldTower:129 | thm | 15 | leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `Φ` | Setting.FieldTower:166 | def | 9 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec_of_degreeConditions |
| `l₀` | Setting.FieldTower:57 | def | 1 | leastValLE_twelve_localPrimeSumTotal_of_le、sharpnessVacuumScale_spec |
| `instCMTypeE` | Setting.FieldsAndPlaces:105 | def | 23 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `hasLogBound_natCast` | Setting.Magnitudes:228 | thm | 52 | leastValLE_twelve |
| `instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg` | Setting.Magnitudes:513 | thm | 91 | leastValLE_twelve |
| `le_constantBound` | Setting.Magnitudes:59 | thm | 16 | leastValLE_twelve |
| `nat_le_of_hasLogBound` | Setting.Magnitudes:434 | thm | 54 | leastValLE_twelve |
| `scale_inequalities` | Setting.Magnitudes:80 | thm | 54 | leastValLE_twelve |
| `integralScaledThetaProd` | ThetaFunction.FormalGroup.Couplings:516 | def | 4 | leastValLE_partnerDegree_of_isCouplingFamily |
| `integralScaledThetaProd_spec` | ThetaFunction.FormalGroup.Couplings:525 | thm | 7 | leastValLE_partnerDegree_of_isCouplingFamily |
| `isUnit_of_rescale_thetaProd_eq` | ThetaFunction.FormalGroup.Couplings:488 | thm | 3 | leastValLE_partnerDegree_of_isCouplingFamily |
| `norm_pow_div_of_inert` | ThetaFunction.FormalGroup.Couplings:462 | thm | 2 | leastValLE_partnerDegree_of_isCouplingFamily |
| `one_lt_norm_pow_div_of_inert` | ThetaFunction.FormalGroup.Couplings:476 | thm | 3 | leastValLE_partnerDegree_of_isCouplingFamily |
| `rescale_scaledThetaProd_mem_range` | ThetaFunction.FormalGroup.Couplings:502 | thm | 12 | leastValLE_partnerDegree_of_isCouplingFamily |
| `varpiValuation_mul_add_one_of_inert` | ThetaFunction.FormalGroup.Couplings:453 | thm | 1 | leastValLE_six_of_isCouplingFamily |
| `IsCouplingFamily` | ThetaFunction.FormalGroup.Couplings:53 | inductive | 1 | leastValLE_partnerDegree_of_isCouplingFamily、leastValLE_six_of_isCouplingFamily、leastValLE_twelve_of_lt |
| `IsCouplingFamily.norm_coeff_pairExponent` | ThetaFunction.FormalGroup.Couplings:382 | thm | 49 | leastValLE_partnerDegree_of_isCouplingFamily |
| `IsCouplingFamily.odd` | ThetaFunction.FormalGroup.Couplings:58 | thm | 2 | leastValLE_six_of_isCouplingFamily |
| `coeff_prod_copySubst_rescale` | ThetaFunction.FormalGroup.Couplings:330 | thm | 5 | leastValLE_partnerDegree_of_isCouplingFamily |
| `couplingSubst` | ThetaFunction.FormalGroup.Couplings:298 | def | 1 | leastValLE_partnerDegree_of_isCouplingFamily |
| `degree_partnerDegree` | ThetaFunction.FormalGroup.Couplings:89 | thm | 2 | leastValLE_six_of_isCouplingFamily |
| `degree_powerDegree` | ThetaFunction.FormalGroup.Couplings:85 | thm | 2 | leastValLE_six_of_isCouplingFamily |
| `mapDomain_fst_pairExponent` | ThetaFunction.FormalGroup.Couplings:197 | thm | 2 | leastValLE_partnerDegree_of_isCouplingFamily |
| `norm_couplingSubst_le_one` | ThetaFunction.FormalGroup.Couplings:304 | thm | 2 | leastValLE_partnerDegree_of_isCouplingFamily |
| `pairExponent` | ThetaFunction.FormalGroup.Couplings:193 | def | 1 | leastValLE_partnerDegree_of_isCouplingFamily |
| `partnerDegree` | ThetaFunction.FormalGroup.Couplings:68 | def | 1 | leastValLE_partnerDegree_of_isCouplingFamily、leastValLE_six_of_isCouplingFamily、leastValLE_six_of_isNearPair、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `powerDegree` | ThetaFunction.FormalGroup.Couplings:64 | def | 1 | leastValLE_partnerDegree_of_isCouplingFamily、leastValLE_six_of_isCouplingFamily、leastValLE_six_of_isNearPair、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `exponentCouplingCoefficient` | ThetaFunction.FormalGroup.Exponent:838 | def | 25 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_six_of_isNearPair、leastValLE_twelve_of_lt |
| `LeastValLE` | ThetaFunction.FormalGroup.LeastValuation:336 | def | 2 | leastValLE_partnerDegree_of_isCouplingFamily、leastValLE_six_of_isCouplingFamily、leastValLE_six_of_isNearPair、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt、sharpnessVacuumScale_spec_of_degreeConditions |
| `LeastValLE.add` | ThetaFunction.FormalGroup.LeastValuation:379 | thm | 3 | leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `LeastValLE.mono` | ThetaFunction.FormalGroup.LeastValuation:363 | thm | 3 | leastValLE_six_of_isCouplingFamily、leastValLE_twelve、leastValLE_twelve_localPrimeSumTotal_of_le、leastValLE_twelve_of_lt |
| `leastValLE_of_copySubst` | ThetaFunction.FormalGroup.LeastValuation:393 | thm | 9 | leastValLE_partnerDegree_of_isCouplingFamily |
| `leastValLE_of_unit_coefficients` | ThetaFunction.FormalGroup.LeastValuation:591 | thm | 54 | leastValLE_twelve_localPrimeSumTotal_of_le |
| `leastValLE_zero` | ThetaFunction.FormalGroup.LeastValuation:372 | thm | 4 | leastValLE_six_of_isNearPair |
| `scaledThetaProd` | ThetaFunction.FormalGroup.LeastValuation:510 | def | 2 | leastValLE_partnerDegree_of_isCouplingFamily |
| `copySubst` | ThetaFunction.FormalGroup.LeastValuation:108 | def | 1 | leastValLE_partnerDegree_of_isCouplingFamily |
| `padicInt_neg_one_sum_four_squares` | ThetaFunction.FormalGroup.LeastValuation:251 | thm | 1 | leastValLE_partnerDegree_of_isCouplingFamily |
| `sixSquareScales` | ThetaFunction.FormalGroup.LeastValuation:314 | def | 1 | leastValLE_partnerDegree_of_isCouplingFamily |
| `sum_sq_sixSquareScales` | ThetaFunction.FormalGroup.LeastValuation:322 | thm | 2 | leastValLE_partnerDegree_of_isCouplingFamily |
| `HasNormalForm.prefactor_eq` | ThetaFunction.FormalGroup.NormalForm:174 | thm | 7 | HasNormalForm.prefactor_integral、HasNormalForm.substFactor_spec |
| `constantCoeff_couplingSum` | ThetaFunction.FormalGroup.NormalForm:98 | thm | 5 | HasNormalForm.substFactor_spec、leastValLE_partnerDegree_of_isCouplingFamily |
| `couplingSum` | ThetaFunction.FormalGroup.NormalForm:44 | def | 2 | HasNormalForm、HasNormalForm.prefactor_integral、HasNormalForm.rescale、HasNormalForm.substFactor_spec、hasNormalForm_atRoot、leastValLE_partnerDegree_of_isCouplingFamily |
| `normalPrefactor` | ThetaFunction.FormalGroup.NormalForm:169 | def | 3 | HasNormalForm.prefactor_integral、HasNormalForm.substFactor、HasNormalForm.substFactor_spec |
| `rescale_couplingSum` | ThetaFunction.FormalGroup.NormalForm:117 | thm | 8 | HasNormalForm.rescale |
| `subst_expSubst` | ThetaFunction.FormalGroup.NormalForm:62 | thm | 1 | HasNormalForm.substFactor_spec |
| `thetaProd` | ThetaFunction.FormalGroup.Resolution:165 | def | 1 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot、leastValLE_partnerDegree_of_isCouplingFamily、leastValLE_six_of_isCouplingFamily、leastValLE_six_of_isNearPair、leastValLE_twelve_of_lt |
| `IsIntegralAbove` | ThetaFunction.FormalGroup.Resolution:68 | def | 1 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot |
| `IsResolution` | ThetaFunction.FormalGroup.Resolution:59 | def | 2 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot |
| `daggerForms` | ThetaFunction.FormalGroup.Resolution:143 | def | 2 | hasNormalForm_atRoot、hasNormalForm_resolutionForms_atRoot |
| `intVacuum` | ThetaFunction.Vacuum.IntegralVacuum:419 | def | 157 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `vacuumScale` | ThetaFunction.Vacuum.IntegralVacuum:404 | def | 156 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `levelFrameCopies` | ThetaFunction.Vacuum.ShortVectors:886 | def | 76 | sharpnessVacuumScale_spec_of_degreeConditions |
| `levelFrameIndex` | ThetaFunction.Vacuum.ShortVectors:879 | def | 51 | sharpnessVacuumScale_spec_of_degreeConditions |
| `levelFrameVector` | ThetaFunction.Vacuum.ShortVectors:882 | def | 64 | sharpnessVacuumScale_spec_of_degreeConditions |
| `levelFrame_spec` | ThetaFunction.Vacuum.ShortVectors:894 | thm | 276 | sharpnessVacuumScale_spec_of_degreeConditions |
| `levelUnitIndex` | ThetaFunction.Vacuum.ShortVectors:890 | def | 57 | sharpnessVacuumScale_spec_of_degreeConditions |
| `HasUnitLinearForm` | ThetaFunction.Vacuum.ShortVectors:611 | def | 91 | sharpnessVacuumScale_spec_of_degreeConditions |
| `orbitFrameIndex` | ThetaFunction.Vacuum.ShortVectors:491 | def | 10 | sharpnessVacuumScale_spec_of_degreeConditions |
| `orbitFramePair` | ThetaFunction.Vacuum.ShortVectors:501 | def | 22 | sharpnessVacuumScale_spec_of_degreeConditions |
| `pairedOrbitIndex` | ThetaFunction.Vacuum.ShortVectors:506 | def | 23 | sharpnessVacuumScale_spec_of_degreeConditions |

