## grh-snapshot：正規形から ④ 付値 ≤ s_fin（鋭さ）

評価の頂点 `New.Data.sharpnessVacuumScale_spec`（New.JetEstimates.Sharpness.AdmissibleData:335）。閉包（New の部分。正規形の存在定理と定義は箱）：721 宣言。そのうち**正規形の側** 16（箱を含む）、**ほかの入力** 705。正規形の側が直接使うほかの入力（入口）138。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph NF["正規形の側"]
    a0["性質：leastValLE_partnerDegree_of_isCouplingFamily"]
    a1["性質：leastValLE_six_of_isCouplingFamily"]
    a2[["sharpnessVacuumScale_spec"]]
    a3["sharpnessVacuumScale_spec_of_degreeConditions"]
    a4(["箱：HasNormalForm"])
    a5["性質：HasNormalForm.prefactor_integral"]
    a6["性質：HasNormalForm.rescale"]
    a7["性質：HasNormalForm.seriesToCp_substFactor"]
    a8["性質：HasNormalForm.substFactor"]
    a9["性質：HasNormalForm.substFactor_spec"]
    a10["IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot"]
    a11(["箱：hasNormalForm_atRoot"])
    a12["leastValLE_twelve_of_couplings"]
    a13["sharpnessVacuumScale_spec_of_tightFrame"]
    a14["_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees"]
    a15["_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings"]
  end
  subgraph OT["ほかの入力（入口のモジュール）"]
    subgraph f0["JetEstimates.Sharpness"]
      o0[/"AdmissibleData（12、375）"/]
      o1[/"BoundAttained（1、1）"/]
      o2[/"GeneralCases（10、172）"/]
      o3[/"IndicatorValuations（4、193）"/]
      o4[/"LevelFrame（5、276）"/]
      o5[/"ResolutionForms（10、147）"/]
    end
    subgraph f1["NumberTheory.Field"]
      o6[/"CyclotomicFrames（3、23）"/]
      o7[/"PrimePartners（1、33）"/]
      o8[/"PrimeScaleNorm（1、1）"/]
      o9[/"WeilData（1、86）"/]
    end
    subgraph f2["NumberTheory.Levels.LevelM"]
      o10[/"ChosenPlaces（1、52）"/]
    end
    subgraph f3["NumberTheory.PrimeSums"]
      o11[/"LocalPrimeSums（1、54）"/]
      o12[/"NearPairs（2、52）"/]
      o13[/"PartnerWeightSums（3、4）"/]
    end
    subgraph f4["Setting"]
      o14[/"Data（19、71）"/]
    end
    subgraph f5["Setting.Parameters"]
      o15[/"FieldTower（14、22）"/]
      o16[/"FieldsAndPlaces（3、34）"/]
    end
    subgraph f6["ThetaFunction"]
      o23[/"IntegralVacuum（1、167）"/]
      o24[/"LeastValuation（1、54）"/]
    end
    subgraph f7["ThetaFunction.CMConstants"]
      o17[/"CMCurve（1、7）"/]
      o18[/"VacuumCMConstants（1、11）"/]
    end
    subgraph f8["ThetaFunction.CurveTheta"]
      o19[/"Exponent（1、27）"/]
    end
    subgraph f9["ThetaFunction.General"]
      o20[/"Copies（4、4）"/]
      o21[/"CouplingNormalForm（6、12）"/]
      o22[/"DaggerForms（1、2）"/]
    end
    subgraph f10["ThetaFunction.LeastValuation"]
      o25[/"CoefficientBounds（6、14）"/]
      o26[/"Couplings（18、76）"/]
    end
    subgraph f11["ThetaFunction.SpaceTheta"]
      o27[/"VacuumData（2、158）"/]
    end
    subgraph f12["ThetaFunction.ThetaProducts"]
      o28[/"Resolution（4、7）"/]
    end
    subgraph f13["ThetaFunction.TightFrames"]
      o29[/"UnitLinearForm（1、91）"/]
    end
  end
  a0 --> a4
  a1 --> a0
  a2 --> a3
  a3 --> a13
  a5 --> a4
  a6 --> a9
  a7 --> a8
  a8 --> a5
  a9 --> a7
  a10 --> a6
  a10 --> a11
  a11 --> a4
  a12 --> a14
  a12 --> a15
  a13 --> a12
  a14 --> a1
  a14 --> a10
  a15 --> a1
  a15 --> a10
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
  NF -.-> o25
  NF -.-> o26
  NF -.-> o27
  NF -.-> o28
  NF -.-> o29
```

実線：正規形の側の中の依存（推移的な辺は省いた）。点線：正規形の側の宣言のどれかが、そのモジュールの入口を直接使う（どの宣言がどれを使うかは下の表）。二重枠が評価の頂点、丸が箱（正規形の存在定理と定義）、「性質：」は正規形の存在定理には届かず定義にだけ届く宣言（正規形を仮定にとる補題）。台形の括弧は（入口の数、入口から届く New の宣言の数。正規形の側は除く）。

### 正規形の側の宣言

| 宣言 | 場所 | 役割 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `sharpnessVacuumScale_spec_of_degreeConditions` | JetEstimates.Sharpness.AdmissibleData:300 | 存在定理を使う | 34 | Sharpness with explicit local degree conditions and the multiplicative conjugate bound. |
| `sharpnessVacuumScale_spec` | JetEstimates.Sharpness.AdmissibleData:335 | 評価の頂点 | 29 | Sharpness. |
| `sharpnessVacuumScale_spec_of_tightFrame` | JetEstimates.Sharpness.BoundAttained:37 | 存在定理を使う | 68 | A tight frame and the local coupling conditions attain the predicted valuation in a residue indicator, with a nonzero normalization whose conjugates are controlled by the vacuum bound. |
| `_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees` | JetEstimates.Sharpness.GeneralCases:132 | 存在定理を使う | 35 |  |
| `_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings` | JetEstimates.Sharpness.GeneralCases:168 | 存在定理を使う | 55 |  |
| `leastValLE_twelve_of_couplings` | JetEstimates.Sharpness.GeneralCases:224 | 存在定理を使う | 20 | The three splitting cases give the local least valuation for the twelve-copy construction. |
| `IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot` | JetEstimates.Sharpness.ResolutionForms:166 | 存在定理を使う | 26 | At an inert prime the theta product of the frame has the coupling normal form, with unit coefficients at each odd exponent. |
| `HasNormalForm` | ThetaFunction.General.CouplingNormalForm:69 | 箱 | 8 | `F` has the normal form with the given numbers `ϖ` and `λ_{e j} = l e j`: `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral and `c_ϖ = ϖ ^ (p + 1) / p`. |
| `HasNormalForm.prefactor_integral` | ThetaFunction.General.CouplingNormalForm:207 | 性質（定義だけ） | 7 | In the normal form every coefficient of `F(ϖ z) * exp (-c_ϖ Ξ)` lies in the valuation ring. |
| `HasNormalForm.substFactor` | ThetaFunction.General.CouplingNormalForm:215 | 性質（定義だけ） | 5 | The integral factor after substituting the series `Z`. |
| `HasNormalForm.seriesToCp_substFactor` | ThetaFunction.General.CouplingNormalForm:221 | 性質（定義だけ） | 11 | Mapping the integral substituted factor into `ℂ_[p]` gives the substitution in the explicit prefactor `F(ϖ z) * exp (-c_ϖ Ξ)`. |
| `HasNormalForm.substFactor_spec` | ThetaFunction.General.CouplingNormalForm:233 | 性質（定義だけ） | 20 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `HasNormalForm.rescale` | ThetaFunction.General.CouplingNormalForm:254 | 性質（定義だけ） | 15 | Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral. |
| `leastValLE_six_of_isCouplingFamily` | ThetaFunction.LeastValuation:23 | 性質（定義だけ） | 52 | Couplings. |
| `leastValLE_partnerDegree_of_isCouplingFamily` | ThetaFunction.LeastValuation.Couplings:533 | 性質（定義だけ） | 76 | Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, and let `θ`, `y` be the series over `ℂ_[p]` of the normalized theta function `C.θ` and of the function `C.translatedY` of `℘` and `℘'` at `z + t`. |
| `hasNormalForm_atRoot` | ThetaFunction.ThetaProducts.NormalForm:358 | 箱 | 44 | Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite place `τ` of `E` let its partner `τ' = -p ^ e τ` be  |

### ほかの入力の入口（モジュール順）

| 入口の宣言 | 場所 | 種類 | 届く New の宣言 | 使う正規形の側の宣言 |
|---|---:|---:|---:|---:|
| `IsDegreeInWeightInterval` | JetEstimates.Sharpness.AdmissibleData:20 | inductive | 52 | sharpnessVacuumScale_spec |
| `IsDegreeInWeightInterval.toSharpnessDegreeConditions` | JetEstimates.Sharpness.AdmissibleData:39 | thm | 147 | sharpnessVacuumScale_spec |
| `SharpnessDegreeConditions` | JetEstimates.Sharpness.AdmissibleData:29 | def | 62 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `SharpnessDegreeConditions.hasSharpnessCouplings` | JetEstimates.Sharpness.AdmissibleData:191 | thm | 194 | sharpnessVacuumScale_spec_of_degreeConditions |
| `indicatorDatum` | JetEstimates.Sharpness.AdmissibleData:242 | def | 105 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `isSharpnessLevel` | JetEstimates.Sharpness.AdmissibleData:215 | thm | 61 | sharpnessVacuumScale_spec_of_degreeConditions |
| `le_two_mul_b` | JetEstimates.Sharpness.AdmissibleData:47 | thm | 63 | sharpnessVacuumScale_spec_of_degreeConditions |
| `sharpnessVacuumConjugateBound` | JetEstimates.Sharpness.AdmissibleData:259 | def | 60 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `sharpnessVacuumConjugateBound_le` | JetEstimates.Sharpness.AdmissibleData:264 | thm | 133 | sharpnessVacuumScale_spec |
| `sharpnessVacuumScale` | JetEstimates.Sharpness.AdmissibleData:252 | def | 182 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `twelveSpace` | JetEstimates.Sharpness.AdmissibleData:221 | def | 48 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `twelveTaylor` | JetEstimates.Sharpness.AdmissibleData:230 | def | 109 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `norm_natCast_prod_eq_rpow_neg_sum` | JetEstimates.Sharpness.BoundAttained:27 | thm | 1 | sharpnessVacuumScale_spec_of_tightFrame |
| `FitsLargeInertDegrees` | JetEstimates.Sharpness.GeneralCases:27 | def | 1 | _private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、leastValLE_twelve_of_couplings |
| `FitsSmallPrimeCouplings` | JetEstimates.Sharpness.GeneralCases:32 | def | 6 | _private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、leastValLE_twelve_of_couplings |
| `HasSharpnessCouplings` | JetEstimates.Sharpness.GeneralCases:56 | def | 41 | leastValLE_twelve_of_couplings、sharpnessVacuumScale_spec_of_tightFrame |
| `HasUnitResolutionForm` | JetEstimates.Sharpness.GeneralCases:51 | def | 93 | _private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、leastValLE_twelve_of_couplings、sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `lossProductAt` | JetEstimates.Sharpness.GeneralCases:22 | def | 1 | _private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、leastValLE_twelve_of_couplings、sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `lossProductAt_ne_zero` | JetEstimates.Sharpness.GeneralCases:25 | thm | 2 | sharpnessVacuumScale_spec_of_tightFrame |
| `partnerPerm` | JetEstimates.Sharpness.GeneralCases:14 | def | 33 | _private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、leastValLE_twelve_of_couplings、sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_split` | JetEstimates.Sharpness.GeneralCases:101 | thm | 150 | leastValLE_twelve_of_couplings |
| `_private.New.JetEstimates.Sharpness.GeneralCases.0.New.padicValNat_factorial_sub_min_le` | JetEstimates.Sharpness.GeneralCases:68 | thm | 44 | _private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees |
| `_private.New.JetEstimates.Sharpness.GeneralCases.0.New.powerDegree_add_partnerDegree_le_of_largeInertDegrees` | JetEstimates.Sharpness.GeneralCases:113 | thm | 40 | _private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees |
| `V₁₂` | JetEstimates.Sharpness.IndicatorValuations:25 | def | 24 | sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `exists_le_norm_coeff_indicatorDatum` | JetEstimates.Sharpness.IndicatorValuations:171 | thm | 193 | sharpnessVacuumScale_spec_of_tightFrame |
| `indicatorDatumAt` | JetEstimates.Sharpness.IndicatorValuations:34 | def | 88 | sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `twelveTaylorAt` | JetEstimates.Sharpness.IndicatorValuations:29 | def | 95 | sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `levelFrameCopies` | JetEstimates.Sharpness.LevelFrame:113 | def | 76 | sharpnessVacuumScale_spec_of_degreeConditions |
| `levelFrameIndex` | JetEstimates.Sharpness.LevelFrame:106 | def | 51 | sharpnessVacuumScale_spec_of_degreeConditions |
| `levelFrameVector` | JetEstimates.Sharpness.LevelFrame:109 | def | 64 | sharpnessVacuumScale_spec_of_degreeConditions |
| `levelFrame_spec` | JetEstimates.Sharpness.LevelFrame:121 | thm | 276 | sharpnessVacuumScale_spec_of_degreeConditions |
| `levelUnitIndex` | JetEstimates.Sharpness.LevelFrame:117 | def | 57 | sharpnessVacuumScale_spec_of_degreeConditions |
| `IsSharpnessLevel` | JetEstimates.Sharpness.ResolutionForms:41 | def | 10 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、leastValLE_twelve_of_couplings、sharpnessVacuumScale_spec_of_tightFrame |
| `IsSharpnessLevel.isIntegralAbove_divPiMBarVectors` | JetEstimates.Sharpness.ResolutionForms:101 | thm | 95 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot |
| `IsSharpnessLevel.isResolution_divPiMBarVectors` | JetEstimates.Sharpness.ResolutionForms:74 | thm | 93 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot |
| `IsSharpnessLevel.leastValLE_six_zero_of_inert` | JetEstimates.Sharpness.ResolutionForms:148 | thm | 140 | _private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees |
| `IsSharpnessLevel.norm_taylorScale` | JetEstimates.Sharpness.ResolutionForms:142 | thm | 113 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings |
| `IsSharpnessLevel.resolutionForms_eq_smul` | JetEstimates.Sharpness.ResolutionForms:89 | thm | 101 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot |
| `resolutionForms` | JetEstimates.Sharpness.ResolutionForms:30 | def | 92 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、leastValLE_twelve_of_couplings、sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `divPiMBarVectors` | JetEstimates.Sharpness.ResolutionForms:48 | def | 10 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot |
| `norm_resolutionForms_le_one_of_tightFrame` | JetEstimates.Sharpness.ResolutionForms:195 | thm | 104 | _private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings |
| `taylorScaleAt` | JetEstimates.Sharpness.ResolutionForms:52 | def | 91 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings |
| `orbitFrameIndex` | NumberTheory.Field.CyclotomicFrames:553 | def | 10 | sharpnessVacuumScale_spec_of_degreeConditions |
| `orbitFramePair` | NumberTheory.Field.CyclotomicFrames:563 | def | 22 | sharpnessVacuumScale_spec_of_degreeConditions |
| `pairedOrbitIndex` | NumberTheory.Field.CyclotomicFrames:568 | def | 23 | sharpnessVacuumScale_spec_of_degreeConditions |
| `partner` | NumberTheory.Field.PrimePartners:13 | def | 33 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、hasNormalForm_atRoot |
| `varpiValuation_mul_add_one_of_inert` | NumberTheory.Field.PrimeScaleNorm:25 | thm | 1 | leastValLE_six_of_isCouplingFamily |
| `instWeilDataE` | NumberTheory.Field.WeilData:309 | def | 86 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、leastValLE_twelve_of_couplings、sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `piM` | NumberTheory.Levels.LevelM.ChosenPlaces:66 | def | 52 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `localPrimeSumTotal` | NumberTheory.PrimeSums.LocalPrimeSums:30 | def | 54 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `lossFactorCount` | NumberTheory.PrimeSums.NearPairs:206 | def | 51 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `lossProduct` | NumberTheory.PrimeSums.NearPairs:210 | def | 52 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `gammaPrime_mul_weight_sub_weightPrimeSum` | NumberTheory.PrimeSums.PartnerWeightSums:36 | thm | 4 | _private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings |
| `partnerMinAt` | NumberTheory.PrimeSums.PartnerWeightSums:20 | def | 1 | _private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings |
| `weightPrimeSum` | NumberTheory.PrimeSums.PartnerWeightSums:15 | def | 1 | _private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、leastValLE_twelve_of_couplings、sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `Data` | Setting.Data:78 | inductive | 45 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `E` | Setting.Data:187 | def | 47 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `M` | Setting.Data:248 | def | 47 | sharpnessVacuumScale_spec_of_degreeConditions |
| `a` | Setting.Data:221 | def | 48 | sharpnessVacuumScale_spec |
| `b` | Setting.Data:184 | def | 47 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `f` | Setting.Data:197 | def | 49 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `instIsCMFieldE` | Setting.Data:188 | thm | 50 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `instNumberFieldE` | Setting.Data:188 | thm | 48 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `k` | Setting.Data:206 | def | 48 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `logB` | Setting.Data:96 | def | 46 | sharpnessVacuumScale_spec |
| `m` | Setting.Data:115 | def | 46 | sharpnessVacuumScale_spec |
| `piMBar` | Setting.Data:157 | def | 46 | sharpnessVacuumScale_spec_of_degreeConditions |
| `placeOfInt` | Setting.Data:227 | def | 50 | sharpnessVacuumScale_spec_of_degreeConditions |
| `q₁` | Setting.Data:193 | def | 47 | sharpnessVacuumScale_spec_of_degreeConditions |
| `towerExp` | Setting.Data:119 | def | 46 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `weight` | Setting.Data:143 | def | 47 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `x` | Setting.Data:178 | def | 47 | sharpnessVacuumScale_spec |
| `x₁` | Setting.Data:181 | def | 47 | sharpnessVacuumScale_spec |
| `Φ` | Setting.Data:190 | def | 48 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions |
| `Parameters` | Setting.Parameters.FieldTower:26 | inductive | 1 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、hasNormalForm_atRoot、leastValLE_twelve_of_couplings、sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `E` | Setting.Parameters.FieldTower:163 | def | 7 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、hasNormalForm_atRoot、leastValLE_twelve_of_couplings、sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `K` | Setting.Parameters.FieldTower:140 | def | 3 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、leastValLE_twelve_of_couplings、sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `d` | Setting.Parameters.FieldTower:36 | def | 2 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、hasNormalForm_atRoot、leastValLE_twelve_of_couplings、sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `five_le_of_chiK_ne_one` | Setting.Parameters.FieldTower:129 | thm | 15 | _private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings |
| `instAlgebraSubtypeComplexMemIntermediateFieldRatKE` | Setting.Parameters.FieldTower:166 | def | 9 | sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `instFieldE` | Setting.Parameters.FieldTower:166 | def | 8 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、hasNormalForm_atRoot、leastValLE_twelve_of_couplings、sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `instNumberFieldE` | Setting.Parameters.FieldTower:166 | thm | 9 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、hasNormalForm_atRoot、leastValLE_twelve_of_couplings、sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `instPrimeSevenModEight` | Setting.Parameters.FieldTower:50 | thm | 6 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、hasNormalForm_atRoot、leastValLE_twelve_of_couplings、sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `q₀` | Setting.Parameters.FieldTower:34 | def | 2 | sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `q₁` | Setting.Parameters.FieldTower:77 | def | 4 | sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `Φ` | Setting.Parameters.FieldTower:168 | def | 9 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、hasNormalForm_atRoot、leastValLE_twelve_of_couplings、sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `l₀` | Setting.Parameters.FieldTower:57 | def | 1 | sharpnessVacuumScale_spec |
| `towerDeg` | Setting.Parameters.FieldTower:70 | def | 1 | sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `instCMTypeE` | Setting.Parameters.FieldsAndPlaces:105 | def | 23 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、hasNormalForm_atRoot、leastValLE_twelve_of_couplings、sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `instCommGroupΦ` | Setting.Parameters.FieldsAndPlaces:69 | def | 20 | sharpnessVacuumScale_spec_of_degreeConditions |
| `placeOfInt` | Setting.Parameters.FieldsAndPlaces:92 | def | 32 | sharpnessVacuumScale_spec_of_degreeConditions |
| `cmCurve` | ThetaFunction.CMConstants.CMCurve:21 | def | 7 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、hasNormalForm_atRoot、leastValLE_twelve_of_couplings、sharpnessVacuumScale_spec_of_tightFrame |
| `vacuumBoundConst` | ThetaFunction.CMConstants.VacuumCMConstants:25 | def | 11 | sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `exponentCouplingCoefficient` | ThetaFunction.CurveTheta.Exponent:802 | def | 27 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、hasNormalForm_atRoot |
| `copySubst` | ThetaFunction.General.Copies:65 | def | 1 | leastValLE_partnerDegree_of_isCouplingFamily |
| `padicInt_neg_one_sum_four_squares` | ThetaFunction.General.Copies:198 | thm | 1 | leastValLE_partnerDegree_of_isCouplingFamily |
| `sixSquareScales` | ThetaFunction.General.Copies:261 | def | 1 | leastValLE_partnerDegree_of_isCouplingFamily |
| `sum_sq_sixSquareScales` | ThetaFunction.General.Copies:269 | thm | 2 | leastValLE_partnerDegree_of_isCouplingFamily |
| `HasNormalForm.prefactor_eq` | ThetaFunction.General.CouplingNormalForm:194 | thm | 7 | HasNormalForm.prefactor_integral、HasNormalForm.substFactor_spec |
| `constantCoeff_couplingSum` | ThetaFunction.General.CouplingNormalForm:117 | thm | 5 | HasNormalForm.substFactor_spec、leastValLE_partnerDegree_of_isCouplingFamily |
| `couplingSum` | ThetaFunction.General.CouplingNormalForm:63 | def | 2 | HasNormalForm、HasNormalForm.prefactor_integral、HasNormalForm.rescale、HasNormalForm.substFactor_spec、hasNormalForm_atRoot、leastValLE_partnerDegree_of_isCouplingFamily |
| `normalPrefactor` | ThetaFunction.General.CouplingNormalForm:188 | def | 3 | HasNormalForm.prefactor_integral、HasNormalForm.seriesToCp_substFactor、HasNormalForm.substFactor、HasNormalForm.substFactor_spec |
| `rescale_couplingSum` | ThetaFunction.General.CouplingNormalForm:136 | thm | 8 | HasNormalForm.rescale |
| `subst_expSubst` | ThetaFunction.General.CouplingNormalForm:81 | thm | 1 | HasNormalForm.substFactor_spec |
| `daggerForms` | ThetaFunction.General.DaggerForms:27 | def | 2 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot、hasNormalForm_atRoot |
| `norm_ringEquiv_intVacuum_le` | ThetaFunction.IntegralVacuum:19 | thm | 167 | sharpnessVacuumScale_spec_of_tightFrame |
| `leastValLE_of_unit_coefficients` | ThetaFunction.LeastValuation:84 | thm | 54 | _private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings |
| `LeastValLE` | ThetaFunction.LeastValuation.CoefficientBounds:65 | def | 2 | _private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、leastValLE_partnerDegree_of_isCouplingFamily、leastValLE_six_of_isCouplingFamily、leastValLE_twelve_of_couplings、sharpnessVacuumScale_spec_of_tightFrame |
| `LeastValLE.add` | ThetaFunction.LeastValuation.CoefficientBounds:108 | thm | 3 | _private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings |
| `LeastValLE.mono` | ThetaFunction.LeastValuation.CoefficientBounds:92 | thm | 3 | _private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、leastValLE_six_of_isCouplingFamily、leastValLE_twelve_of_couplings |
| `leastValLE_of_copySubst` | ThetaFunction.LeastValuation.CoefficientBounds:122 | thm | 9 | leastValLE_partnerDegree_of_isCouplingFamily |
| `leastValLE_zero` | ThetaFunction.LeastValuation.CoefficientBounds:101 | thm | 4 | _private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings |
| `scaledThetaProd` | ThetaFunction.LeastValuation.CoefficientBounds:239 | def | 2 | leastValLE_partnerDegree_of_isCouplingFamily |
| `integralScaledThetaProd` | ThetaFunction.LeastValuation.Couplings:508 | def | 4 | leastValLE_partnerDegree_of_isCouplingFamily |
| `integralScaledThetaProd_spec` | ThetaFunction.LeastValuation.Couplings:517 | thm | 7 | leastValLE_partnerDegree_of_isCouplingFamily |
| `isUnit_of_rescale_thetaProd_eq` | ThetaFunction.LeastValuation.Couplings:480 | thm | 3 | leastValLE_partnerDegree_of_isCouplingFamily |
| `norm_pow_div_of_inert` | ThetaFunction.LeastValuation.Couplings:454 | thm | 2 | leastValLE_partnerDegree_of_isCouplingFamily |
| `one_lt_norm_pow_div_of_inert` | ThetaFunction.LeastValuation.Couplings:468 | thm | 3 | leastValLE_partnerDegree_of_isCouplingFamily |
| `rescale_scaledThetaProd_mem_range` | ThetaFunction.LeastValuation.Couplings:494 | thm | 12 | leastValLE_partnerDegree_of_isCouplingFamily |
| `IsCouplingFamily` | ThetaFunction.LeastValuation.Couplings:54 | inductive | 1 | _private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、leastValLE_partnerDegree_of_isCouplingFamily、leastValLE_six_of_isCouplingFamily |
| `IsCouplingFamily.norm_coeff_pairExponent` | ThetaFunction.LeastValuation.Couplings:383 | thm | 49 | leastValLE_partnerDegree_of_isCouplingFamily |
| `IsCouplingFamily.odd` | ThetaFunction.LeastValuation.Couplings:59 | thm | 2 | leastValLE_six_of_isCouplingFamily |
| `coeff_prod_copySubst_rescale` | ThetaFunction.LeastValuation.Couplings:331 | thm | 5 | leastValLE_partnerDegree_of_isCouplingFamily |
| `couplingSubst` | ThetaFunction.LeastValuation.Couplings:299 | def | 1 | leastValLE_partnerDegree_of_isCouplingFamily |
| `degree_partnerDegree` | ThetaFunction.LeastValuation.Couplings:90 | thm | 2 | leastValLE_six_of_isCouplingFamily |
| `degree_powerDegree` | ThetaFunction.LeastValuation.Couplings:86 | thm | 2 | leastValLE_six_of_isCouplingFamily |
| `mapDomain_fst_pairExponent` | ThetaFunction.LeastValuation.Couplings:198 | thm | 2 | leastValLE_partnerDegree_of_isCouplingFamily |
| `norm_couplingSubst_le_one` | ThetaFunction.LeastValuation.Couplings:305 | thm | 2 | leastValLE_partnerDegree_of_isCouplingFamily |
| `pairExponent` | ThetaFunction.LeastValuation.Couplings:194 | def | 1 | leastValLE_partnerDegree_of_isCouplingFamily |
| `partnerDegree` | ThetaFunction.LeastValuation.Couplings:69 | def | 1 | _private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、leastValLE_partnerDegree_of_isCouplingFamily、leastValLE_six_of_isCouplingFamily |
| `powerDegree` | ThetaFunction.LeastValuation.Couplings:65 | def | 1 | _private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、leastValLE_partnerDegree_of_isCouplingFamily、leastValLE_six_of_isCouplingFamily |
| `intVacuum` | ThetaFunction.SpaceTheta.VacuumData:224 | def | 158 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `vacuumScale` | ThetaFunction.SpaceTheta.VacuumData:208 | def | 157 | sharpnessVacuumScale_spec、sharpnessVacuumScale_spec_of_degreeConditions、sharpnessVacuumScale_spec_of_tightFrame |
| `thetaProd` | ThetaFunction.ThetaProducts.Resolution:167 | def | 1 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_largeInertDegrees、_private.New.JetEstimates.Sharpness.GeneralCases.0.New.leastValLE_twelve_of_smallCouplings、hasNormalForm_atRoot、leastValLE_partnerDegree_of_isCouplingFamily、leastValLE_six_of_isCouplingFamily |
| `thetaProd_smul` | ThetaFunction.ThetaProducts.Resolution:221 | thm | 4 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot |
| `IsIntegralAbove` | ThetaFunction.ThetaProducts.Resolution:64 | def | 1 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot、hasNormalForm_atRoot |
| `IsResolution` | ThetaFunction.ThetaProducts.Resolution:55 | def | 2 | IsSharpnessLevel.hasNormalForm_resolutionForms_atRoot、hasNormalForm_atRoot |
| `HasUnitLinearForm` | ThetaFunction.TightFrames.UnitLinearForm:14 | def | 91 | sharpnessVacuumScale_spec_of_degreeConditions |

