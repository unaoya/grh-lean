## grh-compact：正規形から ④ 付値 ≤ s_fin（鋭さ）

評価の頂点 `Data.depth_indicator_jet`（New.Rows.GluedFormTheta:27）。閉包（New の部分。正規形の存在定理と定義は箱）：233 宣言。そのうち**正規形の側** 4（箱を含む）、**ほかの入力** 229。正規形の側が直接使うほかの入力（入口）104。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph NF["正規形の側"]
    a0[["depth_indicator_jet"]]
    a1(["箱：IsIntegralOnNullCone"])
    a2(["箱：thetaProducts_normal_form"])
    a3["exists_hasLargeSplit_of_pairs"]
  end
  subgraph OT["ほかの入力（入口のモジュール）"]
    subgraph f0["Curve"]
      o0[/"ConjugateGenerator（1、88）"/]
      o1[/"DepthPairs（3、184）"/]
      o2[/"FrameSections（4、70）"/]
      o3[/"IntegralVacuum（5、95）"/]
      o4[/"KatzDivisibility（1、5）"/]
      o5[/"LiveSum（2、112）"/]
      o6[/"PeriodDefs（5、64）"/]
      o7[/"ThetaProducts（1、60）"/]
      o8[/"TightFrameExists（3、72）"/]
    end
    subgraph f1["Data"]
      o9[/"AdmissibleData（26、126）"/]
      o10[/"Different（20、35）"/]
      o11[/"Magnitudes（26、171）"/]
      o12[/"Weights（2、144）"/]
      o13[/"WeilDataOfE（2、59）"/]
    end
    subgraph f2["Rows"]
      o14[/"MemberKernels（1、6）"/]
    end
    subgraph f3["Seesaw"]
      o15[/"IndexTypes（2、105）"/]
    end
  end
  a0 --> a3
  a2 --> a1
  a3 --> a2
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
```

実線：正規形の側の中の依存（推移的な辺は省いた）。点線：正規形の側の宣言のどれかが、そのモジュールの入口を直接使う（どの宣言がどれを使うかは下の表）。二重枠が評価の頂点、丸が箱（正規形の存在定理と定義）、「性質：」は正規形の存在定理には届かず定義にだけ届く宣言（正規形を仮定にとる補題）。台形の括弧は（入口の数、入口から届く New の宣言の数。正規形の側は除く）。

### 正規形の側の宣言

| 宣言 | 場所 | 役割 | 行数 | docstring の最初の文 |
|---|---:|---:|---:|---:|
| `exists_hasLargeSplit_of_pairs` | Curve.DepthPairs:96 | 存在定理を使う | 51 | Let (p/d) ≠ 1, Θ in `Parameters.thetaProducts` (δ = r = 1, one copy), Θ(0) = 1, Θ carried by one copy and Θ⁻¹ by five (`IsCarriedBy`), (i, y) admissible for n (`IsFrobPacking`). |
| `IsIntegralOnNullCone` | Curve.FormalParameter:99 | 箱 | 7 | Θ(ϖZ) is integral in degrees ≤ B whenever Z are series over 𝔬 without constant term whose couplings ∑ Z_{σ,c}^{p^j} Z_{pr_j σ,c}, j ∈ S, vanish modulo p and θ. |
| `thetaProducts_normal_form` | Curve.ThetaProducts:79 | 箱 | 65 | For (p/d) ≠ 1, some ϖ, π with ｜ϖ｜ = p^{−ρ_p} (ρ_p = `nonsplitWeight`), ｜π｜ = p^{((p/d)−1)/2} serve all r ≤ 1 and Θ in `Parameters.thetaProducts` (δ = 1): `IsIntegralOnNullCone` holds for each B, with couplings j ≤ log_p B, j odd or p = d. |
| `depth_indicator_jet` | Rows.GluedFormTheta:27 | 評価の頂点 | 117 | Let w(σ) ≤ m_σ ≤ w(σ) + x^42. |

### ほかの入力の入口（モジュール順）

| 入口の宣言 | 場所 | 種類 | 届く New の宣言 | 使う正規形の側の宣言 |
|---|---:|---:|---:|---:|
| `exists_isJetConjugate_generator` | Curve.ConjugateGenerator:22 | thm | 88 | depth_indicator_jet |
| `depthLossInt` | Curve.DepthPairs:28 | def | 99 | depth_indicator_jet |
| `exists_isFrobPacking` | Curve.DepthPairs:31 | thm | 184 | depth_indicator_jet |
| `IsFrobPacking` | Curve.DepthPairs:12 | def | 30 | depth_indicator_jet、exists_hasLargeSplit_of_pairs |
| `exists_finitePart_of_isTightFrame` | Curve.FrameSections:83 | thm | 65 | depth_indicator_jet |
| `latticeModule_cmCurve` | Curve.FrameSections:72 | thm | 7 | depth_indicator_jet |
| `norm_map_psi₀` | Curve.FrameSections:79 | thm | 59 | depth_indicator_jet |
| `omega₀_mem_cmCurve_lattice` | Curve.FrameSections:75 | thm | 8 | depth_indicator_jet |
| `exists_intVacuum_ne_zero` | Curve.IntegralVacuum:97 | thm | 93 | depth_indicator_jet |
| `intVacuum` | Curve.IntegralVacuum:48 | def | 90 | depth_indicator_jet |
| `kappa₀_ne_zero` | Curve.IntegralVacuum:62 | thm | 90 | depth_indicator_jet |
| `norm_intVacuum_le` | Curve.IntegralVacuum:74 | thm | 92 | depth_indicator_jet |
| `vacuumScale` | Curve.IntegralVacuum:41 | def | 89 | depth_indicator_jet |
| `katz_divisibility_limit` | Curve.KatzDivisibility:11 | thm | 5 | depth_indicator_jet |
| `forcedPart` | Curve.LiveSum:22 | def | 112 | depth_indicator_jet |
| `localAsk` | Curve.LiveSum:17 | def | 110 | depth_indicator_jet |
| `areaScale` | Curve.PeriodDefs:40 | def | 5 | depth_indicator_jet |
| `cmCurve` | Curve.PeriodDefs:32 | def | 5 | depth_indicator_jet、thetaProducts_normal_form |
| `jetScale` | Curve.PeriodDefs:49 | def | 64 | depth_indicator_jet |
| `periodFactor` | Curve.PeriodDefs:44 | def | 61 | depth_indicator_jet |
| `Ω₀` | Curve.PeriodDefs:36 | def | 5 | depth_indicator_jet |
| `thetaProducts` | Curve.ThetaProducts:45 | def | 60 | depth_indicator_jet、exists_hasLargeSplit_of_pairs、thetaProducts_normal_form |
| `exists_isTightFrame` | Curve.TightFrameExists:87 | thm | 71 | depth_indicator_jet |
| `norm_iota_periodFactor_eq_one` | Curve.TightFrameExists:52 | thm | 66 | depth_indicator_jet |
| `norm_periodFactor_mul_conj_le_one` | Curve.TightFrameExists:45 | thm | 66 | depth_indicator_jet |
| `Data` | Data.AdmissibleData:19 | inductive | 93 | depth_indicator_jet |
| `E` | Data.AdmissibleData:60 | def | 95 | depth_indicator_jet |
| `b` | Data.AdmissibleData:57 | def | 95 | depth_indicator_jet |
| `b₂` | Data.AdmissibleData:107 | def | 104 | depth_indicator_jet |
| `f` | Data.AdmissibleData:71 | def | 97 | depth_indicator_jet |
| `g` | Data.AdmissibleData:27 | def | 94 | depth_indicator_jet |
| `gProd` | Data.AdmissibleData:123 | def | 95 | depth_indicator_jet |
| `g_modEq_one` | Data.AdmissibleData:39 | thm | 96 | depth_indicator_jet |
| `g_prime` | Data.AdmissibleData:38 | thm | 95 | depth_indicator_jet |
| `instIsCMFieldE` | Data.AdmissibleData:62 | thm | 98 | depth_indicator_jet |
| `instNeZeroNatGProd` | Data.AdmissibleData:124 | thm | 98 | depth_indicator_jet |
| `instNumberFieldE` | Data.AdmissibleData:62 | thm | 96 | depth_indicator_jet |
| `k` | Data.AdmissibleData:80 | def | 96 | depth_indicator_jet |
| `logB` | Data.AdmissibleData:25 | def | 94 | depth_indicator_jet |
| `logX` | Data.AdmissibleData:25 | def | 94 | depth_indicator_jet |
| `logX₁` | Data.AdmissibleData:25 | def | 94 | depth_indicator_jet |
| `m` | Data.AdmissibleData:25 | def | 94 | depth_indicator_jet |
| `nominalWeight` | Data.AdmissibleData:133 | def | 107 | depth_indicator_jet |
| `norm_piG` | Data.AdmissibleData:43 | thm | 96 | depth_indicator_jet |
| `piG` | Data.AdmissibleData:28 | def | 94 | depth_indicator_jet |
| `placeOfInt` | Data.AdmissibleData:111 | def | 98 | depth_indicator_jet |
| `s` | Data.AdmissibleData:25 | def | 94 | depth_indicator_jet |
| `scale` | Data.AdmissibleData:29 | thm | 97 | depth_indicator_jet |
| `x` | Data.AdmissibleData:51 | def | 95 | depth_indicator_jet |
| `Φ` | Data.AdmissibleData:64 | def | 96 | depth_indicator_jet |
| `c` | Data.AdmissibleData:12 | def | 89 | depth_indicator_jet |
| `Parameters` | Data.Different:21 | inductive | 1 | depth_indicator_jet、exists_hasLargeSplit_of_pairs、thetaProducts_normal_form |
| `E` | Data.Different:77 | def | 7 | depth_indicator_jet、exists_hasLargeSplit_of_pairs、thetaProducts_normal_form |
| `K` | Data.Different:63 | def | 3 | depth_indicator_jet、exists_hasLargeSplit_of_pairs、thetaProducts_normal_form |
| `N₀` | Data.Different:24 | def | 2 | depth_indicator_jet |
| `N₁` | Data.Different:43 | def | 4 | depth_indicator_jet |
| `bigOmega` | Data.Different:85 | def | 12 | depth_indicator_jet |
| `chiK_eq_one_of_dvd` | Data.Different:54 | thm | 10 | depth_indicator_jet |
| `d` | Data.Different:24 | def | 2 | depth_indicator_jet、exists_hasLargeSplit_of_pairs、thetaProducts_normal_form |
| `instAlgebraSubtypeComplexMemIntermediateFieldRatKE` | Data.Different:79 | def | 9 | depth_indicator_jet |
| `instCMTypeE` | Data.Different:144 | def | 23 | depth_indicator_jet、thetaProducts_normal_form |
| `instCommGroupΦ` | Data.Different:119 | def | 20 | depth_indicator_jet、exists_hasLargeSplit_of_pairs、thetaProducts_normal_form |
| `instFieldE` | Data.Different:79 | def | 8 | depth_indicator_jet、exists_hasLargeSplit_of_pairs、thetaProducts_normal_form |
| `instHeegD` | Data.Different:36 | thm | 4 | depth_indicator_jet、exists_hasLargeSplit_of_pairs、thetaProducts_normal_form |
| `instNeZeroNatN₀` | Data.Different:34 | thm | 3 | depth_indicator_jet |
| `instNumberFieldE` | Data.Different:79 | thm | 9 | depth_indicator_jet、exists_hasLargeSplit_of_pairs、thetaProducts_normal_form |
| `placeOfInt` | Data.Different:133 | def | 29 | exists_hasLargeSplit_of_pairs、thetaProducts_normal_form |
| `placePerm` | Data.Different:222 | def | 24 | depth_indicator_jet |
| `thirteen_le_of_chiK_ne_one` | Data.Different:60 | thm | 12 | exists_hasLargeSplit_of_pairs、thetaProducts_normal_form |
| `Φ` | Data.Different:81 | def | 9 | depth_indicator_jet、exists_hasLargeSplit_of_pairs、thetaProducts_normal_form |
| `towerDeg` | Data.Different:39 | def | 1 | depth_indicator_jet |
| `c_ge` | Data.Magnitudes:21 | thm | 90 | depth_indicator_jet |
| `hasLogBound_add` | Data.Magnitudes:65 | thm | 95 | depth_indicator_jet |
| `hasLogBound_f` | Data.Magnitudes:154 | thm | 125 | depth_indicator_jet |
| `hasLogBound_mul` | Data.Magnitudes:63 | thm | 95 | depth_indicator_jet |
| `hasLogBound_natCast` | Data.Magnitudes:53 | thm | 95 | depth_indicator_jet |
| `instHasLogBoundCastRealB₂HAddHSubLogBLogX₁LogXIteEqBoolTrueOfNat` | Data.Magnitudes:181 | thm | 135 | depth_indicator_jet |
| `instHasLogBoundCastRealCeilIteEqBoolTrueOfHasLogUpperHAddAbsOfNat` | Data.Magnitudes:84 | thm | 96 | depth_indicator_jet |
| `instHasLogBoundCastRealGProdHMulIteEqBoolTrueOfNatLogB` | Data.Magnitudes:165 | thm | 107 | depth_indicator_jet |
| `instHasLogBoundCastRealHMulNat` | Data.Magnitudes:78 | thm | 95 | depth_indicator_jet |
| `instHasLogBoundCastRealHPowNat` | Data.Magnitudes:82 | thm | 95 | depth_indicator_jet |
| `instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg` | Data.Magnitudes:143 | thm | 133 | depth_indicator_jet |
| `instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue` | Data.Magnitudes:131 | thm | 105 | depth_indicator_jet |
| `instHasLogBoundCastRealTowerDegSHAddHMulOfNatLogXIteEqBoolTrueHDivLogLogB` | Data.Magnitudes:151 | thm | 121 | depth_indicator_jet |
| `instHasLogBoundExp` | Data.Magnitudes:61 | thm | 95 | depth_indicator_jet |
| `instHasLogBoundHDivRealHAddOfInv` | Data.Magnitudes:72 | thm | 96 | depth_indicator_jet |
| `instHasLogBoundHPowRealNatHMulCast` | Data.Magnitudes:74 | thm | 95 | depth_indicator_jet |
| `instHasLogBoundOfNatReal` | Data.Magnitudes:59 | thm | 95 | depth_indicator_jet |
| `instHasLogBoundOfNatRealIteEqBoolTrue` | Data.Magnitudes:56 | thm | 96 | depth_indicator_jet |
| `instHasLogLowerInvRealNegOfHasLogUpper` | Data.Magnitudes:70 | thm | 97 | depth_indicator_jet |
| `instHasLogUpperAbsReal` | Data.Magnitudes:99 | thm | 96 | depth_indicator_jet |
| `instHasLogUpperCLogLogB` | Data.Magnitudes:135 | thm | 101 | depth_indicator_jet |
| `instHasLogUpperInvRealNegOfHasLogLower` | Data.Magnitudes:68 | thm | 97 | depth_indicator_jet |
| `instHasLogUpperLogHAddRealMaxOfNatLogBHSubNegHMul` | Data.Magnitudes:104 | thm | 109 | depth_indicator_jet |
| `instHasLogUpperLogHMulRealOfHAddAbs` | Data.Magnitudes:188 | thm | 96 | depth_indicator_jet |
| `instHasLogUpperLogHPowRealNatOfHMulCast` | Data.Magnitudes:190 | thm | 96 | depth_indicator_jet |
| `le_of_hasLogBound` | Data.Magnitudes:119 | thm | 100 | depth_indicator_jet |
| `instHasLogBoundNominalWeightHAddRealLogBIteEqBoolTrueOfNatNegLogX₁` | Data.Weights:18 | thm | 143 | depth_indicator_jet |
| `nominalWeight_add_le` | Data.Weights:23 | thm | 143 | depth_indicator_jet |
| `chiK_eq_one_of_modEq_one` | Data.WeilDataOfE:137 | thm | 8 | depth_indicator_jet |
| `instWeilDataE` | Data.WeilDataOfE:222 | def | 58 | depth_indicator_jet、thetaProducts_normal_form |
| `exists_algEquiv_norm_eq` | Rows.MemberKernels:37 | thm | 6 | depth_indicator_jet |
| `piGBar` | Seesaw.IndexTypes:35 | def | 100 | depth_indicator_jet |
| `piG_ne_zero` | Seesaw.IndexTypes:50 | thm | 99 | depth_indicator_jet |

