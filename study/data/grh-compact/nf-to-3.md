## grh-compact：正規形から ③′ 持ち上げ一本の付値 ≥ s_fin

評価の頂点 `Data.IsGoodDatum.mem_raises`（New.Columns.LocalStatement:103）。閉包（New の部分。正規形の存在定理と定義は箱）：371 宣言。そのうち**正規形の側** 4（箱を含む）、**ほかの入力** 367。正規形の側が直接使うほかの入力（入口）84。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph NF["正規形の側"]
    a0[["IsGoodDatum.mem_raises"]]
    a1(["箱：IsIntegralOnNullCone"])
    a2(["箱：thetaProducts_normal_form"])
    a3["性質：norm_schurJet_le"]
  end
  subgraph OT["ほかの入力（入口のモジュール）"]
    subgraph f0["Columns"]
      o0[/"ChainValuation（3、311）"/]
      o1[/"ColumnDefs（2、198）"/]
      o2[/"JetExponentBound（5、230）"/]
      o3[/"LocalStatement（1、129）"/]
    end
    subgraph f1["Curve"]
      o4[/"ConjugatesOfJets（3、110）"/]
      o5[/"IntegralVacuum（1、92）"/]
      o6[/"JetDivisibility（1、4）"/]
      o7[/"LiveSum（7、127）"/]
      o8[/"PeriodDefs（2、64）"/]
      o9[/"ThetaProducts（1、60）"/]
      o10[/"TightFrameExists（1、66）"/]
    end
    subgraph f2["Data"]
      o11[/"AdmissibleData（20、126）"/]
      o12[/"Different（13、31）"/]
      o13[/"Magnitudes（2、136）"/]
      o14[/"WeilDataOfE（1、58）"/]
    end
    subgraph f3["Exchange"]
      o15[/"CrudeModularData（12、282）"/]
      o16[/"LValueRatio（2、228）"/]
    end
    subgraph f4["Seesaw"]
      o17[/"IndexTypes（7、215）"/]
    end
  end
  a0 --> a2
  a0 --> a3
  a2 --> a1
  a3 --> a1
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
| `IsGoodDatum.mem_raises` | Columns.LocalStatement:103 | 評価の頂点 | 41 | For good Ψ, p prime to the modulus of ϑ, marked Λ, x in the support of Ψ, and g_l in `basicDoubleCoset` l i for some i ≤ 𝔯: ω(1, g) of the j-th datum multiplies gauges by at most p^(∑_{l∈Λ} A_l + `Data.liftLoss` Λ j), A_l = `Data.markExpone |
| `IsIntegralOnNullCone` | Curve.FormalParameter:99 | 箱 | 7 | Θ(ϖZ) is integral in degrees ≤ B whenever Z are series over 𝔬 without constant term whose couplings ∑ Z_{σ,c}^{p^j} Z_{pr_j σ,c}, j ∈ S, vanish modulo p and θ. |
| `norm_schurJet_le` | Curve.JetDivisibility:58 | 性質（定義だけ） | 54 | Divisibility of Schur jets. |
| `thetaProducts_normal_form` | Curve.ThetaProducts:79 | 箱 | 65 | For (p/d) ≠ 1, some ϖ, π with ｜ϖ｜ = p^{−ρ_p} (ρ_p = `nonsplitWeight`), ｜π｜ = p^{((p/d)−1)/2} serve all r ≤ 1 and Θ in `Parameters.thetaProducts` (δ = 1): `IsIntegralOnNullCone` holds for each B, with couplings j ≤ log_p B, j odd or p = d. |

### ほかの入力の入口（モジュール順）

| 入口の宣言 | 場所 | 種類 | 届く New の宣言 | 使う正規形の側の宣言 |
|---|---:|---:|---:|---:|
| `IsGoodDatum` | Columns.ChainValuation:271 | inductive | 292 | IsGoodDatum.mem_raises |
| `IsGoodDatum.translateDatum_mem_standardData` | Columns.ChainValuation:314 | thm | 310 | IsGoodDatum.mem_raises |
| `norm_star_piG_le_one` | Columns.ChainValuation:337 | thm | 95 | IsGoodDatum.mem_raises |
| `card_X` | Columns.ColumnDefs:64 | thm | 139 | IsGoodDatum.mem_raises |
| `columnLevel` | Columns.ColumnDefs:40 | def | 192 | IsGoodDatum.mem_raises |
| `IsMarked.not_dvd_gProd_mul_N` | Columns.JetExponentBound:73 | thm | 192 | IsGoodDatum.mem_raises |
| `IsMarked.sum_inducedPlace_sub_star_eq_zero` | Columns.JetExponentBound:86 | thm | 150 | IsGoodDatum.mem_raises |
| `IsMarked.valuation_p` | Columns.JetExponentBound:96 | thm | 118 | IsGoodDatum.mem_raises |
| `inducedPlace_neg_pow_mul_of_odd` | Columns.JetExponentBound:49 | thm | 119 | IsGoodDatum.mem_raises |
| `jetExponent` | Columns.JetExponentBound:113 | def | 124 | IsGoodDatum.mem_raises |
| `liftLoss` | Columns.LocalStatement:40 | def | 129 | IsGoodDatum.mem_raises |
| `Kernel.raises` | Curve.ConjugatesOfJets:98 | def | 24 | IsGoodDatum.mem_raises |
| `mem_raises_of_jet_bound` | Curve.ConjugatesOfJets:118 | thm | 100 | IsGoodDatum.mem_raises |
| `norm_jetSeries_le` | Curve.ConjugatesOfJets:52 | thm | 103 | IsGoodDatum.mem_raises |
| `standardData` | Curve.IntegralVacuum:57 | def | 92 | IsGoodDatum.mem_raises |
| `exists_null_coupling_frames` | Curve.JetDivisibility:20 | thm | 4 | norm_schurJet_le |
| `IsServed` | Curve.LiveSum:55 | def | 103 | IsGoodDatum.mem_raises |
| `IsShortPrime` | Curve.LiveSum:34 | def | 95 | IsGoodDatum.mem_raises |
| `ceilLogM` | Curve.LiveSum:41 | def | 95 | IsGoodDatum.mem_raises |
| `lastEntry` | Curve.LiveSum:83 | def | 117 | IsGoodDatum.mem_raises |
| `o₀` | Curve.LiveSum:51 | def | 99 | IsGoodDatum.mem_raises |
| `κ` | Curve.LiveSum:75 | def | 118 | IsGoodDatum.mem_raises |
| `couplingCount` | Curve.LiveSum:67 | def | 1 | IsGoodDatum.mem_raises、norm_schurJet_le |
| `jetScale` | Curve.PeriodDefs:49 | def | 64 | IsGoodDatum.mem_raises |
| `periodFactor` | Curve.PeriodDefs:44 | def | 61 | IsGoodDatum.mem_raises |
| `thetaProducts` | Curve.ThetaProducts:45 | def | 60 | IsGoodDatum.mem_raises、thetaProducts_normal_form |
| `norm_iota_periodFactor_eq_one` | Curve.TightFrameExists:52 | thm | 66 | IsGoodDatum.mem_raises |
| `Data` | Data.AdmissibleData:19 | inductive | 93 | IsGoodDatum.mem_raises |
| `E` | Data.AdmissibleData:60 | def | 95 | IsGoodDatum.mem_raises |
| `a` | Data.AdmissibleData:100 | def | 101 | IsGoodDatum.mem_raises |
| `f` | Data.AdmissibleData:71 | def | 97 | IsGoodDatum.mem_raises |
| `gProd` | Data.AdmissibleData:123 | def | 95 | IsGoodDatum.mem_raises |
| `h` | Data.AdmissibleData:94 | def | 96 | IsGoodDatum.mem_raises |
| `instIsCMFieldE` | Data.AdmissibleData:62 | thm | 98 | IsGoodDatum.mem_raises |
| `instNumberFieldE` | Data.AdmissibleData:62 | thm | 96 | IsGoodDatum.mem_raises |
| `k` | Data.AdmissibleData:80 | def | 96 | IsGoodDatum.mem_raises |
| `logX₁` | Data.AdmissibleData:25 | def | 94 | IsGoodDatum.mem_raises |
| `n` | Data.AdmissibleData:115 | def | 98 | IsGoodDatum.mem_raises |
| `piG` | Data.AdmissibleData:28 | def | 94 | IsGoodDatum.mem_raises |
| `placeOfInt` | Data.AdmissibleData:111 | def | 98 | IsGoodDatum.mem_raises |
| `r` | Data.AdmissibleData:25 | def | 94 | IsGoodDatum.mem_raises |
| `s` | Data.AdmissibleData:25 | def | 94 | IsGoodDatum.mem_raises |
| `t` | Data.AdmissibleData:84 | def | 95 | IsGoodDatum.mem_raises |
| `tops` | Data.AdmissibleData:126 | def | 98 | IsGoodDatum.mem_raises |
| `w` | Data.AdmissibleData:129 | def | 112 | IsGoodDatum.mem_raises |
| `x₁` | Data.AdmissibleData:54 | def | 95 | IsGoodDatum.mem_raises |
| `Φ` | Data.AdmissibleData:64 | def | 96 | IsGoodDatum.mem_raises |
| `Parameters` | Data.Different:21 | inductive | 1 | IsGoodDatum.mem_raises、thetaProducts_normal_form |
| `E` | Data.Different:77 | def | 7 | IsGoodDatum.mem_raises、thetaProducts_normal_form |
| `K` | Data.Different:63 | def | 3 | IsGoodDatum.mem_raises、thetaProducts_normal_form |
| `N₁` | Data.Different:43 | def | 4 | IsGoodDatum.mem_raises |
| `chiK_eq_one_of_dvd` | Data.Different:54 | thm | 10 | IsGoodDatum.mem_raises |
| `d` | Data.Different:24 | def | 2 | IsGoodDatum.mem_raises、thetaProducts_normal_form |
| `instCMTypeE` | Data.Different:144 | def | 23 | IsGoodDatum.mem_raises、thetaProducts_normal_form |
| `instCommGroupΦ` | Data.Different:119 | def | 20 | IsGoodDatum.mem_raises、thetaProducts_normal_form |
| `instFieldE` | Data.Different:79 | def | 8 | IsGoodDatum.mem_raises、thetaProducts_normal_form |
| `instHeegD` | Data.Different:36 | thm | 4 | IsGoodDatum.mem_raises、thetaProducts_normal_form |
| `instNumberFieldE` | Data.Different:79 | thm | 9 | IsGoodDatum.mem_raises、thetaProducts_normal_form |
| `placeOfInt` | Data.Different:133 | def | 29 | IsGoodDatum.mem_raises、thetaProducts_normal_form |
| `Φ` | Data.Different:81 | def | 9 | IsGoodDatum.mem_raises、thetaProducts_normal_form |
| `k_pos` | Data.Magnitudes:197 | thm | 134 | IsGoodDatum.mem_raises |
| `r_add_six_le_t` | Data.Magnitudes:207 | thm | 97 | IsGoodDatum.mem_raises |
| `instWeilDataE` | Data.WeilDataOfE:222 | def | 58 | IsGoodDatum.mem_raises、thetaProducts_normal_form |
| `IsMarked` | Exchange.CrudeModularData:75 | inductive | 112 | IsGoodDatum.mem_raises |
| `IsMarked.nonsplit` | Exchange.CrudeModularData:81 | thm | 113 | IsGoodDatum.mem_raises |
| `IsMarked.star_notMem` | Exchange.CrudeModularData:78 | thm | 113 | IsGoodDatum.mem_raises |
| `Translations` | Exchange.CrudeModularData:46 | def | 104 | IsGoodDatum.mem_raises |
| `evenPlaces` | Exchange.CrudeModularData:93 | def | 99 | IsGoodDatum.mem_raises |
| `homX` | Exchange.CrudeModularData:33 | def | 103 | IsGoodDatum.mem_raises |
| `inducedPlace` | Exchange.CrudeModularData:72 | def | 98 | IsGoodDatum.mem_raises |
| `isLiftWeight_kappa` | Exchange.CrudeModularData:25 | thm | 168 | IsGoodDatum.mem_raises |
| `liftKernel` | Exchange.CrudeModularData:37 | def | 265 | IsGoodDatum.mem_raises |
| `lowColumns` | Exchange.CrudeModularData:100 | def | 120 | IsGoodDatum.mem_raises |
| `markExponent` | Exchange.CrudeModularData:97 | def | 107 | IsGoodDatum.mem_raises |
| `translateDatum` | Exchange.CrudeModularData:50 | def | 108 | IsGoodDatum.mem_raises |
| `TameChar.pow` | Exchange.LValueRatio:20 | def | 184 | IsGoodDatum.mem_raises |
| `chainChar` | Exchange.LValueRatio:30 | def | 228 | IsGoodDatum.mem_raises |
| `InitIndex` | Seesaw.IndexTypes:254 | def | 99 | IsGoodDatum.mem_raises |
| `N` | Seesaw.IndexTypes:143 | def | 173 | IsGoodDatum.mem_raises |
| `TameChar.levelNorm` | Seesaw.IndexTypes:194 | def | 178 | IsGoodDatum.mem_raises |
| `Twist` | Seesaw.IndexTypes:197 | inductive | 179 | IsGoodDatum.mem_raises |
| `Twist.toTameChar` | Seesaw.IndexTypes:199 | def | 180 | IsGoodDatum.mem_raises |
| `X` | Seesaw.IndexTypes:257 | def | 100 | IsGoodDatum.mem_raises |
| `liftTamePart` | Seesaw.IndexTypes:220 | def | 207 | IsGoodDatum.mem_raises |

