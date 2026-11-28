## grh-compact：下界 C から ①（アルキメデス的な jet の大きさ）へ

根（上界の不等式）：`integral_forms_long`。目標（箱）：`norm_jet_le_of_isAdmissibleComb`（Rows.MemberKernels:42）。

根の閉包（New の中の辺、目標は箱）：New の宣言 2602。そのうち**橋**（根から目標への道の上）23（行数 759）。目標に届く根：`integral_forms_long`。

（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）

```mermaid
flowchart TD
  subgraph s0["Endgame"]
    b7["heightLe_volume_ratio_sq"]
    b8["heightLe_volume_rows"]
    b9[["integral_forms_long"]]
  end
  subgraph s1["Exchange"]
    b2["crude_rows"]
    b3["endPeriod_le"]
  end
  subgraph s2["Rows"]
    b1["Pair.norm_conj_intAlgPart_le"]
    b4["heightLe_inv_heckeValueProd_div"]
    b5["heightLe_inv_ratio"]
    b6["heightLe_liftVolume_ratio"]
    b10["lineMultiplier_integral_and_small"]
    b12["exists_comparison_forms"]
    b16["exists_modKernel_integral_bound"]
    b17["inner_adjoint_comparisonForm"]
    b18["normSqAt_comparisonForm_le"]
    b19["tableTheta_adjoint_eq_zero"]
  end
  subgraph s3["Selmer"]
    b0["Pair.exists_isIntegralMeasure"]
    b13["exists_isFamily"]
    b14["exists_isFitFamily"]
    b15["exists_mFoldTwist_selmerLengthLe"]
  end
  subgraph tg["目標"]
    b11(["norm_jet_le_of_isAdmissibleComb"])
  end
  b0 --> b16
  b1 --> b11
  b2 --> b3
  b3 --> b11
  b4 --> b5
  b5 --> b1
  b6 --> b4
  b6 --> b12
  b7 --> b6
  b8 --> b2
  b9 --> b7
  b9 --> b8
  b9 --> b14
  b10 --> b16
  b12 --> b17
  b12 --> b18
  b12 --> b19
  b13 --> b0
  b14 --> b15
  b15 --> b13
  b16 --> b11
  b17 --> b10
  b18 --> b10
  b19 --> b10
```

図：橋の定理（15 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。

### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）

| フォルダ | 入口の数 | 入口から届く New の宣言 | その入口を閉包に含む根 |
|---|---:|---:|---:|
| `Filling.FillingTheorem` | 1 | 1696 | integral_forms_long |
| `Exchange.CrudeRows` | 3 | 830 | integral_forms_long |
| `Rows.Separation` | 11 | 723 | integral_forms_long |
| `Rows.RowVolume` | 7 | 701 | integral_forms_long |
| `Trace.GoodFormTransfer` | 2 | 689 | integral_forms_long |
| `Selmer.DenominatorBound` | 1 | 644 | integral_forms_long |
| `Exchange.ChainNorms` | 1 | 635 | integral_forms_long |
| `Exchange.TriangleLevelExponent` | 15 | 540 | integral_forms_long |
| `Rows.HeckeValueHeight` | 3 | 477 | integral_forms_long |
| `Exchange.GridFirstColumns` | 2 | 455 | integral_forms_long |
| `Selmer.FitTwists` | 18 | 434 | integral_forms_long |
| `Rows.LiftVolumeHeight` | 5 | 434 | integral_forms_long |
| `Exchange.CostOfSquares` | 2 | 428 | integral_forms_long |
| `Exchange.GridMove` | 19 | 426 | integral_forms_long |
| `Exchange.CharacterLiftNorm` | 4 | 424 | integral_forms_long |
| `Rows.MonomialCoefficientVector` | 2 | 423 | integral_forms_long |
| `Trace.LabelRigidity` | 1 | 422 | integral_forms_long |
| `Selmer.RowsExist` | 2 | 420 | integral_forms_long |
| `Exchange.AlgebraicPartDefs` | 28 | 398 | integral_forms_long |
| `Endgame.ShortAndEnough` | 2 | 396 | integral_forms_long |
| `Selmer.HeckeStableSubspaces` | 3 | 383 | integral_forms_long |
| `Seesaw.GradingsOfY` | 12 | 381 | integral_forms_long |
| `Trace.GoodIdempotent` | 19 | 355 | integral_forms_long |
| `Rows.ComparisonForms` | 9 | 353 | integral_forms_long |
| `Seesaw.PairTensorData` | 10 | 344 | integral_forms_long |
| `Rows.LineCoordinates` | 30 | 343 | integral_forms_long |
| `Rows.GluedFormTheta` | 10 | 318 | integral_forms_long |
| `Exchange.GridModuli` | 11 | 308 | integral_forms_long |
| `Seesaw.BesselGeneric` | 1 | 299 | integral_forms_long |
| `Seesaw.IndexTypes` | 65 | 291 | integral_forms_long |
| `Selmer.RowBalanced` | 1 | 282 | integral_forms_long |
| `Selmer.AptTupleDefs` | 10 | 280 | integral_forms_long |
| `Rows.LineArithmetic` | 1 | 226 | integral_forms_long |
| `Data.ChosenPlaceLevels` | 10 | 225 | integral_forms_long |
| `Columns.SizeEstimates` | 3 | 217 | integral_forms_long |
| `Exchange.LValueRatio` | 8 | 214 | integral_forms_long |
| `Selmer.LevelPlacesChosen` | 9 | 194 | integral_forms_long |
| `Selmer.ValueFamilies` | 4 | 194 | integral_forms_long |
| `Exchange.GridParameters` | 10 | 191 | integral_forms_long |
| `Data.Magnitudes` | 52 | 190 | integral_forms_long |
| `Selmer.RankOneDenominator` | 1 | 177 | integral_forms_long |
| `Data.Weights` | 4 | 156 | integral_forms_long |
| `Selmer.AptTuples` | 2 | 153 | integral_forms_long |
| `Data.AdmissibleData` | 41 | 138 | integral_forms_long |
| `Curve.LiveSum` | 4 | 128 | integral_forms_long |
| `Selmer.RibetElement` | 1 | 126 | integral_forms_long |
| `Selmer.DeterminantBound` | 7 | 124 | integral_forms_long |
| `Exchange.CrudeModularData` | 3 | 113 | integral_forms_long |
| `Curve.ConjugatesOfJets` | 2 | 111 | integral_forms_long |
| `Curve.IntegralVacuum` | 2 | 90 | integral_forms_long |
| `Rows.MemberOrthogonality` | 1 | 83 | integral_forms_long |
| `Curve.ConjugateGenerator` | 2 | 73 | integral_forms_long |
| `Curve.PeriodDefs` | 1 | 64 | integral_forms_long |
| `Rows.Carrier` | 1 | 63 | integral_forms_long |
| `Data.WeilDataOfE` | 1 | 58 | integral_forms_long |
| `Rows.StackedDeterminants` | 42 | 55 | integral_forms_long |
| `Selmer.TwistTheorem` | 1 | 53 | integral_forms_long |
| `Data.Different` | 19 | 42 | integral_forms_long |
| `Rows.MemberKernels` | 8 | 30 | integral_forms_long |
| `Rows.CartanIntegrality` | 2 | 28 | integral_forms_long |
| `Columns.ChainValuation` | 7 | 13 | integral_forms_long |
| `Heights.Heights` | 8 | 9 | integral_forms_long |
| `Heights.OneDeterminant` | 2 | 8 | integral_forms_long |
| `Selmer.Corepresentable` | 7 | 8 | integral_forms_long |
| `Forms.AuxiliaryPair` | 4 | 7 | integral_forms_long |
| `Seesaw.IntegralAway` | 1 | 2 | integral_forms_long |
| `Selmer.BlocksAndCocycles` | 2 | 2 | integral_forms_long |
| `Rows.PartnerCut` | 1 | 2 | integral_forms_long |
| `Seesaw.LatticeAndTorsionDefs` | 1 | 1 | integral_forms_long |

### 橋の宣言

| 宣言 | 場所 | 種類 | 行数 | 届く目標 | docstring の最初の文 |
|---|---:|---:|---:|---:|---:|
| `heightLe_volume_ratio_sq` | Endgame.LongForms:16 | thm | 17 | norm_jet_le_of_isAdmissibleComb | If the twists θ_ι satisfy `Data.IsFitFamily`, the family 𝔷(1)²/𝔷(θ_ι)² of squared ratios of volumes (`Data.𝔷`) has height (`HeightLe`) at most 2D(2fa log⁴ b − h_main), where D is the dimension of the rows and h_main = `Data.mainHeight`. |
| `heightLe_volume_rows` | Endgame.LongForms:36 | thm | 23 | norm_jet_le_of_isAdmissibleComb | Let y be n ≥ (1 − 4/b²)·dim(rows) independent rows of index ≤ δ whose untwisted lifts have squared covolume ≤ e^V at every σ. |
| `integral_forms_long` | Endgame.LongForms:60 | thm | 12 | norm_jet_le_of_isAdmissibleComb | Integral forms are long: if n ≥ (1 − 4/b²)D independent rows, D = dim(rows), have index at most δ and their untwisted lifts have squared covolume ≤ e^V at all σ ∈ Aut ℂ, then D(h_main − 3fa log⁴ b) ≤ V + 2δ. |
| `endPeriod_le` | Exchange.CrudeRows:153 | thm | 32 | norm_jet_le_of_isAdmissibleComb | For the trivial twist, let Λ be tidy of order 4m + 2m² on `Data.path` m, y a pair of forms as in `Data.FixedByEndLevels`, σ an automorphism of ℂ. |
| `crude_rows` | Exchange.CrudeRows:186 | thm | 62 | norm_jet_le_of_isAdmissibleComb | Some nowhere zero c(ϑ) costs 2m² squares (`Data.CostsSquares`), and the forms of level K(g) on Y₀ are spanned by the y with c(ϑ)/c(1)·ι_ϑ y integral above every l prime to the norms in Q(ϑ) and all conjugates of values of ι₁y of squared nor |
| `lineScale` | Rows.ComparisonForms:56 | def | 4 | norm_jet_le_of_isAdmissibleComb | A chosen nonzero c such that the complex conjugates of the vectors c·`Data.lineMultiplier` have gauge ≤ 1 at primes coprime to the twist, and squared norm ≤ exp(rB₀) under each automorphism of ℂ when Q is empty. |
| `comparisonForm` | Rows.ComparisonForms:65 | def | 11 | norm_jet_le_of_isAdmissibleComb | The linear map sending a table ζ to g^loss ∑_{(i,c)} of the class sum over h, level `rowFixingLevel`, of the point forms `DividedSplitting.productForm` of conj(β₁·yQ_i(h))·ζ(i, c) (β₁ = `lineScale`, yQ_i = `Data.lineMultiplier` ϑ j i, g = ` |
| `comparisonForm_apply` | Rows.ComparisonForms:70 | thm | 1 | norm_jet_le_of_isAdmissibleComb |  |
| `inner_adjoint_comparisonForm` | Rows.ComparisonForms:77 | thm | 35 | norm_jet_le_of_isAdmissibleComb | Let β₁ = `lineScale`, β_L = `DividedLattice.weilScalar`, yQ_i = `Data.lineMultiplier` ϑ j i. |
| `comparisonForm_mem_integralForms` | Rows.ComparisonForms:113 | thm | 14 | norm_jet_le_of_isAdmissibleComb | Let p be prime to the norm N(Q) of the twist ϑ and φ a p-adic place. |
| `normSqAt_comparisonForm_le` | Rows.ComparisonForms:128 | thm | 36 | norm_jet_le_of_isAdmissibleComb | At the trivial twist, for every table ζ and automorphism σ of ℂ: 𝖧·‖gl ζ‖²_σ ≤ exp(2rB₀)·∑_a ‖σζ_a‖², with 𝖧 the hook number (`hookNumber`) of the weight of the table vectors on V° and gl = `comparisonForm`. |
| `tableTheta_adjoint_eq_zero` | Rows.ComparisonForms:166 | thm | 27 | norm_jet_le_of_isAdmissibleComb | If Ξ is a good form on V_j, killed by the Hecke polynomial at a split place w off the level, evaluated at `AuxPair.testValue` w, and orthogonal to the lifts of good forms, then the functions θ°ζ_i (`Data.tableTheta`) of the table ζ = gl* Ξ, |
| `exists_comparison_forms` | Rows.ComparisonForms:194 | thm | 34 | norm_jet_le_of_isAdmissibleComb | Comparison forms: there are γ_ϑ ≠ 0 with ｜γ_ϑ/γ_1｜² = Γ(ϑ)/Γ(1) (`Data.heckeValueProd`), a linear surjection A from tables onto good forms on U(W_j), and linear Ξ_ϑ with u_ϑ*Ξ_ϑ = γ_ϑA (`Data.goodLift`), Ξ_ϑA*y tested, Ξ_ϑζ φ-integral for l |
| `heightLe_inv_ratio` | Rows.HeckeValueHeight:149 | thm | 68 | norm_jet_le_of_isAdmissibleComb | For m-fold twists θ(ι) satisfying `Data.IsFitFamily`, 1 ≤ j ≤ m and a pair p of rank one for j (`Data.Pair.IsRankOne`), the inverse L-value ratios 1/ρ_p(θ(ι)^j), ρ = `Data.Pair.ratio`, have height (`HeightLe`) at most 6B₀ − 𝖴, 𝖴 = `Data.dir |
| `heightLe_inv_heckeValueProd_div` | Rows.HeckeValueHeight:218 | thm | 20 | norm_jet_le_of_isAdmissibleComb | For m-fold twists θ(ι) satisfying `Data.IsFitFamily` and 1 ≤ j ≤ m, the numbers (Γ(θ(ι)^j)/Γ(1))⁻¹, Γ = `Data.heckeValueProd`, have height (`HeightLe`) at most 10m·x^999 + k(6B₀ − 𝖴), 𝖴 = `Data.dirCost`. |
| `heightLe_liftVolume_ratio` | Rows.LiftVolumeHeight:97 | thm | 31 | norm_jet_le_of_isAdmissibleComb | For m-fold twists θ(ι) satisfying `Data.IsFitFamily` and 1 ≤ j ≤ m, the volume ratios λ_j(1)/λ_j(θ(ι)^j) (`Data.liftVolume`) have height (`HeightLe`) at most d·k·(B₀·log b − 𝖴), with d the dimension of `Data.rows` and 𝖴 = `Data.dirCost` (si |
| `lineMultiplier_integral_and_small` | Rows.LineArithmetic:25 | thm | 81 | norm_jet_le_of_isAdmissibleComb | One c ≠ 0, depending on j, makes every y = conj(c·`Data.lineMultiplier` ϑ j i h) integral at h (`weylGauge` ≤ 1) for all ι: ℂ → ℂ_p, p prime to N(Q); if Q = ∅, all Aut(ℂ)-conjugates have squared norm ≤ exp(rB₀). |
| `exists_modKernel_integral_bound` | Rows.MemberKernels:138 | thm | 30 | norm_jet_le_of_isAdmissibleComb | For each d some c ≠ 0 serves all kernels θ of definite pairs with Q homogeneous of degree d, qg² ∈ 𝔪, Ψ integral off q: c·θ is p-integral for p ∤ q, Q and points integral at p; for q = 1, ranks ≤ 40k, d ≤ g, ｜σ(c·θ)｜ ≤ exp(x₁)MB if M bounds |
| `Pair.norm_conj_intAlgPart_le` | Rows.MonomialCoefficientVector:18 | thm | 19 | norm_jet_le_of_isAdmissibleComb | Let all c_τ = z and ｜n｜ = 2z ≥ 4 (`Data.Pair.IsFlat`). |
| `exists_isFitFamily` | Selmer.FitTwistsExist:20 | thm | 46 | norm_jet_le_of_isAdmissibleComb | All data D have m-fold twists ϑ_ι, one for each prime ℓ and isomorphism ι: ℂ ≅ ℚ̄_ℓ, such that the family (ϑ_ι^n) is fit (`Data.IsFitFamily`) for 1 ≤ n ≤ m. |
| `exists_mFoldTwist_selmerLengthLe` | Selmer.TwistForRows:8 | thm | 52 | norm_jet_le_of_isAdmissibleComb | For finitely many rows R_i and M, some m-fold twist has, for its first m powers ϑ, ψ the avatar of ϑ⁻¹: Q auxiliary, ψ anticyclotomic, Σ v(ψ(γ) − 1) ≤ cr_ℓ over tame generators γ at Q, Selmer length of ψR_i mod ℓ^M ≤ (10f·rank + 1)cr_ℓ, v(ι |
| `Pair.exists_isIntegralMeasure` | Selmer.ValueFamilies:23 | thm | 58 | norm_jet_le_of_isAdmissibleComb | For a ramified pair (ν, z) there are F on tame characters, K ⊆ {0, 1} and m with: F(1) ≠ 0; F is an integral measure at each modulus; adding v to the modulus of ϑ multiplies F by ∏_{k∈K} ∏_± (1 − y^{±1}q_v^{k−z}), y the base change of νϑ at |
| `exists_isFamily` | Selmer.ValueFamilies:108 | thm | 46 | norm_jet_le_of_isAdmissibleComb | For chosen w ∤ ℓ with tame generator σ, ramified p and a sign s, some family (ν, L) (`IsFamily`) has all v(ν_i(σ) − 1) ≤ v(Nw − 1), and vL(Q, avatar of τ⁻¹) ≤ c + vL(∅,1) implies v(ιρ) ≤ c, for c ≥ 0, twists τ with Q auxiliary, ρ = `Data.Pa |

