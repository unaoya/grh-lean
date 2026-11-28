## grh-compact：ガロア表現はどこから入るか

### 主な部品の閉包に入る宣言の数

| 部品 | 宣言 | Lib のガロア表現 | Lib のガロアコホモロジー | New の合同・セルマー | Lib のジーゲル–ヴェイユ | Lib のヘッケの L 関数 |
|---|---:|---:|---:|---:|---:|---:|
| ⓪ 正規形 | `thetaProducts_normal_form` | 11 | 76 | 0 | 0 | 55 |
| ① 大きさ | `norm_jet_le_of_isAdmissibleComb` | 14 | 76 | 0 | 0 | 55 |
| ② 大きさ＝L 値 | `Pair.log_norm_map_norm_sq_trivialLift` | 20 | 76 | 0 | 55 | 66 |
| ③ の勘定（シューア jet） | `norm_schurJet_le` | 0 | 0 | 0 | 0 | 0 |
| ③′ 持ち上げ一本 | `IsGoodDatum.mem_raises` | 14 | 77 | 0 | 0 | 55 |
| ④ 鋭さ | `depth_indicator_jet` | 12 | 76 | 0 | 0 | 55 |
| A（a と b） | `short_forms` | 21 | 77 | 0 | 47 | 61 |
| B | `enough_forms` | 246 | 78 | 30 | 156 | 73 |
| 上界の不等式 | `exists_family_covolumeSq_le` | 246 | 78 | 30 | 156 | 73 |
| 下界 C | `integral_forms_long` | 248 | 111 | 266 | 160 | 74 |
| 主不等式 | `star_inequality` | 248 | 111 | 266 | 160 | 74 |

### 下界 C から合同・セルマーへの入口：150 本の辺

| 使う側 | 場所 | 使われる側 | 場所 |
|---|---:|---:|---:|
| `BaseLevel.exists_diagOp_mem_ellIntegralForms` | Patching.OnePrimeTie | `IsRibetElement` | Selmer.RibetFirstOrder |
| `BaseLevel.exists_diagOp_mem_ellIntegralForms` | Patching.OnePrimeTie | `IsTraceIdeal` | Selmer.RibetFirstOrder |
| `CostsSquares` | Exchange.CostOfSquares | `IsFitFamily` | Selmer.FitTwists |
| `CostsSquares.mul` | Exchange.CostOfSquares | `IsFitFamily` | Selmer.FitTwists |
| `CostsSquares.of_norm_sq_eq_mul_card_zpow` | Exchange.CostOfSquares | `IsFitFamily` | Selmer.FitTwists |
| `HasRigidLabels` | Trace.LabelRigidity | `occurringLabels` | Selmer.FitTwists |
| `IsFitFamily.heightLe_of_eq_zpow_mul` | Exchange.TriangleLevelExponent | `IsFitFamily` | Selmer.FitTwists |
| `IsFitFamily.heightLe_of_eq_zpow_mul` | Exchange.TriangleLevelExponent | `IsFitFamily.coprime` | Selmer.FitTwists |
| `Pair.smul_apply_xiSum` | Rows.HeckeValueHeight | `LValueData.inner_twistedCentralOp` | Selmer.RankOneDenominator |
| `Pair.smul_apply_xiSum` | Rows.HeckeValueHeight | `LValueData.twistedCentralOp` | Selmer.RankOneDenominator |
| `Pair.smul_apply_xiSum` | Rows.HeckeValueHeight | `LValueData.twistedCentralOp_kernelForm` | Selmer.RankOneDenominator |
| `Pair.smul_apply_xiSum` | Rows.HeckeValueHeight | `LValueData.twistedCentralOp_trivialLift` | Selmer.RankOneDenominator |
| `auxLift_injective` | Exchange.CharacterLiftNorm | `auxLift` | Selmer.FitTwists |
| `auxLift_injective_and_hasSum_inner` | Exchange.CharacterLiftNorm | `auxLift` | Selmer.FitTwists |
| `auxLift_principalRep` | Exchange.CharacterLiftNorm | `AuxPair.innerAt_formAction` | Selmer.FitTwists |
| `auxLift_principalRep` | Exchange.CharacterLiftNorm | `AuxPair.theta_mul_eq_theta_formAction` | Selmer.FitTwists |
| `auxLift_principalRep` | Exchange.CharacterLiftNorm | `auxLift` | Selmer.FitTwists |
| `auxLift_principalRep` | Exchange.CharacterLiftNorm | `exists_theta_to_principalForms` | Selmer.FitTwists |
| `det_heckeOnGood_eq` | Trace.GoodFormTransfer | `heckeAlgebra` | Selmer.FitTwists |
| `det_heckeOnGood_eq` | Trace.GoodFormTransfer | `heckeOnGood` | Selmer.FitTwists |
| `eq_zero_of_integral_fNatural_tableTheta` | Rows.Separation | `exists_theta_to_principalForms` | Selmer.FitTwists |
| `exists_common_hecke_rallis` | Trace.GoodFormTransfer | `heckeAlgebra` | Selmer.FitTwists |
| `exists_isSphericalWith_iota` | Exchange.CharacterLiftNorm | `IsSplitOffLevel` | Selmer.FitTwists |
| `exists_isSphericalWith_iota` | Exchange.CharacterLiftNorm | `eigenPart` | Selmer.FitTwists |
| `exists_isSphericalWith_iota` | Exchange.CharacterLiftNorm | `isSphericalWith_of_mem_eigenPart` | Selmer.FitTwists |
| `exists_isTameFor_costsSquares_one` | Exchange.CostOfSquares | `IsFitFamily` | Selmer.FitTwists |
| `exists_isTameFor_costsSquares_one` | Exchange.CostOfSquares | `IsFitFamily.height_le` | Selmer.FitTwists |
| `exists_isTameFor_costsSquares_one` | Exchange.CostOfSquares | `Pair.IsRamified` | Selmer.FitTwists |
| `exists_test_form_inner_kernelForm` | Rows.HeckeValueHeight | `AuxPair.IsTestForm` | Selmer.FitTwists |
| `exists_test_form_inner_kernelForm` | Rows.HeckeValueHeight | `AuxPair.IsTested` | Selmer.FitTwists |
| `exists_test_form_inner_kernelForm` | Rows.HeckeValueHeight | `AuxPair.groupAlgAction` | Selmer.FitTwists |
| `exists_test_form_inner_kernelForm` | Rows.HeckeValueHeight | `Pair.IsRankOne` | Selmer.FitTwists |
| `exists_test_form_inner_kernelForm` | Rows.HeckeValueHeight | `RankOneIndex` | Selmer.FitTwists |
| `exists_test_form_inner_kernelForm` | Rows.HeckeValueHeight | `IsApt.isLabel_twistedLabel` | Selmer.AptTupleDefs |
| `exists_test_form_inner_kernelForm` | Rows.HeckeValueHeight | `isApt_rank_one` | Selmer.HeckeStableSubspaces |
| `exists_test_form_inner_kernelForm` | Rows.HeckeValueHeight | `twistedLabel` | Selmer.AptTupleDefs |
| `finrank_rows_eq_finrank_goodForms` | Trace.GoodFormTransfer | `heckeAlgebra` | Selmer.FitTwists |
| `finrank_rows_eq_finrank_goodForms` | Trace.GoodFormTransfer | `heckeOnGood` | Selmer.FitTwists |
| `goodForms_inf_eigenPart_eq_bot` | Trace.GoodFormTransfer | `eigenPart` | Selmer.FitTwists |
| `goodForms_inf_eigenPart_eq_bot` | Trace.GoodFormTransfer | `exists_hecke_proj_eigenPart` | Selmer.FitTwists |
| `goodForms_inf_eigenPart_eq_bot` | Trace.GoodFormTransfer | `finite_eigenPart` | Selmer.FitTwists |
| `goodForms_inf_eigenPart_eq_bot` | Trace.GoodFormTransfer | `heckeAlgebra` | Selmer.FitTwists |
| `goodForms_inf_eigenPart_eq_bot` | Trace.GoodFormTransfer | `heckeOnGood` | Selmer.FitTwists |
| `goodForms_inf_eigenPart_eq_bot` | Trace.GoodFormTransfer | `iSup_eigenPart` | Selmer.FitTwists |
| `groupAlgAction_auxLift` | Rows.RowVolume | `AuxPair.groupAlgAction` | Selmer.FitTwists |
| `groupAlgAction_auxLift` | Rows.RowVolume | `auxLift` | Selmer.FitTwists |
| `hasRigidLabels_spaceW` | Trace.LabelRigidity | `IsSplitOffLevel` | Selmer.FitTwists |
| `hasRigidLabels_spaceW` | Trace.LabelRigidity | `auxLift` | Selmer.FitTwists |
| `hasRigidLabels_spaceW` | Trace.LabelRigidity | `eigenPart` | Selmer.FitTwists |
| `hasRigidLabels_spaceY_zero` | Trace.LabelRigidity | `IsSplitOffLevel` | Selmer.FitTwists |
| `hasRigidLabels_spaceY_zero` | Trace.LabelRigidity | `eigenPart` | Selmer.FitTwists |
| `heightLe_inv_heckeValueProd_div` | Rows.HeckeValueHeight | `B₀` | Selmer.FitTwists |
| `heightLe_inv_heckeValueProd_div` | Rows.HeckeValueHeight | `IsFitFamily` | Selmer.FitTwists |
| `heightLe_inv_heckeValueProd_div` | Rows.HeckeValueHeight | `IsFitFamily.height_le` | Selmer.FitTwists |
| `heightLe_inv_heckeValueProd_div` | Rows.HeckeValueHeight | `Pair.IsRamified` | Selmer.FitTwists |
| `heightLe_inv_heckeValueProd_div` | Rows.HeckeValueHeight | `Pair.IsRankOne` | Selmer.FitTwists |
| `heightLe_inv_heckeValueProd_div` | Rows.HeckeValueHeight | `RankOneIndex` | Selmer.FitTwists |
| `heightLe_inv_ratio` | Rows.HeckeValueHeight | `AuxPair.IsTestForm` | Selmer.FitTwists |
| `heightLe_inv_ratio` | Rows.HeckeValueHeight | `B₀` | Selmer.FitTwists |
| `heightLe_inv_ratio` | Rows.HeckeValueHeight | `IsFitFamily` | Selmer.FitTwists |
| `heightLe_inv_ratio` | Rows.HeckeValueHeight | `IsFitFamily.coprime` | Selmer.FitTwists |
| `heightLe_inv_ratio` | Rows.HeckeValueHeight | `IsFitFamily.denominator_le` | Selmer.FitTwists |
| `heightLe_inv_ratio` | Rows.HeckeValueHeight | `IsFitFamily.height_le` | Selmer.FitTwists |
| `heightLe_inv_ratio` | Rows.HeckeValueHeight | `Pair.IsRamified` | Selmer.FitTwists |
| `heightLe_inv_ratio` | Rows.HeckeValueHeight | `Pair.IsRankOne` | Selmer.FitTwists |
| `heightLe_inv_ratio` | Rows.HeckeValueHeight | `RankOneIndex` | Selmer.FitTwists |
| `heightLe_inv_ratio` | Rows.HeckeValueHeight | `goodLift` | Selmer.FitTwists |
| `heightLe_inv_ratio` | Rows.HeckeValueHeight | `DenominatorLe` | Selmer.FitTwists |
| `heightLe_inv_ratio` | Rows.HeckeValueHeight | `DenominatorLe.rank_one_bound` | Selmer.RankOneDenominator |
| `heightLe_liftVolume_ratio` | Rows.LiftVolumeHeight | `AuxPair.IsTested` | Selmer.FitTwists |
| `heightLe_liftVolume_ratio` | Rows.LiftVolumeHeight | `B₀` | Selmer.FitTwists |
| `heightLe_liftVolume_ratio` | Rows.LiftVolumeHeight | `IsFitFamily` | Selmer.FitTwists |
| `heightLe_liftVolume_ratio` | Rows.LiftVolumeHeight | `IsFitFamily.coprime` | Selmer.FitTwists |
| `heightLe_liftVolume_ratio` | Rows.LiftVolumeHeight | `IsFitFamily.denominator_le` | Selmer.FitTwists |
| `heightLe_liftVolume_ratio` | Rows.LiftVolumeHeight | `Pair.IsRankOne` | Selmer.FitTwists |
| `heightLe_liftVolume_ratio` | Rows.LiftVolumeHeight | `RankOneIndex` | Selmer.FitTwists |
| `heightLe_liftVolume_ratio` | Rows.LiftVolumeHeight | `auxLift` | Selmer.FitTwists |
| `heightLe_liftVolume_ratio` | Rows.LiftVolumeHeight | `goodLift` | Selmer.FitTwists |
| `heightLe_liftVolume_ratio` | Rows.LiftVolumeHeight | `DenominatorLe` | Selmer.FitTwists |
| `heightLe_norm_trivialLift_sq` | Rows.Separation | `B₀` | Selmer.FitTwists |
| `heightLe_norm_trivialLift_sq` | Rows.Separation | `Pair.IsRankOne` | Selmer.FitTwists |
| `heightLe_norm_trivialLift_sq` | Rows.Separation | `RankOneIndex` | Selmer.FitTwists |
| `heightLe_volume_ratio_sq` | Endgame.LongForms | `B₀` | Selmer.FitTwists |
| `heightLe_volume_ratio_sq` | Endgame.LongForms | `IsFitFamily` | Selmer.FitTwists |
| `heightLe_volume_rows` | Endgame.LongForms | `IsFitFamily` | Selmer.FitTwists |
| `heightLe_volume_rows` | Endgame.LongForms | `IsFitFamily.coprime` | Selmer.FitTwists |
| `inner_auxLift` | Exchange.CharacterLiftNorm | `auxLift` | Selmer.FitTwists |
| `inner_auxLift` | Exchange.CharacterLiftNorm | `exists_theta_to_principalForms` | Selmer.FitTwists |
| `integral_forms_long` | Endgame.LongForms | `IsFitFamily` | Selmer.FitTwists |
| `integral_forms_long` | Endgame.LongForms | `exists_isFitFamily` | Selmer.FitTwistsExist |
| `isEigenform_of_hasHeckePolyAt` | GaloisRep.LabelUniqueness | `IsSplitOffLevel` | Selmer.FitTwists |
| `liftVolume` | Rows.RowVolume | `goodLift` | Selmer.FitTwists |
| `lifts_auxLift` | Exchange.CharacterLiftNorm | `auxLift` | Selmer.FitTwists |
| `lifts_auxLift` | Exchange.CharacterLiftNorm | `eigenPart` | Selmer.FitTwists |
| `lifts_auxLift` | Exchange.CharacterLiftNorm | `isSphericalWith_of_mem_eigenPart` | Selmer.FitTwists |
| `lineMultiplier_integral_and_small` | Rows.LineArithmetic | `B₀` | Selmer.FitTwists |
| `norm_det_compressedGramOp_arch_le` | Rows.LiftVolumeHeight | `AuxPair.IsTested` | Selmer.FitTwists |
| `norm_det_compressedGramOp_arch_le` | Rows.LiftVolumeHeight | `AuxPair.groupAlgAction` | Selmer.FitTwists |
| `norm_det_compressedGramOp_arch_le` | Rows.LiftVolumeHeight | `AuxPair.normSqAt_starProjection_le` | Selmer.FitTwists |
| `norm_det_compressedGramOp_arch_le` | Rows.LiftVolumeHeight | `auxLift` | Selmer.FitTwists |
| `norm_det_compressedGramOp_arch_le` | Rows.LiftVolumeHeight | `eigenPart` | Selmer.FitTwists |
| `norm_det_compressedGramOp_arch_le` | Rows.LiftVolumeHeight | `goodLift` | Selmer.FitTwists |
| `norm_det_compressedGramOp_arch_le` | Rows.LiftVolumeHeight | `frequently_isSplit_notMem_places` | Selmer.AptTuples |
| `norm_det_compressedGramOp_padic_le` | Rows.LiftVolumeHeight | `AuxPair.IsTested` | Selmer.FitTwists |
| `norm_det_compressedGramOp_padic_le` | Rows.LiftVolumeHeight | `DenominatorLe` | Selmer.FitTwists |
| `occurringLabels_subsingleton` | GaloisRep.LabelUniqueness | `IsSplitOffLevel` | Selmer.FitTwists |
| `occurringLabels_subsingleton` | GaloisRep.LabelUniqueness | `dvd_card_resField_sub_one` | Selmer.FitTwists |
| `occurringLabels_subsingleton` | GaloisRep.LabelUniqueness | `eigenPart` | Selmer.FitTwists |
| `occurringLabels_subsingleton` | GaloisRep.LabelUniqueness | `occurringLabels` | Selmer.FitTwists |
| `occurringLabels_subsingleton` | GaloisRep.LabelUniqueness | `instUnramCMFieldE` | Selmer.LevelPlacesChosen |
| `range_goodLift_le` | Rows.RowVolume | `AuxPair.groupAlgAction` | Selmer.FitTwists |
| `range_goodLift_le` | Rows.RowVolume | `auxLift` | Selmer.FitTwists |
| `range_goodLift_le` | Rows.RowVolume | `eigenPart` | Selmer.FitTwists |
| `range_goodLift_le` | Rows.RowVolume | `goodLift` | Selmer.FitTwists |
| `range_goodLift_le` | Rows.RowVolume | `iSup_eigenPart` | Selmer.FitTwists |
| `range_goodLift_le` | Rows.RowVolume | `principalRep_mem_eigenPart` | Selmer.FitTwists |
| `trace_heckeOnGood_eq` | Trace.GoodFormTransfer | `dvd_card_resField_sub_one` | Selmer.FitTwists |
| `trace_heckeOnGood_eq` | Trace.GoodFormTransfer | `eigenPart` | Selmer.FitTwists |
| `trace_heckeOnGood_eq` | Trace.GoodFormTransfer | `exists_hecke_proj_eigenPart` | Selmer.FitTwists |
| `trace_heckeOnGood_eq` | Trace.GoodFormTransfer | `finite_eigenPart` | Selmer.FitTwists |
| `trace_heckeOnGood_eq` | Trace.GoodFormTransfer | `heckeAlgebra` | Selmer.FitTwists |
| `trace_heckeOnGood_eq` | Trace.GoodFormTransfer | `heckeOnGood` | Selmer.FitTwists |
| `trace_heckeOnGood_eq` | Trace.GoodFormTransfer | `iSup_eigenPart` | Selmer.FitTwists |
| `trace_heckeOnGood_eq` | Trace.GoodFormTransfer | `occurringLabels` | Selmer.FitTwists |
| `trace_heckeOnGood_eq` | Trace.GoodFormTransfer | `principalRep_mem_eigenPart` | Selmer.FitTwists |
| `volume_iota_eq_prod_liftVolume` | Rows.RowVolume | `auxLift` | Selmer.FitTwists |
| `volume_iota_eq_prod_liftVolume` | Rows.RowVolume | `goodLift` | Selmer.FitTwists |
| `volume_iota_eq_prod_liftVolume` | Rows.RowVolume | `heckeAlgebra` | Selmer.FitTwists |
| `volume_iota_eq_prod_liftVolume` | Rows.RowVolume | `heckeOnGood` | Selmer.FitTwists |
| `cmSign_star` | Rows.Separation | `cmSign` | Selmer.DeterminantBound |
| `comparisonForm` | Rows.ComparisonForms | `B₀` | Selmer.FitTwists |
| `comparisonForm_apply` | Rows.ComparisonForms | `B₀` | Selmer.FitTwists |
| `comparisonForm_mem_integralForms` | Rows.ComparisonForms | `B₀` | Selmer.FitTwists |
| `exists_comparison_forms` | Rows.ComparisonForms | `AuxPair.IsTested` | Selmer.FitTwists |
| `exists_comparison_forms` | Rows.ComparisonForms | `AuxPair.groupAlgAction` | Selmer.FitTwists |
| `exists_comparison_forms` | Rows.ComparisonForms | `B₀` | Selmer.FitTwists |
| `exists_comparison_forms` | Rows.ComparisonForms | `auxLift` | Selmer.FitTwists |
| `exists_comparison_forms` | Rows.ComparisonForms | `goodLift` | Selmer.FitTwists |
| `inner_adjoint_comparisonForm` | Rows.ComparisonForms | `B₀` | Selmer.FitTwists |
| `inner_adjoint_comparisonForm` | Rows.ComparisonForms | `auxLift` | Selmer.FitTwists |
| `inner_adjoint_comparisonForm` | Rows.ComparisonForms | `goodLift` | Selmer.FitTwists |
| `isRowType_auxPair` | Rows.Separation | `IsRowType` | Selmer.DeterminantBound |
| `isRowType_auxPair` | Rows.Separation | `cmSign` | Selmer.DeterminantBound |
| `lineScale` | Rows.ComparisonForms | `B₀` | Selmer.FitTwists |
| `normSqAt_comparisonForm_le` | Rows.ComparisonForms | `B₀` | Selmer.FitTwists |
| `tableTheta_adjoint_eq_zero` | Rows.ComparisonForms | `AuxPair.groupAlgAction` | Selmer.FitTwists |
| `tableTheta_adjoint_eq_zero` | Rows.ComparisonForms | `AuxPair.innerAt_groupAlgAction` | Selmer.FitTwists |
| `tableTheta_adjoint_eq_zero` | Rows.ComparisonForms | `B₀` | Selmer.FitTwists |
| `tableTheta_adjoint_eq_zero` | Rows.ComparisonForms | `exists_theta_to_principalForms` | Selmer.FitTwists |
| `tableTheta_adjoint_eq_zero` | Rows.ComparisonForms | `goodLift` | Selmer.FitTwists |

- `AuxPair.IsTestForm`：Ξ is integral at every embedding ℂ → ℂ_l and tested (`AuxPair.IsTested`) by Y, the image of the idempotent with label X − 1 at each place of M, and Z = ker θ.
- `AuxPair.IsTested`：y is orthogonal to Z ∩ im e₀ ∩ ker H_w(X), X = `AuxPair.testValue` w, for every split place w off the chosen places, the places of the twist and their conjugates.
- `AuxPair.groupAlgAction`：The operator by which e₀, in the group algebra of ∏_{w ∈ M} GL_r(k_w), acts on forms on V through the representation `AuxPair.formAction`.
- `AuxPair.innerAt_formAction`：For every automorphism σ of ℂ, the pairing `LevelPlaces.LevelForm.innerAt` at σ on the forms `AuxPair.FormV` is invariant under the action `AuxPair.formAction` of the finite group ∏_{w ∈ M} GL_r(k_w), k_w the residue field: ⟨gx, gy⟩_σ = ⟨x,
- `AuxPair.innerAt_groupAlgAction`：A central idempotent e₀ of the group algebra of ∏_{w ∈ M} GL_r(k_w) acts on forms on V self-adjointly for the class sum metric at every σ: ⟨e₀x, y⟩_σ = ⟨x, e₀y⟩_σ.
- `AuxPair.normSqAt_starProjection_le`：Let e₀ be a central idempotent and Z a subspace of im e₀ killed by the Hecke polynomial H_w(X), X = `AuxPair.testValue` w, w split off the level.
- `AuxPair.theta_mul_eq_theta_formAction`：If k stabilises the standard lattice of W and has reduction s at the chosen places above g, then (θΞ)(gk) = θ(sΞ)(g) for every form Ξ on V and every adelic g.
- `B₀`：The budget for congruences B₀ = f·a·(log b)³/(mk), a = `Data.a`.
- `IsFitFamily`：Q_ι is prime to ℓ, and for 1 ≤ j ≤ m, at the twists ϑ_ι^j: 𝒵_j and the rank-one lines ℂΞ_p of index j have denominators ≤ rγ_ℓ, γ_ℓ with ∑γ_ℓ ≤ B₀; inverse ratios of ramified pairs have height ≤ x⁹⁹⁹.
- `IsFitFamily.coprime`：
- `IsFitFamily.denominator_le`：
- `IsFitFamily.height_le`：
- `IsSplitOffLevel`：w is a split place (w̄ ≠ w), and neither w nor w̄ is one of the chosen places over g.
- `Pair.IsRamified`：The pair p = (ν, z) is ramified: the tame part of ν is non-trivial exactly at the chosen places.
- `Pair.IsRankOne`：The pair p = (ν, z) is of rank one for j: m < z ≤ r, 1 ≤ j ≤ m, ν has tame part ω^j, and w_j + r − t ≤ c ≤ w_j, where −c is the weight of ν and w_j = `Data.w` j.
- `RankOneIndex`：An index set for U(2z): blocks of 12, 4, 4 and 2z − 20 indices, so of 2z elements when z ≥ 10.
- `auxLift`：The map θ_j^* from forms of parameter ς and principal level g on W_j to algebraic forms on V_j, adjoint to a map θ_j given by `exists_theta_to_principalForms`; 2ς = `Data.paramW`.
- `dvd_card_resField_sub_one`：
- `eigenPart`：The p-part: forms on V of principal level g on which each Hecke element `Data.heckeOperator` x acts by the scalar p(x).
- `exists_hecke_proj_eigenPart`：For a system q and finitely many other systems, one Hecke element is 1 on the q-part and 0 on the other parts, on all spaces V at once.
- `exists_theta_to_principalForms`：For each j there is a ℂ-linear map from the forms on V_j to the forms of principal level g on W_j which, when 1 ≤ j ≤ m, sends Ξ to the auxiliary theta lift θ_jΞ.
- `finite_eigenPart`：
- `goodLift`：The map θ_j^* for the twist ϑ (`Data.auxLift`), restricted to the good forms of parameter ς and principal level g on W_j, with values in forms on V_j.
- `heckeAlgebra`：The Hecke algebra away from g: the families of operators on level g forms of all spaces V given by one element of the group algebra of the elements of G_f trivial at the chosen places.
- `heckeOnGood`：The action of the Hecke algebra `Data.heckeAlgebra` on the good forms of V, the image of e₀, as a monoid homomorphism.
- `iSup_eigenPart`：If the space of forms on V of principal level g is finite-dimensional, it is the sum of its simultaneous Hecke eigenspaces, the p-parts.
- `isSphericalWith_of_mem_eigenPart`：If y has Hecke eigensystem p on V, w ≠ w̄ and neither w nor w̄ is a chosen place, then y is spherical at w and the Hecke polynomial at X acts on it by ∑_i (−X)^i q^{i(i−1)/2} p(w,i), q the norm of w.
- `occurringLabels`：The primitive labels c of degree the rank of V whose idempotent e_c, acting at the place x over g, does not kill the p-part of V.
- `principalRep_mem_eigenPart`：
- `DenominatorLe`：‖ι det⟨pr_Z y_a, pr_Z y'_b⟩‖ ≤ exp(rβ dim Z), r = rank W, for all families of dim Z forms with y_a integral at every embedding ℂ → ℂ_ℓ, y'_b integral at ι and satisfying `AuxPair.IsTested` for e₀ and Z^⊥.
- `DenominatorLe.rank_one_bound`：Let the line spanned by the lift `Y.trivialLift` from U(1) have denominator ≤ β at ι, and U(1) have trivial stabilisers and h' classes at principal level at the chosen places.
- `IsApt.isLabel_twistedLabel`：
- `IsRibetElement`：Ribet's element: β lies in S and some f ∈ S has fβ ∈ 𝒥; on 𝓧, β vanishes and f has no monomial properly dividing ∏X_j, whose coefficient at π is c.
- `IsRowType`：Jumps of a row, 1 ≤ r ≤ D.r, t ≤ D.t: each low (h₂/2 ≤ ｜u｜ ≤ h₂²) or within D.t of ∓w_j, one j ≤ m; at most rm/k per embedding with ｜u｜ ≤ 2h₂²; at most r negative at σ, σ̄ together.
- `IsTraceIdeal`：S contains the variables X_j and characteristic polynomial coefficients of u; 𝒥 contains the families p·tr u(g) and tr((u(τ_k) − 1)u(g)) − X_k·tr(((X − 1)ε_k)(u(φ_k))u(g)).
- `LValueData.inner_twistedCentralOp`：
- `LValueData.twistedCentralOp`：The operator on forms on V equal to `LValueData.centralRep` z multiplied by the value of the character `AuxPair.b` at det(1, z), for z in the finite adelic U(1).
- `LValueData.twistedCentralOp_kernelForm`：For a lift datum Y and z in U(1)(𝔸_f), the operator `LValueData.twistedCentralOp` at z⁻¹ carries the kernel form `LValueData.kernelForm` at g to the kernel form at gz.
- `LValueData.twistedCentralOp_trivialLift`：
- `cmSign`：Function of a complex embedding σ of E returning 1 if σ is the embedding the CM type chooses at its place, and −1 otherwise.
- `exists_isFitFamily`：All data D have m-fold twists ϑ_ι, one for each prime ℓ and isomorphism ι: ℂ ≅ ℚ̄_ℓ, such that the family (ϑ_ι^n) is fit (`Data.IsFitFamily`) for 1 ≤ n ≤ m.
- `frequently_isSplit_notMem_places`：
- `instUnramCMFieldE`：An embedding `E → ℚ(μ_cond) ⊆ ℚ̄`, fixed once and for all.
- `isApt_rank_one`：For a pair p = (ν, z) of rank one and a twist ϑ, the auxiliary pair of the lift of νϑ from U(1) to U(2z), with every label equal to X − 1, is apt for ϑ (`IsApt`).
- `twistedLabel`：The label c_i with its roots multiplied by the element of the residue field that labels the character ψ_w⁻¹, w the i-th chosen place of O and ψ the tame part of its character.

閉包が一番大きい入口 `exists_isFitFamily`（閉包 9385）への C からの道：`integral_forms_long` → `exists_isFitFamily`

合同・セルマーの New のフォルダ（C の閉包の中）：`Selmer.Corepresentable`（51）、`Selmer.FitTwists`（36）、`Selmer.AptTupleDefs`（32）、`Selmer.DeterminantBound`（22）、`Selmer.LevelPlacesChosen`（14）、`Selmer.AptTuples`（13）、`Selmer.ReciprocityLaw`（10）、`Selmer.HeckeStableSubspaces`（7）、`Selmer.TiltingLemma`（7）、`Selmer.RankOneDenominator`（6）

