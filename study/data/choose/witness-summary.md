# choose で作る定義：選ばれる存在定理の証明は構成的か

生成：`study/tools/choose_witness.lean`（両版で実行）と `study/tools/choose_summary.py`。材料は `decls.choose.tsv`（`choose_uses.lean`）。機械の分類で、細部は確かめていない。

存在定理の証明の項を、λ・let をはがしてたどる。自前の定理を呼ぶだけならその証明へ、`obtain`（`Exists.casesOn` など）なら取り出し元と取り出した後の処理の両方へ、`match` なら各枝へ進む。

分類：**構成的**＝`⟨値, 証明⟩` の値に choose が無い。**取り出した値から構成**＝別の存在定理から値を取り出し、それを使って値を作る（括弧は取り出し元の分類）。**構成：値に choose（で作る定義）**＝値の中に choose か、choose で作る別の定義がある。**任意の元（Nonempty）**＝空でない型から任意の元を選ぶだけ。**choose の性質**＝定義の中の補助の証明で、choose の性質そのもの。**仮定から**・**取り出した値の性質**＝存在が引数や取り出した値から来る。**Mathlib などの定理**＝道具が Mathlib の定理で止まった（存在定理とは限らない）。**場合分け・古典**＝`dite` や背理法。**要確認**＝道具で追えなかった。

## grh（New の choose の箇所 59）

| 分類 | 箇所 |
|---|---:|
| 取り出した値から構成 | 24 |
| 任意の元（Nonempty） | 8 |
| choose の性質 | 7 |
| その他（要確認） | 5 |
| 構成的 | 4 |
| 仮定から | 3 |
| 取り出した値の性質 | 2 |
| 構成：値に choose で作る定義 | 2 |
| 場合分け・古典（dite） | 2 |
| 構成：値に choose | 1 |
| Mathlib などの定理（MulChar.exists_mulChar_orderOf） | 1 |

| 定義 | 選ばれる定理 | 定理の閉包 | 分類 | 経路 |
|---|---|---:|---|---|
| `New.Data.besselForm` | `New.Data.exists_poincareAt_eq_poincareMap_comp` | 7365 | 取り出した値から構成（取り出し元：取り出した値の性質） | Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：構成的）））、New.Filling.Fits.exists_integral_poincareSeries_eq_period → Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：取り出した値の性質）、New.Filling. |
| `New.Data.besselPoint` | `New.Data.exists_poincareAt_eq_poincareMap_comp` | 7365 | 取り出した値から構成（取り出し元：取り出した値の性質） | Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：構成的）））、New.Filling.Fits.exists_integral_poincareSeries_eq_period → Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：取り出した値の性質）、New.Filling. |
| `New.Rows.twistFactor` | `New.Rows.exists_mul_firstFactorPairing_eq` | 6208 | 取り出した値から構成（取り出し元：取り出した値の性質） | Exists.casesOn［取り出し元：その他（要確認）、New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn］ → Exists.casesOn［取り出し元：取り出した値の性質］ |
| `New.Data.divisibilityError` | `New.Data.exists_err_gaugeLe_compositeLift` | 5829 | 構成的 |  |
| `New.Data.filling` | `New.Data.exists_besselSystem` | 5367 | 構成：値に choose で作る定義 | Exists.casesOn［取り出し元：構成的］ → Exists.casesOn［取り出し元：取り出した値の性質、New.Data.exists_unitary_schur_rep → Exists.casesOn［取り出し元：Mathlib などの定理（Matrix.PosDef.isStrictlyPositive）、Iff.mp］ → And.casesOn［取り出し元：取り出した値の性 |
| `New.Rows.firstFactorScale` | `New.Data.exists_isIntegralAndSmall_leftSideSeries` | 4418 | 取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：深すぎる）））））） | Exists.casesOn［取り出し元：構成的、New.Data.exists_isHomogeneousOverEntries_smul_stackedDetProdCoords］ → And.casesOn［取り出し元：取り出した値の性質］ → Exists.casesOn［取り出し元：取り出した値の性質］ → And.casesOn［取り出し元：取り出した値の性質］ → And.cases |
| `New.Data.rallisOperator` | `New.Data.exists_end_eq_liftSeries` | 3865 | その他（要確認） |  |
| `New.Data.subdiagEquiv` | `New.Data.gridSpace_subdiag` | 3194 | 取り出した値から構成（取り出し元：構成的） | Exists.casesOn［取り出し元：構成的、New.exists_equiv_comp_eq_of_negCount_eq］ |
| `New.Data.spaceY` | `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` | 3181 | 場合分け・古典（dite） |  |
| `New.Data.branching` | `New.Data.exists_isBranchingMap` | 3137 | 取り出した値から構成（取り出し元：仮定から） | Exists.casesOn［取り出し元：仮定から、New.exists_branching_matrix → Eq.ndrec］ → And.casesOn［取り出し元：取り出した値の性質］ → And.casesOn［取り出し元：取り出した値の性質］ |
| `New.Data.lastPathColumns` | `New.Data.exists_isLiftWeight_isHCParam` | 3058 | 取り出した値から構成（取り出し元：構成：値に choose） | Exists.casesOn［取り出し元：構成：値に choose、New.Exchange.exists_isHCParam_of_le］ → And.casesOn［取り出し元：取り出した値の性質］ |
| `New.Data.lastPathDetExp` | `New.Data.exists_isLiftWeight_isHCParam` | 3058 | 取り出した値から構成（取り出し元：構成：値に choose） | Exists.casesOn［取り出し元：構成：値に choose、New.Exchange.exists_isHCParam_of_le］ → And.casesOn［取り出し元：取り出した値の性質］ |
| `New.Data.scalingGenerator` | `New.Data.exists_isScalingAt_valuation_pow_iff` | 2892 | 取り出した値から構成（取り出し元：Mathlib などの定理（IsCyclic.exists_ofOrder_eq_natCard）） | Exists.casesOn［取り出し元：Mathlib などの定理（IsCyclic.exists_ofOrder_eq_natCard）、Iff.mp］ |
| `New.Data.chiMLocalRoot` | `New.Data.exists_mulChar_orderOf_eq_sq_of_isChosen` | 2868 | Mathlib などの定理（MulChar.exists_mulChar_orderOf） | Exists.casesOn［取り出し元：Mathlib などの定理（Ideal.IsPrime.mem_or_mem）、New.Data.exists_levelPrime_mem_of_isChosen → Iff.mpr］ |
| `New.Parameters.vacuumBoundConst` | `New.Parameters.exists_mul_vacElem_integral_bounded` | 2648 | 取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：Mathlib などの定理（IsCompact.bddAbove）））） | Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：Mathlib などの定理（IsCompact.bddAbove）））、New.Parameters.exists_norm_gal_torsion_value_le → Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：Mathlib などの定理（IsCompa |
| `New.Parameters.vacuumScale` | `New.Parameters.exists_mul_vacElem_integral_bounded` | 2648 | 取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：Mathlib などの定理（IsCompact.bddAbove）））） | Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：Mathlib などの定理（IsCompact.bddAbove）））、New.Parameters.exists_norm_gal_torsion_value_le → Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：Mathlib などの定理（IsCompa |
| `New.Filling.Fits.poincareMap` | `New.Filling.Fits.exists_levelSpace_tsum_cutBessel_eq` | 2175 | 取り出した値から構成（取り出し元：構成：取り出した値を使う） | Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：その他（要確認））、New.Filling.Fits.exists_tsum_enorm_cutBessel_le → Exists.casesOn［取り出し元：その他（要確認）、Exists.imp → New.Filling.exists_tsum_classCutoff_mul_prod_enorm_le］］ → E |
| `New.Filling.Fits.weylBesselEquiv` | `New.Filling.Fits.exists_weylBesselEquiv` | 1878 | その他（要確認） |  |
| `New.Lift.KummerChart.JumpLattice.coordRetract` | `New.Lift.KummerChart.JumpLattice.exists_coordRetract` | 914 | 構成的 | Eq.mpr |
| `New.Rows.pointLift` | `New.Rows.exists_isPointLift` | 902 | その他（要確認） |  |
| `New.Parameters.differentGenPhase` | `New.Parameters.exists_unit_mul_relDifferentGen_real` | 126 | 構成：値に choose |  |
| `New.Selmer.ofGalPlus` | `New.Selmer.exists_toGalPlus_eq_ite` | 46 | 場合分け・古典（dite） | Eq.mpr |
| `New.commonCosetSum` | `New.exists_linearMap_eq_sum_and_isCommonCosetRep` | 40 | 取り出した値から構成（取り出し元：その他（要確認）） | Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：Mathlib などの定理（LinearMap.dualMap_surjective_of_injective））、New.exists_linearMap_eq_sum → Exists.casesOn［取り出し元：Mathlib などの定理（LinearMap.dualMap_surjective_of_injecti |
| `New.commonCosetRep` | `New.exists_linearMap_eq_sum_and_isCommonCosetRep` | 40 | 取り出した値から構成（取り出し元：その他（要確認）） | Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：Mathlib などの定理（LinearMap.dualMap_surjective_of_injective））、New.exists_linearMap_eq_sum → Exists.casesOn［取り出し元：Mathlib などの定理（LinearMap.dualMap_surjective_of_injecti |
| `New.Filling.reducedIndicator` | `New.Filling.reducedIndicator._proof_1` | 0 | 任意の元（Nonempty） |  |
| `New.Parameters.cmCurve` | `New.Parameters.cmCurve._proof_1` | 0 | 取り出した値の性質 | New.QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal → Exists.casesOn［取り出し元：Mathlib などの定理（not_or_intro）、New.exists_mem_lattice_quadGen_mul_half_notMem → Eq.mp → Iff.mpr］ → And.casesOn［取り出し元：取り出 |
| `New.Filling.discriminant` | `New.Filling.discriminant._proof_2` | 0 | choose の性質 |  |
| `New.IsSplitLevel.lastRowColGL` | `New.IsSplitLevel.lastRowColGL._proof_1` | 0 | 構成的 | New.IsSplitLevel.exists_GL_last_col_and_row |
| `New.Data.chiZero` | `New.Data.chiZero._proof_1` | 0 | 取り出した値から構成（取り出し元：構成的） | New.Data.exists_char_hasWeight → New.AutChar.exists_hasWeight_of_prod_eq_one → Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：Mathlib などの定理（Module.Baer.extension_property_addMonoidHom）））、New.e |
| `New.Parameters.cmPeriod` | `New.Parameters.cmCurve._proof_1` | 0 | 取り出した値の性質 | New.QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal → Exists.casesOn［取り出し元：Mathlib などの定理（not_or_intro）、New.exists_mem_lattice_quadGen_mul_half_notMem → Eq.mp → Iff.mpr］ → And.casesOn［取り出し元：取り出 |
| `New.Parameters.cmPeriod` | `New.Parameters.cmPeriod._proof_1` | 0 | choose の性質 |  |
| `New.Filling.classCutoff` | `New.Filling.classCutoff._proof_2` | 0 | 取り出した値から構成（取り出し元：Mathlib などの定理（Fact.out）） | New.Filling.exists_cutoff_classUnipotent → Exists.casesOn［取り出し元：Mathlib などの定理（Fact.out）］ → And.casesOn［取り出し元：取り出した値の性質］ |
| `New.Data.besselForm` | `New.Data.besselForm._proof_1` | 0 | choose の性質 |  |
| `New.Parameters.vacuumScale` | `New.Parameters.vacuumScale._proof_1` | 0 | choose の性質 |  |
| `New.Data.chiM` | `New.Data.chiM._proof_1` | 0 | 取り出した値から構成（取り出し元：構成的） | New.Data.exists_char_hasWeight → New.AutChar.exists_hasWeight_of_prod_eq_one → Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：Mathlib などの定理（Module.Baer.extension_property_addMonoidHom）））、New.e |
| `New.diagonalWeight` | `New.diagonalWeight._proof_1` | 0 | 任意の元（Nonempty） | New.BasisTableau._proof_1 |
| `New.Data.gridDiagEquiv` | `New.Data.gridDiagEquiv._proof_1` | 0 | 構成的 | New.Data.exists_equiv_diagonal_signs → New.exists_equiv_comp_eq_of_negCount_eq |
| `New.Parameters.chowlaSelbergUnit` | `New.Parameters.chowlaSelbergUnit._proof_7` | 0 | その他（要確認） | New.CMLattice.chowla_selberg → Exists.casesOn［取り出し元：構成：値に choose、New.QuadField.exists_mk_eq_and_prod_eq_one］ → And.casesOn［取り出し元：取り出した値の性質］ |
| `New.Rows.glueLattice` | `New.Rows.glueLattice._proof_1` | 0 | 取り出した値から構成（取り出し元：構成的） | New.Rows.DividedSplitting.exists_isGlued → Exists.casesOn［取り出し元：取り出した値の性質、New.Rows.DividedSplitting.exists_divisor_assoc_stackOverGenScalar → Exists.casesOn［取り出し元：構成：値に choose］ → Eq.ndrec］ → Exists.ca |
| `New.Filling.cellRank` | `New.Filling.cellRank._proof_1` | 0 | 任意の元（Nonempty） |  |
| `New.Data.cutPoints` | `New.Data.cutPoints._proof_2` | 0 | 取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：Mathlib などの定理（Set.Finite.exists_finset））） | New.Data.exists_isStageCut → Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：構成的）、New.Grading.exists_finite_representatives → Exists.casesOn［取り出し元：構成的、Iff.mp］ → And.casesOn［取り出し元：取り出した値の性質］ → And.casesOn［取り出し元： |
| `New.fillingCharge` | `New.minorProd._proof_1` | 0 | 任意の元（Nonempty） | New.BasisTableau._proof_1 |
| `New.Seesaw.zeroTermFin` | `New.Seesaw.zeroTermFin._proof_16` | 0 | 取り出した値から構成（取り出し元：場合分け・古典（Decidable.byContradiction）） | New.Space.Splitting.exists_isAdapted_and_frame_eq → Exists.casesOn［取り出し元：場合分け・古典（Decidable.byContradiction）、New.sylvester_law_of_inertia］ |
| `New.Data.seesawConst` | `New.Data.seesawConst._proof_2` | 0 | 取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：その他（要確認））） | New.Data.seesaw_identity → Exists.casesOn［取り出し元：その他（要確認）、New.Data.exists_lowerChainUpTo_poincareAt_eq］ → Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：その他（要確認））、New.Data.exists_isAdmissibleCombination_seesawD |
| `New.minorProd` | `New.minorProd._proof_1` | 0 | 任意の元（Nonempty） | New.BasisTableau._proof_1 |
| `New.commonCosetRep` | `New.commonCosetRep._proof_1` | 0 | choose の性質 |  |
| `New.Filling.boxedPoints` | `New.Filling.boxedPoints._proof_1` | 0 | 任意の元（Nonempty） |  |
| `New.Data.lastPathBranching` | `New.Data.lastPathBranching._proof_2` | 0 | 仮定から | New.Exchange.exists_isBranchingPairing → Eq.ndrec |
| `New.Data.dualPairing` | `New.Data.dualPairing._proof_1` | 0 | 構成：値に choose で作る定義 | New.exists_isDualPairing_of_isHCParam → Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：取り出した値の性質）、New.exists_isDualIsometry → Exists.casesOn［取り出し元：構成的］ → Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：構成：値に choose）、New |
| `New.Floors.RealPlaceSizes.haarRatio` | `New.Floors.RealPlaceSizes.haarRatio._proof_2` | 0 | 取り出した値から構成（取り出し元：Mathlib などの定理（MeasureTheory.Measure.exists_subset_measure_lt_top）） | New.exists_eq_smul_haar → Exists.casesOn［取り出し元：Mathlib などの定理（MeasureTheory.Measure.exists_subset_measure_lt_top）］ → And.casesOn［取り出し元：取り出した値の性質］ → And.casesOn［取り出し元：取り出した値の性質］ → And.casesOn［取り出し元：取り出し |
| `New.columnDetProd` | `New.minorProd._proof_1` | 0 | 任意の元（Nonempty） | New.BasisTableau._proof_1 |
| `New.Selmer.localChart` | `New.Selmer.localChart._proof_3` | 0 | 仮定から | New.exists_inducesPlace → Eq.ndrec |
| `New.Selmer.localChart` | `New.Selmer.localChart._proof_1` | 0 | 取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：Mathlib などの定理（Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite））） | New.exists_comap_intQpBar_eq → Exists.casesOn［取り出し元：構成的、New.exists_rat_place_of_prime］ → And.casesOn［取り出し元：取り出した値の性質］ → And.casesOn［取り出し元：取り出した値の性質］ → Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：Mathlib などの |
| `New.Floors.Place.normFiberMeasure` | `New.Floors.Place.normFiberMeasure._proof_1` | 0 | 任意の元（Nonempty） |  |
| `New.DiscreteSeries.positionSum` | `New.DiscreteSeries.positionSum._proof_1` | 0 | 仮定から | Subtype.prop |
| `New.Rows.twistFactor` | `New.Rows.twistFactor._proof_1` | 0 | choose の性質 |  |
| `New.Selmer.oddClassBound` | `New.Selmer.oddClassBound._proof_3` | 0 | その他（要確認） | New.exists_length_shaOdd_le |
| `New.Data.lastPathDetExp` | `New.Data.lastPathDetExp._proof_1` | 0 | choose の性質 |  |
| `New.Data.shortRows` | `New.Data.shortRows._proof_6` | 0 | 取り出した値から構成（取り出し元：構成的） | New.Space.exists_short_basis_stdSpace → Exists.casesOn［取り出し元：構成的、New.Space.exists_short_basis → New.exists_GL_col_mem_of_span］ |

## grh-compact（New の choose の箇所 47）

| 分類 | 箇所 |
|---|---:|
| 構成：値に choose | 7 |
| 取り出した値の性質 | 5 |
| 取り出した値から構成 | 5 |
| 仮定から | 4 |
| Mathlib などの定理（IsCompact.bddAbove） | 2 |
| choose の性質 | 2 |
| Mathlib などの定理（Subgroup.pi_mem_of_mulSingle_mem） | 2 |
| その他（要確認） | 2 |
| 構成：取り出した値を使う | 2 |
| 場合分け・古典（dite） | 2 |
| Mathlib などの定理（of_eq_true） | 2 |
| 任意の元（Nonempty） | 2 |
| 構成的 | 2 |
| Mathlib などの定理（Prod.fst） | 1 |
| 場合分け・古典（Classical.byCases） | 1 |
| Mathlib などの定理（Fact.out） | 1 |
| Mathlib などの定理（Finset.induction_on'） | 1 |
| Mathlib などの定理（Submodule.span_eq_of_le） | 1 |
| 場合分け・古典（by_cases） | 1 |
| Mathlib などの定理（MulChar.exists_mulChar_orderOf） | 1 |
| Mathlib などの定理（IsAlgClosed.exists_pow_nat_eq） | 1 |

| 定義 | 選ばれる定理 | 定理の閉包 | 分類 | 経路 |
|---|---|---:|---|---|
| `Data.scaledInclusion` | `Data.seesaw` | 5573 | 構成：値に choose |  |
| `Data.enough_forms.match_1_1` | `Data.seesaw` | 5573 | 構成：値に choose |  |
| `Data.auxLift` | `Data.exists_theta_to_principalForms` | 3425 | 場合分け・古典（by_cases） |  |
| `Data.isGeneric_unfoldStage._f` | `Data.exists_besselSystem` | 3283 | 取り出した値の性質 | Exists.casesOn［取り出し元：構成的］ → Exists.casesOn［取り出し元：Mathlib などの定理（Equiv.surjective）、IsHCParam.exists_decrPosition_eq → Exists.imp］ → Exists.casesOn［取り出し元：構成的、exists_equiv_decrPosition → Exists.imp' → exi |
| `Data.filling` | `Data.exists_besselSystem` | 3283 | 取り出した値の性質 | Exists.casesOn［取り出し元：構成的］ → Exists.casesOn［取り出し元：Mathlib などの定理（Equiv.surjective）、IsHCParam.exists_decrPosition_eq → Exists.imp］ → Exists.casesOn［取り出し元：構成的、exists_equiv_decrPosition → Exists.imp' → exi |
| `lineScale` | `Data.lineMultiplier_integral_and_small` | 3042 | 取り出した値から構成（取り出し元：構成：値に choose） | Data.lineMultiplier_integral_and_small.match_1_1（match、枝 1） → Exists.casesOn［取り出し元：構成：値に choose で作る定義、exists_modKernel_integral_bound → Parameters.vacuumScale］ → And.casesOn［取り出し元：取り出した値の性質］ → Exists. |
| `ribet_columns.match_1_13` | `exists_inertia_eigenvalues` | 2557 | 場合分け・古典（Classical.byCases） |  |
| `Data.spaceY` | `Data.exists_spaceY` | 2002 | 場合分け・古典（dite） |  |
| `Data.filling_fits.match_1_7` | `Data.exists_spaceY` | 2002 | 場合分け・古典（dite） |  |
| `Data.centralGen` | `Data.exists_centralGen` | 1867 | 取り出した値から構成（取り出し元：Mathlib などの定理（IsCyclic.exists_ofOrder_eq_natCard）） | Exists.elim［取り出し元：Mathlib などの定理（IsCyclic.exists_ofOrder_eq_natCard）、Iff.mp］ |
| `Data.π` | `Data.exists_pi_mul_star` | 1835 | 取り出した値から構成（取り出し元：Mathlib などの定理（Nat.Prime.sq_add_sq）） | Exists.rec［取り出し元：Mathlib などの定理（Nat.Prime.sq_add_sq）］ → Data.exists_pi_mul_star.match_1_3（match、枝 1） → Exists.imp' → StablyUnram.exists_i_c₀ → StablyUnram.exists_i_c₀.match_1_1（match、枝 1） |
| `Data.ω` | `Data.exists_residue_char_of_order` | 1782 | Mathlib などの定理（MulChar.exists_mulChar_orderOf） |  |
| `Parameters.vacuumScale` | `Parameters.exists_isJetConjugate_generator` | 1742 | Mathlib などの定理（IsCompact.bddAbove） | Exists.elim［取り出し元：Mathlib などの定理（Lean.Grind.Order.lt_unsat_k）、isAlgebraic_of_padic → Exists.casesOn［取り出し元：Mathlib などの定理（Dense.exists_mem_open）］ → And.casesOn［取り出し元：取り出した値の性質］ → Eq.mpr → isAlgebraic_of_ |
| `Parameters.c` | `Parameters.exists_isJetConjugate_generator` | 1742 | Mathlib などの定理（IsCompact.bddAbove） | Exists.elim［取り出し元：Mathlib などの定理（Lean.Grind.Order.lt_unsat_k）、isAlgebraic_of_padic → Exists.casesOn［取り出し元：Mathlib などの定理（Dense.exists_mem_open）］ → And.casesOn［取り出し元：取り出した値の性質］ → Eq.mpr → isAlgebraic_of_ |
| `Filling.Fits.poincareMap` | `Filling.Fits.tsum_cutBessel_le` | 1094 | Mathlib などの定理（Prod.fst） | Exists.imp → And.left → And.left |
| `Lift.KummerChart.PairingSide.pointsOver_nonempty_of_killsCokernel.match_1_1` | `Lift.KummerChart.PairingSide.exists_lift_of_mem_liftIdeal` | 855 | 仮定から | Exists.imp' → Iff.mp |
| `Lift.KummerChart.JumpLattice.coordRetract` | `Lift.KummerChart.JumpLattice.exists_coordRetract` | 751 | Mathlib などの定理（Submodule.span_eq_of_le） | Eq.rec → Lift.KummerChart.JumpLattice.span_kisinLoc |
| `theta_pointForm.match_1_1` | `exists_reduceAt_mul_incl_eq` | 159 | Mathlib などの定理（Subgroup.pi_mem_of_mulSingle_mem） | Exists.imp → exists_reduceFamily_eq |
| `pointForm` | `exists_reduceAt_mul_incl_eq` | 159 | Mathlib などの定理（Subgroup.pi_mem_of_mulSingle_mem） | Exists.imp → exists_reduceFamily_eq |
| `Parameters.ϖ` | `Parameters.exists_unit_mul_relDifferentGen_real` | 118 | Mathlib などの定理（Finset.induction_on'） | Eq.mpr → Eq.mpr → Eq.mpr |
| `localSection_of_primitive.match_1_1` | `exists_common_coset_reps` | 44 | 構成：取り出した値を使う | exists_common_coset_reps.match_1_1（match、枝 1） |
| `localSection` | `exists_common_coset_reps` | 44 | 構成：取り出した値を使う | exists_common_coset_reps.match_1_1（match、枝 1） |
| `CMLattice.jet_theta_prod_integral.match_1_1` | `exists_isIsogeny_of_mul_mem_lattice` | 29 | Mathlib などの定理（of_eq_true） | Exists.imp' → IsAppellHumbert.le_dualLattice |
| `Parameters.vacuumScale` | `Parameters.vacuumScale._proof_9` | 0 | choose の性質 | And.left |
| `Parameters.cmCurve` | `Parameters.cmCurve._proof_1` | 0 | 取り出した値の性質 | QuadField.exists_latticeModule_eq_scaledIdeal → Exists.casesOn［取り出し元：Mathlib などの定理（mt）、Eq.mp］ → Exists.casesOn［取り出し元：Mathlib などの定理（IsSepClosed.exists_pow_nat_eq）］ → Exists.casesOn［取り出し元：Mathlib などの定理（ |
| `localChart` | `localChart._proof_2` | 0 | 仮定から | exists_inducesPlace → Eq.rec |
| `localChart` | `localChart._proof_1` | 0 | 取り出した値から構成（取り出し元：Mathlib などの定理（Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite）） | exists_comap_intQpBar_eq → Exists.rec［取り出し元：構成的、exists_rat_place_of_prime］ → exists_comap_intQpBar_eq.match_1_1（match、枝 1） → Exists.rec［取り出し元：Mathlib などの定理（Algebra.IsInvariant.exists_smul_of_under_eq_ |
| `Filling.Fits.poincareMap` | `Filling.Fits.poincareMap._proof_6` | 0 | その他（要確認） |  |
| `Data.χ` | `Data.χ._proof_1` | 0 | 構成：値に choose | Data.exists_char_hasWeight → AutChar.exists_hasWeight_of_prod_eq_one → Exists.elim［取り出し元：取り出した値から構成（取り出し元：Mathlib などの定理（Module.Baer.extension_property_addMonoidHom））、exists_monoidHom_extend → Exists.e |
| `Data.eq_zero_of_integral_fNatural_tableTheta.match_1_33` | `nablaBasis._proof_1` | 0 | 任意の元（Nonempty） | StdTableau._proof_1 |
| `rowBudget` | `rowBudget._proof_3` | 0 | その他（要確認） | exists_length_shaOdd_le |
| `Filling.classCutoff` | `Filling.classCutoff._proof_3` | 0 | 任意の元（Nonempty） |  |
| `Filling.classCutoff` | `Filling.classCutoff._proof_2` | 0 | Mathlib などの定理（Fact.out） | Filling.exists_cutoff_classUnip → Exists.imp |
| `Filling.Fits.weylBesselEquiv` | `Filling.Fits.weylBesselEquiv._proof_8` | 0 | 仮定から | Filling.IsBessel.equiv_schur → 射影 |
| `Parameters.Ω₀` | `Parameters.cmCurve._proof_1` | 0 | 取り出した値の性質 | QuadField.exists_latticeModule_eq_scaledIdeal → Exists.casesOn［取り出し元：Mathlib などの定理（mt）、Eq.mp］ → Exists.casesOn［取り出し元：Mathlib などの定理（IsSepClosed.exists_pow_nat_eq）］ → Exists.casesOn［取り出し元：Mathlib などの定理（ |
| `Parameters.Ω₀` | `Parameters.Ω₀._proof_1` | 0 | choose の性質 |  |
| `IsSplitLevel.fourierOp` | `IsSplitLevel.fourierOp._proof_3` | 0 | 構成的 | IsSplitLevel.exists_GL_last_col_and_row |
| `zeroTermFin` | `zeroTermFin._proof_14` | 0 | 取り出した値から構成（取り出し元：場合分け・古典（Decidable.byContradiction）） | Space.Splitting.exists_isAdapted_and_frame_eq → Exists.elim［取り出し元：場合分け・古典（Decidable.byContradiction）、sylvester_law_of_inertia］ |
| `Data.muFlat` | `Data.muFlat._proof_1` | 0 | 構成：値に choose | Data.exists_char_hasWeight → AutChar.exists_hasWeight_of_prod_eq_one → Exists.elim［取り出し元：取り出した値から構成（取り出し元：Mathlib などの定理（Module.Baer.extension_property_addMonoidHom））、exists_monoidHom_extend → Exists.e |
| `Data.N` | `Data.N._proof_5` | 0 | 仮定から | Data.exists_prime_window → 射影 |
| `Data.endWeightData` | `Data.endWeightData._proof_16` | 0 | 構成：値に choose | exists_isHCParam_of_le |
| `RealPlaceSizes.haarRatio` | `RealPlaceSizes.haarRatio._proof_2` | 0 | 構成：値に choose | exists_eq_smul_haar |
| `Data.endBranching` | `Data.endBranching._proof_4` | 0 | Mathlib などの定理（of_eq_true） | exists_branching_pairing → Eq.casesOn［取り出し元：Mathlib などの定理（OfNat.ofNat）］ |
| `Data.shortRows` | `Data.shortRows._proof_6` | 0 | 構成：値に choose | Space.exists_short_basis_stdSpace |
| `Data.branching` | `Data.branching._proof_2` | 0 | 取り出した値の性質 | exists_branching_matrix → Exists.casesOn［取り出し元：構成：値に choose で作る定義、PolyRep.exists_cyclic_lower_triangular → StdTableau］ → Eq.ndrec |
| `Data.gridDiagEquiv` | `Data.gridDiagEquiv._proof_1` | 0 | 構成的 | exists_equiv_of_card_neg |
| `Parameters.periodFactor` | `Parameters.periodFactor._proof_6` | 0 | Mathlib などの定理（IsAlgClosed.exists_pow_nat_eq） | CMLattice.chowla_selberg → Exists.imp |

## grh-snapshot（New の choose の箇所 36）

| 分類 | 箇所 |
|---|---:|
| 取り出した値から構成 | 16 |
| 任意の元（Nonempty） | 5 |
| その他（要確認） | 4 |
| choose の性質 | 3 |
| 取り出した値の性質 | 2 |
| 構成：値に choose で作る定義 | 2 |
| 仮定から | 2 |
| 場合分け・古典（dite） | 1 |
| Mathlib などの定理（MulChar.exists_mulChar_orderOf） | 1 |

| 定義 | 選ばれる定理 | 定理の閉包 | 分類 | 経路 |
|---|---|---:|---|---|
| `New.Data.besselForm` | `New.Data.exists_poincareAt_eq_poincareMap_comp` | 6815 | 取り出した値から構成（取り出し元：取り出した値の性質） | Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：構成的）））、New.Filling.Fits.exists_integral_poincareSeries_eq_period → Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：取り出した値の性質）、New.Filling. |
| `New.Data.besselPoint` | `New.Data.exists_poincareAt_eq_poincareMap_comp` | 6815 | 取り出した値から構成（取り出し元：取り出した値の性質） | Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：構成的）））、New.Filling.Fits.exists_integral_poincareSeries_eq_period → Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：取り出した値の性質）、New.Filling. |
| `New.Rows.twistFactor` | `New.Rows.exists_mul_firstFactorPairing_eq` | 6284 | 取り出した値から構成（取り出し元：取り出した値の性質） | Exists.casesOn［取り出し元：その他（要確認）、New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn］ → Exists.casesOn［取り出し元：取り出した値の性質］ |
| `New.Data.filling` | `New.Data.exists_besselSystem` | 4679 | 構成：値に choose で作る定義 | Exists.casesOn［取り出し元：構成的］ → Exists.casesOn［取り出し元：取り出した値の性質、New.Data.exists_unitary_schur_rep → Exists.casesOn［取り出し元：Mathlib などの定理（Matrix.PosDef.isStrictlyPositive）、Iff.mp］ → And.casesOn［取り出し元：取り出した値の性 |
| `New.Rows.firstFactorScale` | `New.Data.exists_isIntegralAndSmall_leftSideSeries` | 4496 | 取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：Mathlib などの定理（LinearMap.surjective_of_ne_zero）））））））） | And.casesOn［取り出し元：Mathlib などの定理（And.intro）、Eq.mp → Eq.mp → New.Data.stackedMinorDegreeAndDenominator_spec］ → And.casesOn［取り出し元：取り出した値の性質］ → And.casesOn［取り出し元：取り出した値の性質］ → And.casesOn［取り出し元：Mathlib などの |
| `New.Parameters.vacuumScale` | `New.Parameters.vacuumBoundConst_spec` | 2648 | 取り出した値から構成（取り出し元：取り出した値の性質） | Eq.mpr → Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：Mathlib などの定理（Eq.refl））、New.Parameters.exists_isThetaProduct_cmCurve → New.Parameters.exists_isThetaProduct → Exists.casesOn［取り出し元：Mathlib などの定理（Eq.refl） |
| `New.Data.spaceY` | `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` | 2554 | 場合分け・古典（dite） |  |
| `New.Data.branching` | `New.Data.exists_isBranchingMap` | 2415 | 取り出した値から構成（取り出し元：仮定から） | Exists.casesOn［取り出し元：仮定から、New.exists_branching_matrix → Eq.ndrec］ → And.casesOn［取り出し元：取り出した値の性質］ → And.casesOn［取り出し元：取り出した値の性質］ |
| `New.Data.chiMLocalRoot` | `New.Data.exists_mulChar_orderOf_eq_sq_of_isChosen` | 2138 | Mathlib などの定理（MulChar.exists_mulChar_orderOf） | Exists.casesOn［取り出し元：Mathlib などの定理（Ideal.IsPrime.mem_or_mem）、New.Data.exists_levelPrime_mem_of_isChosen → Iff.mpr］ |
| `New.Filling.Fits.weylBesselEquiv` | `New.Filling.Fits.exists_weylBesselEquiv` | 1516 | その他（要確認） |  |
| `New.Rows.pointLift` | `New.Rows.exists_isPointLift` | 902 | その他（要確認） |  |
| `New.commonCosetRep` | `New.exists_isCommonCosetRep` | 38 | その他（要確認） |  |
| `New.Parameters.cmCurve` | `New.Parameters.cmCurve._proof_1` | 0 | 取り出した値の性質 | New.QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal → Exists.casesOn［取り出し元：Mathlib などの定理（not_or_intro）、New.exists_mem_lattice_quadGen_mul_half_notMem → Eq.mp → Iff.mpr］ → And.casesOn［取り出し元：取り出 |
| `New.Data.chiZero` | `New.Data.chiZero._proof_1` | 0 | 取り出した値から構成（取り出し元：構成的） | New.Data.exists_char_hasWeight → New.AutChar.exists_hasWeight_of_prod_eq_one → Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：Mathlib などの定理（Module.Baer.extension_property_addMonoidHom）））、New.e |
| `New.Parameters.cmPeriod` | `New.Parameters.cmCurve._proof_1` | 0 | 取り出した値の性質 | New.QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal → Exists.casesOn［取り出し元：Mathlib などの定理（not_or_intro）、New.exists_mem_lattice_quadGen_mul_half_notMem → Eq.mp → Iff.mpr］ → And.casesOn［取り出し元：取り出 |
| `New.Parameters.cmPeriod` | `New.Parameters.cmPeriod._proof_1` | 0 | choose の性質 |  |
| `New.Filling.classCutoff` | `New.Filling.classCutoff._proof_2` | 0 | 取り出した値から構成（取り出し元：Mathlib などの定理（Fact.out）） | New.Filling.exists_cutoff_classUnipotent → Exists.casesOn［取り出し元：Mathlib などの定理（Fact.out）］ → And.casesOn［取り出し元：取り出した値の性質］ |
| `New.Data.besselForm` | `New.Data.besselForm._proof_1` | 0 | choose の性質 |  |
| `New.commonCosetSum` | `New.commonCosetSum._proof_2` | 0 | 取り出した値から構成（取り出し元：Mathlib などの定理（LinearMap.dualMap_surjective_of_injective）） | New.exists_linearMap_eq_sum → Exists.casesOn［取り出し元：Mathlib などの定理（LinearMap.dualMap_surjective_of_injective）］ |
| `New.Data.chiM` | `New.Data.chiM._proof_1` | 0 | 取り出した値から構成（取り出し元：構成的） | New.Data.exists_char_hasWeight → New.AutChar.exists_hasWeight_of_prod_eq_one → Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：Mathlib などの定理（Module.Baer.extension_property_addMonoidHom）））、New.e |
| `New.diagonalWeight` | `New.diagonalWeight._proof_1` | 0 | 任意の元（Nonempty） | New.BasisTableau._proof_1 |
| `New.Parameters.chowlaSelbergUnit` | `New.Parameters.chowlaSelbergUnit._proof_7` | 0 | その他（要確認） | New.CMLattice.chowla_selberg → Exists.casesOn［取り出し元：構成：値に choose、New.QuadField.exists_mk_eq_and_prod_eq_one］ → And.casesOn［取り出し元：取り出した値の性質］ |
| `New.Rows.glueLattice` | `New.Rows.glueLattice._proof_1` | 0 | 取り出した値から構成（取り出し元：Mathlib などの定理（Equiv.Perm.exists_extending_pair）） | New.Rows.DividedSplitting.exists_isGlued → Exists.casesOn［取り出し元：取り出した値の性質、New.Rows.DividedSplitting.exists_divisor_assoc_stackOverGenScalar → Exists.casesOn［取り出し元：構成：値に choose］ → Eq.ndrec］ → Exists.ca |
| `New.Data.cutPoints` | `New.Data.cutPoints._proof_2` | 0 | 取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：Mathlib などの定理（Set.Finite.exists_finset））） | New.Data.exists_isStageCut → Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：構成的）、New.Grading.exists_finite_representatives → Exists.casesOn［取り出し元：構成的、Iff.mp］ → And.casesOn［取り出し元：取り出した値の性質］ → And.casesOn［取り出し元： |
| `New.fillingCharge` | `New.minorProd._proof_1` | 0 | 任意の元（Nonempty） | New.BasisTableau._proof_1 |
| `New.Seesaw.zeroTermFin` | `New.Seesaw.zeroTermFin._proof_16` | 0 | 取り出した値から構成（取り出し元：場合分け・古典（Decidable.byContradiction）） | New.Space.Splitting.exists_isAdapted_and_frame_eq → Exists.casesOn［取り出し元：場合分け・古典（Decidable.byContradiction）、New.sylvester_law_of_inertia］ |
| `New.Data.seesawConst` | `New.Data.seesawConst._proof_7` | 0 | 取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：その他（要確認））） | New.Data.seesaw_identity → Exists.casesOn［取り出し元：その他（要確認）、New.Data.exists_lowerChainUpTo_poincareAt_eq］ → Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：その他（要確認））、New.Data.exists_isAdmissibleCombination_seesawD |
| `New.minorProd` | `New.minorProd._proof_1` | 0 | 任意の元（Nonempty） | New.BasisTableau._proof_1 |
| `New.Data.lastPathBranching` | `New.Data.lastPathBranching._proof_2` | 0 | 仮定から | New.Exchange.exists_isBranchingPairing → Eq.ndrec |
| `New.Data.dualPairing` | `New.Data.dualPairing._proof_1` | 0 | 構成：値に choose で作る定義 | New.exists_isDualPairing_of_isHCParam → Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：取り出した値の性質）、New.exists_isDualIsometry → Exists.casesOn［取り出し元：構成的］ → Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：構成：値に choose）、New |
| `New.columnDetProd` | `New.minorProd._proof_1` | 0 | 任意の元（Nonempty） | New.BasisTableau._proof_1 |
| `New.Selmer.localChart` | `New.Selmer.localChart._proof_3` | 0 | 仮定から | New.exists_inducesPlace → Eq.ndrec |
| `New.Selmer.localChart` | `New.Selmer.localChart._proof_1` | 0 | 取り出した値から構成（取り出し元：取り出した値から構成（取り出し元：Mathlib などの定理（Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite））） | New.exists_comap_intQpBar_eq → Exists.casesOn［取り出し元：構成的、New.exists_rat_place_of_prime］ → And.casesOn［取り出し元：取り出した値の性質］ → And.casesOn［取り出し元：取り出した値の性質］ → Exists.casesOn［取り出し元：取り出した値から構成（取り出し元：Mathlib などの |
| `New.Floors.Place.normFiberMeasure` | `New.Floors.Place.normFiberMeasure._proof_1` | 0 | 任意の元（Nonempty） |  |
| `New.Rows.twistFactor` | `New.Rows.twistFactor._proof_1` | 0 | choose の性質 |  |
| `New.Data.shortRows` | `New.Data.shortRows._proof_6` | 0 | 取り出した値から構成（取り出し元：構成的） | New.Space.exists_short_basis_stdSpace → Exists.casesOn［取り出し元：構成的、New.Space.exists_short_basis → New.exists_GL_col_mem_of_span］ |

