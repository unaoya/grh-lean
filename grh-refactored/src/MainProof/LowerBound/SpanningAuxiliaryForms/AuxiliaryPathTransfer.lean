module

public import MainProof.LowerBound.SpanningAuxiliaryForms.LowerChainPairings
public import KeyTheorems.ChainVolume.PeriodAssembly.TerminalRowPeriodAssembly
public import KeyTheorems.ChainVolume.GridPaths.BlockInsertionWeights
public import KeyTheorems.ChainVolume.PeriodAssembly.FirstToLastPeriodTransfer
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.Sizes.Weights
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.GridInterlacing
public import MainProof.LowerBound.SpanningAuxiliaryForms.GridInterlacing
public import MainProof.LowerBound.SpanningAuxiliaryForms.Parameters
public import MainProof.Data.Defs
public import MainProof.Data.GridNodes
public import MainProof.Data.GridPathData
public import MainProof.LowerBound.SpanningAuxiliaryForms.GridNodes
public import MainProof.LowerBound.SpanningAuxiliaryForms.GridPathData

/-! # AuxiliaryPathTransfer -/

section AuxiliaryPathTransfer

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift ChainVolume GoodTwists

@[expose] public section

open Selmer

open ThetaLift.Rows

open ThetaLift.Rows

open ThetaLift.Rows

open GoodTwists

noncomputable section

namespace ThetaLift

open NumberField Space Matrix Fintype

end ThetaLift

namespace AdmissibleData

open Real Matrix Fintype Submodule LevelPlaces.LevelForm Space Rows Finset Function Modulus

variable {P : Parameters} (D : AdmissibleData P)

/-- The nonzero powers of `D.chiMLocal` up to absolute value `8 * D.m` have support exactly
the chosen places, and `D.chiM` has weight zero. -/
lemma chiM_hasWeightZeroAndPowerTameSupport (D : AdmissibleData P) :
    HasWeightZeroAndPowerTameSupport D.chiM D.chiMLocal {w | D.IsChosen w}
      {n : ℤ | n ≠ 0 ∧ n.natAbs ≤ 8 * D.m} :=
  ⟨D.chiM_hasWeight, fun _ hw ↦ D.chiMLocal_eq_one_of_not_isChosen hw,
    fun n hn ↦ D.chiMLocal_zpow_ne_one_iff_isChosen n hn.1 hn.2⟩

/-- The powers used by a pair of turns have the prescribed tame support. -/
lemma chiM_hasTurnPowerTameSupport (D : AdmissibleData P) :
    HasWeightZeroAndPowerTameSupport D.chiM D.chiMLocal {w | D.IsChosen w}
      {n | ∃ i j : ℕ, i < D.m ∧ j < D.m ∧ n = (i + 1 + (j + 1) : ℤ)} :=
  D.chiM_hasWeightZeroAndPowerTameSupport.turnPowers_of_two_mul_le (m := D.m) (by omega)

/-- The size of the repeated block is bounded by the half-gap. -/
lemma t_le_halfGap (D : AdmissibleData P) : D.t ≤ D.halfGap := by
  have h := D.k_add_t_add_one_le_halfGap
  omega

/-- Separation of consecutive row nodes for a step in the row direction. -/
private lemma gridUp_separation (z : Bool) {i j : ℕ} (hi : i < D.m) (hj : j ≤ D.m) :
    500 * (card (GridNodeIndex D.RowIndex D.t z i j) + card (GridNodeIndex D.RowIndex D.t z (i + 1) j)) ^ 3 ≤
      2 * D.halfGap - D.t - 2 := by
  simpa only [gap, card_gridIndex, card_gridNodeIndex, D.card_rowIndex] using
    D.mul_card_gridIndex_add_pow_three_le (z := z) (i := i) (j := j) (i' := i + 1) (j' := j)
      hi.le hj (Nat.succ_le_of_lt hi) hj

/-- The columns `D.lastPathColumns z` and the determinant exponents
from the upper weights fit every edge and every node of the last row. -/
lemma lastPathWeights (D : AdmissibleData P) (z : Bool) :
    let n j := D.GridIndex z j D.m
    let upper j := D.gridWeight z j (n (j + 1))
    let e j := liftSourceDetExp (n j) (D.lastPathColumns z) (upper j)
    (∀ j, IsLiftWeight (n j) (n (j + 1)) (D.lastPathColumns z) (upper j) (e j)) ∧
    (∀ j, D.gridWeight z j (n j) = e (j + 1)) ∧
    ∀ j ≤ D.m, IsHCParam (D.lastPathColumns z) (e j) (-D.gridParam z 0 j D.m) :=
  ThetaLift.lastPathWeights_of_gridStages (n := fun j ↦ D.GridIndex z j D.m)
    (s := D.gridSigns z 0 0 D.m) z D.t D.gap D.m
    (fun j ↦ D.liftWeight (j + 1))
    (fun j ↦ -(D.gridParam z 0 j D.m))
    D.t_odd.pos D.nat_le_of_hasLogBound (fun j ↦ by
      simp only [card_gridIndex]
      ring)
    (by
      have h_half := D.k_add_t_add_one_le_halfGap
      have h_gap : D.gap = 2 * D.halfGap := rfl
      have h_z := z.toNat_le
      omega)
    (fun j τ ↦ D.liftWeight_succ (j + 1) τ)
    (fun w ↦ (D.hasGap_gridParam w z 0 0 D.m).neg)
    (fun j hj ↦ by
      have h_insert : ParamsCorrespond (D.gridWeight z j (D.GridIndex z j D.m))
          (D.gridWeight z j (D.GridIndex z (j + 1) D.m))
          (-D.gridParam z 0 j D.m) (-D.gridParam z 0 (j + 1) D.m)
          (D.gridSigns z 0 j D.m) (D.gridSigns z 0 (j + 1) D.m) :=
        ThetaLift.paramsCorrespond_grid_insert_up (i := j) (j := D.m)
          D.basisNumber z D.weight D.k_pos D.k_add_t_add_one_le_halfGap D.r_add_one D.r_odd D.t_odd
          hj le_rfl (D.gridUp_separation z (by omega) le_rfl)
      simpa [gridSigns_eq_one] using! h_insert)

/-- The source character at a last-row edge has the target exponent of the lift. -/
lemma lastPathSourceChar_hasWeight
    (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) (z : Bool) (i : ℕ) :
    (gridChar ϑ z i (D.GridIndex z i D.m)).HasWeight
      (liftSourceDetExp (D.GridIndex z (i + 1) D.m) (D.lastPathColumns z)
        (D.gridWeight z (i + 1) (D.GridIndex z (i + 2) D.m)))
      (gridLiftTamePart D.chiMLocal ϑ.tamePart z i) := by
  have h_weight : D.gridWeight z i (D.GridIndex z i D.m) =
      liftSourceDetExp (D.GridIndex z (i + 1) D.m) (D.lastPathColumns z)
        (D.gridWeight z (i + 1) (D.GridIndex z (i + 2) D.m)) :=
    (D.lastPathWeights z).2.1 i
  rw [← h_weight]
  exact gridChar_hasWeight ϑ z i (D.GridIndex z i D.m)

/-- The theta kernel for an edge along either terminal row. -/
noncomputable abbrev lastPathKernel (D : AdmissibleData P)
    (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) (z : Bool) (j : ℕ) :=
  ThetaLift.thetaKernel ((D.lastPathWeights z).1 j) (1 * P.jetScale D.towerExp)
    (lastPathSourceChar_hasWeight (D := D) ϑ z j)
    (gridChar_hasWeight ϑ z j (D.GridIndex z (j + 1) D.m))
    (gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ) (reduceToTriangle ϑ true) (z, j, D.m))

/-- The determinant exponent at the source of an edge of the last path. -/
noncomputable abbrev lastPathDetExp (z : Bool) (j : ℕ) :=
  liftSourceDetExp (D.GridIndex z j D.m) (D.lastPathColumns z)
    (D.gridWeight z j (D.GridIndex z (j + 1) D.m))

/-- `D.lastPathTerminalPeriod x` is the terminal branching class period
divided by the residue general linear group order at the first lower node. -/
noncomputable abbrev lastPathTerminalPeriod (D : AdmissibleData P) (x : D.PeriodTriple) : ℂ :=
  letI := D.isStd_gridSpace_last
  ThetaLift.lastPathBranchingClassPeriod (ι := D.NodeIndex) (m := D.m)
    (κ := D.lastPathColumns)
    (e := lastPathDetExp (D := D))
    (l := D.gridParam false 0 D.m D.m) (gridModulus x.1)
    (reduceToTriangle x.1 true) (P.vacuumScale D.towerExp) (D.lastPathTransformedDatum x.1)
    (D.gridDiagEquiv D.m) ((D.lastPathWeights false).2.2 D.m le_rfl)
    (D.lastPathKernel x.1)
    (fun z ↦ (D.gridSpace 0 z 0 D.m).toAlgForm ((D.lastPathWeights z).2.2 0 zero_le)
      (z.rec x.2.1 x.2.2)) /
    card (GL (D.GridIndex false 0 D.m) (D.triangleModulus false x.1).ResidueRing)

/-- The same grid transfer gives the support of the last-path datum and the
first-path period identity at the restriction point. -/
lemma exists_firstPathPeriodTransfer_with_lastPathDatum (D : AdmissibleData P) :
  D.HasLastPathDatum ∧
  ∃ c : ClassField.MFoldTwist D.E (D.M * D.N) D.m → ℂˣ,
    ClassField.HasAbsUpToSomeNormPower (fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ ϑ.normQ) (fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ c ϑ)
      (∏ i ∈ range D.m, ∏ j ∈ range D.m, ThetaLift.turnRatio (levelModulus := D.M * D.N) (m := D.m) D.chiZero D.chiM D.gap {w | w.Divides D.piM} D.t i j) ∧
    ∃ β : ℂ,
      ThetaLift.IsFirstPathPeriodTransfer
        (fun x : D.PeriodTriple ↦ gridPeriod (.first D.m) D.firstPathInitialDatum D.gridStationaryRestrictionPoint x)
        D.lastPathTerminalPeriod
        (fun x ↦ x.1) c β := by
  let isStdLast := D.isStd_gridSpace_last
  let columnsOfLastPath := D.lastPathColumns
  let pathWeights := D.lastPathWeights
  let Ψ := D.lastPathTransformedDatum
  let g := D.gridStationaryRestrictionPoint
  let terminalPeriod := D.lastPathTerminalPeriod
  let chosen := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime
  let : Nonempty ((i : Fin 2) × FinPlace.AbovePrimeDividing D.piM (D.levelPrime i)) :=
    D.levelPlacesChosenIndexNonempty ClassField.TameChar.one
  let matching := D.gridSubdiagonalMatching
  have h_sign (i : ℕ) := orderedGridSubdiagonalMatching_spec D.basisNumber D.k D.t D.m
    D.r_add_one D.t_odd i
  obtain ⟨h_datum, c, hc, h_back⟩ := ThetaLift.exists_firstLastPathGridTransfer_of_diagonalSpaces
    (t := D.t) (finalRank := columnStageRank D.k D.t D.m)
    (halfGap := D.halfGap) (depth := D.natB)
    D.basisNumber (D.gridSpace 0)
    (fun z i j ↦ ThetaLift.Exchange.kernelPair (D.gridParam z 0 i j) (D.gridSigns z 0 i j))
    chosen (fun ϑ ↦ (D.levelPlaces ϑ.toTameChar).apart) D.b D.chiZero_hasWeight
    (by
      rw [D.range_chosenPlace]
      refine D.chiM_hasTurnPowerTameSupport.mono_powers ?_
      rintro n ⟨a, b, hab, hb, rfl⟩
      exact ⟨a, b, hab.trans_lt hb, hb, rfl⟩)
    D.t_odd.pos D.t_le_halfGap
    (fun i hi v ↦ D.liftWeight_le_two_mul_b (j := i) (by omega) v) D.negCount_gridSigns
    (by have := D.r_add_one; have := D.k_pos; omega) D.r_odd
    (fun z i j hi hj ↦ D.card_gridIndex_le (z := z) hi hj) D.nat_le_of_hasLogBound
    matching D.gridDiagEquiv
    (fun j ↦ ⟨h_sign j, ThetaLift.gridNodeSpace_subdiagonal_eq_reindex (ι := D.GridIndex) D.gridSigns D.spaceY
      (fun _ _ ↦ rfl) (D.gridSpace 0 true 0 0) j (matching j).symm (h_sign j)⟩)
    (fun i hi ↦ ⟨D.sumElim_gridSigns_comp_gridDiagEquiv_symm hi,
      ThetaLift.gridNodeSpace_diagonal_eq_sum (ι := D.GridIndex) D.gridSigns D.spaceY
        (fun _ _ ↦ rfl) i hi D.gridDiagEquiv (fun _ h ↦ D.sumElim_gridSigns_comp_gridDiagEquiv_symm h)⟩)
    (fun i hi ↦ isConjKernelPair_gridKernel ⟨hi, hi⟩)
    (fun z i j ↦ D.gridHarmonic 0 false (!z) j z i j i (j + 1))
    (fun z i j ↦ D.gridHarmonic 0 true z i z i j (i + 1) j)
    (fun z _ _ hi hj ↦ isEdgeFamily_grid_down (D := D) z hi hj)
    (fun z i j hi hj ↦ ThetaLift.isEdgeFamily_grid_insert_up (i := i) (j := j)
      D.basisNumber z D.chiZero_hasWeight D.chiM_hasWeight
      (fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ ϑ.toTameChar)
      D.k_pos D.k_add_t_add_one_le_halfGap D.r_add_one D.r_odd D.t_odd hi hj
      (D.gridUp_separation z (by omega) hj))
  rw [D.range_chosenPlace] at hc
  let expAt := lastPathDetExp (D := D)
  let param (z : Bool) (i : ℕ) := -(D.gridParam z 0 i D.m)
  let harmonic (z : Bool) (i : ℕ) := harmonicThetaLiftCoeff (columnsOfLastPath z) (expAt z (i + 1))
    (fun τ : D.Φ ↦ gridWeightAt z (Fintype.card (D.GridIndex z (i + 1) D.m))
      (D.liftWeight (i + 1) τ))
    (param z i) (param z (i + 1)) (1 * P.jetScale D.towerExp)
  let reference (z : Bool) (i : ℕ) := gridNodeResidueLevel (ι := D.NodeIndex)
    (reduceToTriangle (D := D) 1 true) (z, i, D.m)
  let rowCoeff (z : Bool) := ThetaLift.lastPathLiftCoeff (fun i ↦ D.GridIndex z i D.m) (P.vacuumScale D.towerExp)
    (harmonic z) (reference z) D.m
  let branch (g : GInf D.E (D.gridSigns true 0 D.m D.m)) : ℂ := branchingPairingPeriodFactor (D.gridDiagEquiv D.m) (columnsOfLastPath true)
    (expAt true D.m) (D.gridParam false 0 D.m D.m) (-(D.gridParam true 0 D.m D.m))
    (D.gridSigns_eq_one le_rfl ▸ g)
  have h_last (g : GInf D.E (D.gridSigns true 0 D.m D.m)) (x : D.PeriodTriple) :
      gridPeriod (.last D.m) Ψ g x = ThetaLift.lastPathProportionalFactor
        (D.triangleModulus false 1) (D.gridModulus 1) (D.Y D.m)
        (reference true 0) (reference true D.m) (branch g) rowCoeff * terminalPeriod x := by
    as_aux_lemma =>
      obtain ⟨ϑ, y, φ⟩ := x
      let level (z : Bool) (i : ℕ) := gridNodeLevel (ι := D.NodeIndex)
        (gridModulus ϑ) (reduceToTriangle ϑ true) (z, i, D.m)
      let algebraicChain (z : Bool) (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex)
          (F : D.GridForm z 0 D.m) :=
        chain (D.lastPathKernel ϑ z) (fun i ↦ gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus ϑ)
          (P.vacuumScale D.towerExp) S (rowEdge z i D.m)) D.m
          ((D.gridSpace 0 z 0 D.m).toAlgForm ((pathWeights z).2.2 0 zero_le) F)
      have hc (z : Bool) (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex)
          (F : D.GridForm z 0 D.m) :
          ((GridPath.row D.m D.m).formMap S z (D.gridSpace 0 z)
            (fun a i ↦ ThetaLift.Exchange.kernelPair (D.gridParam z 0 a i) (D.gridSigns z 0 a i) true)
            (fun a i ↦ transposedMove (D := D) (ϑ := ϑ) (z := z) (a := a) (b := i))
            (fun a i ↦ liftMove (D := D) (ϑ := ϑ) (z := z) (a := a) (b := i)) F).val =
            ofAlgForm (param z D.m) (D.gridSigns z 0 D.m D.m)
              ((rowCoeff z * gridNodeResidueLevelIndex (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, D.m, D.m) /
                gridNodeResidueLevelIndex (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m)) •
                algebraicChain z S F) := by
        exact GridPath.row_formMap_eq_ofAlgForm_smul_chain_of_vacuumDatum (ι := D.NodeIndex)
          (sign := fun z a i ↦ D.gridSigns z 0 a i) (κ := columnsOfLastPath z) (e := expAt z) (l := param z)
          (gridModulus_ideal_le_triangleModulus_ideal ϑ true)
          (gridModulus_ideal_le_triangleModulus_ideal (D := D) 1 true)
          D.m D.m S z (D.gridSpace 0 z)
          (fun a i ↦ ThetaLift.Exchange.kernelPair (D.gridParam z 0 a i) (D.gridSigns z 0 a i) true)
          (fun a i ↦ transposedMove (D := D) (ϑ := ϑ) (z := z) (a := a) (b := i))
          (fun i _ ↦ gridChar ϑ z i)
          (fun i b ↦ D.gridHarmonic 0 true z i z i b (i + 1) b)
          (lastPathSourceChar_hasWeight (D := D) ϑ z) (fun i ↦ gridChar_hasWeight ϑ z i (D.GridIndex z (i + 1) D.m))
          ((pathWeights z).1) (isStdLast z) ((pathWeights z).2.2)
          (P.vacuumScale D.towerExp) (P.vacuumScale_ne_zero D.towerExp) (1 * P.jetScale D.towerExp) (by simp)
          (fun i _ ↦ by
            have h_weight : D.gridWeight z i (D.GridIndex z i D.m) = expAt z (i + 1) :=
              (pathWeights z).2.1 i
            rw [AdmissibleData.gridHarmonic, h_weight])
          (fun i hi ↦
            ((ThetaLift.isEdgeFamily_grid_insert_up (i := i) (j := D.m)
              D.basisNumber z D.chiZero_hasWeight D.chiM_hasWeight
              (fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ ϑ.toTameChar)
              D.k_pos D.k_add_t_add_one_le_halfGap D.r_add_one D.r_odd D.t_odd (by omega) le_rfl
              (D.gridUp_separation z hi le_rfl)).isArrow_modDatum
              (i := ϑ) (S := D.gridSpace 0 z i D.m) (T := D.gridSpace 0 z (i + 1) D.m)
              (Ψ := Pi.single (S (rowEdge z i D.m)) 1)).1) F
          ((D.gridSpace 0 z 0 D.m).toAlgForm ((pathWeights z).2.2 0 zero_le) F)
          (ofAlgForm_toAlgForm ((pathWeights z).2.2 0 zero_le) F).symm
      let W := gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex (TwoGridPath.last D.m).edges
      let initial (z : Bool) : D.GridForm z 0 D.m := z.rec y φ
      let terminalAlg (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) (z : Bool) :=
        algebraicChain z S (initial z)
      let terminalForm (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) (z : Bool) :
          D.GridForm z 0 D.m →ₗ[ℂ] D.GridForm z D.m D.m :=
        (GridPath.row D.m D.m).formMap S z (D.gridSpace 0 z)
          (fun a i ↦ ThetaLift.Exchange.kernelPair (D.gridParam z 0 a i) (D.gridSigns z 0 a i) true)
          (fun a i ↦ transposedMove (D := D) (ϑ := ϑ) (z := z) (a := a) (b := i))
          (fun a i ↦ liftMove (D := D) (ϑ := ϑ) (z := z) (a := a) (b := i))
      let index (z : Bool) (i : ℕ) := gridNodeResidueLevelIndex (ι := D.NodeIndex)
        (reduceToTriangle ϑ true) (z, i, D.m)
      let scale (z : Bool) : ℂ := rowCoeff z * index z D.m / index z 0
      have h_left (S) : (terminalForm S false y).val =
          ofAlgForm (param false D.m) (D.gridSigns false 0 D.m D.m) (scale false • terminalAlg S false) :=
        hc false S y
      have h_right (S) : (terminalForm S true φ).val =
          ofAlgForm (param true D.m) (D.gridSigns true 0 D.m D.m) (scale true • terminalAlg S true) :=
        hc true S φ
      have h_integral := sum_diagonalLinePeriod_eq_mul_normalizedBranchingClassPeriod_of_gridNodeLevel
        (ι := D.NodeIndex) (m := D.m) (κ := columnsOfLastPath) (e := fun z ↦ expAt z D.m)
        (s := fun z ↦ D.gridSigns z 0 D.m D.m) (σ := D.gridDiagEquiv D.m) (d := true)
        (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
        (D.levelPlaces ClassField.TameChar.one).apart (D.levelPlaces ϑ.toTameChar).apart D.natB
        (gridModulus_ideal_le_triangleModulus_ideal ϑ true)
        (gridModulus_ideal_le_triangleModulus_ideal (D := D) 1 true)
        (gridModulus_ideal_le_triangleModulus_ideal ϑ false)
        rfl rfl rfl rfl
        ((pathWeights false).2.2 D.m le_rfl) ((pathWeights true).2.2 D.m le_rfl)
        (D.gridSigns_eq_one le_rfl) (lastPath_diagonal_interlace (D := D)) (D.gridSpace 0 false D.m D.m)
        (ThetaLift.gridNodeSpace_diagonal_eq_sum (ι := D.GridIndex) D.gridSigns D.spaceY
          (fun _ _ ↦ rfl) D.m le_rfl D.gridDiagEquiv
          (fun _ h ↦ D.sumElim_gridSigns_comp_gridDiagEquiv_symm h))
        (isConjKernelPair_gridKernel ⟨le_rfl, le_rfl⟩) (level false D.m) rfl g
        ((gridModulus ϑ).flipScalar Unit ^ D.m) W (Ψ ϑ) terminalAlg
        (fun S ↦ terminalForm S false y) (fun S ↦ terminalForm S true φ) rowCoeff
        (fun S _ ↦ h_left S) (fun S _ ↦ h_right S)
      exact h_integral
  exact ⟨h_datum, c, hc, h_back _ (fun point ↦ ⟨_, h_last point⟩) g⟩

end AdmissibleData

end
end

end AuxiliaryPathTransfer
