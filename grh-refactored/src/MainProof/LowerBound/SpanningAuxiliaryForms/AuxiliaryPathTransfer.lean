module

public import MainProof.LowerBound.SpanningAuxiliaryForms.LowerChainPairings
public import KeyTheorems.ChainVolume.PeriodAssembly.TerminalRowPeriodAssembly
public import KeyTheorems.ChainVolume.GridPaths.BlockInsertionWeights
import KeyTheorems.ChainVolume.GridPaths.MatrixTuples
import all KeyTheorems.ChainVolume.PeriodAssembly.TerminalRowPeriodAssembly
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
public import AutomorphicTheory.ThetaLift.Kernels.NormalizedThetaKernel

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
  simpa only [AdmissibleData.TowerRanks.gap, card_gridIndex, card_gridNodeIndex, D.card_rowIndex] using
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
  P.normalizedThetaKernel ((D.lastPathWeights z).1 j) 1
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
      let M := gridModulus ϑ
      let e := lastPathMatricesEquiv (R := M.ResidueRing) (ι := D.NodeIndex) D.m
      let kernel (z : Bool) (i : ℕ) :=
        ThetaLift.Exchange.kernelPair (D.gridParam z 0 i D.m) (D.gridSigns z 0 i D.m) true
      let opposite :=
        ThetaLift.Exchange.kernelPair (D.gridParam false 0 D.m D.m) (D.gridSigns false 0 D.m D.m) false
      let advance (z : Bool) (i : ℕ) :=
        liftMove (D := D) (ϑ := ϑ) (z := z) (a := i) (b := D.m)
      let lift (z : Bool) (i : ℕ)
          (Y : Matrix (D.GridIndex z (i + 1) D.m) (D.GridIndex z i D.m) M.ResidueRing) :=
        (D.lastPathKernel ϑ z i).lift
          (edgeVacuumScale (P.vacuumScale D.towerExp) (D.GridIndex z i D.m) (D.GridIndex z (i + 1) D.m) •
            vacuumDatum (stdSpace D.E (D.GridIndex z i D.m)) (stdSpace D.E (D.GridIndex z (i + 1) D.m))
              M (Pi.single Y 1))
      let startAlg (z : Bool) :=
        (D.gridSpace 0 z 0 D.m).toAlgForm ((pathWeights z).2.2 0 zero_le) (initial z)
      have h_form (S : ↥W) (z : Bool) :
          LinearMap.compUpToWithMatrices (n := fun i ↦ D.GridIndex z i D.m)
            (F := fun i ↦ D.GridForm z i D.m) (m := D.m) (advance z) (e S z) (initial z) =
              terminalForm S z (initial z) := by
        have h_map := GridPath.row_formMap_eq_compUpToWithMatrices (ι := D.NodeIndex)
          (sign := fun z i j ↦ D.gridSigns z 0 i j) D.m D.m S.val z (D.gridSpace 0 z)
          (fun i j ↦ ThetaLift.Exchange.kernelPair (D.gridParam z 0 i j) (D.gridSigns z 0 i j) true)
          (fun i j ↦ transposedMove (D := D) (ϑ := ϑ) (z := z) (a := i) (b := j))
          (fun i j ↦ liftMove (D := D) (ϑ := ϑ) (z := z) (a := i) (b := j))
        exact congrArg (fun L : D.GridForm z 0 D.m →ₗ[ℂ] D.GridForm z D.m D.m ↦ L (initial z)) h_map.symm
      have h_alg (S : ↥W) (z : Bool) :
          LinearMap.compUpToWithMatrices (n := fun i ↦ D.GridIndex z i D.m)
            (F := fun i ↦ AlgForm (D.GridIndex z i D.m) (columnsOfLastPath z) (expAt z i))
            (m := D.m) (lift z) (e S z) (startAlg z) = terminalAlg S z := by
        have h_matrices : e S z = fun i : ↥(Ico 0 D.m) ↦ S.val (rowEdge z i.val D.m) :=
          funext fun i ↦ lastPathMatricesEquiv_apply D.m S z i
        rw [h_matrices]
        have h_chain := LinearMap.compUpToWithMatrices_eq_compUpTo
          (n := fun i ↦ D.GridIndex z i D.m)
          (F := fun i ↦ AlgForm (D.GridIndex z i D.m) (columnsOfLastPath z) (expAt z i))
          (m := D.m) (lift z) (fun i ↦ S.val (rowEdge z i D.m))
        exact LinearMap.congr_fun h_chain (startAlg z)
      have h_arrive (z : Bool)
          (X : (i : ↥(Ico 0 D.m)) → Matrix (D.GridIndex z (i.val + 1) D.m) (D.GridIndex z i.val D.m)
            M.ResidueRing) :
          (LinearMap.compUpToWithMatrices (n := fun i ↦ D.GridIndex z i D.m)
            (F := fun i ↦ D.GridForm z i D.m) (m := D.m) (advance z) X (initial z)).val =
              ofAlgForm (param z D.m) (D.gridSigns z 0 D.m D.m)
                (scale z • LinearMap.compUpToWithMatrices (n := fun i ↦ D.GridIndex z i D.m)
                  (F := fun i ↦ AlgForm (D.GridIndex z i D.m) (columnsOfLastPath z) (expAt z i))
                  (m := D.m) (lift z) X (startAlg z)) := by
        let X' := fun w : Bool ↦ if h : w = z then h.symm ▸ X else 0
        let S := e.symm X'
        have hX : e S z = X := by simp [S, X']
        have h : (terminalForm S z (initial z)).val =
            ofAlgForm (param z D.m) (D.gridSigns z 0 D.m D.m) (scale z • terminalAlg S z) :=
          hc z S.val (initial z)
        rw [← h_form S z, ← h_alg S z, hX] at h
        exact h
      have hK : ThetaLift.Exchange.IsConjKernelPair (fun d ↦ bif d then opposite else kernel false D.m) := by
        intro d
        cases d
        · exact isConjKernelPair_gridKernel (D := D) (z := false) ⟨le_rfl, le_rfl⟩ true
        · exact isConjKernelPair_gridKernel (D := D) (z := false) ⟨le_rfl, le_rfl⟩ false
      have h_sign := D.sumElim_gridSigns_comp_gridDiagEquiv_symm (j := D.m) le_rfl
      have h_sum := ThetaLift.gridNodeSpace_diagonal_eq_sum (ι := D.GridIndex) D.gridSigns D.spaceY
        (fun _ _ ↦ rfl) D.m le_rfl D.gridDiagEquiv
        (fun _ h ↦ D.sumElim_gridSigns_comp_gridDiagEquiv_symm h)
      have h_false := (pathWeights false).2.2 D.m le_rfl
      have h_true := (pathWeights true).2.2 D.m le_rfl
      have h_branch := branchingPairingMatrix_spec h_sign (D.gridSigns_eq_one le_rfl)
        h_true h_false (lastPath_diagonal_interlace (D := D))
      let u : Gf D.E Unit := M.flipScalar ^ D.m
      have h_integral := sum_chainPairings_eq_mul_branchingClassPeriod
        (n := fun z i ↦ D.GridIndex z i D.m) (s := fun z i ↦ D.gridSigns z 0 i D.m)
        (κ := columnsOfLastPath) (e := expAt) (V := fun z i ↦ D.gridSpace 0 z i D.m)
        h_sum kernel opposite hK h_false h_branch advance lift initial startAlg
        (level false D.m) g u (fun X ↦ Ψ ϑ (e.symm X)) scale (h_arrive false) (h_arrive true)
      rw [← e.sum_comp] at h_integral
      have h_scale := lastPathScale_eq_proportionalFactor_div_card_of_twistPlaces
        (ι := D.NodeIndex) (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
        (D.levelPlaces ClassField.TameChar.one).apart (D.levelPlaces ϑ.toTameChar).apart D.natB
        (gridModulus_ideal_le_triangleModulus_ideal ϑ true)
        (gridModulus_ideal_le_triangleModulus_ideal (D := D) 1 true)
        (gridModulus_ideal_le_triangleModulus_ideal ϑ false)
        rfl rfl rfl rfl D.m (branch g) rowCoeff
      -- Read the sums back on supported grid tuples and apply the level comparison.
      rw [branchingClassPeriod, ← e.sum_comp] at h_integral
      simp only [Equiv.symm_apply_apply, h_form, h_alg] at h_integral
      let rowPair (S : GridEdgeTuple M.ResidueRing D.NodeIndex) :=
        Ψ ϑ S * diagonalLinePeriod (d := false) hK (fun _ ↦ (-1) ^ D.m)
          (D.gridDiagEquiv D.m) h_sign h_sum u g (terminalForm S false y) (terminalForm S true φ)
      let branchPair (S : GridEdgeTuple M.ResidueRing D.NodeIndex) :=
        Ψ ϑ S * classIntegral stdRatPoints (level false D.m) fun t ↦
          branchingPairingBilin (D.gridDiagEquiv D.m) (columnsOfLastPath true) (expAt true D.m) h_false
            ((terminalAlg S false).val t) ((terminalAlg S true).val (U.block (D.gridDiagEquiv D.m) (t, u)))
      change (∑ S : ↥W, rowPair S.val) =
        (branch g * scale false * scale true / stdLevelIndex (level false D.m)) *
          ∑ S : ↥W, branchPair S.val at h_integral
      rw [Finset.sum_coe_sort W rowPair, Finset.sum_coe_sort W branchPair,
        h_scale, div_mul_eq_mul_div, mul_div_assoc] at h_integral
      exact h_integral
  exact ⟨h_datum, c, hc, h_back _ (fun point ↦ ⟨_, h_last point⟩) g⟩

end AdmissibleData

end
end

end AuxiliaryPathTransfer
