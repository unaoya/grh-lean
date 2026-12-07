module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.DefiniteDeltaForms
public import KeyTheorems.ChainVolume.ComparisonOperators.InitialAlgebraicForms
public import AutomorphicTheory.ThetaLift.PathPeriods.PeriodFactors
public import KeyTheorems.ChainVolume.PeriodAssembly.LastPathBounds
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.AlgebraicLevelFamilies
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.BranchingPairingBounds
public import AutomorphicTheory.ThetaLift.Grid.EdgeVacuumData
public import AutomorphicTheory.ThetaLift.Grid.NodeLevelIndex
public import AutomorphicTheory.ThetaLift.Chains.PathWeights
public import KeyTheorems.ChainVolume.PeriodAssembly.GridFirstColumns
public import Representations.DiscreteSeries.YoungDiagram.General.RegularParameters.WeightsOfRegularParameters
public import Representations.DiscreteSeries.YoungDiagram.General.ColumnBasis
public import KeyTheorems.ChainVolume.GridPaths.LastPathData
public import AutomorphicTheory.ThetaLift.Grid.SquareNumbering
public import AutomorphicTheory.Weil.YoungDiagram.Grids.SteepNumbering
public import MainProof.LowerBound.SpanningAuxiliaryForms.SteepNumbering
public import Representations.DiscreteSeries.YoungDiagram.Grids.CornerCounts
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplit
public import MainProof.Data.GridPathData
public import MainProof.LowerBound.SpanningAuxiliaryForms.GridPathData
public import KeyTheorems.ChainVolume.Chain.Moduli
public import KeyTheorems.Exchange.Squares
public import KeyTheorems.Exchange.Squares.GridTurnLaw
public import KeyTheorems.Exchange.Squares.NumberedGridTurnData
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import KeyTheorems.ChainVolume.PeriodAssembly.OffDiagonalPeriodTransfer
public import KeyTheorems.ChainVolume.PeriodAssembly.DiagonalLinePeriodTransfer
public import KeyTheorems.ChainVolume.PeriodAssembly.DiagonalPeriodAssembly
public import KeyTheorems.ChainVolume.PeriodAssembly.FirstColumnPeriodAssembly
public import AutomorphicTheory.AutomorphicForm.GLn.DualPairingBounds
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import Representations.DiscreteSeries.YoungDiagram.General.RowBasis
public import KeyTheorems.ChainVolume.PeriodAssembly.LowerChainPairings
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.Sizes.Weights
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.GridInterlacing
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.Defs
public import MainProof.Data.GridNodes
public import MainProof.LowerBound.SpanningAuxiliaryForms.GridNodes

/-!
# Standard grid data for lower-chain pairings

This file specializes the grid levels, characters and period data to the
parameters of the lower bound.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift ChainVolume GoodTwists

@[expose] public section

open Selmer

open Exchange

open Exchange

open ThetaLift.Rows

open ThetaLift.Rows Rows

open ThetaLift.Rows

open GoodTwists

noncomputable section

namespace AdmissibleData

open Real Matrix Fintype Submodule LevelPlaces.LevelForm Space Rows Finset Function Modulus

variable {P : Parameters} (D : AdmissibleData P)

/-! ## Standard data -/

/-- The origin parameters `D.gridParam z 0 0 0` are steep in the
numbering `D.steepNumbering z` at weight `D.liftWeight 0`. -/
lemma isSteep_gridParam_origin (D : AdmissibleData P) (z : Bool) (τ : D.Φ) :
    DiscreteSeries.IsSteep (D.gridParam z 0 0 0 τ) (D.liftWeight 0 τ) (D.steepNumbering z) :=
  DiscreteSeries.isSteep_gridParamAt_origin (t := D.t) (weight := D.weight τ)
    z D.basisNumber (by grind [D.n_apply_zero])
    (by have := D.k_pos; rw [D.n_apply_zero]; omega) D.k_even (by
      have := D.r_add_one
      have := D.k_add_t_add_one_le_halfGap
      have := D.hundred_mul_m_le_k
      have := z.toNat_le
      omega)
    D.k_add_t_add_one_le_halfGap D.r_odd D.t_odd
    (D.nat_le_of_hasLogBound : 2 * D.gap ≤ D.liftWeight 1 τ)
    (D.nat_le_of_hasLogBound : D.gap ^ 2 ≤ D.liftWeight 0 τ)

/-- `firstPathInitialDatum D ϑ` inserts the point data at the first column
with the residue characters of the grid for `ϑ`. -/
noncomputable abbrev firstPathInitialDatum (D : AdmissibleData P)
    (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) :
    GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → ℂ :=
  ThetaLift.firstPathDatum D.m
      (fun z i ↦ ThetaLift.gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, i))
      (Exchange.blockInlGL (D.gridDiagEquiv 0))
      (ThetaLift.gridEdgeResidueCharacter (gridModulus ϑ)
        (ThetaLift.gridLiftTamePart D.chiMLocal ϑ.tamePart))
      (ThetaLift.firstPointDatum (reduceToTriangle ϑ) D.m (fun _ _ ↦ MatrixAlgebra.inclMatrix _ .inl))

/-- Match the two subdiagonal nodes used at a turn of the standard grid. -/
abbrev gridSubdiagonalMatching (D : AdmissibleData P) (j : ℕ) :
    D.GridIndex false (j + 1) j ≃ D.GridIndex true j (j + 1) :=
  (orderedGridSubdiagonalMatching D.basisNumber D.k D.t D.m D.r_add_one D.t_odd j).symm

/-- `lastPathTransformedDatum D ϑ` transfers `D.firstPathInitialDatum ϑ`
through the numbered diagonal turns. -/
noncomputable abbrev lastPathTransformedDatum (D : AdmissibleData P)
    (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) :
    GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → ℂ :=
  ThetaLift.numberedLastPathDatum (m := D.m) (R := fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ (gridModulus ϑ).ResidueRing)
    D.basisNumber D.t
      (ThetaLift.GridCorner.atDiagonal (ι := D.NodeIndex) D.gridSubdiagonalMatching D.gridDiagEquiv)
    (fun j ↦
      ThetaLift.gridSquareEquivAt D.basisNumber D.t false j j)
    (fun ϑ ↦ gridEdgeResidueCharacter (gridModulus ϑ)
      (gridLiftTamePart D.chiMLocal ϑ.tamePart))
    (fun j (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) ↦
      Weil.lineFlipChar ((-1) ^ (j + 1)) (gridModulus ϑ)) D.firstPathInitialDatum ϑ

/-- `D.lastPathColumns z` counts the columns read at the initial node
of the last row, with gap `D.gap - D.t - z.toNat`. -/
abbrev lastPathColumns (D : AdmissibleData P) (z : Bool) : D.Φ → ℕ → ℕ :=
  ThetaLift.lastPathColumnsFromHalves (fun j ↦ D.GridIndex z j D.m)
    (D.gap - D.t - z.toNat)
    (fun τ : D.Φ ↦ gridWeightAt z (Fintype.card (D.GridIndex z 1 D.m))
      (D.liftWeight 1 τ))
    (-(D.gridParam z 0 0 D.m))

/-- A down edge of either grid satisfies the edge relation for the twisting family. -/
lemma isEdgeFamily_grid_down (z : Bool) {i j : ℕ} (hi : i ≤ D.m) (hj : j < D.m) :
    ThetaLift.Exchange.IsEdgeFamily
      (fun (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) (J : Type) [Fintype J] ↦
        ThetaLift.gridLiftChar D.chiZero D.chiM D.gap ϑ.toTameChar (!z) j (Fintype.card J))
      (ThetaLift.Exchange.kernelPair (D.gridParam z 0 i j) (D.gridSigns z 0 i j))
      (ThetaLift.Exchange.kernelPair (D.gridParam z 0 i (j + 1)) (D.gridSigns z 0 i (j + 1)))
      false (D.gridHarmonic 0 false (!z) j z i j i (j + 1)) :=
  gridLiftChar_isEdgeFamily (n := D.GridIndex z i j) (n' := D.GridIndex z i (j + 1))
    D.chiZero_hasWeight D.chiM_hasWeight D.gap
    (fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ ϑ.toTameChar) (!z) false j
    (fun τ ↦ by simpa only [Nat.zero_add] using D.liftWeight_add 0 τ (j + 1))
    (fun τ ↦
      DiscreteSeries.isBlockRule_grid_insert_last (o := 0) (i := i) (j := j) (weight := D.weight τ)
        D.basisNumber z D.k_pos D.k_add_t_add_one_le_halfGap D.r_add_one D.r_odd D.t_odd
        hi hj (.inl rfl) (by
          simpa only [AdmissibleData.TowerRanks.gap, card_gridIndex, card_gridNodeIndex, D.card_rowIndex] using
            D.mul_card_gridIndex_add_pow_three_le (z := z) (i := i) (j := j) (i' := i) (j' := j + 1)
              hi (by omega) hi (by omega)))

/-- At the common terminal node the upper parameter interlaces the lower parameter. -/
lemma lastPath_diagonal_interlace (τ : D.Φ) (x : ℤ) :
    (#{y' : D.GridIndex true D.m D.m | x < -D.gridParam true 0 D.m D.m τ y'} -
      #{y : D.GridIndex false D.m D.m | x < D.gridParam false 0 D.m D.m τ y} : ℤ) ∈ Icc 0 1 :=
  DiscreteSeries.gridParamAt_diagonal_interlace D.basisNumber (by grind [D.r_add_one, D.k_pos])
    D.k_pos D.k_even D.t_odd.pos D.k_add_t_add_one_le_halfGap (D.weight τ) x

/-- The lower grid origin has rank of logarithmic size at most `5 * D.logX + 3`. -/
lemma gridOriginRank_hasLogUpper (D : AdmissibleData P) :
    D.HasLogUpper (Fintype.card D.RowIndex) (5 * D.logX + 3) :=
  D.hasLogUpper_of_le_of_nonneg (F := D.r) (by exact_mod_cast D.card_rowIndex.le) (Nat.cast_nonneg _)

/-- The gap of the lower origin exceeds the threshold for stationary restriction. -/
private lemma gridOriginGapThreshold_le (D : AdmissibleData P) :
    gapThreshold D.RowIndex (D.r ^ 7) ≤ D.gap := by
  have h_rank := D.gridOriginRank_hasLogUpper
  have h_real : (gapThreshold D.RowIndex (D.r ^ 7) : ℝ) ≤ D.gap := by
    simp only [gapThreshold, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact D.le_of_hasLogBound
  exact Nat.cast_le.mp h_real

/-- The weight `D.liftWeight 0 τ` is at least one. -/
lemma one_le_liftWeight_zero (D : AdmissibleData P) (τ : D.Φ) : 1 ≤ (D.liftWeight 0 τ : ℝ) :=
  D.le_of_hasLogBound

/-- The upper origin parameter in the signs of the lower space plus a positive line. -/
abbrev gridUpperOriginParam (D : AdmissibleData P) (w : D.Φ) :
    HCParam (Sum.elim (D.signsY 0) (1 : Unit → ℤˣ)) :=
  D.gridParam true 0 0 0 w

/-- The upper origin parameter remains steep after identifying the signs of the sum. -/
lemma isSteep_gridUpperOriginParam (D : AdmissibleData P) (w : D.Φ) :
    DiscreteSeries.IsSteep (D.gridUpperOriginParam w) (D.liftWeight 0 w) (D.steepNumbering true) :=
  D.gridSigns_true_zero ▸ D.isSteep_gridParam_origin true w

/-- The lower origin parameter has the gap needed for the stationary point. -/
lemma gridOrigin_hasLargeGap (D : AdmissibleData P) (w : D.Φ) :
    (toHCParam (n := D.RowIndex) (D.signsY 0) (D.paramW w)).HasLargeGap (D.r ^ 7) :=
  (D.hasGap_signsY_paramW w).mono D.gridOriginGapThreshold_le

/-- `D.gridStationaryRestrictionPoint` transports the restriction point to
the signs of the upper grid origin. -/
noncomputable abbrev gridStationaryRestrictionPoint (D : AdmissibleData P) :
    GInf D.E (D.gridSigns true 0 0 0) :=
  reindexedStationaryRestrictionPoint (n := D.RowIndex) (s := D.signsY 0)
    (l' := fun w ↦ -(D.gridUpperOriginParam w)) (e := D.steepNumbering false) (e' := D.steepNumbering true)
    (B := fun w : D.Φ ↦ (D.liftWeight 0 w : ℝ))
    (h := D.r ^ 7) D.gridSigns_true_zero.symm (by grind : Even (2 * D.ϱ + 2))
    (D.isSteep_gridParam_origin false) (fun w ↦ by
      simpa only [neg_neg] using D.isSteep_gridUpperOriginParam w)
    D.one_le_liftWeight_zero D.gridOrigin_hasLargeGap

/-- The transferred last-path datum has the required invariance, character,
and tuple count bound at every twist. -/
abbrev HasLastPathDatum (D : AdmissibleData P) : Prop :=
  ∀ ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m,
      ThetaLift.IsGridPathDatum
        (ThetaLift.gridLevelAndDiagonalGroup (ι := D.NodeIndex) D.m
          (fun z ↦ ThetaLift.gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m))
          (fun a ↦ Exchange.blockInlGL (D.gridDiagEquiv a)))
        (ThetaLift.gridEdgeResidueCharacter (gridModulus ϑ) (ThetaLift.gridLiftTamePart D.chiMLocal ϑ.tamePart))
        (ThetaLift.lastPathGridTupleCountBound (gridModulus ϑ).ResidueRing D.m (2 * D.n D.m))
        (TwoGridPath.last D.m).edges (D.lastPathTransformedDatum ϑ)

/-- Standardness of every space on the terminal rows of the two grids. -/
lemma isStd_gridSpace_last (z : Bool) (i : ℕ) : (D.gridSpace 0 z i D.m).IsStd := by
  have hm : D.m = 2 * D.ϱ + 2 := D.m_eq_two_mul_varrho_add_two
  have h_col : (D.spaceY (2 * D.ϱ + 2)).IsStd := by
    rw [← hm]
    exact D.isStd_spaceY_last
  rw [hm]
  exact ThetaLift.isStd_gridNodeSpace_succ (ι := D.GridIndex) D.gridSigns D.spaceY
    (((D.spaceY 0).sum (signedSpace D.E 1)).reindex (Equiv.refl (D.Y 0 ⊕ Unit))
      D.gridSigns_true_zero.symm) (fun _ _ ↦ rfl) h_col (D.gridSigns_eq_one hm.le)

end AdmissibleData

end
