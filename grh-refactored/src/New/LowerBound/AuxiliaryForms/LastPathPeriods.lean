module

public import AutomorphicTheory.ThetaLift.Grid.NodeLevelIndex
public import AutomorphicTheory.ThetaLift.Grid.PeriodFactors

public import New.LowerBound.AuxiliaryForms.LastPathClassSums
public import Representations.FiniteGL.FiniteRingCounts

/-!
# The branching pairing and the periods on the last path

On the last path all spaces are positive definite. Forms are read as algebraic forms on the groups
`UnitaryGroups.stdSpace`, and theta lifts become algebraic. Branching from `GL (n + 1)` to `GL n` for
interlacing parameters is an integral pairing with explicit bounds, so a period over the smaller
definite group is a constant times an integral of this pairing over the finite points. This gives
the finite sum `Ξ = New.Data.lastPathPeriod` to which all periods on the last path are proportional.
This is part of the construction of spanning forms on `U(Y_0)` with integral twisted lifts and
bounded conjugates; the denominators and the conjugates of `Ξ` are bounded in
`New.LowerBound.AuxiliaryForms.SpanningForms`. The prefix `lastPath` of a name refers to the
last path, which consists of the edges between the nodes `(z, j, m)`, `j ≤ m`.

## Main definitions and results

* `AutomorphicForm.IsBranchingPairing`: an integer matrix whose pairing is equivariant for block
  matrices, is bounded, and computes the period of two algebraic forms over the smaller definite
  group as a constant times the integral of the pairing of their values at finite points.
* `AutomorphicForm.branchingPairingMatrix`: the branching matrix of `SchurModule.branchingMatrix` followed
  by the normalized duality of `AutomorphicForm.dualPairingMatrix`.
* `New.Data.gridPeriodsProportionalTo_lastPathPeriod`: every period on the last path is a constant times `Ξ`
  divided by the index of the level `J(𝔪₀)` on `Y_m`, which differs from the index of `J(𝔪)` by a
  constant factor.

Notions from other files:
* `DiscreteSeries.IsHCParam`: `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)`, in some
  order; `κ` counts the columns of each height and `e` is the exponent of the determinant.
* `AutomorphicForm.ofAlgForm`: the function g ↦ ⟨v⁺, ρ(g_∞⁻¹) φ(g_f)⟩ on the adelic group attached to an
  algebraic form φ, with v⁺ = `DiscreteSeries.highestVector` for the parameter.
* `NumberFields.classIntegral`: the integral over Γ \ G of a smooth left Γ-invariant function, for the Haar
  measure that gives the level K volume 1, written as a sum over classes.
* `AutomorphicForm.StdClasses`: the double cosets of G_f by its rational points on the left and a level K on
  the right.
* `New.Data`: the admissible data `D` for the fixed parameters `P`. They give the CM field `D.E`,
  its infinite places `D.Φ` and the number `m = D.m` of lifts in the chain.
* `New.Data.gridSpace`: the Hermitian space at the node `(z, i, j)`, for the offset `0`. It is
  `Y^i_j` if `z = false` and `Ỹ^j_i` if `z = true`, and `Y_j = Y^0_j`.
* Moduli of a twist `ϑ` with places `Q`, where `ϖ = D.piM` and `b = D.natB`: `𝔪 = ϖ ^ b Q`
  (`New.Data.gridModulus`), `𝔪₀ = ϖ Q` and `𝔟 = ϖ ^ b` (`New.Data.triangleModulus`). The level
  `J(𝔞)` consists of the integral finite points that reduce to `1` modulo `𝔞`.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

/-!
## The last path: the periods

On the last path the lifts are multiples of algebraic lifts, and the period over `U(Y^m_m)` is a
multiple of the branching pairing.
-/

section LastPathPeriods

open Space Fintype Modulus

variable {P : Parameters} (D : Data P)

/-- Let `D` be admissible data with `m = D.m` lifts, let `z` be a half of the last path, through
the nodes `(z, i, m)`, and let `j ≤ m`. Here `GridPath.row m j` is the path along the first `j`
edges of this half, from the node `(z, 0, m)` to `(z, j, m)`, and its map `formMap` is the composite
of the theta lifts along these edges, for the data given by a tuple `S` of matrices on the
edges. The coefficient is `ThetaLift.lastPathLiftCoeff`. For every twist `ϑ`, tuple `S` and form `F` at
`(z, 0, m)`, the function of the lifted form is that given by `ofAlgForm` from that coefficient times the ratio
of the two level indices (`levelIndex`), times the algebraic chain of lifts
`lastPathChain S z j F`. -/
theorem gridPathMap_eq_ofAlgForm_smul_lastPathChain (D : Data P) (z : Bool) {j : ℕ}
    (hj : j ≤ D.m) :
    ∀ (ϑ : D.MFoldTwist) (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) (F : D.GridForm z 0 D.m),
      ((GridPath.row D.m j).formMap S z F).val =
        ofAlgForm (-D.gridParam z 0 j D.m) (D.gridSigns z 0 j D.m)
          ((ThetaLift.lastPathLiftCoeff (D.LastPathIndex z) (P.vacuumScale D.towerExp)
            (fun i ↦ harmonicThetaLiftCoeff (D.lastPathColumns z) (D.lastPathDetExp z (i + 1))
              (D.gridWeight z i (D.LastPathIndex z (i + 1))) (-D.gridParam z 0 i D.m)
              (-D.gridParam z 0 (i + 1) D.m) (1 * P.jetScale D.towerExp))
            (fun i ↦ gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle (D := D) 1 true)
              (z, i, D.m)) j * levelIndex ϑ z j D.m / levelIndex ϑ z 0 D.m) •
            lastPathChain S z j F) := by
  -- Each edge multiplies the lift by a constant over the index of the level at its lower end, and
  -- the index at its upper end does not depend on `ϑ`.
  induction j with
  | zero =>
    -- No lift is made, and `F` is recovered from its algebraic form by `ofAlgForm`.
    intro ϑ S F
    suffices h_form :
        F.val = ofAlgForm (-D.gridParam z 0 0 D.m) (D.gridSigns z 0 0 D.m)
          (lastPathChain S z 0 F) by
      simpa [ThetaLift.lastPathLiftCoeff, GridPath.row, GridPath.formMap, ThetaLift.gridPathFormMap, Subgroup.index_ne_zero_of_finite] using h_form
    rw [lastPathChain_zero]
    exact (ofAlgForm_toAlgForm (D.isHCParam_lastPathColumns z hj) F).symm
  | succ j ih =>
    have hj_le : j ≤ D.m := Nat.le_of_succ_le hj
    let harmonicCoeff (i : ℕ) := harmonicThetaLiftCoeff (D.lastPathColumns z) (D.lastPathDetExp z (i + 1))
      (D.gridWeight z i (D.LastPathIndex z (i + 1))) (-D.gridParam z 0 i D.m)
      (-D.gridParam z 0 (i + 1) D.m) (1 * P.jetScale D.towerExp)
    let c := ThetaLift.lastPathLiftCoeff (D.LastPathIndex z) (P.vacuumScale D.towerExp) harmonicCoeff
      (fun i ↦ gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle (D := D) 1 true) (z, i, D.m)) j
    have hc := ih hj_le
    let β := harmonicCoeff j
    have hβ := lift_ofAlgForm_eq_smul
      (D.isHCParam_lastPathColumns z hj_le) (D.isHCParam_lastPathColumns z hj)
      (D.isLiftWeight_lastPathColumns z j) (c := 1 * P.jetScale D.towerExp) (by simp)
    -- `s` is the factor of the vacuum in `gridEdgeVacuumDatum`.
    let s := ThetaLift.edgeVacuumScale (P.vacuumScale D.towerExp)
      (D.LastPathIndex z j) (D.LastPathIndex z (j + 1))
    intro ϑ S F
    change ((GridPath.row D.m (j + 1)).formMap S z F).val =
      ofAlgForm (-D.gridParam z 0 (j + 1) D.m) (D.gridSigns z 0 (j + 1) D.m)
        ((β * c / s / D.levelIndex 1 z (j + 1) D.m * levelIndex ϑ z (j + 1) D.m /
          levelIndex ϑ z 0 D.m) • lastPathChain S z (j + 1) F)
    -- `f` is the datum of the last edge without the factor `s`, and `T` its algebraic lift.
    let f : D.LastPathFiniteDatum z j :=
      vacuumDatum (stdSpace D.E (D.LastPathIndex z j)) (stdSpace D.E (D.LastPathIndex z (j + 1)))
        (gridModulus ϑ) (Pi.single (S (rowEdge z j D.m)) 1)
    let T : D.LastPathForm z j →ₗ[ℂ] D.LastPathForm z (j + 1) := (lastPathKernel ϑ z j).lift f
    have h_chain : lastPathChain S z (j + 1) F = s • T (lastPathChain S z j F) := by
      rw [lastPathChain_succ]
      change (lastPathKernel ϑ z j).lift (s • f) (lastPathChain S z j F) =
        s • T (lastPathChain S z j F)
      rw [map_smul, LinearMap.smul_apply]
    -- The last edge is a theta lift between standard definite spaces. So it is `β` over the index
    -- of the level, times the algebraic lift.
    have h_edge (y : D.GridForm z j D.m) (φ : D.LastPathForm z j)
        (hy : y.val = ofAlgForm (-D.gridParam z 0 j D.m) (D.gridSigns z 0 j D.m) φ) :
        (liftMove (S (rowEdge z j D.m)) y).val = (β / stdLevelIndex (gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ) (reduceToTriangle ϑ true) (z, j, D.m))) •
          ofAlgForm (-D.gridParam z 0 (j + 1) D.m) (D.gridSigns z 0 (j + 1) D.m) (T φ) := by
      refine ((isEdgeFamily_grid_succ_left id hj le_rfl).isArrow_modDatum.1.coe_formLift y).trans ?_
      rw [hy, gridHarmonic, D.gridWeight_eq_lastPathDetExp z j]
      -- Replace both spaces by `stdSpace`, where `hβ` applies.
      refine isStd_gridSpace_last.std_induction ?_
      refine isStd_gridSpace_last.std_induction ?_
      exact hβ (gridChar_hasWeight_lastPathDetExp ϑ z j)
        (gridChar_hasWeight ϑ z j (D.LastPathIndex z (j + 1))) (gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ) (reduceToTriangle ϑ true) (z, j, D.m)) f φ
    -- Compare the constants.
    have h_lower : (stdLevelIndex (gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ) (reduceToTriangle ϑ true) (z, j, D.m)) : ℂ) = levelIndex ϑ z j D.m :=
      congrArg Nat.cast stdLevelIndex_levelOfSubgroup
    have h_upper : levelIndex ϑ z (j + 1) D.m = D.levelIndex 1 z (j + 1) D.m :=
      congrArg Nat.cast <| index_gridNodeResidueLevel_eq_of_same_target (ι := D.NodeIndex)
        (gridModulus_ideal_le_triangleModulus_ideal ϑ true)
        (gridModulus_ideal_le_triangleModulus_ideal 1 true) (.inr j.succ_ne_zero)
    have h_const : β / levelIndex ϑ z j D.m * (c * levelIndex ϑ z j D.m / levelIndex ϑ z 0 D.m) =
        β * c / s / D.levelIndex 1 z (j + 1) D.m * levelIndex ϑ z (j + 1) D.m /
          levelIndex ϑ z 0 D.m * s := by
      have hs : s ≠ 0 := by simp [s, ThetaLift.edgeVacuumScale]
      have h_index (ϑ' : D.MFoldTwist) (i : ℕ) : levelIndex ϑ' z i D.m ≠ 0 :=
        Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
      rw [h_upper]
      field_simp [h_index]
    calc ((GridPath.row D.m (j + 1)).formMap S z F).val
        = (liftMove (S (rowEdge z j D.m)) ((GridPath.row D.m j).formMap S z F)).val := rfl
      _ = (β / stdLevelIndex (gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ) (reduceToTriangle ϑ true) (z, j, D.m))) •
            ofAlgForm (-D.gridParam z 0 (j + 1) D.m) (D.gridSigns z 0 (j + 1) D.m)
              (T ((c * levelIndex ϑ z j D.m / levelIndex ϑ z 0 D.m) • lastPathChain S z j F)) :=
          h_edge _ _ (hc ϑ S F)
      _ = _ := by
          rw [h_lower, h_chain, map_smul T, map_smul, smul_smul, h_const, smul_smul, map_smul]

/-- The last-path period is the sum of the diagonal periods at the terminal pair of nodes. -/
lemma gridPeriod_last_apply
    (Ψ : ∀ ϑ : D.MFoldTwist, ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → ℂ)
    (g : GInf D.E (D.gridSigns true 0 D.m D.m)) (x : D.PeriodTriple) :
    gridPeriod (.last D.m) Ψ g x =
      ∑ S ∈ gridTuplesOn (gridModulus x.1).ResidueRing D.NodeIndex (TwoGridPath.last D.m).edges,
        Ψ x.1 S * diagonalPeriodForm x.1 le_rfl g
          ((GridPath.row D.m D.m).formMap S false x.2.1)
          ((GridPath.row D.m D.m).formMap S true x.2.2) :=
  rfl

/-- At a real point the period along the last path is the finite pairing sum, multiplied by
`ThetaLift.lastPathProportionalFactor` and divided by the order of the general linear group at the level. -/
theorem gridPeriod_last_eq_proportionalFactor_mul (Ψ : ∀ ϑ : D.MFoldTwist, ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → ℂ)
    (g : GInf D.E (D.gridSigns true 0 D.m D.m)) (x : D.PeriodTriple) :
    gridPeriod (.last D.m) Ψ g x = ThetaLift.lastPathProportionalFactor
        (D.triangleModulus false 1) (D.gridModulus 1) (D.Y D.m)
        (gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle 1 true) (true, 0, D.m))
        (gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle 1 true) (true, D.m, D.m))
        (branchingPairingPeriodFactor (D.gridDiagEquiv D.m) (D.lastPathColumns true)
          (D.lastPathDetExp true D.m) (D.gridParam false 0 D.m D.m) (-D.gridParam true 0 D.m D.m)
          (D.gridSigns_eq_one le_rfl ▸ g))
        (fun z ↦ ThetaLift.lastPathLiftCoeff (D.LastPathIndex z) (P.vacuumScale D.towerExp)
          (fun i ↦ harmonicThetaLiftCoeff (D.lastPathColumns z) (D.lastPathDetExp z (i + 1))
            (D.gridWeight z i (D.LastPathIndex z (i + 1))) (-D.gridParam z 0 i D.m)
            (-D.gridParam z 0 (i + 1) D.m) (1 * P.jetScale D.towerExp))
          (fun i ↦ gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle (D := D) 1 true)
            (z, i, D.m)) D.m) *
      (lastPathPeriod (Ψ x.1) (fun z : Bool ↦ z.rec x.2.1 x.2.2) /
        triangleGLCard false x.1 D.m) := by
  obtain ⟨ϑ, y, φ⟩ := x
  let c (z : Bool) := ThetaLift.lastPathLiftCoeff (D.LastPathIndex z) (P.vacuumScale D.towerExp)
    (fun i ↦ harmonicThetaLiftCoeff (D.lastPathColumns z) (D.lastPathDetExp z (i + 1))
      (D.gridWeight z i (D.LastPathIndex z (i + 1))) (-D.gridParam z 0 i D.m)
      (-D.gridParam z 0 (i + 1) D.m) (1 * P.jetScale D.towerExp))
    (fun i ↦ gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle (D := D) 1 true) (z, i, D.m)) D.m
  have hc (z : Bool) := D.gridPathMap_eq_ofAlgForm_smul_lastPathChain z le_rfl
  set β := branchingPairingPeriodFactor (D.gridDiagEquiv D.m) (D.lastPathColumns true)
    (D.lastPathDetExp true D.m) (D.gridParam false 0 D.m D.m) (-D.gridParam true 0 D.m D.m)
    (D.gridSigns_eq_one le_rfl ▸ g) with h_coefficient
  have hβ := D.isBranchingPairing_lastPathBranching.integral_eq g
  let κ := ThetaLift.triangleLevelFactor (D.triangleModulus false 1) (D.gridModulus 1) (D.Y D.m)
  -- The twist contributes the same factor to the cardinalities of both residue rings.
  have h_ratio : (card (D.triangleModulus false 1).ResidueRing : ℂ) / card (D.gridModulus 1).ResidueRing =
      card (D.triangleModulus false ϑ).ResidueRing / (card (D.gridModulus ϑ).ResidueRing : ℂ) := by
    simp [card_residueRing_twistModulus, triangleTwist, mul_div_mul_right, Finset.prod_eq_zero_iff]
  have hκ : D.triangleGLCard false ϑ D.m = κ * levelIndex ϑ false 0 D.m := by
    dsimp only [κ]
    rw [ThetaLift.triangleLevelFactor, h_ratio, levelIndex,
      index_gridNodeResidueLevel_firstColumn (ι := D.NodeIndex)
        (gridModulus_ideal_le_triangleModulus_ideal ϑ true),
      Nat.card_eq_fintype_card, triangleGLCard_eq_card]
    exact MatrixAlgebra.card_generalLinearGroup_eq_of_surjective_localRingHom (n := D.Y D.m)
      (reduceToTriangle ϑ false) (Ideal.Quotient.factor_surjective _)
  let γ : ℂ := β * (∏ z : Bool, c z) * D.levelIndex 1 true D.m D.m / D.levelIndex 1 true 0 D.m
  -- Compare the two sides for each tuple `S`; `I S` is its term of `Ξ` without the factor `Ψ S`.
  let I (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) : ℂ := classIntegral stdRatPoints (gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ) (reduceToTriangle ϑ true) (false, D.m, D.m)) fun h ↦
    (branchingPairingBilin (D.gridDiagEquiv D.m) (D.lastPathColumns true)
      (D.lastPathDetExp true D.m) (D.isHCParam_lastPathColumns false le_rfl)) ((lastPathChain S false D.m y).1 h)
      ((lastPathChain S true D.m φ).1 (branchingFlipPoint (gridModulus ϑ) (D.gridDiagEquiv D.m) D.m h))
  have h_term (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) :
      diagonalPeriodForm ϑ le_rfl g ((GridPath.row D.m D.m).formMap S false y)
          ((GridPath.row D.m D.m).formMap S true φ) = γ / levelIndex ϑ false 0 D.m * I S := by
    suffices h_integral : ∫ x : UnitaryGroups.G D.E (D.gridSigns false 0 D.m D.m),
        ((GridPath.row D.m D.m).formMap S false y).1 x *
          ((GridPath.row D.m D.m).formMap S true φ).1
            (G.reindex (D.gridDiagEquiv D.m) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
              (.sum (x, 1, (gridModulus ϑ).flipScalar ^ D.m)) *
              ((g, 1) : UnitaryGroups.G D.E (D.gridSigns true 0 D.m D.m)))
          ∂(D.gridSpace 0 false D.m D.m).quotMeasure = γ / levelIndex ϑ false 0 D.m * I S by
      rw [diagonalPeriodForm_apply]
      exact h_integral
    -- Replace the lift chains by algebraic forms before applying the branching period formula.
    simp only [hc]
    erw [hβ _ _ _ _ (gridNodeLevel (ι := D.NodeIndex) (gridModulus ϑ)
      (reduceToTriangle ϑ true) (false, D.m, D.m))]
    rw [← h_coefficient]
    -- The index at `Y^m_m` cancels, and those in the grid of the `Ỹ` do not depend on the twist.
    have h_upperIndex (a b : ℕ) : levelIndex ϑ true a b = D.levelIndex 1 true a b :=
      congrArg Nat.cast <| index_gridNodeResidueLevel_eq_of_same_target (ι := D.NodeIndex)
        (gridModulus_ideal_le_triangleModulus_ideal ϑ true)
        (gridModulus_ideal_le_triangleModulus_ideal 1 true) (.inl rfl)
    simp [I, γ, c, gridNodeLevel, stdLevelIndex_levelOfSubgroup, h_upperIndex,
      branchingFlipPoint, Matrix.mulVec_smul]
    field_simp [Subgroup.index_ne_zero_of_finite]
  -- The index of the level on `Y_m` and `triangleGLCard` differ by the constant `κ`.
  have h_index : γ / levelIndex ϑ false 0 D.m = γ * κ / triangleGLCard false ϑ D.m := by
    have h_order_ne := triangleGLCard_cast_ne_zero false ϑ D.m
    have hκ_ne : κ ≠ 0 := left_ne_zero_of_mul (by rwa [← hκ])
    rw [hκ, mul_comm γ κ, mul_div_mul_left _ _ hκ_ne]
  change gridPeriod (.last D.m) Ψ g (ϑ, y, φ) =
    γ * κ * (lastPathPeriod (Ψ ϑ) (fun z : Bool ↦ z.rec y φ) / triangleGLCard false ϑ D.m)
  rw [gridPeriod_last_apply]
  unfold lastPathPeriod
  rw [mul_div_assoc', ← div_mul_eq_mul_div, ← h_index, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [mul_left_comm, ← h_term S]

/-- The last-path period factors through the finite pairing sum with the explicit real coefficient.
Formerly `isProportional_lastPathPeriod`. -/
theorem gridPeriodsProportionalTo_lastPathPeriod (Ψ : ∀ ϑ : D.MFoldTwist, ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → ℂ) :
    GridPeriodsProportionalTo (.last D.m) Ψ fun ((ϑ, y, φ) : D.PeriodTriple) ↦
      lastPathPeriod (Ψ ϑ) (fun z : Bool ↦ z.rec y φ) / triangleGLCard false ϑ D.m :=
  fun g ↦ ⟨_, D.gridPeriod_last_eq_proportionalFactor_mul Ψ g⟩

end LastPathPeriods

end New.Data

end
