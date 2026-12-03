module

public import New.LowerBound.AuxiliaryForms.DiagonalTurnKernels

/-!
# Transfer of periods along successive path turns

Combine the two off-diagonal turns and the diagonal turn, then compose them along the grid.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

namespace New.Data

open MeasureTheory Fintype Function Exchange Finset Space Matrix Submodule

variable {P : Parameters} {D : Data P}

/-- One turn. For `i, j < m` there are numbers `c ϑ ≠ 0`, of absolute value `turnRatio i j` up to a
constant and a power of `Nm Q`, with `Q` the modulus of `ϑ`, such that for every turn at `(i, j)`
path data `Ψ'` on the old path give path data `Ψ` on the new one, with the bound for the number of
roots of unity in a value multiplied by `vectorCountBound = (Nm 𝔪) ^ (2 * n_m)`, where
`𝔪 = gridModulus ϑ` and `n_m = D.n D.m`, and `Ψ ∝ Ξ` implies `Ψ' ∝ Ξ / c`.
The transfer uses the transform for the appropriate half of the grid. -/
theorem exists_transfersPeriods_of_turn {j i : ℕ} (hi : i < D.m) (hj : j < D.m) :
    ∃ c : D.MFoldTwist → ℂˣ, D.HasAbsUpToSomeNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ) (D.turnRatio i j) ∧
      ∀ Γ' Γ : TwoGridPath D.m, Γ'.Turn (i, j) Γ →
        ThetaLift.TransfersGridPeriods (fun ϑ Γ N Ψ ↦ ThetaLift.IsGridPathDatum
          (ThetaLift.gridLevelAndDiagonalGroup (ι := D.NodeIndex) D.m
            (fun z ↦ ThetaLift.gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m))
            (fun a ↦ Exchange.blockInlGL (D.gridDiagEquiv a)))
          (ThetaLift.gridEdgeResidueCharacter (gridModulus ϑ) (ThetaLift.gridLiftTamePart D.chiMLocal ϑ.tamePart)) N Γ.edges Ψ)
          gridPeriod Prod.fst Γ' Γ vectorCountBound c (ThetaLift.numberedGridTurnDatum (R := fun ϑ : D.MFoldTwist ↦ (gridModulus ϑ).ResidueRing)
            D.basisNumber D.t D.diagonalCorner
            (fun j ↦ ThetaLift.gridSquareEquivAt D.basisNumber D.t false j j)
            (fun ϑ ↦ gridEdgeResidueCharacter (gridModulus ϑ)
              (gridLiftTamePart D.chiMLocal ϑ.tamePart)) D.columnLineChar (i, j)) := by
  have h_one_le : (1 : D.MFoldTwist → ℕ) ≤ vectorCountBound := fun _ ↦ pow_pos Fintype.card_pos _
  obtain hij | rfl | hij := lt_trichotomy i j
  · obtain ⟨c, hc, h_transfer⟩ := exists_transfersPeriods_off_diagonal false hij hj
    refine ⟨c, hc, fun Γ' Γ h_turn ↦ ?_⟩
    simp only [ThetaLift.numberedGridTurnDatum, ThetaLift.gridTurnTransform, ite_eq_left hij]
    exact h_turn.corner_of_lt hij _ fun q r hΓ' hΓ ↦ hΓ.symm ▸
      (h_transfer Γ' q r hΓ').mono (fun _ _ _ _ _ h hΨ ↦ hΨ.mono h) h_one_le
  · obtain ⟨c, hc, h_transfer⟩ := exists_transfersPeriods_diagonal hj
    refine ⟨c, hc, fun Γ' Γ h_turn ↦ ?_⟩
    simp only [ThetaLift.numberedGridTurnDatum, ThetaLift.gridTurnTransform, lt_irrefl, ite_false]
    exact h_turn.diagonal_cases _ fun q hΓ' hΓ ↦ hΓ'.symm ▸ hΓ.symm ▸ h_transfer q
  · obtain ⟨c, hc, h_transfer⟩ := exists_transfersPeriods_off_diagonal true hij hi
    refine ⟨c, hc, fun Γ' Γ h_turn ↦ ?_⟩
    simp only [ThetaLift.numberedGridTurnDatum, ThetaLift.gridTurnTransform, ite_eq_right (not_lt_of_ge hij.le), ite_eq_left hij]
    exact h_turn.corner_of_gt hij _ fun q r hΓ' hΓ ↦ hΓ.symm ▸
      (h_transfer Γ' q r hΓ').mono (fun _ _ _ _ _ h hΨ ↦ hΨ.mono h) h_one_le

end New.Data

end
