module

public import KeyTheorems.ChainVolume.PeriodAssembly.DiagonalPeriodAssembly
public import KeyTheorems.ChainVolume.GridPaths.FirstPathAdmissibility
public import KeyTheorems.ChainVolume.PeriodAssembly.LowerChainPairings
public import Representations.SchurModule.YoungDiagram.General.TowerWeights

/-!
# Transfer along the numbered grid turns

The first path supplies an admissible datum and a period transfer to the last path.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries MatrixAlgebra NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section


open ThetaLift

open Exchange

open Exchange

open ThetaLift.Rows

noncomputable section

namespace ThetaLift

open NumberField Space Matrix Fintype

open Finset NumberFields.Exchange ThetaLift.Exchange in
/-- Construct the first-path datum from the triangle reductions and transport
its periods along the numbered turns to the last path. -/
theorem exists_firstLastPathGridTransfer_of_diagonalSpaces
    {E I A : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    {levelModulus m t finalRank halfGap depth r : ℕ} [NeZero depth]
    (number : I ≃ Fin r) {sgn : ∀ z i j, GridNodeIndex I t z i j → ℤˣ}
    (V : ∀ z i j, Space E (GridNodeIndex I t z i j) (sgn z i j))
    (κ : ∀ z i j, Bool → GInf E (sgn z i j) → ℂ)
    (chosen : A → FinPlace E)
    (apart : ∀ ϑ : MFoldTwist E levelModulus m,
      IsConjApart (Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E)))
    {χ₀ χ : AutChar E} {weight : NumberField.InfinitePlace E → ℕ}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (B : ℝ)
    (h₀ : χ₀.HasWeight (fun v ↦ -(liftWeightAt (weight v) halfGap 0 : ℤ)) 1)
    (h_level : HasWeightZeroAndPowerTameSupport χ ω (Set.range chosen)
      {n | ∃ a b : ℕ, a ≤ b ∧ b < m ∧ n = (a + 1 + (b + 1) : ℤ)})
    (ht : 0 < t) (h_half : t ≤ halfGap)
    (h_weight : ∀ i ≤ m, ∀ v, (liftWeightAt (weight v) halfGap i : ℝ) ≤ 2 * B)
    (h_neg : ∀ z i j, negCount (sgn z i j) = (m - j + z.toNat) / 2)
    (h_baseRank : m ≤ r) (h_odd : Odd r)
    (h_card_le : ∀ z i j, i ≤ m → j ≤ m → card (GridNodeIndex I t z i j) ≤ 2 * finalRank)
    (h_finalRank : finalRank ≤ halfGap)
    (matching : ∀ i, GridNodeIndex I t false (i + 1) i ≃ GridNodeIndex I t true i (i + 1))
    (diagonal : ∀ i, GridNodeIndex I t false i i ⊕ Unit ≃ GridNodeIndex I t true i i)
    (h_matching : ∀ i, (V true i (i + 1)).IsReindexOf (V false (i + 1) i) (matching i))
    (h_diagonal : ∀ i ≤ m, (V true i i).IsReindexOf
      ((V false i i).sum (signedSpace E fun _ : Unit ↦ (-1) ^ i)) (diagonal i))
    (hκ : ∀ i ≤ m, IsConjKernelPair (κ false i i)) :
    let Θ := MFoldTwist E levelModulus m
    let levels (ϑ : Θ) := LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (apart ϑ)
    let M (ϑ : Θ) := (levels ϑ).levelModulus depth
    let tame (ϑ : Θ) := gridLiftTamePart ω ϑ.tamePart
    let char (ϑ : Θ) (z : Bool) (i : ℕ) (n : Type) [Fintype n] :=
      gridLiftChar χ₀ χ (2 * halfGap) ϑ.toTameChar z i (card n)
    let T (ϑ : Θ) (z : Bool) := bif z then (levels ϑ).levelModulus depth false else (levels ϑ).levelModulus 1
    let h_le (ϑ : Θ) := gridModulusIdeal_le_triangleIdeal (levels ϑ) (depth := depth) NeZero.one_le
      (T ϑ) rfl rfl
    let ρ (ϑ : Θ) (z : Bool) := Ideal.Quotient.factor (h_le ϑ z)
    let level (ϑ : Θ) (z : Bool) (i : ℕ) :=
      gridNodeResidueLevel (ι := fun p ↦ GridNodeIndex I t p.1 p.2.1 p.2.2) (ρ ϑ true) (z, 0, i)
    ∀ (pDown : ∀ z i j, MvPolynomial (NumberField.InfinitePlace E × GridNodeIndex I t z i (j + 1) × GridNodeIndex I t z i j) ℂ)
      (pRight : ∀ z i j, MvPolynomial (NumberField.InfinitePlace E × GridNodeIndex I t z (i + 1) j × GridNodeIndex I t z i j) ℂ),
    (∀ z i j, i ≤ m → j < m →
      IsEdgeFamily (fun ϑ ↦ char ϑ (!z) j) (κ z i j) (κ z i (j + 1)) false (pDown z i j)) →
    (∀ z i j, i < m → j ≤ m →
      IsEdgeFamily (fun ϑ ↦ char ϑ z i) (κ z i j) (κ z (i + 1) j) true (pRight z i j)) →
    let down (ϑ : Θ) (z : Bool) (i j : ℕ) (X : Matrix (GridNodeIndex I t z i (j + 1)) (GridNodeIndex I t z i j) (M ϑ).ResidueRing) :=
      modTransposedLift (V z i j) (V z i (j + 1)) (char ϑ (!z) j) (pDown z i j) (Pi.single X 1)
        (κ z i (j + 1) true) (κ z i j true)
    let right (ϑ : Θ) (z : Bool) (i j : ℕ) (X : Matrix (GridNodeIndex I t z (i + 1) j) (GridNodeIndex I t z i j) (M ϑ).ResidueRing) :=
      modLift (V z i j) (V z (i + 1) j) (char ϑ z i) (pRight z i j) (Pi.single X 1)
        (κ z i j true) (κ z (i + 1) j true)
    let P (ϑ : Θ) (i : ℕ) (hi : i ≤ m) :=
      diagonalLinePeriod (hκ i hi) (fun _ ↦ (-1) ^ i) (diagonal i) (h_diagonal i hi).signs_comp_symm
        (h_diagonal i hi).eq_reindex ((M ϑ).flipScalar ^ i)
    let corner (j : ℕ) := GridCorner.atDiagonal matching diagonal j
    let ε (j : ℕ) := gridSquareEquivAt number t false j j
    let ψ (j : ℕ) (ϑ : Θ) := Weil.lineFlipChar ((-1) ^ (j + 1)) (M ϑ)
    let bound (ϑ : Θ) := vectorCountBound (M ϑ).ResidueRing (2 * finalRank)
    let admissible (ϑ : Θ) (Γ : TwoGridPath m) (N : ℕ) (Ψ : GridEdgeTuple (M ϑ).ResidueRing (fun p ↦ GridNodeIndex I t p.1 p.2.1 p.2.2) → ℂ) :=
      IsGridPathDatum (gridLevelAndDiagonalGroup m (fun z ↦ level ϑ z m) (fun j ↦ Exchange.blockInlGL (diagonal j)))
        (gridEdgeResidueCharacter (M ϑ) (tame ϑ)) N Γ.edges Ψ
    let period := periodOnGrid (m := m) M V (fun z i j ↦ κ z i j true) down right P
    let χM (ϑ : Θ) := gridEdgeResidueCharacter (M ϑ) (tame ϑ)
    let I₀ (ϑ : Θ) := firstPathDatum m (level ϑ) (Exchange.blockInlGL (diagonal 0)) (χM ϑ)
      (firstPointDatum (ρ ϑ) m (fun _ _ ↦ MatrixAlgebra.inclMatrix _ .inl))
    let I₁ := numberedLastPathDatum (m := m) number t corner ε χM ψ I₀
    let ratio (i j : ℕ) := turnRatio (levelModulus := levelModulus) (m := m) χ₀ χ (2 * halfGap) (Set.range chosen) t i j
    (∀ ϑ, admissible ϑ (.last m) (gridPathDatumRootCountBound (.last m) (bound ϑ)
      (edgeMatrixCountBound (M ϑ).ResidueRing (2 * finalRank) ^ (2 * m))) (I₁ ϑ)) ∧
    ∃ c : Θ → ℂˣ,
      ClassField.HasAbsUpToSomeNormPower (fun ϑ : Θ ↦ ϑ.normQ) (fun ϑ ↦ c ϑ)
        (∏ i ∈ range m, ∏ j ∈ range m, ratio i j) ∧
      ∀ Ξ, GridPeriodProportionalTo period (.last m) I₁ Ξ →
        GridPeriodProportionalTo period (.first m) I₀ (fun x ↦ Ξ x / c x.1) := by
  intro Θ levels M tame char T h_le ρ level pDown pRight h_down h_right down right P corner ε ψ bound
    admissible period χM I₀ I₁ ratio
  let ι (p : GridNode) := GridNodeIndex I t p.1 p.2.1 p.2.2
  obtain ⟨c, hc, h_turn⟩ := exists_transfersGridPeriods_along_numberedTurns_of_diagonalSpaces
    (finalRank := finalRank) (depth := depth) number V κ chosen apart B h₀ h_level ht h_half h_weight
    h_neg h_baseRank h_odd h_card_le h_finalRank matching diagonal h_matching h_diagonal hκ
    (fun ϑ z ↦ level ϑ z m) pDown pRight h_down h_right
  have h_initial (ϑ : Θ) :
      admissible ϑ (.first m) (edgeMatrixCountBound (M ϑ).ResidueRing (2 * finalRank) ^ (2 * m)) (I₀ ϑ) := by
    have h_M : Set.range chosen ⊆ (M ϑ).places := by
      rw [Weil.Rows.places_levelModulus (S := levels ϑ)]
      rintro w ⟨i, rfl⟩
      exact ⟨.inl i, rfl⟩
    have h_T : Set.range chosen ⊆ (T ϑ true).places :=
      (ThetaLift.Rows.places_levelModulus_false (S := levels ϑ) (c := depth)).ge
    exact isGridPathDatum_firstPathDatum_of_tame_columns (ι := ι) (m := m) (M ϑ) (T ϑ) (h_le ϑ)
      (LevelPlaces.isLocalHom_factor_levelModulus_one (levels ϑ) depth (h_le ϑ false))
      (fun i ↦ Exchange.blockInlGL (diagonal i)) ω ϑ.tamePart h_level.eq_one_off h_M h_T
      (fun b ↦ gridLiftChar_hasWeight h₀ h_level.hasWeight (2 * halfGap) ϑ.toTameChar false b (card Unit))
      (fun _ _ ↦ MatrixAlgebra.inclMatrix _ .inl) (fun _ ↦ MatrixAlgebra.inclMatrix _ .inl)
      (fun _ _ ↦ ⟨MatrixAlgebra.map_inclMatrix _ _,
        ⟨(MatrixAlgebra.inclMatrix _ .inl)ᵀ, MatrixAlgebra.inclMatrix_transpose_mul_self .inl⟩⟩)
      (edgeMatrixCountBound (M ϑ).ResidueRing (2 * finalRank))
      (fun p ↦ card_matrix_le_edgeMatrixCountBound
        (h_card_le p.1 0 p.2 zero_le p.2.isLt.le) (h_card_le p.1 0 p.2 zero_le p.2.isLt.le))
  have h_transfer := h_turn _ I₀ h_initial
  rw [prod_product' (range m) (range m) ratio] at hc
  refine ⟨fun ϑ ↦ ?_, c, hc, h_transfer.2⟩
  rw [gridPathDatumRootCountBound_last]
  exact h_transfer.1 ϑ

end ThetaLift

end
