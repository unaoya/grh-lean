module

public import MainProof.Data.GridTriangleCharacters
public import KeyTheorems.ChainVolume.ChainDeterminants.GridTriangles
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.HermitianSpaces

/-!
# Triangles of lifts on the standard grids

Apply the general triangle laws to the chosen places, spaces and critical pairs
of the standard data. In the lower grid the same descents satisfy the square
moduli.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField CyclotomicTower DiscreteSeries Fintype
  MatrixAlgebra NumberFields ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open MatrixAlgebra.Exchange NumberField

variable {P : Parameters} (D : AdmissibleData P)

private abbrev standardTriangleChosen :
    (Σ i : Fin 2, D.ChosenPlace i) → FinPlace D.E :=
  FinPlace.ofAbovePrimeDividing D.piM D.levelPrime

private theorem standardTriangle_apart (z : Bool) (ϑ : MFoldTwist D.E (D.M * D.N) D.m) :
    IsConjApart (Sum.elim D.standardTriangleChosen (Subtype.val : ↥(triangleTwist ϑ z).Q → FinPlace D.E)) :=
  LevelPlaces.isConjApart_chosenAndTameSupport (triangleTwist ϑ z).toTameChar
    D.piM D.piM_mul_star (fun ⟨_, _, hw, _⟩ ↦ hw) D.isConjApart_chosenPlace

private theorem standardTriangle_chosen_nonempty :
    Nonempty (Σ i : Fin 2, D.ChosenPlace i) :=
  D.levelPlacesChosenIndexNonempty (ClassField.TameChar.one : ClassField.TameChar D.E (D.M * D.N))

private theorem standardTriangle_character (z : Bool) (i n : ℕ) (hn : n + 1 ≤ D.m)
    (ϑ : MFoldTwist D.E (D.M * D.N) D.m)
    (p q K : Type) [Fintype p] [Fintype q] [Fintype K]
    (h_rank : card p + card q = card K) (h_even : Even (card K)) :
    gridLiftChar D.chiZero D.chiM (2 * D.halfGap) ϑ.toTameChar (!z) (n + i + 1) (card p) *
        ThetaLift.oppositeChar
          (fun (L : Type) [Fintype L] ↦
            gridLiftChar D.chiZero D.chiM (2 * D.halfGap) ϑ.toTameChar (!z) i (card L)) q =
      rankTwist ((D.quotientPair ⟨n + 1, n.succ_pos, hn⟩).character *
        (ThetaLift.Exchange.gridTriangleTwist z ϑ).toAutChar ^ (n + 1)) K := by
  simpa only [gridChar, leftPairChar, AdmissibleData.TowerRanks.gap, Nat.zero_add, triangleTwist,
    ThetaLift.Exchange.gridTriangleTwist] using!
    D.gridSquare_character_product z i n hn ϑ p q K h_rank h_even

/-- The lifts on the standard grid admit descents satisfying the triangle laws. -/
theorem exists_isTriangle_standard (z : Bool) :
    ∃ d : MFoldTwist D.E (D.M * D.N) D.m → ∀ i n,
        D.TriangleForm z i (n + 1) →ₗ[ℂ] D.TriangleForm z (i + 1) n,
      IsTriangle D.m (D.triangleGLCard z) (D.triangleLift z) d
        (fun i ↦ (D.triangleRowIsometry z i).toLinearIsometry.comp (D.triangleBase z).subtypeₗᵢ) := by
  have := D.standardTriangle_chosen_nonempty
  have h := ThetaLift.Exchange.exists_isTriangle_of_grid
    (E := D.E) (A := D.RowIndex) (J := Σ i : Fin 2, D.ChosenPlace i)
    (r := D.r) (k := D.k) (t := D.t) (m := D.m) (halfGap := D.halfGap) (level := D.M * D.N)
    (number := D.basisNumber) (z := z) (weight := D.weight)
    (base := D.chiZero) (levelChar := D.chiM)
    (G := fun i n ↦ D.gridSpace i z 0 n) (h_opposite := fun _ ↦ rfl)
    (corner := D.triangleCornerLevel z) (v := D.standardTriangleChosen)
    (depth := D.triangleExponent z) (h_apart := D.standardTriangle_apart z) (pairs := D.quotientPair)
    D.k_pos D.k_add_t_add_one_le_halfGap D.r_add_one D.r_add_six_le_t D.r_odd D.t_odd
    (fun _ hn ↦ D.triangle_downBlock_separation z hn) D.chiZero_hasWeight D.chiM_hasWeight
    (fun ϑ ↦ (D.triangleCornerLevel_bounds z ϑ).1)
    (D.triangleCornerLevel_bounds z 1).2
    (fun i _ ϑ w hw ↦ by
      simpa only [Nat.zero_add] using D.gridChar_tamePart_eq_one_off_triangleModulus z ϑ i w hw)
    (fun _ _ ↦ rfl) (D.isTameFor_triangleModulus_quotient z)
    (fun i n hn ϑ p q K _ _ _ h_rank h_even ↦
      D.standardTriangle_character z i n hn ϑ p q K h_rank h_even)
  exact h


/-- The lower standard grid admits one family of descents satisfying both the triangle laws
and the specified square moduli. -/
theorem exists_isTriangle_and_hasSquareModuli_standard :
    ∃ d : MFoldTwist D.E (D.M * D.N) D.m → ∀ i n,
        D.TriangleForm false i (n + 1) →ₗ[ℂ] D.TriangleForm false (i + 1) n,
      IsTriangle D.m (D.triangleGLCard false) (D.triangleLift false) d
        (fun i ↦ (D.triangleRowIsometry false i).toLinearIsometry.comp (D.triangleBase false).subtypeₗᵢ) ∧
      HasSquareModuli D.m (D.triangleGLCard false)
        (fun c (b : Multiplicative ℤ × (MFoldTwist D.E (D.M * D.N) D.m → ℝ)) ↦
          HasAbsUpToNormPower (fun ϑ : MFoldTwist D.E (D.M * D.N) D.m ↦ ϑ.normQ) c b.2 b.1.toAdd)
        (fun i k ↦ (Multiplicative.ofAdd ((D.t : ℤ) ^ 2),
          ThetaLift.quotientRatio (ThetaLift.untwistedLiftChar D.chiZero D.chiM D.gap)
            {w : FinPlace D.E | D.IsChosen w} D.t i k))
        (Multiplicative.ofAdd ((D.t : ℤ) ^ 2), 1) (D.triangleLift false) d := by
  have := D.standardTriangle_chosen_nonempty
  have h := ThetaLift.Exchange.exists_isTriangle_and_hasSquareModuli_of_lowerGrid
    (E := D.E) (A := D.RowIndex) (J := Σ i : Fin 2, D.ChosenPlace i)
    (r := D.r) (k := D.k) (t := D.t) (m := D.m) (halfGap := D.halfGap) (level := D.M * D.N)
    (number := D.basisNumber) (weight := D.weight)
    (base := D.chiZero) (levelChar := D.chiM)
    (G := fun i n ↦ D.gridSpace i false 0 n) (h_opposite := fun _ ↦ rfl)
    (corner := D.triangleCornerLevel false) (v := D.standardTriangleChosen)
    (h_apart := D.standardTriangle_apart false) (pairs := D.quotientPair)
    D.k_pos D.k_add_t_add_one_le_halfGap D.r_add_one D.r_add_six_le_t D.r_odd D.t_odd
    (fun _ hn ↦ D.triangle_downBlock_separation false hn) D.chiZero_hasWeight D.chiM_hasWeight
    (fun ϑ ↦ (D.triangleCornerLevel_bounds false ϑ).1)
    (D.triangleCornerLevel_bounds false 1).2
    (fun i _ ϑ w hw ↦ by
      simpa only [Nat.zero_add, Bool.not_false] using D.gridChar_tamePart_eq_one_off_triangleModulus false ϑ i w hw)
    (fun _ _ ↦ rfl) (D.isTameFor_triangleModulus_quotient false)
    (fun i n hn ϑ p q K _ _ _ h_rank h_even ↦
      D.standardTriangle_character false i n hn ϑ p q K h_rank h_even)
    D.range_chosenPlace D.finite_isChosen (fun _ ↦ rfl)
    (fun n i ↦ ThetaLift.quotientPair_character D.chiZero D.chiM D.gap i n.val)
    (fun ϑ ↦ ClassField.TameChar.disjoint_divides_Q ϑ.toTameChar D.piM D.piM_mul_star)
  exact h

end AdmissibleData

end

end
