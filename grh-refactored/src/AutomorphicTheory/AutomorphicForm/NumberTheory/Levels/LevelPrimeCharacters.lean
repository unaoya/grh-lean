module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.DiagonalPoints
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.LevelPrimePlaces

/-!
# Split level diagonal points and their character factors

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm CyclotomicTower MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section


noncomputable section

open Matrix Finset Valued WithZero IsSplitLevel Gf in
open scoped Classical in
/-- At a split prime of the cyclotomic tower, the weight embedding reads a diagonal
modification at the conjugate of the place induced by the infinite place. -/
lemma _root_.CyclotomicTower.Parameters.map_adeleExtension_weightEmbedding_levelDiagonalPoint
    (P : Parameters) (s N : ℕ) [Fact N.Prime] [PadicPlace N]
    (h_split : N ≡ 1 [MOD P.q₁ s * P.d])
    (n : Type) [Fintype n] [DecidableEq n] (S : Finset (FinPlace (P.E s))) (τ : P.Φ s) :
    let : IsSplitLevel (P.conjugateInducedPlaces s N) N :=
      P.isSplitLevel_conjugateInducedPlaces s N h_split
    GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ))
        (IsSplitLevel.levelDiagonalPoint (N := N) (P.conjugateInducedPlaces s N) n S).val =
      diagGL fun i : n ⊕ Unit ↦ if i.isLeft then 1 else
        if star (inducedPlace τ) ∈ S then .mk0 ↑N NeZero.out else 1 := by
  intro splitLevel
  have h_place : placeOfEmb (weightEmbedding ιₚ τ) = star (inducedPlace τ) := by
    simp [inducedPlace, placeOfEmb_comp_star]
  have h_mem : placeOfEmb (weightEmbedding ιₚ τ) ∈ P.conjugateInducedPlaces s N :=
    h_place.symm ▸ P.star_inducedPlace_mem_conjugateInducedPlaces s N τ
  simpa only [h_place] using IsSplitLevel.map_adeleExtension_levelDiagonalPoint
    (P.conjugateInducedPlaces s N) n S (weightEmbedding ιₚ τ) h_mem

namespace AutomorphicForm.IsSplitLevel

open SemilocalField

/-- The ratio of the determinant-character values at the source and target
diagonals of the split level. -/
noncomputable abbrev upCommutationFactor
    {E : Type} [Field E] [CMType E] {N : ℕ} [Fact N.Prime]
    (S : Finset (FinPlace E)) [IsSplitLevel S N]
    (source target : Type) [Fintype source] [DecidableEq source] [Fintype target] [DecidableEq target]
    (χ₀ : GL (source ⊕ Unit) (LocProd S) →* ℂˣ)
    (χ₁ : GL (target ⊕ Unit) (LocProd S) →* ℂˣ) : ℂˣ :=
  χ₀ (diagN source S) / χ₁ (diagN target S)

open scoped Classical in
/-- The product of the two determinant-character values used to glue a pair
at the selected split places and their complement. -/
noncomputable abbrev gluedFactor
    {E : Type} [Field E] [CMType E] {N : ℕ} [Fact N.Prime]
    (S T : Finset (FinPlace E)) [IsSplitLevel S N]
    (source target : Type) [Fintype source] [DecidableEq source] [Fintype target] [DecidableEq target]
    (χ₀ : GL (source ⊕ Unit) (LocProd S) →* ℂˣ)
    (χ₂ : GL (target ⊕ Unit) (LocProd S) →* ℂˣ) : ℂˣ :=
  χ₂ (diagN target (S \ T)) * χ₀ (diagN source T)

end AutomorphicForm.IsSplitLevel

end
