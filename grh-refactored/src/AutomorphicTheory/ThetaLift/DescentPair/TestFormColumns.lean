module

public import AutomorphicTheory.ThetaLift.DescentPair.CharacterPairLift
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.ChosenPlaceResidues
public import AutomorphicTheory.ThetaLift.DescentPair.PointForms
public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs

/-!
# Columns and point forms for the four-block test form

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField MatrixAlgebra NumberFields SchurModule UnitaryGroups Weil

@[expose] public section

open ThetaLift

open Exchange

namespace ThetaLift

open Matrix LevelPlaces

variable {E : Type} [Field E] [CMType E] {z : ℕ}

/-- Reduce the first block at the chosen place and append three standard basis columns.
The fourth block uses the supplied coordinate embedding. The former name
`AdmissibleData.stackWithBasisColumns` specialized the construction to the standard data. -/
noncomputable def stackWithBasisColumns (X : LevelPlaces E) (last : Unit ↪ Fin (2 * z - 20))
    (x₀ : Matrix (Fin 12) Unit (X.levelModulus 1 false).ResidueRing)
    (i : X.ChosenIndex) :
    Matrix (RankOneIndex z) Unit (ResField (X.placeAt (.inl i))) :=
  fromRows
    (fromRows (x₀.map (Weil.Rows.modulusResidue _ (ThetaLift.Rows.places_levelModulus_false.ge ⟨_, rfl⟩)))
      (fromRows (inclMatrix _ arbitraryIndexEmbedding) (inclMatrix _ arbitraryIndexEmbedding)))
    (inclMatrix _ last)

/-- The last block is a basis column, so the stacked column acts injectively.
The former name `AdmissibleData.stackWithBasisColumns_injective` specialized this to the standard data. -/
lemma stackWithBasisColumns_injective (X : LevelPlaces E) (last : Unit ↪ Fin (2 * z - 20))
    (x₀ : Matrix (Fin 12) Unit (X.levelModulus 1 false).ResidueRing)
    (i : X.ChosenIndex) :
    (stackWithBasisColumns X last x₀ i).mulVec.Injective := by
  intro v v' h_eq
  simp only [stackWithBasisColumns, fromRows_mulVec] at h_eq
  exact inclMatrix_mulVecLin_injective _ _ (funext fun k ↦ congrFun h_eq (.inr k))

open Rows in
/-- Construct a point form at the block-diagonal element with coordinates `(1, h₂, h₃, h₁)`,
using the stacked columns at the chosen places and the row `e` at the twist places.
The former name `AdmissibleData.monomialBlockForm` used the integral Weyl coefficients of a monomial
for `c`. -/
noncomputable def fourBlockPointForm [WeilData E]
    (O : DescentPair E Unit (RankOneIndex z))
    (last : Unit ↪ Fin (2 * z - 20)) (e : Unit ↪ RankOneIndex z)
    (x₀ : Matrix (Fin 12) Unit (O.levelModulus 1 false).ResidueRing)
    (c : WeylIndex (RankOneIndex z) O.columnCount → ℤ)
    (h₁ : Gf E (Fin (2 * z - 20))) (h₂ h₃ : Gf E (Fin 4)) : O.FormV :=
  pointForm (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (h₂, h₃)), h₁))
    (stackWithBasisColumns_injective O.toLevelPlaces last x₀) e ((↑) ∘ c)

end ThetaLift

end
