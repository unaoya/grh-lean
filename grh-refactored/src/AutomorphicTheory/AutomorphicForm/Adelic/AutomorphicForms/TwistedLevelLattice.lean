module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import NumberTheory.ProductFormula.TwistedLattice.Basic

/-!
# The twisted lattice of free level forms

For a family of lifts into forms at free levels, the local lattice consists of the forms
integral at the given p-adic embedding. The values on the classes give the coordinates
for the trivial twist.

## Relation to the literature

Source: undetermined.
-/

open MatrixAlgebra NumberFields SchurModule UnitaryGroups

@[expose] public section


noncomputable section

namespace AutomorphicForm.LevelPlaces

open LevelForm ProductFormula

variable {E n V T : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [AddCommGroup V] [Module ℂ V] [One T]
  (S : T → LevelPlaces E)
  (H : (t : T) → Subgroup (∀ i : (S t).ChosenIndex ⊕ (S t).TwistIndex,
    GL n (ResField ((S t).placeAt i))))
  (χ : ∀ t, H t →* ℂ) {κ : NumberField.InfinitePlace E → ℕ → ℕ}
  {e : NumberField.InfinitePlace E → ℤ}

/-- The twisted lattice with lift `L t` into the forms of level `H t` and character
`χ t`. At a finite place use the forms with integral values, and at the trivial twist
use the class coordinates and their block diagonal Weyl Gram matrix. -/
def twistedLatticeOfFreeLevels (L : ∀ t, V →ₗ[ℂ] (S t).LevelForm (H t) (χ t) κ e)
    (allowed : ℕ → T → Prop)
    (h_free : ∀ t (g : Gf E n), classAut stdRatPoints (levelOf (S t).placeAt (H t)) g = ⊥) :
    TwistedLattice V T where
  Space t := (S t).LevelForm (H t) (χ t) κ e
  lift := L
  IsAllowed := allowed
  lattice _ ι := IntegralForm ι.place
  norm_inner_le_one {ξ} ι _ φ hφ φ' hφ' := by
    have h_conj : φ ∈ IntegralForm ⟨ι.place.ιₚ.comp (starRingEnd ℂ)⟩ := hφ
    have h_card (g : Gf E n) :
        Nat.card (classAut stdRatPoints (levelOf (S ξ).placeAt (H ξ)) g) ∣ 1 := by
      rw [h_free ξ g, Subgroup.card_bot]
    have h_bound := norm_nsmul_inner_le_one φ φ' ι.place h_card h_conj hφ'
    rwa [one_nsmul, ι.norm_place] at h_bound
  Coord := ValueIndex (H 1) κ
  coord := valueCoord
  gramMatrix := valueMetric (H 1) κ
  posDef_gramMatrix := posDef_valueMetric
  inner_eq := inner_eq_valueCoord (h_free 1)

end AutomorphicForm.LevelPlaces

end
