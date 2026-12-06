module

public import AutomorphicTheory.AutomorphicForm.General.FreeLevelCoordinates
public import NumberTheory.ProductFormula.CoordinateMinors

/-!
# Coordinates of level forms at rational primes

## Relation to the literature

Source: new.
-/

open NumberFields ProductFormula SchurModule UnitaryGroups

@[expose] public section


namespace AutomorphicForm.LevelPlaces

open NumberField LevelForm

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {S : LevelPlaces E} {H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))}
  {χ : H →* ℂ} {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

/-- Representatives integral above the rational prime of `ι` give the integral lattice
of the level form by taking their Weyl coordinates. -/
theorem coordinateLattice_valueCoordAt
    (ι : PrimePadicIso) {r : StdClasses (levelOf S.placeAt H) → Gf E n}
    (hr : ∀ x, DoubleCoset.mk stdRatPoints (levelOf S.placeAt H) (r x) = x)
    (hr_int : ∀ x, r x ∈ integralAbove n (ι.prime : ℕ)) :
    coordinateLattice ι (valueCoordAt (χ := χ) (κ := κ) (e := e) r) = IntegralForm ι.place := by
  ext φ
  exact (coordinateLattice_mem_iff _ _ _).trans
    (mem_integralForm_iff_norm_valueCoordAt_le_one ι hr hr_int φ).symm

/-- At each rational prime, one choice of representatives gives integral coordinates
for all the embeddings above that prime. -/
theorem exists_primeValueCoords :
    ∃ c : Nat.Primes → S.LevelForm H χ κ e →ₗ[ℂ] ValueIndex H κ → ℂ,
      ∀ ι : PrimePadicIso, coordinateLattice ι (c ι.prime) = IntegralForm ι.place := by
  have h_exists (p : Nat.Primes) :
      ∃ r : StdClasses (levelOf S.placeAt H) → Gf E n,
        (∀ x, DoubleCoset.mk stdRatPoints (levelOf S.placeAt H) (r x) = x) ∧
        ∀ x, r x ∈ integralAbove n (p : ℕ) := by
    let : Fact (p : ℕ).Prime := ⟨p.prop⟩
    exact exists_reps_integralAbove (K := levelOf S.placeAt H) (p : ℕ)
  choose r hr h_int using h_exists
  exact ⟨fun p ↦ valueCoordAt (r p), fun ι ↦ coordinateLattice_valueCoordAt ι (hr ι.prime) (h_int ι.prime)⟩

end AutomorphicForm.LevelPlaces

end
