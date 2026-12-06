module

public import AutomorphicTheory.Weil.YoungDiagram.Parameters.CentreSystem

/-!
# Centres of grids and descent pairs

The base entries are `2 * targetParameter n + z.toNat`. Each full grid
has two families of centres, and a descent pair uses one down centre.

## Relation to the literature

Source: undetermined.
-/

open Analysis DiscreteSeries FormalSeries MatrixAlgebra NumberFields SchurModule Weil

@[expose] public section


namespace Weil

open Finset Function

/-- For the given centre set, the two families have centres `±liftWeight (l + 1)`
and lengths `t + z.toNat` and `t - z.toNat`. The stem consists of
`2 * targetParameter n + z.toNat` for `n < r + z.toNat`. -/
def gridCentresOn (r t : ℕ) (z : Bool) (centres : Finset (ℕ ⊕ ℕ))
    (targetParameter : ℕ → ℤ) (liftWeight : ℕ → ℕ) : CentreSystem (ℕ ⊕ ℕ) where
  centres := centres
  centre := Sum.elim (fun l : ℕ ↦ liftWeight (l + 1)) fun l : ℕ ↦ -liftWeight (l + 1)
  length := Sum.elim (fun _ : ℕ ↦ t + z.toNat) fun _ : ℕ ↦ t - z.toNat
  isUp := Sum.isLeft
  stem := (range (r + z.toNat)).image fun n : ℕ ↦ 2 * targetParameter n + z.toNat

/-- The full grid has both families of centres indexed by `l < m`. -/
def gridCentresAt (r t m : ℕ) (z : Bool) (targetParameter : ℕ → ℤ) (liftWeight : ℕ → ℕ) :
    CentreSystem (ℕ ⊕ ℕ) :=
  gridCentresOn r t z ((range m).disjSum (range m)) targetParameter liftWeight

/-- The centres of the full grid are indexed by the two copies of `range m`. -/
@[simp]
lemma gridCentresAt_centres (r t m : ℕ) (z : Bool) (targetParameter : ℕ → ℤ)
    (liftWeight : ℕ → ℕ) :
    (gridCentresAt r t m z targetParameter liftWeight).centres = (range m).disjSum (range m) :=
  rfl

/-- The descent at stage `j` has the single down centre indexed by `j - 1`
and a block of length `t`. -/
def descentCentresAt (r t j : ℕ) (targetParameter : ℕ → ℤ) (liftWeight : ℕ → ℕ) :
    CentreSystem (ℕ ⊕ ℕ) :=
  gridCentresOn r t false {.inr (j - 1)} targetParameter liftWeight

/-- The stem has `r + z.toNat` entries if the target parameter is injective. -/
lemma card_stem_gridCentresAt (r t m : ℕ) (z : Bool) (targetParameter : ℕ → ℤ)
    (liftWeight : ℕ → ℕ) (h_target : Injective targetParameter) :
    #((gridCentresAt r t m z targetParameter liftWeight).stem) = r + z.toNat := by
  have h_inj : Injective fun n : ℕ ↦ 2 * targetParameter n + (z.toNat : ℤ) :=
    fun a b h ↦ h_target (by simpa using h)
  rw [gridCentresAt, gridCentresOn, card_image_of_injective _ h_inj, card_range]

/-- For a positive stage `j`, the down centre is `-liftWeight j`. -/
lemma descentCentresAt_centre (r t j : ℕ) (targetParameter : ℕ → ℤ) (liftWeight : ℕ → ℕ)
    (hj : 1 ≤ j) : (descentCentresAt r t j targetParameter liftWeight).centre (.inr (j - 1)) =
      -(liftWeight j : ℤ) := by
  simp [descentCentresAt, gridCentresOn, Nat.sub_add_cancel hj]

/-- With the down centre present, every entry of the descent parameter has sign `+1`. -/
lemma sign_descentCentresAt (r t j : ℕ) (targetParameter : ℕ → ℤ) (liftWeight : ℕ → ℕ)
    (y : ℤ) :
    (descentCentresAt r t j targetParameter liftWeight).sign (insert (.inr (j - 1)) ∅) y = 1 := by
  simp [CentreSystem.sign, descentCentresAt, gridCentresOn]

end Weil
