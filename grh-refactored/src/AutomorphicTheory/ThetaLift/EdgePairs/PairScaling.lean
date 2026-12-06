module

public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations

/-!
# Scaling the two row blocks of a pair of lifts

The scaling of a pair of row blocks is trivial at places above the level
prime, and satisfies the prescribed denominator conditions elsewhere.

## Relation to the literature

Source: undetermined.
-/

open NumberFields

@[expose] public section


open Exchange

namespace ThetaLift.Seesaw

open Valued

/-- The basis indices of the sum `X⁻ ⊕ X''` of two definite spaces: those of the first space are
`X ⊕ Unit` and those of the second `X'' ⊕ Unit`, `Unit` indexing a last basis vector. -/
abbrev PairIndex (X X'' : Type) : Type := (X ⊕ Unit) ⊕ X'' ⊕ Unit

/-- The index of the last basis vector `e` of the first space. -/
abbrev PairIndex.lastSource {X X'' : Type} : PairIndex X X'' := Sum.inl (Sum.inr ())

/-- The index of the last basis vector `e''` of the second space. -/
abbrev PairIndex.lastTarget {X X'' : Type} : PairIndex X X'' := Sum.inr (Sum.inr ())

variable {E X X'' : Type} [Field E] [CMType E]

/-- The factors `κ` by which the rows of the standard lattice are scaled at the places dividing
`β` and `β̄`: each is `1` or a fixed adele `δ` of norm one, and nothing happens above `N`. In the
application `β β̄` is the auxiliary level `M` and `δ` generates the ideal `(β / β̄)`. -/
structure IsScalingAtM (N : ℕ) (β : Ô E) (δ : 𝔸f E) (κ : PairIndex X X'' → 𝔸f E) : Prop where
  /-- `δ` has norm one. -/
  mul_star_self_eq_one : δ * star δ = 1
  /-- `δ` is `1` above `N`. -/
  apply_eq_one (w : FinPlace E) (hw : ↑N ∈ w.asIdeal) : δ w = 1
  /-- `β` is a unit above `N`. -/
  v_eq_one (w : FinPlace E) (hw : ↑N ∈ w.asIdeal) : v ((β : 𝔸f E) w) = 1
  /-- Each factor is `1` or `δ`. -/
  eq_one_or_eq (b : PairIndex X X'') : κ b = 1 ∨ κ b = δ
  /-- Each factor has denominator at most `β̄`. -/
  star_mul_mem (b : PairIndex X X'') : star (β : 𝔸f E) * κ b ∈ Ô E
  /-- The factors on `X⁻` have denominator at most `β`, those on `X''` at most `β̄`. -/
  selfOrConj_mul_mem (b : PairIndex X X'') : selfOrConj β b * κ b ∈ Ô E

/-- Rows of the source block remain unscaled. Every other row may be scaled
by the unitary adele `δ` if it is integral after multiplication by `β̄`.
The scaling is trivial at the places above `N`. -/
theorem IsScalingAtM.of_one_on_source {N : ℕ} {β : Ô E} {δ : unitary (𝔸f E)}
    {κ : PairIndex X X'' → 𝔸f E}
    (hδN : ∀ w : FinPlace E, ↑N ∈ w.asIdeal → δ.val w = 1)
    (hβN : ∀ w : FinPlace E, ↑N ∈ w.asIdeal → v ((β : 𝔸f E) w) = 1)
    (hβδ : star (β : 𝔸f E) * δ.val ∈ Ô E)
    (hκ : ∀ b, κ b = 1 ∨ κ b = δ.val)
    (hκ_source : ∀ a : X ⊕ Unit, κ (.inl a) = 1) :
    IsScalingAtM N β δ.val κ := by
  have hstar (b : PairIndex X X'') : star (β : 𝔸f E) * κ b ∈ Ô E := by
    rcases hκ b with h_one | h_delta
    · simpa only [h_one, mul_one] using star_mem_Ô (SetLike.coe_mem β)
    · simpa only [h_delta] using hβδ
  refine ⟨Unitary.mul_star_self_of_mem δ.property, hδN, hβN, hκ, hstar, ?_⟩
  rintro (a | b)
  · simp [selfOrConj, hκ_source]
  · simpa [selfOrConj] using hstar (.inr b)

end ThetaLift.Seesaw

end
