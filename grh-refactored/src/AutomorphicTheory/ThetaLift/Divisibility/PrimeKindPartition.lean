module

public import Mathlib.Data.Finset.Defs

/-! # The four cases for local prime bounds -/

public section

namespace ThetaLift

/-- The cases are small exceptional, small nonexceptional, level outside `small`,
and neither small nor level. The partition applies to every `p : ℕ`. -/
theorem primeKind_partition (small : Finset ℕ) (exceptional : ℕ → Prop) (level p : ℕ) :
    (p ∈ small ∧ exceptional p) ∨ (p ∈ small ∧ ¬ exceptional p) ∨
      (p ∉ small ∧ p = level) ∨ (p ∉ small ∧ p ≠ level) := by
  by_cases hs : p ∈ small
  · by_cases he : exceptional p
    · exact .inl ⟨hs, he⟩
    · exact .inr (.inl ⟨hs, he⟩)
  · by_cases hN : p = level
    · exact .inr (.inr (.inl ⟨hs, hN⟩))
    · exact .inr (.inr (.inr ⟨hs, hN⟩))

end ThetaLift
