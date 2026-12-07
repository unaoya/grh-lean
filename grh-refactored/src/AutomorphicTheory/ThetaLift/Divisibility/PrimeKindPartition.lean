module

public import Mathlib.Data.Finset.Defs

/-! # The four cases for local prime bounds -/

@[expose] public section

namespace ThetaLift

/-- A prime in the small set that satisfies the exceptional condition. -/
def IsExceptionalSmallPrime (small : Finset ℕ) (exceptional : ℕ → Prop) (p : ℕ) : Prop :=
  p ∈ small ∧ exceptional p

/-- A prime in the small set that does not satisfy the exceptional condition. -/
def IsNonexceptionalSmallPrime (small : Finset ℕ) (exceptional : ℕ → Prop) (p : ℕ) : Prop :=
  p ∈ small ∧ ¬ exceptional p

/-- The level prime, when it lies outside the small set. -/
def IsLevelPrime (small : Finset ℕ) (level p : ℕ) : Prop :=
  p ∉ small ∧ p = level

/-- A prime outside the small set that differs from the level prime. -/
def IsNeitherSmallNorLevel (small : Finset ℕ) (level p : ℕ) : Prop :=
  p ∉ small ∧ p ≠ level

/-- The cases are small exceptional, small nonexceptional, level outside `small`,
and neither small nor level. The partition applies to every `p : ℕ`. -/
theorem primeKind_partition (small : Finset ℕ) (exceptional : ℕ → Prop) (level p : ℕ) :
    IsExceptionalSmallPrime small exceptional p ∨ IsNonexceptionalSmallPrime small exceptional p ∨
      IsLevelPrime small level p ∨ IsNeitherSmallNorLevel small level p := by
  by_cases hs : p ∈ small
  · by_cases he : exceptional p
    · exact .inl ⟨hs, he⟩
    · exact .inr (.inl ⟨hs, he⟩)
  · by_cases hN : p = level
    · exact .inr (.inr (.inl ⟨hs, hN⟩))
    · exact .inr (.inr (.inr ⟨hs, hN⟩))

end ThetaLift
