module

public import Representations.DiscreteSeries.HarishChandra.Parameters

/-!
# Ordering a signed basis by sign and number

## Relation to the literature

Source: undetermined.
-/

@[expose] public section


namespace DiscreteSeries

/-- List positive vectors in reverse numerical order before the negative vectors in numerical
order. Formerly `AdmissibleData.orderW` for the signed basis of the standard lift. -/
def positiveFirstOrder {I : Type} (s : I → ℤˣ) (number : I → ℕ) (i : I) : ℤ :=
  if s i = 1 then -1 - number i else number i

/-- Numbers that are injective within each sign give a positive-first order on the whole basis. -/
theorem isPosFirstOrder_positiveFirstOrder {I : Type} (s : I → ℤˣ) (number : I → ℕ)
    (h_number : ∀ ⦃i j⦄, s i = s j → number i = number j → i = j) :
    IsPosFirstOrder s (positiveFirstOrder s number) := by
  refine ⟨?_, ?_⟩
  · intro i j h_eq
    rcases Int.units_eq_one_or (s i) with hi | hi <;>
      rcases Int.units_eq_one_or (s j) with hj | hj
    · apply h_number (hi.trans hj.symm)
      simp [positiveFirstOrder, hi, hj] at h_eq
      omega
    · simp [positiveFirstOrder, hi, hj] at h_eq
      omega
    · simp [positiveFirstOrder, hi, hj] at h_eq
      omega
    · apply h_number (hi.trans hj.symm)
      simpa [positiveFirstOrder, hi, hj] using h_eq
  · intro i j hi hj
    simp [positiveFirstOrder, hi, hj]
    omega

end DiscreteSeries
