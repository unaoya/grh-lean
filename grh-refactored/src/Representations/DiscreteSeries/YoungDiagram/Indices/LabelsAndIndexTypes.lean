module

public import Representations.DiscreteSeries.YoungDiagram.General.RowBasis

/-! # Row indices from numbers -/

@[expose] public section


namespace DiscreteSeries

/-- Invert a numbering, capping the input at the last number of the nonempty range. -/
def indexOfNumber {I : Type*} {r : ℕ} (number : I ≃ Fin r)
    (hr : 0 < r) (i : ℕ) : I :=
  indexOfCappedNumber number ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ i

end DiscreteSeries

end
