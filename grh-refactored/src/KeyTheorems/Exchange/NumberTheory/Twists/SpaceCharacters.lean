module

public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus

/-!
# Space characters in even total rank

## Relation to the literature

Source: undetermined. An identity between products of space characters in even total rank; no
reference is recorded here.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Exchange Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

namespace Exchange
open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

open Fintype

/-- The space character `α.spaceChar p` is the Hecke character `x ↦ α (x / x̄) υ x ^ (-p)`. In even
rank `card N = p + q` those of `α` in rank `p` and of `α'` in rank `q` multiply to the inverse of
the base change `x ↦ ν (x / x̄)` exactly if `α * α' = rankTwist ν⁻¹ N = ν⁻¹ υ ^ (card N / 2)`. -/
lemma spaceChar_mul_spaceChar_eq_iff {E : Type} [Field E] [CMType E] [WeilData E]
    {N : Type} [Fintype N] {α α' ν : AutChar E} {p q : ℕ}
    (h_card : card N = p + q) (h_even : 2 ∣ card N) :
    α.spaceChar p * α'.spaceChar q = ν.baseChange⁻¹ ↔ α * α' = rankTwist ν⁻¹ N := by
  classical
  have h_mul : α.spaceChar p * α'.spaceChar q = (α * α').spaceChar (card N) := by
    rw [h_card, AutChar.spaceChar_mul]
  rw [h_mul, ← map_inv, ← spaceChar_rankTwist h_even]
  simp only [AutChar.spaceChar, mul_left_inj, AutChar.baseChange_injective.eq_iff]

end Exchange
