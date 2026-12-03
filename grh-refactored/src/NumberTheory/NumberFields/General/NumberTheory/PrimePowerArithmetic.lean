module

public import NumberTheory.NumberFields.General.Algebra.AdicCompletion

/-! # Elementary arithmetic of powers of a fixed prime -/

open MatrixAlgebra NumberFields

@[expose] public section

namespace NumberFields.Selmer

open NeZero ZMod

variable {p : ℕ} [ThePrime p] {f : ℕ} [NeZero f]

/-- For `f ≠ 0`, the prime `p` does not divide `p ^ f - 1`. -/
lemma not_dvd_pow_sub_one : ¬p ∣ p ^ f - 1 := by simp [← natCast_eq_zero_iff, pos, ne, natCast_self]

end NumberFields.Selmer
