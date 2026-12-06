module

public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Data.Nat.Cast.Basic

/-!
# Divisibility by powers of an element with a given conjugate norm
-/

@[expose] public section

/-- If the product of an element and its conjugate is `N`, its `c`-th power
divides the image of `N ^ c`. -/
lemma NumberFields.pow_dvd_natCast_pow_of_mul_star_eq
    {R : Type*} [CommSemiring R] [Star R] {a : R} {N : ℕ}
    (h_norm : a * star a = (N : R)) (c : ℕ) :
    a ^ c ∣ ((N ^ c : ℕ) : R) := by
  rw [Nat.cast_pow, ← h_norm, mul_pow]
  exact dvd_mul_right _ _
