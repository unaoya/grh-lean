module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Integer valuations and factorials
-/

@[expose] public section

namespace NumberFields

open Nat

/-- The `p`-adic valuation is monotone for divisibility of nonzero natural numbers. -/
lemma padicValNat_mono_of_dvd {p : ℕ} [hp : Fact p.Prime] {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    padicValNat p a ≤ padicValNat p b :=
  (padicValNat_dvd_iff_le hb).1 (pow_padicValNat_dvd.trans hab)

/-- One step of Legendre's formula: for the `p`-adic valuation `v = padicValNat p`,
`v(n!) = ⌊n / p⌋ + v(⌊n / p⌋!)`. -/
lemma padicValNat_factorial_eq_div_add {p : ℕ} [Fact p.Prime] (n : ℕ) :
    padicValNat p n ! = n / p + padicValNat p (n / p)! := by
  rw [← padicValNat_mul_div_factorial, padicValNat_factorial_mul, add_comm]

end NumberFields
