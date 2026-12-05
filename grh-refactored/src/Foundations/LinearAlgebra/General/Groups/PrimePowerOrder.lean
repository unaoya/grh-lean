module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Orders of elements killed by a prime power

## Relation to the literature

Source: known. The order divides every exponent that kills the element, and every divisor of
a power of a prime is a power of that prime.
-/

@[expose] public section

/-- If a power of the prime `p` kills `a`, the full order of `a` is its `p`-part. -/
lemma orderOf_eq_prime_pow_factorization {M : Type*} [Monoid M] {a : M}
    {p N : ℕ} (hp : p.Prime) (h : a ^ p ^ N = 1) :
    orderOf a = p ^ (orderOf a).factorization p := by
  obtain ⟨n, -, h_order⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one h)
  rw [h_order, Nat.factorization_pow_self hp]

end
