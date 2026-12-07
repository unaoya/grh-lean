module

public import AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeNotation

/-!
# The scale for the exponential at non-split primes

The valuation of the normalized product `ϖ ^ (p + 1) * π_p / p` is `1 / (p - 1)` at a non-split
prime when `ϖ` has the valuation `varpiValuation d p`. The inert calculation also evaluates the
scale before multiplication by `π_p`.

## Relation to the literature

Source: undetermined.
-/

open Analysis ClassField Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups

@[expose] public section


namespace CyclotomicTower

end CyclotomicTower
namespace ThetaFunction.CMLattice
open CyclotomicTower

variable {d p : ℕ} [PrimeSevenModEight d] [Fact p.Prime]

/-- Let `d` be a prime `≡ 7 mod 8` (the class `PrimeSevenModEight d`). At a prime `p` inert in
`ℚ(√-d)` (that is, `(p / d) = -1`), `ρ_p (p + 1) = 1 / (p - 1)` for
`ρ_p = varpiValuation d p = 1 / (p² - 1)`. -/
lemma varpiValuation_mul_add_one_of_inert (h_inert : chiK d p = -1) :
    varpiValuation d p * (p + 1) = 1 / (p - 1) := by
  have hp : (1 : ℝ) < p := mod_cast Fact.out (p := p.Prime).one_lt
  have h_factor : (p : ℝ) ^ 2 - 1 = (p - 1) * (p + 1) := by ring
  rw [varpiValuation_of_inert h_inert, h_factor]
  field_simp [sub_ne_zero.2 hp.ne']

end ThetaFunction.CMLattice
namespace CyclotomicTower

/-- Let `p` be non-split in `K = ℚ(√-d)` (`χ_K(p) ≠ 1`) and let `ϖ` have valuation
`ρ_p = varpiValuation d p`, which is `1 / (p² - 1)` if `p` is inert and `1 / (2 p - 2)` if
`p = d`. Then `c_ϖ π_p` has valuation `1 / (p - 1)`, where `c_ϖ = ϖ ^ (p + 1) / p` and `π_p` is
`√-d` if `p = d` and `p` otherwise. -/
lemma norm_pow_succ_div_mul_piPrimeInt (d : ℕ) [PrimeSevenModEight d] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp : chiK d p ≠ 1) {ϖ : ℂ_[p]} (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p)) :
    ‖ϖ ^ (p + 1) / p * (piPrimeInt d : PadicComplexInt p)‖ = p ^ (-(1 / (p - 1)) : ℝ) := by
  -- The valuations of `ϖ ^ (p + 1)`, `1 / p` and `π_p` add up to `1 / (p - 1)`.
  have hp_gt : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have h_exponent :
      -varpiValuation d p * (p + 1) + 1 + -piPrimeValuation d p = -(1 / (p - 1)) := by
    have hp_sub : (p : ℝ) - 1 ≠ 0 := by linarith
    obtain ⟨rfl, -⟩ | ⟨h_ne, h_split | h_inert⟩ := chiK_cases d p
    · grind [varpiValuation_self, piPrimeValuation_self]
    · exact absurd h_split hp
    · rw [neg_mul, CMLattice.varpiValuation_mul_add_one_of_inert h_inert,
        piPrimeValuation_of_ne h_ne]
      ring
  rw [norm_mul, norm_div, norm_pow, hϖ, norm_p_eq_inv, norm_piPrimeInt, ← h_exponent,
    Real.rpow_add (by positivity), Real.rpow_add (by positivity), Real.rpow_one, div_inv_eq_mul,
    ← Real.rpow_mul_natCast (by positivity), Nat.cast_add, Nat.cast_one]

end CyclotomicTower
