module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Hecke evaluation points for the carrier exchanges

## Relation to the literature

Source: undetermined.
-/

@[expose] public section

namespace Exchange

open Finset

/-- The point `z_±` of the pair of sign `s`: it is `m` for `s = 1` and `m / 2` for `s = -1`. -/
def signPoint (m : ℕ) (s : ℤˣ) : ℕ := if s = 1 then m else m / 2

/-- The number `z_* = 7 (m / 2) + k / 2`, the point of the pair of the third exchange. Here
`m` is the chain length and `k` is the rank of the source. -/
def mainPairPoint (m k : ℕ) : ℕ := 7 * (m / 2) + k / 2

/-- The upper interval `7 (m / 2) < z ≤ mainPairPoint` for the lift character. -/
def heckeMainIndices (m k : ℕ) : Finset ℕ :=
  Ioc (7 * (m / 2)) (mainPairPoint m k)

/-- The remaining factors: `1 ≤ z ≤ 7 (m / 2)` for the lift character, and
`1 ≤ z ≤ signPoint m s` for the two signed characters. The former name
`heckeRamifiedIndices` referred to the lower factors bounded using ramified pairs. -/
def lowerExchangeRatioIndices (m : ℕ) : Finset (Σ _ : Option ℤˣ, ℕ) :=
  univ.sigma fun i ↦ Ioc 0 (i.elim (7 * (m / 2)) (signPoint m))

/-- The main interval has length `k / 2`. -/
lemma two_mul_card_heckeMainIndices (m k : ℕ) (hk : Even k) :
    2 * #(heckeMainIndices m k) = k := by
  simp [heckeMainIndices, mainPairPoint, Nat.mul_div_cancel' hk.two_dvd]

/-- The remaining intervals have total length `5 m`. -/
lemma card_lowerExchangeRatioIndices (m : ℕ) (hm : Even m) :
    #(lowerExchangeRatioIndices m) = 5 * m := by
  have h_card : #(lowerExchangeRatioIndices m) = 7 * (m / 2) + (m + m / 2) := by
    have h_ne : (1 : ℤˣ) ≠ -1 := by decide
    simp [lowerExchangeRatioIndices, signPoint, Finset.sum_pair h_ne, h_ne.symm]
  obtain ⟨m', hm' : m = m' + m'⟩ := hm
  omega

end Exchange
