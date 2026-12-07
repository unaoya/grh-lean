module

public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair

/-!
# Ranks, weights and level for the main summand of a theta lift

## Relation to the literature

Source: new. Ranks, weights and level for the main summands of the theta lifts in this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace GoodTwists.Selmer
end GoodTwists.Selmer

@[expose] public section


open Rows


namespace GoodTwists.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer

/-- The ranks and number of lifts that enter the bounds on the jumps of a main summand. -/
structure LiftRankBounds where
  /-- The maximal rank of the main summand. -/
  r : ℕ
  /-- The maximal length of the cyclotomic string. -/
  t : ℕ
  /-- The number of lifts. -/
  m : ℕ
  /-- The bottom rank used in the bound on the number of low jumps. -/
  k : ℕ

/-- The high Hodge–Tate weights of the lifts and their separation. -/
structure LiftWeightSchedule (E : Type*) [Field E] where
  /-- Half the separation between consecutive lift weights. -/
  halfGap : ℕ
  /-- The high weight of each lift at each infinite place. -/
  weight : ℕ → NumberField.InfinitePlace E → ℕ

/-- The two principal level primes and the finite places chosen above them. -/
structure LiftLevel (E : Type*) [Field E] [NumberField E] where
  /-- The two rational primes defining the principal level. -/
  levelPrime : Fin 2 → ℕ
  /-- The selected finite places of `E` above the level primes. -/
  chosenPlaces : Set (FinPlace E)

/-- The finite places above either of two specified rational primes. -/
def placesAbovePrimes (E : Type) [Field E] [NumberField E] (prime : Fin 2 → ℕ) : Set (FinPlace E) :=
  {v : FinPlace E | ∃ i : Fin 2, ↑(prime i) ∈ v.asIdeal}

@[simp, grind =]
lemma star_mem_placesAbovePrimes {E : Type} [Field E] [CMType E] (prime : Fin 2 → ℕ)
    {v : FinPlace E} : star v ∈ placesAbovePrimes E prime ↔ v ∈ placesAbovePrimes E prime := by
  simp [placesAbovePrimes]

/-- The finite places above the principal level primes. -/
def LiftLevel.placesAboveLevel {E : Type} [Field E] [NumberField E] (level : LiftLevel E) :
    Set (FinPlace E) :=
  placesAbovePrimes E level.levelPrime

/-- The principal level consists of distinct split primes with one place from each conjugate pair. -/
structure LiftLevel.IsSplit {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
    (level : LiftLevel E) : Prop where
  levelPrime_prime : ∀ i, (level.levelPrime i).Prime
  levelPrime_injective : Function.Injective level.levelPrime
  chosen_conj_disjoint : ∀ w ∈ level.chosenPlaces, star w ∉ level.chosenPlaces
  chosen_above_level : level.chosenPlaces ⊆ level.placesAboveLevel
  above_level_chosen_or_conj : ∀ w i, ↑(level.levelPrime i) ∈ w.asIdeal →
    w ∈ level.chosenPlaces ∨ star w ∈ level.chosenPlaces
  norm_eq_levelPrime : ∀ (w : FinPlace E) i, ↑(level.levelPrime i) ∈ w.asIdeal →
    w.q = level.levelPrime i

/-- The common order of the chosen tame characters divides the residue field orders with the
multiplicities needed for scaling primitive polynomials. -/
structure HasLiftTameOrder {E : Type} [Field E] [NumberField E] (level : LiftLevel E)
    (ω : (w : FinPlace E) → MulChar (ResField w) ℂ) (order : ℕ) : Prop where
  orderOf_at_chosen : ∀ w ∈ level.chosenPlaces, orderOf (ω w) = order
  three_dvd : 3 ∣ order
  sq_dvd_levelPrime : ∀ i, order ^ 2 ∣ level.levelPrime i - 1

/-- A positive integer divisible by the orders that occur in tame inertia in the specified ranks. -/
structure LiftLevel.IsCommonInertiaOrder {E : Type} [Field E] [NumberField E]
    (level : LiftLevel E) (maxRank groupOrder : ℕ) : Prop where
  pos : 0 < groupOrder
  pow_sub_one_dvd : ∀ i d, 1 ≤ d → d ≤ maxRank → level.levelPrime i ^ d - 1 ∣ groupOrder

/-- Multiplying by a lift index and any power of the coefficient prime cannot make a short
positive exponent divisible by the tame character order. -/
def AvoidsShortTamePowers (order p maxRank liftCount : ℕ) : Prop :=
  ∀ j ∈ Set.Icc 1 liftCount, ∀ u ∈ Set.Icc 1 (4 * maxRank + 2), ∀ b : ℕ,
    ¬order ∣ j * (p ^ b * u)

end GoodTwists.Selmer
