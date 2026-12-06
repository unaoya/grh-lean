module

public import AutomorphicTheory.AutomorphicForm.Levels.ChosenLevel
public import AutomorphicTheory.AutomorphicForm.Levels.FirstFactorModulus
public import KeyTheorems.GoodTwists.RegularFamily.LevelBounds
public import KeyTheorems.GoodTwists.RegularFamily.Twisting.IntegralLValueMeasures

/-! # Integral L-value measures at split levels

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open Rows

open GoodTwists
open Selmer Submodule GaloisRep Polynomial Multiset Finset Real

namespace ClassField.CriticalPair

open NumberField LevelPlaces

/-- At a level defined by a generator of norm `q 0 * q 1` for two split primes, the algebraic
parts form an integral measure. The rank bound at one prime gives rank-one freeness and
divisibility of stabilizer orders by the ambient residue group order. -/
theorem integralAlgebraicPartAtLevel_measure_spec_of_splitGenerator
    {P : Parameters} {s modulus pointUpper : ℕ} {weightUpper : ℝ}
    {n : Type} [Fintype n] [DecidableEq n] [Nontrivial (InfinitePlace (P.E s))]
    {allowed : Set (FinPlace (P.E s))} {pair : CriticalPair (P.E s) allowed pointUpper weightUpper}
    (H : pair.HasLiftRank n) {q : Fin 2 → ℕ} {a : RingOfIntegers (P.E s)}
    (h_splitNorm : P.IsSplitPrimeProductNorm s q a)
    (i : Fin 2) (h_small : (2 * Fintype.card n) ^ 2 < q i)
    {ambientRank : ℕ} (h_rank : Fintype.card n ≤ ambientRank)
    (h_chosen : Set.range (FinPlace.ofAbovePrimeDividing a q) = allowed)
    (h_apart : ∀ ϑ : TameChar (P.E s) modulus,
      IsConjApart (Sum.elim (FinPlace.ofAbovePrimeDividing a q)
        (Subtype.val : ↥ϑ.Q → FinPlace (P.E s))))
    (scale : ℂ) (h_scale : scale ≠ 0)
    (h_scale_int : ∀ (p : ℕ) [Fact p.Prime], ∀ j : PadicPlace p, ‖j.ιₚ (star scale)‖ ≤ 1) :
    let w := FinPlace.ofAbovePrimeDividing a q
    let M := q 0 * q 1
    let A := residueLinearGroupOrder w ambientRank
    let _ (j : Fin 2) : Fact (q j).Prime := ⟨h_splitNorm.prime j⟩
    let _ : NeZero M := ⟨Nat.mul_ne_zero (h_splitNorm.prime 0).ne_zero
      (h_splitNorm.prime 1).ne_zero⟩
    pair.IsIntegralLValueMeasure fun ϑ ↦
      let S := ofFamilyAndFinset w ϑ.Q (h_apart ϑ)
      pair.integralAlgebraicPartAtLevel H ϑ S
        (pair.mul_tamePart_eq_one_of_subset ϑ S h_chosen.symm.subset
          (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)) scale M (Core.numInfPlaces (P.E s)) A := by
  intro w M A _ _
  have h_factors := h_splitNorm.mul_star_eq_prime_mul_coprime
  refine integralAlgebraicPartAtLevel_measure_spec H w h_chosen h_apart scale h_scale M A
    ?_ ?_ ?_ h_scale_int
  · intro ϑ
    simpa only [TameChar.normQ, pow_one, M] using
      mul_twistNorm_mem_levelModulus_of_splitPrimeProductNorm q h_splitNorm ϑ.Q (h_apart ϑ) 1
  · have h_card : Fintype.card Unit ≤ Fintype.card n := by
      rw [Fintype.card_unit, H.1]
      have h_point := H.2
      omega
    exact classAut_eq_bot_of_le_levelOf_twoPrimeDivisors q i (h_splitNorm.modEq_one i) (h_factors i)
      (Nat.two_mul_sq_lt_of_le h_card h_small) le_rfl
  · intro K hK g
    exact card_classAut_dvd_residueLinearGroupOrder_of_twoPrimeDivisors q i (h_splitNorm.modEq_one i)
      (h_factors i) h_small h_rank hK g

end ClassField.CriticalPair
