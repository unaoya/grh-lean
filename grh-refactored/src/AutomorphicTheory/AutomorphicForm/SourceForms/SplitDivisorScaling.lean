module

public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelPrimes
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces

/-!
# Scaling at split divisors and congruence at the other places

The least full-order residue gives a scaling element at a split divisor.
An integral point supported at a different split prime meets the prescribed congruence level.
-/

open NumberFields UnitaryGroups

@[expose] public section

namespace AutomorphicForm

open NumberField Matrix Valued

open scoped Classical in
/-- At a divisor of a generator of split prime norm, the least natural residue
of full multiplicative order is a nonzero representative below that prime. -/
lemma find_natCast_orderOf_eq_natCard_units_at_splitDivisor
    {P : CyclotomicTower.Parameters} {s N : ℕ} [hN : Fact N.Prime]
    {a : NumberField.RingOfIntegers (P.E s)} {w : FinPlace (P.E s)}
    (h_mod : N ≡ 1 [MOD P.q₁ s * P.d]) (h_norm : a * star a = N)
    (hw : a ∈ w.asIdeal) :
    letI : Fintype (ResField w) := Fintype.ofFinite _
    let h_card : Fintype.card (ResField w) = N := by
      rw [Fintype.card_eq_nat_card, card_ResField, P.q_eq_of_modEq_one h_mod]
      simpa only [h_norm] using w.asIdeal.mul_mem_right (star a) hw
    let z := leastFullOrderResidue w N hN.out h_card
    z < N ∧ (z : ResField w) ≠ 0 ∧ orderOf (z : ResField w) = Nat.card (ResField w)ˣ := by
  intro h_card z
  let : Fintype (ResField w) := Fintype.ofFinite _
  exact Nat.find_spec (AdmissibleData.exists_natCast_orderOf_eq_natCard_units hN.out h_card)

/-- Integral points supported over a split prime larger than both primes in the
norm of the chosen generator reduce to the identity at its divisors. -/
lemma inf_supportedOn_le_levelOf_twoPrimeDivisors
    {P : CyclotomicTower.Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {a : 𝓞 (P.E s)} {N : ℕ} [Fact N.Prime]
    (p : Fin 2 → ℕ) [∀ i, Fact (p i).Prime]
    (h_mod : N ≡ 1 [MOD P.q₁ s * P.d])
    (h_split : ∀ i, p i ≡ 1 [MOD P.q₁ s * P.d])
    (h_lt : ∀ i, p i < N)
    (h_norm : a * star a = (p 0 * p 1 : ℕ))
    {S : Set (FinPlace (P.E s))}
    (h_above : ∀ w ∈ S, (N : 𝓞 (P.E s)) ∈ w.asIdeal) :
    stdLevel (P.E s) n ⊓ Gf.supportedOn n S ≤
      levelOf (n := n) (FinPlace.ofAbovePrimeDividing a p) ⊥ := by
  have h_support (u : FinPlace (P.E s)) (hu : a ∈ u.asIdeal) :
      ∃ i, (p i : 𝓞 (P.E s)) ∈ u.asIdeal := by
    have h_mem : u ∈ Set.range (FinPlace.ofAbovePrimeDividing a p) := by
      rw [FinPlace.range_ofAbovePrimeDividing h_norm]
      exact hu
    obtain ⟨⟨i, v, _, hv⟩, rfl⟩ := h_mem
    exact ⟨i, hv⟩
  have h_free (w : FinPlace (P.E s)) (hw : w ∈ S) : a ∉ w.asIdeal ∧ a ∉ (star w).asIdeal :=
    CyclotomicTower.Parameters.not_mem_and_star_not_mem_of_mem_splitPrime
      (S := {u | a ∈ u.asIdeal}) p h_mod h_split h_lt h_support (h_above w hw)
  exact (inf_supportedOn_le_principalLevel h_free).trans
    (principalLevel_le_levelOf_of_dvd (w := FinPlace.ofAbovePrimeDividing a p)
      (fun ⟨_, _, h, _⟩ ↦ h) dvd_rfl)

end AutomorphicForm
