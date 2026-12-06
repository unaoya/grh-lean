module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import KeyTheorems.GoodTwists.Denominators.TwistValuationBounds
public import KeyTheorems.GoodTwists.LiftRepresentations.LevelAndWeights
public import NumberTheory.NumberFields.General.NumberTheory.PadicLimitsValuation

/-! # Orders and cardinalities at the two admissible level primes -/

open AutomorphicForm CyclotomicTower NumberField NumberFields PadicHodge Selmer UnitaryGroups

@[expose] public section

namespace GoodTwists.Selmer

open CyclotomicTower.Parameters CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer
open Finset Matrix

attribute [local instance low] Fintype.ofFinite

variable {P : Parameters} {s : ℕ} {a : 𝓞 (P.E s)} {q : Fin 2 → ℕ}
  [∀ i, Fact (q i).Prime]
  (h_split : ∀ i, q i ≡ 1 [MOD P.q₁ s * P.d])
  (h_norm : ∀ i, a * star a = q i * q i.rev ∧ (q i).Coprime (q i.rev))

include h_split h_norm in
/-- At a level prime, `q i ^ d - 1` divides the product of the residue group
orders whenever `1 ≤ d ≤ rank`. Formerly `New.Selmer.levelPrime_pow_sub_one_dvd_chosenGroupOrder`. -/
lemma levelPrime_pow_sub_one_dvd_residueLinearGroupOrder {i : Fin 2} {d rank : ℕ}
    (hd : d ∈ Set.Icc 1 rank) :
    q i ^ d - 1 ∣ residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a q) rank := by
  let w := infinitePlaceEquivAbovePrimeDividing (h_split i) (h_norm i) 1
  have h_above : (q i : 𝓞 (P.E s)) ∈ w.val.asIdeal := w.2.2
  calc
    q i ^ d - 1 ∣ Nat.card (GL (Fin d) (ResField w.val)) := by
      grw [card_GL_field, ← dvd_prod_of_mem _ (mem_univ ⟨0, hd.1⟩), Fintype.card_eq_nat_card,
        card_ResField, q_eq_of_modEq_one (h_split i) h_above, pow_zero]
    _ ∣ Nat.card (∀ x, GL (Fin d) (ResField (FinPlace.ofAbovePrimeDividing a q x))) := by
      grw [Nat.card_pi, ← dvd_prod_of_mem _ (mem_univ ⟨i, w⟩), FinPlace.ofAbovePrimeDividing]
    _ ∣ _ := card_GL_dvd_residueLinearGroupOrder _ (by simpa using hd.2)

include h_split h_norm in
/-- The valuation of `q i ^ d - 1` is bounded by the valuation of the product of
the residue group orders. Formerly `New.Selmer.ellVal_levelPrime_pow_sub_one_le`. -/
lemma ellVal_levelPrime_pow_sub_one_le (p : ℕ) [ThePrime p] (i : Fin 2) {d rank : ℕ}
    (hd : d ∈ Set.Icc 1 rank) :
    ellVal (q i ^ d - 1 : PadicAlgCl p) ≤
      padicValNat p (residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a q) rank) := by
  simpa [NeZero.pos, ellVal_natCast, NeZero.ne] using
    dvd_iff_ellVal_le.1 (levelPrime_pow_sub_one_dvd_residueLinearGroupOrder h_split h_norm hd).natCast

include h_split h_norm in
/-- There are at most four times the number of infinite places in any finite set
of places above the two split primes. Formerly `New.Selmer.card_le_of_subset_placesAboveM`. -/
lemma card_le_of_subset_placesAbovePrimes {T : Finset (FinPlace (P.E s))}
    (hT : ↑T ⊆ placesAbovePrimes (P.E s) q) :
    #T ≤ 4 * Core.numInfPlaces (P.E s) := by
  let place (x : Fin 2 × (Σ i, FinPlace.AbovePrimeDividing a (q i))) : FinPlace (P.E s) :=
    star^[x.1] x.2.snd.val
  have surj : Set.SurjOn place (SetLike.coe univ) T := fun v hv ↦ by
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, (q i : 𝓞 (P.E s)) ∈ v.asIdeal := hT hv
    by_cases hG : a ∈ v.asIdeal
    · exact ⟨⟨0, i, v, hG, hi⟩, by simp [place]⟩
    · exact ⟨⟨1, i, star v, (divides_star_iff_ofAbovePrimeDividing h_split h_norm hi).2 hG,
        by simpa⟩, by simp [place]⟩
  have h_card (i : Fin 2) :
      Fintype.card (FinPlace.AbovePrimeDividing a (q i)) = Core.numInfPlaces (P.E s) :=
    card_abovePrimeDividing (h_split i) (h_norm i)
  have h_le : #T ≤ #(univ : Finset (Fin 2 × (Σ i, FinPlace.AbovePrimeDividing a (q i)))) :=
    card_le_card_of_surjOn place surj
  simpa [h_card, ← mul_assoc, ← two_mul] using h_le

/-- The chosen place with label `1` above the level prime selected away from `p`.
Formerly `New.Selmer.offPrimeChosenPlace`. -/
noncomputable def offPrimeChosenPlace (p : ℕ) : FinPlace (P.E s) :=
  let i := offPrimeLevelIndex q p
  (infinitePlaceEquivAbovePrimeDividing (h_split i) (h_norm i) 1).val

/-- The selected place is away from `p` and has the norm of its level prime.
Formerly `New.Selmer.offPrimeChosenPlace_spec`. -/
lemma offPrimeChosenPlace_spec (p : ℕ) [ThePrime p] (h_distinct : q 0 ≠ q 1) :
    a ∈ (offPrimeChosenPlace h_split h_norm p).asIdeal ∧
      offPrimeChosenPlace h_split h_norm p ∈ placesAbovePrimes (P.E s) q \ placesDividing (P.E s) p ∧
      (offPrimeChosenPlace h_split h_norm p).q = q (offPrimeLevelIndex q p) := by
  let i := offPrimeLevelIndex q p
  let w := infinitePlaceEquivAbovePrimeDividing (h_split i) (h_norm i) 1
  have hi : q i ≠ p := offPrimeLevelIndex_ne h_distinct p
  have h_off : w.val ∉ placesDividing (P.E s) p :=
    fun hℓ ↦ hi ((FinPlace.charP_quotient w.val w.prop.2).eq _
      (FinPlace.charP_quotient w.val hℓ))
  exact ⟨w.prop.1, ⟨⟨i, w.prop.2⟩, h_off⟩, q_eq_of_modEq_one (h_split i) w.prop.2⟩

end GoodTwists.Selmer
