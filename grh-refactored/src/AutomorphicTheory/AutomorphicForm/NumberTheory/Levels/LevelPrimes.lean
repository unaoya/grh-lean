module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import NumberTheory.ClassField.HeckeCharacter.Basic

/-!
# Separation of two split level primes

## Relation to the literature

Source: undetermined.
-/

open ClassField NumberFields

@[expose] public section


namespace NumberFields.FinPlace

/-- A place of norm `N` and its conjugate are outside any set whose places have smaller norm.
The standard-data form `AdmissibleData.not_isChosen_of_N_mem` uses the chosen places for that set. -/
lemma not_mem_and_star_not_mem_of_q_eq {E : Type} [Field E] [CMType E]
    {S : Set (FinPlace E)} {N : ℕ} {w : FinPlace E} (hw : w.q = N)
    (hS : ∀ u ∈ S, u.q < N) :
    w ∉ S ∧ star w ∉ S :=
  ⟨fun h ↦ (hS w h).ne hw, fun h ↦ (hS (star w) h).ne ((q_star w).trans hw)⟩

end NumberFields.FinPlace

namespace CyclotomicTower.Parameters

/-- A place above a split prime `N` and its conjugate lie outside a set of places
supported above smaller split primes of the tower. -/
lemma not_mem_and_star_not_mem_of_mem_splitPrime
    {P : Parameters} {s N : ℕ} [Fact N.Prime] {I : Type} (p : I → ℕ)
    [∀ i, Fact (p i).Prime] {S : Set (FinPlace (P.E s))}
    (hN : N ≡ 1 [MOD P.q₁ s * P.d])
    (hp : ∀ i, p i ≡ 1 [MOD P.q₁ s * P.d]) (h_lt : ∀ i, p i < N)
    (h_support : ∀ u ∈ S, ∃ i, (p i : NumberField.RingOfIntegers (P.E s)) ∈ u.asIdeal)
    {w : FinPlace (P.E s)} (hw : (N : NumberField.RingOfIntegers (P.E s)) ∈ w.asIdeal) :
    w ∉ S ∧ star w ∉ S := by
  refine FinPlace.not_mem_and_star_not_mem_of_q_eq (q_eq_of_modEq_one hN hw) ?_
  intro u hu
  obtain ⟨i, hi⟩ := h_support u hu
  rw [q_eq_of_modEq_one (hp i) hi]
  exact h_lt i

end CyclotomicTower.Parameters

namespace ClassField

/-- The quotient of a finite idele by its conjugate is one where both components are one. -/
lemma divStar_apply_eq_one_of_apply_eq_one {E : Type} [Field E] [CMType E]
    (c : (𝔸f E)ˣ) {w : FinPlace E} (hw : c.val w = 1) (hstar : c.val (star w) = 1) :
    (divStar c).val w = 1 := by
  simp [coe_divStar, idele_inv_apply_and_ne_zero, hw, hstar]

end ClassField

namespace NumberFields

/-- The generator idele divided by its conjugate has component one at a place
where neither the place nor its conjugate divides the generator. -/
lemma divStar_generatorIdele_apply_eq_one_of_not_mem {E : Type} [Field E] [CMType E]
    (a : NumberField.RingOfIntegers E) (ha : a ≠ 0)
    (apart : ∀ w : FinPlace E, a ∈ w.asIdeal → a ∉ (star w).asIdeal)
    {w : FinPlace E} (hw : a ∉ w.asIdeal) (hstar : a ∉ (star w).asIdeal) :
    (ClassField.divStar (generatorIdele a ha apart)).val w = 1 :=
  ClassField.divStar_apply_eq_one_of_apply_eq_one _
    (generatorIdele_apply_of_not_mem a ha apart hw)
    (generatorIdele_apply_of_not_mem a ha apart hstar)

end NumberFields

end
