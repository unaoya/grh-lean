module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaces
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import AutomorphicTheory.AutomorphicForm.General.ModulusQuotientValuation
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.Weil.DualPair.LevelModulus

/-! # Chosen places and tame support at a twist level -/

open NumberFields UnitaryGroups

@[expose] public section


noncomputable section

namespace AutomorphicForm.LevelPlaces

/-- A conjugate-separated family of divisors of the level generator stays separated
after adjoining the tame conductor. Coprimality of the conductor with the level
excludes both a conductor place and its conjugate from the chosen family. This
is the separation used in `AdmissibleData.levelPlaces`. -/
lemma isConjApart_chosenAndTameSupport {E : Type} [Field E] [CMType E]
    {M N : ℕ} {I : Type*} (ϑ : ClassField.TameChar E (M * N))
    (a : NumberField.RingOfIntegers E) (h_norm : a * star a = (M : NumberField.RingOfIntegers E))
    {chosen : I → FinPlace E} (h_divides : ∀ i, a ∈ (chosen i).asIdeal)
    (h_apart : IsConjApart chosen) :
    IsConjApart (Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E)) := by
  have h_not {w : FinPlace E} (hw : w ∈ ϑ.Q ∨ star w ∈ ϑ.Q) : a ∉ w.asIdeal :=
    (ϑ.normQ_mem_and_notMem_level_factors a h_norm hw).2.1
  refine ⟨h_apart.injective.sumElim Subtype.val_injective (fun i w h ↦ ?_), ?_⟩
  · exact h_not (.inl w.prop) (h ▸ h_divides i)
  rintro (i | u) (j | v) h
  · exact h_apart.star_ne i j h
  · have h_eq : star (chosen i) = (v : FinPlace E) := h
    exact h_not (.inr (h_eq.symm ▸ v.prop)) (h_divides i)
  · have h_eq : star (u : FinPlace E) = chosen j := h
    have hu : star (chosen j) ∈ ϑ.Q := by rw [← h_eq, star_star]; exact u.prop
    exact h_not (.inr hu) (h_divides j)
  · have h_eq : star (u : FinPlace E) = (v : FinPlace E) := h
    exact (ϑ.star_notMem u u.prop) (h_eq.symm ▸ v.prop)

/-- Adjoin the tame support to a conjugate-separated family of divisors of the level generator. -/
def ofChosenAndTameSupport {E : Type} [Field E] [CMType E]
    {M N : ℕ} {I : Type} [Fintype I] (ϑ : ClassField.TameChar E (M * N))
    (a : NumberField.RingOfIntegers E) (h_norm : a * star a = (M : NumberField.RingOfIntegers E))
    (chosen : I → FinPlace E) (h_divides : ∀ i, a ∈ (chosen i).asIdeal)
    (h_apart : IsConjApart chosen) : LevelPlaces E :=
  LevelPlaces.ofFamilyAndFinset chosen ϑ.Q
    (isConjApart_chosenAndTameSupport ϑ a h_norm h_divides h_apart)

/-- A split first prime supplies a chosen place for the conjugate of a
quadratic generator whose norm is the product of the two level primes. -/
lemma nonempty_sigma_abovePrimeDividing_of_norm_eq
    {P : CyclotomicTower.Parameters} {s : ℕ} {a : NumberField.RingOfIntegers P.K}
    {p : Fin 2 → ℕ} (h_prime : ∀ i, (p i).Prime) (h_distinct : Function.Injective p)
    (h_split : p 0 ≡ 1 [MOD P.q₁ s * P.d])
    (h_norm : a * star a = (p 0 : NumberField.RingOfIntegers P.K) * p 1) :
    Nonempty (Σ i : Fin 2, FinPlace.AbovePrimeDividing
      (star (algebraMap (NumberField.RingOfIntegers P.K) (NumberField.RingOfIntegers (P.E s)) a)) (p i)) := by
  let g := star (algebraMap (NumberField.RingOfIntegers P.K) (NumberField.RingOfIntegers (P.E s)) a)
  have h_normE : g * star g = ((p 0 * p 1 : ℕ) : NumberField.RingOfIntegers (P.E s)) := by
    simpa only [g, star_star] using
      NumberFields.star_algebraMap_mul_algebraMap_eq_natCast
        (E := P.E s) (N := p 0 * p 1) (by simpa only [Nat.cast_mul] using h_norm)
  have h_base := NumberFields.mul_star_eq_prime_mul_coprime h_normE h_prime h_distinct 0
  let : Fact (p 0).Prime := ⟨h_prime 0⟩
  obtain ⟨e⟩ := CyclotomicTower.Parameters.nonempty_infinitePlace_equiv_finPlace
    h_split h_base.1 h_base.2
  exact ⟨⟨0, e 1⟩⟩

open scoped Classical in
/-- The quotient of the generator of the level modulus by the chosen-place
generator has order one on the tame support and zero elsewhere. The chosen
product is the principal ideal of the generator because its order is one
at each of the chosen places. -/
lemma valued_generatorDivChosen {E I : Type} [Field E] [CMType E] [Fintype I]
    (chosen : I → FinPlace E) (Q : Finset (FinPlace E))
    (h_apart : IsConjApart (Sum.elim chosen (Subtype.val : Q → FinPlace E)))
    {a : NumberField.RingOfIntegers E} (ha : a ≠ 0)
    (h_range : Set.range chosen = {w : FinPlace E | a ∈ w.asIdeal})
    (h_order : ∀ {w : FinPlace E}, a ∈ w.asIdeal → w.intValuation a = WithZero.exp (-1))
    (h_star : ∀ w : FinPlace E, a ∈ w.asIdeal → a ∉ (star w).asIdeal) (w : FinPlace E) :
    Valued.v ((((LevelPlaces.ofFamilyAndFinset chosen Q h_apart).levelModulus 1).generator /
      NumberFields.generatorIdele a ha h_star).val w) = if w ∈ Q then WithZero.exp (-1) else 1 := by
  have h_injective : Function.Injective chosen := by
    intro i j hij
    have h_eq : Sum.elim chosen (Subtype.val : Q → FinPlace E) (.inl i) =
        Sum.elim chosen (Subtype.val : Q → FinPlace E) (.inl j) := hij
    exact Sum.inl.inj (h_apart.injective h_eq)
  let 𝔪 := (LevelPlaces.ofFamilyAndFinset chosen Q h_apart).levelModulus 1
  have h_product : 𝔪.ideal = (∏ i : I, (chosen i).asIdeal) ^ 1 *
      ∏ v : Q, (v : FinPlace E).asIdeal := rfl
  have h_ideal : 𝔪.ideal = Ideal.span {a} * ∏ v ∈ Q, v.asIdeal := by
    rw [h_product, pow_one,
      ← NumberFields.span_singleton_eq_prod_asIdeal chosen ha h_range h_injective h_order,
      Q.prod_coe_sort]
  exact 𝔪.valued_generator_div_of_ideal_eq_mul_prod h_ideal w
    (NumberFields.valued_generatorIdele a ha h_star w)

end AutomorphicForm.LevelPlaces

end
