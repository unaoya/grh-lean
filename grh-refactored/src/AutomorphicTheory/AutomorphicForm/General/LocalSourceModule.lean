module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Module.End

/-! # Selecting a local source module -/

@[expose] public section

namespace AutomorphicForm

open scoped Classical in
/-- Use the supplied exceptional module at a small exceptional prime and the
supplied level module at the level prime outside the small primes. Elsewhere use
the integral module. -/
noncomputable def localSourceModuleAt {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (p level : ℕ) (small : Finset ℕ) (exceptional : Prop) (integral : Submodule R V)
    (atExceptional : p ∈ small → exceptional → Submodule R V)
    (atLevel : p = level → Submodule R V) : Submodule R V :=
  if hp : p ∈ small then
    if he : exceptional then atExceptional hp he
    else integral
  else if h : p = level then atLevel h else integral

/-- The exceptional module is selected at a small exceptional prime. -/
lemma localSourceModuleAt_eq_exceptional
    {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    {p level : ℕ} {small : Finset ℕ} {exceptional : Prop} (integral : Submodule R V)
    (atExceptional : p ∈ small → exceptional → Submodule R V)
    (atLevel : p = level → Submodule R V) (hp : p ∈ small) (he : exceptional) :
    localSourceModuleAt p level small exceptional integral atExceptional atLevel =
      atExceptional hp he := by
  classical
  simp only [localSourceModuleAt, hp, he, dite_true]

/-- The level module is selected when the level prime lies outside the small primes. -/
lemma localSourceModuleAt_eq_level
    {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    {p level : ℕ} {small : Finset ℕ} {exceptional : Prop} (integral : Submodule R V)
    (atExceptional : p ∈ small → exceptional → Submodule R V)
    (atLevel : p = level → Submodule R V) (hp : p ∉ small) (h : p = level) :
    localSourceModuleAt p level small exceptional integral atExceptional atLevel = atLevel h := by
  classical
  subst level
  simp only [localSourceModuleAt, hp, dite_false, dite_true]

/-- Away from the level prime and the exceptional small primes, the local
source module is the original integral module. -/
lemma localSourceModuleAt_eq_integral
    {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    {p level : ℕ} {small : Finset ℕ} {exceptional : Prop} (integral : Submodule R V)
    (atExceptional : p ∈ small → exceptional → Submodule R V)
    (atLevel : p = level → Submodule R V) (hp : p ≠ level)
    (h : ¬(p ∈ small ∧ exceptional)) :
    localSourceModuleAt p level small exceptional integral atExceptional atLevel = integral := by
  classical
  by_cases hpS : p ∈ small
  · have he : ¬exceptional := fun he ↦ h ⟨hpS, he⟩
    simp [localSourceModuleAt, hpS, he]
  · simp [localSourceModuleAt, hpS, hp]

end AutomorphicForm
