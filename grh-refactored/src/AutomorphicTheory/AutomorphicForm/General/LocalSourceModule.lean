module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Module.End
public import AutomorphicTheory.ThetaLift.Divisibility.PrimeKindPartition

/-! # Selecting a local source module -/

@[expose] public section

namespace AutomorphicForm

open ThetaLift

open scoped Classical in
/-- Use the supplied exceptional module at a small exceptional prime and the
supplied level module at the level prime outside the small primes. Elsewhere use
the integral module. -/
noncomputable def localSourceModuleAt {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (p level : ℕ) (small : Finset ℕ) (exceptional : ℕ → Prop) (integral : Submodule R V)
    (atExceptional : p ∈ small → exceptional p → Submodule R V)
    (atLevel : p = level → Submodule R V) : Submodule R V :=
  if h : IsExceptionalSmallPrime small exceptional p then atExceptional h.1 h.2
  else if h : IsLevelPrime small level p then atLevel h.2 else integral

/-- The exceptional module is selected at a small exceptional prime. -/
lemma localSourceModuleAt_eq_exceptional
    {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    {p level : ℕ} {small : Finset ℕ} {exceptional : ℕ → Prop} (integral : Submodule R V)
    (atExceptional : p ∈ small → exceptional p → Submodule R V)
    (atLevel : p = level → Submodule R V) (h : IsExceptionalSmallPrime small exceptional p) :
    localSourceModuleAt p level small exceptional integral atExceptional atLevel =
      atExceptional h.1 h.2 := by
  classical
  simp only [localSourceModuleAt, h, dite_true]

/-- The level module is selected when the level prime lies outside the small primes. -/
lemma localSourceModuleAt_eq_level
    {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    {p level : ℕ} {small : Finset ℕ} {exceptional : ℕ → Prop} (integral : Submodule R V)
    (atExceptional : p ∈ small → exceptional p → Submodule R V)
    (atLevel : p = level → Submodule R V) (h : IsLevelPrime small level p) :
    localSourceModuleAt p level small exceptional integral atExceptional atLevel = atLevel h.2 := by
  classical
  have he : ¬ IsExceptionalSmallPrime small exceptional p := fun he ↦ h.1 he.1
  simp only [localSourceModuleAt, he, h, dite_false, dite_true]

/-- Away from the level prime and the exceptional small primes, the local
source module is the original integral module. -/
lemma localSourceModuleAt_eq_integral
    {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    {p level : ℕ} {small : Finset ℕ} {exceptional : ℕ → Prop} (integral : Submodule R V)
    (atExceptional : p ∈ small → exceptional p → Submodule R V)
    (atLevel : p = level → Submodule R V) (hp : p ≠ level)
    (h : ¬ IsExceptionalSmallPrime small exceptional p) :
    localSourceModuleAt p level small exceptional integral atExceptional atLevel = integral := by
  classical
  have h_level : ¬ IsLevelPrime small level p := fun h_level ↦ hp h_level.2
  simp only [localSourceModuleAt, h, h_level, dite_false]

end AutomorphicForm
