module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Module.End

/-! # Selecting a local source module -/

@[expose] public section

namespace AutomorphicForm

open scoped Classical Pointwise in
/-- The local module at an exceptional small prime is the image of the operator to the given
power, enlarged by the scalar power of the integral module. Outside the small primes, use
the supplied level module at the level prime and the integral module at every other prime. -/
noncomputable def localSourceModuleAt {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (p level : ℕ) (small : Finset ℕ) (exceptional : Prop) (integral : Submodule R V)
    (T : p ∈ small → exceptional → Module.End R V) (depth cut : ℕ)
    (atLevel : p = level → Submodule R V) : Submodule R V :=
  if hp : p ∈ small then
    if he : exceptional then integral.map (T hp he ^ depth) ⊔ (p : R) ^ cut • integral
    else integral
  else if h : p = level then atLevel h else integral

/-- Away from the level prime and the exceptional small primes, the local
source module is the original integral module. -/
lemma localSourceModuleAt_eq_integral
    {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    {p level : ℕ} {small : Finset ℕ} {exceptional : Prop} (integral : Submodule R V)
    (T : p ∈ small → exceptional → Module.End R V) (depth cut : ℕ)
    (atLevel : p = level → Submodule R V) (hp : p ≠ level)
    (h : ¬(p ∈ small ∧ exceptional)) :
    localSourceModuleAt p level small exceptional integral T depth cut atLevel = integral := by
  classical
  by_cases hpS : p ∈ small
  · have he : ¬exceptional := fun he ↦ h ⟨hpS, he⟩
    simp [localSourceModuleAt, hpS, he]
  · simp [localSourceModuleAt, hpS, hp]

end AutomorphicForm
