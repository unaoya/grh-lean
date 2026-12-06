module

public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel

/-!
# The Hecke action on good forms

The group algebra of the chosen residue groups acts on principal forms through the integral
lift of each residue matrix. Hecke operators away from the level commute with this action,
so they act on the image of the good idempotent.
-/

@[expose] public section


noncomputable section

namespace AutomorphicForm

open Module

/-- A monoid action by linear maps commuting with `e` restricts to the range of `e`. -/
def actionOnRange {H V : Type*} [Monoid H] [AddCommGroup V] [Module ℂ V]
    (ρ : H →* End ℂ V) (e : End ℂ V) (h_comm : ∀ T, Commute (ρ T) e) :
    H →* End ℂ e.range :=
  ({ toSubmodule := e.range
     apply_mem_toSubmodule T := by
       rintro _ ⟨y, rfl⟩
       exact ⟨ρ T y, LinearMap.congr_fun (h_comm T).eq.symm y⟩ } :
    Subrepresentation ρ).toRepresentation

end AutomorphicForm

end
