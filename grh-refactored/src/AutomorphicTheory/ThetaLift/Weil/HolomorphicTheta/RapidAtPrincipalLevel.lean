module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.Cuspidality
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.ThetaLift.Weil.HolomorphicTheta.HolomorphicData

/-!
# Rapid decay at a principal level

The archimedean cuspidal type gives rapid decay, and the chosen local levels
imply invariance under the indicated principal level.
-/

open AutomorphicForm NumberFields UnitaryGroups

@[expose] public section

namespace ThetaLift.Rows
/-- A form of cuspidal type that is fixed by the kernel of reduction at a family of
places is rapid at any principal level whose generator lies in every ideal of
the family. -/
lemma mem_rapidOfLevel_of_isCuspKernel {E n I : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s}
    {F : UnitaryGroups.G E s → ℂ} {e : GInf E s → ℂ} {B : ℕ}
    (he : IsCuspKernel B e) (hF : V.IsForm e F)
    (w : I → FinPlace E) (h_level : HasLevel F (levelOf (n := n) w ⊥))
    {π a : NumberField.RingOfIntegers E} (hπ : ∀ i, π ∈ (w i).asIdeal) (ha : π ∣ a) :
    F ∈ rapidOfLevel V a := by
  exact ⟨hF.mem_rapidAutomorphicForm he,
    fun k ↦ funext (h_level k (principalLevel_le_levelOf_of_dvd hπ ha k.prop))⟩

end ThetaLift.Rows
