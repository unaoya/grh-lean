module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import KeyTheorems.PoincareMap.SiegelWeil.Mass
public import Representations.DiscreteSeries.YoungDiagram.General.RegularParameters.WeightsOfRegularParameters

/-! # Dimension at principal level from mass and formal degree -/

open AutomorphicForm ClassField DiscreteSeries Exchange NumberFields PoincareMap SchurModule UnitaryGroups

@[expose] public section

namespace UnitaryGroups.Space

/-- For a definite standard space, the dimension at a free level is the
relative index times the mass times the product of compact formal degrees. -/
theorem finrank_levelSpace_eq_mass_mul_formalDegree
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (V : Space E n s) [V.IsStd]
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
    {l : NumberField.InfinitePlace E → n → ℤ} (h : IsHCParam κ e l)
    (K : Subgroup (Gf E n)) [IsLevel K]
    (h_free : ∀ g : Gf E n, classAut (stdSpace E n).embFin.range K g = ⊥) :
    (Module.finrank ℂ (levelSpace (V.formRep (typeKernel l s)) K) : ℝ) =
      K.relIndex (stdLevel E n) * mass E (Fintype.card n) *
        ∏ v : NumberField.InfinitePlace E, (toHCParam 1 (l v)).formalDegree := by
  calc
    _ = (Module.finrank ℂ (levelSpace (algFormRep (n := n) κ e) K) : ℝ) :=
      mod_cast (V.algFormEquiv h K).finrank_eq.symm
    _ = _ := by
      rw [Space.finrank_levelSpace_formTranslation (stdSpace E n) (κ, e) 1 h_free,
        Nat.cast_mul, card_classes_eq_classSum h_free, classSum_one_of_le (IsLevel.le (K := K)),
        classSum_stdRatPoints_eq_mass, Module.finrank_pi, ← h.prod_formalDegree]

end UnitaryGroups.Space
