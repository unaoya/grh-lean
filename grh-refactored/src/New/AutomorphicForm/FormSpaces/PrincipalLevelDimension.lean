module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import KeyTheorems.PoincareMap.SiegelWeil.Mass
public import New.AutomorphicForm.FormSpaces.PrincipalForms
public import New.AutomorphicForm.Levels.ChosenLevel
public import Representations.DiscreteSeries.YoungDiagram.General.RegularParameters.WeightsOfRegularParameters
public import New.YoungDiagram.Grids.TargetParameter

/-!
# Dimension at a free principal level

On the definite space, the class number times the dimension of the weight
equals the dimension at the chosen free principal level.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

open PoincareMap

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

/-! ## Standard data -/

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- The forms of principal level on the definite space `D.spaceW D.m`, where the level is free, have
dimension `#Ḡ · mass_r` times the product over the infinite places of the formal degrees of the
parameter `D.paramW v` for the definite signs. Here `Ḡ = D.chosenGL` and `mass_r = mass D.E D.r`. -/
lemma finrank_principalForm_spaceW :
    (Module.finrank ℂ (D.PrincipalForm (D.spaceW D.m)) : ℝ) =
      Nat.card D.chosenGL * mass D.E D.r * ∏ v : D.Φ, (toHCParam 1 (D.paramW v)).formalDegree := by
  have h := (D.spaceW D.m).finrank_levelSpace_eq_mass_mul_formalDegree
    (Exchange.weightsOfRegularParameter_spec D.hasGap_signsY_paramW) D.chosenLevel
    (D.classAut_eq_bot_of_le_chosenLevel le_rfl D.nat_le_of_hasLogBound)
  simpa only [relIndex_levelOf, Subgroup.index_bot, card_rowIndex] using h

end New.Data
