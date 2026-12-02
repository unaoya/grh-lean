module

public import Lib.Adelic.AutomorphicForms.HeckeEigenforms

/-!
# Coordinates at a free level

When the double-coset stabilizers are trivial, evaluation on representatives gives
coordinates for automorphic forms and yields the dimension formula.
-/

@[expose] public section

namespace New

open DoubleCoset Filter Function Module HasFiniteType

variable {G Γ W : Type*} [Group G] [Group Γ] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {e : Γ →* G} [Fact (Injective e)] [HasFiniteType e.range K]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ Γ W}
  {χ : K →* ℂ} [Fact (χ =ᶠ[nhds 1] 1)]

/-- The class coordinate of a form is its value at the chosen representative. -/
theorem freeLevelEquiv_apply (h_free : ∀ x : G, classAut e.range K x = ⊥)
    {r : DoubleCosets e.range K → G}
    (hr : ∀ c : DoubleCosets e.range K, DoubleCoset.mk e.range K (r c) = c)
    (φ : levelSpace (smoothFormRep e ρ) K χ) (c : DoubleCosets e.range K) :
    freeLevelEquiv e ρ χ h_free hr φ c = φ.val.val (r c) :=
  rfl

/-- A free level has a positive-dimensional space of forms if the weight space does. -/
theorem finrank_levelSpace_smoothFormRep_pos [Module.Finite ℂ W]
    (h_free : ∀ x : G, classAut e.range K x = ⊥) (h_weight : 0 < finrank ℂ W) :
    0 < finrank ℂ (levelSpace (smoothFormRep e ρ) K χ) := by
  rw [finrank_levelSpace_smoothFormRep h_free]
  exact Nat.mul_pos Nat.card_pos h_weight

end New

end
