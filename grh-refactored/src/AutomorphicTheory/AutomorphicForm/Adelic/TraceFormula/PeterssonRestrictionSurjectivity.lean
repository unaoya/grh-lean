module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Surjectivity of a map representing Petersson restriction periods

Orthogonality to the range is orthogonality to the restrictions. The
vanishing of that orthogonal complement gives surjectivity.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm NumberField NumberFields UnitaryGroups

@[expose] public section


noncomputable section

namespace UnitaryGroups.Space

/-- If `r` represents the Petersson periods of the restrictions, and `T`
covers every form that can be restricted, then `r` is surjective provided
no nonzero form is orthogonal to all the restrictions. -/
theorem range_eq_top_of_petersson_restrictions
    {E n m U : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [AddCommGroup U] [Module ℂ U]
    {s : n → ℤˣ} {t : m → ℤˣ} {V : Space E n s} {Z : Space E m t}
    {k : GInf E s → ℂ} {k' : GInf E t → ℂ}
    {K : Subgroup (Gf E n)} {J : Subgroup (Gf E m)}
    [FiniteDimensional ℂ (levelSpace (V.formRep k) K)]
    (r : U →ₗ[ℂ] levelSpace (V.formRep k) K)
    (T : U →ₗ[ℂ] levelSpace (Z.formRep k') J)
    (embed : G E s → G E t) (hT : Function.Surjective T)
    (h_period : ∀ (x : U) (y : levelSpace (V.formRep k) K),
      V.petersson y.val (r x).val = V.petersson y.val (fun g ↦ (T x).val (embed g)))
    (h_orth : ∀ y : levelSpace (V.formRep k) K,
      (∀ φ : levelSpace (Z.formRep k') J, V.petersson y.val (fun g ↦ φ.val (embed g)) = 0) → y = 0) :
    r.range = ⊤ := by
  refine Submodule.orthogonal_eq_bot_iff.1 (bot_unique fun y hy ↦ ?_)
  have hy_zero := h_orth y fun φ ↦ by
    obtain ⟨x, rfl⟩ := hT φ
    rw [← h_period]
    exact inner_eq_zero_symm.1 (hy _ (LinearMap.mem_range_self r x))
  exact hy_zero ▸ Submodule.zero_mem _

end UnitaryGroups.Space

end
