module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.Cuspidality
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.RealConvolution

/-! # Finite-dimensional principal forms at a large gap -/

open ClassField DiscreteSeries NumberFields SchurModule UnitaryGroups

@[expose] public section


namespace AutomorphicForm

/-- An order-`B` cusp kernel follows from gap `2 * B` when the rank contribution
to the gap threshold is at most `B`. -/
lemma isCuspKernel_typeKernel_of_hasGap_two_mul {E n : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Nonempty n] {s : n → ℤˣ} {B : ℕ}
    (l : NumberField.InfinitePlace E → n → ℤ) (h_size : 500 * Fintype.card n ^ 3 ≤ B)
    (h_gap : ∀ v, (toHCParam s (l v)).HasGap (2 * B)) :
    IsCuspKernel B (typeKernel (E := E) l s) := by
  refine isCuspKernel_typeKernel fun v ↦ (h_gap v).mono ?_
  simp only [gapThreshold]
  omega

/-- For a parameter of sufficiently large gap, the space of forms of trivial
character at an open level is finite-dimensional. -/
lemma finite_levelFormSubmodule_of_hasGap_two_mul {E n : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Nonempty n] {s : n → ℤˣ} {B : ℕ}
    (V : Space E n s) (l : NumberField.InfinitePlace E → n → ℤ)
    (K : OpenSubgroup (Gf E n)) (h_size : 500 * Fintype.card n ^ 3 ≤ B)
    (h_gap : ∀ v, (toHCParam s (l v)).HasGap (2 * B)) :
    Module.Finite ℂ (V.levelFormSubmodule (typeKernel l s) K.toSubgroup 1) :=
  V.finite_levelSpace (isCuspKernel_typeKernel_of_hasGap_two_mul l h_size h_gap) K

end AutomorphicForm
