module

public import NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings
public import Mathlib.Analysis.Real.Sqrt

/-!
# Absolute values of CM embeddings

The product of an element and its conjugate determines its absolute value under every
complex embedding.

## Relation to the literature
Source: known.
-/

open NumberField

@[expose] public section

namespace NumberFields

/-- If the product of a CM element and its conjugate is the natural number `M`, every
complex embedding has absolute value `√M` on that element. This is the norm computation in the
former `AdmissibleData.norm_gridLevelGen`. -/
lemma norm_embedding_eq_sqrt_of_mul_star_eq_natCast
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (φ : E →+* ℂ) {a : E} {M : ℕ} (h : a * star a = (M : E)) :
    ‖φ a‖ = Real.sqrt (M : ℝ) := by
  have h_sq : ‖φ a‖ ^ 2 = (M : ℝ) := by
    simpa [sq] using congrArg (fun x : E ↦ ‖φ x‖) h
  calc
    ‖φ a‖ = Real.sqrt (‖φ a‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (M : ℝ) := congrArg Real.sqrt h_sq

end NumberFields

end
