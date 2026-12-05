module

public import NumberTheory.NumberFields.General.NumberTheory.CMEmbeddingNorms

/-!
# Squared absolute values of CM embeddings
-/

open NumberField

@[expose] public section

namespace NumberFields

/-- If a CM element times its conjugate is a natural number, that number is
the squared absolute value at every complex embedding. The former name
`New.Data.norm_map_star_piMBar_sq` applied this to the conjugate generator
of the level. -/
lemma norm_embedding_sq_of_mul_star_eq_natCast
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (φ : E →+* ℂ) {a : E} {M : ℕ} (h : a * star a = (M : E)) :
    ‖φ a‖ ^ 2 = (M : ℝ) := by
  rw [norm_embedding_eq_sqrt_of_mul_star_eq_natCast φ h, Real.sq_sqrt (Nat.cast_nonneg M)]

end NumberFields

end
