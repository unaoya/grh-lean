module

public import NumberTheory.NumberFields.General.NumberTheory.CMEmbeddingNorms

/-! # Power bounds for CM embeddings -/

open NumberFields

@[expose] public section

/-- Power bounds for the norm of an integral CM generator at any complex embedding. -/
lemma NumberFields.pow_le_norm_embedding_int_pow_of_mul_star_eq_natCast
    {E : Type} [Field E] [CMType E] (φ : E →+* ℂ)
    {a : NumberField.RingOfIntegers E} {M depth : ℕ}
    (h_a : (a : E) * star (a : E) = (M : E)) (hM : 1 ≤ M)
    {β : ℝ} {c N : ℕ} (hβ : 0 ≤ β) (h_scale : β ≤ Real.sqrt M ^ c)
    (h_depth : c * N ≤ depth) :
    β ^ N ≤ ‖φ (algebraMap (NumberField.RingOfIntegers E) E (a ^ depth))‖ := by
  calc
    β ^ N ≤ (Real.sqrt M ^ c) ^ N := pow_le_pow_left₀ hβ h_scale _
    _ = Real.sqrt M ^ (c * N) := (pow_mul _ _ _).symm
    _ ≤ Real.sqrt M ^ depth :=
      pow_le_pow_right₀ (Real.one_le_sqrt.2 (by exact_mod_cast hM)) h_depth
    _ = _ := by
      rw [map_pow, map_pow, norm_pow, norm_embedding_eq_sqrt_of_mul_star_eq_natCast φ h_a]

end
