module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleCompletions
public import NumberTheory.NumberFields.General.Algebra.AdicCompletion

/-! # Coefficients of Hermitian linear forms -/

open MatrixAlgebra NumberFields

@[expose] public section


namespace ThetaFunction

open NumberField ComplexConjugate

variable {E n J : Type} [Field E] [CMType E]

/-- The coefficient at the coordinate `x = (w, c)` of the linear form
`y† z = ∑ conj (Φ w (y c)) z (w, c)`, where `Φ w` is the embedding of the CM type at the infinite
place `w` and the sum is over all pairs `(w, c)`. -/
def dagger (y : n → E) (x : InfinitePlace E × n) : ℂ := conj (Φ x.1 (y x.2))

/-- The coefficient of the dagger form at `(w, i)` is the conjugate of the CM embedding
of the `i`-th coordinate at `w`. -/
lemma dagger_apply (y : n → E) (x : InfinitePlace E × n) :
    dagger y x = conj (Φ x.1 (y x.2)) := rfl

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The coefficients of the linear forms `u_j† z` of a family of vectors, read in `ℂ_p` by `ιₚ`. -/
noncomputable def daggerForms (u : J → n → E) (j : J) (x : InfinitePlace E × n) :
    ℂ_[p] :=
  ιₚ (dagger (u j) x)

/-- Apply the chosen `p`-adic embedding to the complex coefficient of the dagger form. -/
lemma daggerForms_apply (u : J → n → E) (j : J) (x : InfinitePlace E × n) :
    daggerForms u j x = ιₚ (dagger (u j) x) := rfl

/-- The conjugate CM embedding is obtained by applying `ιₚ` to the conjugate of `Φ w y`. -/
lemma weightEmbedding_apply_conj (w : InfinitePlace E) (y : E) :
    weightEmbedding ιₚ w y = ιₚ (conj (Φ w y)) := by
  rw [RingHom.comp_apply, RingHom.comp_apply, starRingEnd_apply, starRingEnd_apply,
    map_star_complex]

/-- The coefficient of the dagger form in `ℂ_[p]` is the image of the coordinate under the
conjugate CM embedding `weightEmbedding ιₚ`. -/
lemma daggerForms_eq_weightEmbedding (u : J → n → E) (j : J) (x : InfinitePlace E × n) :
    daggerForms u j x = weightEmbedding ιₚ x.1 (u j x.2) := by
  rw [daggerForms_apply, dagger_apply, weightEmbedding_apply_conj]

end ThetaFunction

end
