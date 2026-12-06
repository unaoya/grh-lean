module

public import Foundations.LinearAlgebra.General.LinearAlgebra.WeightsAndPolynomials
public import NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings

/-! # Hecke polynomial coefficients and jumps of weights at complex embeddings -/

open MatrixAlgebra NumberFields

@[expose] public section


noncomputable section

namespace AutomorphicForm

open NumberField Polynomial Finset

/-- The coefficient of `X ^ j` in `heckePoly q N t` is
`(-1) ^ (N - j) q ^ (N - j choose 2) t (N - j)` for `j ≤ N`, and `0` otherwise. -/
@[simp]
lemma coeff_heckePoly {R : Type} [CommRing R] (q N : ℕ) (t : ℕ → R) (j : ℕ) :
    (heckePoly q N t).coeff j =
      (if j ≤ N then (-1) ^ (N - j) * q ^ (N - j).choose 2 else 0 : ℤ) * t (N - j) := by
  rw [heckePoly, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  push_cast
  -- Only the term of index `N - j` can have degree `j`.
  grind [sum_eq_single (N - j)]

open scoped Classical in
/-- The multiset {j − 1 − λ_j} if σ is in the CM type `Φ`, that is if σ equals `Φ v`, the embedding
that `Φ` picks at the place v of σ, else {λ_j + N − j}, 1 ≤ j ≤ N, with λ the highest weight of κ at
the place v of σ: λ_j = `κ.2 v` + Σ_{j ≤ h < N} `κ.1 v h`. The index in the code is j − 1, and `u`
is λ_j + N − j. -/
def jumps {E : Type} [Field E] [CMType E] (κ : Weight E) (N : ℕ) (σ : E →+* ℂ) : Multiset ℤ :=
  (Multiset.range N).map fun j ↦
    let u : ℤ :=
      κ.2 (InfinitePlace.mk σ) + ∑ h ∈ Finset.Ioo j N, κ.1 (InfinitePlace.mk σ) h + (N - 1 - j)
    (if σ = Φ (InfinitePlace.mk σ) then N - 1 - u else u)

end AutomorphicForm

end
