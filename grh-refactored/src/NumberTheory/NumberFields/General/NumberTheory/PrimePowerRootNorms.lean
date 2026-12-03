module

public import NumberTheory.NumberFields.General.Algebra.AdicCompletion

/-!
# Norms of prime-power roots of unity in ultrametric fields

The norm of a primitive prime-power root minus one is determined by the norm of the prime.
The proof compares norms across powers of a primitive root and evaluates a cyclotomic polynomial.
-/

open MatrixAlgebra NumberFields

@[expose] public section

open Polynomial Finset IsPrimitiveRoot IsUltrametricDist Multiset Nat Real

namespace NumberFields.Period

variable {p : ℕ} [Fact p.Prime]
  {F : Type*} [NormedField F] [IsUltrametricDist F] {ζ : F}

/-- In an ultrametric normed field, if `‖ζ‖ ≤ 1` then `‖ζ ^ a - 1‖ ≤ ‖ζ - 1‖` for every `a`. -/
lemma norm_pow_sub_one_le_norm_sub_one (hζ_norm : ‖ζ‖ ≤ 1) (a : ℕ) : ‖ζ ^ a - 1‖ ≤ ‖ζ - 1‖ :=
  -- `ζ - 1` divides `ζ ^ a - 1` in the ring of elements of norm at most one
  (Valuation.integer.integers NormedField.valuation).le_of_dvd
    (sub_one_dvd_pow_sub_one ⟨ζ, hζ_norm⟩ a)

/-- If `ζ` is a primitive `p ^ (m + 1)`-th root of unity in an ultrametric normed field `F`, then
`‖ζ - 1‖ ^ φ (p ^ (m + 1)) = ‖p‖`, where `φ (p ^ (m + 1)) = p ^ m (p - 1)`. -/
lemma norm_zeta_sub_one_pow {m : ℕ} (hζ : IsPrimitiveRoot ζ (p ^ (m + 1))) :
    ‖ζ - 1‖ ^ φ (p ^ (m + 1)) = ‖(p : F)‖ := by
  -- `p` is the value at `1` of the cyclotomic polynomial, the product of the `1 - ξ` over the
  -- primitive roots `ξ`. Two primitive roots are powers of each other, so `‖1 - ξ‖ = ‖ζ - 1‖`.
  have norm_le {ξ η : F} (hξ : IsPrimitiveRoot ξ (p ^ (m + 1)))
      (hη : IsPrimitiveRoot η (p ^ (m + 1))) : ‖η - 1‖ ≤ ‖ξ - 1‖ := by
    obtain ⟨a, -, rfl⟩ := hξ.eq_pow_of_pow_eq_one hη.pow_eq_one
    exact norm_pow_sub_one_le_norm_sub_one (hξ.isOfFinOrder NeZero.out).norm_eq_one.le a
  have norm_eq (ξ : F) (hξ : ξ ∈ primitiveRoots (p ^ (m + 1)) F) : ‖1 - ξ‖ = ‖ζ - 1‖ := by
    rw [mem_primitiveRoots (NeZero.pos _)] at hξ
    rw [norm_sub_rev, (norm_le hζ hξ).antisymm (norm_le hξ hζ)]
  simp [← eval_one_cyclotomic_prime_pow m, cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod,
    prod_eq_pow_card norm_eq, hζ.card_primitiveRoots]

end NumberFields.Period
