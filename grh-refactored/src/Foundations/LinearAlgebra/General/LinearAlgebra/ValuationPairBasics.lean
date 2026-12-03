module

public import Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups

/-! # Valuation pairs and valuation subrings -/

open MatrixAlgebra

@[expose] public section

namespace MatrixAlgebra

open Submodule

variable {A : Type*} [CommRing A] (R : Subring A)

/-- For all `a b : A` there is an idempotent `e` of `R` such that `a` and `b` are `R`-multiples of
`(1 - e) a + e b`. For a valuation ring take `e = 0` or `e = 1`. -/
abbrev IsValuationPair : Prop :=
  ∀ a b : A, ∃ e : R, e.val * e = e ∧ R ∙ a ⊔ R ∙ b ≤ R ∙ (a - e * (a - b))

/-- A valuation subring `O` of a field `F` satisfies `MatrixAlgebra.IsValuationPair`: of two elements of `F`
one is an `O`-multiple of the other. -/
lemma isValuationPair_valuationSubring {F : Type*} [Field F] (O : ValuationSubring F) :
    IsValuationPair O.toSubring := by
  intro a b
  suffices ∃ e : F, e * e = e ∧ (∃ y ∈ O, a = (a - e * (a - b)) * y) ∧ e ∈ O ∧
      ∃ y ∈ O, b = (a - e * (a - b)) * y by simpa
  -- one of `a`, `b` divides the other; the idempotent `1` picks `b`, the idempotent `0` picks `a`
  have h_dvd : (∃ y ∈ O, a = b * y) ∨ ∃ y ∈ O, b = a * y := by
    grind [O.mem_or_inv_mem (a / b), O.zero_mem]
  rcases h_dvd with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · exact ⟨1, one_mul 1, ⟨y, hy, by ring⟩, O.one_mem, 1, O.one_mem, by ring⟩
  · exact ⟨0, zero_mul 0, ⟨1, O.one_mem, by ring⟩, O.zero_mem, y, hy, by ring⟩

/-- If `R ⊆ A` satisfies `MatrixAlgebra.IsValuationPair`, so does `R` as a subring of itself. -/
lemma IsValuationPair.top : IsValuationPair R → IsValuationPair (⊤ : Subring R) := by
  simp_all [Subtype.ext_iff, IsValuationPair]

end MatrixAlgebra
