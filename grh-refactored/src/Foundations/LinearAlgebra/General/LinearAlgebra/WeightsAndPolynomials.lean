module

public import Foundations.LinearAlgebra.Base

/-! # Weights at infinite places and Hecke polynomials -/

open MatrixAlgebra

@[expose] public section

namespace MatrixAlgebra

open Finset Fintype

variable {n : Type} [Fintype n]

/-- For injective `l`, the number of indices `j` with `l j < l i`, plus the number of those with
`l i < l j`, plus one for `i` itself, is the number of all indices. -/
theorem card_lt_add_card_gt_add_one {l : n → ℤ} (hl : l.Injective) (i : n) :
    #{j : n | l j < l i} + #{j : n | l i < l j} + 1 = Fintype.card n := by
  classical
  set below : Finset n := {j | l j < l i}
  set above : Finset n := {j | l i < l j}
  have h_disj : Disjoint below above := disjoint_filter.mpr fun j _ h_lt h_gt ↦ lt_asymm h_lt h_gt
  have h_not : i ∉ below ∪ above := by simp [below, above]
  have h_univ : insert i (below ∪ above) = univ := by grind [hl.eq_iff]
  rw [← card_union_of_disjoint h_disj, ← card_insert_of_notMem h_not, h_univ, card_univ]

end MatrixAlgebra

noncomputable section

namespace MatrixAlgebra

open Matrix Finset Fintype

variable {n : Type} [Fintype n]

/-- For an integer vector l and an index i, the number of indices j with l_j > l_i. -/
def decreasingPosition (l : n → ℤ) (i : n) : ℕ := #{j : n | l i < l j}

end MatrixAlgebra

end

namespace MatrixAlgebra

variable {Φ : Type} {R : Type} [CommRing R] {n : Φ → Type}

/-- For maps e_τ from rows to natural numbers, the array over R whose entry at row (τ,a), column
i is 1 if e_τ(a)=i and 0 otherwise. -/
def permArray (e : ∀ τ : Φ, n τ → ℕ) (x : ((τ : Φ) × n τ) × ℕ) : R :=
  if e x.fst.fst x.fst.snd = x.snd then (1 : R) else 0

/-- A column matching the prescribed row label has entry `1`. -/
@[simp]
lemma permArray_apply_eq (e : ∀ τ : Φ, n τ → ℕ) (x : ((τ : Φ) × n τ) × ℕ)
    (h : e x.1.1 x.1.2 = x.2) : (permArray e x : R) = 1 := by
  simp [permArray, h]

/-- A column distinct from the prescribed row label has entry `0`. -/
@[simp]
lemma permArray_apply_ne (e : ∀ τ : Φ, n τ → ℕ) (x : ((τ : Φ) × n τ) × ℕ)
    (h : e x.1.1 x.1.2 ≠ x.2) : (permArray e x : R) = 0 := by
  simp [permArray, h]

end MatrixAlgebra

namespace MatrixAlgebra

open MvPolynomial

variable (m R : Type) [CommRing R]

/-- Polynomials over `R` in an array of variables `X (a, i)`, with rows `a : m` and columns
`i : ℕ`. -/
abbrev MatrixPoly : Type := MvPolynomial (m × ℕ) R

end MatrixAlgebra

noncomputable section

namespace MatrixAlgebra

open MvPolynomial Module Finset Matrix Nat Sigma Finsupp Fintype Function

variable {Φ : Type} [Fintype Φ] (N : Φ → ℕ) (κ : Φ → ℕ → ℕ)

/-- For bounds `N` and column multiplicities `κ` (`κ τ h` columns of height `h` at `τ`, for
`h < N τ`), the finitely supported weight whose value at `(τ, i)`, columns numbered from 0, is the
sum of `κ τ h` over `i < h < N τ`. -/
def diagramWeight : Φ × ℕ →₀ ℕ :=
  ∑ τ : Φ, ∑ h ∈ range (N τ), κ τ h • ∑ i ∈ range h, Finsupp.single (τ, i) 1

end MatrixAlgebra

end

noncomputable section

namespace MatrixAlgebra

open NumberField Polynomial Function

variable {E : Type} [Field E]

variable (E) in
/-- Weights. For `κ : Weight E` and an infinite place `v` of `E`, `κ.1 v h` is the number of columns
of height `h` of a Young diagram, and `κ.2 v` is an integer exponent of the determinant. -/
abbrev Weight : Type := (InfinitePlace E → ℕ → ℕ) × (InfinitePlace E → ℤ)

/-- For natural numbers q, N and a sequence t in a commutative ring, the polynomial Σ_{j=0}^{N}
(−1)^j q^{j(j−1)/2} t_j X^{N−j}. -/
def heckePoly {R : Type} [CommRing R] (q N : ℕ) (t : ℕ → R) : R[X] :=
  ∑ j ∈ Finset.range (N + 1), C ((-1) ^ j * q ^ j.choose 2 * t j) * X ^ (N - j)

end MatrixAlgebra

end
