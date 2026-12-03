module

public import Foundations.LinearAlgebra.General.LinearAlgebra.WeightsAndPolynomials
public import Foundations.PowerSeries.General.Algebra.PolynomialOperators

/-!
# Operations on families of matrix polynomials

Minors and row substitutions act on the arrays of variables. Diagram weights also determine
the rank condition, the determinant exponent and the Harish-Chandra parameter.
-/

open FormalSeries MatrixAlgebra

@[expose] public section

noncomputable section

namespace MatrixAlgebra

open Finset MvPolynomial Matrix

section Ranks

variable {Φ : Type} (n n' : Φ → Type) [∀ τ, Fintype (n τ)] [∀ τ, Fintype (n' τ)]
  (κ : Φ → ℕ → ℕ) (τ : Φ)

/-- The natural number κ_τ(|n_τ|) if |n_τ| < |n'_τ|, and 0 otherwise, as a function of the place
τ. Under `FitsRanks` and for |n_τ| > 0 it is the length of row number |n_τ|, counted from 1, of the
diagram with κ_τ(h) columns of height h < |n'_τ|. -/
def schurDetExp : ℕ := if rankAt n τ < rankAt n' τ then κ τ (rankAt n τ) else 0

/-- The condition, at every place τ, that |n_τ| ≤ |n'_τ| and κ_τ(h) = 0 for |n_τ| < h < |n'_τ|:
the diagram with κ_τ(h) columns of height h < |n'_τ| has at most |n_τ| rows. -/
@[grind]
def FitsRanks : Prop :=
  ∀ τ : Φ, rankAt n τ ≤ rankAt n' τ ∧ ∀ h ∈ Ioo (rankAt n τ) (rankAt n' τ), κ τ h = 0

end Ranks

section Weights

variable {Φ : Type} [Fintype Φ] {N : Φ → ℕ} {κ : Φ → ℕ → ℕ}

/-- The weight at `(τ, i)` is the number `∑ i < h < N τ, κ τ h` of columns of colour `τ` higher
than `i`. -/
lemma diagramWeight_apply (τ : Φ) (i : ℕ) : diagramWeight N κ (τ, i) = (Ioo i (N τ)).sum (κ τ) := by
  classical
  -- Only the heights `h` at the place `τ` with `i < h` count.
  have h_eval : diagramWeight N κ (τ, i) = ∑ h ∈ range (N τ), if i < h then κ τ h else 0 := by
    simp [Finsupp.single_apply, diagramWeight, smul_sum, ite_and]
  rw [h_eval, ← sum_filter, show (range (N τ)).filter (fun h ↦ i < h) = Ioo i (N τ) by grind]

variable (κ) (e : Φ → ℤ)

/-- The integer 2μ_p + N − 1 − 2p, entry p (counted from 0) of twice the Harish-Chandra parameter
μ + ρ in rank N, where μ_p = e_w + Σ_{p<h<N} κ_w(h) is the highest weight at the place w; the sum is
`diagramWeight (fun _ ↦ N) κ (w, p)`. -/
def hcParameter (N : ℕ) (w : Φ) (p : ℕ) : ℤ :=
  2 * (e w + diagramWeight (fun _ ↦ N) κ (w, p)) + N - 1 - 2 * p

end Weights

section Substitutions

variable {m : Type} (R : Type) [CommRing R] {h : ℕ}

/-- For an h-tuple I of rows, the polynomial determinant of the h×h matrix of variables in rows
I and the first h columns. -/
def minor (I : Fin h → m) : MatrixPoly m R := det (of fun a b ↦ X (I a, b))

variable {Φ : Type} {n n' : Φ → Type} [∀ τ, Fintype (n τ)] {R}

/-- For matrices z_τ of size n'_τ×n_τ, the algebra homomorphism f ↦ f(zy) sending variable
y_{(τ,b),i} to Σ_a z_τ(b,a) y_{(τ,a),i}; here `x = (⟨τ, b⟩, i)`. -/
def rowSubst (z : (τ : Φ) → Matrix (n' τ) (n τ) R) :
    MatrixPoly (Σ τ : Φ, n' τ) R →ₐ[R] MatrixPoly (Σ τ : Φ, n τ) R :=
  aeval fun x ↦ ∑ a : n x.fst.fst, z x.fst.fst x.fst.snd a • X (⟨x.fst.fst, a⟩, x.snd)

end Substitutions

end MatrixAlgebra
