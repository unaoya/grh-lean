module

public import AutomorphicTheory.ThetaLift.Weil.Periods.BesselUnfoldingChain

/-!
# Vanishing at a translated Bessel stage

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField Function NumberFields SchurModule UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift.Seesaw

open UnitaryGroups.Space

/-- If replacing the next outer point by `(a, r * x)` gives a Bessel function
represented by a zero form, the unfolded function vanishes at `(a, x)`.
The value is read at the inverse of the Bessel element `(1, r)`. -/
theorem unfoldBesselStageFromForm_eq_zero_of_shifted_sourceFn
    {E : Type} [Field E] [CMType E] [WeilData E]
    {I X : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {ε : ∀ i, I i → ℤˣ} {V : ∀ i, Space E (I i) (ε i)} {N : E} {m : ℕ}
    {κ κ' : NumberField.InfinitePlace E → ℕ → ℕ} {e e' : NumberField.InfinitePlace E → ℤ}
    (Y : ∀ i, i ≤ m → Grading (V i) N (X i) (m - i))
    (α : ℕ → AutChar E) (datum : ∀ i, 𝒮 ((V i).hom (V (i + 1))))
    (t : (WeylIndex (X 0) κ → ℂ) →ₗ[ℂ] ℂ) (φ : AlgForm (E := E) (X 0) κ e)
    (ξ : ∀ i, GInf E (ε i)) (y : ∀ i, Gf E (I i)) {j : ℕ} (hj : j + 1 ≤ m)
    (a : GInf E (ε (j + 1))) (x r : Gf E (I (j + 1)))
    (hr : r ∈ (Y (j + 1) hj).besselFin)
    (l : (WeylIndex (X (j + 1)) κ' → ℂ) →ₗ[ℂ] ℂ)
    {ψ : AlgForm (E := E) (X (j + 1)) κ' e'}
    (h_source : unfoldBesselChainFromForm Y α datum t φ
      (fun i ↦ (update ξ (j + 1) a i, update y (j + 1) (r * x) i)) (j + 1) hj =
        (Y (j + 1) hj).sourceFn l ψ) (h_zero : ψ = 0) :
    unfoldBesselStageFromForm Y α datum t φ (fun i ↦ (ξ i, y i)) j (Nat.le_of_succ_le hj)
      (Y (j + 1) hj) (a, x) = 0 := by
  let b : (Y (j + 1) hj).besselGroup := ⟨(1, r), hr⟩
  have h_value := congrFun h_source b⁻¹
  rw [unfoldBesselChainFromForm_succ, unfoldBesselStageFromForm_update Y α datum t φ ξ y
    a (r * x) j (Nat.le_of_succ_le hj) j.lt_succ_self (Y (j + 1) hj), h_zero] at h_value
  simpa [b, Grading.sourceFn, algFormCoeff_apply] using h_value

end ThetaLift.Seesaw

end
