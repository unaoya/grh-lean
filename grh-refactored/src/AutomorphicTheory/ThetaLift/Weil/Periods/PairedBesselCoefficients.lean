module

public import AutomorphicTheory.ThetaLift.Weil.Periods.Equivariant

/-!
# Bessel coefficients along a chain of paired lifts

At every stage with an odd grading string, equivariance determines the Bessel
function from its values on the definite block. A uniform coefficient at the
initial stage can therefore be propagated by the coefficient formulas for pairs of lifts.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm NumberFields SchurModule UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift.Seesaw

open NumberField

/-- Assume every paired step carries a common coefficient functional to one common
functional on the next definite block. Equivariance then identifies the entire
Bessel function at each stage with the source function at that stage's coefficient. -/
theorem exists_sourceFn_chain_of_blockCoefficients
    {E : Type} [Field E] [CMType E] [WeilData E]
    {I X : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    {ε : ∀ j, I j → ℤˣ} {V : ∀ j, Space E (I j) (ε j)} {N : E} {s : ℕ → ℕ} {m : ℕ}
    (Y : ∀ j, j ≤ m → Grading (V j) N (X j) (s j))
    {κ : InfinitePlace E → ℕ → ℕ} {e : ℕ → InfinitePlace E → ℤ} {Input : Type*}
    (W : ∀ j (hj : j ≤ m), Input → (Y j hj).besselGroup → ℂ)
    (form : ∀ j, Input → AlgForm (X j) κ (e j))
    (hOdd : ∀ j ≤ m, Odd (s j))
    (hEquivariant : ∀ j (hj : j ≤ m) a, (Y j hj).IsEquivariant (W j hj a))
    (t₀ : (WeylIndex (X 0) κ → ℂ) →ₗ[ℂ] ℂ)
    (hInitial : ∀ a, W 0 (Nat.zero_le m) a = (Y 0 (Nat.zero_le m)).sourceFn t₀ (form 0 a))
    (hPair : ∀ j (hj : j + 1 ≤ m) (t : (WeylIndex (X j) κ → ℂ) →ₗ[ℂ] ℂ),
      ∃ t' : (WeylIndex (X (j + 1)) κ → ℂ) →ₗ[ℂ] ℂ, ∀ a,
        W j (Nat.le_of_succ_le hj) a = (Y j (Nat.le_of_succ_le hj)).sourceFn t (form j a) →
        ∀ g : G E (1 : X (j + 1) → ℤˣ),
          W (j + 1) hj a ⟨(Y (j + 1) hj).inclX g, (Y (j + 1) hj).inclX_mem_besselGroup g⟩ =
            algFormCoeff 1 t' (form (j + 1) a) g)
    (j : ℕ) (hj : j ≤ m) :
    ∃ t : (WeylIndex (X j) κ → ℂ) →ₗ[ℂ] ℂ, ∀ a, W j hj a = (Y j hj).sourceFn t (form j a) := by
  induction j with
  | zero => exact ⟨t₀, hInitial⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨t', ht'⟩ := hPair j hj t
    exact ⟨t', fun a ↦ (hEquivariant (j + 1) hj a).eq_sourceFn (hOdd (j + 1) hj) (ht' a (ht a))⟩

end ThetaLift.Seesaw

end
