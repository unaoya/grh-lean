module

public import AutomorphicTheory.AutomorphicForm.GLn.Dual

/-!
# Integrality and norm bounds from a Weyl dual pairing

Tests against the integral dual lattice recover coordinate integrality after
dividing the pairing by the hook number. Tests against the complex dual space
bound the Weyl norm through the Hermitian pairing.

## Relation to the literature

Source: undetermined.
-/

open FormalSeries Matrix MatrixAlgebra NumberField NumberFields Real SchurModule

@[expose] public section


noncomputable section

namespace AutomorphicForm.IsDualPairing

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
  {l : InfinitePlace E → n → ℤ} {A : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ}

/-- If every pairing with an integral dual vector is the hook number times an
element of `R`, all coordinates of the vector lie in `R`. -/
lemma mem_subring_of_pairing_eq_hookNumber_mul (hA : IsDualPairing κ κ' e e' l A)
    (R : Subring ℂ) {ζ : WeylIndex n κ → ℂ}
    (hζ : ∀ w : WeylIndex n κ' → ℤ, ∃ a ∈ R,
      (fun k : WeylIndex n κ' ↦ (w k : ℂ)) ⬝ᵥ A.map (↑) *ᵥ ζ =
        (hookNumber κ' (rankAt fun _ ↦ n) : ℂ) * a)
    (i : WeylIndex n κ) : ζ i ∈ R := by
  obtain ⟨C, hC⟩ := hA.exists_mul_eq_hookNumber
  obtain ⟨a, ha, h_pair⟩ := hζ (C i)
  have h_coord : (hookNumber κ' (rankAt fun _ ↦ n) : ℂ) * ζ i =
      (hookNumber κ' (rankAt fun _ ↦ n) : ℂ) * a :=
    (congrFun (hC ζ) i).symm.trans h_pair
  have h_hook : (hookNumber κ' (rankAt fun _ ↦ n) : ℂ) ≠ 0 := by
    exact_mod_cast hookNumber_ne_zero
  rwa [mul_left_cancel₀ h_hook h_coord]

/-- A bound on all conjugated dual pairings bounds the conjugated Weyl norm.
The squared norm bound is the square of the constant multiplying the dual
vector's norm. -/
lemma weylNormSq_le_of_norm_pairing_le (hA : IsDualPairing κ κ' e e' l A)
    (σ : ℂ ≃+* ℂ) {ζ : WeylIndex n κ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hζ : ∀ v : WeylIndex n κ' → ℂ,
      ‖σ (v ⬝ᵥ A.map (↑) *ᵥ ζ)‖ ≤ K * √(weylNormSq (σ ∘ v))) :
    weylNormSq (σ ∘ ζ) ≤ K ^ 2 := by
  obtain ⟨w, hw_norm, hw_pair⟩ := hA.exists_eq_gramForm (σ ∘ ζ)
  have h_eq : (weylNormSq w : ℂ) = σ ((σ.symm ∘ w) ⬝ᵥ A.map (↑) *ᵥ ζ) :=
    calc _ = w ⬝ᵥ A.map (↑) *ᵥ (σ ∘ ζ) :=
          (SchurModule.GL.coe_weylNormSq w).trans (hw_pair w).symm
      _ = _ := by simp [dotProduct, mulVec]
  have h_le : weylNormSq w ≤ K * √(weylNormSq w) :=
    calc weylNormSq w = ‖(weylNormSq w : ℂ)‖ := by simp [abs_of_nonneg]
      _ ≤ K * √(weylNormSq (σ ∘ σ.symm ∘ w)) := by
        rw [h_eq]
        exact hζ _
      _ = _ := by simp [Function.comp_def]
  have h_root : √(weylNormSq w) ≤ K :=
    div_sqrt.ge.trans (div_le_of_le_mul₀ (sqrt_nonneg _) hK h_le)
  rw [← hw_norm]
  exact (sqrt_le_iff.1 h_root).2

end AutomorphicForm.IsDualPairing

end
