module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Complex.Order

/-!
# Pairings through scaled compositions with adjoints

## Relation to the literature

Source: undetermined. The comparison of the two pairings follows by pulling each
pairing back to the same period map and comparing the scalar factors.
-/

@[expose] public section

namespace MatrixAlgebra

open Function LinearMap Module

/-- A scalar multiple of an adjoint composition cannot vanish if it equals an
injective period map on a nonzero source. Dividing by this scalar gives the
adjoint image of a vector. -/
lemma ne_zero_and_adjoint_apply_eq_inv_smul_of_smul_comp_eq {S U V : Type}
    [AddCommGroup S] [Module ℂ S] [Module.Finite ℂ S]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (u : S →ₗ[ℂ] V) (G : U →ₗ[ℂ] V) (period : S →ₗ[ℂ] U)
    (h_source : finrank ℂ S ≠ 0) (h_period : Injective period) {c : ℂ}
    (h_comp : c • G.adjoint ∘ₗ u = period) :
    c ≠ 0 ∧ ∀ x, G.adjoint (u x) = c⁻¹ • period x := by
  obtain ⟨x, hx⟩ := finrank_pos_iff_exists_ne_zero.mp h_source.pos
  have hc : c ≠ 0 := by
    intro h_zero
    have h_eq : period x = period 0 := by simp [← h_comp, h_zero]
    exact hx (h_period h_eq)
  exact ⟨hc, fun x ↦ (eq_inv_smul_iff₀ hc).2 (LinearMap.congr_fun h_comp x)⟩

/-- If the adjoint image of a lift is a fixed map scaled by `c⁻¹`, the pairing against
`A • (G ∘ G.adjoint)` pulls back to the pairing through the fixed map with factor
`A / ‖c‖²`. -/
lemma inner_smul_comp_adjoint_of_adjoint_apply_eq_inv_smul {S U V : Type}
    [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (u : S →ₗ[ℂ] V) (G : U →ₗ[ℂ] V) (period : S →ₗ[ℂ] U) (A : ℂ) {c : ℂ}
    (h_adj : ∀ x, G.adjoint (u x) = c⁻¹ • period x) (x y : S) :
    inner ℂ (u x) ((A • (G ∘ₗ G.adjoint)) (u y)) =
      A / (‖c‖ : ℂ) ^ 2 * inner ℂ (period x) (period y) := by
  rw [LinearMap.smul_apply, LinearMap.comp_apply, inner_smul_right,
    ← LinearMap.adjoint_inner_left]
  simp only [h_adj]
  rw [inner_smul_left, inner_smul_right, ← Complex.conj_mul', map_inv₀]
  ring

open scoped ComplexOrder in
/-- Two pullback pairings through the same injective period map differ by the ratio
`‖c₀‖² / ‖c‖²`. The reference pairing is positive on a nonzero vector when the
common operator scale is positive. -/
lemma inner_smul_comp_adjoint_pos_and_ratio {S U V V₀ : Type}
    [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    [NormedAddCommGroup V₀] [InnerProductSpace ℂ V₀] [Module.Finite ℂ V₀]
    (u : S →ₗ[ℂ] V) (u₀ : S →ₗ[ℂ] V₀)
    (G : U →ₗ[ℂ] V) (G₀ : U →ₗ[ℂ] V₀) (period : S →ₗ[ℂ] U) (h_period : Injective period)
    (A : ℝ) (hA : 0 < A) {c c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (h_adj : ∀ x, G.adjoint (u x) = c⁻¹ • period x)
    (h_adj₀ : ∀ x, G₀.adjoint (u₀ x) = c₀⁻¹ • period x) :
    (∀ x, x ≠ 0 →
      0 < inner ℂ (u₀ x) (((A : ℂ) • (G₀ ∘ₗ G₀.adjoint)) (u₀ x))) ∧
    ∀ x y, inner ℂ (u x) (((A : ℂ) • (G ∘ₗ G.adjoint)) (u y)) =
      ((‖c₀‖ : ℂ) ^ 2 / (‖c‖ : ℂ) ^ 2) *
        inner ℂ (u₀ x) (((A : ℂ) • (G₀ ∘ₗ G₀.adjoint)) (u₀ y)) := by
  have h_ref := inner_smul_comp_adjoint_of_adjoint_apply_eq_inv_smul u₀ G₀ period A h_adj₀
  refine ⟨fun x hx ↦ ?_, fun x y ↦ ?_⟩
  · rw [h_ref, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    have h_norm : 0 < ‖period x‖ := norm_pos_iff.2 ((map_ne_zero_iff _ h_period).2 hx)
    have h_pos : 0 < A / ‖c₀‖ ^ 2 * ‖period x‖ ^ 2 :=
      mul_pos (div_pos hA (pow_pos (norm_pos_iff.2 hc₀) _)) (pow_pos h_norm _)
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow] using
      (Complex.zero_lt_real.2 h_pos)
  · rw [inner_smul_comp_adjoint_of_adjoint_apply_eq_inv_smul u G period A h_adj, h_ref]
    have h_ne : (‖c₀‖ : ℂ) ≠ 0 := by simp [hc₀]
    field_simp

end MatrixAlgebra
