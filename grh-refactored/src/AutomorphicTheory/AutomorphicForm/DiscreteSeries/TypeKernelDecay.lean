module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Representations.DiscreteSeries.FlenstedJensen.SquareIntegrability

/-!
# Decay of an archimedean type kernel

The product of the local majorants with half the decay exponent has an
integrable bound obtained by multiplying the local tail estimates.

## Relation to the literature

Source: undetermined.
-/

open Analysis DiscreteSeries Matrix MatrixAlgebra MeasureTheory NumberField NumberFields Real
  UnitaryGroups

@[expose] public section


noncomputable section

namespace AutomorphicForm

open Fintype Finset Matrix.Norms.L2Operator ComplexConjugate

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-- The product of the formal degrees times the local decay factors of exponent `2 * A`. -/
def typeKernelHalfDecayMajorant (l : InfinitePlace E → HCParam s) (A : ℕ) (u : GInf E s) : ℝ :=
  ∏ w : InfinitePlace E, (l w).formalDegree * (2 / ‖(u w).val.val‖) ^ (2 * A)

/-- The integral of the majorant is at most the product of the local tail bounds. -/
theorem integrable_and_integral_typeKernelHalfDecayMajorant_le [Nonempty n]
    {A L : ℕ} {l : InfinitePlace E → HCParam s}
    (h_integrable : 8 * card n ^ 2 < 2 * A)
    (h_gap : ∀ w : InfinitePlace E, (l w).HasLargeGap (4 * A))
    (hl : ∀ (w : InfinitePlace E) (i : n), |l w i| ≤ L) :
    Integrable (typeKernelHalfDecayMajorant l A) ∧
    ∫ u : GInf E s, typeKernelHalfDecayMajorant l A u ≤
      (8 * (2000 * (card n + L + 1) ^ 6) ^ (2 * card n ^ 2) * 2 ^ (2 * A)) ^
        card (InfinitePlace E) := by
  let factor (w : InfinitePlace E) (g : USign s) : ℝ :=
    (l w).formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ (2 * A)
  let C : ℝ := 8 * (2000 * (card n + L + 1) ^ 6) ^ (2 * card n ^ 2) * 2 ^ (2 * A)
  have tail (w : InfinitePlace E) :
      Integrable (factor w) ∧ ∫ g : USign s, factor w g ≤ C :=
    integral_tail_le (hg := h_gap w) (hl w) (2 * A) h_integrable
  refine ⟨.fintype_prod fun w ↦ (tail w).1, ?_⟩
  calc ∫ u : GInf E s, ∏ w, factor w (u w)
    _ = ∏ w, ∫ g : USign s, factor w g := integral_fintype_prod_volume_eq_prod factor
    _ ≤ ∏ _w : InfinitePlace E, C := prod_le_prod₀ (fun w _ ↦ by
      positivity [formalDegree_pos (h_gap w)]) fun w _ ↦ (tail w).2
    _ = _ := by simp only [C, prod_const, card_univ]

/-- The Lipschitz bound for the product of conjugated matrix coefficients at the
infinite places is the number of places times the local Lipschitz bound. -/
theorem norm_prod_conj_dsCoeff_inv_mul_sub_le_mul_dist [Nonempty n]
    {A L : ℕ} {l : InfinitePlace E → HCParam s}
    (h_gap : ∀ w : InfinitePlace E, (l w).HasLargeGap (4 * A))
    (hl : ∀ (w : InfinitePlace E) (i : n), |l w i| ≤ L) (u z : GInf E s) :
    ‖∏ w : InfinitePlace E, conj ((l w).dsCoeff ((u⁻¹ * z) w)) -
      ∏ w : InfinitePlace E, conj ((l w).dsCoeff (z w))‖ ≤
      card (InfinitePlace E) * (100 * (card n + L + 1) ^ 5 * dist u 1) := by
  let C : ℝ := 100 * (card n + L + 1) ^ 5
  let c (g : GInf E s) (w : NumberField.InfinitePlace E) : ℂ := conj ((l w).dsCoeff (g w))
  have factor_le (w : InfinitePlace E) : ‖c (u⁻¹ * z) w - c z w‖ ≤ C * dist u 1 := by
    -- `conj (dsCoeff g) = dsCoeff g⁻¹`, and `dsCoeff` is Lipschitz under right translation.
    calc ‖c (u⁻¹ * z) w - c z w‖
      _ = ‖(l w).dsCoeff ((z w)⁻¹ * u w : USign s) - (l w).dsCoeff ((z w)⁻¹ : USign s)‖ := by
        simp_rw [c, ← dsCoeff_inv (h_gap w), Pi.mul_apply, Pi.inv_apply, _root_.mul_inv_rev,
          inv_inv]
      _ ≤ 100 * (card n + L + 1) ^ 5 * ‖(u w : Matrix n n ℂ) - 1‖ :=
        norm_dsCoeff_sub_le (hg := h_gap w) (hl w) _ _
      _ ≤ C * dist u 1 :=
        mul_le_mul_of_nonneg_left ((dist_eq_norm _ _).symm.trans_le (dist_le_pi_dist u 1 w)) (by positivity)
  have sub_le : ‖c (u⁻¹ * z) - c z‖ ≤ C * dist u 1 := (pi_norm_le_iff_of_nonempty _).2 factor_le
  have norm_le_one (g : GInf E s) : ‖c g‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonempty _).2 fun w ↦ by simp [c, norm_dsCoeff_le_one (h_gap w)]
  -- `prodMap` is the product map `c ↦ ∏ w, c w`, multilinear of norm `1`.
  let prodMap : ContinuousMultilinearMap ℂ (fun _ : NumberField.InfinitePlace E ↦ ℂ) ℂ :=
    .mkPiAlgebra ℂ (NumberField.InfinitePlace E) ℂ
  calc ‖prodMap (c (u⁻¹ * z)) - prodMap (c z)‖
    _ ≤ ‖prodMap‖ * card (InfinitePlace E) * max ‖c (u⁻¹ * z)‖ ‖c z‖ ^ (card (InfinitePlace E) - 1) * ‖c (u⁻¹ * z) - c z‖ :=
      prodMap.norm_image_sub_le _ _
    _ ≤ ‖prodMap‖ * card (InfinitePlace E) * 1 ^ (card (InfinitePlace E) - 1) * (C * dist u 1) := by
      grw [norm_le_one, norm_le_one, max_self, sub_le]
    _ = _ := by simp [prodMap, C, mul_assoc]

/-- The half-decay majorant is nonnegative for parameters of the stated gaps. -/
lemma typeKernelHalfDecayMajorant_nonneg [Nonempty n]
    {A : ℕ} {l : InfinitePlace E → HCParam s}
    (h_gap : ∀ w : InfinitePlace E, (l w).HasLargeGap (4 * A)) (z : GInf E s) :
    0 ≤ typeKernelHalfDecayMajorant l A z :=
  prod_nonneg fun w _ ↦ mul_nonneg (formalDegree_pos (h_gap w)).le (by positivity)

/-- The geometric mean of the coefficient variation and the two kernel decay
majorants bounds the difference of the type kernel at the two points. -/
theorem norm_typeKernel_inv_mul_sub_le_sqrt_dist [Nonempty n]
    {A L : ℕ} {l : InfinitePlace E → HCParam s}
    (h_gap : ∀ w : InfinitePlace E, (l w).HasLargeGap (4 * A))
    (hl : ∀ (w : InfinitePlace E) (i : n), |l w i| ≤ L) (u z : GInf E s) :
    ‖typeKernel l s (u⁻¹ * z) - typeKernel l s z‖ ≤
      (typeKernelHalfDecayMajorant l A (u⁻¹ * z) + typeKernelHalfDecayMajorant l A z) *
        √(card (InfinitePlace E) * (100 * (card n + L + 1) ^ 5 * dist u 1)) := by
  let C : ℝ := card (InfinitePlace E) * (100 * (card n + L + 1) ^ 5 * dist u 1)
  let deg : ℝ := ∏ w, (l w).formalDegree
  let ψ (g : GInf E s) : ℂ := ∏ w, conj ((l w).dsCoeff (g w))
  let decay (g : GInf E s) : ℝ := ∏ w, (2 / ‖(g w : Matrix n n ℂ)‖) ^ (2 * A)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (mul_nonneg (by positivity) dist_nonneg)
  have deg_pos : 0 < deg := prod_pos fun w _ ↦ formalDegree_pos (h_gap w)
  have kernel_eq (g : GInf E s) : typeKernel l s g = deg * ψ g := by
    simp [typeKernel, dsKernel, deg, ψ, Finset.prod_mul_distrib]
  have majorant_eq (g : GInf E s) : typeKernelHalfDecayMajorant l A g = deg * decay g :=
    Finset.prod_mul_distrib
  have ψ_le (g : GInf E s) : ‖ψ g‖ ≤ decay g ^ 2 :=
    calc ‖ψ g‖
      _ = ∏ w, ‖(l w).dsCoeff (g w)‖ := by simp only [ψ, norm_prod, RCLike.norm_conj]
      _ ≤ ∏ w, (2 / ‖(g w : Matrix n n ℂ)‖) ^ (4 * A) := by
        gcongr with w
        exact norm_dsCoeff_le_pow (h_gap w) le_add_self (g w)
      _ = decay g ^ 2 := by simp only [decay, ← prod_pow, ← pow_mul]; ring_nf
  have lipschitz : ‖ψ (u⁻¹ * z) - ψ z‖ ≤ C :=
    norm_prod_conj_dsCoeff_inv_mul_sub_le_mul_dist h_gap hl u z
  have ψ_sub_le : ‖ψ (u⁻¹ * z) - ψ z‖ ≤ (decay (u⁻¹ * z) + decay z) * √C := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    calc ‖ψ (u⁻¹ * z) - ψ z‖ ^ 2
      _ ≤ C * (decay (u⁻¹ * z) ^ 2 + decay z ^ 2) := by
        rw [sq ‖_‖]
        nth_grw 1 [lipschitz, norm_sub_le, ψ_le, ψ_le]
      _ ≤ C * (decay (u⁻¹ * z) + decay z) ^ 2 := by
        gcongr
        exact pow_add_pow_le (by positivity) (by positivity) two_ne_zero
      _ = ((decay (u⁻¹ * z) + decay z) * √C) ^ 2 := by
        rw [mul_pow, sq_sqrt hC, mul_comm C]
  calc ‖typeKernel l s (u⁻¹ * z) - typeKernel l s z‖
    _ = deg * ‖ψ (u⁻¹ * z) - ψ z‖ := by
      rw [kernel_eq, kernel_eq, ← mul_sub, norm_mul, Complex.norm_of_nonneg deg_pos.le]
    _ ≤ deg * ((decay (u⁻¹ * z) + decay z) * √C) :=
      mul_le_mul_of_nonneg_left ψ_sub_le deg_pos.le
    _ = _ := by rw [majorant_eq, majorant_eq, ← mul_add, mul_assoc]

end AutomorphicForm

end
