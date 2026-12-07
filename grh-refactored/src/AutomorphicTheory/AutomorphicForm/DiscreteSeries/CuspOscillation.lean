module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.Cuspidality
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.CuspFrames
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.CuspidalOscillation
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.RealConvolution
public import AutomorphicTheory.AutomorphicForm.DiscreteSeries.TypeKernelDecay
public import Representations.UnitaryGroups.Adelic.Reduction.LatticeTransference

/-!
# Oscillation of a form high in a cusp

Decay and the variation of the archimedean type kernel bound the oscillation
of a form under small right translations. Cuspidality then bounds a value at
a point where the moved lattice has small first minimum.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm DiscreteSeries MatrixAlgebra MeasureTheory NumberField NumberFields Real

@[expose] public section


noncomputable section

namespace UnitaryGroups.Space.IsForm

open Fintype Matrix.Norms.L2Operator

/-- The value of a form high in a cusp is bounded by its global supremum bound
times the kernel majorant integral and the square root of the coefficient
variation on the specified ball. -/
theorem norm_le_typeKernel_oscillation_of_firstMinimum_lt
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
    {s : n → ℤˣ} {V : Space E n s} {A L M N : ℕ} [NeZero N]
    {l : InfinitePlace E → HCParam s} {y : G E s → ℂ}
    (hy : V.IsForm (FormKernel.ofHC l s) y)
    (h_gap : ∀ w : InfinitePlace E, (l w).HasLargeGap (4 * A))
    (hl : ∀ (w : InfinitePlace E) (i : n), |l w i| ≤ L)
    (h_integrable : 8 * card n ^ 2 < 2 * A)
    (hN : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) (hM : M ≠ 0)
    (h_level : HasLevel y (principalLevel n M))
    {δ S : ℝ} (hδ : δ ∈ Set.Ioc 0 1) (hS : ∀ g : G E s, ‖y g‖ ≤ S) {x : G E s}
    (h_small : (V.move x).firstMinimum < (δ / (M * cuspConst E n N ^ 2)) ^ card n) :
    ‖y x‖ ≤ 2 * (∫ z, typeKernelHalfDecayMajorant l A z) *
      √(card (InfinitePlace E) * (100 * (card n + L + 1) ^ 5 * δ)) * S := by
  let C : ℝ := √(card (InfinitePlace E) * (100 * (card n + L + 1) ^ 5 * δ))
  let major := typeKernelHalfDecayMajorant l A
  have h_major : ∀ z, 0 ≤ major z := fun z ↦ typeKernelHalfDecayMajorant_nonneg h_gap z
  have h_major_int : Integrable major :=
    (integrable_and_integral_typeKernelHalfDecayMajorant_le h_integrable h_gap hl).1
  have cusp : IsCuspKernel (4 * A) (typeKernel l s) := isCuspKernel_typeKernel h_gap
  refine hy.norm_le_of_firstMinimum_lt cusp hN hM h_level hδ.1 hδ.2 h_small fun u hu ↦ ?_
  have integrand_le (z : GInf E s) :
      ‖typeKernel l s (u⁻¹ * z) * y (x * (u, 1) * (u⁻¹ * z, 1)) -
        typeKernel l s z * y (x * (z, 1))‖ ≤ (major (u⁻¹ * z) + major z) * C * S := by
    have h_translate : x * (u, 1) * (u⁻¹ * z, 1) = x * (z, 1) := by simp [mul_assoc]
    rw [h_translate, ← sub_mul]
    refine norm_mul_le_of_le ((norm_typeKernel_inv_mul_sub_le_sqrt_dist h_gap hl u z).trans ?_) (hS _)
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by grw [hu]))
      (add_nonneg (h_major _) (h_major _))
  have conv_int (g : G E s) : Integrable fun z ↦ typeKernel l s z * y (g * (z, 1)) :=
    hy.isBoundedMeasurable.integrable_mul_comp cusp.integrable _
  have shift_int : Integrable fun z ↦ major (u⁻¹ * z) := h_major_int.comp_mul_left u⁻¹
  calc ‖y (x * (u, 1)) - y x‖
    _ = ‖∫ z, typeKernel l s (u⁻¹ * z) * y (x * (u, 1) * (u⁻¹ * z, 1)) -
        typeKernel l s z * y (x * (z, 1))‖ := by
      nth_rw 1 2 [← hy.realConv_eq cusp.integrable]
      rw [realConv, realConv, ← integral_mul_left_eq_self _ u⁻¹,
        ← integral_sub ((conv_int _).comp_mul_left _) (conv_int _)]
    _ ≤ ∫ z, (major (u⁻¹ * z) + major z) * C * S :=
      norm_integral_le_of_norm_le (((shift_int.add h_major_int).mul_const _).mul_const _) (.of_forall integrand_le)
    _ = _ := by
      rw [integral_mul_const, integral_mul_const, integral_add shift_int h_major_int,
        integral_mul_left_eq_self major, two_mul]

end UnitaryGroups.Space.IsForm

end
