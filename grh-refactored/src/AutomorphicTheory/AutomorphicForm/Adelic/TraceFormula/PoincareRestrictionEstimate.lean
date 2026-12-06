module

public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.PrincipalLevelPeriods
public import AutomorphicTheory.AutomorphicForm.DiscreteSeries.TypeKernelDecay

/-!
# Averaging bounds for the restriction of a type kernel

The integral of a lower-rank type kernel against the translated higher-rank
type coefficients factors over the infinite places. Averaging the real
convolution gives the value of an automorphic form times this integral.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm DiscreteSeries Matrix MatrixAlgebra MeasureTheory NumberField NumberFields
  UnitaryGroups

@[expose] public section


noncomputable section

open ComplexConjugate Finset Fintype U Norms.L2Operator

namespace AutomorphicForm

section Local

variable {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {A : ℕ} {β : ℝ}

/-- Let the parameter `l` have large gaps for `4 * A` (`HasLargeGap`), let `16 ≤ β` and
`‖ω‖ ^ 2 ≤ β`. Then the norm of the kernel `dsKernel l r`, times
`(2 (‖inl s 1 r * ω‖ ‖ω‖)²) ^ A * 16 ^ A`, is at most
`l.formalDegree * (2 / ‖r‖) ^ (2 A) * (2 β) ^ (3 A)`. Here `inl s 1 r = diag(r, 1)`. -/
lemma norm_dsKernel_mul_pow_le [Nonempty n] {l : HCParam s} (h_gap : l.HasLargeGap (4 * A))
    (hβ : 16 ≤ β) {ω : USign (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hω : ‖(ω : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β) (r : USign s) :
    ‖dsKernel l r‖ *
      ((2 * (‖((inl s 1 r * ω : USign (s ⊕ᵥ 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ *
        ‖(ω : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) ^ 2) ^ A * 16 ^ A) ≤
      l.formalDegree * (2 / ‖(r : Matrix n n ℂ)‖) ^ (2 * A) * (2 * β) ^ (3 * A) := by
  set ρ : ℝ := ‖(r : Matrix n n ℂ)‖
  set σ : ℝ := ‖(ω : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖
  have ρ_pos : 0 < ρ := one_pos.trans_le (one_le_norm r)
  have hdeg : 0 < l.formalDegree := formalDegree_pos h_gap
  have kernel_le : ‖dsKernel l r‖ ≤ l.formalDegree * (2 / ρ) ^ (4 * A) := by
    grw [← norm_dsCoeff_le_pow h_gap le_add_self r]
    simp [dsKernel, abs_of_pos hdeg]
  have norm_le :
      ‖((inl s 1 r * ω : USign (s ⊕ᵥ 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ≤ ρ * σ :=
    (norm_mul_le _ _).trans_eq (by simp [ρ, σ, one_le_norm])
  calc
    _ ≤ l.formalDegree * (2 / ρ) ^ (4 * A) * ((2 * (ρ * β) ^ 2) ^ A * β ^ A) := by
      grw [kernel_le, norm_le, mul_assoc ρ, ← sq, hω, hβ]
    _ = l.formalDegree * (2 / ρ) ^ (2 * A) * (2 * β) ^ (3 * A) := by
      simp only [pow_mul, mul_assoc, ← mul_pow]
      congr 2
      field

end Local

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {A : ℕ}

/-- Let the parameters `l w` have large gaps for `4 A`, so that their formal degrees are positive,
and let `ω` be a real point, with a component `ω w` in `U(s ⊕ᵥ 1)` at each infinite place `w`. Pair
the conjugate of the kernel `typeKernel l s`, divided by the value of the kernel at `1`, with the
restriction along `inl s 1 : r ↦ r ⊕ 1` of
`translatedTypeCoefficient l' ω ω g = ∏ w, conj ((l' w).dsCoeff ((ω w)⁻¹ * g w * ω w))`. This integral over
the real points is the product over `w` of the local pairings of the matrix coefficients. -/
lemma integral_translatedTypeCoefficient_mul_eq_prod [Nonempty n]
    {l : NumberField.InfinitePlace E → HCParam s}
    {l' : NumberField.InfinitePlace E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (h_gap : ∀ w : NumberField.InfinitePlace E, (l w).HasLargeGap (4 * A))
    (ω : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))) :
    ∫ z : GInf E s,
        translatedTypeCoefficient l' ω ω (inl s 1 ∘ z) * (conj (typeKernel l s z) / typeKernel l s 1) =
      ∏ w : NumberField.InfinitePlace E, ∫ r : USign s, (l w).dsCoeff r *
        conj ((l' w).dsCoeff ((ω w)⁻¹ * inl s 1 r * ω w : USign (s ⊕ᵥ 1))) := by
  rw [← integral_fintype_prod_volume_eq_prod]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  -- The formal degrees in `dsKernel` are positive and cancel in the quotient.
  simp [translatedTypeCoefficient, field, typeKernel, dsKernel, prod_mul_distrib, prod_eq_zero_iff, ne_of_gt,
    formalDegree_pos (h_gap _)]

/-- Right translation of the point by the real point `u` moves `u ⊕ 1` into the left argument of
the translated coefficient. -/
lemma realConv_translatedTypeCoefficient_mul
    (l' : NumberField.InfinitePlace E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ)))
    (α ω : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))) (y : G E s → ℂ) (x : G E s) (u : GInf E s) :
    realConv (fun r : GInf E s ↦ translatedTypeCoefficient l' α ω (inl s 1 ∘ r)) y (x * (u, 1)) =
      realConv (fun r : GInf E s ↦ translatedTypeCoefficient l' (inl s 1 ∘ u * α) ω (inl s 1 ∘ r)) y x := by
  rw [realConv, realConv, ← integral_mul_left_eq_self (fun z ↦ _ * y (x * (z, 1))) u]
  -- The products stay in the group, where `(inl u)⁻¹ * inl u` cancels.
  simp [translatedTypeCoefficient, mul_assoc, -Subgroup.coe_mul,
    -MulMemClass.coe_mul]

end AutomorphicForm

namespace UnitaryGroups.Space.IsForm

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {A : ℕ}

/-- Averaging the translated coefficient against the lower-rank type kernel
bounds the product of the local pairings times the value of the form.
The estimate retains the integral of the kernel majorant and the exact
constant supplied by the convolution estimate. -/
lemma norm_mul_restrictionPairing_le [Nonempty n]
    {V : Space E n s} {l : InfinitePlace E → HCParam s}
    {l' : InfinitePlace E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (h_gap : ∀ w : InfinitePlace E, (l w).HasLargeGap (4 * A))
    {β : ℝ} (hβ : 16 ≤ β) {ω : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hω : ∀ w : InfinitePlace E, ‖(ω w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β)
    {y : G E s → ℂ} (hy : V.IsForm (typeKernel l s) y) (x : G E s)
    (h_majorant : Integrable (typeKernelHalfDecayMajorant l A)) {C : ℝ} (hC : 0 ≤ C)
    (h_conv : ∀ α : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ)),
      Integrable (fun r : GInf E s ↦ translatedTypeCoefficient l' α ω (inl s 1 ∘ r)) ∧
      ‖realConv (fun r : GInf E s ↦ translatedTypeCoefficient l' α ω (inl s 1 ∘ r)) y x‖ ≤
        sliceConst A α ω * C) :
    ‖∏ w : InfinitePlace E, ∫ r : USign s, (l w).dsCoeff r *
        conj ((l' w).dsCoeff ((ω w)⁻¹ * inl s 1 r * ω w : USign (s ⊕ᵥ 1)))‖ * ‖y x‖ ≤
      (∫ u : GInf E s, typeKernelHalfDecayMajorant l A u) *
        (((2 * β) ^ (3 * A) * volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1}) ^
          card (InfinitePlace E) * C) := by
  set v : ℝ := volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1}
  let ψ (α : GInf E (s ⊕ᵥ 1)) (r : GInf E s) : ℂ :=
    translatedTypeCoefficient l' α ω (inl s 1 ∘ r)
  let growth (α : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))) (w : InfinitePlace E) : ℝ :=
    (2 * (‖(α w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ *
      ‖(ω w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) ^ 2) ^ A
  have h_decay (α : GInf E (s ⊕ᵥ 1)) :
      ‖realConv (ψ α) y x‖ ≤ (∏ w, growth α w * (16 ^ A * v)) * C := (h_conv α).2
  have cusp : IsCuspKernel (4 * A) (typeKernel l s) := isCuspKernel_typeKernel h_gap
  let η : ℂ := ∫ z, ψ ω z * (conj (typeKernel l s z) / typeKernel l s 1)
  have average : ∫ u, typeKernel l s u * realConv (ψ ω) y (x * (u, 1)) = η * y x := by
    rw [integral_mul_realConv hy.isBoundedMeasurable (h_conv ω).1 cusp.integrable _]
    simp_rw [hy.realConv_translate cusp, ← mul_assoc, integral_mul_const, η, ψ]
  have pairing : η = ∏ w : InfinitePlace E, ∫ r : USign s, (l w).dsCoeff r *
      conj ((l' w).dsCoeff ((ω w)⁻¹ * inl s 1 r * ω w : USign (s ⊕ᵥ 1))) :=
    integral_translatedTypeCoefficient_mul_eq_prod h_gap ω
  have integrand_le (u : GInf E s) : ‖typeKernel l s u * realConv (ψ ω) y (x * (u, 1))‖ ≤
      typeKernelHalfDecayMajorant l A u * (((2 * β) ^ (3 * A) * v) ^ card (InfinitePlace E) * C) := by
    calc ‖typeKernel l s u * realConv (ψ ω) y (x * (u, 1))‖
      _ ≤ (∏ w, ‖dsKernel (l w) (u w)‖ * (growth (inl s 1 ∘ u * ω) w * 16 ^ A) * v) * C := by
        grw [norm_mul, realConv_translatedTypeCoefficient_mul, h_decay (inl s 1 ∘ u * ω)]
        simp [typeKernel, prod_mul_distrib, mul_assoc]
      _ ≤ (∏ w, (l w).formalDegree * (2 / ‖(u w : Matrix n n ℂ)‖) ^ (2 * A) *
          (2 * β) ^ (3 * A) * v) * C := by
        gcongr (∏ w, ?_ * _) * _ with w
        exact norm_dsKernel_mul_pow_le (h_gap w) hβ (hω w) (u w)
      _ = typeKernelHalfDecayMajorant l A u *
          (((2 * β) ^ (3 * A) * v) ^ card (InfinitePlace E) * C) := by
        simp only [typeKernelHalfDecayMajorant, prod_mul_distrib, prod_const, card_univ]
        ring
  rw [← pairing, ← norm_mul, ← average, ← integral_mul_const]
  exact norm_integral_le_of_norm_le (h_majorant.mul_const _) (.of_forall integrand_le)

end UnitaryGroups.Space.IsForm

end
