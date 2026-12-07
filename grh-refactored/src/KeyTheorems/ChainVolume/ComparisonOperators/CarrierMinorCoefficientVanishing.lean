module

public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.KernelClassPairing
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import KeyTheorems.PoincareMap.DiscreteSeries.ArchimedeanCells.ComplexPlace
public import KeyTheorems.ChainVolume.ComparisonOperators.ThetaKernelIsolation
public import KeyTheorems.Exchange.DefiniteSpace.CarrierClassSumIntegrals
public import KeyTheorems.Exchange.DefiniteSpace.CarrierHeckeIndices
public import KeyTheorems.Exchange.DefiniteSpace.DeterminantKernels
public import KeyTheorems.Exchange.DefiniteClassSums
public import KeyTheorems.Exchange.DefiniteSpace.ClassSumConjugation
public import KeyTheorems.ChainVolume.ComparisonGeometry.ComparisonData
public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.Reproduction
public import AutomorphicTheory.ThetaLift.PairLifts.CharacterLiftNorm
public import AutomorphicTheory.ThetaLift.SingleLifts.AdjointThetaLift
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import KeyTheorems.ChainVolume.ComparisonGeometry.LineCoordinates
public import AutomorphicTheory.AutomorphicForm.General.ClassCount

import all KeyTheorems.ChainVolume.ComparisonOperators.PaddedCarrierMinors
import all KeyTheorems.ChainVolume.ComparisonOperators.CarrierKernelPeriods

/-! # Carrier minor coefficients and vanishing of class pairings -/

open Analysis AutomorphicForm ClassField DiscreteSeries FormalSeries MatrixAlgebra NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section

open ChainVolume

open Weil

open ThetaLift

open Exchange

open Exchange

open ThetaLift.Rows Rows ThetaLift.Rows

namespace DiscreteSeries

open MeasureTheory Matrix Norms.L2Operator NumberField ThetaLift.Rows ThetaLift.Rows Rows

/-- Reproduce the integral of a holomorphic form times the Weil coefficient of a
padded minor product. The signed rows give the coefficient factorization, and
the three holomorphic weights add to the weight of its conjugate factor. -/
theorem integral_mul_paddedMinorProd_coefficient
    {E n a b c : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [Nonempty (a ⊕ b)]
    {s : n → ℤˣ} (negativeRows : b → n) (positiveRows : c → a → n)
    (negativeExponent : InfinitePlace E → ℕ) (positiveExponent : InfinitePlace E → c → ℕ)
    (h_neg : ∀ i, s (negativeRows i) = -1) (h_pos : ∀ k i, s (positiveRows k i) = 1)
    (γ e : InfinitePlace E → ℤ)
    {o : a ⊕ b → ℤ} {w u₁ : InfinitePlace E → a ⊕ b → ℤ}
    {f : GInf E (1 ⊕ᵥ -1 : a ⊕ b → ℤˣ) → ℂ} :
    let sign : a ⊕ b → ℤˣ := 1 ⊕ᵥ -1
    let c₀ (h : GInf E sign) :=
      polyMatrixCoeff sign s γ e (Exchange.paddedMinorProd negativeRows positiveRows
        negativeExponent positiveExponent) h 1
    let u₂ (v : InfinitePlace E) (i : a ⊕ b) : ℤ :=
      if sign i = 1 then -((∑ k, positiveExponent v k : ℕ) : ℤ) +
        (NumberFields.Exchange.negCount s - e v)
      else (Fintype.card n - NumberFields.Exchange.negCount s : ℕ) +
        (NumberFields.Exchange.negCount s - e v)
    let u₃ (v : InfinitePlace E) (i : a ⊕ b) : ℤ :=
      if sign i = 1 then 0 else negativeExponent v + NumberFields.Exchange.negCount s
    IsPosFirstOrder sign o → IsHolOfWeight sign o w f →
    (∀ v, IsKDominant sign o (u₁ v)) → (∀ v, IsKDominant sign o (u₂ v)) →
    (∀ v, IsKDominant sign o (u₃ v)) → u₃ = w + u₁ + u₂ →
    Integrable (fun h ↦ f h * c₀ h * holMinorsPi sign u₁ h) →
    ∫ h, f h * c₀ h * holMinorsPi sign u₁ h =
      (∫ h, ‖holMinorsPi sign u₃ h‖ ^ 2 : ℝ) * (f 1 * c₀ 1) := by
  intro sign c₀ u₂ u₃ ho hf h_dom₁ h_dom₂ h_dom₃ h_weight h_int
  have h_factor (h : GInf E sign) :
      c₀ h = c₀ 1 * holMinorsPi sign u₂ h * starRingEnd ℂ (holMinorsPi sign u₃ h) :=
    Exchange.polyMatrixCoeff_paddedMinorProd_eq_holMinorsPi_mul_conj
      negativeRows positiveRows negativeExponent positiveExponent h_neg h_pos γ e h
  have h_const : IsHolOfWeight sign o u₂ (fun h ↦ c₀ 1 * holMinorsPi sign u₂ h) := by
    simpa only [Finset.sum_singleton] using IsHolOfWeight.sum (T := {()}) (fun _ : Unit ↦ c₀ 1)
      fun _ ↦ isHolOfWeight_holMinorsPi ho h_dom₂
  have h_hol : IsHolOfWeight sign o u₃
      (fun h ↦ f h * holMinorsPi sign u₁ h * (c₀ 1 * holMinorsPi sign u₂ h)) := by
    rw [h_weight]
    exact (hf.mul ho.1 (isHolOfWeight_holMinorsPi ho h_dom₁)).mul ho.1 h_const
  have h_integrand (h : GInf E sign) :
      f h * c₀ h * holMinorsPi sign u₁ h =
        f h * holMinorsPi sign u₁ h * (c₀ 1 * holMinorsPi sign u₂ h) *
          starRingEnd ℂ (holMinorsPi sign u₃ h) := by
    rw [h_factor h]
    ring
  simp only [h_integrand] at h_int ⊢
  simpa using h_hol.integral_mul_conj_holMinorsPi ho h_dom₃ h_int

/-- The first minimum at a peak of a holomorphic form in `rapidOfLevel V a` is at least
`(√(A * A'))⁻¹` under the weight and level bounds. -/
theorem _root_.ThetaLift.Rows.IsPeak.le_firstMinimum_of_mem_rapidOfLevel
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
    {s : n → ℤˣ} {V : Space E n s} {o : n → ℤ} {u : InfinitePlace E → n → ℤ}
    {F : UnitaryGroups.G E s → ℂ} {g : UnitaryGroups.G E s} (hg : IsPeak F g)
    {a : 𝓞 E} {A A' : ℝ} (hF : F ∈ rapidOfLevel V a) (ho : IsPosFirstOrder s o)
    (h_gap : ∀ w : InfinitePlace E, HasHolGap s (u w) 1)
    (h_wt : ∀ (w : InfinitePlace E) (i : n), |(u w i : ℝ)| ≤ A)
    (hA : 2 ≤ A) (hA' : 1 ≤ A') (ha : star a = -a)
    (ha_im : ∀ w : InfinitePlace E, (Φ w a.val).im ∈ Set.Ioc 0 A')
    (h_hol : IsAdelicHol o u F) : (√(A * A'))⁻¹ ≤ (V.move g).firstMinimum :=
  hg.le_firstMinimum A A' ho h_gap h_wt hA hA' ha ha_im hF.1.1.rat_mul
    (apply_mul_of_mem_rapidOfLevel hF) h_hol

/-- A form vanishes when kernels approximating `K₀` at its peaks have zero weighted integrals
and `(4 * Γ + 1) * error < 1`, where `Γ` is the tail integral bound and `error` multiplies
`‖K₀ 1‖ * maxOpNorm h^(6*d)`. -/
private theorem eq_zero_of_orthogonal_peak_approximations
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
    {s : n → ℤˣ} {o : n → ℤ} {u u' : InfinitePlace E → n → ℤ}
    (V : Space E n s) {a : 𝓞 E} {A A' : ℝ} {t : ℕ}
    (h_rank : Fintype.card n ≤ t)
    (hu : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u)
    (hu' : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u')
    {L : InfinitePlace E → ℕ} (hL : ∀ τ (i : n), |2 * u τ i + twoRho (-o) ⊤ i| ≤ L τ)
    (hu_le : ∀ (τ : InfinitePlace E) (i : n), |(u τ i : ℝ)| ≤ A) (hA : 2 ≤ A)
    (hA' : 1 ≤ A') (ha : star a = -a)
    (ha_im : ∀ τ : InfinitePlace E, (Φ τ a.val).im ∈ Set.Ioc 0 A')
    {F : UnitaryGroups.G E s → ℂ} (hF : F ∈ rapidOfLevel V a) (hF_hol : IsAdelicHol o u F)
    {K₀ : GInf E s → ℂ} {C : ℝ} (hK₀_ne : K₀ 1 ≠ 0)
    (hK₀_le : ∀ h : GInf E s, ‖K₀ h‖ ≤ C) {error : ℝ}
    (h_small :
      (4 * holomorphicMinorTailIntegralBound (Fintype.card n)
        (kernelSeparationExponent (Core.numInfPlaces E) t) L + 1) *
        error < 1) :
    let d := kernelSeparationExponent (Core.numInfPlaces E) t
    (∀ x : UnitaryGroups.G E s, (√(A * A'))⁻¹ ≤ (V.move x).firstMinimum →
      ∃ K : GInf E s → ℂ, IsHolOfWeight s o (u - u') K ∧
        (∀ h, ‖K h - K₀ h‖ ≤
          (error * ‖K₀ 1‖) * maxOpNorm h ^ (6 * d)) ∧
        ∫ h : GInf E s, star (F (x * (h, 1))) * K h * holMinorsPi s u' h = 0) →
    F = 0 := by
  intro d h_approx
  by_contra hF_ne
  obtain ⟨z, hz⟩ := exists_isPeak_of_mem_rapidOfLevel hF hF_ne
  have ht_pos : 0 < t := Fintype.card_pos.trans_le h_rank
  have hf : 0 < Core.numInfPlaces E := Fintype.card_pos
  have h_gap_one (τ : InfinitePlace E) : HasHolGap s (u τ) 1 := by
    intro i j hi hj
    have h_one : (1 : ℤ) ≤ (holomorphicKernelGap (Core.numInfPlaces E) t : ℤ) :=
      by exact_mod_cast one_le_holomorphicKernelGap hf ht_pos
    exact (add_le_add_right h_one _).trans (hu.hasHolGap τ i j hi hj)
  have hK_small : ‖K₀ 1‖ ≤
      (4 * holomorphicMinorTailIntegralBound (Fintype.card n) d L + 1) * (error * ‖K₀ 1‖) :=
    norm_apply_one_le_of_forall_isPeak h_rank hu hu' hL hF.1.1.continuous
      hF_hol hz hK₀_le fun x hx ↦
        h_approx x (hx.le_firstMinimum_of_mem_rapidOfLevel hF hu.isPosFirstOrder h_gap_one hu_le
          hA hA' ha ha_im hF_hol)
  have h_lt := mul_lt_mul_of_pos_right h_small (norm_pos_iff.2 hK₀_ne)
  rw [mul_assoc, one_mul] at h_lt
  exact (not_le_of_gt h_lt) hK_small

open Finset Fintype Fock in
/-- Orthogonality of all period combinations against the staircase kernel forces `F = 0`
when the approximations have relative error `error` and `(4 * Γ + 1) * error < 1`.
Here `Γ` is the holomorphic minor tail integral bound for the weight of `star F`. -/
theorem eq_zero_of_orthogonal_staircase_class_pairing
    {E n n' I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype n'] [DecidableEq n'] [Fintype I]
    {s : n → ℤˣ} {o : n → ℤ} {ord : n → ℕ} {l : n → ℤ}
    {u : InfinitePlace E → n → ℤ} (S : Space E n s) {a : 𝓞 E} {A A' : ℝ} {t : ℕ}
    (h_rank : card n ≤ t)
    (hu : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u)
    {L : InfinitePlace E → ℕ} (hL : ∀ τ (i : n), |2 * u τ i + twoRho (-o) ⊤ i| ≤ L τ)
    (hl : ∀ i j, s i = s j → o i < o j → l i < l j) (hl_inj : l.Injective)
    (ho_count : ∀ i, ord i = #{j : n | s j = s i ∧ s i * l i < s i * l j})
    (hu_le : ∀ τ i, |(u τ i : ℝ)| ≤ A) (hA : 2 ≤ A)
    (hA' : 1 ≤ A') (ha : star a = -a)
    (ha_im : ∀ τ : InfinitePlace E, (Φ τ a.val).im ∈ Set.Ioc 0 A')
    {κ : InfinitePlace E → ℕ → ℕ}
    (hκ : ∀ τ i, card {j : n // s j = -1} < i → κ τ i = 0)
    (𝔪 : Modulus E) {N : 𝓞 E} [Fact (N ≠ 0)]
    (hN : 𝔪.ideal = Ideal.span {N}) (h𝔪 : Nonempty 𝔪.places)
    {α β : AutChar E} {w : InfinitePlace E → ℤ}
    (hα : α.HasWeight (fun _ ↦ Exchange.negCount s) 1) (hβ : β.HasWeight w 1)
    (h_rank_kernel : 2 * card n < card n') (z : n ↪ n')
    (F : UnitaryGroups.G E s → ℂ) (period : I → UnitaryGroups.G E s → ℂ)
    (hF : star F ∈ rapidOfLevel S a) (hF_hol : IsAdelicHol o u (star F))
    (h_level : ∀ i, F * period i ∈ rapidOfLevel S N)
    {K₀ : GInf E s → ℂ} {C : ℝ} (hK₀_ne : K₀ 1 ≠ 0)
    (hK₀_le : ∀ h : GInf E s, ‖K₀ h‖ ≤ C) {error : ℝ}
    (h_small :
      (4 * holomorphicMinorTailIntegralBound (card n) (kernelSeparationExponent (Core.numInfPlaces E) t) L + 1) *
        error < 1) :
    let u' (τ : InfinitePlace E) := staircaseWeight n' s ord (Pi.single (-1) (κ τ)) (-w τ)
    let kernel (g : UnitaryGroups.G E s) (p : StdClasses (principalLevel n' N)) :=
      ThetaLift.Rows.negativeColumnInclusionKernel S α β 𝔪 z ord κ g p.out
    let d := kernelSeparationExponent (Core.numInfPlaces E) t
    IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u' →
    (∀ i x, IsHolOfWeight s o (u - u') (fun h : GInf E s ↦ period i (x * (h, 1)))) →
    (∀ i ζ, ∫ g, F g * period i g * kernelClassPairing kernel ζ g ∂S.quotMeasure = 0) →
    (∀ x : UnitaryGroups.G E s, (√(A * A'))⁻¹ ≤ (S.move x).firstMinimum →
      ∃ c : I → ℂ, ∀ h : GInf E s, ‖(∑ i, c i * period i (x * (h, 1))) - K₀ h‖ ≤
        (error * ‖K₀ 1‖) * maxOpNorm h ^ (6 * d)) →
    F = 0 := by
  intro u' kernel d hu' h_hol_period h_orth h_approx
  suffices h_star : star F = 0 from star_eq_zero.1 h_star
  refine eq_zero_of_orthogonal_peak_approximations S h_rank hu hu' hL
    hu_le hA hA' ha ha_im hF hF_hol hK₀_ne hK₀_le h_small ?_
  intro x hx
  obtain ⟨c, hc⟩ := h_approx x hx
  refine ⟨fun h ↦ ∑ i, c i * period i (x * (h, 1)),
    .sum _ fun i ↦ h_hol_period i x, hc, ?_⟩
  simpa only [Pi.star_apply, star_star] using
    ThetaLift.Rows.integral_mul_sum_eq_zero_of_staircase_class_pairing hu.isPosFirstOrder hl hl_inj
      ho_count hκ S 𝔪 hN h𝔪 hα hβ h_rank_kernel z F period h_level hu'.isKDominant
      (integrable_holMinorsPi (t := t) h_rank hu')
      h_orth c x

/-- Integrate a coefficient against the carrier and the weight:
`∫ x, carrier x * coefficient x h * weight x`. -/
noncomputable def weightedCoefficientIntegral {G H : Type*} [MeasureSpace G]
    (carrier : G → ℂ) (coefficient : G → H → ℂ) (weight : G → ℂ) (h : H) : ℂ :=
  ∫ x, carrier x * coefficient x h * weight x

/-- The uniform bound from the peak, the identity coefficient, and the weight is
`2 * ‖peak‖ * ‖coefficient‖ * tailBound * weightNormSq`. -/
noncomputable def weightedCoefficientIntegralBound (peak coefficient : ℂ)
    (tailBound weightNormSq : ℝ) : ℝ :=
  2 * ‖peak‖ * ‖coefficient‖ * tailBound * weightNormSq

/-- The integral of a kernel approximated with error coefficient `ε` yields a period
approximation with error coefficient `2 * ε * Γ`. Here `Γ` bounds the product of the
holomorphic minor tail integrals, and the period error is relative to `‖F₀ 1‖`. -/
theorem coefficientIntegral_spec_of_kernel_approximation
    {E n n' r I X : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype n'] [DecidableEq n']
    [Fintype r] [DecidableEq r] [Fintype I]
    {s : n → ℤˣ} {s' : n' → ℤˣ} {sr : r → ℤˣ} {o : n → ℤ}
    {u v : InfinitePlace E → n → ℤ} {t : ℕ}
    (h_rank : Fintype.card n ≤ t)
    (hu : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u)
    (hv : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) v)
    {L : InfinitePlace E → ℕ} (hL : ∀ τ (i : n), |2 * u τ i + twoRho (-o) ⊤ i| ≤ L τ)
    -- The translated peak, its coefficient, and restriction to the real group of interest.
    {f : GInf E s → ℂ} (hf : Continuous f) (hf_ne : f 1 ≠ 0)
    (hf_peak : ∀ h, ‖f h‖ ≤ 2 * ‖f 1‖)
    (C : GInf E s → GInf E s' → ℂ) (hC : ∀ h, Continuous (fun x ↦ C x h))
    (hC_ne : C 1 1 ≠ 0) (hC_le : ∀ x h, ‖C x h‖ ≤ ‖C 1 1‖)
    (e : GInf E sr → GInf E s') (e_one : e 1 = 1)
    (e_norm : ∀ h, maxOpNorm (e h) ≤ maxOpNorm h)
    (h_reproduce : Integrable (fun x ↦ f x * C x 1 * holMinorsPi s v x) →
      ∫ x, f x * C x 1 * holMinorsPi s v x =
        (∫ x, ‖holMinorsPi s u x‖ ^ 2 : ℝ) * (f 1 * C 1 1))
    -- Kernel approximation and its expansion in periods.
    (K : X → GInf E s → GInf E s' → ℂ) (period : I → X → GInf E sr → ℂ)
    (hK : ∀ g h, Continuous (fun x ↦ K g x h))
    {ε : ℝ} (hε : 0 ≤ ε)
    (h_near : ∀ g x h, ‖K g x h - C x h‖ ≤
      ε *
        (maxOpNorm x * maxOpNorm h) ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t) *
        ‖C 1 1‖)
    (h_sum : ∀ g, ∃ c : I → ℂ, ∀ h, ∑ i, c i * period i g h =
      ∫ x, f x * K g x (e h) * holMinorsPi s v x) :
    let d := kernelSeparationExponent (Core.numInfPlaces E) t
    let Γ := holomorphicMinorTailIntegralBound (Fintype.card n) d L
    let J : ℝ := ∫ x, ‖holMinorsPi s u x‖ ^ 2
    let F₀ (h : GInf E sr) := weightedCoefficientIntegral f C (holMinorsPi s v) (e h)
    F₀ 1 ≠ 0 ∧
    (∀ h, ‖F₀ h‖ ≤ weightedCoefficientIntegralBound (f 1) (C 1 1) Γ J) ∧
    ∀ g, ∃ c : I → ℂ, ∀ h, ‖∑ i, c i * period i g h - F₀ h‖ ≤
      2 * ε * Γ * ‖F₀ 1‖ * maxOpNorm h ^ (6 * d) := by
  intro d Γ J F₀
  have hJ : 0 < J := integral_norm_holMinorsPi_sq_pos (t := t) h_rank hu
  have hΓ : 0 ≤ Γ := by
    dsimp only [Γ, holomorphicMinorTailIntegralBound, formalDegreeTailIntegralBound]
    positivity
  have h_bound {A : GInf E s → ℂ} {B : ℝ} (hA : Continuous A)
      (hA_le : ∀ x, ‖A x‖ ≤ B * maxOpNorm x ^ (6 * d)) :
      Integrable (fun x ↦ f x * A x * holMinorsPi s v x) ∧
      ‖∫ x, f x * A x * holMinorsPi s v x‖ ≤ 2 * ‖f 1‖ * B * Γ * J := by
    have h_mul (x : GInf E s) :
        ‖f x * A x‖ ≤ 2 * ‖f 1‖ * B * maxOpNorm x ^ (6 * d) := by
      grw [norm_mul, hf_peak, hA_le, ← mul_assoc]
    simpa only [Pi.mul_def, Pi.mul_apply, Γ, J, d] using
      integrable_mul_holMinorsPi h_rank hu hv hL (hf.mul hA) h_mul
  have h_coeff (h : GInf E s') :
      Integrable (fun x ↦ f x * C x h * holMinorsPi s v x) ∧
      ‖∫ x, f x * C x h * holMinorsPi s v x‖ ≤ 2 * ‖f 1‖ * ‖C 1 1‖ * Γ * J :=
    h_bound (hC h) fun x ↦ (hC_le x h).trans
      (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (one_le_maxOpNorm x)))
  have h_one : F₀ 1 = J * (f 1 * C 1 1) := by
    simp only [F₀, weightedCoefficientIntegral, e_one]
    exact h_reproduce (h_coeff 1).1
  refine ⟨by simp [h_one, hJ.ne', hf_ne, hC_ne], fun h ↦ (h_coeff (e h)).2, fun g ↦ ?_⟩
  obtain ⟨c, hc⟩ := h_sum g
  refine ⟨c, fun h ↦ ?_⟩
  let A (x : GInf E s) := K g x (e h) - C x (e h)
  let error := ε * maxOpNorm (e h) ^ (6 * d) * ‖C 1 1‖
  have hA_le (x : GInf E s) : ‖A x‖ ≤ error * maxOpNorm x ^ (6 * d) :=
    (h_near g x (e h)).trans_eq (by dsimp only [error]; rw [mul_pow]; ring)
  obtain ⟨hA_int, hA_bound⟩ := h_bound (A := A) ((hK g (e h)).sub (hC (e h))) hA_le
  have h_diff : (∑ i, c i * period i g h) - F₀ h =
      ∫ x, f x * A x * holMinorsPi s v x := by
    simp only [F₀, weightedCoefficientIntegral]
    rw [hc, sub_eq_iff_eq_add, ← integral_add hA_int (h_coeff (e h)).1]
    simp [A, ← add_mul, ← mul_add]
  have norm_one : ‖F₀ 1‖ = J * (‖f 1‖ * ‖C 1 1‖) := by
    simp [h_one, abs_of_pos hJ]
  calc ‖(∑ i, c i * period i g h) - F₀ h‖
    _ ≤ 2 * ‖f 1‖ * error * Γ * J := by rwa [h_diff]
    _ ≤ 2 * ‖f 1‖ * (ε * maxOpNorm h ^ (6 * d) * ‖C 1 1‖) * Γ * J := by
      unfold error
      grw [e_norm h]
    _ = 2 * ε * Γ * ‖F₀ 1‖ * maxOpNorm h ^ (6 * d) := by
      rw [norm_one]
      ring

end DiscreteSeries

end
