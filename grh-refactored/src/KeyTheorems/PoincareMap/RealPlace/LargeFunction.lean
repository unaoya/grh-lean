module

public import KeyTheorems.PoincareMap.RealPlace.StationaryBesselPoint
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups

/-!
# Integrals of Bessel averages

Unfolding the Bessel group and the quotient by its unipotent subgroup gives
the Haar integral. For parameters with a large gap, the Bessel averages
converge, satisfy the Bessel transformation law and are reproduced by the
discrete series kernel. The stationary point gives the lower bound.

## Relation to the literature

Source: new. Integrals of Bessel averages and a lower bound at the stationary point, shown for this
proof.
-/

open Analysis DiscreteSeries FormalSeries MatrixAlgebra NumberFields SchurModule UnitaryGroups Weil

@[expose] public section

open Exchange

open PoincareMap

noncomputable section

namespace PoincareMap

open Matrix Complex Norms.L2Operator ComplexConjugate Finset Fin RealPlace Filling BesselSeriesData
  IsHermitianInvolution MeasureTheory Subgroup

namespace DiscreteSeries
open Analysis.DiscreteSeries DiscreteSeries MatrixAlgebra.DiscreteSeries NumberFields.DiscreteSeries UnitaryGroups.DiscreteSeries

variable {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ}

/-- The measure on `R` unfolds 𝖴∖G₁ to G₁: for measurable `f ≥ 0`, the integral of `f (x s y)` over
`s` in `R` and then over `y` in G₁ for `besselQuotMeasure`, which computes integrals over 𝖴∖G₁,
is the integral of `f` over G₁. -/
lemma lintegral_unfold_besselGraphMeasure {x : 𝔰.G₁} (f : 𝔰.G₁ → ENNReal) (hf : Measurable f) :
    ∫⁻ g : 𝔰.G₁, f g = ∫⁻ y : 𝔰.G₁, ∫⁻ s : 𝔰.besselGraph,
      f (x * (s.val.fst * y)) ∂𝔰.besselGraphMeasure ∂besselQuotMeasure := by
  -- Write `s = k * u` with `k` in `H` and `u` in `𝖴`. The integrals over `u` and `y` unfold to one
  -- over the whole group, where left invariance removes `x * k`; and `H` has total mass `1`.
  have h_orbit :
      ∫⁻ y : 𝔰.G₁, ∫⁻ u : (𝔰.middleGram (1 : ℂ)).besselU, ∫⁻ k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
          f (x * (embedH k * (u.val * y))) ∂volume ∂𝔰.besselHaar ∂besselQuotMeasure =
        ∫⁻ g : 𝔰.G₁, ∫⁻ k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), f (x * (embedH k * g)) :=
    lintegral_orbitMeasure_lintegral
      (f := fun g : 𝔰.G₁ ↦ ∫⁻ k, f (x * (embedH k * g))) (by fun_prop)
  simp (disch := fun_prop) only [Shape.besselGraphMeasure, lintegral_map, lintegral_prod,
    Shape.besselGraphChart_apply_coe, mul_assoc]
  rw [h_orbit, lintegral_lintegral_swap (by fun_prop)]
  simp [← mul_assoc, lintegral_mul_left_eq_self]

end DiscreteSeries

end PoincareMap

/-! ## The Bessel integral -/

namespace PoincareMap.DiscreteSeries
open Analysis.DiscreteSeries DiscreteSeries MatrixAlgebra.DiscreteSeries NumberFields.DiscreteSeries UnitaryGroups.DiscreteSeries

open Matrix Fintype Complex Norms.L2Operator MeasureTheory ComplexConjugate ENNReal HCParam
  InnerProductSpace ContinuousLinearMap

variable {𝔰 : Shape} {I : Type*} {ε : 𝔰.BesselIndex → ℤˣ} [Fintype I] [DecidableEq I]
  [UnitarySignFrame 𝔰 ε]

/-- The map `(y, s) ↦ s y` carries the measures of 𝖴∖G₁ and of the Bessel group `R = 𝖴 H` to the
Haar measure of G₁. -/
lemma measurePreserving_unfold_besselGraphMeasure :
    MeasurePreserving (fun q : 𝔰.G₁ × 𝔰.besselGraph ↦ q.snd.val.fst * q.fst)
      (besselQuotMeasure.prod 𝔰.besselGraphMeasure) volume := by
  refine ⟨by fun_prop, Measure.ext_of_lintegral _ fun (g : 𝔰.G₁ → ℝ≥0∞) (hg : Measurable g) ↦ ?_⟩
  simp (disch := fun_prop) only [lintegral_map, lintegral_prod,
    lintegral_unfold_besselGraphMeasure (x := 1) g hg, one_mul]

variable (l : HCParam ε) (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) (x : 𝔰.G₁)
  (v : EuclideanSpace ℂ I)

/-- The volume of the set of `s` in `R` with `‖x⁻¹ s x - 1‖ ≤ 1`, the matrix `x⁻¹ s x` being written
in the frame of signs `ε` (the first component of `besselPairHom x s`). -/
noncomputable def besselBallVolume : ℝ≥0∞ :=
  𝔰.besselGraphMeasure {s : 𝔰.besselGraph |
    ‖((besselPairHom (ε := ε) x s).fst : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1‖ ≤ 1}

/-- The ball whose volume is `besselBallVolume x` has finite measure, as the conjugation by `x` is
proper on `R`. -/
lemma besselBallVolume_ne_top : besselBallVolume (ε := ε) x ≠ ∞ :=
  measure_ball_ne_top_of_isProperMap 𝔰.besselGraphMeasure
    (j := (MonoidHom.fst _ _).comp (besselPairHom x)) (isProperMap_besselPairHom_fst x) 1

/-- The ball whose volume is `besselBallVolume x` has nonzero measure, as it is a neighbourhood of
`1` in `R`. -/
lemma besselBallVolume_ne_zero : besselBallVolume (ε := ε) x ≠ 0 := by
  have h_cont : Continuous fun s : 𝔰.besselGraph ↦ (besselPairHom (ε := ε) x s).fst :=
    (isProperMap_besselPairHom_fst x).continuous
  exact measure_sublevel_ne_zero _

/-- The covering bound: let `N = 9 r ^ 2`. The integral of `(2 / ‖x⁻¹ s y‖) ^ N` over `s` in
`besselGraph` (the group `R`) is at most `16 ^ N` times `besselBallVolume x`, uniformly in `y`. The
norm is the operator norm in the frame of signs `ε` (via `frameEquiv`). -/
lemma lintegral_decay_le_besselBallVolume (y : 𝔰.G₁) :
    ∫⁻ s : 𝔰.besselGraph,
        .ofReal ((2 / ‖(frameEquiv (ε := ε) (x⁻¹ * (s.val.fst * y)) :
          Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖) ^ (9 * 𝔰.r ^ 2))
        ∂𝔰.besselGraphMeasure ≤
      .ofReal (16 ^ (9 * 𝔰.r ^ 2)) * besselBallVolume (ε := ε) x := by
  let j : 𝔰.besselGraph →* USign ε := (MonoidHom.fst _ _).comp (besselPairHom x)
  have hj_apply (s : 𝔰.besselGraph) : j s = frameEquiv (x⁻¹ * s.val.fst * x) := rfl
  -- The general covering bound for the proper map `j`, at the point `x⁻¹ y`.
  have hr : 0 < 𝔰.r ^ 2 := pow_pos Fintype.card_pos 2
  refine (lintegral_decay_le 𝔰.besselGraphMeasure (j := j) (isProperMap_besselPairHom_fst x)
    (by lia) (frameEquiv (x⁻¹ * y))).trans_eq' ?_
  simp_rw [hj_apply, ← map_mul, mul_assoc, mul_inv_cancel_left]

variable {l rep v} {excess : ℕ}

/-- If `l` has the gap `500 r ^ 3 + excess` (`HasLargeGap`), its coefficient `c_λ`, which is
`l.dsCoeffInFrame`, satisfies `|c_λ(g)| ≤ (2 / ‖g‖) ^ (j + 9 r ^ 2)` for `j ≤ excess`, the norm
being read in the frame of signs `ε`. -/
lemma norm_dsCoeffInFrame_le (h_gap : l.HasLargeGap excess) {j : ℕ} (hj : j ≤ excess) (g : 𝔰.G₁) :
    ‖l.dsCoeffInFrame g‖ ≤
      (2 / ‖(frameEquiv (ε := ε) g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖) ^
        (j + 9 * 𝔰.r ^ 2) := by
  have h_sq : 𝔰.r ^ 2 ≤ 𝔰.r ^ 3 := pow_le_pow_right₀ Fintype.card_pos (by lia)
  have h_exponent : j + 9 * 𝔰.r ^ 2 ≤ gapThreshold 𝔰.BesselIndex excess := by grind
  exact norm_dsCoeff_le_pow h_gap (mod_cast h_exponent) _

/-- For a continuous representation `rep`, the integrand `besselIntegrand l rep x v y s`, which is
`c_λ(x⁻¹ s y) π(s)⁻¹ v` with `c_λ = l.dsCoeffInFrame`, is jointly continuous in `y` and `s`. -/
lemma continuous_besselIntegrand (h_cont : Continuous rep) :
    Continuous (besselIntegrand l rep x v).uncurry := by
  change Continuous fun q : 𝔰.G₁ × 𝔰.besselGraph ↦
    l.dsCoeffInFrame (x⁻¹ * (q.snd.val.fst * q.fst)) •
      wave (-simpleRootSum q.snd.val.fst) • WithLp.toLp 2 ((rep q.snd.val.snd⁻¹).val *ᵥ v.ofLp)
  fun_prop [simpleRootSum, wave]

/-- For a unit vector `v`, the norm of the integrand `c_λ(x⁻¹ s y) π(s)⁻¹ v` is `|c_λ(x⁻¹ s y)|`,
as `π` is unitary. -/
lemma enorm_besselIntegrand (hv_norm : ‖v‖ = 1) (y : 𝔰.G₁) (s : 𝔰.besselGraph) :
    ‖besselIntegrand l rep x v y s‖ₑ = ‖l.dsCoeffInFrame (x⁻¹ * (s.val.fst * y))‖ₑ := by
  simp [besselIntegrand, ← ofReal_norm, norm_smul, hv_norm, Unitary.norm_map]

/-- For a unit vector `v` and a parameter `l` of gap `500 r³ + excess`, the integral over `R` of the
norm of `besselIntegrand l rep x v y` is at most `16 ^ (9 r ^ 2)` times `besselBallVolume x`, the
volume of `{‖x⁻¹ s x - 1‖ ≤ 1}` in `R`. -/
lemma lintegral_enorm_besselIntegrand_le (hv_norm : ‖v‖ = 1) (h_gap : l.HasLargeGap excess)
    (y : 𝔰.G₁) :
    ∫⁻ s : 𝔰.besselGraph, ‖besselIntegrand l rep x v y s‖ₑ ∂𝔰.besselGraphMeasure ≤
      .ofReal (16 ^ (9 * 𝔰.r ^ 2)) * besselBallVolume (ε := ε) x := by
  refine (lintegral_mono fun s ↦ ?_).trans (lintegral_decay_le_besselBallVolume x y)
  grw [enorm_besselIntegrand x hv_norm, ← ofReal_norm,
    norm_dsCoeffInFrame_le h_gap (Nat.zero_le excess), zero_add]

/-- For a continuous representation `rep`, a unit vector `v` and a parameter `l` of gap
`500 r³ + excess`, the integral over `R` defining `besselAverage l rep x v y` converges
absolutely. -/
lemma integrable_besselIntegrand (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) (y : 𝔰.G₁) :
    Integrable (besselIntegrand l rep x v y) 𝔰.besselGraphMeasure :=
  ⟨((continuous_besselIntegrand x h_cont).uncurry_left y).aestronglyMeasurable,
    (lintegral_enorm_besselIntegrand_le x hv_norm h_gap y).trans_lt
      (mul_lt_top ofReal_lt_top (besselBallVolume_ne_top x).lt_top)⟩

/-- Let `rep` be a continuous unitary representation of `H` on `ℂ^I`, `v` a unit vector of `ℂ^I`,
`x` a point of `G₁`, and `l = 2λ` a parameter with coefficient `c_λ = l.dsCoeffInFrame` and large
gap. For `s = (g, h)` in `R` let `π(s)` be the scalar `wave (simpleRootSum g)` times the operator
`besselValueRep rep h` of `rep h`. Let `W = besselAverage l rep x v`, that is,
`W(y) = ∫_R c_λ(x⁻¹ t y) π(t)⁻¹ v dt` for the measure `du dh` on `R = 𝖴 H`. Then
`W(s y) = π(s) W(y)` for all `s` in `R` and `y` in `G₁`. -/
lemma besselAverage_mul (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) (s : 𝔰.besselGraph) (y : 𝔰.G₁) :
    besselAverage l rep x v (s.val.fst * y) =
      wave (simpleRootSum s.val.fst) •
        (besselValueRep rep s.val.snd).val (besselAverage l rep x v y) := by
  -- Substitute `t * s⁻¹` for `t`; the measure is right invariant and `simpleRootSum` is additive.
  have h_wave (t : 𝔰.besselGraph) : wave (-simpleRootSum (t.val.fst * s.val.fst⁻¹)) =
      wave (simpleRootSum s.val.fst) * wave (-simpleRootSum t.val.fst) := by
    simp [simpleRootSum_mul, Filling.simpleRootSum_inv, wave, ← exp_add, add_sub_add_comm]
  have h_point (t : 𝔰.besselGraph) : besselIntegrand l rep x v (s.val.fst * y) (t * s⁻¹) =
      wave (simpleRootSum s.val.fst) •
        (besselValueRep rep s.val.snd).val (besselIntegrand l rep x v y t) := by
    simp [besselIntegrand, h_wave, mul_assoc, smul_smul, mul_left_comm]
  rw [besselAverage, besselAverage, ← integral_mul_right_eq_self _ s⁻¹, funext h_point,
    integral_smul, integral_comp_comm _ (integrable_besselIntegrand x h_cont hv_norm h_gap y)]

/-- Let `rep` be a continuous unitary representation of `H`, `v` a unit vector, and `l = 2λ` a
parameter with coefficient `c_λ = l.dsCoeffInFrame` and large gap. Let `π` be the representation of
`R = 𝖴 H` that is `rep` on `H` and the character `ψ(u) = exp (σ - conj σ)`, `σ = simpleRootSum u`,
on the unipotent group `𝖴`. Then `W = besselAverage l rep x v`, given by
`W(y) = ∫_R c_λ(x⁻¹ s y) π(s)⁻¹ v ds`, is a Bessel function: it is bounded and measurable, with
`W(u y) = ψ(u) W(y)` for `u` in `𝖴` and `W(h y) = rep h W(y)` for `h` in `H`. -/
lemma isBesselFunction_besselAverage (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) : IsBesselFunction rep (besselAverage l rep x v) where
  stronglyMeasurable :=
    (continuous_besselIntegrand x h_cont).stronglyMeasurable.integral_prod_right
  bounded :=
    have h_le (y : 𝔰.G₁) : ‖besselAverage l rep x v y‖ₑ ≤
        .ofReal (16 ^ (9 * 𝔰.r ^ 2)) * besselBallVolume (ε := ε) x :=
      (enorm_integral_le_lintegral_enorm _).trans
        (lintegral_enorm_besselIntegrand_le x hv_norm h_gap y)
    ⟨_, fun y ↦ toReal_mono (mul_ne_top ofReal_ne_top (besselBallVolume_ne_top x)) (h_le y)⟩
  map_unipotent_mul s hs y := by
    simpa using besselAverage_mul x h_cont hv_norm h_gap (𝔰.besselGraphChart ⟨⟨s, hs⟩, 1⟩) y
  map_unitary_mul k y := by
    simpa [simpleRootSum_eq_zero_of_mem_besselH, wave, besselValueRep] using
      besselAverage_mul x h_cont hv_norm h_gap (𝔰.besselGraphChart ⟨1, k⟩) y

/-- Let `rep` be a continuous unitary representation of `H` on `ℂ^I`, `v` a unit vector of `ℂ^I`,
`x` a point of `G₁`, and `l = 2λ` a parameter with coefficient `c_λ = l.dsCoeffInFrame`, formal
degree `deg` and large gap. Let `W = besselAverage l rep x v`. Then convolution with the idempotent
kernel `e_λ = deg c_λ` reproduces `W`: `∫ e_λ(a⁻¹) W(y a) da = W(y)` for all `y` in `G₁`. -/
lemma convolve_besselAverage (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) :
    convolve (besselAverage l rep x v) (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) =
      besselAverage l rep x v := by
  -- Exchange the two integrals and use the product formula of the kernel `deg * c_λ`.
  have h_kernel : IsIdempotentKernel fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g :=
    isIdempotentKernel_dsCoeffInFrame h_gap
  have h_reprod (g : 𝔰.G₁) :
      ∫ a : 𝔰.G₁, l.formalDegree * l.dsCoeffInFrame a⁻¹ * l.dsCoeffInFrame (g * a) =
        l.dsCoeffInFrame g := by
    have h_deg : (l.formalDegree : ℂ) ≠ 0 := ofReal_ne_zero.2 (formalDegree_pos h_gap).ne'
    have h_one : l.dsCoeffInFrame (1 : 𝔰.G₁) = 1 := by simp [dsCoeffInFrame]
    have h_product := h_kernel.integral_inv_mul_translate g 1
    simp only [mul_one, h_one, div_mul_cancel₀ _ h_deg] at h_product
    rw [← mul_right_inj' h_deg, ← h_product, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun a ↦ mul_left_comm ..)
  funext y
  have h_reprod_integrand (s : 𝔰.besselGraph) :
      ∫ a : 𝔰.G₁, (l.formalDegree * l.dsCoeffInFrame a⁻¹) • besselIntegrand l rep x v (y * a) s =
        besselIntegrand l rep x v y s := by
    simp [besselIntegrand, smul_smul _ (l.dsCoeffInFrame (_ : 𝔰.G₁)), ← mul_assoc,
      integral_smul_const, h_reprod]
  -- The double integral converges, by the covering bound and the integrability of the kernel.
  have h_int : Integrable (Function.uncurry fun (a : 𝔰.G₁) (s : 𝔰.besselGraph) ↦
      (l.formalDegree * l.dsCoeffInFrame a⁻¹) • besselIntegrand l rep x v (y * a) s)
      (volume.prod 𝔰.besselGraphMeasure) := by
    have h_integrand_cont : Continuous (besselIntegrand l rep x v).uncurry :=
      continuous_besselIntegrand x h_cont
    refine ⟨Continuous.aestronglyMeasurable (by fun_prop), (lintegral_prod_le _).trans_lt ?_⟩
    calc ∫⁻ a : 𝔰.G₁, ∫⁻ s : 𝔰.besselGraph,
          ‖(l.formalDegree * l.dsCoeffInFrame a⁻¹) • besselIntegrand l rep x v (y * a) s‖ₑ
          ∂𝔰.besselGraphMeasure
      _ ≤ ∫⁻ a : 𝔰.G₁, ‖l.formalDegree * l.dsCoeffInFrame a⁻¹‖ₑ *
          (.ofReal (16 ^ (9 * 𝔰.r ^ 2)) * besselBallVolume (ε := ε) x) := by
        simp_rw [enorm_smul, lintegral_const_mul' _ _ enorm_ne_top]
        grw [lintegral_enorm_besselIntegrand_le x hv_norm h_gap]
      _ < ∞ := by
        rw [lintegral_mul_const'' _ (by fun_prop)]
        exact mul_lt_top h_kernel.integrable.comp_inv.hasFiniteIntegral
          (mul_lt_top ofReal_lt_top (besselBallVolume_ne_top x).lt_top)
  simp only [besselAverage, convolve, ← integral_smul, integral_integral_swap h_int,
    h_reprod_integrand]

/-- For a unit vector `v`, the norm of `besselAverage l rep x v y` is at most the integral of
`|c_λ(x⁻¹ s y)|` over `s` in `R`, where `c_λ = l.dsCoeffInFrame`. -/
lemma enorm_besselAverage_le (hv_norm : ‖v‖ = 1) (y : 𝔰.G₁) :
    ‖besselAverage l rep x v y‖ₑ ≤
      ∫⁻ s : 𝔰.besselGraph, ‖l.dsCoeffInFrame (x⁻¹ * (s.val.fst * y))‖ₑ
        ∂𝔰.besselGraphMeasure := by
  simp_rw [← enorm_besselIntegrand (rep := rep) x hv_norm]
  exact enorm_integral_le_lintegral_enorm _

/-- Let `rep` be a continuous unitary representation of `H`, `v` a unit vector, and `l = 2λ` a
parameter with coefficient `c_λ = l.dsCoeffInFrame` and large gap. Then
`W = besselAverage l rep x v`, given by `W(y) = ∫_R c_λ(x⁻¹ s y) π(s)⁻¹ v ds` with `π` the unitary
representation of `R = 𝖴 H` in `besselIntegrand`, is integrable for `besselQuotMeasure`, the measure
on G₁ that computes integrals over 𝖴∖G₁. -/
lemma integrable_besselAverage (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) : Integrable (besselAverage l rep x v) besselQuotMeasure := by
  -- The upper bound of `‖W‖` unfolds to the integral of `|c_λ|` over G₁.
  have h_coeff_int : Integrable (l.dsCoeffInFrame : 𝔰.G₁ → ℂ) :=
    (integrable_const_mul_iff (ofReal_ne_zero.2 (formalDegree_pos h_gap).ne').isUnit _).1
      (isIdempotentKernel_dsCoeffInFrame h_gap).integrable
  refine ⟨(isBesselFunction_besselAverage x h_cont hv_norm
    h_gap).stronglyMeasurable.aestronglyMeasurable, ?_⟩
  calc _ ≤ ∫⁻ y : 𝔰.G₁, ∫⁻ s : 𝔰.besselGraph, ‖l.dsCoeffInFrame (x⁻¹ * (s.val.fst * y))‖ₑ
          ∂𝔰.besselGraphMeasure ∂besselQuotMeasure :=
      lintegral_mono (enorm_besselAverage_le x hv_norm)
    _ = ∫⁻ g : 𝔰.G₁, ‖l.dsCoeffInFrame g‖ₑ :=
      (lintegral_unfold_besselGraphMeasure (‖l.dsCoeffInFrame ·‖ₑ) (by fun_prop)).symm
    _ < ∞ := h_coeff_int.hasFiniteIntegral

/-- The norm is a period. Let `rep` be a continuous unitary representation of `H`, `v` a unit
vector, and `l = 2λ` a parameter with coefficient `c_λ = l.dsCoeffInFrame`, formal degree `deg` and
large gap. Let `W = besselAverage l rep x v`. Then `deg ‖W‖₂ ^ 2 = ⟪v, W(x)⟫`, the norm being that
of L²(𝖴∖G₁), computed by `besselQuotMeasure`. -/
lemma formalDegree_mul_integral_norm_sq_besselAverage (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) :
    ((l.formalDegree * ∫ y : 𝔰.G₁, ‖besselAverage l rep x v y‖ ^ 2 ∂besselQuotMeasure : ℝ) : ℂ) =
      ⟪v, besselAverage l rep x v x⟫_ℂ := by
  -- Insert the integral for one factor of `⟪W y, W y⟫`, unfold, and use that `e_λ` reproduces `W`
  -- at the point `x`.
  set W : 𝔰.G₁ → EuclideanSpace ℂ I := besselAverage l rep x v
  have hW : IsBesselFunction rep W := isBesselFunction_besselAverage x h_cont hv_norm h_gap
  have h_kernel : IsIdempotentKernel fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g :=
    isIdempotentKernel_dsCoeffInFrame h_gap
  -- `Φ` is the integrand of `deg * ⟪W, W⟫` after one factor has been unfolded to G₁.
  let Φ (g : 𝔰.G₁) : ℂ := conj (l.formalDegree * l.dsCoeffInFrame (x⁻¹ * g)) * ⟪v, W g⟫_ℂ
  have hΦ_int : Integrable Φ := by
    obtain ⟨C, hC⟩ := hW.bounded
    refine (conjCLE.integrable_comp_iff.2 (h_kernel.integrable.comp_mul_left x⁻¹)).mul_bdd
      (c := ‖v‖ * C) hW.stronglyMeasurable.aestronglyMeasurable.const_inner (.of_forall fun g ↦ ?_)
    grw [norm_inner_le_norm, hC]
  have h_insert (y : 𝔰.G₁) : ∫ s : 𝔰.besselGraph, Φ (s.val.fst * y) ∂𝔰.besselGraphMeasure =
      l.formalDegree * (‖W y‖ ^ 2 : ℂ) := by
    have h_point (s : 𝔰.besselGraph) :
        Φ (s.val.fst * y) = l.formalDegree * conj ⟪W y, besselIntegrand l rep x v y s⟫_ℂ := by
      -- Move `π(s)` to the other side of the inner product, as `π(s)⁻¹ = π(s)*`.
      simp [Φ, W, besselAverage_mul x h_cont hv_norm h_gap, besselIntegrand, wave,
        ← Unitary.star_eq_inv, star, adjoint_inner_left, ← exp_conj, neg_add_eq_sub, mul_assoc]
    simp_rw [h_point, integral_const_mul, integral_conj,
      integral_inner (integrable_besselIntegrand x h_cont hv_norm h_gap y), inner_conj_symm]
    exact congrArg _ (inner_self_eq_norm_sq_to_K (W y))
  calc _ = ∫ y : 𝔰.G₁, ∫ s : 𝔰.besselGraph, Φ (s.val.fst * y)
          ∂𝔰.besselGraphMeasure ∂besselQuotMeasure := by
        simp_rw [h_insert, integral_const_mul, ← Complex.ofReal_pow, integral_complex_ofReal,
          Complex.ofReal_mul]
    _ = ∫ g : 𝔰.G₁, Φ g := by
      have h_unfold := measurePreserving_unfold_besselGraphMeasure (𝔰 := 𝔰)
      rw [← h_unfold.map_eq] at hΦ_int ⊢
      rw [integral_map h_unfold.aemeasurable hΦ_int.aestronglyMeasurable]
      exact (integral_prod _ (hΦ_int.comp_measurable h_unfold.measurable)).symm
    _ = ∫ a : 𝔰.G₁, ⟪v, (l.formalDegree * l.dsCoeffInFrame a⁻¹) • W (x * a)⟫_ℂ := by
      rw [← integral_mul_left_eq_self _ x]
      simp only [Φ, inv_mul_cancel_left, inner_smul_right, ← h_kernel.apply_inv]
    _ = ⟪v, convolve W (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) x⟫_ℂ :=
      integral_inner (hW.integrable_smul h_kernel.integrable.comp_inv x) v
    _ = ⟪v, W x⟫_ℂ := by rw [convolve_besselAverage x h_cont hv_norm h_gap]

/-- Let `rep` be a continuous unitary representation of `H` on `ℂ^I`, `v` a vector of `ℂ^I` such
that `⟪v, rep k v⟫` is the coefficient of the parameter `u` at each `k` in `H`, and `l = 2λ` a
parameter with coefficient `c_λ = l.dsCoeffInFrame` and large gap. Let `π` be the representation of
`R = 𝖴 H` that is `rep` on `H` and the character `g ↦ exp (σ - conj σ)`, `σ = simpleRootSum g`, on
`𝖴`. Let `W = besselAverage l rep x v`. Suppose that `besselBallVolume x`, the volume of
`{‖x⁻¹ s x - 1‖ ≤ 1}` in `R`, is at most `P ≥ 0` times the modulus of the period
`∫_R c_λ(x⁻¹ s x) ⟪v, π(s)⁻¹ v⟫ ds`. Then it is at most `P` times the formal degree of `l` times
`‖W‖₂ ^ 2`, the norm being that of L²(𝖴∖G₁). -/
lemma besselBallVolume_le_of_period (h_cont : Continuous rep) (h_gap : l.HasLargeGap excess)
    {u : HCParam (1 : 𝔰.κ → ℤˣ)} {P : ℝ} (hP : 0 ≤ P)
    (hv : ∀ k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), ⟪v, (besselValueRep rep k).val v⟫_ℂ = u.dsCoeff k)
    (h_period : 𝔰.besselGraphMeasure.real
        {s : 𝔰.besselGraph | ‖(subOnePair (besselPairHom (ε := ε) x) s).fst‖ ≤ 1} ≤
      P * ‖∫ s : 𝔰.besselGraph, l.laplaceIntegrand u (besselPairHom x)
        (fun s' : 𝔰.besselGraph ↦ simpleRootSum s'.val.fst - conj (simpleRootSum s'.val.fst)) s
        ∂𝔰.besselGraphMeasure‖) :
    besselBallVolume (ε := ε) x ≤ .ofReal P *
      (.ofReal l.formalDegree *
        ∫⁻ y : 𝔰.G₁, ‖besselAverage l rep x v y‖ₑ ^ 2 ∂besselQuotMeasure) := by
  have h_sq : ‖v‖ ^ 2 = 1 := by simpa using congrArg norm (hv 1)
  have hv_norm : ‖v‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).1 h_sq
  have h_deg : 0 ≤ l.formalDegree := (formalDegree_pos h_gap).le
  -- The period is `⟪v, W x⟫`, as `conj c_u(h) = conj ⟪v, π(h) v⟫ = ⟪v, π(h)⁻¹ v⟫`.
  have h_inner : ∫ s : 𝔰.besselGraph, l.laplaceIntegrand u (besselPairHom x)
      (fun s' : 𝔰.besselGraph ↦ simpleRootSum s'.val.fst - conj (simpleRootSum s'.val.fst)) s
      ∂𝔰.besselGraphMeasure = ⟪v, besselAverage l rep x v x⟫_ℂ := by
    rw [besselAverage, ← integral_inner (integrable_besselIntegrand x h_cont hv_norm h_gap x)]
    simp [← hv, besselPairHom, laplaceIntegrand, besselIntegrand, wave, inner_smul_right,
      ← Unitary.star_eq_inv, star, adjoint_inner_right, neg_add_eq_sub, mul_assoc,
      mul_comm (cexp _), dsCoeffInFrame]
  have h_nonneg :
      0 ≤ l.formalDegree * ∫ y : 𝔰.G₁, ‖besselAverage l rep x v y‖ ^ 2 ∂besselQuotMeasure :=
    mul_nonneg h_deg (integral_nonneg fun y ↦ sq_nonneg _)
  rw [h_inner, ← formalDegree_mul_integral_norm_sq_besselAverage x h_cont hv_norm h_gap,
    Complex.norm_of_nonneg h_nonneg] at h_period
  -- The set in `h_period` is the ball of `besselBallVolume`, by the definition of `subOnePair`.
  rwa [lintegral_enorm_sq (integrable_besselAverage x h_cont hv_norm h_gap)
      (isBesselFunction_besselAverage x h_cont hv_norm h_gap).memLp_top,
    ← ENNReal.ofReal_mul h_deg, ← ENNReal.ofReal_mul hP,
    le_ofReal_iff_toReal_le (besselBallVolume_ne_top x) (mul_nonneg hP h_nonneg)]

end PoincareMap.DiscreteSeries

end
