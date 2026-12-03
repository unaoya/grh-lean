module

public import Foundations.LinearAlgebra.General.Topology

/-!
# Decay of Fourier transforms by integration by parts

The bounds apply to a compactly supported smooth amplitude multiplied by an exponential.
The order of decay comes from repeated integration by parts in the frequency direction.
-/

open MatrixAlgebra

@[expose] public section

/-!
## Decay of Fourier transforms by integration by parts

The estimate `Analysis.exists_pow_mul_norm_fourier_le` is proved by induction on the order of decay, with
one integration by parts at each step. Two lemmas prepare that step: a lower bound for the factor
by which the integration by parts multiplies the Fourier transform, and the product rule for
`g * exp (h / a)`.
-/

section NonstationaryPhase

open Complex Real SchwartzMap FourierTransform ContDiff MeasureTheory LineDeriv

/-- For a vector `b` of a real inner product space and `v = ‖b‖⁻¹ • b` (which is `0` if `b = 0`),
the number `i + 2 π i ⟪b, v⟫` has norm at least `1 + ‖b‖`: its imaginary part is `1 + 2 π ‖b‖`. -/
lemma Analysis.one_add_norm_le_norm_I_add_inner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : V) :
    1 + ‖b‖ ≤ ‖(Complex.I + 2 * π * Complex.I * inner ℝ b (‖b‖⁻¹ • b) : ℂ)‖ := by
  have h_inner : inner ℝ b (‖b‖⁻¹ • b) = ‖b‖ := by simp [inner_smul_right, field, sq]
  calc 1 + ‖b‖
    _ ≤ 1 + 2 * π * ‖b‖ := by nlinarith [norm_nonneg b, two_le_pi]
    _ = (Complex.I + 2 * π * Complex.I * inner ℝ b (‖b‖⁻¹ • b) : ℂ).im := by simp [h_inner]
    _ ≤ _ := im_le_norm _

open Analysis in
/-- The product rule for the derivative of `g * exp (h / a)` in the direction `v`. -/
lemma fderiv_mul_exp_div_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g h : E → ℂ} {x : E} (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) (a : ℂ)
    (v : E) :
    fderiv ℝ (fun y : E ↦ g y * Complex.exp (h y / a)) x v =
      fderiv ℝ g x v * Complex.exp (h x / a) +
        g x * (Complex.exp (h x / a) * (fderiv ℝ h x v / a)) := by
  simp only [div_eq_mul_inv]
  rw [(hg.hasFDerivAt.fun_mul (hh.hasFDerivAt.mul_const a⁻¹).cexp).fderiv]
  simp [add_comm, mul_comm]

/-- Let `c` and `q` be smooth functions of a parameter `s : T` and a point `x : ℂ^n`, with
`c (s, x) = 0` for `x` off the compact set `K`. For each `M` there is a `C` such that, for
`‖s‖ ≤ 1`, `‖a‖ ≤ 1`, `a ≠ 0` and every bound `D` of `‖exp (q (s, ·) / a)‖` on `K`, the Fourier
transform of `c (s, ·) * exp (q (s, ·) / a)` at any `b`, times `(‖a‖ * (1 + ‖b‖)) ^ M`, has norm at
most `C * D`. Proof: induction on `M`, for all parameter spaces `T`. One integration by parts in the
direction `v` of `b` gives a function of the same kind, with `v` and `a` as further parameters. -/
lemma Analysis.exists_pow_mul_norm_fourier_le {n T : Type} [Fintype n] [NormedAddCommGroup T]
    [NormedSpace ℝ T] [ProperSpace T] {K : Set (EuclideanSpace ℂ n)} (hK : IsCompact K) (M : ℕ)
    {c q : T × EuclideanSpace ℂ n → ℂ} (hc : ContDiff ℝ ∞ c) (hq : ContDiff ℝ ∞ q)
    (h_zero : ∀ (s : T) (x : EuclideanSpace ℂ n), x ∉ K → c (s, x) = 0) :
    ∃ C : ℝ, ∀ (b : EuclideanSpace ℂ n) (s : T) (a : ℂ) (D : ℝ), ‖s‖ ≤ 1 → ‖a‖ ≤ 1 → a ≠ 0 →
      (∀ x ∈ K, ‖Complex.exp (q (s, x) / a)‖ ≤ D) →
      (‖a‖ * (1 + ‖b‖)) ^ M *
        ‖𝓕 (fun x : EuclideanSpace ℂ n ↦ c (s, x) * Complex.exp (q (s, x) / a)) b‖ ≤ C * D := by
  induction M generalizing T with
  | zero =>
    -- Bound the integral by the supremum of the integrand times the volume of `K`.
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ p ∈ Metric.closedBall (0 : T) 1 ×ˢ K, ‖c p‖ ≤ B :=
      ((isCompact_closedBall 0 1).prod hK).exists_bound_of_continuousOn hc.continuous.continuousOn
    refine ⟨B * volume.real K, fun b s a D hs ha_le ha_ne hD ↦ ?_⟩
    have h_bound (x : EuclideanSpace ℂ n) (hx : x ∈ K) :
        ‖𝐞 (-inner ℝ x b) • (c (s, x) * (q (s, x) / a).exp)‖ ≤ B * D := by
      simpa using norm_mul_le_of_le (hB (s, x) ⟨mem_closedBall_zero_iff.2 hs, hx⟩) (hD x hx)
    rw [fourier_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      fun x hx ↦ by simp [h_zero s x hx]]
    simpa [mul_right_comm] using norm_setIntegral_le_of_norm_le_const hK.measure_lt_top h_bound
  | succ M ih =>
    -- With `F = c · exp (q / a)` one has `a • (I • F + ∂_{v} F) = c' · exp (q / a)`; the new
    -- amplitude `c'` is smooth in `x` and in the parameters `(s, v, a)`, and vanishes off `K`.
    let c' : (T × EuclideanSpace ℂ n × ℂ) × EuclideanSpace ℂ n → ℂ := fun ((s, v, a), x) ↦
      a * (I * c (s, x) + fderiv ℝ (fun y ↦ c (s, y)) x v) +
        c (s, x) * fderiv ℝ (fun y ↦ q (s, y)) x v
    have h_supp : ∀ (p : T × EuclideanSpace ℂ n × ℂ) (x : EuclideanSpace ℂ n), x ∉ K →
        c' (p, x) = 0 := fun (s, v, a) x hx ↦ by
      have h_near : (fun y ↦ c (s, y)) =ᶠ[nhds x] fun _ ↦ 0 :=
        Filter.eventuallyEq_of_mem (hK.isClosed.compl_mem_nhds hx) (h_zero s)
      simp [c', h_near.fderiv_eq, h_zero s x hx]
    obtain ⟨C, hC⟩ :=
      ih (c := c') (q := fun ((s, _), x) ↦ q (s, x)) (by fun_prop) (by fun_prop) h_supp
    refine ⟨C, fun b s a D hs ha_le ha_ne hD ↦ ?_⟩
    let v : EuclideanSpace ℂ n := ‖b‖⁻¹ • b
    let F : 𝓢(EuclideanSpace ℂ n, ℂ) := HasCompactSupport.toSchwartzMap
      (f := fun x ↦ c (s, x) * (q (s, x) / a).exp)
      (.intro hK fun x hx ↦ by simp [h_zero s x hx]) (by fun_prop)
    have h_parts (x : EuclideanSpace ℂ n) :
        c' ((s, v, a), x) * (q (s, x) / a).exp = (a • (I • F + ∂_{v} F)) x := by
      have hc_diff : Differentiable ℝ c := hc.differentiable (by simp)
      have hq_diff : Differentiable ℝ q := hq.differentiable (by simp)
      have h_leibniz : ∂_{v} F x = fderiv ℝ (fun y ↦ c (s, y)) x v * (q (s, x) / a).exp +
          c (s, x) * ((q (s, x) / a).exp * (fderiv ℝ (fun y ↦ q (s, y)) x v / a)) :=
        fderiv_mul_exp_div_apply (by fun_prop) (by fun_prop) a v
      change _ = a * (I * (c (s, x) * (q (s, x) / a).exp) + ∂_{v} F x)
      simp only [h_leibniz, c']
      field
    -- On the Fourier side the operator is multiplication by `a * (I + 2 π I ⟪b, v⟫)`.
    have h_fourier :
        𝓕 (a • (I • F + ∂_{v} F)) b = a * (I + 2 * π * I * inner ℝ b v) * 𝓕 F b := by
      simp (disch := fun_prop) [fourier_lineDerivOp_eq, add_mul, mul_add, mul_assoc]
    have h_factor : 1 + ‖b‖ ≤ ‖(I + 2 * π * I * inner ℝ b v : ℂ)‖ :=
      one_add_norm_le_norm_I_add_inner b
    -- So one factor `‖a‖ * (1 + ‖b‖)` is absorbed, and the induction hypothesis applies to `c'`.
    calc (‖a‖ * (1 + ‖b‖)) ^ (M + 1) * ‖𝓕 F b‖
      _ ≤ (‖a‖ * (1 + ‖b‖)) ^ M * ‖𝓕 (a • (I • F + ∂_{v} F)) b‖ := by
        grw [h_fourier, norm_mul, norm_mul, ← h_factor, pow_succ, mul_assoc]
      _ ≤ C * D := by
        have h_param : ‖(s, v, a)‖ ≤ 1 := by
          simp [Prod.norm_def, hs, ha_le, v, norm_smul, inv_mul_le_one]
        rw [fourier_coe, ← funext h_parts]
        exact hC b (s, v, a) a D h_param ha_le ha_ne hD

end NonstationaryPhase
