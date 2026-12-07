module

public import Foundations.Analysis.General.Analysis.LogFloorExp
public import Foundations.Analysis.General.Analysis.LaplaceWindows
public import NumberTheory.DirichletL.LegendrePrimeSum

/-!
# A one-sided window for the prime remainder

Combine the Laplace window estimate with the bounds on the remainder at the floor of an
exponential to obtain a cutoff among the natural numbers.
-/

@[expose] public section

open ClassField CyclotomicTower Filter MeasureTheory Metric Real
open scoped Topology

/-- `R_q(x₁) - c R₁(x₁) ≤ exp (-t) (3 + 12c)` for some integer `x₁` with
`log x₁ ∈ [t - 1, t²]`, whenever `t` is large and `c ∈ [0, exp t]`. -/
lemma LegendrePrimeSum.eventually_exists_log_mem_Icc_remainder_sub_mul_le
    {d q : ℕ} [Fact d.Prime] [NeZero q] (hd : d ≠ 2) (h_cop : q.Coprime d) :
    ∀ᶠ t : ℝ in atTop, ∀ c ∈ Set.Icc 0 (exp t), ∃ x₁ : ℕ, log x₁ ∈ Set.Icc (t - 1) (t ^ 2) ∧
      LegendrePrimeSum.primeRemainder d q x₁ - c * LegendrePrimeSum.primeRemainder d 1 x₁ ≤ exp (-t) * (3 + 12 * c) := by
  -- Choose a common radius using the analyticity of each numerator.
  let F₀ := LegendrePrimeSum.primeRemainderLaplaceNumerator d q
  let F₁ := LegendrePrimeSum.primeRemainderLaplaceNumerator d 1
  obtain ⟨η₀, hη₀, hF₀⟩ := LegendrePrimeSum.exists_analyticOnNhd_laplaceNumerator_closedBall_four d q
  obtain ⟨η₁, hη₁, hF₁⟩ := LegendrePrimeSum.exists_analyticOnNhd_laplaceNumerator_closedBall_four d 1
  let η := min η₀ η₁
  have hη : 0 < η := lt_min hη₀ hη₁
  have hF₀' : AnalyticOnNhd ℂ F₀ (closedBall (4 : ℂ) (3 + η)) :=
    hF₀.mono (closedBall_subset_closedBall (add_le_add (le_refl (3 : ℝ)) (min_le_left η₀ η₁)))
  have hF₁' : AnalyticOnNhd ℂ F₁ (closedBall (4 : ℂ) (3 + η)) :=
    hF₁.mono (closedBall_subset_closedBall (add_le_add (le_refl (3 : ℝ)) (min_le_right η₀ η₁)))
  -- Apply the real window lemma to the two transforms.
  let C₀ := |(LegendrePrimeSum.logDerivMean d q 1).re| + 5
  let C₁ := |(LegendrePrimeSum.logDerivMean d 1 1).re| + 5
  have h_meas (a : ℕ) [NeZero a] : Measurable (fun u : ℝ ↦ LegendrePrimeSum.primeRemainder d a (exp u)) := by
    fun_prop [LegendrePrimeSum.primeRemainder, LegendrePrimeSum.lambdaKSum]
  have h_transform {a : ℕ} [NeZero a] (ha : a.Coprime d) :
      dslope (LegendrePrimeSum.primeRemainderLaplaceNumerator d a) 1 =ᶠ[𝓝 (4 : ℂ)] fun s ↦
        ∫ v : ℝ in Set.Ioi 0, LegendrePrimeSum.primeRemainder d a (exp v) * Complex.exp ((1 - s) * v) := by
    have h_half : {s : ℂ | 2 < s.re} ∈ 𝓝 (4 : ℂ) :=
      (Complex.isOpen_re_gt 2).mem_nhds (by norm_num)
    filter_upwards [h_half] with s hs using (LegendrePrimeSum.integral_remainder_eq_dslope hd ha hs).symm
  have h_window := eventually_exists_window_laplace_sub_mul_le (F₁ := F₀) (F₂ := F₁)
    (C := max C₀ C₁) hη (h_meas q) (h_meas 1)
    (fun v hv ↦ (LegendrePrimeSum.abs_remainder_exp_le d q hv).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) (exp_nonneg _)))
    (fun v hv ↦ (LegendrePrimeSum.abs_remainder_exp_le d 1 hv).trans
      (mul_le_mul_of_nonneg_right (le_max_right C₀ C₁) (exp_nonneg _)))
    (fun s hs ↦ (hF₀' s hs).differentiableAt) (fun s hs ↦ (hF₁' s hs).differentiableAt)
    (h_transform h_cop) (h_transform (Nat.coprime_one_left d))
  filter_upwards [h_window, eventually_ge_atTop (2 : ℝ)] with t h_window ht c hc
  obtain ⟨u, hu, h_window⟩ := h_window c hc
  have hc₀ : 0 ≤ c := hc.1
  have hu₀ : 0 ≤ u := by linarith [hu.1]
  have h_decay : exp (-u) ≤ exp (-t) := exp_le_exp.2 (neg_le_neg hu.1)
  let x₁ := ⌊exp u⌋₊
  have h_logx₁ := log_floor_exp_mem_Icc hu₀
  -- Use the lower floor bound for the first remainder and the upper bound for the second.
  have hu_exp : 2 ≤ exp u := by linarith [add_one_le_exp u, hu.1]
  have h_floor_lt : exp u < (x₁ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h_exp_gap : exp u - (x₁ : ℝ) ≤ 1 := by linarith
  have hx₁_half : exp u / 2 ≤ (x₁ : ℝ) := by linarith
  have hx₁_pos : (0 : ℝ) < x₁ := (half_pos (exp_pos u)).trans_le hx₁_half
  have h_floor_q : -(exp u - x₁) / (q.totient * (x₁ : ℝ)) ≤
      LegendrePrimeSum.primeRemainder d q (exp u) - LegendrePrimeSum.primeRemainder d q x₁ :=
    (LegendrePrimeSum.remainder_sub_remainder_floor_le
      (d := d) (q := q) (one_le_two.trans hu_exp)).1
  have h_floor_one := (LegendrePrimeSum.remainder_sub_remainder_floor_le
    (d := d) (q := 1) (one_le_two.trans hu_exp)).2
  have h_totient : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have h_reverse : LegendrePrimeSum.primeRemainder d q x₁ - LegendrePrimeSum.primeRemainder d q (exp u) ≤ 1 / x₁ := by
    calc LegendrePrimeSum.primeRemainder d q x₁ - LegendrePrimeSum.primeRemainder d q (exp u)
        ≤ (exp u - x₁) / (q.totient * (x₁ : ℝ)) := by
          rw [neg_div] at h_floor_q
          linarith only [h_floor_q]
      _ ≤ 1 / (1 * (x₁ : ℝ)) := by gcongr
      _ = _ := by rw [one_mul]
  have h_forward : LegendrePrimeSum.primeRemainder d 1 (exp u) - LegendrePrimeSum.primeRemainder d 1 x₁ ≤ 12 * exp (-u) := by
    calc LegendrePrimeSum.primeRemainder d 1 (exp u) - LegendrePrimeSum.primeRemainder d 1 x₁
        ≤ 12 * (exp u - x₁) / exp u := h_floor_one
      _ ≤ 12 * 1 / exp u := by gcongr
      _ = _ := by rw [mul_one, exp_neg, div_eq_mul_inv]
  have h_inv : (1 : ℝ) / x₁ ≤ 2 * exp (-t) := by
    calc (1 : ℝ) / x₁ ≤ 1 / (exp u / 2) := by gcongr
      _ = 2 * exp (-u) := by
        rw [exp_neg]
        field [exp_ne_zero]
      _ ≤ 2 * exp (-t) := mul_le_mul_of_nonneg_left h_decay (by norm_num)
  have h_at_x₁ : LegendrePrimeSum.primeRemainder d q x₁ - c * LegendrePrimeSum.primeRemainder d 1 x₁ ≤ exp (-t) * (3 + 12 * c) := by
    have h_one := mul_le_mul_of_nonneg_left h_forward hc₀
    have h_exp := mul_le_mul_of_nonneg_left h_decay (by positivity : 0 ≤ 12 * c)
    nlinarith only [h_reverse, h_window, h_inv, h_one, h_exp]
  exact ⟨x₁, ⟨by linarith [h_logx₁.1, hu.1], h_logx₁.2.trans hu.2⟩, h_at_x₁⟩
