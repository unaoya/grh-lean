module

public import MainProof.Data.PrimeSums
public import MainProof.Data.Existence
public import MainProof.MainInequality.MainInequality
public import MainProof.Endgame.Criterion
public import NumberTheory.ClassField.Analytic.PrimeNumberTheorem.Tauberian
public import NumberTheory.ClassField.NumberTheory.Zeros.PrimeError
public import Statements

/-!
# The one-sided bound, and the theorem in half-plane form

The Laplace window estimate selects a cutoff `x₁` for the main inequality, which gives
`R_{q₀}(y) ≤ y ^ (-1/2 + ε)` for large `y`. The one-sided criterion gives the nonvanishing
of Dirichlet `L`-functions in `re s > 1/2` away from the principal pole.

Notions from other files:
* `Parameters`: a multiple `q₀ = P.q₀` of `1680` and a prime `d = P.d ≡ q₀ / 2 - 1` modulo `q₀`.
* `primeRemainder d q x`: the remainder `R_q(x) = ∑_{n ≤ x} λ(n) (1/n - 1/x) - log x / φ(q) - c_q`.
  Here `λ(n) = Λ(n) (1 - chiK d n)` for `n ≡ 1` modulo `q` and `0` otherwise, with `chiK d` the
  Legendre symbol modulo `d`, and `c_q = re (logDerivMean d q 1)`.
* `AdmissibleData P`: admissible data, among them the scales `x`, `x₁`, `b`, `a = x b`, the number of lifts
  `m` and two finite sets of places of a number field, `Φ_a = D.aPlaces` and `Φ_b = D.bPlaces`.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil CyclotomicTower GoodTwists

@[expose] public section

open GoodTwists.Selmer Selmer Selmer

open ThetaLift.Rows

open DirichletCharacter Filter Finset Metric Real ZMod
open scoped Topology

section

/-! ### Auxiliary facts on floors and congruences -/

/-- For `y ≥ 2` and `-1 ≤ t ≤ 0` we have `⌊y⌋ ^ t ≤ 2 y ^ t`, since `y / 2 ≤ ⌊y⌋`. -/
private lemma ClassField.natFloor_rpow_le_two_mul_rpow {y t : ℝ} (hy : 2 ≤ y) (ht_ge : -1 ≤ t) (ht_le : t ≤ 0) :
    (⌊y⌋₊ : ℝ) ^ t ≤ 2 * y ^ t := by
  have hy_pos : 0 < y := two_pos.trans_le hy
  have h_half : y / 2 ≤ ⌊y⌋₊ := by linarith [Nat.lt_floor_add_one y]
  calc (⌊y⌋₊ : ℝ) ^ t ≤ (y / 2) ^ t := rpow_le_rpow_of_nonpos (half_pos hy_pos) h_half ht_le
    _ = y ^ t / 2 ^ t := div_rpow hy_pos.le zero_le_two t
    _ ≤ y ^ t / 2 ^ (-1 : ℝ) := by
        gcongr
        exact one_le_two
    _ = 2 * y ^ t := by
        rw [rpow_neg_one]
        field

/-- If `q₀ > 0` is even and `d ≡ q₀ / 2 - 1` modulo `q₀`, then `q₀` divides `2 (d + 1)` but not
`d + 1`. This is the form of the congruence in `Parameters`. -/
private lemma ClassField.dvd_two_mul_succ_and_not_dvd_succ {q₀ d : ℕ} (hq₀_pos : 0 < q₀) (hq₀_even : 2 ∣ q₀)
    (hd : d ≡ q₀ / 2 - 1 [MOD q₀]) : q₀ ∣ 2 * (d + 1) ∧ ¬q₀ ∣ d + 1 := by
  obtain ⟨q, rfl⟩ := hq₀_even
  have h_half : 2 * q / 2 - 1 + 1 = q := by omega
  have hd_succ : ((d + 1 : ℕ) : ZMod (2 * q)) = q := by
    rw [natCast_eq_natCast_iff]
    simpa only [h_half] using hd.add_right 1
  constructor
  · rw [← natCast_eq_zero_iff, Nat.cast_mul, hd_succ, ← Nat.cast_mul, natCast_self]
  · rw [← natCast_eq_zero_iff, hd_succ, natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

/-- `d ≡ q₀ / 2 - 1 [MOD q₀]` iff `q₀ ∣ 2 * (d + 1) ∧ ¬ q₀ ∣ d + 1` for positive even `q₀`. -/
private lemma ClassField.modEq_half_sub_one_iff_dvd_two_mul_succ_and_not_dvd_succ {q₀ d : ℕ}
    (hq₀ : 0 < q₀) (hq₀_even : 2 ∣ q₀) :
    (d ≡ q₀ / 2 - 1 [MOD q₀]) ↔ q₀ ∣ 2 * (d + 1) ∧ ¬q₀ ∣ d + 1 := by
  refine ⟨dvd_two_mul_succ_and_not_dvd_succ hq₀ hq₀_even, fun ⟨hdiv, hnot⟩ ↦ ?_⟩
  -- The nonzero remainder of `d + 1` has double divisible by `q₀`, so its double is `q₀`.
  let r := (d + 1) % q₀
  have hr_lt : r < q₀ := Nat.mod_lt _ hq₀
  have hr_ne : r ≠ 0 := fun h ↦ hnot (Nat.dvd_of_mod_eq_zero h)
  have hr_dvd : q₀ ∣ 2 * r := Nat.dvd_of_mod_eq_zero <| by
    simpa only [r, Nat.mul_mod_mod] using Nat.mod_eq_zero_of_dvd hdiv
  have hr_lower : q₀ ≤ 2 * r := Nat.le_of_dvd (by omega) hr_dvd
  have hr_quotient_lt : (2 * r) / q₀ < 2 := (Nat.div_lt_iff_lt_mul hq₀).2 (by omega)
  have hr_quotient_ge : 1 ≤ (2 * r) / q₀ := (Nat.one_le_div_iff hq₀).2 hr_lower
  have hr_quotient : (2 * r) / q₀ = 1 := by omega
  have hr_eq : 2 * r = q₀ := by simpa only [hr_quotient, one_mul] using (Nat.div_mul_cancel hr_dvd).symm
  have hr_half : r = q₀ / 2 := by omega
  have h_half_lt : q₀ / 2 < q₀ := by omega
  have hshift : d + 1 ≡ q₀ / 2 [MOD q₀] :=
    hr_half.trans (Nat.mod_eq_of_lt h_half_lt).symm
  have h_half_shift : q₀ / 2 - 1 + 1 = q₀ / 2 := by omega
  exact Nat.ModEq.add_right_cancel' 1 (by simpa only [h_half_shift] using hshift)

/-! ### One-sided estimates for the prime remainder -/

/-- Let `q₀ = P.q₀` and `d = P.d` be the modulus and the prime of the parameters `P`. Let
`R_q(y) = primeRemainder d q y = ∑_{n ≤ y} λ(n) (1/n - 1/y) - log y / φ(q) - c_q`. Admissible data
`D` for `P` include scales `x = D.x`, `x₁ = D.x₁` and `b` (`D.logB = log b`) with
`(log b) ^ 100 ≤ x`, `x ^ 10⁶ ≤ x₁`, `x₁ ^ 10⁶ ≤ b` and `log log b ≥ 10¹² P.constantBound`, and an
integer `m = D.m` in `[√x, 2 √x]`. For `c = #Φ_a / #Φ_b` we have
`R_{q₀}(x) ≤ φ(q₀) c (log b)^5 / m + (R_{q₀}(x₁) - c R₁(x₁))`. -/
private lemma AdmissibleData.primeRemainder_le {P : Parameters} (D : AdmissibleData P) :
    primeRemainder P.d P.q₀ D.x ≤ P.q₀.totient * ((#D.aPlaces : ℝ) / #D.bPlaces) * D.logB ^ 5 / D.m +
      (primeRemainder P.d P.q₀ D.x₁ - #D.aPlaces / #D.bPlaces * primeRemainder P.d 1 D.x₁) := by
  -- Write `R_{q₀}(x)` through the total remainder, divide the main inequality by `m a #Φ_b`, and
  -- use `f = φ(q₀) #Φ_a`, where `Φ_a = D.aPlaces` and `Φ_b = D.bPlaces`.
  have hm : (0 : ℝ) < D.m := AdmissibleData.HasLogBound.pos D
  have ha : (0 : ℝ) < D.a := AdmissibleData.HasLogBound.pos D
  have h_logB_pos : 0 < D.logB := AdmissibleData.HasLogBound.pos D
  have h_aPlaces_card : #D.aPlaces = towerDeg D.towerExp :=
    Parameters.card_placeClass_eq_one_eq_towerDeg (P := P) (P.q₀.dvd_mul_right (towerDeg D.towerExp))
  have h_aPlaces_pos : (0 : ℝ) < #D.aPlaces := by
    rw [h_aPlaces_card]
    exact AdmissibleData.HasLogBound.pos D
  -- The lower bound on the number of b-places ensures the denominator #Φ_b is positive.
  have h_card : (#D.aPlaces : ℝ) ≤ #D.bPlaces * D.logB := by
    rw [h_aPlaces_card]
    exact D.towerDeg_le_card_bPlaces_mul
  have h_bPlaces_pos : (0 : ℝ) < #D.bPlaces :=
    (mul_pos_iff_of_pos_right h_logB_pos).1 (h_aPlaces_pos.trans_le h_card)
  have h_main : D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 / D.m :=
    (le_div_iff₀' hm).2 (AdmissibleData.star_inequality D)
  have h_remainder : D.totalRemainder =
      D.a * (#D.bPlaces * (primeRemainder P.d P.q₀ D.x - primeRemainder P.d P.q₀ D.x₁) +
        #D.aPlaces * primeRemainder P.d 1 D.x₁) := by
    simpa only [AdmissibleData.totalRemainder, AdmissibleData.mainPrimeSum, AdmissibleData.aPlaces] using
      ThetaFunction.sum_classOne_weightedPrimeSum_sub_logMean_eq P D.towerExp D.a D.bPlaces D.weight
        (x := D.x) (x₁ := D.x₁) ⟨exp_pos _, D.le_of_hasLogBound⟩
        ⟨exp_pos _, D.le_of_hasLogBound⟩ D.placeClass_of_mem_bPlaces D.cast_weight
  calc primeRemainder P.d P.q₀ D.x
      = D.totalRemainder / (D.a * #D.bPlaces) +
          (primeRemainder P.d P.q₀ D.x₁ - #D.aPlaces / #D.bPlaces * primeRemainder P.d 1 D.x₁) := by
        rw [h_remainder]
        field
    _ ≤ D.f * D.a * D.logB ^ 5 / D.m / (D.a * #D.bPlaces) +
          (primeRemainder P.d P.q₀ D.x₁ - #D.aPlaces / #D.bPlaces * primeRemainder P.d 1 D.x₁) := by
        gcongr
    _ = P.q₀.totient * ((#D.aPlaces : ℝ) / #D.bPlaces) * D.logB ^ 5 / D.m +
          (primeRemainder P.d P.q₀ D.x₁ - #D.aPlaces / #D.bPlaces * primeRemainder P.d 1 D.x₁) := by
        rw [D.f_eq_card_aPlaces_mul, Nat.cast_mul]
        field

/-- `R_q(x₁) - c R₁(x₁) ≤ exp (-t) (3 + 12c)` for some integer `x₁` with
`log x₁ ∈ [t - 1, t²]`, whenever `t` is large and `c ∈ [0, exp t]`. -/
private lemma ClassField.eventually_exists_window_primeRemainder_sub_mul_le
    {d q : ℕ} [Fact d.Prime] [NeZero q] (hd : d ≠ 2) (h_cop : q.Coprime d) :
    ∀ᶠ t : ℝ in atTop, ∀ c ∈ Set.Icc 0 (exp t), ∃ x₁ : ℕ, log x₁ ∈ Set.Icc (t - 1) (t ^ 2) ∧
      primeRemainder d q x₁ - c * primeRemainder d 1 x₁ ≤ exp (-t) * (3 + 12 * c) := by
  -- Choose a common radius using the analyticity of each numerator.
  let F₀ := primeRemainderLaplaceNumerator d q
  let F₁ := primeRemainderLaplaceNumerator d 1
  obtain ⟨η₀, hη₀, hF₀⟩ := exists_analyticOnNhd_primeRemainderLaplaceNumerator_closedBall_four d q
  obtain ⟨η₁, hη₁, hF₁⟩ := exists_analyticOnNhd_primeRemainderLaplaceNumerator_closedBall_four d 1
  let η := min η₀ η₁
  have hη : 0 < η := lt_min hη₀ hη₁
  have hF₀' : AnalyticOnNhd ℂ F₀ (closedBall (4 : ℂ) (3 + η)) :=
    hF₀.mono (closedBall_subset_closedBall (add_le_add (le_refl (3 : ℝ)) (min_le_left η₀ η₁)))
  have hF₁' : AnalyticOnNhd ℂ F₁ (closedBall (4 : ℂ) (3 + η)) :=
    hF₁.mono (closedBall_subset_closedBall (add_le_add (le_refl (3 : ℝ)) (min_le_right η₀ η₁)))
  -- Apply the real window lemma to the two transforms.
  let C₀ := |(logDerivMean d q 1).re| + 5
  let C₁ := |(logDerivMean d 1 1).re| + 5
  have h_meas (a : ℕ) [NeZero a] : Measurable (fun u : ℝ ↦ primeRemainder d a (exp u)) := by
    fun_prop [primeRemainder, lambdaKSum]
  have h_transform {a : ℕ} [NeZero a] (ha : a.Coprime d) :
      dslope (primeRemainderLaplaceNumerator d a) 1 =ᶠ[𝓝 (4 : ℂ)] fun s ↦
        ∫ v : ℝ in Set.Ioi 0, primeRemainder d a (exp v) * Complex.exp ((1 - s) * v) := by
    have h_half : {s : ℂ | 2 < s.re} ∈ 𝓝 (4 : ℂ) :=
      (Complex.isOpen_re_gt 2).mem_nhds (by norm_num)
    filter_upwards [h_half] with s hs using (integral_primeRemainder_eq_dslope hd ha hs).symm
  have h_window := eventually_exists_window_laplace_sub_mul_le (F₁ := F₀) (F₂ := F₁)
    (C := max C₀ C₁) hη (h_meas q) (h_meas 1)
    (fun v hv ↦ (abs_primeRemainder_exp_le d q hv).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) (exp_nonneg _)))
    (fun v hv ↦ (abs_primeRemainder_exp_le d 1 hv).trans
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
      primeRemainder d q (exp u) - primeRemainder d q x₁ :=
    (ClassField.primeRemainder_sub_primeRemainder_floor_le
      (d := d) (q := q) (one_le_two.trans hu_exp)).1
  have h_floor_one := (ClassField.primeRemainder_sub_primeRemainder_floor_le
    (d := d) (q := 1) (one_le_two.trans hu_exp)).2
  have h_totient : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have h_reverse : primeRemainder d q x₁ - primeRemainder d q (exp u) ≤ 1 / x₁ := by
    calc primeRemainder d q x₁ - primeRemainder d q (exp u)
        ≤ (exp u - x₁) / (q.totient * (x₁ : ℝ)) := by
          rw [neg_div] at h_floor_q
          linarith only [h_floor_q]
      _ ≤ 1 / (1 * (x₁ : ℝ)) := by gcongr
      _ = _ := by rw [one_mul]
  have h_forward : primeRemainder d 1 (exp u) - primeRemainder d 1 x₁ ≤ 12 * exp (-u) := by
    calc primeRemainder d 1 (exp u) - primeRemainder d 1 x₁
        ≤ 12 * (exp u - x₁) / exp u := h_floor_one
      _ ≤ 12 * 1 / exp u := by gcongr
      _ = _ := by rw [mul_one, exp_neg, div_eq_mul_inv]
  have h_inv : (1 : ℝ) / x₁ ≤ 2 * exp (-t) := by
    calc (1 : ℝ) / x₁ ≤ 1 / (exp u / 2) := by gcongr
      _ = 2 * exp (-u) := by
        rw [exp_neg]
        field [exp_ne_zero]
      _ ≤ 2 * exp (-t) := mul_le_mul_of_nonneg_left h_decay (by norm_num)
  have h_at_x₁ : primeRemainder d q x₁ - c * primeRemainder d 1 x₁ ≤ exp (-t) * (3 + 12 * c) := by
    have h_one := mul_le_mul_of_nonneg_left h_forward hc₀
    have h_exp := mul_le_mul_of_nonneg_left h_decay (by positivity : 0 ≤ 12 * c)
    nlinarith only [h_reverse, h_window, h_inv, h_one, h_exp]
  exact ⟨x₁, ⟨by linarith [h_logx₁.1, hu.1], h_logx₁.2.trans hu.2⟩, h_at_x₁⟩

/-- For `0 < δ < 1/100` and all large integers `x`, the remainder satisfies
`R_{q₀}(x) ≤ (32 φ(q₀) + 1) x^(-1/2 + 6δ)`. -/
private lemma ClassField.eventually_primeRemainder_natCast_le (P : Parameters) {δ : ℝ} (hδ : 0 < δ)
    (hδ_lt : δ < 1 / 100) :
    ∀ᶠ x : ℕ in atTop,
      primeRemainder P.d P.q₀ x ≤ (32 * P.q₀.totient + 1) * (x : ℝ) ^ (-1 / 2 + 6 * δ) := by
  let C : ℝ := 32 * P.q₀.totient + 1
  let τ : ℝ := -1 / 2 + 6 * δ
  let T (x : ℕ) : ℝ := 1e6 * log x + 1
  have hd_ne : P.d ≠ 2 := by linarith [P.sixty_four_lt_d]
  have h_cop : P.q₀.Coprime P.d := (P.coprime_q₁_d 0).coprime_mul_right
  have h_log : Tendsto (fun x : ℕ ↦ log (x : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hT : Tendsto T atTop atTop := tendsto_atTop.2 fun a ↦
    ((h_log.const_mul_atTop (by norm_num : (0 : ℝ) < 1e6)).eventually_ge_atTop a).mono
      fun x hx ↦ by dsimp only [T]; linarith
  have hT_sq : ∀ᶠ x : ℕ in atTop, T x ^ 2 ≤ (x : ℝ) ^ (δ / 6) := by
    have h_log_le := (isLittleO_log_rpow_atTop (by positivity : 0 < δ / 12)).const_mul_left
      (1000001 : ℝ)
    have h_log_nat := tendsto_natCast_atTop_atTop.eventually h_log_le.eventuallyLE
    filter_upwards [h_log_nat, h_log.eventually_ge_atTop 1, eventually_ge_atTop 1] with x h₁ h₂ hx
    have hx_pos : (0 : ℝ) < x := Nat.cast_pos.2 (zero_lt_one.trans_le hx)
    have h₃ : T x ≤ (x : ℝ) ^ (δ / 12) := by
      dsimp only [T]
      have h₄ : (1000001 : ℝ) * log x ≤ (x : ℝ) ^ (δ / 12) :=
        le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hx_pos.le _)] using h₁)
      linarith
    calc T x ^ 2 ≤ ((x : ℝ) ^ (δ / 12)) ^ 2 := by
          gcongr
      _ = (x : ℝ) ^ (δ / 6) := by rw [← rpow_mul_natCast hx_pos.le]; congr 1; ring
  -- (i) Take the cutoff where both inputs and the scale estimates hold.
  have h_data_ready := AdmissibleData.eventually_exists_data_with_common_place_ratio P hδ hδ_lt
  have h_window_ready := hT.eventually (ClassField.eventually_exists_window_primeRemainder_sub_mul_le hd_ne h_cop)
  have h_sqrt : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have h_sqrt_ready := h_sqrt.eventually_ge_atTop 15
  filter_upwards [h_data_ready, h_window_ready, hT_sq, h_log.eventually_ge_atTop 1, h_sqrt_ready,
    eventually_ge_atTop 1] with x h_data h_window h_square h_logx hx_large hx
  have hx_one : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx_pos : (0 : ℝ) < x := one_pos.trans_le hx_one
  -- (ii) The coefficient c is supplied before choosing x₁.
  obtain ⟨c, hc, h_data⟩ := h_data
  have hc₀ : 0 ≤ c := hc.1.le
  -- (iii) Choose the integer cutoff x₁ in the logarithmic window.
  let t := T x
  have hc_exp : c ≤ exp t :=
    calc c ≤ (x : ℝ) ^ δ := hc.2
      _ = exp (log x * δ) := rpow_def_of_pos hx_pos _
      _ ≤ exp t := by
        apply exp_le_exp.2
        dsimp only [t, T]
        nlinarith [mul_le_mul_of_nonneg_right ((by linarith : δ ≤ 1e6)) ((by linarith : 0 ≤ log x))]
  obtain ⟨x₁, hx₁, h_at_x₁⟩ := h_window c ⟨hc₀, hc_exp⟩
  have hlo : 1e6 * log x ≤ log x₁ := by
    have h_lower : t - 1 ≤ log x₁ := hx₁.1
    dsimp only [t, T] at h_lower
    linarith
  have hhi : log x₁ ≤ (x : ℝ) ^ (δ / 6) := hx₁.2.trans h_square
  obtain ⟨D, hDx, hDx₁, hB, hm, h_ratio⟩ := h_data x₁ hlo hhi
  have hDx' : D.x = x := by rw [AdmissibleData.x, D.exp_logX, hDx]
  have hDx₁' : D.x₁ = x₁ := by rw [AdmissibleData.x₁, D.exp_logX₁, hDx₁]
  -- (iv) At the integer point, R_q₀(x) ≤ (32 φ(q₀) + 1) x^(-1/2 + 6δ).
  have h_tail : exp (-t) * (3 + 12 * c) ≤ (x : ℝ) ^ τ := by
    have h_exp : exp (-t) ≤ (x : ℝ) ^ (-1 : ℝ) := by
      rw [rpow_def_of_pos hx_pos]
      apply exp_le_exp.2
      dsimp only [t, T]
      linarith
    have h_coeff : 3 + 12 * c ≤ 15 * (x : ℝ) ^ δ := by
      linarith [hc.2, one_le_rpow hx_one hδ.le]
    calc exp (-t) * (3 + 12 * c)
        ≤ (x : ℝ) ^ (-1 : ℝ) * (15 * (x : ℝ) ^ δ) := by gcongr
      _ ≤ (x : ℝ) ^ (-1 : ℝ) * ((x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ δ) := by
        gcongr
      _ = (x : ℝ) ^ (-1 / 2 + δ) := by
        rw [← rpow_add hx_pos, ← rpow_add hx_pos]
        congr 1
        ring
      _ ≤ (x : ℝ) ^ τ := rpow_le_rpow_of_exponent_le hx_one (by dsimp only [τ]; linarith)
  have h_bound := D.primeRemainder_le
  rw [h_ratio, hDx', hDx₁'] at h_bound
  have hB_pos : 0 < D.logB := AdmissibleData.HasLogBound.pos D
  have h_power : (x : ℝ) ^ δ * (2 * (x : ℝ) ^ δ) ^ 5 / √(x : ℝ) =
      32 * (x : ℝ) ^ τ := by
    rw [sqrt_eq_rpow, mul_pow]
    calc (x : ℝ) ^ δ * (2 ^ 5 * ((x : ℝ) ^ δ) ^ 5) / (x : ℝ) ^ (1 / 2 : ℝ)
        = (2 : ℝ) ^ 5 * (((x : ℝ) ^ δ) ^ 6 / (x : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [pow_succ' ((x : ℝ) ^ δ) 5]
          ring
      _ = _ := by
        rw [← rpow_mul_natCast hx_pos.le, ← rpow_sub hx_pos]
        have h_exp : δ * (6 : ℕ) - 1 / 2 = τ := by dsimp only [τ]; norm_num; ring
        rw [h_exp]
        norm_num
  calc primeRemainder P.d P.q₀ x
      ≤ (P.q₀.totient : ℝ) * c * D.logB ^ 5 / D.m +
          (primeRemainder P.d P.q₀ x₁ - c * primeRemainder P.d 1 x₁) := h_bound
    _ ≤ P.q₀.totient * (x : ℝ) ^ δ * (2 * (x : ℝ) ^ δ) ^ 5 / √(x : ℝ) + (x : ℝ) ^ τ := by
      grw [h_at_x₁.trans h_tail, hc.2, hB, ← hm]
    _ = P.q₀.totient * ((x : ℝ) ^ δ * (2 * (x : ℝ) ^ δ) ^ 5 / √(x : ℝ)) +
        (x : ℝ) ^ τ := by ring
    _ = C * (x : ℝ) ^ τ := by rw [h_power]; dsimp only [C]; ring

/-- **One-sided bound.** Let `q₀ > 0` be a multiple of `1680`, let `d ≡ q₀ / 2 - 1` modulo `q₀` be
a prime, and let `ε > 0`. Then `R = primeRemainder d q₀` satisfies `R(y) ≤ y ^ (-1/2 + ε)` for all
large real `y`. -/
private theorem ClassField.eventually_primeRemainder_le_rpow {q₀ : ℕ} [NeZero q₀] (hq₀ : 1680 ∣ q₀) {d : ℕ}
    [hd_prime : Fact d.Prime] (hd : d ≡ q₀ / 2 - 1 [MOD q₀]) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, primeRemainder d q₀ y ≤ y ^ (-1 / 2 + ε) := by
  let P : Parameters :=
    { q₀ := q₀
      d := d
      dvd_q₀ := hq₀
      d_prime := hd_prime.out
      q₀_dvd_and_not_dvd :=
        (ClassField.modEq_half_sub_one_iff_dvd_two_mul_succ_and_not_dvd_succ (NeZero.pos q₀) (by omega)).1 hd }
  -- It suffices to prove the bound with `7 δ` in place of `ε`, for `0 < δ < 1/100`.
  obtain ⟨δ, hδ, hδ_lt, hδε⟩ : ∃ δ > (0 : ℝ), δ < 1 / 100 ∧ 7 * δ ≤ ε := by
    refine ⟨min (1 / 200) (ε / 7), by positivity, ?_, ?_⟩
    · linarith [min_le_left (1 / 200) (ε / 7)]
    · linarith [min_le_right (1 / 200) (ε / 7)]
  let C : ℝ := 32 * q₀.totient + 1
  let τ : ℝ := -1 / 2 + 6 * δ
  have hτ_ge : -1 ≤ τ := by dsimp [τ]; linarith
  have hτ_le : τ ≤ 0 := by dsimp [τ]; linarith
  have h_large : ∀ᶠ y : ℝ in atTop, 2 * C + 12 ≤ y ^ δ :=
    (tendsto_rpow_atTop hδ).eventually_ge_atTop (2 * C + 12)
  -- (i) Apply the integer estimate at x = ⌊y⌋.
  filter_upwards [tendsto_nat_floor_atTop.eventually (ClassField.eventually_primeRemainder_natCast_le P hδ hδ_lt),
    h_large, eventually_ge_atTop 2] with y h_int hy_large hy
  let x := ⌊y⌋₊
  have hy_one : 1 ≤ y := one_le_two.trans hy
  have hy_pos : 0 < y := one_pos.trans_le hy_one
  have h_integer : primeRemainder d q₀ x ≤ C * (x : ℝ) ^ τ := h_int
  -- (v) Transfer the integer estimate back to y.
  have h_gap : 12 * (y - (x : ℝ)) / y ≤ 12 / y := by
    have h_floor_lt : y < (x : ℝ) + 1 := Nat.lt_floor_add_one y
    have h_floor : y - (x : ℝ) ≤ 1 := by linarith
    simpa only [mul_one] using div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h_floor (by norm_num : (0 : ℝ) ≤ 12)) hy_pos.le
  calc primeRemainder d q₀ y
      ≤ primeRemainder d q₀ x + 12 / y :=
        sub_le_iff_le_add'.1 ((ClassField.primeRemainder_sub_primeRemainder_floor_le hy_one).2.trans h_gap)
    _ ≤ C * (x : ℝ) ^ τ + 12 * y ^ (-1 : ℝ) := by
      rw [rpow_neg_one, ← div_eq_mul_inv]
      exact add_le_add h_integer le_rfl
    _ ≤ C * (2 * y ^ τ) + 12 * y ^ τ := by
      gcongr
      exact ClassField.natFloor_rpow_le_two_mul_rpow hy hτ_ge hτ_le
    _ = (2 * C + 12) * y ^ τ := by ring
    -- (vi) Absorb the constant into the spare exponent δ.
    _ ≤ y ^ δ * y ^ τ := by gcongr
    _ = y ^ (δ + τ) := (rpow_add hy_pos δ τ).symm
    _ ≤ y ^ (-1 / 2 + ε) := rpow_le_rpow_of_exponent_le hy_one (by dsimp only [τ]; linarith)

/-- Dirichlet L-functions modulo a positive multiple of `1680` do not vanish in
`re s > 1/2`, with `s ≠ 1` for a principal character. -/
private theorem ClassField.LFunction_ne_zero_of_half_lt_re_of_1680_dvd {q₀ : ℕ} [NeZero q₀] (hq₀ : 1680 ∣ q₀)
    (χ : DirichletCharacter ℂ q₀) {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (h_pole : χ ≠ 1 ∨ s₀ ≠ 1) :
    χ.LFunction s₀ ≠ 0 := by
  obtain ⟨m, rfl⟩ := hq₀
  -- The case `s₀ = 1` is Dirichlet's theorem.
  obtain rfl | hs₀_ne := eq_or_ne s₀ 1
  · exact LFunction_apply_one_ne_zero (h_pole.resolve_right (by simp))
  obtain ⟨β, hβ, hβs₀⟩ : ∃ β : ℝ, 1 / 2 < β ∧ β < s₀.re := exists_between hs₀
  have hm : 0 < m :=
    Nat.pos_of_ne_zero fun hm ↦ NeZero.ne (1680 * m) (by simp [hm])
  let d₀ := 840 * m - 1
  have hd₀ : d₀ + 1 = 840 * m := by
    dsimp only [d₀]
    omega
  -- `d₀` is odd and `q₀ = 2 (d₀ + 1)`.
  have hd₀_cop : d₀.Coprime (1680 * m) := by
    have h_two : d₀.Coprime 2 := (Nat.odd_iff.2 (by omega)).coprime_two_right
    have h_eq : 1680 * m = 2 * (d₀ + 1) := by omega
    rw [h_eq]
    exact h_two.mul_right (by simp)
  -- The one-sided bound is the hypothesis of the criterion.
  have h_bound (d : Nat.Primes) (hd : (d : ℕ) ≡ d₀ [MOD 1680 * m]) :
      ∀ᶠ x : ℝ in atTop, primeRemainder d (1680 * m) x ≤ x ^ (β - 1) := by
    have hd₀_eq : d₀ = 1680 * m / 2 - 1 := by omega
    have h_exp : β - 1 = -1 / 2 + (β - 1 / 2) := by ring
    rw [hd₀_eq] at hd
    rw [h_exp]
    exact ClassField.eventually_primeRemainder_le_rpow (dvd_mul_right 1680 m) hd (sub_pos.2 hβ)
  exact ClassField.LFunction_ne_zero_of_primeRemainder_le (by omega) hd₀_cop hβ h_bound χ hs₀_ne hβs₀

/-- **Main theorem**, in half-plane form: no Dirichlet `L`-function vanishes in `re s > 1/2`
(with `s ≠ 1` for a principal character). -/
theorem grh : DirichletLNonvanishingRightOfHalf := by
  intro q _ χ s₀ hs₀ h_pole
  -- Induce `χ` to a character whose modulus is a multiple of `1680`.
  have h_induced_pole : χ.changeLevel (dvd_mul_left q 1680) ≠ 1 ∨ s₀ ≠ 1 := by
    simpa only [ne_eq, changeLevel_eq_one_iff] using h_pole
  have h_induced : (χ.changeLevel (dvd_mul_left q 1680)).LFunction s₀ ≠ 0 :=
    ClassField.LFunction_ne_zero_of_half_lt_re_of_1680_dvd (dvd_mul_right 1680 q) _ hs₀ h_induced_pole
  -- Inducing multiplies `L(s, χ)` by finitely many factors `1 - χ(p) p ^ (-s)`.
  rw [LFunction_changeLevel _ χ h_pole] at h_induced
  exact left_ne_zero_of_mul h_induced

end
