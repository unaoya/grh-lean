module

public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.RealPlaceHaarComparison
public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.RealPlaceCoordinateVolumes
public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.RealPlaceGauge
public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.RealShellDepth

/-!
# Summing the local shell estimates at a real place

Summing over the dyadic shells gives absolute convergence of the
majorants and a bound for each floor form when the local estimate has
decay in the last frequency.

## Relation to the literature

Source: new. Summation of the shell estimates at a real place in the Poincaré map estimate, shown
for this proof.
-/

open Analysis DiscreteSeries MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap.Floors
open MatrixAlgebra.Floors

section ComplexShells

open MeasureTheory Size Fintype Real PlaceData Shape ENNReal Finset Gauge RealPlaceSizes

variable {j s : ℕ} {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I]
  {F : C(𝔰.G₁, EuclideanSpace ℂ I)} {p q : ℕ → ℂˣ} {ρ L t b : ℝ}
  {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* Matrix.unitaryGroup I ℂ} {F₀ : C(𝔰.G₁, EuclideanSpace ℂ I)}
  {f : ℕ}

namespace IsCutBessel

/-! ### Summation over the shells -/

/-- Let `F` be a cut Bessel function, `p`, `q` heads of length `j ≤ ϱ` for the gauge of size `L`,
and `1 ≤ t`. Let `φ` lie below the majorant of the form of floor `j` and, if `1 < t`, have a square
at most `((π ρ ^ 24) ^ k ρ ^ (9999 n) / t ^ s) ^ 2` times the product of norms. Then the normalised
integral of `φ`, times the dimension `card I` of the value space, is at most `scaledVolumeRatio * L
^ (10 ^ 9 n ^ 4) * ρ ^ (24 k) * t ^ (10 ^ 8 n ^ 4) / t ^ s`. -/
lemma formConst_mul_lintegral_le [Nonempty I]
    (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {hL : ρ ≤ L}
    (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) (ht : 1 ≤ t) {φ : 𝔰.G₁ → ℝ≥0∞}
    (hφ_le : φ ≤ hF.complexData.formMajorant j p q F)
    (hφ_gain : 1 < t → ∀ x : 𝔰.G₁, φ x ^ 2 ≤
      .ofReal ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) / t ^ s) ^ 2 *
        (hF.gauge hL).weightedSquareProduct j p q F x) :
    card I * (‖(hF.formConst : ℂ)‖ₑ *
        (hF.complexData.headDensity j p q * ∫⁻ x, φ x ∂hF.complexData.groupMeasure)) ≤
      .ofReal (𝔰.scaledVolumeRatio * L ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
        t ^ (10 ^ 8 * 𝔰.n ^ 4) / t ^ s) := by
  -- Sum over the dyadic shells with the mass bound `V`, the gain `t⁻¹` and `r = s - 10 ^ 8 n ^ 4`.
  obtain ⟨one_le_ρ, one_le_L⟩ : 1 ≤ ρ ∧ 1 ≤ L := by grind [hF.four_le]
  have one_le_π : 1 ≤ π := one_le_two.trans two_le_pi
  obtain ⟨⟨ratio_ne_zero : hF.haarRatio ≠ 0, ratio_ne_top : hF.haarRatio ≠ ∞⟩, -⟩ :=
    hF.haarRatio_ne_zero_and_groupMeasure_eq_smul
  obtain ⟨r, hr⟩ : ∃ r : ℕ, s = 10 ^ 8 * 𝔰.n ^ 4 + r :=
    exists_add_of_le ((by lia : 10 ^ 8 * 𝔰.n ^ 4 ≤ 10 ^ 10 * 𝔰.n ^ 4).trans hF.mul_pow_four_le_s)
  let V : ℝ := (π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n)
  have h_cover : φ.support ⊆ ⋃ i, dyadicShell 𝔰 i := fun x _ ↦
    Set.mem_iUnion.2 ⟨dyadicShellIndex x, mem_dyadicShell_index x⟩
  have h_gain (h_lt : ENNReal.ofReal t⁻¹ < 1) (x : 𝔰.G₁) (_ : x ∈ hF.complexData.positions) :
      φ x ^ 2 ≤ (.ofReal V * .ofReal t⁻¹ ^ hF.complexData.volumeExponent) ^ 2 *
        (hF.gauge hL).weightedSquareProduct j p q F x := by
    rw [hF.volumeExponent_eq, ← ofReal_pow (by positivity), ← ofReal_mul (by positivity), inv_pow]
    exact hφ_gain ((inv_lt_one₀ (by positivity)).1 (ofReal_lt_one.1 h_lt)) x
  have r_le : 9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ hF.complexData.volumeExponent := by
    rw [hF.volumeExponent_eq]
    lia
  have h_shells : hF.complexData.headDensity j p q * ∫⁻ x, φ x ∂hF.complexData.groupMeasure ≤
      .ofReal V * min 1 (.ofReal t⁻¹) ^ r * (hF.gauge hL).loss ^ (4 * 10 ^ 8 * 𝔰.n ^ 4) *
        hF.complexData.shellNormalization F :=
    (hF.gauge hL).lintegral_le_of_shells (hF.isShell_dyadicShell hj hp hq) h_cover
      hF.isCut_complexData hj hp hq (hF.floorMassLe hj) hF.one_le_massBound hφ_le h_gain r_le
  -- At the place ℂ the level is `1`, `kernelBound` is `π ^ 2` and the `loss` is `L ^ 2`.
  have unit_le : hF.complexData.shellNormalization F ≤
      .ofReal (π ^ (2 * ((𝔰.k - 5) * 𝔰.ϱ))) * (hF.haarRatio ^ 2 * card I) := by
    grw [shellNormalization, hF.pairingNormSq_le]
    simp [floorModulus, PlaceData.blockRank, Nat.sub_sub, ← pow_mul, pi_pos.le]
  have scale_eq : (hF.gauge hL).loss = .ofReal L ^ 2 := by simp [RealPlaceSizes.gauge]
  grw [h_shells, min_le_right, unit_le, scale_eq]
  -- After the normalizing factors cancel, the exponent of `L` comes from the gauge loss
  -- `L ^ 2` and from bounding `ρ ^ (9999 * 𝔰.n)` by the corresponding power of `L`.
  suffices h_powers :
      π ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) * L ^ (2 * (400000000 * 𝔰.n ^ 4)) *
          π ^ (2 * ((𝔰.k - 5) * 𝔰.ϱ)) ≤
        π ^ ((2 * 𝔰.ϱ + 1) * 𝔰.k) * L ^ (1000000000 * 𝔰.n ^ 4) by
    have t_pow : t ^ s = t ^ (10 ^ 8 * 𝔰.n ^ 4) * t ^ r := by rw [← pow_add, ← hr]
    rw [t_pow]
    simpa (disch := finiteness) [V, ← toReal_le_toReal, toReal_ne_zero, ratio_ne_zero,
      ratio_ne_top, formConst, scaledVolumeRatio, volU, field, mul_pow, ← pow_mul, abs_of_nonneg]
      using h_powers
  calc
    _ ≤ π ^ 𝔰.k * L ^ (9999 * 𝔰.n) * L ^ (2 * (400000000 * 𝔰.n ^ 4)) *
        π ^ (2 * (𝔰.k * 𝔰.ϱ)) := by
      gcongr
      exact Nat.sub_le ..
    _ = π ^ ((2 * 𝔰.ϱ + 1) * 𝔰.k) * L ^ (9999 * 𝔰.n + 2 * (400000000 * 𝔰.n ^ 4)) := by ring
    _ ≤ π ^ ((2 * 𝔰.ϱ + 1) * 𝔰.k) * L ^ (1000000000 * 𝔰.n ^ 4) := by
      gcongr
      have n_le : 𝔰.n ≤ 𝔰.n ^ 4 := Nat.le_self_pow four_ne_zero 𝔰.n
      lia

/-- Remote positions. Let `F` be a cut Bessel function and `p`, `q` heads of length `j ≤ ϱ` for the
gauge of size `L ≥ ρ`. Let `1 ≤ t`. Integrate the majorant `formMajorant` over the positions `x`
that are not in `positionBall` at the scale `t L ^ (11 n)`, meaning some entry of `x - 1` has
modulus above that scale to the power `relativePositionSizeExponent 𝔰`. This integral, times
`formConst` and `headDensity`, is at most
`scaledVolumeRatio * L ^ (10 ^ 9 n ^ 4) * ρ ^ (24 k) * t ^ (10 ^ 8 n ^ 4) / t ^ s`. -/
lemma formConst_mul_setLIntegral_compl_positionBall_le [Nonempty I]
    (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ)
    {hL : ρ ≤ L} (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) (ht : 1 ≤ t) :
    ‖(hF.formConst : ℂ)‖ₑ * (hF.complexData.headDensity j p q *
        ∫⁻ x in (positionBall 𝔰 (t * L ^ (11 * 𝔰.n)))ᶜ,
          hF.complexData.formMajorant j p q F x ∂hF.complexData.groupMeasure) ≤
      .ofReal (𝔰.scaledVolumeRatio * L ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
        t ^ (10 ^ 8 * 𝔰.n ^ 4) / t ^ s) := by
  -- These positions have a deep vector; apply the sum over all shells to the majorant on them.
  obtain ⟨two_le_L, one_le_L⟩ : 2 ≤ L ∧ 1 ≤ L := by grind [hF.four_le]
  have one_le_card : (1 : ℝ≥0∞) ≤ card I := mod_cast card_pos
  rw [← lintegral_indicator (measurableSet_positionBall _).compl]
  refine (le_mul_of_one_le_left' one_le_card).trans
    (hF.formConst_mul_lintegral_le hj hp hq ht (Set.indicator_le_self _ _) fun _ x ↦ ?_)
  by_cases hx : x ∈ positionBall 𝔰 (t * L ^ (11 * 𝔰.n))
  · simp [hx]
  have h_radius : (t * L ^ (11 * 𝔰.n))⁻¹ ≤ t⁻¹ / 2 := by
    rw [mul_inv, div_eq_mul_inv]
    gcongr
    exact two_le_L.trans (le_self_pow₀ one_le_L (by lia))
  have h_deep : hF.complexData.HasInverseVolumeLowerBound j p q F x (.ofReal t⁻¹ ^ 2)⁻¹ :=
    hF.hasInverseVolumeLowerBound_of_notMem hj hp hq (le_mul_of_one_le_left (by positivity) ht) h_radius hx
  have ρ_pos : 0 < ρ := by linarith [hF.four_le]
  let V : ℝ := (π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n)
  rw [Set.indicator_of_mem hx]
  calc hF.complexData.formMajorant j p q F x ^ 2
      ≤ (.ofReal t⁻¹ ^ 2) ^ s * .ofReal V ^ 2 * (hF.gauge hL).weightedSquareProduct j p q F x := by
        simpa only [hF.volumeExponent_eq] using (hF.gauge hL).formMajorant_sq_le_of_hasInverseVolumeLowerBound
          hF.isCut_complexData hj hp ⟨⟩ (hF.floorMassLe hj) hF.one_le_massBound h_deep
    _ = .ofReal (V / t ^ s) ^ 2 * (hF.gauge hL).weightedSquareProduct j p q F x := by
        rw [div_eq_mul_inv, ← inv_pow, ofReal_mul (q := t⁻¹ ^ s) (by positivity),
          ofReal_pow (by positivity) s]
        ring

/-- Absolute convergence: if `F` is a cut Bessel function (`hF`) and `j ≤ 𝔰.ϱ`, then the majorant
`formMajorant j p q F` of the form of floor `j` at the place datum `hF.complexData` has finite
integral over `(𝔰.middleGram 1).G` against `hF.complexData.groupMeasure`. -/
lemma lintegral_formMajorant_ne_top [Nonempty I]
    (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) :
    ∫⁻ x : (𝔰.middleGram (1 : ℂ)).G,
      hF.complexData.formMajorant j p q F x ∂hF.complexData.groupMeasure ≠ ∞ := by
  -- `formConst_mul_lintegral_le` with `t = 1` gives a finite bound for a nonzero multiple of it.
  let L := headGaugeRadius ρ p q j
  have hL : ρ ≤ L := le_headGaugeRadius ρ p q j
  obtain ⟨hp, hq, -⟩ := hF.headGaugeRadius_spec j p q 0
  have h_finite : card I * (‖(hF.formConst : ℂ)‖ₑ * (hF.complexData.headDensity j p q *
      ∫⁻ x, hF.complexData.formMajorant j p q F x ∂hF.complexData.groupMeasure)) ≠ ∞ :=
    ne_top_of_le_ne_top ofReal_ne_top
      (hF.formConst_mul_lintegral_le hj hp hq le_rfl le_rfl fun h ↦ absurd h (lt_irrefl 1))
  have h_factor : card I * ‖(hF.formConst : ℂ)‖ₑ * hF.complexData.headDensity j p q ≠ 0 := by
    simp [headDensity, formConst, prod_eq_zero_iff, toReal_ne_zero, ne_of_gt,
      haarRatio_ne_zero_and_groupMeasure_eq_smul]
  intro h_top
  rw [h_top, ← mul_assoc, ← mul_assoc, ENNReal.mul_top h_factor] at h_finite
  exact h_finite rfl

/-- Let `ρ`, `s`, `b` be the sizes of a cut Bessel function, `0 < r` and `1 ≤ L`, and let `H ≥ 0`
satisfy `L ^ n ^ 6 ≤ ρ ^ n ^ 6 * H`. At `t = max 1 (ρ ^ 24 * r)`, the bound for the sum over all
shells (`formConst_mul_lintegral_le`) is at most `scaledVolumeRatio * b ^ (2000 n ^ 9) * dampedPower
(k - n ^ 7) r⁻¹ * H`. The shell sum uses `10 ^ 8 * n ^ 4` powers of `t` from the
denominator. The remaining exponent gives `k - n ^ 7` powers of `ρ ^ 24 / t` and six powers of
`t⁻¹`. -/
lemma shell_bound_le_dampedPower (hF : IsCutBessel F rep ρ s b F₀ f) {r H : ℝ} (r_pos : 0 < r)
    (one_le_L : 1 ≤ L) (H_nonneg : 0 ≤ H) (L_le : L ^ 𝔰.n ^ 6 ≤ ρ ^ 𝔰.n ^ 6 * H) :
    𝔰.scaledVolumeRatio * L ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
        max 1 (ρ ^ 24 * r) ^ (10 ^ 8 * 𝔰.n ^ 4) / max 1 (ρ ^ 24 * r) ^ s ≤
      𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7) r⁻¹ * H := by
  have one_le_ρ : 1 ≤ ρ := by linarith [hF.four_le]
  have one_le_b : 1 ≤ b := one_le_two.trans hF.two_le_b
  have const_pos : 0 < 𝔰.scaledVolumeRatio := by
    unfold scaledVolumeRatio volU
    positivity
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 𝔰.k = 𝔰.n ^ 7 + K := exists_add_of_le hF.pow_seven_le_k
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 𝔰.ϱ = 10 ^ 8 + N := exists_add_of_le hF.ten_pow_le_varrho
  -- The exponent bounds use `10 ^ 8 ≤ 𝔰.ϱ` and `𝔰.n ^ 7 + K = 𝔰.k = s + 3 * 𝔰.n + 6`.
  have h_length_exponent : 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.n ^ 6 := by
    simp only [Shape.n, hN]
    lia
  have h_decay_exponent : 10 ^ 8 * 𝔰.n ^ 4 + (K + 6) ≤ s := by
    simp only [hF.k_eq, Shape.n, hN] at hK ⊢
    lia
  set t : ℝ := max 1 (ρ ^ 24 * r)
  have one_le_t : 1 ≤ t := le_max_left ..
  have mul_le_t : ρ ^ 24 * r ≤ t := le_max_right ..
  have const_le : ρ ^ 𝔰.n ^ 6 * ρ ^ (24 * 𝔰.n ^ 7) ≤ b ^ (2000 * 𝔰.n ^ 9) := by
    -- Both sides are powers of `b`, as `ρ = b ^ (6 * 𝔰.n + 2)`: compare exponents.
    simp only [hF.rho_eq, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ one_le_b (by lia)
  have div_le : ρ ^ 24 / t ≤ r⁻¹ := by
    rwa [div_le_iff₀ (by positivity), le_inv_mul_iff₀' r_pos]
  have inv_le : t⁻¹ ≤ min 1 r⁻¹ :=
    le_min (inv_le_one_of_one_le₀ one_le_t) (inv_anti₀ r_pos
      ((le_mul_of_one_le_left r_pos.le (one_le_pow₀ one_le_ρ)).trans mul_le_t))
  calc
    _ ≤ 𝔰.scaledVolumeRatio * (ρ ^ 𝔰.n ^ 6 * H) * ρ ^ (24 * 𝔰.k) *
        t ^ (10 ^ 8 * 𝔰.n ^ 4) / t ^ (10 ^ 8 * 𝔰.n ^ 4 + (K + 6)) := by
      grw [h_length_exponent, L_le, ← h_decay_exponent]
    _ = 𝔰.scaledVolumeRatio * (ρ ^ 𝔰.n ^ 6 * ρ ^ (24 * 𝔰.n ^ 7)) *
        ((ρ ^ 24 / t) ^ K * t⁻¹ ^ 6) * H := by
      simp [hK, field, pow_add, div_pow, mul_add, pow_mul]
    _ ≤ 𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * (r⁻¹ ^ K * min 1 r⁻¹ ^ 6) * H := by
      grw [const_le, div_le, inv_le]
    _ = _ := by rw [dampedPower, hK, Nat.add_sub_cancel_left]

/-- For `1 ≤ ρ`, `0 < r`, `1 ≤ ρ ^ 24 * r` and `s ≤ m ≤ k`, the power `(π ^ 2 / r ^ 2) ^ m` is at
most the square of `(π ρ ^ 24) ^ k ρ ^ e / (ρ ^ 24 r) ^ s`. -/
lemma pi_sq_div_sq_pow_le {m k : ℕ} (e : ℕ) {r : ℝ} (one_le_ρ : 1 ≤ ρ) (r_pos : 0 < r)
    (one_le_mul : 1 ≤ ρ ^ 24 * r) (s_le : s ≤ m) (m_le : m ≤ k) :
    (π ^ 2 / r ^ 2) ^ m ≤ ((π * ρ ^ 24) ^ k * ρ ^ e / (ρ ^ 24 * r) ^ s) ^ 2 := by
  have one_le_base : 1 ≤ π * ρ ^ 24 :=
    one_le_mul_of_one_le_of_one_le (one_le_two.trans two_le_pi) (one_le_pow₀ one_le_ρ)
  have ratio_eq : π / r = π * ρ ^ 24 / (ρ ^ 24 * r) := by field
  calc (π ^ 2 / r ^ 2) ^ m = ((π * ρ ^ 24) ^ m * 1 / (ρ ^ 24 * r) ^ m) ^ 2 := by
        rw [mul_one, ← div_pow, ← div_pow, ← ratio_eq, pow_right_comm]
    _ ≤ ((π * ρ ^ 24) ^ k * ρ ^ e / (ρ ^ 24 * r) ^ s) ^ 2 := by
        gcongr
        exact one_le_pow₀ one_le_ρ

/-- Let `F` be a cut Bessel function with base `b`, let `j ≤ ϱ` be a floor, `p`, `q` lists of units,
`y` a unit and `ω` a weight of modulus at most one on G₁. At a position `x`, `formIntegrandL1Norm`
is the integral of the modulus of the integrand of the form `floorForm j p q F ω` of floor `j`, and
`Γ.weightedSquareProduct` is the product of the second moments of its two correlations, with the
constants of the gauge `Γ`. Suppose that for every gauge in which `p` is a head of length `j` the
square of the first is at most the second times `(π / ‖y‖) ^ (2 (k - 5))`, which is the value at the
place ℂ of the power in `h_local`. Then the modulus of the form, normalised by `formConst`, times
the dimension `card I` is at most `scaledVolumeRatio * b ^ (2000 n ^ 9)` times
`dampedPower (k - n ^ 7) ‖y‖⁻¹` times the weights `PoincareMap.headWeight` of `p` and `q`. -/
lemma norm_floorForm_le [Nonempty I] (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) (y : ℂˣ)
    {ω : 𝔰.G₁ → ℂ} (hω : ∀ x : 𝔰.G₁, ‖ω x‖ ≤ 1)
    (h_local : ∀ Γ : Gauge hF.complexData, Γ.IsHead j p → ∀ {x : 𝔰.G₁},
      hF.complexData.formIntegrandL1Norm j p q F x ω ^ 2 ≤
        (complexPlace.kernelBound / complexPlace.modulus y) ^ card hF.complexData.FreeIndex *
          Γ.weightedSquareProduct j p q F x) :
    card I * ‖hF.formConst * hF.complexData.floorForm j p q F ω‖ ≤
      𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7) ‖(y : ℂ)‖⁻¹ *
        (headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) j p *
          headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) j q) := by
  -- Apply `formConst_mul_lintegral_le` with `t = max 1 (ρ ^ 24 * ‖y‖)` in a gauge for both heads.
  -- The weights of the heads pay the size `L` of the gauge if their partial products are at most
  -- `R`; if not, the form is `0` (`floorForm_eq_zero_of_lt`).
  have one_le_ρ : 1 ≤ ρ := by linarith [hF.four_le]
  have one_le_b : 1 ≤ b := one_le_two.trans hF.two_le_b
  have y_pos : 0 < ‖(y : ℂ)‖ := y.norm_pos
  set R : ℝ := b ^ (60 * 𝔰.n ^ 2)
  set H : ℝ := headWeight R (𝔰.n ^ 6) j p * headWeight R (𝔰.n ^ 6) j q
  have H_nonneg : 0 ≤ H := mul_nonneg (headWeight_nonneg ..) (headWeight_nonneg ..)
  have bound_nonneg : 0 ≤ 𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) *
      dampedPower (𝔰.k - 𝔰.n ^ 7) ‖(y : ℂ)‖⁻¹ * H := by
    unfold scaledVolumeRatio volU dampedPower
    positivity
  by_cases! h_minors :
      ∃ l ≤ j, R < ‖(∏ a ∈ range l, p a).val‖ ∨ R < ‖(∏ a ∈ range l, q a).val‖
  · obtain ⟨l, hl, h_big⟩ := h_minors
    have pow_le_R : ρ ^ (9 * 𝔰.n) ≤ R := by
      have three_le_n : 3 ≤ 𝔰.n := Nat.succ_le_succ (le_trans (by norm_num) hF.ten_pow_le_varrho)
      rw [hF.rho_eq, ← pow_mul]
      exact pow_le_pow_right₀ one_le_b (by nlinarith)
    have form_eq : hF.complexData.floorForm j p q F ω = 0 :=
      hF.floorForm_eq_zero_of_lt hj hl (h_big.imp pow_le_R.trans_lt pow_le_R.trans_lt) hω
    rwa [form_eq, mul_zero, norm_zero, mul_zero]
  let L := headGaugeRadius ρ p q j
  have hL : ρ ≤ L := le_headGaugeRadius ρ p q j
  obtain ⟨hp, hq, h_pay⟩ := hF.headGaugeRadius_spec j p q (𝔰.n ^ 6)
  have L_le : L ^ 𝔰.n ^ 6 ≤ ρ ^ 𝔰.n ^ 6 * H := h_pay R h_minors
  let t : ℝ := max 1 (ρ ^ 24 * ‖(y : ℂ)‖)
  have one_le_t : 1 ≤ t := le_max_left ..
  have h_major (x : 𝔰.G₁) :
      hF.complexData.formIntegrandL1Norm j p q F x ω ≤ hF.complexData.formMajorant j p q F x :=
    hF.isCut_complexData.formIntegrandL1Norm_le_formMajorant hω
  -- For `1 < t` we have `t = ρ ^ 24 * ‖y‖`, and `h_local` gives the gain that
  -- `formConst_mul_lintegral_le` asks for.
  have h_gain (ht : 1 < t) (x : 𝔰.G₁) : hF.complexData.formIntegrandL1Norm j p q F x ω ^ 2 ≤
      .ofReal ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) / t ^ s) ^ 2 *
        (hF.gauge hL).weightedSquareProduct j p q F x := by
    have exp_le : s ≤ 𝔰.k - 5 := by
      rw [hF.k_eq]
      lia
    have one_le_mul : 1 ≤ ρ ^ 24 * ‖(y : ℂ)‖ := ((lt_max_iff.1 ht).resolve_left (lt_irrefl 1)).le
    have t_eq : t = ρ ^ 24 * ‖(y : ℂ)‖ := max_eq_right one_le_mul
    have h_real : (π ^ 2 / ‖(y : ℂ)‖ ^ 2) ^ (𝔰.k - 5) ≤
        ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) / (ρ ^ 24 * ‖(y : ℂ)‖) ^ s) ^ 2 :=
      pi_sq_div_sq_pow_le (9999 * 𝔰.n) one_le_ρ y_pos one_le_mul exp_le (Nat.sub_le ..)
    grw [h_local (hF.gauge hL) hp, t_eq]
    gcongr 1
    -- At the place ℂ, `kernelBound` is `π ^ 2` and the modulus of `y` is `‖y‖ ^ 2`.
    simpa (disch := finiteness) [← ofReal_norm, ← toReal_le_toReal, div_pow, field,
      PlaceData.blockRank, Nat.sub_sub] using h_real
  rw [← ofReal_le_ofReal_iff bound_nonneg]
  calc
    _ = card I * (‖(hF.formConst : ℂ)‖ₑ * ‖hF.complexData.floorForm j p q F ω‖ₑ) := by
      rw [ofReal_mul (Nat.cast_nonneg _), ofReal_natCast, ofReal_norm, enorm_mul]
    _ ≤ card I * (‖(hF.formConst : ℂ)‖ₑ * (hF.complexData.headDensity j p q *
        ∫⁻ x, hF.complexData.formIntegrandL1Norm j p q F x ω ∂hF.complexData.groupMeasure)) := by
      grw [enorm_floorForm_le]
    _ ≤ .ofReal (𝔰.scaledVolumeRatio * L ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
        t ^ (10 ^ 8 * 𝔰.n ^ 4) / t ^ s) := by
      grw [hF.formConst_mul_lintegral_le hj hp hq one_le_t h_major h_gain]
    _ ≤ .ofReal (𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) *
        dampedPower (𝔰.k - 𝔰.n ^ 7) ‖(y : ℂ)‖⁻¹ * H) :=
      ofReal_le_ofReal (hF.shell_bound_le_dampedPower y_pos (one_le_ρ.trans hL) H_nonneg L_le)

end IsCutBessel

end ComplexShells

end PoincareMap.Floors

end
