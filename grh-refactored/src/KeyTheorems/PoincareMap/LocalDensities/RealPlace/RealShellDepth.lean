module

public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.RealPlaceHaarComparison
public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.RealPlaceCoordinateVolumes
public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.RealPlaceGauge
public import KeyTheorems.PoincareMap.LocalDensities.Places.FrameDepth
public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.RealCutBessel
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups

/-!
# Depth and mass on the shells at a real place

Positions outside a ball have a frame vector with large squared dual
lengths. This depth and the mass bound give the local estimate on a
dyadic shell.

## Relation to the literature

Source: new. Depth and mass bounds on the dyadic shells at a real place in the Poincaré map
estimate, shown for this proof.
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

/-! ### Deep vectors and dyadic shells -/

open scoped Classical in
/-- The indices at or above floor `j` whose infimum of squared dual lengths is at least `T²`.
The name `realDepthIndices` referred to the depth test at each index. -/
noncomputable def dualNormLowerBoundIndices (j : ℕ) (T : ℝ) (y z : 𝔰.G₁) : Finset (Fin 𝔰.ϱ) :=
  univ.filter fun a ↦ j ≤ a.val ∧ T ^ 2 ≤ infDualInducedNormSqSum a y z

/-- Let `F` be a cut Bessel function, `p`, `q` heads of length `j ≤ ϱ` for the gauge of size
`L ≥ ρ`, and `x` not in the position ball at a scale `T ≥ L ^ (11 n)`. Suppose `⟪F y, F (y x)⟫ ≠ 0`
and that `w_p⁻¹ y` and `w_q⁻¹ y x` are near at `j`, for the Weyl elements `weylElem j`. Then some
e_a, `a ≥ j`, has `infDualInducedNormSqSum` at least `T ^ 2`: the infimum of the sum of the squared lengths at `y`
and at `y x`, modulo the e_b with `b < a`, of the vectors ζ orthogonal to these e_b with h(e_a,
ζ) = 1. -/
lemma dualNormLowerBoundIndices_nonempty (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {hL : ρ ≤ L}
    (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) {T : ℝ}
    (hT : L ^ (11 * 𝔰.n) ≤ T) {x y : 𝔰.G₁} (hx : x ∉ positionBall 𝔰 T)
    (hy : inner ℂ (F y) (F (y * x)) ≠ 0)
    (near_p : hF.complexData.IsNear j ((FloorGroups.weylElem j p)⁻¹ * y))
    (near_q : hF.complexData.IsNear j ((FloorGroups.weylElem j q)⁻¹ * (y * x))) :
    (dualNormLowerBoundIndices j T y (y * x)).Nonempty := by
  -- Otherwise `T⁻¹` lies in each of the discs 𝔡_a = `stableProducts a y x`, `a ≥ j`, and
  -- `hasMatrixSize_sub_one_of_stableProducts`, in the gauge of size `T`, puts `x` in the position
  -- ball.
  have h_cut : hF.complexData.IsCut F := hF.isCut_complexData
  have one_le_L : 1 ≤ L := by linarith [hF.four_le]
  have pow_le (a : ℕ) (ha : a ≤ 11 * 𝔰.n) : L ^ a ≤ T := (pow_le_pow_right₀ one_le_L ha).trans hT
  have L_le : L ≤ T := by simpa using pow_le 1 (by lia)
  have T_pos : 0 < T := by linarith
  let Γ : Gauge hF.complexData := hF.gauge (hL.trans L_le)
  by_contra h_empty
  have h_shallow (a : Fin 𝔰.ϱ) (ha : j ≤ a) : infDualInducedNormSqSum a y (y * x) < T ^ 2 := by
    refine lt_of_not_ge fun h_depth ↦ h_empty ⟨a, ?_⟩
    simp [dualNormLowerBoundIndices, ha, h_depth]
  obtain ⟨u, hu, u_box⟩ := h_cut.exists_mul_mem_box (x := y) fun h ↦ hy (by simp [h])
  obtain ⟨v, hv, v_box⟩ := h_cut.exists_mul_mem_box (x := y * x) fun h ↦ hy (by simp [h])
  have h_level : ↑hF.complexData.levelUnit⁻¹ ∈ (hF.gauge hL).ofSize 1 := by
    simpa [hF.mem_ofSize_gauge] using one_le_L
  have h_subset : (hF.gauge hL).ofSize (10 * 𝔰.n) ⊆ Γ.ofSize 1 := fun c hc ↦ by
    simpa [Γ, hF.mem_ofSize_gauge] using
      ((hF.mem_ofSize_gauge hL).1 hc).trans (pow_le (10 * 𝔰.n) (by lia))
  have h_diff : Γ.HasMatrixSize 2
      (hF.complexData.levelUnit⁻¹.val • ((v * (y * x)).val.val - (u * y).val.val)) := by
    simpa using (Γ.hasMatrixSize_boxSet v_box).sub (Γ.hasMatrixSize_boxSet u_box)
  have h_disc (a : Fin 𝔰.ϱ) (ha : j ≤ a) :
      ∃ c : ℂˣ, ↑c ∈ hF.complexData.stableProducts a y x ∧ ↑c⁻¹ ∈ Γ.ofSize 1 := by
    refine ⟨(Units.mk0 (T : ℂ) (by simpa using T_pos.ne'))⁻¹, ?_,
      by simp [Γ, hF.mem_ofSize_gauge, abs_of_pos T_pos]⟩
    simpa [hF.stableProducts_eq, inv_mul_lt_one₀ (pow_pos T_pos 2)] using h_shallow a ha
  have h_size : Γ.HasMatrixSize (relativePositionSizeExponent 𝔰)
      (hF.complexData.levelUnit⁻¹.val • (x.val.val - 1)) :=
    Γ.hasMatrixSize_sub_one_of_stableProducts (hF.gauge hL) hj hp hq (fun _ ↦ h_level)
      (fun _ ↦ h_subset) ⟨u, hu, v, hv, u_box, v_box, h_diff⟩ near_p near_q h_disc
  exact hx fun a c ↦ by simpa [Γ, hF.mem_ofSize_gauge] using h_size a c

/-- Far means deep at a real place. Let `F` be a cut Bessel function and `p`, `q` heads of length
`j ≤ ϱ` for the gauge of size `L`. A point `y` is active if `⟪F y, F (y x)⟫ ≠ 0` and `w_p⁻¹ y`,
`w_q⁻¹ y x` are near at `j`. If `x` is not in `positionBall` at a scale `T ≥ L ^ (11 n)` and
`T⁻¹ ≤ τ / 2`, then every active point has a vector e_a, `a ≥ j`, whose depth, the inverse area of
the disc `stableProducts a`, is at least `τ⁻²`. -/
lemma hasInverseVolumeLowerBound_of_notMem (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {hL : ρ ≤ L}
    (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) {T τ : ℝ}
    (hT : L ^ (11 * 𝔰.n) ≤ T) (hτ : T⁻¹ ≤ τ / 2) {x : 𝔰.G₁} (hx : x ∉ positionBall 𝔰 T) :
    hF.complexData.HasInverseVolumeLowerBound j p q F x (.ofReal τ ^ 2)⁻¹ := by
  rintro y ⟨hy, near_p, near_q⟩
  obtain ⟨a, h_mem⟩ := hF.dualNormLowerBoundIndices_nonempty hj hp hq hT hx hy near_p near_q
  obtain ⟨ha, h_depth⟩ : j ≤ a.val ∧ T ^ 2 ≤ infDualInducedNormSqSum a y (y * x) := by
    simpa only [dualNormLowerBoundIndices, mem_filter, mem_univ, true_and] using h_mem
  have T_pos : 0 < T := (pow_pos (by linarith [hF.four_le]) _).trans_le hT
  have τ_pos : 0 < τ := by linarith [inv_pos.2 T_pos]
  have h_le : (τ ^ 2)⁻¹ ≤ infDualInducedNormSqSum a y (y * x) / π :=
    calc (τ ^ 2)⁻¹ ≤ ((2 * T⁻¹) ^ 2)⁻¹ := by
          gcongr
          linarith
      _ = T ^ 2 / 4 := by field
      _ ≤ infDualInducedNormSqSum a y (y * x) / π := div_le_div₀ infDualInducedNormSqSum_nonneg h_depth pi_pos pi_le_four
  refine ⟨a, ha, ?_⟩
  grw [hF.invStableProductVolume_eq, ← h_le, ← ofReal_pow τ_pos.le, ofReal_inv_of_pos (by positivity)]

/-- Let `F` be a cut Bessel function of box radius `ρ` and `j ≤ ϱ`. For every `g`, the set of `σ`
with `σ g` near at `j + 1` (`PoincareMap.Floors.PlaceData.IsNear`) has measure at most
`(π ρ ^ 24) ^ k ρ ^ (9999 n)` for the measure `floorMeasure j` of floor `j`. This is `FloorMassLe`
for the weight `1`. -/
lemma floorMassLe (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) :
    hF.complexData.FloorMassLe j (.ofReal ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n))) 1 := by
  intro g
  have one_le_ρ : 1 ≤ ρ := by linarith [hF.four_le]
  have h_volume : (ρ ^ 24) ^ (𝔰.k - 5) ≤ (π * ρ ^ 24) ^ 𝔰.k := by
    grw [← one_le_two.trans two_le_pi, one_mul]
    exact pow_le_pow_right₀ (one_le_pow₀ one_le_ρ) (by lia)
  -- The bound of `floorMassLe_one` in the gauge of size `ρ`, whose `loss` is `ρ ^ 2`.
  have h_real : (ρ ^ 2) ^ (99 * 𝔰.n * 13) * ((ρ ^ 2) ^ 12) ^ (𝔰.k - 5) ≤
      (π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) :=
    calc _ = (ρ ^ 24) ^ (𝔰.k - 5) * ρ ^ (2574 * 𝔰.n) := by ring
      _ ≤ _ := by
        gcongr
        lia
  grw [(hF.gauge le_rfl).floorMassLe_one ⟨j, by lia⟩ g, volume_ofSize_le]
  simpa (disch := finiteness) [RealPlaceSizes.gauge, ← toReal_le_toReal, PlaceData.blockRank,
    Nat.sub_sub] using h_real

/-- The bound `(π ρ ^ 24) ^ k ρ ^ (9999 n)` for the mass of a floor is at least 1. -/
lemma one_le_massBound (hF : IsCutBessel F rep ρ s b F₀ f) :
    1 ≤ ENNReal.ofReal ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n)) := by
  have one_le_ρ : 1 ≤ ρ := by linarith [hF.four_le]
  have one_le_π : 1 ≤ π := one_le_two.trans two_le_pi
  exact one_le_ofReal.2 (by bound)

/-- If `2 ≤ L`, `0 < τ ≤ 1` and `L ^ (2400 n²) ≤ τ ^ (400 n²) H`, then at the scale
`T = L ^ (11 n + 1) / τ` the entry bound `T ^ relativePositionSizeExponent 𝔰`
is at most half of `H`. -/
lemma two_mul_div_pow_le_of_pow_le {L τ H : ℝ} (two_le_L : 2 ≤ L)
    (τ_pos : 0 < τ) (τ_le : τ ≤ 1) (h_le : L ^ (2400 * 𝔰.n ^ 2) ≤ τ ^ (400 * 𝔰.n ^ 2) * H) :
    2 * (L ^ (11 * 𝔰.n + 1) / τ) ^ relativePositionSizeExponent 𝔰 ≤ H := by
  have one_le_L : 1 ≤ L := one_le_two.trans two_le_L
  have n_le : 𝔰.n ≤ 𝔰.n ^ 2 := Nat.le_self_pow two_ne_zero _
  have one_le_n_sq : 1 ≤ 𝔰.n ^ 2 := one_le_pow₀ (Nat.succ_pos 𝔰.ϱ)
  have h_exp := relativePositionSizeExponent_le 𝔰
  refine le_of_mul_le_mul_left ?_ (pow_pos τ_pos (400 * 𝔰.n ^ 2))
  calc τ ^ (400 * 𝔰.n ^ 2) * (2 * (L ^ (11 * 𝔰.n + 1) / τ) ^ relativePositionSizeExponent 𝔰)
      ≤ τ ^ relativePositionSizeExponent 𝔰 *
          (L * (L ^ (11 * 𝔰.n + 1) / τ) ^ relativePositionSizeExponent 𝔰) := by
        gcongr ?_ * (?_ * _)
        exact pow_le_pow_of_le_one τ_pos.le τ_le (by nlinarith only [h_exp, n_le])
    _ = L ^ ((11 * 𝔰.n + 1) * relativePositionSizeExponent 𝔰 + 1) := by
        rw [mul_left_comm, ← mul_pow, mul_div_cancel₀ _ τ_pos.ne', ← pow_mul, ← pow_succ']
    _ ≤ L ^ (2400 * 𝔰.n ^ 2) := by
        refine pow_le_pow_right₀ one_le_L ?_
        have h_mul := Nat.mul_le_mul_left (11 * 𝔰.n + 1) h_exp
        nlinarith only [h_mul, n_le, one_le_n_sq]
    _ ≤ τ ^ (400 * 𝔰.n ^ 2) * H := h_le

/-- Let `F` be a cut Bessel function and `p`, `q` heads of length `j ≤ ϱ` for the gauge of size `L`,
whose `loss` is L². The dyadic shell of index `i` is a shell of height H = `2 ^ i` for this gauge.
It is covered by the positions `x` with `x - 1` of size 1 for at most 2 H ^ (9 n) gauges of loss at
most L² H². If σ < 1 and L ^ (2400 n²) ≤ σ ^ (400 n²) H, then at each of its positions every active
point has a vector e_a, `a ≥ j`, of depth at least σ⁻². -/
lemma isShell_dyadicShell
    (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {hL : ρ ≤ L}
    (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) (i : ℕ) :
    (hF.gauge hL).IsShell j p q F (dyadicShell 𝔰 i) (2 ^ i) := by
  have two_le_L : 2 ≤ L := by linarith [hF.four_le]
  have one_le_L : 1 ≤ L := one_le_two.trans two_le_L
  refine ⟨one_le_pow₀ one_le_two, by finiteness, ?_, fun x hx σ hσ_lt hσ ↦ ?_⟩
  · -- One gauge, of size `L * 2 ^ i`, covers the shell.
    have ρ_le : ρ ≤ L * 2 ^ i :=
      hL.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two))
    have h_cover : dyadicShell 𝔰 i ⊆ (hF.gauge ρ_le).positionsOfSize := by
      rintro x ⟨h_bound, -⟩
      refine ⟨Set.mem_univ x, fun a c ↦ ?_⟩
      simpa [hF.mem_ofSize_gauge] using
        (h_bound a c).trans (le_mul_of_one_le_left (by positivity) one_le_L)
    have h_scale : (hF.gauge ρ_le).loss ≤ (hF.gauge hL).loss * (2 ^ i) ^ 2 := by
      simp [RealPlaceSizes.gauge, ofReal_mul (zero_le_one.trans one_le_L), mul_pow]
    refine ⟨{hF.gauge ρ_le}, ?_, by simpa using h_cover, by simpa using h_scale⟩
    simpa using one_le_mul one_le_two (one_le_pow₀ (one_le_pow₀ one_le_two))
  -- Pass to real numbers: `L ^ (2400 n²) ≤ τ ^ (400 n²) 2 ^ i` with `0 < τ < 1`.
  lift σ to NNReal using hσ_lt.ne_top with τ
  have τ_lt : (τ : ℝ) < 1 := by exact_mod_cast hσ_lt
  have h_real : L ^ (2400 * 𝔰.n ^ 2) ≤ (τ : ℝ) ^ (400 * 𝔰.n ^ 2) * 2 ^ i :=
    calc L ^ (2400 * 𝔰.n ^ 2) = ((hF.gauge hL).loss ^ (1200 * 𝔰.n ^ 2)).toReal := by
          simp [RealPlaceSizes.gauge, ← pow_mul, zero_le_one.trans one_le_L, ← mul_assoc]
      _ ≤ ((τ : ℝ≥0∞) ^ (400 * 𝔰.n ^ 2) * 2 ^ i).toReal := toReal_mono (by finiteness) hσ
      _ = (τ : ℝ) ^ (400 * 𝔰.n ^ 2) * 2 ^ i := by simp
  have τ_pos : (0 : ℝ) < τ := τ.coe_nonneg.lt_of_ne fun h_zero ↦ by
    rw [← h_zero, zero_pow (by positivity), zero_mul] at h_real
    exact h_real.not_gt (by positivity)
  -- The position `x` is not in the position ball at the scale `T = L ^ (11 n + 1) / τ`.
  let T : ℝ := L ^ (11 * 𝔰.n + 1) / τ
  have h_scale : L ^ (11 * 𝔰.n + 1) ≤ T := le_div_self (by positivity) τ_pos τ_lt.le
  have h_far : x ∉ positionBall 𝔰 T :=
    notMem_positionBall_of_mem_dyadicShell hx ((one_le_pow₀ one_le_L).trans h_scale)
      (two_mul_div_pow_le_of_pow_le two_le_L τ_pos τ_lt.le h_real)
  have h_radius : T⁻¹ ≤ τ / 2 := by
    rw [inv_div]
    gcongr
    exact two_le_L.trans (le_self_pow₀ one_le_L (by lia))
  have pow_le : L ^ (11 * 𝔰.n) ≤ T := (pow_le_pow_right₀ one_le_L (by lia)).trans h_scale
  simpa only [ofReal_coe_nnreal] using hF.hasInverseVolumeLowerBound_of_notMem hj hp hq pow_le h_radius h_far

end IsCutBessel

end ComplexShells

end PoincareMap.Floors

end
