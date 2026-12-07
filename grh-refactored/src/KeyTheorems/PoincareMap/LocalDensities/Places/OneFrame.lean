module

public import KeyTheorems.PoincareMap.LocalDensities.Places.Densities
public import KeyTheorems.PoincareMap.LocalDensities.Places.PositionBallCutSquares
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorConvolutions
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorMeasures

/-!
# The integral estimate for one frame

Integration of the partial correlation below the pivot uses the
depth weights. Above the pivot, the estimate of the cut square applies
Parseval's formula one floor at a time. The resulting bound for one
frame applies to the weighted pairing norm of a cut Bessel function.

## Relation to the literature

Source: new. Part of the proof of the Poincaré map estimate, shown for this proof.
-/

open Analysis DiscreteSeries MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap.Floors
open MatrixAlgebra.Floors

open Matrix MeasureTheory Measure ENNReal Fintype FloorGroups ComplexConjugate InnerProductSpace
  PlaceData Finset Function RCLike Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} {j : ℕ}
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {p q : ℕ → Aˣ}
  {I : Type} [Fintype I] {W : T.G → EuclideanSpace ℂ I} {x : T.G} (Γ Γ' : Gauge F)


/-- One frame, one pivot. Let `k` be a pairing kernel at floor `j` and `j ≤ l ≤ ϱ`. Over the
position ball `Γ.positionsOfSize`, the squared modulus of the correlation above floor `l`, weighted
by `F.depthWeight l`, has integral at most the product of the costs `Γ.positionFloorIntegralBound` of the floors
times the squared L² norm of the kernel. -/
theorem Gauge.lintegral_weightedSquare_le (Γ : Gauge F) [F.groupMeasure.IsHaarMeasure]
    {k : T.G → T.G → ℂ} {d : T.G} {l : ℕ} (hK : F.IsPairingKernel j k d) (hjl : j ≤ l)
    (hl : l ≤ 𝔰.ϱ) :
    ∫⁻ x : T.G in Γ.positionsOfSize, ∫⁻ g : T.G, F.weightedSquare l k x g
        ∂descConv F.floorMeasure 0 (l + 1) ∂F.groupMeasure ≤
      (∏ a ∈ range 𝔰.ϱ, Γ.positionFloorIntegralBound a) *
        ∫⁻ g : T.G, ∫⁻ y : T.G, ‖k g y‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 ∂F.quotientMeasureFrom 0 := by
  -- Put `x = g⁻¹ ν y` with `ν` in the unipotent group of the first `l` floors. The modulus of the
  -- correlation does not depend on `ν`, and the weight has bounded integral over `ν`.
  have h_positions : MeasurableSet Γ.positionsOfSize := Γ.measurableSet_positionsOfSize
  have h_meas : Measurable ↿(Γ.cutSquare k l) := Γ.measurable_cutSquare hK l
  let ρ := F.cutSquareQuotientMeasure l
  have hρ : SFinite ρ := inferInstanceAs (SFinite (F.cutSquareTailMeasure _ _))
  obtain ⟨h_factor, h_mass⟩ := Γ.cutSquareQuotientMeasure_spec hK hjl hl.step
  grw [← h_mass, lintegral_lintegral_swap (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  gcongr with g
  suffices h_inner : ∀ y : T.G,
      ∫⁻ ν, Γ.positionsOfSize.indicator (F.weightedSquare l k · g) (g⁻¹ * (ν * y))
          ∂ascConv heisenbergMeasure l ≤
        (∏ a ∈ range l, Γ.climbConst a) * Γ.cutSquare k l g y by
    rw [← lintegral_indicator h_positions, ← lintegral_mul_left_eq_self _ g⁻¹, h_factor,
      lintegral_mconv_symm (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
    exact lintegral_mono h_inner
  intro y
  have h_bound : (∫⁻ ν, Γ.positionsOfSize.indicator (F.depthWeight l g) (g⁻¹ * (ν * y))
        ∂ascConv heisenbergMeasure l) * ‖F.partialCorrelation (l + 1) k g y‖ₑ ^ 2 ≤
      (∏ a ∈ range l, Γ.climbConst a) * Γ.cutSquare k l g y := by
    by_cases h_up : F.partialCorrelation (l + 1) k g y = 0
    · simp [h_up]
    by_cases h_closeMass : Γ.closeMass l g y = 0
    · -- Almost no `ν` has `g⁻¹ ν y` in `Γ.positionsOfSize`, so the integral of the weight vanishes.
      rw [lintegral_congr_of_ae_imp ((lintegral_eq_zero_iff (by fun_prop)).1 h_closeMass)
        (g := fun _ ↦ 0) (by simp +contextual)]
      simp
    · have h_near : F.IsNear l g := (hK.isNear_of_partialCorrelation_ne_zero h_up).anti l.le_succ
      rw [cutSquare, top_mul h_closeMass, top_inf_eq]
      grw [Γ.lintegral_depthWeight_le hl g y h_near]
      gcongr with a ha
      have ha_lt : a < 𝔰.ϱ := (mem_range.1 ha).trans_le hl
      rw [climbConst, ite_eq_left ha_lt]
  refine le_of_eq_of_le ?_ h_bound
  rw [← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_congr_of_ae_imp ae_ascConv_mem_unipotentBelow fun ν hν ↦ ?_
  simp [weightedSquare, hK.enorm_partialCorrelation_mul_of_mem_unipotentBelow hν, Set.indicator]

/-- **One frame.** Let `k` be a pairing kernel at floor `j ≤ ϱ`. Over the position ball
`Γ.positionsOfSize`, the integral of `F.weightedSquareIntegral j k` for `F.groupMeasure` is at most
`𝔰.n` = ϱ + 1 times the product of the costs `Γ.positionFloorIntegralBound l`, l < ϱ, times the squared L² norm of
`k` for `F.quotientMeasureFrom 0` in each variable. -/
theorem Gauge.lintegral_weightedSquareIntegral_le (Γ : Gauge F) [F.groupMeasure.IsHaarMeasure]
    {k : T.G → T.G → ℂ} {d : T.G} (hK : F.IsPairingKernel j k d) (hj : j ≤ 𝔰.ϱ) :
    ∫⁻ x : T.G in Γ.positionsOfSize, F.weightedSquareIntegral j k x ∂F.groupMeasure ≤
      𝔰.n * ((∏ l ∈ range 𝔰.ϱ, Γ.positionFloorIntegralBound l) *
        ∫⁻ g : T.G, ∫⁻ y : T.G, ‖k g y‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 ∂F.quotientMeasureFrom 0) :=
  lintegral_weightedSquareIntegral_le_of_lintegral_le hK hj fun hjl hl ↦
    Γ.lintegral_weightedSquare_le hK hjl hl

/-- Let `p`, `q` be sequences of units of the ring `A` of the place `P`, with modulus |·|, let
`j ≤ ϱ` and r_a = `𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1))`. In the product over a < j of |p_a q_a|^(r_a) (the
squared `F.headDensity`), |p_a|^(-(2 r_a + 1)) (the squared `F.floorModulus`) and
|p_a / q_a|^(r_a + 1), the powers of |p_a| cancel and |q_0 ⋯ q_(j-1)|⁻¹ is left. -/
lemma PlaceData.headDensity_sq_mul_eq_modulus (F : PlaceData ι T m) (p q : ℕ → Aˣ) (hj : j ≤ 𝔰.ϱ) :
    F.headDensity j p q ^ 2 * (∏ a ∈ range j, F.floorModulus a (p a)⁻¹) ^ 2 *
        ∏ a ∈ range j, P.modulus (p a / q a).val ^ (𝔰.k + 2 * (𝔰.ϱ - a)) =
      P.modulus (∏ a ∈ range j, q a)⁻¹.val := by
  rw [← Finset.prod_inv_distrib, Units.coe_prod, map_prod, headDensity, ← prod_pow, ← prod_pow,
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun a ha ↦ ?_
  rw [floorModulus]
  set r : ℕ := 𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)) with hr
  have h_exp : 𝔰.k + 2 * (𝔰.ϱ - a) = r + 1 := by grind
  have h_sqrt (z : ℝ≥0∞) : (z ^ (2⁻¹ : ℝ)) ^ 2 = z := rpow_inv_natCast_pow two_ne_zero z
  -- An identity of monomials in the units `p a`, `q a`: compare exponents additively.
  have h_units : (p a * q a) ^ r * (((p a)⁻¹ ^ r) ^ 2 * (p a)⁻¹) * (p a / q a) ^ (r + 1) =
      (q a)⁻¹ := by
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_pow, ofMul_inv, ofMul_div]
    module
  rw [h_exp, pow_right_comm, h_sqrt, mul_pow, h_sqrt, ← h_units]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]

/-- Let `W` be a cut Bessel function, j ≤ ϱ, 𝖬 = `F.groupMeasure` a Haar measure, `p` any sequence
of units, `q` a head of length `j` for the gauge `Γ`, and `S` a subset of the position ball of the
gauge `Γ'`. Let `f` have the gain `e` on `S`: f(x)² is at most e² times
`Γ.weightedSquareProduct j p q W x`, the product of the two second moments at x with its constants.
Then `F.headDensity j p q` times ∫_S f d𝖬 is at most e times the squared norm `F.pairingNormSq W` of
the correlation, times the product over l < ϱ of the `F.floorModulus l`,
`P.kernelBound ^ (card F.FreeIndex * 𝔰.ϱ)`, Λ^(1500000 n³ + 1) and Λ'^(25000 n²), where
Λ = `Γ.loss`, Λ' = `Γ'.loss` and n = ϱ + 1. -/
theorem Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq {p q : ℕ → Aˣ} {I : Type} [Fintype I]
    {W : T.G → EuclideanSpace ℂ I} (Γ Γ' : Gauge F) (hW_cut : F.IsCut W) (hj : j ≤ 𝔰.ϱ)
    [F.groupMeasure.IsHaarMeasure] (hq : Γ.IsHead j q) {S : Set T.G} {e : ℝ≥0∞} {f : T.G → ℝ≥0∞}
    (hS : S ⊆ Γ'.positionsOfSize)
    (h_point : ∀ x ∈ S, f x ^ 2 ≤ e ^ 2 * Γ.weightedSquareProduct j p q W x) :
    F.headDensity j p q * ∫⁻ x : T.G in S, f x ∂F.groupMeasure ≤
      e * (∏ l ∈ range 𝔰.ϱ, F.floorModulus l) * P.kernelBound ^ (card F.FreeIndex * 𝔰.ϱ) *
        Γ.loss ^ (1500000 * 𝔰.n ^ 3) * Γ'.loss ^ (25000 * 𝔰.n ^ 2) * F.pairingNormSq W *
          Γ.loss := by
  -- Square both sides. Cauchy–Schwarz splits the integral into two integrals of
  -- `weightedSquareIntegral`, which `Gauge.lintegral_weightedSquareIntegral_le` bounds by
  -- `pairingNormSq W`, the second up to the modulus `J` of left translation by `weylRatio j p q`.
  let D : ℝ≥0∞ := (∏ a ∈ range j, F.floorModulus a (p a)⁻¹) ^ 2
  let J : ℝ≥0∞ := ∏ a ∈ range j, P.modulus (p a / q a).val ^ (𝔰.k + 2 * (𝔰.ϱ - a))
  let V : ℝ≥0∞ := ∏ l ∈ range 𝔰.ϱ, Γ'.positionFloorIntegralBound l
  have h_mod : F.headDensity j p q ^ 2 * D * J ≤ Γ.loss ^ 2 :=
    (F.headDensity_sq_mul_eq_modulus p q hj).trans_le
      (Γ.modulus_le 2 _ (Γ.mem_ofSize_mono (hq j le_rfl)))
  have ker₁ : F.IsPairingKernel 0 (frameCorrelation W 1) 1 :=
    Γ.isPairingKernel_frameCorrelation_one hW_cut 0
  have ker₂ : F.IsPairingKernel j (frameCorrelation W (weylRatio j p q)) (weylRatio j p q) :=
    Γ.isPairingKernel_frameCorrelation hW_cut j p q
  have hW_meas : StronglyMeasurable W := hW_cut.stronglyMeasurable
  let N₁ : T.G → ℝ≥0∞ := F.weightedSquareIntegral 0 (frameCorrelation W 1)
  let N₂ : T.G → ℝ≥0∞ := F.weightedSquareIntegral j (frameCorrelation W (weylRatio j p q))
  let E₁ : ℝ≥0∞ := ∫⁻ x in Γ'.positionsOfSize, N₁ x ∂F.groupMeasure
  let E₂ : ℝ≥0∞ := ∫⁻ x in Γ'.positionsOfSize, N₂ x ∂F.groupMeasure
  have h_cs : (∫⁻ x in S, f x ∂F.groupMeasure) ^ 2 ≤
      e ^ 2 * (D * Γ.allFloorsLossBound ^ 3 * E₁) * E₂ := by
    -- Bound `f`, which need not be measurable, by a square root; then enlarge `S`.
    let u : T.G → ℝ≥0∞ := fun x ↦ (e ^ 2 * Γ.weightedSquareProduct j p q W x) ^ (2⁻¹ : ℝ)
    have hu_meas : Measurable u := by fun_prop [weightedSquareProduct, weightedSquareIntegral]
    have hN₁ : Measurable N₁ := by fun_prop [weightedSquareIntegral]
    have hN₂ : Measurable N₂ := by fun_prop [weightedSquareIntegral]
    have hf_le (x : T.G) (hx : x ∈ S) : f x ≤ u x :=
      (le_rpow_inv_iff two_pos).2 (mod_cast h_point x hx)
    have hu_sq (x : T.G) : u x ^ 2 ≤ e ^ 2 * (D * Γ.allFloorsLossBound ^ 3 * N₁ x) * N₂ x :=
      (rpow_inv_natCast_pow two_ne_zero _).trans_le
        (by rw [weightedSquareProduct, mul_assoc (e ^ 2)])
    calc (∫⁻ x in S, f x ∂F.groupMeasure) ^ 2
        ≤ (∫⁻ x in Γ'.positionsOfSize, u x ∂F.groupMeasure) ^ 2 := by
          grw [setLIntegral_mono hu_meas hf_le, lintegral_mono_set hS]
      _ ≤ (∫⁻ x in Γ'.positionsOfSize, e ^ 2 * (D * Γ.allFloorsLossBound ^ 3 * N₁ x) ∂F.groupMeasure) *
            E₂ :=
          sq_lintegral_le (by fun_prop) (by fun_prop) hu_sq
      _ = e ^ 2 * (D * Γ.allFloorsLossBound ^ 3 * E₁) * E₂ := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ hN₁]
  have hE₁ : E₁ ≤ 𝔰.n * (V * F.pairingNormSq W) := by
    simpa only [V, PlaceData.pairingNormSq, frameCorrelation, one_mul] using
      Γ'.lintegral_weightedSquareIntegral_le ker₁ zero_le
  have hE₂ : E₂ ≤ 𝔰.n * (V * (J * F.pairingNormSq W)) := by
    -- Left translation by `weylRatio j p q` multiplies the inner integral by `J`.
    have h_translate (g : T.G) :
        ∫⁻ y, ‖⟪W g, W (weylRatio j p q * y)⟫_ℂ‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 =
          J * ∫⁻ y, ‖⟪W g, W y⟫_ℂ‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 :=
      lintegral_weylRatio_mul (Φ := fun y ↦ ‖⟪W g, W y⟫_ℂ‖ₑ ^ 2) hj (by fun_prop)
    rw [PlaceData.pairingNormSq, ← lintegral_const_mul J (by fun_prop),
      ← lintegral_congr h_translate]
    exact Γ'.lintegral_weightedSquareIntegral_le ker₂ hj
  have h_rank : (𝔰.n : ℝ≥0∞) ≤ Γ'.loss ^ 𝔰.n := by
    grw [← Γ'.two_le_loss]
    exact_mod_cast 𝔰.n.lt_two_pow_self.le
  let C : ℝ≥0∞ :=
    (∏ l ∈ range 𝔰.ϱ, F.floorModulus l) * P.kernelBound ^ (card F.FreeIndex * 𝔰.ϱ)
  have h_floors : Γ'.loss ^ 𝔰.n * V ≤ C * Γ'.loss ^ (25000 * 𝔰.n ^ 2) := by
    have h_exp : 𝔰.n + 4900 * 𝔰.n * 𝔰.ϱ ≤ 25000 * 𝔰.n ^ 2 := by nlinarith
    grw [← pow_le_pow_right₀ Γ'.one_le_loss h_exp]
    simp only [C, V, positionFloorIntegralBound, prod_mul_distrib, prod_const, card_range,
      ← pow_mul, pow_add]
    exact le_of_eq (by ring)
  -- It remains to collect the constants; `h_rank` and `h_floors` bound those that come from `Γ'`.
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow]
  calc F.headDensity j p q ^ 2 * (∫⁻ x in S, f x ∂F.groupMeasure) ^ 2
      ≤ F.headDensity j p q ^ 2 *
          (e ^ 2 * (D * Γ.allFloorsLossBound ^ 3 * (𝔰.n * (V * F.pairingNormSq W))) *
            (𝔰.n * (V * (J * F.pairingNormSq W)))) := by grw [h_cs, hE₁, hE₂]
    _ = F.headDensity j p q ^ 2 * D * J * e ^ 2 * Γ.allFloorsLossBound ^ 3 * (𝔰.n * V) ^ 2 *
          F.pairingNormSq W ^ 2 := by ring
    _ ≤ Γ.loss ^ 2 * e ^ 2 * Γ.allFloorsLossBound ^ 3 * (C * Γ'.loss ^ (25000 * 𝔰.n ^ 2)) ^ 2 *
          F.pairingNormSq W ^ 2 := by grw [h_mod, h_rank, h_floors]
    _ = _ := by
      simp only [C, allFloorsLossBound]
      ring

end PoincareMap.Floors

end
