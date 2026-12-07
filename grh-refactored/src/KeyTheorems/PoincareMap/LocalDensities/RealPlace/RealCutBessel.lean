module

public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.RealPlaceHaarComparison
public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.RealPlaceCoordinateVolumes
public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.RealPlaceGauge
public import KeyTheorems.PoincareMap.LocalDensities.Places.FrameDepth
public import KeyTheorems.PoincareMap.Abstract.SieveSystem
public import KeyTheorems.PoincareMap.RealPlace.Orthonormality
public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.DualLengths
public import KeyTheorems.PoincareMap.LocalDensities.Places.Shells
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups

/-!
# Cut Bessel functions and position shells at a real place

The cut of a normalized Bessel function and the real-place gauge
control the support of its floor forms. The position balls and their
dyadic shells exhaust the group.

## Relation to the literature

Source: new. Cut Bessel functions and position shells at a real place for the Poincaré map estimate,
shown for this proof.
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

/-! ### Cut Bessel functions and their gauges -/

/-- `F` is the cut of the normalised Bessel function `F₀` of irreducible type `rep`: the two form a
cut pair (`PoincareMap.IsCutPair`) with base `b` and decay rate `f`, and the box radius `ρ`, the exponent
`s` and `b` satisfy the numerical hypotheses `PoincareMap.Floors.RealPlaceSizes`. -/
structure IsCutBessel (F : C(𝔰.G₁, EuclideanSpace ℂ I))
    (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* Matrix.unitaryGroup I ℂ) (ρ : ℝ) (s : ℕ) (b : ℝ)
    (F₀ : C(𝔰.G₁, EuclideanSpace ℂ I)) (f : ℕ) : Prop extends
    IsCutPair b f rep (FullOrCut.select F₀ F), RealPlaceSizes 𝔰 ρ s b where
  /-- Every matrix that commutes with all `rep h` is scalar. -/
  irreducible (M : Matrix I I ℂ) :
    (∀ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), Commute M (rep h : Matrix I I ℂ)) →
      M ∈ Set.range (Matrix.scalar I)

/-- The position ball at scale `T`: the entries of `x - 1` have modulus at most
`T ^ relativePositionSizeExponent 𝔰`. -/
def positionBall (𝔰 : Shape) (T : ℝ) : Set 𝔰.G₁ :=
  {x | ∀ a c : 𝔰.BesselIndex, ‖(x.val.val - 1) a c‖ ≤ T ^ (relativePositionSizeExponent 𝔰)}

lemma measurableSet_positionBall (T : ℝ) : MeasurableSet (positionBall 𝔰 T) := by
  simp only [positionBall, Set.ofPred_forall]
  exact .iInter fun a ↦ .iInter fun c ↦ measurableSet_le (by fun_prop) measurable_const

/-- The shell of height `2 ^ i`: the positions `x` for which `2 ^ i` is the least of `1, 2, 4, …`
that bounds the moduli of the entries of `x - 1`. -/
def dyadicShell (𝔰 : Shape) (i : ℕ) : Set 𝔰.G₁ :=
  {x | IsLeast {l : ℕ | ∀ a c : 𝔰.BesselIndex, ‖(x.val.val - 1) a c‖ ≤ 2 ^ l} i}

/-- The index from `exists_mem_dyadicShell` is the ceiling base-two logarithm of
the largest rounded-up modulus of an entry of `x - 1`. -/
def dyadicShellIndex (x : 𝔰.G₁) : ℕ :=
  Nat.clog 2 (univ.sup fun a : 𝔰.BesselIndex ↦
    univ.sup fun c : 𝔰.BesselIndex ↦ ⌈‖(x.val.val - 1) a c‖⌉₊)

/-- Membership and minimality for the explicit index from `exists_mem_dyadicShell`. -/
lemma mem_dyadicShell_index (x : 𝔰.G₁) : x ∈ dyadicShell 𝔰 (dyadicShellIndex x) := by
  have bounds (l : ℕ) : dyadicShellIndex x ≤ l ↔
      ∀ a c : 𝔰.BesselIndex, ‖(x.val.val - 1) a c‖ ≤ 2 ^ l := by
    simp [dyadicShellIndex, Nat.clog_le_iff_le_pow (by decide : 1 < 2), Finset.sup_le_iff,
      Nat.ceil_le]
  exact ⟨(bounds _).1 le_rfl, fun l hl ↦ (bounds l).2 hl⟩

/-- A position `x` in the dyadic shell `dyadicShell 𝔰 i` of height `2 ^ i` is not in
`positionBall 𝔰 T` for a scale `T ≥ 1` with `2 * T ^ (relativePositionSizeExponent 𝔰) ≤ 2 ^ i`. -/
lemma notMem_positionBall_of_mem_dyadicShell {i : ℕ} {x : 𝔰.G₁} (hx : x ∈ dyadicShell 𝔰 i)
    {T : ℝ} (one_le_T : 1 ≤ T) (h_half : 2 * T ^ (relativePositionSizeExponent 𝔰) ≤ 2 ^ i) :
    x ∉ positionBall 𝔰 T := by
  intro h_close
  obtain ⟨-, h_least⟩ := hx
  cases i with
  | zero => linarith [one_le_pow₀ one_le_T (n := relativePositionSizeExponent 𝔰)]
  | succ i =>
    -- `2 ^ i` would bound the entries of `x - 1`, against the minimality of `i + 1`.
    have pow_le : T ^ (relativePositionSizeExponent 𝔰) ≤ 2 ^ i := by linarith [pow_succ' (2 : ℝ) i]
    exact i.not_succ_le_self (h_least fun a c ↦ (h_close a c).trans pow_le)

namespace IsCutBessel

/-- The normalising constant vol U(k) / vol U(r) / (λ · card I)² of the forms, where k = card κ, r
is the rank of the group and λ = `PoincareMap.Floors.RealPlaceSizes.haarRatio` is the ratio of the two Haar
measures. -/
def formConst (hF : IsCutBessel F rep ρ s b F₀ f) : ℝ :=
  volU 𝔰.k / volU 𝔰.r / (hF.haarRatio.toReal * card I) ^ 2

section

/-- A cut Bessel function `F` is cut for the place datum at ℂ: it is a Bessel function of frequency
`1` and vanishes off the translates of the box `‖x‖ ≤ ρ` by the Bessel unipotent group. -/
lemma isCut_complexData (hF : IsCutBessel F rep ρ s b F₀ f) : hF.complexData.IsCut F := by
  have h_bes : IsBesselFunction rep F := hF.isBesselFunction .cut
  refine ⟨⟨h_bes.toIsBoundedMeasurable, by simpa using h_bes.map_unipotent_mul⟩,
    fun {x} hx ↦ ?_⟩
  have h_size : besselLength x ≤ ρ := hF.rho_eq.ge.trans' (hF.inCut_of_ne_zero x hx)
  exact RealPlace.exists_norm_le_of_besselLength_le h_size

/-- For the gauge of size `L`, a number has size `i` if its modulus is at most `L ^ i`. -/
lemma mem_ofSize_gauge (hF : IsCutBessel F rep ρ s b F₀ f) (hL : ρ ≤ L) {i : ℕ} {z : ℂ} :
    z ∈ (hF.gauge hL).ofSize i ↔ ‖z‖ ≤ L ^ i :=
  Iff.rfl

/-- For the gauge of size `L`, the list `p` is a head of length `j` if the products of its first
`l ≤ j` entries have inverse modulus at most `L`. -/
lemma isHead_gauge_iff (hF : IsCutBessel F rep ρ s b F₀ f) (hL : ρ ≤ L) :
    (hF.gauge hL).IsHead j p ↔ ∀ l ≤ j, ‖(∏ a ∈ range l, p a).val‖⁻¹ ≤ L := by
  simp only [IsHead, hF.mem_ofSize_gauge, Units.val_inv_eq_inv_val, norm_inv, pow_one]

/-- The exponent `s` is at least `10 ^ 10 * 𝔰.n ^ 4`, since the hypotheses carried by `hF` give
`s + 3 𝔰.n + 6 ≥ 𝔰.n ^ 7` and `𝔰.n > 10 ^ 8`. -/
lemma mul_pow_four_le_s (hF : IsCutBessel F rep ρ s b F₀ f) : 10 ^ 10 * 𝔰.n ^ 4 ≤ s := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 𝔰.k = 𝔰.n ^ 7 + K := exists_add_of_le hF.pow_seven_le_k
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 𝔰.ϱ = 10 ^ 8 + N := exists_add_of_le hF.ten_pow_le_varrho
  simp only [hF.k_eq, Shape.n, hN] at hK ⊢
  lia

/-- The exponent in the weight of the place datum at ℂ is `s`, since `k = s + 3 n + 6`. -/
lemma volumeExponent_eq (hF : IsCutBessel F rep ρ s b F₀ f) :
    hF.complexData.volumeExponent = s := by
  simp [PlaceData.volumeExponent, PlaceData.blockRank, hF.k_eq]

end

/-- If `1 ≤ L` and `L ^ K ≤ B`, then `max L x ^ K ≤ B * max 1 x ^ K`: replacing `L` by `max L x`
costs at most the factor `max 1 x ^ K`. -/
lemma max_pow_le_mul_max_one_pow {K : ℕ} {L B x : ℝ} (hB : L ^ K ≤ B) (hL : 1 ≤ L) :
    max L x ^ K ≤ B * max 1 x ^ K := by
  have h_max : max L x ≤ L * max 1 x :=
    max_le (le_mul_of_one_le_right (by positivity) (le_max_left 1 x))
      ((le_max_right 1 x).trans (le_mul_of_one_le_left (by positivity) hL))
  grw [h_max, mul_pow, hB]

/-- If the product δ of the first `j + 1` entries of `p` has modulus at most `R`, the weight
`PoincareMap.headWeight` gains the factor `max 1 ‖δ‖⁻¹ ^ K` from length `j` to length `j + 1`. -/
lemma headWeight_succ_of_le {R : ℝ} (K : ℕ) (h_le : ‖(∏ a ∈ range (j + 1), p a).val‖ ≤ R) :
    headWeight R K (j + 1) p =
      headWeight R K j p * max 1 ‖(∏ a ∈ range (j + 1), p a).val‖⁻¹ ^ K := by
  rw [Units.coe_prod] at h_le ⊢
  rw [headWeight, prod_range_succ, ite_eq_left h_le, headWeight]

/-- The radius obtained by adjoining the inverse norms of the two head products at each step. -/
def headGaugeRadius (ρ : ℝ) (p q : ℕ → ℂˣ) : ℕ → ℝ
  | 0 => ρ
  | j + 1 => max (max (headGaugeRadius ρ p q j) ‖(∏ a ∈ range (j + 1), p a).val‖⁻¹)
      ‖(∏ a ∈ range (j + 1), q a).val‖⁻¹

/-- The radius of the head gauge is at least the original radius. -/
lemma le_headGaugeRadius (ρ : ℝ) (p q : ℕ → ℂˣ) (j : ℕ) :
    ρ ≤ headGaugeRadius ρ p q j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact ih.trans ((le_max_left _ _).trans (le_max_left _ _))

/-- For a cut Bessel function `F` of box radius ρ and lists p, q there is L ≥ ρ such that (a) p and
q are heads of length j for the gauge of size L: the products of their first l terms, l ≤ j, have
inverse modulus at most L; (b) L ^ K ≤ ρ ^ K times the weights `PoincareMap.headWeight` R K j of p and q,
for every R that bounds the moduli of these products. -/
lemma headGaugeRadius_spec (hF : IsCutBessel F rep ρ s b F₀ f) (j : ℕ) (p q : ℕ → ℂˣ) (K : ℕ) :
    let L := headGaugeRadius ρ p q j
    (hF.gauge (le_headGaugeRadius ρ p q j)).IsHead j p ∧
      (hF.gauge (le_headGaugeRadius ρ p q j)).IsHead j q ∧
      ∀ R : ℝ, (∀ l ≤ j, ‖(∏ a ∈ range l, p a).val‖ ≤ R ∧ ‖(∏ a ∈ range l, q a).val‖ ≤ R) →
        L ^ K ≤ ρ ^ K * (headWeight R K j p * headWeight R K j q) := by
  -- Induction on `j`: `L` is the largest of `ρ` and the inverse norms of the partial products.
  -- Each step enlarges `L` once for `p` and once for `q` (`max_pow_le_mul_max_one_pow`).
  have one_le_ρ : 1 ≤ ρ := by linarith [hF.four_le]
  simp only [hF.isHead_gauge_iff]
  induction j with
  | zero => exact ⟨by simpa [headGaugeRadius], by simpa [headGaugeRadius],
      fun R _ ↦ by simp [headGaugeRadius, headWeight]⟩
  | succ j ih =>
    let L := headGaugeRadius ρ p q j
    have hL : ρ ≤ L := le_headGaugeRadius ρ p q j
    obtain ⟨head_p, head_q, h_weight⟩ := ih
    let x : ℂˣ := ∏ a ∈ range (j + 1), p a
    let y : ℂˣ := ∏ a ∈ range (j + 1), q a
    let L' : ℝ := max (max L ‖x.val‖⁻¹) ‖y.val‖⁻¹
    have L_le : L ≤ L' := le_max_of_le_left (le_max_left ..)
    have head_p' : ∀ l ≤ j + 1, ‖(∏ a ∈ range l, p a).val‖⁻¹ ≤ L' := by grind
    have head_q' : ∀ l ≤ j + 1, ‖(∏ a ∈ range l, q a).val‖⁻¹ ≤ L' := by grind
    refine ⟨head_p', head_q', fun R h_le ↦ ?_⟩
    have ⟨hx, hy⟩ : ‖x.val‖ ≤ R ∧ ‖y.val‖ ≤ R := h_le (j + 1) le_rfl
    have one_le_L : 1 ≤ L := one_le_ρ.trans hL
    let B : ℝ := ρ ^ K * (headWeight R K j p * headWeight R K j q)
    have step_x : max L ‖x.val‖⁻¹ ^ K ≤ B * max 1 ‖x.val‖⁻¹ ^ K :=
      max_pow_le_mul_max_one_pow (h_weight R fun l hl ↦ h_le l (by lia)) one_le_L
    calc L' ^ K ≤ B * max 1 ‖x.val‖⁻¹ ^ K * max 1 ‖y.val‖⁻¹ ^ K :=
          max_pow_le_mul_max_one_pow step_x (le_max_of_le_left one_le_L)
      _ = ρ ^ K * (headWeight R K (j + 1) p * headWeight R K (j + 1) q) := by
        rw [headWeight_succ_of_le K hx, headWeight_succ_of_le K hy]
        ring

/-- For a cut Bessel function `F`, the integral `pairingNormSq` of `|⟪F x, F y⟫| ^ 2` over two
points of the quotient by the Bessel unipotent group is at most λ² · card I, where λ = `haarRatio`
is the ratio of the two Haar measures. -/
lemma pairingNormSq_le [Nonempty I] (hF : IsCutBessel F rep ρ s b F₀ f) :
    hF.complexData.pairingNormSq F ≤ hF.haarRatio ^ 2 * card I := by
  -- The integral over `y` is at most `haarRatio * ‖F x‖ ^ 2`, as `∫ F ⊗ F^* ≤ 1` on the quotient.
  have h_cut : hF.complexData.IsCut F := hF.isCut_complexData
  have h_meas : Measurable fun g : 𝔰.G₁ ↦ ‖F g‖ₑ ^ 2 := h_cut.stronglyMeasurable.enorm.pow_const 2
  have h_inv : besselU.FixesLeft fun g : 𝔰.G₁ ↦ ‖F g‖ₑ ^ 2 := fun u hu g ↦ by
    simp [h_cut.map_unipotent_mul u hu, enorm_smul, ← ofReal_norm (wave _)]
  set μ : Measure 𝔰.G₁ := hF.complexData.quotientMeasureFrom 0
  -- `h_unfold` turns integrals of invariant functions against `quotientMeasureFrom 0` into
  -- `haarRatio` times integrals over the quotient.
  obtain ⟨-, -, h_unfold, -⟩ := hF.haarRatio_ne_zero_and_groupMeasure_eq_smul
  have h_norm : ∫⁻ g, ‖F g‖ₑ ^ 2 ∂μ ≤ hF.haarRatio * card I := by
    have h_quot : ∫⁻ g, ‖F g‖ₑ ^ 2 ∂besselQuotMeasure ≤ card I := hF.lintegral_sq_cut_le
    grw [h_unfold _ h_meas h_inv, h_quot]
  have h_inner (v : EuclideanSpace ℂ I) :
      ∫⁻ y, ‖inner ℂ v (F y)‖ₑ ^ 2 ∂μ ≤ hF.haarRatio * ‖v‖ₑ ^ 2 := by
    have h_meas_inner : Measurable fun y : 𝔰.G₁ ↦ ‖inner ℂ v (F y)‖ₑ ^ 2 := by fun_prop
    have h_inv_inner : besselU.FixesLeft fun y : 𝔰.G₁ ↦ ‖inner ℂ v (F y)‖ₑ ^ 2 := fun u hu g ↦ by
      simp [h_cut.map_unipotent_mul u hu, enorm_mul, ← ofReal_norm (wave _)]
    have h_quot : ∫⁻ y, ‖inner ℂ v (F y)‖ₑ ^ 2 ∂besselQuotMeasure ≤ ‖v‖ₑ ^ 2 :=
      hF.toIsCutPair.lintegral_sq_inner_cut_le hF.irreducible v
    grw [h_unfold _ h_meas_inner h_inv_inner, h_quot]
  calc hF.complexData.pairingNormSq F ≤ ∫⁻ x, hF.haarRatio * ‖F x‖ₑ ^ 2 ∂μ :=
        lintegral_mono fun x ↦ h_inner (F x)
    _ = hF.haarRatio * ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ := lintegral_const_mul _ h_meas
    _ ≤ hF.haarRatio ^ 2 * card I := by grw [h_norm, sq, mul_assoc]

/-! ### Support of the forms -/

/-- Support: let `F` be a cut Bessel function and `l ≤ j ≤ ϱ`. If the product of the first `l`
entries of `p` or of `q` has modulus above `ρ ^ (9 n)`, then the majorant `formMajorant` of the form
of floor `j`, in which both correlations are replaced by their moduli, vanishes at every
position `x`. -/
lemma formMajorant_eq_zero_of_lt (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {l : ℕ}
    (hl : l ≤ j) (h_big : ρ ^ (9 * 𝔰.n) < ‖(∏ a ∈ range l, p a).val‖ ∨
      ρ ^ (9 * 𝔰.n) < ‖(∏ a ∈ range l, q a).val‖) (x : 𝔰.G₁) :
    hF.complexData.formMajorant j p q F x = 0 := by
  -- An active point `y` (`IsActive`) would bound the products of the entries of both lists
  -- (`head_products_mem_ofSize`). There are none, so `formMajorant_sq_le` holds with the gain `0`.
  have h_cut : hF.complexData.IsCut F := hF.isCut_complexData
  let L := headGaugeRadius ρ p q j
  have hL : ρ ≤ L := le_headGaugeRadius ρ p q j
  obtain ⟨hp, -⟩ := hF.headGaugeRadius_spec j p q 0
  have h_small {r : ℕ → ℂˣ} {y : 𝔰.G₁} (hy : F y ≠ 0)
      (h_near : hF.complexData.IsNear j ((FloorGroups.weylElem j r)⁻¹ * y)) :
      ‖(∏ a ∈ range l, r a).val‖ ≤ ρ ^ (9 * 𝔰.n) := by
    obtain ⟨u, hu⟩ : hF.complexData.IsNear j y := h_cut.isNear_of_ne_zero hy
    exact (hF.mem_ofSize_gauge le_rfl).1
      (head_products_mem_ofSize (hF.gauge le_rfl).hasMatrixSize_boxSet hj h_near hu l hl)
  have no_active (y : 𝔰.G₁) : ¬ hF.complexData.IsActive j p q F x y := by
    rintro ⟨hy, near_p, near_q⟩
    rcases h_big with big_p | big_q
    · exact big_p.not_ge (h_small (fun h ↦ hy (by simp [h])) near_p)
    · exact big_q.not_ge (h_small (fun h ↦ hy (by simp [h])) near_q)
  have h_sq : hF.complexData.formMajorant j p q F x ^ 2 ≤
      0 ^ hF.complexData.volumeExponent * ∞ ^ 2 * (hF.gauge hL).weightedSquareProduct j p q F x :=
    formMajorant_sq_le (hF.gauge hL) h_cut hj hp (Set.mem_univ x) (fun _ ↦ le_top) le_top
      fun _ y h_active ↦ (no_active y h_active).elim
  simpa [hF.volumeExponent_eq, hF.mul_cube_lt_s.ne_zero] using h_sq

/-- Let `F` be a cut Bessel function (`hF`) and `l ≤ j ≤ 𝔰.ϱ`. If the product of the first `l`
entries of `p` or of `q` has modulus above `ρ ^ (9 * 𝔰.n)`, then the form `floorForm j p q F ω` of
floor `j` at the place datum `hF.complexData` is zero. This holds for every weight `ω` with
`‖ω x‖ ≤ 1` for all `x`. -/
lemma floorForm_eq_zero_of_lt (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {l : ℕ}
    (hl : l ≤ j) (h_big : ρ ^ (9 * 𝔰.n) < ‖(∏ a ∈ range l, p a).val‖ ∨
      ρ ^ (9 * 𝔰.n) < ‖(∏ a ∈ range l, q a).val‖) {ω : 𝔰.G₁ → ℂ} (hω : ∀ x : 𝔰.G₁, ‖ω x‖ ≤ 1) :
    hF.complexData.floorForm j p q F ω = 0 := by
  have h_modulus (x : 𝔰.G₁) : hF.complexData.formIntegrandL1Norm j p q F x ω = 0 :=
    le_zero_iff.1 ((hF.isCut_complexData.formIntegrandL1Norm_le_formMajorant hω).trans_eq
      (hF.formMajorant_eq_zero_of_lt hj hl h_big x))
  have h_le : ‖hF.complexData.floorForm j p q F ω‖ₑ ≤ hF.complexData.headDensity j p q *
      ∫⁻ x, hF.complexData.formIntegrandL1Norm j p q F x ω ∂hF.complexData.groupMeasure :=
    enorm_floorForm_le ω
  simpa [h_modulus] using h_le

end IsCutBessel

end ComplexShells

end PoincareMap.Floors

end
