module

public import KeyTheorems.PoincareMap.RealPlace.OpenCell.OpenCellHaarBounds
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups

/-!
# A Sobolev bound in Gram-section coordinates

The real and imaginary entries of the Gram matrix parametrize a neighbourhood of
the section. The derivative of this parametrization controls the Sobolev bound.

## Relation to the literature

Source: undetermined.
-/

open Analysis DiscreteSeries MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

section SobolevCell

open Complex ComplexOrder Set Metric Function Fintype Matrix MeasureTheory Subgroup Norms.L2Operator
  Real

/-- The index set of the real coordinates on the complex matrices of size `ϱ + 1`: the index
`(0, a, b)` stands for the real part of the entry `(a, b)`, and `(1, a, b)` for its imaginary
part. The name `FrameMatrixRealEntryIndex` distinguishes this index of matrix entries from
coordinates of frame vectors (`FrameCoord` is the former name). -/
abbrev MatrixAlgebra.Shape.FrameMatrixRealEntryIndex (𝔰 : Shape) : Type :=
  Fin 2 × Fin (𝔰.ϱ + 1) × Fin (𝔰.ϱ + 1)

/-- The positions `(a, b)` of the entries of a matrix in `G₁`; they index the matrix units. -/
abbrev MatrixAlgebra.Shape.EntryIndex (𝔰 : Shape) : Type := 𝔰.BesselIndex × 𝔰.BesselIndex

/-- The product of the Haar measures of `U(κ)` and `𝖴⁰ = besselU0`, times the constant
`openCellConst * c ^ (|κ| - 1)`. The constant is the lower bound of `lintegral_gramSection_le` for
the density of Haar measure of `G₁`, in the coordinates of the open cell, at a matrix `Z` with
`gramDiscReal Z = c`. The name `scaledFixerProductHaar` specifies the factor and Haar product
in the measure formerly called `fixerMeasure`. -/
noncomputable def MatrixAlgebra.Shape.scaledFixerProductHaar (𝔰 : Shape) (c : ℝ) :
    Measure (U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0) :=
  ENNReal.ofReal (𝔰.openCellConst * c ^ (𝔰.k - 1)) • volume.prod 𝔰.besselHaar₀

instance (𝔰 : MatrixAlgebra.Shape) (c : ℝ) : SFinite (𝔰.scaledFixerProductHaar c) :=
  inferInstanceAs (SFinite (_ • _))

/-- The pairs `(h, u)` in `U(κ) × 𝖴⁰`, `𝖴⁰ = besselU0`, such that `u` has operator norm at most
`R`. -/
def MatrixAlgebra.Shape.fixerBall (𝔰 : Shape) (R : ℝ) :
    Set (U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0) :=
  {ω | ‖(ω.2 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ R}

lemma MatrixAlgebra.Shape.mem_fixerBall {𝔰 : Shape} {R : ℝ}
    {ω : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0} :
    ω ∈ 𝔰.fixerBall R ↔ ‖(ω.2 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ R :=
  Iff.rfl

lemma MatrixAlgebra.Shape.measurableSet_fixerBall (𝔰 : Shape) (R : ℝ) : MeasurableSet (𝔰.fixerBall R) :=
  measurableSet_le (by fun_prop) measurable_const

/-- The standard real coordinates `x` give the complex frame matrix with entry
`x (0, a, b) + x (1, a, b) * I` at `(a, b)`. -/
noncomputable def PoincareMap.RealPlace.frameCoordinates (𝔰 : Shape) :
    (𝔰.FrameMatrixRealEntryIndex → ℝ) ≃L[ℝ] 𝔰.FrameMatrix :=
  (basisOneI.smulTower (A := 𝔰.FrameMatrix)
      (stdBasis ℂ (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)))).equivFun.symm.toContinuousLinearEquiv

lemma PoincareMap.RealPlace.frameCoordinates_apply {𝔰 : Shape}
    (x : 𝔰.FrameMatrixRealEntryIndex → ℝ) (a b : Fin (𝔰.ϱ + 1)) :
    frameCoordinates 𝔰 x a b = x (0, a, b) + x (1, a, b) * I := by
  simp [frameCoordinates, ite_and, sum_prod_type, stdBasis_eq_single, Matrix.sum_apply,
    single_apply]

/-- The complex matrices of size `ϱ + 1` have real linear coordinates `e` such that `x ↦ Z + e x`
preserves Lebesgue measure and the operator norm of `e x` is at most `2 (ϱ + 1) ^ 2` times the
supremum norm of `x`. -/
lemma PoincareMap.RealPlace.frameCoordinates_spec {𝔰 : Shape} (Z : 𝔰.FrameMatrix) :
    let e := frameCoordinates 𝔰
    MeasurePreserving (fun x : 𝔰.FrameMatrixRealEntryIndex → ℝ ↦ Z + e x) ∧
      ∀ x : 𝔰.FrameMatrixRealEntryIndex → ℝ, ‖e x‖ ≤ 2 * (𝔰.ϱ + 1) ^ 2 * ‖x‖ := by
  let e := frameCoordinates 𝔰
  -- The map `e` matches the sums of squares, so it matches the volumes.
  have h_vol : MeasurePreserving e := HasGaussianIntegral.measurePreserving e.toLinearEquiv
    fun x ↦ show ∑ a, ∑ b, ‖e x a b‖ ^ 2 = ∑ i, x i ^ 2 by
      simp [e, frameCoordinates_apply, sum_prod_type, ← sq, RCLike.norm_sq_eq_def, Finset.sum_add_distrib]
  refine ⟨h_vol.add_left volume Z, fun x ↦ ?_⟩
  have entry_le (a b : Fin (𝔰.ϱ + 1)) : ‖e x a b‖ ≤ 2 * ‖x‖ := by
    dsimp only [e]
    grw [frameCoordinates_apply, norm_add_le, norm_mul, norm_I, mul_one, norm_real, norm_real,
      norm_le_pi_norm, norm_le_pi_norm, two_mul]
  grw [l2_opNorm_le_of_apply entry_le, Fintype.card_fin, Nat.cast_succ]
  linarith

/-- The logarithmic derivative of the Gram section multiplied by `k`, evaluated at `Z`
in the direction `Z'`. -/
noncomputable def PoincareMap.RealPlace.gramSectionMulLogDeriv {𝔰 : Shape}
    (Z Z' : 𝔰.FrameMatrix) (k : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ :=
  ((gramSection Z * k : 𝔰.G₁)⁻¹ : 𝔰.G₁) *
    (fderiv ℝ (fun Y : 𝔰.FrameMatrix ↦ gramSectionMatrixOfPair Y Yᴴ) Z Z' * k)

/-- Along a curve through the open cell, the derivative of the Gram section multiplied by `k`
is the group element times its logarithmic derivative. -/
lemma PoincareMap.RealPlace.hasDerivAt_gramSection_mul {𝔰 : Shape} {t : ℝ}
    {p : ℝ → 𝔰.FrameMatrix} {p' : 𝔰.FrameMatrix}
    (hp : HasDerivAt p p' t) (h_open : p t ∈ 𝔰.openCell) (k : 𝔰.G₁) :
    HasDerivAt
      (fun s : ℝ ↦ ((gramSection (p s) * k : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ))
      ((gramSection (p t) * k : 𝔰.G₁) * gramSectionMulLogDeriv (p t) p' k) t := by
  have h_section :
      HasFDerivAt (fun Z ↦ ↑(gramSection Z))
        (fderiv ℝ (fun Z ↦ gramSectionMatrixOfPair Z Zᴴ) (p t)) (p t) :=
    (differentiableAt_gramSectionMatrixOfPair h_open).hasFDerivAt.congr_of_eventuallyEq
      (gramSection_eventuallyEq h_open)
  exact ((h_section.comp_hasDerivAt t hp).mul_const (k : Matrix _ _ ℂ)).congr_deriv
    (Units.mul_inv_cancel_left _ _).symm

/-- Let `8 ≤ P` and let `p` be a curve of complex matrices of size `ϱ + 1` whose derivative at `t`
has operator norm at most `P ^ 2 / 4`. Let `Y = p t` be invertible with |ξ| < 1, ξ the last diagonal
entry of `Y⁻¹` (the open cell), and with ‖Y‖, ‖Y⁻¹‖ and (1 − |ξ|²)^{−1/2} at most `P`
(`IsBoundedInCell`). If `‖k‖ ≤ P ^ 20`, then `g s = gramSection (p s) * k` is differentiable at `t`
and its logarithmic derivative `A = g⁻¹ g'` has norm at most `P ^ 85`. -/
lemma PoincareMap.RealPlace.gramSectionMulLogDeriv_spec {𝔰 : Shape} {P t : ℝ}
    {p : ℝ → 𝔰.FrameMatrix} {p' : 𝔰.FrameMatrix} (hP : 8 ≤ P) (hp : HasDerivAt p p' t)
    (hp' : 4 * ‖p'‖ ≤ P ^ 2) (h_cell : IsBoundedInCell (p t) P)
    {k : 𝔰.G₁} (hk : ‖(k : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ P ^ 20) :
    HasDerivAt
      (fun s : ℝ ↦ ((gramSection (p s) * k : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ))
      ((gramSection (p t) * k : 𝔰.G₁) * gramSectionMulLogDeriv (p t) p' k) t ∧
      ‖gramSectionMulLogDeriv (p t) p' k‖ ≤ P ^ 85 := by
  have hΩ : p t ∈ 𝔰.openCell := h_cell.mem_openCell
  let D : 𝔰.FrameMatrix →L[ℝ] Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ :=
    fderiv ℝ (fun Z ↦ gramSectionMatrixOfPair Z Zᴴ) (p t)
  obtain ⟨sec_le, D_le⟩ : ‖gramSectionMatrixOfPair (p t) (p t)ᴴ‖ ≤ P ^ 18 ∧ ‖D‖ ≤ P ^ 25 :=
    h_cell.norm_gramSectionMatrixOfPair_le (by linarith)
  let g : 𝔰.G₁ := gramSection (p t) * k
  let g' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := D p' * k
  have norm_inv_g : ‖((g⁻¹ : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ P ^ 18 * P ^ 20 := by
    grw [U.norm_inv, coe_mul, Units.val_mul, norm_mul_le, coe_gramSection hΩ, sec_le, hk]
  have speed_le : ‖p'‖ ≤ P ^ 2 := by linarith [norm_nonneg p']
  have norm_g' : ‖g'‖ ≤ P ^ 25 * P ^ 2 * P ^ 20 := by
    grw [norm_mul_le, hk, D.le_opNorm, D_le, speed_le]
  refine ⟨hasDerivAt_gramSection_mul hp hΩ k, ?_⟩
  exact (norm_mul_le_of_le norm_inv_g norm_g').trans_eq (by ring)

/-- Let `s` lie in the unipotent group `𝖴 = besselU`. If `realFrameGram y` and
`realFrameGram (s * y)` are invertible matrices `Z` with |ξ| < 1 and with ‖Z‖, ‖Z⁻¹‖ and
(1 − |ξ|²)^{−1/2} at most `P`, ξ the last diagonal entry of `Z⁻¹` (`IsBoundedInCell`), then the
entries of `frameMatrix s` have norm at most `P ^ 2`. -/
lemma PoincareMap.RealPlace.norm_frameMatrix_le_of_isBoundedInCell {𝔰 : Shape} {P : ℝ} {s y : 𝔰.G₁}
    (hs : s ∈ besselU) (hy : IsBoundedInCell (realFrameGram y) P)
    (hsy : IsBoundedInCell (realFrameGram (s * y)) P) (a b : Fin (𝔰.ϱ + 1)) :
    ‖frameMatrix s a b‖ ≤ P ^ 2 := by
  have h_adjoint : realFrameGram y * (realFrameGram (s * y))⁻¹ = (frameMatrix s)ᴴ := by
    simp [realFrameGram_eq_frameMatrix_mul y hs, (mem_openCell.1 hsy.mem_openCell).1]
  calc ‖frameMatrix s a b‖
    _ = ‖(realFrameGram y * (realFrameGram (s * y))⁻¹) b a‖ := by simp [h_adjoint]
    _ ≤ ‖realFrameGram y * (realFrameGram (s * y))⁻¹‖ := norm_apply_le_l2_opNorm b a
    _ ≤ P * P := norm_mul_le_of_le hy.norm_le hsy.norm_inv_le
    _ = P ^ 2 := (sq P).symm

/-- Let `1 ≤ P` and let `Q` be a measurable set of invertible complex matrices `Z` of size
`n = ϱ + 1` with |ξ| < 1 and with ‖Z‖, ‖Z⁻¹‖ and (1 − |ξ|²)^{−1/2} at most `P`, ξ the last diagonal
entry of `Z⁻¹` (`IsBoundedInCell`), and with `0 < c ≤ gramDiscReal Z` = |det Z|² − |det Z₀|², Z₀ the
upper left `ϱ × ϱ` block. Let `w ≥ 0` be measurable and left invariant under the Bessel subgroup
`besselS`. Then the integral of `w (γ_Z (u h)⁻¹)` over `Z ∈ Q`, `h ∈ U(κ)` and `u ∈ 𝖴⁰ = besselU0`,
with the density `openCellConst * c ^ (|κ| - 1)`, is at most `(2 P ^ 2) ^ (2 n ^ 2)` times the
integral of `w` over 𝖴∖G₁ (`besselQuotMeasure`). -/
lemma PoincareMap.RealPlace.lintegral_lintegral_gramSection_le {𝔰 : Shape} {P c : ℝ} (hP : 1 ≤ P)
    (hc : 0 < c) {Q : Set 𝔰.FrameMatrix} (hQ : MeasurableSet Q)
    (h_disc : ∀ Z ∈ Q, c ≤ gramDiscReal Z) (h_cell : ∀ Z ∈ Q, IsBoundedInCell Z P)
    {w : 𝔰.G₁ → ENNReal} (hw : Measurable w) (hw_inv : besselS.FixesLeft w) :
    ∫⁻ Z : 𝔰.FrameMatrix in Q,
        ∫⁻ ω : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0,
          w (gramSection Z * ((ω.2 : 𝔰.G₁) * embedH ω.1)⁻¹) ∂𝔰.scaledFixerProductHaar c ≤
      ENNReal.ofReal ((2 * P ^ 2) ^ (2 * 𝔰.n ^ 2)) * ∫⁻ γ : 𝔰.G₁, w γ ∂besselQuotMeasure := by
  classical
  -- Let `χ` be a cutoff function for `𝖴⁰` and `χQ` its restriction to `realFrameGram ⁻¹' Q`.
  -- Compare both sides with `∫ χQ w` over `G₁`: by the open cell coordinates and by unfolding.
  obtain ⟨χ, χ_meas, χ_orbit⟩ : ∃ χ : 𝔰.G₁ → ENNReal,
      Measurable χ ∧ ∀ γ, ∫⁻ u, χ (u.val * γ) ∂𝔰.besselHaar₀ = 1 := isUnimodularHaar_besselHaar₀.out
  let χQ : 𝔰.G₁ → ENNReal := (realFrameGram ⁻¹' Q).indicator χ
  have χQ_meas : Measurable χQ := χ_meas.indicator (hQ.preimage (by fun_prop [frameGram]))
  have Q_subset : Q ⊆ 𝔰.openCell := fun Z hZ ↦ (h_cell Z hZ).mem_openCell
  have χQ_orbit (y : 𝔰.G₁) : ∫⁻ u, χQ (u.val * y) ∂𝔰.besselHaar₀ ≤ 1 :=
    (lintegral_mono fun u ↦ indicator_le_self _ χ _).trans_eq (χ_orbit y)
  have χQ_cell (y : 𝔰.G₁) (hy : χQ y ≠ 0) : IsBoundedInCell (realFrameGram y) P :=
    h_cell _ (mem_preimage.1 (mem_of_indicator_ne_zero hy))
  -- Unfolding along `𝖴` costs the volume of the `s ∈ 𝖴`, modulo `𝖴⁰`, whose matrix on the frame
  -- has entries of norm at most `P ^ 2`.
  have unfolding : ∫⁻ γ, χQ γ * w γ ≤
      1 * .ofReal ((2 * P ^ 2) ^ (2 * 𝔰.n ^ 2)) * ∫⁻ γ, w γ ∂besselQuotMeasure :=
    lintegral_mul_le_of_frameMatrix_le hw χQ_meas hw_inv χQ_orbit (fun y hy s hs hsy ↦
      norm_frameMatrix_le_of_isBoundedInCell hs (χQ_cell y hy) (χQ_cell _ hsy)) (one_le_pow₀ hP)
  -- The integrand of `∫ χQ w` in the coordinates `γ_Z` of the open cell.
  let J (Z : 𝔰.FrameMatrix) : ENNReal := .ofReal (𝔰.openCellConst * gramDiscReal Z ^ (𝔰.k - 1)) *
    ∫⁻ s', ∫⁻ s, χQ (s' * gramSection Z * s) * w (s' * gramSection Z * s)
      ∂fixerHaar 𝔰 ∂fixerHaar 𝔰
  have le_J (Z : 𝔰.FrameMatrix) (hZ : Z ∈ Q) :
      ∫⁻ ω, w (gramSection Z * ((ω.2 : 𝔰.G₁) * embedH ω.1)⁻¹) ∂𝔰.scaledFixerProductHaar c ≤ J Z := by
    -- Along an orbit of the fixer only `χ` changes, and its integral over `𝖴⁰` is `1`.
    have h_orbit {r : 𝔰.G₁} (hr : r ∈ besselFixer) :
        ∫⁻ s, χQ (s * gramSection Z * r) * w (s * gramSection Z * r) ∂fixerHaar 𝔰 =
          w (gramSection Z * r) := by
      have h_fiber {s : 𝔰.G₁} (hs : s ∈ besselFixer) :
          χQ (s * gramSection Z * r) * w (s * gramSection Z * r) =
            χ (s * gramSection Z * r) * w (gramSection Z * r) := by
        have h_gram : realFrameGram (s * gramSection Z * r) = Z := by
          simp [(realFrameGram_mul_of_mem_besselFixer _ hr).2,
            (realFrameGram_mul_of_mem_besselFixer _ hs).1,
            realFrameGram_gramSection (Q_subset hZ)]
        simp only [χQ, indicator, mem_preimage, h_gram, ite_eq_left hZ]
        rw [mul_assoc s, hw_inv _ (mem_besselS_of_mem_besselFixer hs)]
      rw [lintegral_fixerHaar (by fun_prop)]
      simp_rw [h_fiber (mul_embedH_mem_besselFixer (Subtype.prop _) _)]
      simp (disch := fun_prop) [lintegral_mul_const, mul_assoc, χ_orbit]
    unfold J
    rw [lintegral_lintegral_swap (by fun_prop), lintegral_fixerHaar_eq_inv (by fun_prop)]
    simp_rw [h_orbit (inv_mem (mul_embedH_mem_besselFixer (Subtype.prop _) _))]
    -- On `Q` the density of the open cell is at least the one of `scaledFixerProductHaar c`.
    grw [Shape.scaledFixerProductHaar, lintegral_smul_measure, smul_eq_mul, ← h_disc Z hZ, lintegral_prod_le]
    exact 𝔰.openCellConst_pos.le
  calc _ ≤ ∫⁻ Z in Q, J Z := setLIntegral_mono' hQ le_J
    _ ≤ ∫⁻ Z in 𝔰.openCell, J Z := lintegral_mono_set Q_subset
    _ ≤ ∫⁻ γ, χQ γ * w γ := lintegral_gramSection_le (f := fun γ ↦ χQ γ * w γ) (by fun_prop)
    _ ≤ _ := by simpa using unfolding

/-- The family `V` of functions on `G₁`, indexed by the words in an alphabet `L`, behaves like the
iterated right derivatives of `V []`: along a curve `γ` in `G₁` with `γ' = γ X` and `‖X‖ ≤ C` near
`t`, the function `V w ∘ γ` is differentiable at `t`, with derivative of norm at most `Λ C` times
the sum over the letters `l` of the norms of `V (l :: w) (γ t)`. -/
def PoincareMap.RealPlace.HasDerivWords {𝔰 : Shape} {I : Type*} {L : Type*} [Fintype I] [Fintype L]
    (V : List L → 𝔰.G₁ → EuclideanSpace ℂ I) (Λ : ℝ) : Prop :=
  ∀ (w : List L) (γ : ℝ → 𝔰.G₁) (X : ℝ → Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (C t : ℝ),
    (∀ᶠ s : ℝ in nhds t,
      HasDerivAt (fun s : ℝ ↦ (γ s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) (γ s * X s) s ∧
        ‖X s‖ ≤ C) →
      ∃ v : EuclideanSpace ℂ I,
        HasDerivAt (fun s : ℝ ↦ V w (γ s)) v t ∧ ‖v‖ ≤ ∑ l : L, Λ * C * ‖V (l :: w) (γ t)‖

/-- Let the family `V` satisfy `HasDerivWords V Λ`: along a curve in `G₁` with `γ' = γ X` and
`‖X‖ ≤ C`, the derivative of `V w ∘ γ` exists and has norm at most `Λ C ∑ l, ‖V (l :: w) γ‖`. Let
`P ≥ 8`, and let every `Y` within `P⁻⁶` of `Z` be invertible with |ξ| < 1 and with ‖Y‖, ‖Y⁻¹‖ and
(1 − |ξ|²)^{−1/2} at most `P`, ξ the last diagonal entry of `Y⁻¹` (`IsBoundedInCell`); then
`gramSection Y ∈ G₁` has `Y` as the matrix of hermitian products of the frame vectors e₁, …, e_ϱ, z
with their images. Along a curve `p` of matrices with constant derivative of operator norm at
most `P ^ 2 / 4`, at a time `t₀` with `p t₀` within `P⁻⁶` of `Z`, the function
`t ↦ V w (gramSection (p t) * k)` with `‖k‖ ≤ P ^ 20` is differentiable, with derivative of norm
at most `Λ P ^ 85` times the sum of the norms of the `V (l :: w)` at `gramSection (p t₀) * k`. -/
lemma PoincareMap.RealPlace.HasDerivWords.exists_hasDerivAt_gramSection_mul {𝔰 : Shape} {I : Type*} {L : Type*}
    [Fintype I] [Fintype L] {P Λ t₀ : ℝ} {V : List L → 𝔰.G₁ → EuclideanSpace ℂ I}
    (hV : HasDerivWords V Λ) (hP : 8 ≤ P) {Z : 𝔰.FrameMatrix}
    (h_cell : ∀ Y ∈ ball Z (P ^ 6)⁻¹, IsBoundedInCell Y P)
    {p : ℝ → 𝔰.FrameMatrix} {p' : 𝔰.FrameMatrix}
    (hp : ∀ t : ℝ, HasDerivAt p p' t) (hp' : 4 * ‖p'‖ ≤ P ^ 2) (ht₀ : p t₀ ∈ ball Z (P ^ 6)⁻¹)
    {k : 𝔰.G₁} (hk : ‖(k : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ P ^ 20) (w : List L) :
    ∃ v : EuclideanSpace ℂ I,
      HasDerivAt (fun t : ℝ ↦ V w (gramSection (p t) * k)) v t₀ ∧
        ‖v‖ ≤ ∑ l : L, Λ * P ^ 85 * ‖V (l :: w) (gramSection (p t₀) * k)‖ := by
  let γ (t : ℝ) : 𝔰.G₁ := gramSection (p t) * k
  let X (t : ℝ) := gramSectionMulLogDeriv (p t) p' k
  have hX (t : ℝ) (ht : p t ∈ ball Z (P ^ 6)⁻¹) :
      HasDerivAt (fun s ↦ ↑(γ s)) (γ t * X t) t ∧ ‖X t‖ ≤ P ^ 85 :=
    gramSectionMulLogDeriv_spec hP (hp t) hp' (h_cell _ ht) hk
  exact hV w γ X (P ^ 85) t₀
    (((hp t₀).continuousAt.eventually_mem (isOpen_ball.mem_nhds ht₀)).mono hX)

/-- The cost of one real coordinate: if `8 ≤ P` and `0 ≤ N Λ ≤ P ^ 44`, the factor
`2 (1 + (N Λ') ^ 2) / ε` of `sobolev_trace_cube` at `ε = P⁻⁸` and `Λ' = Λ P ^ 85`, times `2 P ^ 2`,
is at most `P ^ 275`. -/
lemma PoincareMap.RealPlace.sobolev_const_mul_le_pow {P N Λ : ℝ} (hP : 8 ≤ P) (h_nonneg : 0 ≤ N * Λ)
    (h_le : N * Λ ≤ P ^ 44) :
    2 / (P ^ 8)⁻¹ * (1 + (N * (Λ * P ^ 85)) ^ 2) * (2 * P ^ 2) ≤ P ^ 275 := by
  have one_le : 1 ≤ P := by linarith
  calc
    _ = 4 * P ^ 10 * (1 + (N * Λ * P ^ 85) ^ 2) := by field
    _ ≤ 4 * P ^ 10 * (P ^ 258 + (P ^ 44 * P ^ 85) ^ 2) := by
      gcongr
      exact one_le_pow₀ one_le
    _ = 8 * P ^ 268 := by ring
    _ ≤ P ^ 275 := by grw [hP, ← pow_succ', pow_le_pow_right₀ one_le (by norm_num : 268 + 1 ≤ 275)]

/-- For `P ≥ 8 r`, where `r = 𝔰.r` is the size of the matrices in `G₁`, there are real coordinates
`x ↦ Z + e x` on the complex matrices of size `ϱ + 1`, preserving Lebesgue measure, in which the
coordinate vectors have operator norm at most `P ^ 2 / 4` and the cube of the `x` with all
coordinates in `[0, P⁻⁸]` lies within `P⁻⁶` of `Z`. -/
lemma PoincareMap.RealPlace.frameCoordinates_mapsTo_ball {𝔰 : Shape} {P : ℝ} (hP : 8 * 𝔰.r ≤ P)
    (Z : 𝔰.FrameMatrix) :
    let e := frameCoordinates 𝔰
    MeasurePreserving (fun x : 𝔰.FrameMatrixRealEntryIndex → ℝ ↦ Z + e x) ∧
      (∀ j : 𝔰.FrameMatrixRealEntryIndex, 4 * ‖e (Pi.single j 1)‖ ≤ P ^ 2) ∧
      MapsTo (fun x : 𝔰.FrameMatrixRealEntryIndex → ℝ ↦ Z + e x)
        (Icc 0 fun _ : 𝔰.FrameMatrixRealEntryIndex ↦ (P ^ 8)⁻¹) (ball Z (P ^ 6)⁻¹) := by
  -- The size of the matrices is `r = ϱ + (k + 1) + ϱ`.
  replace hP : 8 * ((𝔰.ϱ : ℝ) + (𝔰.k + 1 + 𝔰.ϱ)) ≤ P := by simpa using hP
  have P_pos : 0 < P := hP.trans_lt' (by positivity)
  have h_dim : (16 : ℝ) * (𝔰.ϱ + 1) ^ 2 ≤ P ^ 2 := by nlinarith only [hP]
  let e := frameCoordinates 𝔰
  obtain ⟨e_preserving, norm_e_le⟩ : MeasurePreserving (fun x ↦ Z + e x) ∧
      ∀ x, ‖e x‖ ≤ 2 * (𝔰.ϱ + 1) ^ 2 * ‖x‖ := frameCoordinates_spec Z
  replace norm_e_le (x : 𝔰.FrameMatrixRealEntryIndex → ℝ) : ‖e x‖ ≤ P ^ 2 * ‖x‖ / 8 := by
    grw [norm_e_le, ← h_dim]
    linarith
  refine ⟨e_preserving, fun j ↦ ?_, fun x hx ↦ add_mem_ball_iff_norm.2 ?_⟩
  · grw [norm_e_le, Pi.norm_single, norm_one]
    linarith [sq_nonneg P]
  · have norm_x_le : ‖x‖ ≤ (P ^ 8)⁻¹ := by
      simpa [abs_of_pos P_pos] using dist_le_of_mem_pi_Icc hx (left_mem_Icc.2 (hx.1.trans hx.2))
    calc ‖e x‖ ≤ P ^ 2 * (P ^ 8)⁻¹ / 8 := by grw [norm_e_le, norm_x_le]
      _ = (P ^ 6)⁻¹ / 8 := by field
      _ < (P ^ 6)⁻¹ := div_lt_self (by positivity) (by norm_num)

/-- Let `P ≥ 8 r`, where `r = 𝔰.r` is the size of the matrices in `G₁`, and let `n = ϱ + 1`. Let `Z`
be a complex `n × n` matrix (`FrameMatrix`) such that every `Y` within `P⁻⁶` of `Z` is invertible
with |ξ| < 1 and with ‖Y‖, ‖Y⁻¹‖ and (1 − |ξ|²)^{−1/2} at most `P`, ξ the last diagonal entry of
`Y⁻¹` (`IsBoundedInCell`), and has `0 < c ≤ gramDiscReal Y` = |det Y|² − |det Y₀|², Y₀ the upper
left `ϱ × ϱ` block of `Y`. Let `HasDerivWords V Λ` hold: along a curve in `G₁` with `γ' = γ X` and
`‖X‖ ≤ C`, the derivative of `V w ∘ γ` exists and has norm at most `Λ C ∑ l, ‖V (l :: w) γ‖`; let
`0 ≤ Λ` and `card L * Λ ≤ P ^ 44`. Let the `V w` be measurable with norms left invariant under the
Bessel subgroup `besselS`, and let `K` bound their squared norms in `L²(𝖴∖G₁)` (`besselQuotMeasure`)
for the words `w` of length at most `2 n ^ 2`. Then the integral of `‖V [] (γ_Z (u h)⁻¹)‖ ^ 2` over
the `ω = (h, u)` in `U(κ) × 𝖴⁰` with `‖u‖ ≤ P ^ 20` (`fixerBall`), for Haar measure times
`openCellConst * c ^ (|κ| - 1)` (`scaledFixerProductHaar`), is at most `P ^ (550 n ^ 2) K`. -/
theorem PoincareMap.RealPlace.lintegral_gramSection_le_of_hasDerivWords {𝔰 : Shape} {I : Type*} {L : Type*}
    [Fintype I] [Fintype L] {P c Λ : ℝ} {Z : 𝔰.FrameMatrix} (hP : 8 * 𝔰.r ≤ P) (hc : 0 < c)
    (h_disc : ∀ Y ∈ ball Z (P ^ 6)⁻¹, c ≤ gramDiscReal Y)
    (h_cell : ∀ Y ∈ ball Z (P ^ 6)⁻¹, IsBoundedInCell Y P)
    {V : List L → 𝔰.G₁ → EuclideanSpace ℂ I} (hV : HasDerivWords V Λ) (hΛ_nonneg : 0 ≤ Λ)
    (hΛ : card L * Λ ≤ P ^ 44) (hV_meas : ∀ w : List L, Measurable (V w))
    (hV_inv : ∀ w : List L, besselS.FixesLeft fun g : 𝔰.G₁ ↦ ‖V w g‖ₑ)
    {K : ENNReal} (hK : ∀ w : List L,
      w.length ≤ 2 * 𝔰.n ^ 2 → ∫⁻ g : 𝔰.G₁, ‖V w g‖ₑ ^ 2 ∂besselQuotMeasure ≤ K) :
    ∫⁻ ω : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0 in 𝔰.fixerBall (P ^ 20),
        ‖V [] (gramSection Z * ((ω.2 : 𝔰.G₁) * embedH ω.1)⁻¹)‖ₑ ^ 2 ∂𝔰.scaledFixerProductHaar c ≤
      ENNReal.ofReal (P ^ (550 * 𝔰.n ^ 2)) * K := by
  -- Sobolev's inequality on a cube of side `P⁻⁸` at `Z`, in the `2 n ^ 2` real coordinates of the
  -- matrix; the integrals over the cube are bounded by `lintegral_lintegral_gramSection_le`.
  have one_le_rank : (1 : ℝ) ≤ 𝔰.r := Nat.one_le_cast.2 card_pos
  obtain ⟨eight_le, one_le⟩ : 8 ≤ P ∧ 1 ≤ P := by constructor <;> linarith
  let cube : Set (𝔰.FrameMatrixRealEntryIndex → ℝ) := Icc 0 fun _ ↦ (P ^ 8)⁻¹
  let Q : Set 𝔰.FrameMatrix := ball Z (P ^ 6)⁻¹
  let e := frameCoordinates 𝔰
  obtain ⟨e_preserving, speed_le, e_mapsTo⟩ := frameCoordinates_mapsTo_ball hP Z
  have cube_subset : cube ⊆ (fun x ↦ Z + e x) ⁻¹' Q := e_mapsTo.subset_preimage
  let shift (ω : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0) : 𝔰.G₁ :=
    ((ω.2 : 𝔰.G₁) * embedH ω.1)⁻¹
  let f (w : List L) (x : 𝔰.FrameMatrixRealEntryIndex → ℝ)
      (ω : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0) : EuclideanSpace ℂ I :=
    V w (gramSection (Z + e x) * shift ω)
  set μ := 𝔰.scaledFixerProductHaar c
  set B := 𝔰.fixerBall (P ^ 20)
  have deriv_bound (ω : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0) (hω : ω ∈ B)
      (w : List L) (j : 𝔰.FrameMatrixRealEntryIndex) (x : 𝔰.FrameMatrixRealEntryIndex → ℝ)
      (t₀ : ℝ) (ht₀ : update x j t₀ ∈ cube) :
      ∃ f' : EuclideanSpace ℂ I, HasDerivAt (fun t ↦ f w (update x j t) ω) f' t₀ ∧
        ‖f'‖ ≤ ∑ l, Λ * P ^ 85 * ‖f (l :: w) (update x j t₀) ω‖ := by
    have deriv_line (t : ℝ) : HasDerivAt (fun t ↦ Z + e (update x j t)) (e (Pi.single j 1)) t :=
      (e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x j t)).const_add Z
    have norm_shift : ‖(shift ω : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ P ^ 20 := by
      simp only [shift, _root_.mul_inv_rev, ← map_inv, norm_embedH_mul, U.norm_inv]
      exact Shape.mem_fixerBall.1 hω
    exact hV.exists_hasDerivAt_gramSection_mul eight_le h_cell deriv_line (speed_le j)
      (cube_subset ht₀) norm_shift w
  have cube_bound (w : List L) (hw : w.length ≤ 2 * 𝔰.n ^ 2) :
      ∫⁻ x in cube, ∫⁻ ω in B, ‖f w x ω‖ₑ ^ 2 ∂μ ≤ .ofReal ((2 * P ^ 2) ^ (2 * 𝔰.n ^ 2)) * K := by
    have hw_inv : besselS.FixesLeft fun g : 𝔰.G₁ ↦ ‖V w g‖ₑ ^ 2 :=
      fun s hs g ↦ congrArg (· ^ 2) (hV_inv w s hs g)
    calc
      _ ≤ ∫⁻ x in (fun x ↦ Z + e x) ⁻¹' Q, ∫⁻ ω, ‖f w x ω‖ₑ ^ 2 ∂μ := by
        grw [← cube_subset, setLIntegral_le_lintegral B]
      _ = ∫⁻ Y in Q, ∫⁻ ω, ‖V w (gramSection Y * shift ω)‖ₑ ^ 2 ∂μ :=
        e_preserving.setLIntegral_comp_preimage measurableSet_ball
          (f := fun Y ↦ ∫⁻ ω, ‖V w (gramSection Y * shift ω)‖ₑ ^ 2 ∂μ) (by fun_prop)
      _ ≤ .ofReal ((2 * P ^ 2) ^ (2 * 𝔰.n ^ 2)) * ∫⁻ g, ‖V w g‖ₑ ^ 2 ∂besselQuotMeasure :=
        lintegral_lintegral_gramSection_le one_le hc measurableSet_ball h_disc h_cell
          (by fun_prop) hw_inv
      _ ≤ _ := by grw [hK w hw]
  -- Each of the `2 n ^ 2` coordinates costs `a` in Sobolev's inequality and `2 P ^ 2` on the cube.
  let a : ℝ := 2 / (P ^ 8)⁻¹ * (1 + (card L * (Λ * P ^ 85)) ^ 2)
  have cost_le : a * (2 * P ^ 2) ≤ P ^ 275 := sobolev_const_mul_le_pow eight_le (by positivity) hΛ
  calc
    _ = ∫⁻ ω in B, ‖f [] 0 ω‖ₑ ^ 2 ∂μ := by simp only [f, shift, B, μ, map_zero, add_zero]
    _ ≤ .ofReal (a ^ card 𝔰.FrameMatrixRealEntryIndex) * (.ofReal ((2 * P ^ 2) ^ (2 * 𝔰.n ^ 2)) * K) :=
      sobolev_trace_cube f (by fun_prop) (by positivity)
        (inv_le_one_of_one_le₀ (one_le_pow₀ one_le))
        (ae_restrict_of_forall_mem (𝔰.measurableSet_fixerBall _) deriv_bound)
        fun w hw ↦ cube_bound w (by simpa [← sq] using hw)
    _ = .ofReal ((a * (2 * P ^ 2)) ^ (2 * 𝔰.n ^ 2)) * K := by
      simp (disch := positivity) [mul_pow a, ENNReal.ofReal_mul, mul_assoc, ← sq]
    _ ≤ .ofReal ((P ^ 275) ^ (2 * 𝔰.n ^ 2)) * K := by gcongr
    _ = _ := by norm_num [← pow_mul, ← mul_assoc]

end SobolevCell
