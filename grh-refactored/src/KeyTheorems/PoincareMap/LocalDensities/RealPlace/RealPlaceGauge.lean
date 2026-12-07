module

public import Representations.DiscreteSeries.Haar.CayleyChart
public import KeyTheorems.PoincareMap.LocalDensities.Places.Lengths
public import KeyTheorems.PoincareMap.LocalDensities.Places.PlaceGauge
public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.RealPlaceHaarComparison
public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.KernelEigenframeIntegrals
public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.RealPlaceCoordinateVolumes

/-!
# The gauge at the complex place

Free coordinate spaces and kernel projections control the size of vectors arising from
nearby pairs. Those bounds give the gauge for the complex place datum.

## Relation to the literature

Source: new. These estimates are used for the Poincaré map at the complex place.
-/

open Analysis DiscreteSeries MatrixAlgebra

@[expose] public section

noncomputable section

section RealPlaceGauge

namespace PoincareMap
namespace Floors
open MatrixAlgebra.Floors

open MeasureTheory Measure Matrix Real Metric Fintype ENNReal RealPlace Sum Norms.L2Operator
  FloorGroups WithLp

variable {𝔰 : Shape} {ρ : ℝ} {s : ℕ} {b : ℝ} {L : ℝ} (hF : RealPlaceSizes 𝔰 ρ s b)

attribute [local simp] ofReal_pow_to_ofReal ofReal_mul_to_ofReal
attribute [local simp] ENNReal.coe_nnreal_eq
attribute [local simp ←] dotProduct_mulVec
attribute [local simp] inclMatrix star_mulVec Size.vecsOfSize MeasureTheory.volume_pi_closedBall
  pi_norm_le_iff_of_nonneg

open Fock Set ComplexOrder ProbabilityTheory Complex EuclideanSpace Size

/-- At `ℂ` the span `X'` of the free orthonormal basis vectors has rank `s + 1 + 3 n`. -/
lemma RealPlaceSizes.card_freeIndex_complexData (hF : RealPlaceSizes 𝔰 ρ s b) :
    card hF.complexData.FreeIndex = s + 1 + 3 * 𝔰.n := by
  have h_block : hF.complexData.blockRank = 2 := rfl
  have h_index : card {i : 𝔰.κ // i ≠ 𝔰.k₀} = s + 3 * 𝔰.n + 5 := by simp [hF.k_eq]
  rw [card_fin, h_block, h_index]
  lia

/-- For the place datum `hF.complexData` at `ℂ`, the number of indices in `FreeIndex` (the
orthonormal basis vectors left when two blocks are set aside) is at most the box radius `ρ`. -/
lemma RealPlaceSizes.card_freeIndex_complexData_le (hF : RealPlaceSizes 𝔰 ρ s b) :
    card hF.complexData.FreeIndex ≤ ρ := by
  have k_le_r : 𝔰.k ≤ 𝔰.r := by
    simp only [Shape.r, card_sum]
    lia
  have card_le_r : card hF.complexData.FreeIndex ≤ 8 * 𝔰.r := by
    linarith [hF.card_freeIndex_complexData, hF.k_eq]
  exact le_trans (mod_cast card_le_r) hF.eight_mul_r_le_rho

/-- Assume the numerical hypotheses `hF`. Let `e = orthonormalPart` embed the span `X'` of the free
orthonormal basis vectors (`FreeIndex`) of the place datum `complexData` at `ℂ` into the space. Let
`x` and `y` be in `G₁`, and let `v` be a matrix whose number of rows is at most `𝔰.n`. Then there is
a matrix `C` of rank at most `3 * 𝔰.n` such that every `w` in `X'` with `C w = 0` has `v w = 0`.
Such a `w` also has `J₁ g e w = g e w` for `g = x⁻¹` and `g = (x y)⁻¹`. -/
noncomputable def RealPlaceSizes.fixedFrameMatrix (hF : RealPlaceSizes 𝔰 ρ s b)
    (x y : 𝔰.G₁) {m : Type} (v : Matrix m hF.complexData.FreeIndex ℂ) :
    Matrix (m ⊕ (Fin 𝔰.ϱ ⊕ Unit) ⊕ Fin 𝔰.ϱ ⊕ Unit) hF.complexData.FreeIndex ℂ :=
  let N : Matrix (Fin 𝔰.ϱ ⊕ Unit) 𝔰.BesselIndex ℂ :=
    (1 - 𝔰.J₁).submatrix (Sum.map id (inl ∘ inr)) id
  let e : Matrix 𝔰.BesselIndex hF.complexData.FreeIndex ℂ := hF.complexData.orthonormalPart
  fromRows v (fromRows (N * x⁻¹.val.val * e) (N * (x * y)⁻¹.val.val * e))

/-- Specification of the expression from `exists_rank_le_and_fixed_of_mulVec_eq_zero`. -/
lemma RealPlaceSizes.fixedFrameMatrix_spec (hF : RealPlaceSizes 𝔰 ρ s b)
    (x y : 𝔰.G₁) {m : Type} [Fintype m] (v : Matrix m hF.complexData.FreeIndex ℂ)
    (hm : card m ≤ 𝔰.n) :
    let C := hF.fixedFrameMatrix x y v
    C.rank ≤ 3 * 𝔰.n ∧
      ∀ w : hF.complexData.FreeIndex → ℂ, C *ᵥ w = 0 →
        v *ᵥ w = 0 ∧
        ∀ g ∈ ({x⁻¹, (x * y)⁻¹} : Set 𝔰.G₁),
          𝔰.J₁ *ᵥ g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w =
            g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w := by
  -- The `n` rows of `N` cut out the space on which `J₁` is the identity.
  let N : Matrix (Fin 𝔰.ϱ ⊕ Unit) 𝔰.BesselIndex ℂ :=
    (1 - 𝔰.J₁).submatrix (Sum.map id (inl ∘ inr)) id
  let e : Matrix 𝔰.BesselIndex hF.complexData.FreeIndex ℂ := hF.complexData.orthonormalPart
  have hN (u : 𝔰.BesselIndex → ℂ) (hu : N *ᵥ u = 0) : 𝔰.J₁ *ᵥ u = u := by
    refine J₁_mulVec_eq_self_of_apply_eq (fun a ↦ ?_) ?_
    · simpa [N, mulVec_eq_sum, splitGram, Matrix.one_apply, ← sub_eq_add_neg, sub_eq_zero]
        using congrFun hu (inl a)
    · simpa [N, mulVec_eq_sum, splitGram, middleGram, Matrix.one_apply] using congrFun hu (inr ())
  unfold fixedFrameMatrix
  refine ⟨?_,
    fun w hw ↦ ?_⟩
  · grw [rank_le_card_height]
    simp only [card_sum, card_fin, card_unit]
    lia
  · obtain ⟨hv, hx, hxy⟩ : v *ᵥ w = 0 ∧ N *ᵥ x⁻¹.val.val *ᵥ e *ᵥ w = 0 ∧
        N *ᵥ (x * y)⁻¹.val.val *ᵥ e *ᵥ w = 0 := by
      change fromRows v (fromRows (N * x⁻¹.val.val * e) (N * (x * y)⁻¹.val.val * e)) *ᵥ w = 0 at hw
      simpa only [fromRows_mulVec, ← mulVec_mulVec, funext_iff, Sum.forall, elim_inl, elim_inr,
        Pi.zero_apply] using hw
    refine ⟨hv, ?_⟩
    rintro g (rfl | rfl)
    exacts [hN _ hx, hN _ hxy]

/-- The reciprocal of `‖Oᴴ u‖² / 36` in `ℝ≥0∞`, where `O` is an orthonormal kernel frame.
The constant `36` allows the same bound for the two disk area estimates.
The name `commonVectorBound` referred to these estimates for the common vectors. -/
noncomputable def RealPlaceSizes.scaledInvKernelProjectionNormSq (hF : RealPlaceSizes 𝔰 ρ s b)
    (x y : 𝔰.G₁) (v : Matrix (Fin 𝔰.ϱ) hF.complexData.FreeIndex ℂ)
    (u : hF.complexData.FreeIndex → ℂ) : ℝ≥0∞ :=
  let O := kernelEigenFrame (hF.fixedFrameMatrix x y v) (s + 1)
  (ENNReal.ofReal (‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖ / 36))⁻¹

/-- Let `L ≥ ρ`, and let `S` be the size in which size `j` means modulus at most `L ^ j`. Let
`W = commonVectors x y v` be the set of the `w` with `v w = 0` and `|x⁻¹ w|² + |(x y)⁻¹ w|² < 1`.
The function `φ = scaledInvKernelProjectionNormSq x y v` is a measurable common bound with constant `L²`.
The value `φ u` bounds the inverse area of `⟨u, W⟩` and the area of the numbers `c` with
`⟨c u, W⟩` inside `productDifferences`, a subset of
the unit disc, and the integral of `φ ^ volumeExponent` over the vectors of size `j` is at most
`(L²) ^ (99 n (j + 1))`. -/
lemma RealPlaceSizes.scaledInvKernelProjectionNormSq_spec (hF : RealPlaceSizes 𝔰 ρ s b) (hρ : ρ ≤ L)
    {S : Size (𝔰.middleGram (1 : ℂ))} (hS : ∀ j : ℕ, S.ofSize j = {c : ℂ | ‖c‖ ≤ L ^ j})
    (x y : 𝔰.G₁) (v : Matrix (Fin 𝔰.ϱ) hF.complexData.FreeIndex ℂ) :
    hF.complexData.IsCommonBound S (ENNReal.ofReal L ^ 2)
      (hF.complexData.commonVectors x y v) (hF.scaledInvKernelProjectionNormSq x y v) := by
  -- At most `3 n` linear conditions on `w` give `v w = 0` and put `x⁻¹ w` and `(x y)⁻¹ w` into the
  -- space on which `J₁` is the identity; the columns of `O` are orthonormal solutions, and
  -- `φ u = 36 / |Oᴴ u|²`.
  let e : Matrix 𝔰.BesselIndex hF.complexData.FreeIndex ℂ := hF.complexData.orthonormalPart
  have spec := hF.fixedFrameMatrix_spec x y v (by simp)
  set C := hF.fixedFrameMatrix x y v
  obtain ⟨rank_le, hC⟩ := spec
  have exponent_eq : hF.complexData.volumeExponent = s := by
    rw [PlaceData.volumeExponent, hF.card_freeIndex_complexData]
    lia
  let D := kernelEigenIndices C (s + 1)
  let O := kernelEigenFrame C (s + 1)
  obtain ⟨-, hCO, hO⟩ : D.card = s + 1 ∧ C * O = 0 ∧ Oᴴ * O = 1 :=
    kernelEigenFrame_spec C (by have := hF.card_freeIndex_complexData; lia)
  have h_int := kernelEigenFrame_lintegral_le C hF.card_freeIndex_complexData
    (hF.four_le.trans hρ) rank_le (hF.card_freeIndex_complexData_le.trans hρ)
  have h_ker (t : D → ℂ) : C *ᵥ O *ᵥ t = 0 := by rw [mulVec_mulVec, hCO, zero_mulVec]
  have hv : v * O = 0 := by
    refine Matrix.ext_iff_mulVec.2 fun t ↦ ?_
    rw [← mulVec_mulVec, (hC _ (h_ker t)).1, zero_mulVec]
  have h_fix (g : 𝔰.G₁) (hg : g ∈ ({x⁻¹, (x * y)⁻¹} : Set 𝔰.G₁)) (t : D → ℂ) :
      𝔰.J₁ *ᵥ g.val.val *ᵥ e *ᵥ O *ᵥ t = g.val.val *ᵥ e *ᵥ O *ᵥ t :=
    (hC _ (h_ker t)).2 g hg
  let q (u : hF.complexData.FreeIndex → ℂ) : ℝ := ‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖
  have h_disc (u : hF.complexData.FreeIndex → ℂ) (hu : 0 < q u) : closedBall 0 (√(q u) / 2) ⊆
      (fun w ↦ star u ⬝ᵥ w) '' hF.complexData.commonVectors x y v := by
    rw [← abs_of_nonneg (sqrt_nonneg (q u))]
    exact hF.closedBall_subset_image_commonVectors hO hv h_fix rfl (norm_pos_iff.1 hu)
  change hF.complexData.IsCommonBound S (ENNReal.ofReal L ^ 2)
    (hF.complexData.commonVectors x y v) (fun u ↦ (ENNReal.ofReal (q u / 36))⁻¹)
  refine
    { measurable := by fun_prop
      inv_volume_le u := ?_
      volume_le u := ?_
      lintegral_le j := by
        simpa only [vecsOfSize, hS, mem_ofPred_eq, exponent_eq] using h_int j }
  · obtain h_zero | h_pos : 0 = q u ∨ 0 < q u := (norm_nonneg _).eq_or_lt
    · simp [← h_zero]
    · exact inv_volume_le_of_closedBall_subset h_pos (h_disc u h_pos)
  · obtain h_zero | h_pos : 0 = q u ∨ 0 < q u := (norm_nonneg _).eq_or_lt
    · simp [← h_zero]
    refine volume_le_of_subset_closedBall h_pos fun c hc ↦ ?_
    -- Test `c` on a common vector `w` whose product with `u` is `√(q u) / 2`.
    obtain ⟨w, hw, hw_eq⟩ :
        ∃ w ∈ hF.complexData.commonVectors x y v, star u ⬝ᵥ w = √(q u) / 2 :=
      h_disc u h_pos (by simp [abs_of_nonneg])
    have h_test : ‖c‖ * (√(q u) / 2) ≤ 1 := by
      simpa [hw_eq, abs_of_nonneg] using hF.norm_le_of_mem_productDifferences (hc w hw)
    rw [mem_closedBall_zero_iff, le_div_iff₀ (sqrt_pos.2 h_pos)]
    linarith

/-- A vector of `𝔰.BesselIndex → ℂ` with entries of modulus at most `R` has squared Euclidean length
at most `r R²`, where `r` is the rank. -/
lemma norm_toLp_sq_le {R : ℝ} {ω : 𝔰.BesselIndex → ℂ} (hω : ∀ k : 𝔰.BesselIndex, ‖ω k‖ ≤ R) :
    ‖toLp 2 ω‖ ^ 2 ≤ 𝔰.r * R ^ 2 := by
  calc ‖toLp 2 ω‖ ^ 2 = ∑ k : 𝔰.BesselIndex, ‖ω k‖ ^ 2 := norm_sq_eq _
    _ ≤ ∑ _k : 𝔰.BesselIndex, R ^ 2 := by
        gcongr with k
        exact hω k
    _ = 𝔰.r * R ^ 2 := by simp

/-- Assume the numerical hypotheses `hF` and `ρ ≤ L`. Take two vectors `ω₁`, `ω₂` indexed by
`𝔰.BesselIndex` whose entries have modulus at most `L ^ i`. Dividing both by `L ^ (i + 2)` gives a
pair in `closePairs` of the place datum `complexData` at ℂ. -/
lemma RealPlaceSizes.smul_mem_closePairs (hF : RealPlaceSizes 𝔰 ρ s b) (hρ : ρ ≤ L) {i : ℕ}
    {ω₁ ω₂ : 𝔰.BesselIndex → ℂ}
    (h₁ : ∀ k : 𝔰.BesselIndex, ‖ω₁ k‖ ≤ L ^ i) (h₂ : ∀ k : 𝔰.BesselIndex, ‖ω₂ k‖ ≤ L ^ i) :
    (((L : ℂ) ^ (i + 2))⁻¹ • ω₁, ((L : ℂ) ^ (i + 2))⁻¹ • ω₂) ∈ hF.complexData.closePairs := by
  have h4 : 4 ≤ L := hF.four_le.trans hρ
  have hr : 8 * 𝔰.r ≤ L := hF.eight_mul_r_le_rho.trans hρ
  have entry_le {ω : 𝔰.BesselIndex → ℂ} (hω : ∀ k : 𝔰.BesselIndex, ‖ω k‖ ≤ L ^ i)
      (k : 𝔰.BesselIndex) : ‖(((L : ℂ) ^ (i + 2))⁻¹ • ω) k‖ ≤ (L ^ 2)⁻¹ := by
    rw [Pi.smul_apply, norm_smul, norm_inv, norm_pow, Complex.norm_of_nonneg (by linarith)]
    grw [hω k]
    field_simp
    rw [pow_add]
  change ‖toLp 2 (((L : ℂ) ^ (i + 2))⁻¹ • ω₁)‖ ^ 2 + ‖toLp 2 (((L : ℂ) ^ (i + 2))⁻¹ • ω₂)‖ ^ 2 < 1
  calc _ ≤ 𝔰.r * (L ^ 2)⁻¹ ^ 2 + 𝔰.r * (L ^ 2)⁻¹ ^ 2 :=
        add_le_add (norm_toLp_sq_le (entry_le h₁)) (norm_toLp_sq_le (entry_le h₂))
    _ = 2 * 𝔰.r / L ^ 4 := by ring
    _ < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [le_self_pow₀ (a := L) (by linarith) four_ne_zero]

attribute [-simp] ENNReal.ofReal_pow ENNReal.ofReal_mul ENNReal.ofReal_coe_nnreal in
/-- The gauge of scale `L ≥ ρ` for the place datum at `ℂ`: a number has size `j` if its modulus is
at most `L ^ j`, and the constant whose powers bound moduli and volumes is the field `loss`, equal
to `L²`. -/
def RealPlaceSizes.gauge (hρ : ρ ≤ L := by rfl) : Gauge hF.complexData := by
  obtain ⟨hk, hr, h4⟩ := hF.k_eq, hF.eight_mul_r_le_rho, hF.four_le.trans hρ
  refine
    { ofSize j := {x | ‖x‖ ≤ L ^ j}
      loss := .ofReal L ^ 2
      mul_mem_ofSize hx hy := (norm_mul_le_of_le hx hy).trans_eq (pow_add ..).symm
      sum_mem_ofSize := fun h_card hf ↦ ?sum
      neg_mem_iff_and_star_mem_iff := by simp
      zero_one_mem_ofSize i :=
        ⟨by simpa using by positivity, by simpa using one_le_pow₀ (by linarith)⟩
      splitGram_and_inv_mem := by
              simp [inv_eq_left_inv IsHermitianInvolution.mul_self, h4.trans',
                (entry_norm_bound_of_unitary IsHermitianInvolution.mem_unitary ..).trans]
      isCompact_ofSize _ := by simpa [closedBall] using isCompact_closedBall (0 : ℂ) _
      two_le_loss := ?le
      loss_ne_top := by simp
      pairs_le := by simp
      one_le_kernelBound := by simpa [abs_of_pos pi_pos] using by linarith [two_le_pi]
      levelUnit_mem_ofSize := by simpa using by linarith
      hasMatrixSize_basisMatrix := ?basis
      traceOne_div_mem_ofSize := ?trace
      hasMatrixSize_boxSet := ?box
      mem_vecsOfSize_of_mem_closePairs := fun ω₁ ω₂ h_close ↦ ?close
      closePairUnit i :=
        (Units.mk0 ((L : ℂ) ^ (i + 2)) (by simpa using by linarith))⁻¹
      closePairUnit_spec i _ :=
        ⟨by simp [abs_of_nonneg, h4.trans'],
          fun _ h₁ _ h₂ ↦ hF.smul_mem_closePairs hρ h₁ h₂⟩
      modulus_le := ?md
      volume_ofSize_le := ?vol
      two_mul_blockRank_le := by simp [hk, PlaceData.blockRank]
      exists_blockKernel := ?block
      exists_commonBound x _ y _ v := ⟨hF.scaledInvKernelProjectionNormSq x y v,
        hF.scaledInvKernelProjectionNormSq_spec hρ (fun _ ↦ rfl) x y v⟩ }
  case block =>
    -- the spheres of ℂ² have mass at most `4 π² L ^ (2 j)` in size `j`
    obtain ⟨l, h_finite, h_dis, h_mass⟩ :=
      exists_isDisintegration_le_sphereDensity (κ := Fin 2) (by simp)
    refine ⟨l, h_finite, h_dis, fun β j ↦ (h_mass β (L ^ j)).trans ?_⟩
    have h_one : 1 ≤ L ^ j := one_le_pow₀ (by linarith)
    have h_sphere : sphereDensity 2 (2 * (L ^ j) ^ 2) ≤ (L ^ 2) ^ (2 * (j + 1)) :=
      calc sphereDensity 2 (2 * (L ^ j) ^ 2) = 4 * π ^ 2 * (L ^ j) ^ 2 := by
            simp only [sphereDensity]
            norm_num
            ring
        _ ≤ L ^ 2 * L ^ 2 * (L ^ j) ^ 4 := by
            gcongr
            exacts [by nlinarith, pi_le_four.trans h4, by norm_num]
        _ = (L ^ 2) ^ (2 * (j + 1)) := by ring
    rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by simpa using h_sphere)
  case sum =>
    rify at h_card
    simp_all [pow_succ']
    grw [norm_sum_le, hf]
    simp
    bound
  case le =>
    simp (disch := positivity)
    bound [sq_nonneg (L - 1)]
  case basis =>
    simp [HasMatrixSize, apply_ite, complexBasis, Pi.single_apply, Matrix.one_apply]
    grind [norm_add_le, norm_one, norm_I]
  case trace =>
    simp
    linarith
  case close =>
    have h_entry (k : 𝔰.BesselIndex) : ‖ω₁ k‖ ≤ 1 ∧ ‖ω₂ k‖ ≤ 1 :=
      norm_apply_le_one_of_sq_add_sq_lt_one h_close k
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · simpa using (h_entry k).1.trans (by linarith)
    · simpa using (norm_sub_le_of_le (h_entry k).1 (h_entry k).2).trans (by linarith)
  case md =>
    simp (disch := positivity) [← ofReal_norm, pow_right_comm]
    bound
  case vol =>
    simp (disch := positivity) [← mem_closedBall_zero_iff, -mem_closedBall]
    grw [pi_le_four, h4]
    ring_nf
    bound
  case box =>
    simp +contextual [HasMatrixSize, (norm_apply_le_l2_opNorm ..).trans, hρ.trans']

end Floors
end PoincareMap

end RealPlaceGauge

end
