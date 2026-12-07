module

public import KeyTheorems.PoincareMap.RealPlace.Basic.BesselBasic
public import KeyTheorems.PoincareMap.LocalDensities.Places.Lengths
public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.RealPlaceHaarComparison

/-!
# Volumes of fixed coordinates at the complex place

Vectors fixed by the real Gram matrix have a controlled Euclidean norm. The volume
estimates compare closed balls with difference sets in these coordinates.

## Relation to the literature

Source: new. These estimates are used for the Poincaré map at the complex place.
-/

open Analysis MatrixAlgebra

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

/-- The box size `ρ` is at least 4, being at least 8 times the rank. -/
lemma RealPlaceSizes.four_le (hF : RealPlaceSizes 𝔰 ρ s b) : 4 ≤ ρ := by
  have hr : (1 : ℝ) ≤ 𝔰.r := by exact_mod_cast card_pos_iff.2 ⟨𝔰.besselFrame 𝔰.top⟩
  linarith [hF.eight_mul_r_le_rho]

/-- Let `e = orthonormalPart` be the matrix whose columns are the free orthonormal basis vectors of
the place datum at `ℂ`, and let `g` be in the unitary group `G₁` of the form of matrix `J₁`. If `J₁`
fixes `g e w`, then `g e w` and `w` have the same Euclidean length. -/
lemma RealPlaceSizes.norm_sq_mulVec_of_fixed (hF : RealPlaceSizes 𝔰 ρ s b) (g : 𝔰.G₁)
    (w : hF.complexData.FreeIndex → ℂ)
    (h_fix :
      𝔰.J₁ *ᵥ g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w =
        g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w) :
    ‖toLp 2 (g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w)‖ ^ 2 = ‖star w ⬝ᵥ w‖ := by
  set e : Matrix 𝔰.BesselIndex hF.complexData.FreeIndex ℂ := hF.complexData.orthonormalPart
  have he : eᴴ * (𝔰.J₁ * e) = 1 := by
    ext
    simp [e, complexBasis, mul_apply, splitGram, middleGram, Matrix.one_apply, PlaceData.freeIndex,
      Subtype.val_inj]
  calc ‖toLp 2 (g.val.val *ᵥ e *ᵥ w)‖ ^ 2
      = ‖star (g.val.val *ᵥ e *ᵥ w) ⬝ᵥ g.val.val *ᵥ e *ᵥ w‖ := by
        rw [star_dotProduct_self_eq_norm_sq, norm_pow, norm_real, norm_norm]
    _ = ‖star (g.val.val *ᵥ e *ᵥ w) ⬝ᵥ 𝔰.J₁ *ᵥ g.val.val *ᵥ e *ᵥ w‖ := by rw [h_fix]
    _ = ‖star (e *ᵥ w) ⬝ᵥ 𝔰.J₁ *ᵥ e *ᵥ w‖ := by rw [U.form_mulVec_mulVec]
    _ = ‖star w ⬝ᵥ w‖ := by simp [he]

/-- At a real place, with `⟨u, v⟩ = star u ⬝ᵥ J₁ v`, the numbers `⟨ω₁, ω'₁⟩ - ⟨ω₂, ω'₂⟩` for two
close pairs `(ω₁, ω₂)` and `(ω'₁, ω'₂)`, which form the set `productDifferences`, have modulus at
most `1`. -/
lemma RealPlaceSizes.norm_le_of_mem_productDifferences (hF : RealPlaceSizes 𝔰 ρ s b) {c : ℂ}
    (hc : c ∈ hF.complexData.productDifferences) : ‖c‖ ≤ 1 := by
  obtain ⟨⟨ω₁, ω₂⟩, h_close, ⟨ω₁', ω₂'⟩, h_close', rfl⟩ := hc
  have form_le (u v : 𝔰.BesselIndex → ℂ) :
      ‖star u ⬝ᵥ 𝔰.J₁ *ᵥ v‖ ≤ (‖toLp 2 u‖ ^ 2 + ‖toLp 2 v‖ ^ 2) / 2 := by
    rw [dotProduct_comm]
    refine (norm_inner_J₁_le (v := toLp 2 u) (w := toLp 2 v)).trans ?_
    linarith [two_mul_le_add_sq ‖toLp 2 u‖ ‖toLp 2 v‖]
  change ‖toLp 2 ω₁‖ ^ 2 + ‖toLp 2 ω₂‖ ^ 2 < 1 at h_close
  change ‖toLp 2 ω₁'‖ ^ 2 + ‖toLp 2 ω₂'‖ ^ 2 < 1 at h_close'
  simp only [complexData_levelUnit, inv_one, Units.val_one, one_mul]
  grw [norm_sub_le, form_le, form_le]
  linarith

/-- Assume the numerical hypotheses `hF`, and let `e = orthonormalPart` embed the span `X'` of the
free orthonormal basis vectors of the place datum at `ℂ` into the space. The common vectors are the
`w` in `X'` with `v w = 0` and `|x⁻¹ e w|² + |(x y)⁻¹ e w|² < 1`. Let the columns of `O` be
orthonormal, killed by `v`, and carried by `x⁻¹ e` and `(x y)⁻¹ e` into the space on which `J₁` is
the identity. If `r = |Oᴴ u|²` is not `0`, the products `⟨u, w⟩` with the common vectors `w` cover
the closed disc of radius `|Oᴴ u| / 2`. -/
lemma RealPlaceSizes.closedBall_subset_image_commonVectors (hF : RealPlaceSizes 𝔰 ρ s b)
    {D : Type} [Fintype D] [DecidableEq D] {x y : 𝔰.G₁}
    {v : Matrix (Fin 𝔰.ϱ) hF.complexData.FreeIndex ℂ}
    {O : Matrix hF.complexData.FreeIndex D ℂ}
    (hO : Oᴴ * O = 1) (hv : v * O = 0)
    (h_fix : ∀ g ∈ ({x⁻¹, (x * y)⁻¹} : Set 𝔰.G₁), ∀ t : D → ℂ,
      𝔰.J₁ *ᵥ g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ O *ᵥ t =
        g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ O *ᵥ t)
    {u : hF.complexData.FreeIndex → ℂ} {r : ℂ} (hr : star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u = r)
    (hr_ne : r ≠ 0) :
    closedBall 0 (|√‖r‖| / 2) ⊆ (fun w : hF.complexData.FreeIndex → ℂ ↦ star u ⬝ᵥ w) ''
      hF.complexData.commonVectors x y v := by
  intro t ht
  rw [mem_closedBall_zero_iff] at ht
  set e : Matrix 𝔰.BesselIndex hF.complexData.FreeIndex ℂ := hF.complexData.orthonormalPart
  -- The multiple `w` of `O Oᴴ u` with `⟨u, w⟩ = t` has length at most `1 / 2`.
  let w : hF.complexData.FreeIndex → ℂ := O *ᵥ (t / r) • Oᴴ *ᵥ u
  have h_adj (z : hF.complexData.FreeIndex → ℂ) (z' : D → ℂ) :
      star z ⬝ᵥ O *ᵥ z' = star (Oᴴ *ᵥ z) ⬝ᵥ z' := by
    rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
  have h_prod : star u ⬝ᵥ w = t := by
    rw [h_adj, dotProduct_smul, hr, smul_eq_mul, div_mul_cancel₀ t hr_ne]
  have h_len : ‖star w ⬝ᵥ w‖ ≤ 4⁻¹ := by
    have h_back : Oᴴ *ᵥ w = (t / r) • Oᴴ *ᵥ u := by rw [mulVec_mulVec, hO, one_mulVec]
    have hr_pos : 0 < ‖r‖ := norm_pos_iff.2 hr_ne
    calc ‖star w ⬝ᵥ w‖ = ‖star (t / r) * (t / r * r)‖ := by
          rw [h_adj, h_back, star_smul, smul_dotProduct, dotProduct_smul, hr, smul_eq_mul,
            smul_eq_mul]
      _ = ‖t‖ ^ 2 / ‖r‖ := by
          rw [div_mul_cancel₀ t hr_ne, norm_mul, norm_star, norm_div]
          ring
      _ ≤ (|√‖r‖| / 2) ^ 2 / ‖r‖ := by gcongr
      _ = 4⁻¹ := by
          rw [div_pow, sq_abs, sq_sqrt hr_pos.le]
          field
  refine ⟨w, ⟨by simp [w, hv], ?_⟩, h_prod⟩
  change ‖toLp 2 (x⁻¹.val.val *ᵥ e *ᵥ w)‖ ^ 2 + ‖toLp 2 ((x * y)⁻¹.val.val *ᵥ e *ᵥ w)‖ ^ 2 < 1
  rw [hF.norm_sq_mulVec_of_fixed _ w (h_fix _ (.inl rfl) _),
    hF.norm_sq_mulVec_of_fixed _ w (h_fix _ (.inr rfl) _)]
  linarith

/-- A closed disc of radius `R ≥ 0` in `ℂ` has area `π R²`. -/
lemma volume_closedBall_eq_ofReal_pi_mul_sq {R : ℝ} (hR : 0 ≤ R) :
    volume (closedBall (0 : ℂ) R) = ENNReal.ofReal (π * R ^ 2) := by
  rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow hR, ← ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- For `t > 0`, a set `W ⊆ ℂ` that contains the closed disc of radius `√t / 2` about `0` has
`(volume W)⁻¹` at most `36 / t`. -/
lemma inv_volume_le_of_closedBall_subset {W : Set ℂ} {t : ℝ} (ht : 0 < t)
    (hW : closedBall 0 (√t / 2) ⊆ W) : (volume W)⁻¹ ≤ (ENNReal.ofReal (t / 36))⁻¹ := by
  refine ENNReal.inv_le_inv.2 ?_
  calc ENNReal.ofReal (t / 36) ≤ ENNReal.ofReal (π * (√t / 2) ^ 2) := by
        rw [div_pow, sq_sqrt ht.le]
        exact ofReal_le_ofReal (by nlinarith [pi_gt_three])
    _ = volume (closedBall (0 : ℂ) (√t / 2)) :=
        (volume_closedBall_eq_ofReal_pi_mul_sq (by positivity)).symm
    _ ≤ volume W := measure_mono hW

/-- For `t > 0`, a subset of the disc of radius `2 / √t` in `ℂ` has area at most `36 / t`. -/
lemma volume_le_of_subset_closedBall {W : Set ℂ} {t : ℝ} (ht : 0 < t)
    (hW : W ⊆ closedBall 0 (2 / √t)) : volume W ≤ (ENNReal.ofReal (t / 36))⁻¹ := by
  calc volume W ≤ volume (closedBall (0 : ℂ) (2 / √t)) := measure_mono hW
    _ = ENNReal.ofReal (π * (2 / √t) ^ 2) :=
        volume_closedBall_eq_ofReal_pi_mul_sq (by positivity)
    _ = ENNReal.ofReal (4 * π / t) := by
        rw [div_pow, sq_sqrt ht.le]
        ring_nf
    _ ≤ ENNReal.ofReal (36 / t) := by
        gcongr
        linarith [pi_le_four]
    _ = (ENNReal.ofReal (t / 36))⁻¹ := by
        rw [← ofReal_inv_of_pos (by positivity), inv_div]

/-- The Gram matrix `J₁` swaps `e_a` with `e*_a`, fixes the `x_i` and negates `z`. So it fixes a
vector `w` with equal coordinates at `e_a` and `e*_a` and with coordinate `0` at `z`. -/
lemma J₁_mulVec_eq_self_of_apply_eq {w : 𝔰.BesselIndex → ℂ}
    (h_pair : ∀ a : Fin 𝔰.ϱ, w (inl a) = w (eStar a)) (h_z : w (inr (inl (inr ()))) = 0) :
    𝔰.J₁ *ᵥ w = w := by
  ext k
  obtain a | (i | ⟨⟩) | a := k <;>
    simp [mulVec_eq_sum, splitGram, middleGram, Matrix.one_apply, h_pair, h_z]

end Floors
end PoincareMap

end RealPlaceGauge

end
