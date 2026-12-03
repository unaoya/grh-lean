module

public import KeyTheorems.PoincareMap.RealPlace.OpenCell.GramFibreCoordinates

/-!
# The mean value inequality over the Gram matrix of two frames

Let `G₁` be the real unitary group `MatrixAlgebra.Shape.G₁`, `e = (e₁, …, e_ϱ, z)` its frame, `R°` the fixer
of the frame, the product of the unipotent group `𝖴⁰ = MatrixAlgebra.Shape.Form.besselU0` and the compact
group `H = U(κ)`, and `γ_Z = PoincareMap.RealPlace.gramSection Z` the section of the map that sends `γ` to
the matrix `Z` of the products of `e` with `γ e`, over the open set `Ω = MatrixAlgebra.Shape.openCell` of the
invertible `Z` whose inverse has last diagonal entry of absolute value less than `1`.

On the frames `y = γ e` the fibre measure of the Gram map is compared with Haar measure in
`DiscreteSeries.LeGramFibre.mconv_fixerHaar_le`. This file bounds the same fibre measure from below, by `dZ`
times a measure on the frames whose products with `e` form the matrix `Z`. Such a frame is `y' Z`
with `y'` dual to `e`. The first `ϱ` vectors of `y'` are moved by `𝖴⁰`, and the part of the last one
in `X₀ = ℂ ^ κ` runs over a sphere.

One can find the measure on the frames over `Z` by letting both frames vary and dividing two
equalities of fibre measures, the one on pairs of frames, which are tuples of `2 (ϱ + 1)` vectors
with an invertible Gram matrix, by the one on frames. Here a fibre measure enters only through the
relation of being at most it (`Analysis.LeFibreMeasure`); the measure over `Z` is computed directly in
coordinates as a lower bound, and the fibre measure on frames is used as an upper bound.

* `PoincareMap.RealPlace.lintegral_eq_lintegral_complexSquaredRadiusDensity_mul_dualFrameOfGram`: Lebesgue measure on the
  tuples dual to the frame, in terms of their Gram matrix and of `R°`.
* `PoincareMap.RealPlace.leGramFibre_gramSectionMeasure`: the law of `s γ_Z e`, with a density proportional
  to `PoincareMap.RealPlace.gramDiscReal Z ^ (|κ| - 1)`, is at most the fibre measure.
* `PoincareMap.RealPlace.lintegral_gramSection_le`: the mean value inequality for the integral of
  `f (s' γ_Z s)` over `s, s'` in `R°` and `Z` in `Ω`.

Notions from other files:
* `fixerHaar 𝔰`: the measure `du dh` on `R°`, with `u = unipotentOf q` for Lebesgue measure `dq` and
  `embedH h` for the Haar probability measure `dh` on `U(κ)`.
* `frameCols`, `dualCols`, `isotropicCols`, `definiteCols`, `freeCols`: the matrices with the
  columns `(e₁, …, e_ϱ, z)`, `e*_b`, `e_b`, `x_i`, and `(e_b, x_i)` respectively.
* `J₁`: the hermitian form on the space with the basis `e_b, x_i, z, e*_b`, which pairs `e_b` with
  `e*_b`, is the identity on `X₀` and is `-1` at `z`.
* `top`, `k`, `k₀`: the last index of the frame, the number `|κ|` and a chosen element of `κ`.
* `embedH h`: the element of `G₁` that acts by `h` on `X₀` and fixes the other basis vectors.
* `hermOfReal t`: the hermitian matrix with the real coordinates `t`.

## Relation to the literature

Source: undetermined.

Part of the bound on the open cell for the Bessel integrals at a real place; see
`New.BesselPoincare.LocalBesselSystems`. For fibre measures of the Gram map compare Siegel, Über die
analytische Theorie der quadratischen Formen, Ann. of Math. 36 (1935).
-/

open Analysis ClassField DiscreteSeries Existence MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap.RealPlace

open Matrix MeasureTheory Measure Shape ENNReal Complex Fin Fintype Norms.L2Operator
  Floors.FloorGroups

variable {𝔰 : Shape}

/-- The measure on `G₁` that is the law of `s γ_Z`, for `Z` in the open cell and `s` in the fixer
`R°` of the frame, under `dZ ds` with the density `2 ^ (-ϱ) π ^ k 𝗀(Z) ^ (k - 1) / (k - 1)!`. Here
`γ_Z = PoincareMap.RealPlace.gramSection Z` and `𝗀 = PoincareMap.RealPlace.gramDiscReal`. -/
def gramSectionMeasure (𝔰 : Shape) : Measure 𝔰.G₁ :=
  (((volume.restrict 𝔰.openCell).prod (fixerHaar 𝔰)).withDensity
      fun p : 𝔰.FrameMatrix × 𝔰.G₁ ↦ ENNReal.ofReal
        (sphereDensity 𝔰.k 1 / 2 ^ (𝔰.ϱ + 1) * gramDiscReal p.1 ^ (𝔰.k - 1))).map
    fun p : 𝔰.FrameMatrix × 𝔰.G₁ ↦ p.2 * gramSection p.1

instance : SFinite (gramSectionMeasure 𝔰) := by
  unfold gramSectionMeasure
  infer_instance

/-- Let `T = hermOfReal t`, let `Z` be invertible and put `T' = Z⁻¹ᴴ T Z⁻¹`. If
`1 + T'_{last,last} ≥ 0`, then for all `s` in `G₁` the tuple `s (dualFrameOfGram T') Z` has the
Gram matrix `T`, that is, its Gram coordinates `gramCoords` are `t`. -/
theorem gramCoords_dualFrameOfGram_mul {Z : 𝔰.FrameMatrix} (hZ : Z.det ≠ 0)
    {t : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℝ}
    (h_corner : 0 ≤ 1 + ((Z⁻¹ᴴ * hermOfReal t * Z⁻¹) 𝔰.top 𝔰.top).re) (s : 𝔰.G₁) :
    gramCoords 𝔰.J₁ (s.val.val * dualFrameOfGram (Z⁻¹ᴴ * hermOfReal t * Z⁻¹) * Z) = t := by
  rw [Matrix.mul_assoc, gramCoords_U_mul, gramCoords_eq_iff, gram_mul,
    gram_dualFrameOfGram (by simp [Matrix.mul_assoc]) h_corner]
  simp [← Matrix.mul_assoc, ← conjTranspose_mul, hZ]

/-- Let `𝔰` be a shape with `ϱ` hyperbolic pairs and index set `κ`, and let `k = |κ|`. Let `Z` lie
in the open cell `𝔰.openCell`: `Z` is invertible and the last diagonal entry of `Z⁻¹` has absolute
value less than 1. Let `𝗀(Z) = gramDiscReal Z` be `|det Z|²` minus the squared absolute value of the
leading minor of order `ϱ` of `Z`. Take the mass `complexSquaredRadiusDensity` of the sphere in `ℂ ^ k` of squared
radius `oneSubSqNormInvLastDiagonal Z = 𝗀(Z) / |det Z|²`, and multiply it by
`|det Z| ^ (2 (k - 1)) 2 ^ (-ϱ)`. The result is the density
`2 ^ (-(ϱ + 1)) sphereDensity k 1 · 𝗀(Z) ^ (k - 1)` of `PoincareMap.RealPlace.gramSectionMeasure`. -/
theorem enorm_det_pow_mul_complexSquaredRadiusDensity {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    ‖Z.det‖ₑ ^ (2 * (𝔰.k - 1)) * (2 ^ 𝔰.ϱ)⁻¹ * complexSquaredRadiusDensity 𝔰.k (oneSubSqNormInvLastDiagonal Z) =
      ENNReal.ofReal (sphereDensity 𝔰.k 1 / 2 ^ (𝔰.ϱ + 1) * gramDiscReal Z ^ (𝔰.k - 1)) := by
  have h_real : sphereDensity 𝔰.k 1 / 2 ^ (𝔰.ϱ + 1) * gramDiscReal Z ^ (𝔰.k - 1) =
      ‖Z.det‖ ^ (2 * (𝔰.k - 1)) * (2 ^ 𝔰.ϱ)⁻¹ *
        (sphereDensity 𝔰.k (oneSubSqNormInvLastDiagonal Z) / 2) := by
    simp only [sphereDensity, gramDiscReal_eq_norm_det_sq_mul (det_ne_zero_of_mem_openCell hZ)]
    ring
  rw [h_real, complexSquaredRadiusDensity_of_pos (oneSubSqNormInvLastDiagonal_pos hZ), ENNReal.ofReal_mul (by positivity)]
  simp [ENNReal.ofReal_mul, ENNReal.ofReal_pow, ENNReal.ofReal_inv_of_pos]

/-- The integral of `K ≥ 0` over the tuples `J₁ e Z + R p` with `Z` in the open cell, where `e` is
the frame and `R = 𝔰.freeCols`, is at most its integral over all tuples. -/
theorem setLIntegral_openCell_frame_coords_le
    {K : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ Z : 𝔰.FrameMatrix in 𝔰.openCell, ∫⁻ p : Matrix (Fin 𝔰.ϱ ⊕ 𝔰.κ) (Fin (𝔰.ϱ + 1)) ℂ,
        K (𝔰.J₁ * 𝔰.frameCols * Z + 𝔰.freeCols * p) ≤
      ∫⁻ y : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ, K y := by
  have h_vol : MeasurePreserving fun p : 𝔰.FrameMatrix × Matrix (Fin 𝔰.ϱ ⊕ 𝔰.κ) (Fin (𝔰.ϱ + 1)) ℂ ↦
      𝔰.J₁ * 𝔰.frameCols * p.1 + 𝔰.freeCols * p.2 :=
    measurePreserving_mul_mul_add_mul conjTranspose_frameCols_mul_self
      conjTranspose_freeCols_mul_self frameCols_gram_freeCols
      card_frame_add_card_free
  rw [← h_vol.lintegral_comp hK, volume_eq_prod, lintegral_prod _ (by fun_prop)]
  exact setLIntegral_le_lintegral _ _

-- Keeps definitional checks from unfolding the finite sums.
/-- Let `e = 𝔰.frameCols` be the matrix with the columns `e₁, …, e_ϱ, z` of the frame and `𝔰.J₁` the
matrix of the hermitian form that defines `G₁`. The measure `gramSectionMeasure 𝔰` is the law of
`s γ_Z` under `2 ^ (-ϱ) π ^ k / (k - 1)! · 𝗀(Z) ^ (k - 1) dZ ds`, where `Z` runs over the open cell,
`s` over the fixer of `e` with `ds = fixerHaar 𝔰`, `γ_Z = gramSection Z`, `k = |κ|`, and
`𝗀(Z) = gramDiscReal Z` is `|det Z|²` less the squared absolute value of the leading minor of order
`ϱ`. The image `l` of this measure under `g ↦ g e` is at most the fibre measure `dY / dT` of the
Gram map `Y ↦ T = Yᴴ J₁ Y` over the Gram matrix `T₀` of `e`. Here `dY` is Lebesgue measure on the
matrices `Y` of the size of `e`, and `dT` is Lebesgue measure in the real coordinates of `T`
(`hermOfReal`). By the definition of `LeGramFibre` this means: if `K ≥ 0` is lower semicontinuous
and `∫_{T(Y) ∈ S} K dY ≤ C vol(S)` for all open `S` inside some neighbourhood of `T₀`, then
`∫ K dl ≤ C`. -/
theorem leGramFibre_gramSectionMeasure :
    LeGramFibre 𝔰.J₁ 𝔰.frameCols (gramSectionMeasure 𝔰) := by
  -- The tuples with `Z` in the open cell have the coordinates `tuple t (Z, s)`, with the density
  -- `density t (Z, s)` for `dt` and `μ = dZ ds`. At the coordinates `t₀` of the Gram matrix of `e`
  -- the point is `s γ_Z e` and the sphere has the squared radius `oneSubSqNormInvLastDiagonal Z`.
  let μ : Measure (𝔰.FrameMatrix × 𝔰.G₁) := (volume.restrict 𝔰.openCell).prod (fixerHaar 𝔰)
  let congrGram (t : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℝ) (Z : 𝔰.FrameMatrix) :
      𝔰.FrameMatrix := Z⁻¹ᴴ * hermOfReal t * Z⁻¹
  let tuple (t : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℝ) (p : 𝔰.FrameMatrix × 𝔰.G₁) :
      Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ :=
    p.2.val.val * dualFrameOfGram (congrGram t p.1) * p.1
  let density (t : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℝ) (p : 𝔰.FrameMatrix × 𝔰.G₁) : ℝ≥0∞ :=
    ‖p.1.det‖ₑ ^ (2 * (𝔰.k - 1)) * (2 ^ 𝔰.ϱ)⁻¹ *
      complexSquaredRadiusDensity 𝔰.k (1 + (congrGram t p.1 𝔰.top 𝔰.top).re)
  let t₀ : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℝ := gramCoords 𝔰.J₁ 𝔰.frameCols
  have ht₀ : hermOfReal t₀ = 𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.frameCols :=
    hermOfReal_gramCoords IsHermitianInvolution.isHermitian _
  have h_cell : ∀ᵐ p ∂μ, p.1 ∈ 𝔰.openCell :=
    quasiMeasurePreserving_fst.ae (ae_restrict_mem isOpen_openCell.measurableSet)
  have h_corner (Z : 𝔰.FrameMatrix) :
      1 + (congrGram t₀ Z 𝔰.top 𝔰.top).re = oneSubSqNormInvLastDiagonal Z := by
    simp only [congrGram, ht₀, one_add_inv_frameGram_inv_top]
  have h_fibre (t : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℝ) :
      ∀ᵐ p ∂μ, density t p ≠ 0 → gramCoords 𝔰.J₁ (tuple t p) = t := by
    filter_upwards [h_cell] with p hp h_ne_zero
    have h_pos : 0 < 1 + (congrGram t p.1 𝔰.top 𝔰.top).re :=
      Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul h_ne_zero)
    exact gramCoords_dualFrameOfGram_mul (det_ne_zero_of_mem_openCell hp) h_pos.le p.2
  have h_cont : ∀ᵐ p ∂μ, ContinuousAt (tuple · p) t₀ ∧ ContinuousAt (density · p) t₀ := by
    filter_upwards [h_cell] with p hp
    have h_mass : ContinuousAt (fun t ↦ complexSquaredRadiusDensity 𝔰.k (1 + (congrGram t p.1 𝔰.top 𝔰.top).re)) t₀ :=
      (continuousAt_complexSquaredRadiusDensity (oneSubSqNormInvLastDiagonal_pos hp)).comp_of_eq (by fun_prop)
        (h_corner p.1)
    exact ⟨by fun_prop, ENNReal.Tendsto.const_mul h_mass (.inr (by finiteness))⟩
  have h_le (K : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ → ℝ≥0∞) (hK : Measurable K) :
      ∫⁻ t in Set.univ, ∫⁻ p, density t p * K (tuple t p) ∂μ ≤ ∫⁻ y, K y := calc
    _ = ∫⁻ Z in 𝔰.openCell, ∫⁻ t, ∫⁻ s, density t (Z, s) * K (tuple t (Z, s)) ∂fixerHaar 𝔰 := by
      rw [restrict_univ, lintegral_lintegral_swap (by fun_prop), lintegral_prod _ (by fun_prop)]
      exact lintegral_congr fun Z ↦ lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ Z in 𝔰.openCell, ∫⁻ p : Matrix (Fin 𝔰.ϱ ⊕ 𝔰.κ) (Fin (𝔰.ϱ + 1)) ℂ,
          K (𝔰.J₁ * 𝔰.frameCols * Z + 𝔰.freeCols * p) := by
      refine setLIntegral_congr_fun isOpen_openCell.measurableSet fun Z hZ ↦ ?_
      simp (disch := fun_prop) only [density, tuple, congrGram, lintegral_const_mul,
        lintegral_eq_dualFrameOfGram_mul (det_ne_zero_of_mem_openCell hZ) hK]
    _ ≤ ∫⁻ y, K y := setLIntegral_openCell_frame_coords_le hK
  have h_density : ∀ᵐ p ∂μ, density t₀ p =
      ENNReal.ofReal (sphereDensity 𝔰.k 1 / 2 ^ (𝔰.ϱ + 1) * gramDiscReal p.1 ^ (𝔰.k - 1)) :=
    h_cell.mono fun p hp ↦ by simp only [density, h_corner, enorm_det_pow_mul_complexSquaredRadiusDensity hp]
  have h_point : ∀ᵐ p ∂μ, (p.2 * gramSection p.1).val.val * 𝔰.frameCols = tuple t₀ p :=
    h_cell.mono fun p hp ↦ by simp only [tuple, congrGram, ht₀, Subgroup.coe_mul, Units.val_mul,
      Matrix.mul_assoc p.2.val.val, dualFrameOfGram_mul_eq_gramSection_mul hp]
  have h_law : (gramSectionMeasure 𝔰).map (fun g : 𝔰.G₁ ↦ g.val.val * 𝔰.frameCols) =
      (μ.withDensity (density t₀)).map (tuple t₀) := by
    rw [gramSectionMeasure, Measure.map_map (by fun_prop) (by fun_prop),
      ← withDensity_congr_ae h_density]
    exact Measure.map_congr (withDensity_absolutelyContinuous μ (density t₀) h_point)
  rw [LeGramFibre, h_law]
  exact .of_coordinates (ψ := tuple) (w := density) (by fun_prop) (by fun_prop) (by fun_prop)
    Filter.univ_mem (fun t _ ↦ h_fibre t) h_cont h_le

/-- For measurable `f ≥ 0` on `G₁`, the integral of `f (s' γ_Z s)` over
`s, s'` in the fixer `R°` of the frame and `Z` in the open cell, with density `c 𝗀(Z) ^ (k - 1)`, is
at most the integral of `f` over `G₁` for Haar measure. Here `γ_Z = PoincareMap.RealPlace.gramSection Z` is
the element with the matrix `Z` of products of the frame `e` with `γ_Z e`, `k = |κ|`,
`r = k + 2 ϱ + 1`, `c = MatrixAlgebra.Shape.openCellConst` is `vol U(k) / vol U(r)` times the area of the unit
sphere in `ℂ ^ k`, and `𝗀 = PoincareMap.RealPlace.gramDiscReal` is `|det Z|²` less the squared absolute
value of the leading minor of order `ϱ`. -/
theorem lintegral_gramSection_le {f : 𝔰.G₁ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ Z : 𝔰.FrameMatrix in 𝔰.openCell,
        ENNReal.ofReal (𝔰.openCellConst * gramDiscReal Z ^ (𝔰.k - 1)) *
          ∫⁻ s' : 𝔰.G₁, ∫⁻ s : 𝔰.G₁, f (s' * gramSection Z * s) ∂fixerHaar 𝔰 ∂fixerHaar 𝔰 ≤
      ∫⁻ γ : 𝔰.G₁, f γ := by
  -- The image of `gramSectionMeasure 𝔰` is at most the fibre measure on frames, so its
  -- convolution with `fixerHaar 𝔰` is at most `ratio` times Haar measure.
  let ratio : ℝ := volU 𝔰.r / volU 𝔰.k / 2 ^ (𝔰.ϱ + 1)
  have h_volU_r_pos : 0 < volU 𝔰.r := volU_pos 𝔰.r
  have h_volU_k_pos : 0 < volU 𝔰.k := volU_pos 𝔰.k
  have h_ratio_pos : 0 < ratio := by positivity
  have h_const (Z : 𝔰.FrameMatrix) : ratio * (𝔰.openCellConst * gramDiscReal Z ^ (𝔰.k - 1)) =
      sphereDensity 𝔰.k 1 / 2 ^ (𝔰.ϱ + 1) * gramDiscReal Z ^ (𝔰.k - 1) := by
    simp only [ratio, openCellConst]
    field
  rw [← ENNReal.mul_le_mul_iff_right (ofReal_pos.2 h_ratio_pos).ne' ofReal_ne_top]
  calc
    _ = ∫⁻ Z in 𝔰.openCell,
          ENNReal.ofReal (sphereDensity 𝔰.k 1 / 2 ^ (𝔰.ϱ + 1) * gramDiscReal Z ^ (𝔰.k - 1)) *
            ∫⁻ s', ∫⁻ s, f (s' * gramSection Z * s) ∂fixerHaar 𝔰 ∂fixerHaar 𝔰 := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      simp only [← mul_assoc, ← ENNReal.ofReal_mul h_ratio_pos.le, h_const]
    _ = ∫⁻ g, ∫⁻ s, f (g * s) ∂fixerHaar 𝔰 ∂gramSectionMeasure 𝔰 := by
      rw [gramSectionMeasure, lintegral_map (by fun_prop) (by fun_prop),
        lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
        lintegral_prod _ (by fun_prop)]
      exact lintegral_congr fun Z ↦ (lintegral_const_mul _ (by fun_prop)).symm
    _ = ∫⁻ γ, f γ ∂gramSectionMeasure 𝔰 ∗ₘ fixerHaar 𝔰 := (lintegral_mconv hf).symm
    _ ≤ ENNReal.ofReal ratio * ∫⁻ γ, f γ := by
      grw [leGramFibre_gramSectionMeasure.mconv_fixerHaar_le, lintegral_smul_measure, smul_eq_mul]

end PoincareMap.RealPlace

end
