module

public import KeyTheorems.PoincareMap.RealPlace.OpenCell.DualFrameMeasures

/-!
# Coordinates for a Gram fibre

Lebesgue measure on tuples dual to the frame is computed using the
Gram matrix and the measure on the frame fixer. Moving from the
dual frame to the given frame relates these coordinates to the
Gram section.

## Relation to the literature

Source: undetermined.
-/

open Analysis ClassField DiscreteSeries Existence MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap.RealPlace

open Matrix MeasureTheory Measure Shape ENNReal Complex Fin Fintype Norms.L2Operator
  Floors.FloorGroups

variable {𝔰 : Shape}

/-- Coordinates for the last vector `-z + ∑ a_b e_b + x` of a tuple dual to the frame
`(e₁, …, e_ϱ, z)`, where `v = (a, x)` and `x` lies in `X₀ = ℂ ^ κ`, of dimension `k = |κ|` and with
the basis `x_i`. Fix `u = unipotentOf q`, an element of the unipotent group `𝖴⁰` fixing the frame.
Write the vector as `u · embedH h` applied to `-z + ∑ c_b e_b + √(1 + r) x_{k₀}`, where `p = (c, r)`
and `r` is the product of the vector with itself. Here `k₀` is the chosen element of `κ`, `h` lies
in `U(κ)`, and `embedH h` acts as `h` on `X₀` and as the identity elsewhere. Then Lebesgue measure
`dv` is `complexSquaredRadiusDensity k (1 + r) dc dr dh`, with `dh` the Haar probability measure. -/
theorem lintegral_neg_single_add_freeCols_mulVec_eq {K : (𝔰.BesselIndex → ℂ) → ℝ≥0∞}
    (hK : Measurable K) (q : 𝔰.UnipotentParams) :
    ∫⁻ v : Fin 𝔰.ϱ ⊕ 𝔰.κ → ℂ, K (-Pi.single 𝔰.z (1 : ℂ) + 𝔰.freeCols *ᵥ v) =
      ∫⁻ p : (Fin 𝔰.ϱ → ℂ) × ℝ, complexSquaredRadiusDensity 𝔰.k (1 + p.2) * ∫⁻ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
        K ((unipotentOf q * embedH h).val.val *ᵥ (-Pi.single 𝔰.z 1 + 𝔰.isotropicCols *ᵥ p.1 +
          𝔰.definiteCols *ᵥ √(1 + p.2) • Pi.single 𝔰.k₀ 1)) := by
  -- On these vectors `h` rotates `x` and `u` translates `a`.
  have h_act (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (a : Fin 𝔰.ϱ → ℂ) (x : 𝔰.κ → ℂ) :
      (unipotentOf q * embedH h).val.val *ᵥ
          (-Pi.single 𝔰.z 1 + 𝔰.isotropicCols *ᵥ a + 𝔰.definiteCols *ᵥ x) =
        -Pi.single 𝔰.z 1 + 𝔰.isotropicCols *ᵥ (a + q.1 *ᵥ h.val.val *ᵥ x) +
          𝔰.definiteCols *ᵥ h.val.val *ᵥ x := by
    simp [funext_iff, val_unipotentOf_coe, val_toBesselH_apply_coe, mulVec, dotProduct, Matrix.mul_apply, one_apply, Pi.single_apply]
  let translated (a : Fin 𝔰.ϱ → ℂ) (x : 𝔰.κ → ℂ) : ℝ≥0∞ :=
    K (-Pi.single 𝔰.z 1 + 𝔰.isotropicCols *ᵥ (a + q.1 *ᵥ x) + 𝔰.definiteCols *ᵥ x)
  calc
    -- split `v = (a, x)` and translate `a` by `q.1 x`
    _ = ∫⁻ x : 𝔰.κ → ℂ, ∫⁻ a : Fin 𝔰.ϱ → ℂ, translated a x := by
      rw [← Floors.measurePreserving_sumElim.lintegral_comp (by fun_prop), volume_eq_prod,
        lintegral_prod_symm _ (by fun_prop)]
      simp only [fromCols_mulVec_sumElim, ← add_assoc]
      exact lintegral_congr fun x : 𝔰.κ → ℂ ↦ (lintegral_add_right_eq_self _ (q.1 *ᵥ x)).symm
    -- polar coordinates in `x`
    _ = ∫⁻ r : ℝ, complexSquaredRadiusDensity 𝔰.k r *
          ∫⁻ h : U 1, ∫⁻ a, translated a (h.val.val *ᵥ √r • Pi.single 𝔰.k₀ 1) := by
      rw [Floors.lintegral_eq_polar 𝔰.k₀ (by fun_prop), ← lintegral_indicator measurableSet_Ioi]
      simp only [complexSquaredRadiusDensity, Set.indicator_mul_left]
    -- shift `r` by one and integrate in `h` before `a`
    _ = ∫⁻ p : (Fin 𝔰.ϱ → ℂ) × ℝ, complexSquaredRadiusDensity 𝔰.k (1 + p.2) *
          ∫⁻ h : U 1, translated p.1 (h.val.val *ᵥ √(1 + p.2) • Pi.single 𝔰.k₀ 1) := by
      rw [← lintegral_add_left_eq_self _ 1, volume_eq_prod, lintegral_prod_symm _ (by fun_prop)]
      refine lintegral_congr fun r : ℝ ↦ ?_
      rw [lintegral_lintegral_swap (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
    _ = _ := by simp only [translated, h_act]

/-- Coordinates on the tuples dual to the frame `e = (e₁, …, e_ϱ, z)`, which are the `J₁ e + R p`:
here `e` is `frameCols`, and `R` is `freeCols`, whose columns are the `e_b` and the basis vectors
`x_i` of `X₀ = ℂ ^ κ`. Write such a tuple as `s y(T)`, where `T = hermOfReal t` is its Gram matrix,
with real coordinates `t`, `y(T) = dualFrameOfGram T` is the standard dual tuple with the Gram
matrix `T`, and `s` lies in the fixer `R°` of the frame, with its measure `ds = fixerHaar 𝔰`. Then
Lebesgue measure `dp` is `2 ^ (-ϱ) complexSquaredRadiusDensity k r dt ds`, where `k = |κ|` and
`r = 1 + T_{last,last}`. -/
theorem lintegral_eq_lintegral_complexSquaredRadiusDensity_mul_dualFrameOfGram
    {K : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ p : Matrix (Fin 𝔰.ϱ ⊕ 𝔰.κ) (Fin (𝔰.ϱ + 1)) ℂ, K (𝔰.J₁ * 𝔰.frameCols + 𝔰.freeCols * p) =
      ∫⁻ t : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℝ,
        (2 ^ 𝔰.ϱ)⁻¹ * complexSquaredRadiusDensity 𝔰.k (1 + (hermOfReal t 𝔰.top 𝔰.top).re) *
          ∫⁻ s : 𝔰.G₁, K (s.val.val * dualFrameOfGram (hermOfReal t)) ∂fixerHaar 𝔰 := by
  -- Choose the first `ϱ` vectors, which fixes the upper left block of `T` and the unipotent part
  -- of `s`, and then the last vector.
  let firstCols (t : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ) : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) ℂ :=
    𝔰.dualCols + 𝔰.isotropicCols * ((2⁻¹ : ℂ) • hermOfReal t)
  let lastIntegral (Y : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) ℂ) : ℝ≥0∞ :=
    ∫⁻ v : Fin 𝔰.ϱ ⊕ 𝔰.κ → ℂ, K (joinCol (finSumUnitEquiv 𝔰.ϱ) (Y, -Pi.single 𝔰.z 1 + 𝔰.freeCols *ᵥ v))
  let tuple (p : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ × (Fin 𝔰.ϱ → ℂ) × ℝ) :
      Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ :=
    joinCol (finSumUnitEquiv 𝔰.ϱ) (firstCols p.1, -Pi.single 𝔰.z 1 + 𝔰.isotropicCols *ᵥ p.2.1 +
      𝔰.definiteCols *ᵥ √(1 + p.2.2) • Pi.single 𝔰.k₀ 1)
  let movedIntegrand (p : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ × (Fin 𝔰.ϱ → ℂ) × ℝ) (s : 𝔰.G₁) : ℝ≥0∞ :=
    K (s.val.val * tuple p)
  -- A dual tuple is given by its first `ϱ` vectors and its last one.
  have h_split (p : Matrix (Fin 𝔰.ϱ ⊕ 𝔰.κ) (Fin 𝔰.ϱ) ℂ) (v : Fin 𝔰.ϱ ⊕ 𝔰.κ → ℂ) :
      𝔰.J₁ * 𝔰.frameCols + 𝔰.freeCols * joinCol (finSumUnitEquiv 𝔰.ϱ) (p, v) = joinCol (finSumUnitEquiv 𝔰.ϱ)
        (𝔰.dualCols + 𝔰.freeCols * p, -Pi.single 𝔰.z 1 + 𝔰.freeCols *ᵥ v) := by
    simp [← ext_iff, forall_fin_succ', mul_joinCol, splitGram, middleGram,
      Matrix.mul_apply, one_apply, Pi.single_apply]
  -- With the first `ϱ` vectors fixed, integrate over the last one; `h` fixes the first ones.
  have h_last_vector (t : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ) (q : 𝔰.UnipotentParams) :
      lastIntegral ((unipotentOf q).val.val * firstCols t) =
        ∫⁻ p : (Fin 𝔰.ϱ → ℂ) × ℝ, complexSquaredRadiusDensity 𝔰.k (1 + p.2) *
          ∫⁻ h : U 1, movedIntegrand (t, p) (unipotentOf q * embedH h) := by
    have h_first (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) : (unipotentOf q * embedH h).val.val * firstCols t =
        (unipotentOf q).val.val * firstCols t := by
      simp [firstCols, coe_embedH, actOnCols, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul,
        Matrix.sub_mul, inclMatrix_gram_eq_zero, inclMatrix_gram_mul_eq_zero]
    simp only [movedIntegrand, tuple, mul_joinCol, h_first]
    exact lintegral_neg_single_add_freeCols_mulVec_eq (K := fun v : 𝔰.BesselIndex → ℂ ↦
      K (joinCol (finSumUnitEquiv 𝔰.ϱ) ((unipotentOf q).val.val * firstCols t, v))) (by fun_prop) q
  -- The measure preserving `φ` gives `t` by its upper left block, the rest of the last column of
  -- `hermOfReal t` and its corner.
  obtain ⟨φ, φ_vol, φ_apply⟩ := exists_measurePreserving_hermCorner (finSumUnitEquiv 𝔰.ϱ)
  calc
    _ = ∫⁻ p : Matrix (Fin 𝔰.ϱ ⊕ 𝔰.κ) (Fin 𝔰.ϱ) ℂ, lastIntegral (𝔰.dualCols + 𝔰.freeCols * p) := by
      rw [← (measurePreserving_joinCol (finSumUnitEquiv 𝔰.ϱ)).lintegral_comp (by fun_prop),
        volume_eq_prod, lintegral_prod _ (by fun_prop)]
      simp only [lastIntegral, h_split]
    _ = (2 ^ 𝔰.ϱ)⁻¹ * ∫⁻ t : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ, ∫⁻ q : 𝔰.UnipotentParams,
          lastIntegral ((unipotentOf q).val.val * firstCols t) :=
      lintegral_eq_unipotent_coords (by fun_prop)
    _ = ∫⁻ p : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ × (Fin 𝔰.ϱ → ℂ) × ℝ,
          (2 ^ 𝔰.ϱ)⁻¹ * complexSquaredRadiusDensity 𝔰.k (1 + p.2.2) *
            ∫⁻ s : 𝔰.G₁, movedIntegrand p s ∂fixerHaar 𝔰 := by
      rw [volume_eq_prod (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ), lintegral_prod _ (by fun_prop),
        ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun t ↦ ?_
      rw [lintegral_congr (h_last_vector t), lintegral_lintegral_swap (by fun_prop),
        ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun p ↦ ?_
      rw [lintegral_const_mul _ (by fun_prop), lintegral_fixerHaar_eq_unipotentOf (by fun_prop),
        mul_assoc]
    _ = _ := by
      rw [← φ_vol.lintegral_comp (by fun_prop)]
      refine lintegral_congr fun t ↦ ?_
      have h_tuple : tuple (φ t) = dualFrameOfGram (hermOfReal t) := by
        simp [φ_apply, tuple, firstCols, dualFrameOfGram, re_hermOfReal_apply_self,
          submatrix_hermOfReal t (castSucc_injective _), finSumUnitEquiv, Function.comp_def]
      simp only [movedIntegrand, h_tuple]
      simp [φ_apply, re_hermOfReal_apply_self, finSumUnitEquiv]

/-! ### The fibre measure on frames, over the matrix of products with the standard frame -/

/-- Coordinates on the tuples `y = J₁ e Z + R p` whose products with the frame
`e = (e₁, …, e_ϱ, z) = 𝔰.frameCols` form the invertible matrix `Z`, where `R = 𝔰.freeCols` has the
columns `e_b` and `x_i`. Write `y = y' Z`, so that `y'` is dual to the frame and has the Gram matrix
`T' = Z⁻¹ᴴ T Z⁻¹` if `y` has the Gram matrix `T = hermOfReal t`. Then `y' = s · dualFrameOfGram T'`
is the standard dual tuple with the Gram matrix `T'`, moved by an element `s` of the fixer `𝖴⁰ U(κ)`
of the frame, and Lebesgue measure `dp` is `|det Z| ^ (2 (k - 1)) 2 ^ (-ϱ) complexSquaredRadiusDensity k r dt ds`,
where `k = |κ|` and `r = 1 + T'_{last,last}`. Here `complexSquaredRadiusDensity k r` is the mass
`π ^ k r ^ (k - 1) / (k - 1)!` of the sphere `⟨x, x⟩ = r` in `ℂ ^ k` if `r > 0`, and `0` otherwise;
`ds = fixerHaar 𝔰` is Lebesgue measure in the parameter of `unipotentOf` on `𝖴⁰` times the Haar
probability measure on `U(κ)`; and `s.val.val` is the matrix of `s`. -/
theorem lintegral_eq_dualFrameOfGram_mul {Z : 𝔰.FrameMatrix} (hZ : Z.det ≠ 0)
    {K : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ p : Matrix (Fin 𝔰.ϱ ⊕ 𝔰.κ) (Fin (𝔰.ϱ + 1)) ℂ, K (𝔰.J₁ * 𝔰.frameCols * Z + 𝔰.freeCols * p) =
      ∫⁻ t : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℝ,
        ‖Z.det‖ₑ ^ (2 * (𝔰.k - 1)) * (2 ^ 𝔰.ϱ)⁻¹ *
            complexSquaredRadiusDensity 𝔰.k (1 + ((Z⁻¹ᴴ * hermOfReal t * Z⁻¹) 𝔰.top 𝔰.top).re) *
          ∫⁻ s : 𝔰.G₁, K (s.val.val * dualFrameOfGram (Z⁻¹ᴴ * hermOfReal t * Z⁻¹) * Z)
            ∂fixerHaar 𝔰 := by
  -- The substitution costs `|det Z| ^ (2 (ϱ + k))` in `dp` and `|det Z| ^ (2 (ϱ + 1))` in `dT`.
  let dualIntegrand (T : 𝔰.FrameMatrix) : ℝ≥0∞ :=
    (2 ^ 𝔰.ϱ)⁻¹ * complexSquaredRadiusDensity 𝔰.k (1 + (T 𝔰.top 𝔰.top).re) *
      ∫⁻ s : 𝔰.G₁, K (s.val.val * dualFrameOfGram T * Z) ∂fixerHaar 𝔰
  have h_exp : 2 * card (Fin 𝔰.ϱ ⊕ 𝔰.κ) = 2 * (𝔰.k - 1) + 2 * card (Fin (𝔰.ϱ + 1)) := by
    grind [card_sum, card_fin, card_pos_iff.2 (⟨𝔰.k₀⟩ : Nonempty 𝔰.κ)]
  calc
    _ = ‖Z.det‖ₑ ^ (2 * card (Fin 𝔰.ϱ ⊕ 𝔰.κ)) * ∫⁻ p : Matrix (Fin 𝔰.ϱ ⊕ 𝔰.κ) (Fin (𝔰.ϱ + 1)) ℂ,
          K ((𝔰.J₁ * 𝔰.frameCols + 𝔰.freeCols * p) * Z) := by
      rw [lintegral_eq_det_mul_comp_mul_mul (P := 1) (by simp) hZ (by fun_prop)]
      simp [Matrix.add_mul, Matrix.mul_assoc]
    _ = ‖Z.det‖ₑ ^ (2 * card (Fin 𝔰.ϱ ⊕ 𝔰.κ)) * ∫⁻ t, dualIntegrand (hermOfReal t) := by
      rw [lintegral_eq_lintegral_complexSquaredRadiusDensity_mul_dualFrameOfGram (K := fun y ↦ K (y * Z))
        (by fun_prop)]
    _ = ‖Z.det‖ₑ ^ (2 * (𝔰.k - 1)) * ∫⁻ t, dualIntegrand (Z⁻¹ᴴ * hermOfReal t * Z⁻¹) := by
      rw [lintegral_eq_det_mul_comp_congruence hZ (G := fun T ↦ dualIntegrand (Z⁻¹ᴴ * T * Z⁻¹))
        (by fun_prop), h_exp, pow_add, mul_assoc]
      simp [← Matrix.mul_assoc, ← conjTranspose_mul, hZ]
    _ = _ := by simp (disch := finiteness) only [dualIntegrand, mul_assoc, lintegral_const_mul']

/-- The Gram matrix of the frame is `diag(0, …, 0, -1)`; so its congruence by `Z⁻¹` is `-ζᴴ ζ` for
the last row `ζ` of `Z⁻¹`. -/
theorem inv_frameGram_inv_apply (Z : 𝔰.FrameMatrix) (a b : Fin (𝔰.ϱ + 1)) :
    (Z⁻¹ᴴ * (𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.frameCols) * Z⁻¹) a b =
      -(starRingEnd ℂ (Z⁻¹ 𝔰.top a) * Z⁻¹ 𝔰.top b) := by
  rw [frameCols_J₁_gram, Matrix.mul_assoc, Matrix.mul_apply]
  simp [Matrix.diagonal_mul, Pi.single_apply, mul_ite, ite_mul]

/-- For the congruence `T` by `Z⁻¹` of the Gram matrix of the frame, `1 + T_{last,last}` is
`oneSubSqNormInvLastDiagonal Z = 1 - |ξ|²`, with `ξ` the last diagonal entry of `Z⁻¹`. -/
theorem one_add_inv_frameGram_inv_top (Z : 𝔰.FrameMatrix) :
    1 + ((Z⁻¹ᴴ * (𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.frameCols) * Z⁻¹) 𝔰.top 𝔰.top).re =
      oneSubSqNormInvLastDiagonal Z := by
  rw [inv_frameGram_inv_apply, conj_mul', ← Complex.ofReal_pow, neg_re, ofReal_re,
    oneSubSqNormInvLastDiagonal, inverseLastDiagonalEntry, sub_eq_add_neg]

/-- Let `ζ` be the last row of `Z⁻¹`. Row `a < ϱ` of `dualFrameCoefficientsInFrame Z Zᴴ` is row `a` of `-ζᴴ ζ`,
halved in the first `ϱ` columns. The matrix `dualFrameCoefficientsInFrame Z W` is built from the last row of `Z⁻¹`
and the last column of `W⁻¹`. -/
theorem dualFrameCoefficientsInFrame_conjTranspose_castSucc_apply (Z : 𝔰.FrameMatrix) (a : Fin 𝔰.ϱ)
    (b : Fin (𝔰.ϱ + 1)) :
    dualFrameCoefficientsInFrame Z Zᴴ a.castSucc b =
      (if b = 𝔰.top then 1 else 2⁻¹) * -(starRingEnd ℂ (Z⁻¹ 𝔰.top a.castSucc) * Z⁻¹ 𝔰.top b) := by
  -- The last factor of `dualFrameCoefficientsInFrame` doubles the last column of the product of the others.
  have h_prod : (diagLast (𝔰 := 𝔰) 0 * Zᴴ⁻¹ * (1 - diagLast (𝔰 := 𝔰) 2⁻¹) * Z⁻¹) a.castSucc b =
      2⁻¹ * (starRingEnd ℂ (Z⁻¹ 𝔰.top a.castSucc) * Z⁻¹ 𝔰.top b) := by
    simp [diagLast, Matrix.mul_apply, sum_univ_castSucc, one_apply, diagonal_apply,
      (castSucc_lt_last _).ne', ← conjTranspose_nonsing_inv, mul_comm, mul_left_comm,
      show (1 - 2⁻¹ : ℂ) = 2⁻¹ by norm_num]
  have h_two : diagLast (𝔰 := 𝔰) 2 = diagonal (snoc 1 2) := rfl
  rw [dualFrameCoefficientsInFrame, h_two, Matrix.sub_apply, mul_diagonal, h_prod]
  induction b using lastCases <;> simp [diagLast, one_apply, diagonal_apply,
    mul_right_comm _ _ (2 : ℂ)]

/-- The last row of `dualFrameCoefficientsInFrame Z Zᴴ` is `(0, …, 0, -1)`. For `Z` in the open cell, the columns of
`dualFrameCoefficientsInFrame Z W` at `W = Zᴴ` are the coefficients of `e₁, …, e_ϱ, z` in the tuple `y'` that is
dual to the frame `e` and has `γ_Z e = y' Z`. -/
theorem dualFrameCoefficientsInFrame_conjTranspose_top_apply (Z : 𝔰.FrameMatrix) (b : Fin (𝔰.ϱ + 1)) :
    dualFrameCoefficientsInFrame Z Zᴴ 𝔰.top b = if b = 𝔰.top then -1 else 0 := by
  induction b using lastCases <;>
    simp [dualFrameCoefficientsInFrame, diagLast, Matrix.mul_assoc, (castSucc_lt_last _).ne']

/-- For `Z` in the open cell and `γ_Z = gramSection Z`, the chosen element of `G₁` for which the
products of `e` with `γ_Z e` form `Z`, the image `γ_Z e` of the frame `e = 𝔰.frameCols` is `y' Z`,
where `y'` is the tuple dual to `e` that `PoincareMap.RealPlace.dualFrameOfGram` attaches to the congruence
by `Z⁻¹` of the Gram matrix of `e`. -/
theorem dualFrameOfGram_mul_eq_gramSection_mul {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    dualFrameOfGram (Z⁻¹ᴴ * (𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.frameCols) * Z⁻¹) * Z =
      ((gramSection Z : GL 𝔰.BesselIndex ℂ) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *
        𝔰.frameCols := by
  -- Compare the coefficients of the vectors e_a, x_i, z and e*_a in the two tuples.
  rw [coe_gramSection hZ, gramSectionMatrixOfPair_mul_frameCols, gramSectionFrameImage,
    sqrt_eq_sqrt_oneSubSqNormInvLastDiagonal hZ]
  suffices h_dual : dualFrameOfGram (Z⁻¹ᴴ * (𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.frameCols) * Z⁻¹) =
      𝔰.frameCols * dualFrameCoefficientsInFrame Z Zᴴ +
        𝔰.dualFrameCols * diagLast (𝔰 := 𝔰) (√(oneSubSqNormInvLastDiagonal Z) : ℂ) by rw [h_dual]
  ext (a | (i | i) | a) b
  -- the coefficient of `e_a`
  · rw [dualFrameOfGram_apply_inl, inv_frameGram_inv_apply,
      ← dualFrameCoefficientsInFrame_conjTranspose_castSucc_apply]
    simp [Matrix.mul_apply, one_apply, sum_univ_castSucc]
  -- the coefficient of `x_i`, in either case for the last column and for the others
  · rw [dualFrameOfGram_apply_indexX₀, one_add_inv_frameGram_inv_top]
    induction b using lastCases <;>
      simp [Matrix.mul_apply, one_apply, sum_univ_castSucc, diagLast, diagonal_apply]
  -- the coefficient of `z`
  · rw [dualFrameOfGram_apply_z, ← dualFrameCoefficientsInFrame_conjTranspose_top_apply Z]
    simp [Matrix.mul_apply, one_apply, sum_univ_castSucc]
  -- the coefficient of `e*_a`
  · rw [dualFrameOfGram_apply_eStar]
    induction b using lastCases <;>
      simp [Matrix.mul_apply, one_apply, sum_univ_castSucc, diagLast, diagonal_apply,
        eq_comm, (castSucc_lt_last _).ne]

end PoincareMap.RealPlace

end
