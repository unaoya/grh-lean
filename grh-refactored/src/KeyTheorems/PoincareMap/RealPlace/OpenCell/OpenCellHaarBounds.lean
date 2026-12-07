module

public import KeyTheorems.PoincareMap.DiscreteSeries.Bessel.SchurBound
public import KeyTheorems.PoincareMap.RealPlace.OpenCell.MeanValue
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.AdelicWittExtension

/-!
# Haar integrals bounded through the Bessel quotient

A box in upper triangular matrix entries has finite volume. Unfolding through
the Bessel unipotent group bounds a Haar integral by an integral on the quotient.

## Relation to the literature

Source: undetermined.
-/

/-!
## An unfolding bound over G₁ for suitable weights

`MatrixAlgebra.frameMatrix` is the block of a matrix on the frame; the entries of that block above the
diagonal are coordinates on 𝖴⁰∖𝖴.
-/

open Analysis DiscreteSeries MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

section BoxVolume

open MeasureTheory PoincareMap.RealPlace Subgroup

/-- For `1 ≤ R`, the box of families of entries above the diagonal of a `j × j` complex matrix, all
of norm at most `R`, has volume at most `(2 R) ^ (2 j ^ 2)`. -/
lemma PoincareMap.volume_upperEntries_closedBall_le {j : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    volume (Set.pi ⊤ fun _ : {p : Fin j × Fin j // p.1 < p.2} ↦ Metric.closedBall (0 : ℂ) R) ≤
      ENNReal.ofReal ((2 * R) ^ (2 * j ^ 2)) := by
  -- The box is a product of at most `j ^ 2` discs of area `π R ^ 2 ≤ (2 * R) ^ 2`.
  have h_disc : R ^ 2 * Real.pi ≤ (2 * R) ^ 2 := by nlinarith [Real.pi_le_four, sq_nonneg R]
  have h_card : Fintype.card {p : Fin j × Fin j // p.1 < p.2} ≤ j ^ 2 :=
    (Fintype.card_subtype_le _).trans (by simp [sq])
  suffices h_pow : (R ^ 2 * Real.pi) ^ Fintype.card {p : Fin j × Fin j // p.1 < p.2} ≤
      ((2 * R) ^ 2) ^ j ^ 2 by
    simpa (disch := finiteness) [volume_pi, pow_mul, ← ENNReal.toReal_le_toReal] using h_pow
  grw [h_disc, pow_le_pow_right₀ (by nlinarith) h_card]

/-- The frame is e₁, …, e_ϱ, z and `frameMatrix s` is the block of `s` on its rows and columns. Let
`w, φ ≥ 0` be measurable functions on `G₁`, `w` left invariant under the Bessel subgroup `besselS`
and `φ` of integral at most `K` on each orbit of `𝖴⁰ = besselU0`, the subgroup of the unipotent
group `𝖴 = besselU` fixing the frame. Suppose that every `s ∈ 𝖴` with `φ y ≠ 0` and `φ (s y) ≠ 0`
for some `y` has `frameMatrix s` with entries of norm at most `R`, where `1 ≤ R`. Then `∫ φ w` over
`G₁` is at most `K (2 R) ^ (2 n ^ 2)`, `n = ϱ + 1`, times the integral of `w` over 𝖴∖G₁. -/
lemma PoincareMap.lintegral_mul_le_of_frameMatrix_le {𝔰 : Shape} {w φ : 𝔰.G₁ → ENNReal} {K : ENNReal}
    {R : ℝ} (hw : Measurable w) (hφ : Measurable φ) (hw_inv : besselS.FixesLeft w)
    (hK : ∀ y : 𝔰.G₁, ∫⁻ u : (𝔰.middleGram (1 : ℂ)).besselU0, φ (u * y) ∂𝔰.besselHaar₀ ≤ K)
    (hR : ∀ y : 𝔰.G₁, φ y ≠ 0 → ∀ s ∈ besselU, φ (s * y) ≠ 0 → ∀ a b : Fin (𝔰.ϱ + 1),
      ‖frameMatrix s a b‖ ≤ R) (h_one_le : 1 ≤ R) :
    ∫⁻ y : 𝔰.G₁, φ y * w y ≤
      K * ENNReal.ofReal ((2 * R) ^ (2 * 𝔰.n ^ 2)) * ∫⁻ y : 𝔰.G₁, w y ∂besselQuotMeasure := by
  -- Unfold along `besselU`; it suffices to bound the integral of `φ (s * y)` over `s ∈ besselU`.
  -- Write `s = u * liftUnitriangular x * u₀` with `u ∈ besselU0` and `φ (u₀ * y) ≠ 0`: the integral
  -- over `u` is at most `K`, and it vanishes unless all coordinates of `x` have norm at most `R`.
  let box : Set (UpperEntries 𝔰.n) := .pi ⊤ fun _ ↦ Metric.closedBall 0 R
  have inner_le (y : 𝔰.G₁) : ∫⁻ u : (𝔰.middleGram (1 : ℂ)).besselU, φ (u * y) ∂𝔰.besselHaar ≤
      K * .ofReal ((2 * R) ^ (2 * 𝔰.n ^ 2)) := by
    by_cases! hφy : ∀ u : (𝔰.middleGram (1 : ℂ)).besselU, φ (u * y) = 0
    · simp [hφy]
    obtain ⟨u₀, hu₀⟩ := hφy
    -- Outside the box the integrand vanishes, by `hR` at `u₀ * y`.
    have h_zero (x : UpperEntries 𝔰.n) (hx : x ∉ box) (u : (𝔰.middleGram (1 : ℂ)).besselU0) :
        φ (u * (liftUnitriangular x * (u₀ * y))) = 0 := by
      refine by_contra fun hu ↦ hx fun ⟨(a, b), hab⟩ _ ↦ ?_
      obtain ⟨hu_mem, hu_frame⟩ := mem_besselU0_iff.1 u.prop
      have h_entry : ‖frameMatrix (u * liftUnitriangular x : 𝔰.G₁) a b‖ ≤ R :=
        hR _ hu₀ _ (mul_mem hu_mem (liftUnitriangular_mem_besselU x)) (by rwa [mul_assoc]) a b
      have h_frame : frameMatrix (u * liftUnitriangular x : 𝔰.G₁) = unitriangularMatrix x := by
        simp [frameMatrix_mul, liftUnitriangular_mem_besselU, hu_frame]
      simpa [h_frame, unitriangularMatrix, hab] using h_entry
    calc
      _ = ∫⁻ x, ∫⁻ u, φ (u.val * (liftUnitriangular x * (u₀.val * y))) ∂𝔰.besselHaar₀ := by
        rw [← lintegral_mul_right_eq_self _ u₀, Shape.besselHaar,
          lintegral_map (by fun_prop) (by fun_prop), lintegral_prod _ (by fun_prop)]
        simp [mul_assoc]
      _ = ∫⁻ x in box, ∫⁻ u, φ (u.val * (liftUnitriangular x * (u₀.val * y))) ∂𝔰.besselHaar₀ :=
        (setLIntegral_eq_of_support_subset <|
          Function.support_subset_iff'.2 fun x hx ↦ by simp [h_zero x hx]).symm
      _ ≤ K * volume box := by grw [hK, setLIntegral_const]
      _ ≤ _ := mul_le_mul' le_rfl (volume_upperEntries_closedBall_le h_one_le)
  calc _ = ∫⁻ y, ∫⁻ u, φ (u • y) * w (u • y) ∂𝔰.besselHaar ∂besselQuotMeasure :=
      (lintegral_orbitMeasure_lintegral (hφ.mul hw)).symm
    -- The weight `w` is left invariant, so it leaves the inner integral.
    _ = ∫⁻ y, (∫⁻ u, φ (u.val * y) ∂𝔰.besselHaar) * w y ∂besselQuotMeasure := by
      simp (disch := fun_prop) only [← lintegral_mul_const]
      simp [smul_def, hw_inv]
    _ ≤ _ := by grw [inner_le, lintegral_const_mul _ hw]

end BoxVolume
