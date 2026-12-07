module

public import KeyTheorems.PoincareMap.DiscreteSeries.ArchimedeanCells.ComplexPlace
public import KeyTheorems.PoincareMap.DiscreteSeries.Bessel.UnipotentHaarMeasure
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorConvolutions
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorFrameCoordinates
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroupConjugation
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorHeisenbergMeasures
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorMeasures

/-!
# Heisenberg floor measures and the Bessel unipotent Haar measure

Convolving the measures of the Heisenberg floors gives the Bessel unipotent Haar measure.
The integral of `dualColumnGaussian` fixes the common normalization.

## Relation to the literature

Source: undetermined. General facts on the Haar measure of a unipotent group as a convolution of
Heisenberg measures; no reference is recorded here.
-/

open Analysis DiscreteSeries MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

noncomputable section

/-!
## Convolution of the measures of the Heisenberg groups

The pair of index `a` has floor `a`, `z` has floor `ϱ` and the `x_i` have floor `ϱ + 1`
(`PoincareMap.Floors.FloorGroups.floorOf`).
-/

namespace PoincareMap.Floors
open MatrixAlgebra.Floors

open Matrix MeasureTheory Measure RealPlace Fintype Real FloorGroups Finset

variable {𝔰 : Shape}

/-- The Gaussian exp(−π Σ_{b<l}(Σ_i |g_{i,e*_b}|² + (Im g_{e_b,e*_b})²)) on G₁, the inner sum over
the indices i of floor greater than b. -/
noncomputable abbrev dualColumnGaussian (l : ℕ) (g : 𝔰.G₁) : ENNReal :=
  ‖rexp
    (-π *
      ∑ b : Fin 𝔰.ϱ with b.val < l,
        let w : 𝔰.BesselIndex → ℂ := g.val.val *ᵥ Pi.single (eStar b) 1
        ∑ i : 𝔰.BesselIndex with b < floorOf i, ‖w i‖ ^ 2 + (w (Sum.inl b)).im ^ 2)‖ₑ

/-- The Heisenberg element of floor `a` with vector `v` (on the floors above `a`) and skew parameter
`β` sends `e*_a` to `e*_a + v + (β - τ h(v, v)) e_a`, where `v` is extended by zero. -/
lemma heisenbergElem_mulVec_single_eStar (a : Fin 𝔰.ϱ)
    (v : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) (β : skewAdjoint ℂ) :
    ((TraceOne.heisenbergElem a (v, β) : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ
        Pi.single (eStar a) 1 =
      Pi.single (eStar a) 1 + inclMatrix ℂ Subtype.val *ᵥ v +
        (β - TraceOne.element * star (inclMatrix ℂ Subtype.val *ᵥ v) ⬝ᵥ
          𝔰.J₁ *ᵥ inclMatrix ℂ Subtype.val *ᵥ v) • Pi.single (Sum.inl a) 1 := by
  rw [heisenbergElem_mulVec]
  simp [inclMatrix_val_mulVec]

/-- A Heisenberg element of floor `a` fixes the basis vectors `e*_b` with `b < a`. -/
lemma heisenbergElem_mulVec_single_eStar_of_lt {a b : Fin 𝔰.ϱ} (hb : b < a)
    (v : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) (β : skewAdjoint ℂ) :
    ((TraceOne.heisenbergElem a (v, β) : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ
        Pi.single (eStar b) 1 =
      Pi.single (eStar b) 1 := by
  rw [heisenbergElem_mulVec]
  simp [inclMatrix_val_mulVec, hb.ne', hb.not_gt]

/-- Let `ν` lie in the unitriangular group `unipotentBelow a` of the floors below `a`, and let `n`
be the Heisenberg element of floor `a` with vector `v` and skew parameter `β`. The Gaussian
`dualColumnGaussian` in the free entries of the columns `e*_b`, `b ≤ a`, of `ν n` is
`exp (-π (|v|² + (Im β)²))` times the Gaussian in those of the columns `e*_b`, `b < a`, of `ν`. -/
lemma dualColumnGaussian_succ_mul_heisenbergElem {a : Fin 𝔰.ϱ} {ν : 𝔰.G₁}
    (hν : ν ∈ unipotentBelow a)
    (v : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) (β : skewAdjoint ℂ) :
    dualColumnGaussian (a + 1) (ν * TraceOne.heisenbergElem a (v, β)) =
      ‖rexp (-π * (∑ i : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i}, ‖v i‖ ^ 2 +
        (β : ℂ).im ^ 2))‖ₑ * dualColumnGaussian a ν := by
  -- The element `n` puts `v` and `Im β` into the free entries of column `e*_a` and fixes the
  -- earlier vectors `e*_b`; the element `ν` keeps the free entries of column `e*_a`.
  let col : 𝔰.BesselIndex → ℂ :=
    ((TraceOne.heisenbergElem a (v, β) : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ
      Pi.single (eStar a) 1
  have col_free (i : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i}) : col i = v i := by
    have h_ne (j : 𝔰.BesselIndex) (hj : floorOf j = a) : i.val ≠ j :=
      fun h ↦ by simpa [h, hj] using i.property
    simp only [col, heisenbergElem_mulVec_single_eStar]
    simp [inclMatrix_val_mulVec, i.property, h_ne (.inl a) rfl, h_ne (eStar a) rfl]
  have col_im : (col (.inl a)).im = (β : ℂ).im := by
    have form_real (w : 𝔰.BesselIndex → ℂ) : (star w ⬝ᵥ 𝔰.J₁ *ᵥ w).im = 0 :=
      Complex.conj_eq_iff_im.1 (star_dotProduct_mulVec_comm IsHermitianUnit.conjTranspose_eq w w)
    simp only [col, heisenbergElem_mulVec_single_eStar]
    simp [inclMatrix_val_mulVec, -mulVec_mulVec, form_real]
  have col_zero (b : Fin 𝔰.ϱ) (hb : b.val < a) : col (eStar b) = 0 := by
    simp only [col, heisenbergElem_mulVec_single_eStar]
    simp [inclMatrix_val_mulVec, Fin.ne_of_lt hb, Fin.not_lt.2 hb.le]
  have col_kept (i : 𝔰.BesselIndex) (hi : a ≤ floorOf i) : (ν *ᵥ col) i = col i :=
    unipotentBelow_mulVec_apply hν col_zero i (.inl hi)
  have h_erase : ({b : Fin 𝔰.ϱ | b.val < a + 1} : Finset (Fin 𝔰.ϱ)).erase a =
      ({b : Fin 𝔰.ϱ | b.val < a} : Finset (Fin 𝔰.ϱ)) := by grind
  push_cast [dualColumnGaussian, ← mulVec_mulVec]
  -- Split off the term of column `e*_a` and compare the summands.
  rw [← add_sum_erase (a := a) _ _ (by simp), h_erase, mul_add, exp_add, enorm_mul,
    ← sum_subtype_eq_sum_filter, subtype_univ]
  congr 4
  · congr 1
    · exact sum_congr rfl fun i _ ↦ by rw [col_kept i i.property.le, col_free]
    · rw [col_kept (.inl a) le_rfl, col_im]
  · exact sum_congr rfl fun b hb ↦ by
      rw [heisenbergElem_mulVec_single_eStar_of_lt (by simpa using hb)]

/-- At the place `ℂ` the measure `heisenbergMeasure a` on the Heisenberg group of floor `a < ϱ` is
the image of Lebesgue measure in `(v, r)` under the map to the Heisenberg element with vector `v`
and skew parameter `r i`. -/
lemma lintegral_heisenbergMeasure_complex (a : Fin 𝔰.ϱ) {f : 𝔰.G₁ → ENNReal} (hf : Measurable f) :
    ∫⁻ g : 𝔰.G₁, f g ∂complexPlace.heisenbergMeasure a =
      ∫⁻ x : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) × ℝ,
        f (TraceOne.heisenbergElem a (x.1, ⟨x.2 * .I, by simp [skewAdjoint.mem_iff]⟩)) := by
  let skew (r : ℝ) : skewAdjoint ℂ := ⟨r * .I, by simp [skewAdjoint.mem_iff]⟩
  have h_skew : MeasurePreserving skew volume complexPlace.skewMeasure := ⟨by fun_prop, rfl⟩
  rw [Place.heisenbergMeasure, dite_eq_left a.is_lt, lintegral_map hf (by fun_prop)]
  exact (((MeasurePreserving.id volume).prod h_skew).lintegral_comp (by fun_prop)).symm

/-- Let `l ≤ ϱ`. The Gaussian `dualColumnGaussian l` has integral `1` against the convolution
`η_0 ∗ ⋯ ∗ η_(l-1)` of the measures `heisenbergMeasure` of the floors below `l`. -/
lemma lintegral_dualColumnGaussian_ascConv {l : ℕ} (hl : l ≤ 𝔰.ϱ) :
    ∫⁻ ν : 𝔰.G₁, dualColumnGaussian l ν ∂ascConv complexPlace.heisenbergMeasure l = 1 := by
  -- Induction on `l`: the Gaussian factors into a standard Gaussian on the Heisenberg group of the
  -- last floor and the Gaussian of the lower floors.
  induction l with
  | zero => simp [ascConv, dualColumnGaussian]
  | succ a ih =>
    lift a to Fin 𝔰.ϱ using hl
    let η : Measure 𝔰.G₁ := ascConv complexPlace.heisenbergMeasure a
    let n (x : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) × ℝ) : 𝔰.G₁ :=
      TraceOne.heisenbergElem a (x.1, ⟨x.2 * .I, by simp [skewAdjoint.mem_iff]⟩)
    let gauss (x : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) × ℝ) : ENNReal :=
      ‖rexp (-π * (∑ i : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i}, ‖x.1 i‖ ^ 2 + x.2 ^ 2))‖ₑ
    calc
      ∫⁻ ν, dualColumnGaussian (a + 1) ν ∂η ∗ₘ complexPlace.heisenbergMeasure a
        = ∫⁻ x, ∫⁻ ν, dualColumnGaussian (a + 1) (ν * n x) ∂η := by
        rw [lintegral_mconv_symm (by fun_prop),
          lintegral_heisenbergMeasure_complex a (by fun_prop)]
      _ = ∫⁻ x, ∫⁻ ν, gauss x * dualColumnGaussian a ν ∂η := by
        refine lintegral_congr fun x ↦
          lintegral_congr_of_ae_imp ae_ascConv_mem_unipotentBelow fun ν hν ↦ ?_
        rw [dualColumnGaussian_succ_mul_heisenbergElem hν]
        simp [gauss]
      _ = (∫⁻ x, gauss x) * ∫⁻ ν, dualColumnGaussian a ν ∂η :=
        lintegral_lintegral_mul (by fun_prop) (by fun_prop)
      _ = 1 := by rw [lintegral_gaussian_eq_one, ih a.is_lt.le, one_mul]

open scoped Classical in
/-- For `y` in G₁, the Gaussian `dualColumnGaussian ϱ` at `y⁻¹` is the standard Gaussian in the
entries of `y` in the rows `e_a`: the complex entries at the positions `IsFreeEntry` (column `e_b`
or `e*_b` with `b > a`, or a middle column) and the imaginary parts of the entries at
`(e_a, e*_a)`. -/
lemma dualColumnGaussian_inv (y : 𝔰.G₁) :
    dualColumnGaussian 𝔰.ϱ y⁻¹ =
      ‖rexp (-π *
        (∑ p : Fin 𝔰.ϱ × 𝔰.BesselIndex with IsFreeEntry p,
            ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (Sum.inl p.1) p.2‖ ^ 2 +
          ∑ a : Fin 𝔰.ϱ,
            ((y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (Sum.inl a) (eStar a)).im ^ 2))‖ₑ := by
  -- Since `y⁻¹ = J y* J`, column `e*_a` of `y⁻¹` is row `e_a` of `y` up to conjugation, signs and
  -- the exchange of `e_b` with `e*_b`.
  rw [dualColumnGaussian, U.coe_inv IsHermitianInvolution.mul_self]
  congr 3
  simp [sum_filter, sum_prod_type, splitGram, middleGram, mul_apply, Matrix.one_apply,
    sum_add_distrib]
  ring

/-- The function `y ↦ dualColumnGaussian ϱ y⁻¹` has integral `1` against the Haar measure
`besselHaar` of the unipotent group 𝖴 = `besselU`. -/
lemma lintegral_dualColumnGaussian_inv_besselHaar :
    ∫⁻ y : (𝔰.middleGram (1 : ℂ)).besselU,
      dualColumnGaussian 𝔰.ϱ (y : 𝔰.G₁)⁻¹ ∂𝔰.besselHaar = 1 := by
  classical
  -- The free entries carry `besselHaar` to Lebesgue measure.
  let gauss (x : (Subtype (IsFreeEntry (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ)) : ENNReal :=
    ‖rexp (-π * (∑ p, ‖x.1 p‖ ^ 2 + ∑ a, x.2 a ^ 2))‖ₑ
  calc
    ∫⁻ y : (𝔰.middleGram (1 : ℂ)).besselU, dualColumnGaussian 𝔰.ϱ (y : 𝔰.G₁)⁻¹ ∂𝔰.besselHaar
      = ∫⁻ y, gauss (freeEntries IsFreeEntry (y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ))
          ∂𝔰.besselHaar := by
      refine lintegral_congr fun y ↦ ?_
      rw [dualColumnGaussian_inv, ← sum_subtype_eq_sum_filter, subtype_univ]
      simp [gauss]
    _ = ∫⁻ x, gauss x := measurePreserving_freeEntries_besselHaar.lintegral_comp (by fun_prop)
    _ = 1 := lintegral_gaussian_eq_one

/-- The Haar measure `MatrixAlgebra.Shape.besselHaar` of the unipotent group 𝖴 = `besselU`, carried to G₁ by
the inclusion, is the convolution η₀ ∗ ⋯ ∗ η_{ϱ−1} of the measures
`PoincareMap.Floors.Place.heisenbergMeasure` on the Heisenberg groups of the floors. -/
lemma ascConv_heisenbergMeasure_eq_besselHaar :
    ascConv complexPlace.heisenbergMeasure 𝔰.ϱ = 𝔰.besselHaar.map .val := by
  -- Both measures are invariant under translation by `𝖴` and give a Gaussian the integral `1`.
  refine ext_of_lintegral _ fun f hf ↦ ?_
  set η : Measure 𝔰.G₁ := ascConv complexPlace.heisenbergMeasure 𝔰.ϱ
  have h_gauss_η : ∫⁻ x : 𝔰.G₁, dualColumnGaussian 𝔰.ϱ x ∂η = 1 :=
    lintegral_dualColumnGaussian_ascConv le_rfl
  have h_gauss_haar : ∫⁻ y : (𝔰.middleGram 1).besselU,
    dualColumnGaussian 𝔰.ϱ y⁻¹.val ∂𝔰.besselHaar = 1 :=
    lintegral_dualColumnGaussian_inv_besselHaar
  have h_inv (y : (𝔰.middleGram 1).besselU) : η ∗ₘ dirac y.val = η ∧ dirac y.val ∗ₘ η = η :=
    ascConv_heisenbergMeasure_invariant ((unipotentBelow_eq_besselU le_rfl).ge y.property)
  have h_right (y : (𝔰.middleGram (1 : ℂ)).besselU) :
      ∫⁻ x : 𝔰.G₁, f (x * y) ∂η = ∫⁻ x : 𝔰.G₁, f x ∂η := by
    simp (disch := fun_prop) only [← lintegral_mconv_dirac, h_inv]
  have h_left (y : (𝔰.middleGram (1 : ℂ)).besselU) :
      ∫⁻ x : 𝔰.G₁, dualColumnGaussian 𝔰.ϱ (y⁻¹.val * x) ∂η = 1 := by
    simp (disch := fun_prop) only [← lintegral_dirac_mconv, h_inv, h_gauss_η]
  calc
    ∫⁻ x, f x ∂η = ∫⁻ y, ∫⁻ x, dualColumnGaussian 𝔰.ϱ y⁻¹.val * f (x * y) ∂η ∂𝔰.besselHaar := by
      simp (disch := fun_prop) only [lintegral_const_mul, h_right, lintegral_mul_const,
        h_gauss_haar, one_mul]
    _ = ∫⁻ x, ∫⁻ y, dualColumnGaussian 𝔰.ϱ y⁻¹.val * f (x * y) ∂𝔰.besselHaar ∂η :=
      lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ x, ∫⁻ y, dualColumnGaussian 𝔰.ϱ (y⁻¹.val * x) * f y ∂𝔰.besselHaar ∂η := by
      -- almost every `x` lies in `𝖴`; substitute `x * y` for `y`
      refine lintegral_congr_of_ae_imp ae_ascConv_mem_unipotentBelow fun x hx ↦ ?_
      simpa using lintegral_mul_left_eq_self (μ := 𝔰.besselHaar)
        (fun y ↦ dualColumnGaussian 𝔰.ϱ (y⁻¹.val * x) * f y) ⟨x, unipotentBelow_le_besselU hx⟩
    _ = ∫⁻ y, ∫⁻ x, dualColumnGaussian 𝔰.ϱ (y⁻¹.val * x) * f y ∂η ∂𝔰.besselHaar :=
      lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ x, f x ∂𝔰.besselHaar.map Subtype.val := by
      simp (disch := fun_prop) only [lintegral_mul_const, h_left, one_mul, lintegral_map]

end PoincareMap.Floors

end
