module

public import KeyTheorems.PoincareMap.DiscreteSeries.Bessel.FrameFibre
public import KeyTheorems.PoincareMap.DiscreteSeries.ArchimedeanCells.ComplexPlace
public import KeyTheorems.PoincareMap.RealPlace.OpenCell.GramSection
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorConvolutions
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorHeisenbergMeasures

/-!
# The dual frame and measures for its coordinates

The Haar measure on the frame fixer is an integral over the
unipotent and compact groups. Dual frames are parametrized by
Hermitian matrices, with a sphere density for the definite
component of the last vector.

## Relation to the literature

Source: undetermined.
-/

open Analysis DiscreteSeries MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap.RealPlace

open Matrix MeasureTheory Measure Shape ENNReal Complex Fin Fintype Norms.L2Operator
  Floors.FloorGroups

variable {𝔰 : Shape}

/-! ### The measure on the fixer of the frame -/

/-- The integral for `fixerHaar 𝔰`, the measure on the fixer of the frame, is the iterated integral
of the value at `u h`. Here `h` runs over `U(κ)` with Haar probability measure, and `u` runs over
the unipotent group `𝖴⁰` with `besselHaar₀`, the image of Lebesgue measure under `unipotentOf`. -/
theorem lintegral_fixerHaar {φ : 𝔰.G₁ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ s : 𝔰.G₁, φ s ∂fixerHaar 𝔰 =
      ∫⁻ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), ∫⁻ u : besselU0, φ (u.val * embedH h) ∂𝔰.besselHaar₀ := by
  rw [fixerHaar, Floors.lintegral_mconv_symm hφ, lintegral_map (by fun_prop) (by fun_prop)]
  exact lintegral_congr fun h ↦ lintegral_map (by fun_prop) measurable_subtype_coe

/-- The integral for `fixerHaar 𝔰`, the measure on the fixer of the frame, in coordinates: the
iterated integral of the value at `unipotentOf q * embedH h`, for Lebesgue measure in the parameter
`q` of the unipotent group and Haar measure in `h` on `U(κ)`. -/
theorem lintegral_fixerHaar_eq_unipotentOf {φ : 𝔰.G₁ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ s : 𝔰.G₁, φ s ∂fixerHaar 𝔰 =
      ∫⁻ q : 𝔰.UnipotentParams, ∫⁻ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), φ (unipotentOf q * embedH h) := by
  rw [lintegral_fixerHaar hφ, lintegral_lintegral_swap (by fun_prop)]
  exact lintegral_map (by fun_prop) (continuous_unipotentOf.subtype_mk _).measurable

/-- The measure `fixerHaar 𝔰`, that is `du dh` on the fixer `R° = 𝖴⁰ H` of the frame, is invariant
under inversion: the integral of `φ` is the iterated integral of `φ ((u h)⁻¹)`. -/
theorem lintegral_fixerHaar_eq_inv {φ : 𝔰.G₁ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ s : 𝔰.G₁, φ s ∂fixerHaar 𝔰 =
      ∫⁻ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), ∫⁻ u : besselU0, φ (u.val * embedH h)⁻¹ ∂𝔰.besselHaar₀ := by
  -- We have `(u h)⁻¹ = (h⁻¹ u⁻¹ h) h⁻¹`. Inversion keeps `du` and `dh`, and conjugation by `h`
  -- keeps `du`.
  rw [lintegral_fixerHaar hφ, ← lintegral_inv_eq_self]
  refine lintegral_congr fun h ↦ ?_
  have h_mem : embedH h⁻¹ ∈ besselS :=
    mem_besselS_of_mem_besselFixer (mem_besselFixer_of_mem_besselH (toBesselH_mem h⁻¹))
  rw [← ((measurePreserving_conj_bessel mem_besselU0_iff_apply besselS_le_normalizer_besselU0
    h_mem).comp (measurePreserving_inv 𝔰.besselHaar₀)).lintegral_comp (by fun_prop)]
  simp [mul_assoc]

/-! ### Tuples dual to the frame -/

theorem re_hermOfReal_apply_self {n : Type} [DecidableEq n] (t : Matrix n n ℝ) (a : n) :
    (hermOfReal t a a).re = t a a := by simp [hermOfReal, skewOfReal]

/-- Taking a principal submatrix along an injective map commutes with `hermOfReal`. -/
theorem submatrix_hermOfReal {m n : Type} [DecidableEq m] [DecidableEq n] (t : Matrix n n ℝ)
    {f : m → n} (hf : f.Injective) :
    (hermOfReal t).submatrix f f = hermOfReal (t.submatrix f f) := by
  simp [hermOfReal, skewOfReal, ← ext_iff, hf.eq_iff]

/-- The equivalence of `Fin j ⊕ Unit` with `Fin (j + 1)` that sends `inl b` to `b.castSucc` and the
point of `Unit` to `Fin.last j`.
The name `splitLast` referred to separating the last index from its predecessors. -/
def finSumUnitEquiv (j : ℕ) : Fin j ⊕ Unit ≃ Fin (j + 1) :=
  (Equiv.optionEquivSumPUnit _).symm.trans finSuccEquivLast.symm

/-- The matrix `joinCol (finSumUnitEquiv j) p`, made of the `j` columns of `p.1` followed by the vector
`p.2`, agrees with `p.1` in each column before the last. -/
@[simp]
theorem joinCol_castSucc {l : Type} {j : ℕ}
    (p : Matrix l (Fin j) ℂ × (l → ℂ)) (i : l) (b : Fin j) :
    joinCol (finSumUnitEquiv j) p i b.castSucc = p.1 i b := by
  simpa [finSumUnitEquiv] using joinCol_inl (finSumUnitEquiv j) p i b

/-- The matrix `joinCol (finSumUnitEquiv j) p`, made of the `j` columns of `p.1` followed by the vector
`p.2`, has the last column `p.2`. -/
@[simp]
theorem joinCol_last {l : Type} {j : ℕ}
    (p : Matrix l (Fin j) ℂ × (l → ℂ)) (i : l) : joinCol (finSumUnitEquiv j) p i (last j) = p.2 i := by
  simpa [finSumUnitEquiv] using joinCol_inr (finSumUnitEquiv j) p i

/-- For a hermitian matrix `T` of size `ϱ + 1` (a `FrameMatrix`), the tuple of the vectors
`e*_b + ½ ∑_a T_{ab} e_a`, `b < ϱ`, and `-z + ∑_a T_{a,last} e_a + √(1 + T_{last,last}) x_{k₀}`,
as the columns of a matrix whose rows are indexed by the basis `e_a, x_i, z, e*_a` (`BesselIndex`).
Here `x_{k₀}` is the chosen basis vector of `X₀`. The tuple is dual to the frame `(e₁, …, e_ϱ, z)`,
and it has the Gram matrix `T` if the number under the root is not negative
(`PoincareMap.RealPlace.gram_dualFrameOfGram`). -/
def dualFrameOfGram (T : 𝔰.FrameMatrix) : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ :=
  joinCol (finSumUnitEquiv 𝔰.ϱ)
    (𝔰.dualCols + 𝔰.isotropicCols * ((2⁻¹ : ℂ) • T.submatrix castSucc castSucc),
      -Pi.single 𝔰.z 1 + 𝔰.isotropicCols *ᵥ (fun a : Fin 𝔰.ϱ ↦ T a.castSucc 𝔰.top) +
        𝔰.definiteCols *ᵥ √(1 + (T 𝔰.top 𝔰.top).re) • Pi.single 𝔰.k₀ 1)

@[fun_prop]
theorem continuous_dualFrameOfGram : Continuous (dualFrameOfGram (𝔰 := 𝔰)) := by
  unfold dualFrameOfGram
  fun_prop

/-- The coefficient of `e_a`, the basis vector with the index `.inl a`, in column `b` of
`dualFrameOfGram T` is the entry `T a.castSucc b` in row `a` of `T`, halved when `b ≠ top`, i.e. in
the first `ϱ` columns. -/
theorem dualFrameOfGram_apply_inl (T : 𝔰.FrameMatrix) (a : Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)) :
    dualFrameOfGram T (.inl a) b = (if b = 𝔰.top then 1 else 2⁻¹) * T a.castSucc b := by
  induction b using lastCases <;>
    simp [dualFrameOfGram, Matrix.mul_apply, mulVec, dotProduct, one_apply]

/-- The coefficient of `e*_a`, the basis vector with the index `eStar a`, in column `b` of
`dualFrameOfGram T` is `1` if `b = a` and `0` otherwise. -/
theorem dualFrameOfGram_apply_eStar (T : 𝔰.FrameMatrix) (a : Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)) :
    dualFrameOfGram T (eStar a) b = if b = a.castSucc then 1 else 0 := by
  induction b using lastCases <;> simp [dualFrameOfGram, Matrix.mul_apply, mulVec,
    dotProduct, one_apply, (castSucc_lt_last a).ne, eq_comm]

/-- The coefficient of `z` in `dualFrameOfGram T` is `-1` in the last column and `0` in the
others. -/
theorem dualFrameOfGram_apply_z (T : 𝔰.FrameMatrix) (b : Fin (𝔰.ϱ + 1)) :
    dualFrameOfGram T 𝔰.z b = if b = 𝔰.top then -1 else 0 := by
  induction b using lastCases <;>
    simp [dualFrameOfGram, Matrix.mul_apply, mulVec, dotProduct]

/-- The part in `X₀` of `dualFrameOfGram T` is `√(1 + T_{last,last}) x_{k₀}` in the last column and
zero in the others. Here `indexX₀ i` is the index of the basis vector `x_i` of `X₀`. -/
theorem dualFrameOfGram_apply_indexX₀ (T : 𝔰.FrameMatrix) (b : Fin (𝔰.ϱ + 1)) (i : 𝔰.κ) :
    dualFrameOfGram T (𝔰.indexX₀ i) b =
      if b = 𝔰.top ∧ i = 𝔰.k₀ then (√(1 + (T 𝔰.top 𝔰.top).re) : ℂ) else 0 := by
  induction b using lastCases <;> simp [dualFrameOfGram, Matrix.mul_apply, mulVec,
    dotProduct, one_apply, Pi.single_apply]

/-- Let `T` be a hermitian `(ϱ + 1)×(ϱ + 1)` matrix (`𝔰.FrameMatrix`) with `1 + Re T_{top,top} ≥ 0`.
Then the tuple `dualFrameOfGram T` has the Gram matrix `T` for `𝔰.J₁`. -/
theorem gram_dualFrameOfGram {T : 𝔰.FrameMatrix} (hT : Tᴴ = T)
    (h_top : 0 ≤ 1 + (T 𝔰.top 𝔰.top).re) : (dualFrameOfGram T)ᴴ * 𝔰.J₁ * dualFrameOfGram T = T := by
  set y : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ := dualFrameOfGram T
  have h_form (a b : Fin (𝔰.ϱ + 1)) : (yᴴ * 𝔰.J₁ * y) a b =
      ∑ c : Fin 𝔰.ϱ, (star (y (eStar c) a) * y (.inl c) b + star (y (.inl c) a) * y (eStar c) b) +
        ∑ i : 𝔰.κ, star (y (𝔰.indexX₀ i) a) * y (𝔰.indexX₀ i) b - star (y 𝔰.z a) * y 𝔰.z b := by
    -- The form pairs each `e_c` with `e*_c`, is the identity on `X₀`, and is `-1` at `z`.
    simp [Matrix.mul_apply, splitGram, middleGram, one_apply, Finset.sum_add_distrib]
    ring
  have h_conj (a b : Fin (𝔰.ϱ + 1)) : starRingEnd ℂ (T a b) = T b a := congrFun₂ hT b a
  have h_real : ((T 𝔰.top 𝔰.top).re : ℂ) = T 𝔰.top 𝔰.top := conj_eq_iff_re.1 (h_conj _ _)
  ext a b
  simp only [h_form, y, dualFrameOfGram_apply_inl, dualFrameOfGram_apply_eStar,
    dualFrameOfGram_apply_z, dualFrameOfGram_apply_indexX₀]
  -- The block is `T / 2 + T / 2`, and the corner is `(1 + T_{last,last}) - 1`.
  induction a using lastCases <;> induction b using lastCases
  · simp [← Complex.ofReal_mul, h_top, h_real, (castSucc_lt_last _).ne']
  · simp [h_conj, (castSucc_lt_last _).ne']
  · simp [(castSucc_lt_last _).ne']
  · simp [h_conj, Finset.sum_add_distrib, ← two_mul]

/-- The mass `π ^ k r ^ (k - 1) / (k - 1)!` of the sphere `⟨x, x⟩ = r` in `ℂ ^ k` for the fibre
measure `dx / d⟨x, x⟩` if `r > 0`, and `0` if `r ≤ 0`. The mass is written as half of
`sphereDensity k r = 2 π ^ k r ^ (k - 1) / (k - 1)!`.
The name `sphereMass` referred to the fibre mass at a fixed squared radius. -/
def complexSquaredRadiusDensity (k : ℕ) (r : ℝ) : ℝ≥0∞ :=
  (Set.Ioi 0).indicator (fun r : ℝ ↦ ENNReal.ofReal (sphereDensity k r / 2)) r

/-- For `r > 0` the mass of the sphere `⟨x, x⟩ = r` in `ℂ ^ k` is half of
`sphereDensity k r = 2 π ^ k r ^ (k - 1) / (k - 1)!`. -/
theorem complexSquaredRadiusDensity_of_pos {k : ℕ} {r : ℝ} (hr : 0 < r) :
    complexSquaredRadiusDensity k r = ENNReal.ofReal (sphereDensity k r / 2) := Set.indicator_of_mem hr _

@[fun_prop]
theorem measurable_complexSquaredRadiusDensity (k : ℕ) : Measurable (complexSquaredRadiusDensity k) :=
  Measurable.indicator (by fun_prop) measurableSet_Ioi

theorem continuousAt_complexSquaredRadiusDensity {k : ℕ} {r : ℝ} (hr : 0 < r) :
    ContinuousAt (complexSquaredRadiusDensity k) r := by
  have h_cont : Continuous fun x : ℝ ↦ ENNReal.ofReal (sphereDensity k x / 2) :=
    continuous_ofReal.comp (by fun_prop)
  refine h_cont.continuousAt.congr ?_
  filter_upwards [Ioi_mem_nhds hr] with x hx using (complexSquaredRadiusDensity_of_pos hx).symm

end PoincareMap.RealPlace

end
