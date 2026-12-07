module

public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import Foundations.Analysis.General.Measure.IntegralOperators
public import KeyTheorems.PoincareMap.General.Measure.QuadricDisintegration
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorHeisenbergMeasures
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorMeasures

/-!
# Convolutions, quadric measures and Plancherel on the floors

Ascending and descending convolutions combine the Heisenberg measures over successive
floors. The resulting measures give the disintegration over a quadric and a Plancherel bound.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

open Analysis MatrixAlgebra

@[expose] public section

noncomputable section

namespace PoincareMap
namespace Floors
open MatrixAlgebra.Floors

open Matrix MeasureTheory Measure Sum Function ENNReal Fintype FloorGroups Filter TraceOne Place U
  Subgroup

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {l : ℕ}

variable [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  (ι : Type) [Fintype ι] [DecidableEq ι] (T : 𝔰.Form A) (m : ℕ)
  {n k Z : Type} [Fintype n] [Fintype k] [DecidableEq k]

variable {ι T m} (F : HyperbolicBasis ι T m) (b : Fin 𝔰.n) [MeasurableSpace Z] {ζ : Measure Z}

variable {μ ν : Measure T.G} [SFinite μ] [SFinite ν]
  (σ : ℕ → Measure T.G) [∀ l, SFinite (σ l)]
  {i j : ℕ} {s : T.G} {S : Subgroup T.G} {f : T.G → ℝ≥0∞}

/-! ### Convolutions along the floors, quadric measures and Plancherel -/

/-- For measures σ_l on the unitary group, the convolution σ_{a+i−1} ∗ ⋯ ∗ σ_a in descending order
of i consecutive terms; the Dirac measure at 1 if i = 0. -/
def descConv : ℕ → ℕ → Measure T.G
  | _, 0 => dirac 1
  | a, i + 1 => descConv (a + 1) i ∗ₘ σ a

/-- For measures σ_l on the unitary group, the convolution σ_0 ∗ ⋯ ∗ σ_{j−1} in ascending order; the
Dirac measure at 1 if j = 0. -/
def ascConv : ℕ → Measure T.G
  | 0 => dirac 1
  | j + 1 => ascConv j ∗ₘ σ j

instance (a i : ℕ) : SFinite (descConv σ a i) := by fun_induction descConv <;> infer_instance

instance : SFinite (ascConv σ j) := by fun_induction ascConv <;> infer_instance

variable {σ}

lemma lintegral_mconv_dirac (f : T.G → ℝ≥0∞) :
    lintegral (μ ∗ₘ dirac s) f = ∫⁻ x : T.G, f (x * s) ∂μ := by
  simpa [↓ mconv_dirac] using lintegral_map_equiv f (.mulRight s)

lemma lintegral_dirac_mconv (f : T.G → ℝ≥0∞) (s : T.G) :
    lintegral (dirac s ∗ₘ μ) f = ∫⁻ x : T.G, f (s * x) ∂μ := by
  simpa [↓ dirac_mconv] using lintegral_map_equiv f (.mulLeft s)

/-- If `dirac s ∗ₘ μ = μ ∗ₘ dirac t`, then the substitution `x ↦ s⁻¹ * x * t` preserves integrals
against `μ`. -/
lemma lintegral_eq_of_dirac_mconv_eq {t : T.G} (h : dirac s ∗ₘ μ = μ ∗ₘ dirac t) :
    lintegral μ f = ∫⁻ x : T.G, f (s⁻¹ * x * t) ∂μ := by
  simpa [↓lintegral_dirac_mconv, ↓lintegral_mconv_dirac, mul_assoc] using
    congrArg (lintegral · fun x : T.G ↦ f (s⁻¹ * x)) h

/-- The integral against a convolution as an iterated integral, with the right factor outside. -/
lemma lintegral_mconv_symm (hf : Measurable f) :
    lintegral (μ ∗ₘ ν) f = ∫⁻ y : T.G, ∫⁻ x : T.G, f (x * y) ∂μ ∂ν :=
  (lintegral_mconv hf).trans (lintegral_lintegral_swap (by fun_prop))

/-- The mass of `Y` under `μ ∗ₘ ν` is the `ν`-integral of the mass of `Y * y⁻¹` under `μ`. -/
lemma mconv_apply_eq_lintegral {Y : Set T.G} (hY : MeasurableSet Y) :
    (μ ∗ₘ ν) Y = ∫⁻ y : T.G, μ {x : T.G | x * y ∈ Y} ∂ν :=
  (map_apply measurable_mul hY).trans (prod_apply_symm (measurable_mul hY))

omit [SFinite μ] in
/-- The convolution of two measures carried by a measurable subgroup `S` is carried by `S`. -/
lemma ae_mem_mconv (hμ : ∀ᵐ x : T.G ∂μ, x ∈ S) (hν : ∀ᵐ x : T.G ∂ν, x ∈ S)
    (hS : MeasurableSet (S : Set T.G) := by exact measurableSet_floorGroup) :
    ∀ᵐ x : T.G ∂μ ∗ₘ ν, x ∈ S :=
  (ae_map_iff (by fun_prop) hS).2
    (.mono (measure_prod_compl_eq_zero hμ hν) fun _ hx ↦ S.mul_mem hx.1 hx.2)

/-- If `dirac s` commutes with `ν` for `μ`-almost every `s`, then `μ` commutes with `ν` under
convolution. -/
lemma mconv_comm_of_ae (h : ∀ᵐ s : T.G ∂μ, dirac s ∗ₘ ν = ν ∗ₘ dirac s) : μ ∗ₘ ν = ν ∗ₘ μ := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  calc lintegral (μ ∗ₘ ν) f = ∫⁻ s, ∫⁻ y, f (s * y) ∂ν ∂μ := lintegral_mconv hf
    _ = ∫⁻ s, ∫⁻ y, f (y * s) ∂ν ∂μ :=
      lintegral_congr_of_ae_imp h fun s hs ↦ by
        rw [← lintegral_dirac_mconv, hs, lintegral_mconv_dirac]
    _ = lintegral (ν ∗ₘ μ) f := (lintegral_mconv_symm hf).symm

/-- A descending convolution of `i + j` terms splits after the first `i` indices. -/
lemma descConv_add (i j a : ℕ) :
    descConv σ a (i + j) = descConv σ (a + i) j ∗ₘ descConv σ a i := by
  fun_induction descConv σ a i with
  | case1 a => simp
  | case2 a i ih =>
    rw [show i + 1 + j = i + j + 1 by ring, descConv, ih, mconv_assoc,
      show a + 1 + i = a + (i + 1) by ring]

/-- A descending convolution starting at `0` gains its next term `σ i` on the left. -/
lemma descConv_succ (i : ℕ) : descConv σ 0 (i + 1) = σ i ∗ₘ descConv σ 0 i := by
  simp [↓descConv_add, descConv]

omit [TopologicalSpace A] [Place A] [SFinite μ] in
/-- A function with nonzero integral is nonzero at some point where a given almost everywhere
property holds. -/
lemma exists_ne_zero_of_ae {p : T.G → Prop} (h : ∀ᵐ x : T.G ∂μ, p x) (hf : lintegral μ f ≠ 0) :
    ∃ x : T.G, p x ∧ f x ≠ 0 := by
  by_contra! h_zero
  exact hf (lintegral_eq_zero_of_ae_eq_zero (h.mono h_zero))

/-- The measure on a quadric in V_b: the image of `PoincareMap.Floors.Place.quadricMeasure` with parameter β
under the basis `F.floorBasis b`. By default, β is obtained from h(f_b, f_b) by `skewUnitMul`. -/
abbrev HyperbolicBasis.floorQuadricMeasure [_H : IsHermitianUnit T.splitGram]
    (β : skewAdjoint A := skewUnitMul (T.splitGram (𝔰.besselFrame b) (𝔰.besselFrame b))
      (IsHermitian.apply IsHermitianUnit.conjTranspose_eq (𝔰.besselFrame b) (𝔰.besselFrame b))) :
    Measure (𝔰.BesselIndex → A) :=
  (quadricMeasure (hyperbolicGram (FloorPairs b m) 1) β).map (F.floorBasis b *ᵥ ·)

/-- Let `V_b` be the span of the basis vectors of floor at least `b`, with Haar measure
`floorVolume b` (the volume on those coordinates, extended by zero). The measures
`F.floorQuadricMeasure b β`, images under the basis `F.floorBasis b` of the quadric measures with
skew parameter `β`, disintegrate this Haar measure along `h(x, x)`, where `h = T.splitGram`. -/
lemma HyperbolicBasis.isDisintegration_floorVolume [H : IsHermitianUnit T.splitGram]
    {μ : Measure (𝔰.BesselIndex → A)} (hμ : μ = FloorGroups.floorVolume b) :
    IsDisintegration μ T.splitGram (F.floorQuadricMeasure b ·) := by
  -- Transport `isDisintegration_quadricMeasure` along `F.floorBasis b`. Its Gram matrix has square
  -- one, which gives a left inverse of `F.floorBasis b`.
  have gram : (F.floorBasis b)ᴴ * T.splitGram * F.floorBasis b =
      planeSumGram (hyperbolicGram (FloorPairs b m) (1 : Matrix ι ι A)) := F.gram_floorBasis b
  have left_inv :
      (F.floorBasis b)ᴴ * T.splitGram * F.floorBasis b * ((F.floorBasis b)ᴴ * T.splitGram) *
        F.floorBasis b = 1 := by
    rw [Matrix.mul_assoc _ _ (F.floorBasis b), gram]
    simp [fromBlocks_multiply, fromCols_mul_fromRows, fromCols_mul_fromBlocks,
      fromBlocks_mul_fromRows, ← ext_iff, Matrix.one_apply]
  rw [hμ, ← F.map_floorBasis_volume b]
  exact (isDisintegration_quadricMeasure (by simp [fromBlocks_conjTranspose,
    conjTranspose_fromRows_eq_fromCols_conjTranspose,
    conjTranspose_fromCols_eq_fromRows_conjTranspose])).map gram left_inv

/-- Let `b ≤ ϱ` and let `Z` be a nonempty standard Borel space. Let `Φ : T.G → Z` be a measurable
function that is left invariant under `Q_(b+1) ∩ G_b`, where `Q_(b+1)` is the partially
unitriangular group `partialUnitriangularGroup (b + 1)` and `G_b = floorGroup b` is the group of
isometries fixing every basis vector of floor below `b`. Then there is a measurable `Ψ` on vectors
with `Φ σ = Ψ (orbitPoint b σ)` for every `σ ∈ G_b`, where `orbitPoint b σ = σ⁻¹ f_b` and `f_b` is
the vector of index `b` in the frame `(e_0, …, e_{ϱ-1}, z)`. -/
lemma exists_factor_orbitPoint [StandardBorelSpace Z] [Nonempty Z] {Φ : T.G → Z} (hΦ : Measurable Φ)
    (h_inv : (partialUnitriangularGroup (b + 1) ⊓ floorGroup b).FixesLeft Φ) :
    ∃ Ψ : (𝔰.BesselIndex → A) → Z, Measurable Ψ ∧ ∀ σ ∈ floorGroup b, Φ σ = Ψ (orbitPoint b σ) := by
  -- On `floorGroup b` the invariant function `Φ` factors through `orbitPoint b`, as
  -- `Ψ ∘ orbitPoint b`. The source is standard Borel and the range of `orbitPoint b` is countably
  -- separated, so `Ψ` is measurable on that range; it extends measurably to all vectors because `Z`
  -- is standard Borel and nonempty.
  have : StandardBorelSpace (T.floorGroup b) := measurableSet_floorGroup.standardBorel
  have h_factors : FactorsThrough (Φ ∘ (↑)) fun σ : T.floorGroup b ↦ orbitPoint b σ.1 :=
    fun σ τ h ↦ by simpa using h_inv _ (inv_mul_mem_of_orbitPoint_eq σ⁻¹.2 τ⁻¹.2 h) τ
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (𝔰.BesselIndex → A) → Z,
      Φ ∘ (↑) = Ψ ∘ fun σ : T.floorGroup b ↦ orbitPoint b σ.1 :=
    (factorsThrough_iff _).1 h_factors
  have h_meas : Measurable (Ψ ∘ fun σ : T.floorGroup b ↦ orbitPoint b σ.1) := by
    rw [← hΨ]
    exact hΦ.comp (by fun_prop)
  rw [Measurable.measurable_comp_iff_restrict (by fun_prop)] at h_meas
  obtain ⟨Ψ', hΨ'_meas, hΨ'⟩ := h_meas.exists_eq_measurable_comp
  refine ⟨Ψ', hΨ'_meas, fun σ hσ ↦ ?_⟩
  calc Φ σ = Ψ (orbitPoint b σ) := congrFun hΨ ⟨σ, hσ⟩
    _ = Ψ' (orbitPoint b σ) := congrFun hΨ' ⟨orbitPoint b σ, ⟨σ, hσ⟩, rfl⟩

/-- If every `σ l` is carried by `G_l`, then so is the descending convolution starting at `l`. -/
lemma ae_descConv_mem (h : ∀ {l : ℕ}, ∀ᵐ x : T.G ∂σ l, x ∈ floorGroup l) :
    ∀ᵐ x : T.G ∂descConv σ l i, x ∈ floorGroup l := by
  fun_induction descConv with
  | case1 => simp
  | case2 a i ih =>
    exact ae_mem_mconv (ih.mono (floorGroup_anti a.le_succ)) h measurableSet_floorGroup

variable [H : IsHermitianUnit T.splitGram]

/-- Let `η_i = heisenbergMeasure i` be the measure on the unitary group `T.G` carried by the
Heisenberg group `N_i`: the image of Haar measure on `V_(i+1)` times the skew measure of the place
for `i < ϱ`, and the unit mass at `1` otherwise. Let `η_{<j} = ascConv heisenbergMeasure j` be the
convolution `η₀ ∗ ⋯ ∗ η_{j−1}`, which is the Dirac mass at `1` if `j = 0`. For every `s` in
`G_j = T.floorGroup j`, the unitary elements fixing every basis vector of floor below `j`, the Dirac
mass at `s` commutes with `η_{<j}` under convolution. -/
lemma ascConv_heisenbergMeasure_dirac_comm :
    ∀ s ∈ T.floorGroup j,
      dirac s ∗ₘ ascConv heisenbergMeasure j = ascConv heisenbergMeasure j ∗ₘ dirac s := by
  induction j with
  | zero => simp [ascConv]
  | succ j ih =>
    intro s hs
    rw [ascConv, ← mconv_assoc, ih s (floorGroup_anti j.le_succ hs), mconv_assoc,
      dirac_mconv_heisenbergMeasure_comm hs, mconv_assoc]

/-- η_{<j+1} = η_j ∗ η_{<j}: the last factor may be moved to the front, as η_j is carried by G_j. -/
lemma ascConv_heisenbergMeasure_succ :
    (ascConv heisenbergMeasure (j + 1) : Measure T.G) =
      heisenbergMeasure j ∗ₘ ascConv heisenbergMeasure j :=
  (mconv_comm_of_ae
    (ae_mem_floorUnipotent.mono fun x hx ↦ ascConv_heisenbergMeasure_dirac_comm x hx.1)).symm

/-- Let `A` be a place and `T` a middle Gram matrix whose split Gram matrix `T.splitGram` is
hermitian and invertible. In the unitary group of `T.splitGram`, let η_{<j} = η₀ ∗ ⋯ ∗ η_{j−1} be
the ascending convolution of the Heisenberg measures. Here η_l is the image of Haar measure on
V_(l+1) times the skew measure under the parametrisation of N_l for l < ϱ, and the unit mass at 1
otherwise. Then η_{<j} ∗ δ_s = η_{<j} and δ_s ∗ η_{<j} = η_{<j} for every s in N_(<j), the group of
elements that are unitriangular when basis vectors of floor below j keep their level and all others
get the middle level. -/
lemma ascConv_heisenbergMeasure_invariant (hs : s ∈ unipotentBelow j) :
    ascConv heisenbergMeasure j ∗ₘ dirac s = ascConv heisenbergMeasure j ∧
    dirac s ∗ₘ ascConv heisenbergMeasure j = ascConv heisenbergMeasure j := by
  refine unipotentBelow_induction
    (C := fun (i : ℕ) (x : T.G) ↦
      ascConv heisenbergMeasure i ∗ₘ dirac x = ascConv heisenbergMeasure i ∧
      dirac x ∗ₘ ascConv heisenbergMeasure i = ascConv heisenbergMeasure i)
    ?_ ?_ j s hs
  · simp
  · -- `heisenbergMeasure j` absorbs `γ` and `ascConv heisenbergMeasure j` absorbs `ν`; the two
    -- measures commute
    intro j γ hγ ν ⟨asc_ν, ν_asc⟩
    obtain ⟨η_γ, γ_η⟩ := heisenbergMeasure_mconv_dirac hγ
    rw [← dirac_mconv_dirac]
    constructor
    · rw [← mconv_assoc, ascConv, mconv_assoc _ (heisenbergMeasure j), η_γ, ← ascConv,
        ascConv_heisenbergMeasure_succ, mconv_assoc, asc_ν]
    · rw [mconv_assoc, ascConv, ← mconv_assoc (dirac ν), ν_asc, ← ascConv,
        ascConv_heisenbergMeasure_succ, ← mconv_assoc, γ_η]

/-- The measure η_{<j} = η₀ ∗ ⋯ ∗ η_{j−1} is carried by `N_(<j)`. -/
lemma ae_ascConv_mem_unipotentBelow :
    ∀ᵐ x : T.G ∂ascConv heisenbergMeasure j, x ∈ T.unipotentBelow j := by
  induction j with
  | zero => simp [ascConv]
  | succ j ih =>
    exact ae_mem_mconv (ih.mono (by grind)) (ae_mem_floorUnipotent.mono fun _ hx ↦ hx.2)
      (isClosed_of_entries_eq_one mem_unipotentBelow).measurableSet

omit [DecidableEq ι] in
/-- Plancherel's inequality with a damping factor `∏ i, G (v i)`, for `G ≥ 0` continuous and
integrable and the additive character `ψ` of the place `A`: the constant is the `L¹` norm of the
transform of `G` (dilated by `ξ`), to the power `card ι`. -/
lemma Place.lintegral_damped_fourier_le (ξ : A) {G : A → ℝ} (hG : Continuous G)
    (hG_int : Integrable G) (hG_pos : 0 ≤ G) {f : (ι → A) → ℂ} (hf : Integrable f)
    (hf_meas : Measurable f) :
    ∫⁻ v : ι → A, ‖(‖∫ w : ι → A, P.ψ (ξ * star v ⬝ᵥ w) * f w‖ ^ 2 * ∏ i : ι, G (v i) : ℂ)‖ₑ ≤
      (∫⁻ a : A, ‖∫ v : A, G v * P.ψ (star v * ξ * a)‖ₑ) ^ card ι * ∫⁻ w : ι → A, ‖f w‖ₑ ^ 2 := by
  classical
  -- Expand the square as a double integral over `x = (w, w')` and integrate over `v` first.
  let g (v : ι → A) (x : (ι → A) × (ι → A)) : ℂ :=
    P.ψ (ξ * star v ⬝ᵥ (x.2 - x.1)) * ((∏ i, G (v i)) * (star (f x.1) * f x.2))
  have hg : Integrable g.uncurry :=
    .mono ((Integrable.fintype_prod fun _ ↦ hG_int).smul_prod (hf.mul_prod hf))
      (Measurable.aestronglyMeasurable (by fun_prop)) (by simp [g, uncurry])
  have h_expand (v : ι → A) :
      ‖∫ w : ι → A, P.ψ (ξ * star v ⬝ᵥ w) * f w‖ ^ 2 * ∏ i : ι, (G (v i) : ℂ) =
        ∫ x : (ι → A) × (ι → A), g v x := by
    rw [← Complex.conj_mul', ← integral_conj, ← integral_prod_mul, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [g, mul_sub, P.ψ.map_sub_eq_div, division_def, Complex.inv_eq_conj]
    ring
  -- The transform of the damping factor is a product of transforms of `G`.
  have h_factor (z : ι → A) : ‖∫ v : ι → A, P.ψ (ξ * star v ⬝ᵥ z) * ∏ i : ι, (G (v i) : ℂ)‖ₑ ≤
      ∏ i : ι, ‖∫ v : A, G v * P.ψ (star v * ξ * z i)‖ₑ := by
    have ψ_sum (s : Finset ι) (x : ι → A) : P.ψ (∑ i ∈ s, x i) = ∏ i ∈ s, P.ψ (x i) := by
      induction s using Finset.cons_induction <;> simp [*, AddChar.map_add_eq_mul]
    simp [enorm, ← ofNNReal_finsetProd, ← nnnorm_prod, ← integral_fintype_prod_volume_eq_prod,
      dotProduct, Finset.mul_sum, Finset.prod_mul_distrib, mul_comm, mul_left_comm, ψ_sum]
  -- For a fixed difference `z = w' - w`, Cauchy–Schwarz bounds `∫ |f w| |f (w + z)|`.
  have h_cauchy (z : ι → A) :
      ∫⁻ w : ι → A, ‖f w‖ₑ * ‖f (w + z)‖ₑ ≤ ∫⁻ w : ι → A, ‖f w‖ₑ ^ 2 := by
    simpa [← rpow_add_of_nonneg, ← two_mul, lintegral_add_right_eq_self (‖f ·‖ₑ ^ 2)] using
      lintegral_mul_le_Lp_mul_Lq _ .two_two hf.1.enorm (hf.comp_add_right z).1.enorm
  have h_diff (z : ι → A) : ∫⁻ w : ι → A, ‖∫ v : ι → A, g v (w, w + z)‖ₑ ≤
      (∏ i : ι, ‖∫ v : A, G v * P.ψ (star v * ξ * z i)‖ₑ) * ∫⁻ w : ι → A, ‖f w‖ₑ ^ 2 := by
    simpa [g, ← mul_assoc (ψ _), integral_mul_const, lintegral_const_mul'] using
      mul_le_mul' (h_factor z) (h_cauchy z)
  have h_nonneg (v : ι → A) :
      (‖∫ x : (ι → A) × (ι → A), g v x‖ : ℂ) = ∫ x : (ι → A) × (ι → A), g v x := by
    simp [← h_expand, abs_of_nonneg (hG_pos _)]
  simp only [Complex.ofReal_prod, h_expand]
  calc ∫⁻ v, ‖∫ x, g v x‖ₑ
    _ ≤ ‖∫ v, ∫ x, g v x‖ₑ := by
      -- The inner integrals are non-negative reals.
      grw [← ofReal_integral_norm_eq_lintegral_enorm (by exact hg.integral_prod_left),
        Real.ofReal_le_enorm]
      rw [← integral_congr_ae (.of_forall h_nonneg), integral_complex_ofReal]
      simp [enorm]
    _ ≤ ∫⁻ x : (ι → A) × (ι → A), ‖∫ v, g v x‖ₑ := by
      grw [integral_integral_swap hg, enorm_integral_le_lintegral_enorm]
    _ ≤ ∫⁻ z : ι → A, ∫⁻ w, ‖∫ v, g v (w, w + z)‖ₑ := by
      grw [volume_eq_prod, ← (measurePreserving_prod_add_swap ..).map_eq, lintegral_map_le,
        lintegral_prod_le]
      fun_prop
    _ ≤ ∫⁻ z : ι → A, (∏ i, ‖∫ v, G v * P.ψ (star v * ξ * z i)‖ₑ) * ∫⁻ w, ‖f w‖ₑ ^ 2 :=
      lintegral_mono h_diff
    _ = (∫⁻ a : A, ‖∫ v : A, G v * P.ψ (star v * ξ * a)‖ₑ) ^ card ι *
          ∫⁻ w : ι → A, ‖f w‖ₑ ^ 2 := by
      rw [lintegral_mul_const _ (by fun_prop), card, ← Finset.prod_const (lintegral ..),
        ← lintegral_pi_prod _ (by fun_prop), volume_pi]
omit [DecidableEq ι] in
/-- Plancherel's inequality at a place A: for a unit η and f measurable and integrable on A^ι,
∫ |∫ ψ(η v*w) f(w) dw|² dv ≤ (c/md η)^{|ι|} ∫ |f|². Here v*w is `star v ⬝ᵥ w`, ψ is the additive
character of the place, and md is its `modulus`. The constant c = `kernelBound` is part of the data
of the place: a bound in [0, ∞] on the L¹ norm of the Fourier transform of a kernel that the place
provides. -/
lemma Place.plancherel_inequality (η : Aˣ) {f : (ι → A) → ℂ} (hf : Integrable f)
    (hf_meas : Measurable f) :
    ∫⁻ v : ι → A, ‖∫ w : ι → A, P.ψ (η * star v ⬝ᵥ w) * f w‖ₑ ^ 2 ≤
      (P.kernelBound / P.modulus η) ^ card ι * ∫⁻ w : ι → A, ‖f w‖ₑ ^ 2 := by
  classical
  -- Damp the integrand by `∏ i, G (star x * v i)`, which tends to `1` as `x → 0`. By Fatou's lemma
  -- it suffices to bound the damped integral for units `x`, which accumulate at `0`.
  obtain ⟨G, hG, hG_int, hG_pos, hG_zero, hG_mass⟩ := P.exists_plancherel_kernel
  let damped (x : A) (v : ι → A) : ℝ≥0∞ :=
    ‖(‖∫ w, P.ψ (η * star v ⬝ᵥ w) * f w‖ ^ 2 * ∏ i, G (star x * v i) : ℂ)‖ₑ
  have h_limit (v : ι → A) :
      Tendsto (damped · v) (nhds 0) (nhds (‖∫ w, P.ψ (η * star v ⬝ᵥ w) * f w‖ₑ ^ 2)) :=
    Continuous.tendsto' (by fun_prop) 0 _ (by simp [damped, enorm, hG_zero])
  have h_unit (u : Aˣ) : ∫⁻ v : ι → A, damped u v ≤
      (P.kernelBound / P.modulus η) ^ card ι * ∫⁻ w : ι → A, ‖f w‖ₑ ^ 2 := by
    -- Substitute `v ↦ (star u)⁻¹ • v` on the left and `z ↦ η * u⁻¹ * z` in the mass of the kernel;
    -- both sides acquire the factor `(modulus u)⁻¹ ^ card ι`.
    grw [lintegral_eq_mul_lintegral_map (map_mulVec_volume _ (star u⁻¹.1 • 1) _), lintegral_map_le,
        ← hG_mass,
        lintegral_eq_mul_lintegral_map (map_mul_volume (η * u⁻¹)) (modulus_ne_zero _)
          (modulus_ne_top _),
        lintegral_map]
    · have h_cancel (a : A) : star u.1 * (star u⁻¹.1 * a) = a := by simp [← mul_assoc, ← star_mul]
      simpa [damped, smul_mulVec, mul_pow, ENNReal.mul_div_right_comm, ENNReal.div_self,
        mul_assoc, h_cancel] using
        mul_le_mul_right (lintegral_damped_fourier_le (η.1 * u⁻¹.1) hG hG_int hG_pos hf hf_meas)
          ((P.modulus u)⁻¹ ^ card ι)
    -- the side goals: measurability, and the determinant is a unit
    any_goals fun_prop
    all_goals simp [IsUnit.pow]
  grw [lintegral_mono fun v ↦ (h_limit v).liminf_eq.ge, lintegral_liminf_le (by fun_prop)]
  exact liminf_le_of_frequently_le'
    ((mem_closure_iff_frequently.1 (dense_of_ae ae_isUnit 0)).mono (Set.forall_mem_range.2 h_unit))

end Floors
end PoincareMap

end
