module

public import Lib.Adelic.Witt.WittTheorem
public import Lib.General.Analysis.MeanValueAndTaylor
public import Lib.General.LinearAlgebra.HermitianMatrices

/-!
# Smooth families of isometries that carry an isotropic vector to its neighbours

Let `x₀` and `y₀` be isotropic vectors of a hermitian space over `ℂ` that are not orthogonal.
Elements of the unitary group that depend smoothly on `x` carry `y₀` to `x` for isotropic `x` near
`x₀` (they are built as quasi-reflections). For a form given by signs, each such element, composed
with the inverse of the one at `x₀`, carries `x₀` itself to `x`.

The notions used in the statements:
* `U J` is the unitary group of a matrix `J`: the invertible `g` with `gᴴ * J * g = J`.
* `signMatrix ε` is the diagonal matrix of the signs `ε i`, and `USign ε = U (signMatrix ε)`.

## Relation to the literature

Known result: Witt's extension theorem for hermitian forms, here in a smooth local form for
isotropic vectors. See also `Lib.Adelic.Witt.IwasawaDecomposition`.
-/

@[expose] public section

namespace New.Exchange

open Matrix ContDiff Norms.Elementwise Filter

variable {m : Type} [Fintype m] [DecidableEq m]

/-- Contract all points into the radius of a supplied bump and fix a neighborhood of its center.
Rewritten from `New.Exchange.exists_contDiff_mem_eventually_eq_self`. -/
noncomputable def smoothNeighborhoodMap {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [HasContDiffBump X] {x₀ : X} (b : ContDiffBump x₀) : X → X :=
  fun x ↦ x₀ + b x • (x - x₀)

/-- The contracted map is smooth and equals the identity near the center. -/
lemma smoothNeighborhoodMap_spec {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [HasContDiffBump X] {x₀ : X} (b : ContDiffBump x₀) :
    ContDiff ℝ ∞ (smoothNeighborhoodMap b) ∧
      (∀ x, smoothNeighborhoodMap b x ∈ Metric.ball x₀ b.rOut) ∧
      ∀ᶠ x : X in nhds x₀, smoothNeighborhoodMap b x = x := by
  unfold smoothNeighborhoodMap
  refine ⟨?_, fun x ↦ ?_, ?_⟩
  · exact contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const))
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg b.nonneg]
    rcases lt_or_ge ‖x - x₀‖ b.rOut with h_near | h_far
    · exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt h_near
    · rw [b.zero_of_le_dist (h_far.trans_eq (dist_eq_norm x x₀).symm), zero_mul]
      exact b.rOut_pos
  · filter_upwards [b.eventuallyEq_one] with x hx
    simp [hx]

/-- For every neighbourhood `N` of `x₀` in a finite-dimensional real normed space there is a
smooth map of the whole space into `N` that is the identity near `x₀`. -/
lemma exists_contDiff_mem_eventually_eq_self {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {x₀ : X} {N : Set X} (hN : N ∈ nhds x₀) :
    ∃ ρ : X → X, ContDiff ℝ ∞ ρ ∧ (∀ x : X, ρ x ∈ N) ∧ ∀ᶠ x : X in nhds x₀, ρ x = x := by
  obtain ⟨r, hr, h_ball⟩ := Metric.mem_nhds_iff.1 hN
  let b : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨h_smooth, h_mem, h_eq⟩ := smoothNeighborhoodMap_spec b
  exact ⟨smoothNeighborhoodMap b, h_smooth, fun x ↦ h_ball (h_mem x), h_eq⟩

/-- The nonzero parameter of the reflection carrying an isotropic vector to a nearby vector. -/
noncomputable def isotropicParameter (J : Matrix m m ℂ) (y x : m → ℂ) : ℂ :=
  star x ⬝ᵥ J *ᵥ x / 2 - star x ⬝ᵥ J *ᵥ y

omit [DecidableEq m] in
private lemma contDiff_isotropicParameter (J : Matrix m m ℂ) (y : m → ℂ) :
    ContDiff ℝ ∞ (isotropicParameter J y) := by
  unfold isotropicParameter
  simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def]
  fun_prop

omit [DecidableEq m] in
lemma isotropicParameter_trace {J : Matrix m m ℂ} (hJ : Jᴴ = J) {y : m → ℂ}
    (hy : star y ⬝ᵥ J *ᵥ y = 0) (x : m → ℂ) :
    isotropicParameter J y x + star (isotropicParameter J y x) = star (y - x) ⬝ᵥ J *ᵥ (y - x) := by
  simp only [isotropicParameter, star_sub, star_div₀, star_dotProduct_mulVec_comm hJ, star_ofNat, mulVec_sub,
    sub_dotProduct,
    dotProduct_sub, hy]
  ring

/-- The reflection family associated with a supplied map into the nonzero-parameter neighborhood.
Rewritten from `New.Exchange.exists_contDiff_carrying_isotropic`. -/
noncomputable def isotropicReflectionFamily {J : Matrix m m ℂ} (hJ : Jᴴ = J) (hJ_unit : IsUnit J)
    {y : m → ℂ} (hy : star y ⬝ᵥ J *ᵥ y = 0) (ρ : (m → ℂ) → m → ℂ)
    (hρ : ∀ x, isotropicParameter J y (ρ x) ≠ 0) : (m → ℂ) → U J :=
  fun x ↦ quasiReflection hJ hJ_unit (y - ρ x) (.mk0 (isotropicParameter J y (ρ x)) (hρ x))
    (isotropicParameter_trace hJ hy (ρ x))

/-- The reflection family is smooth and sends the source vector to nearby isotropic vectors. -/
lemma isotropicReflectionFamily_spec {J : Matrix m m ℂ} (hJ : Jᴴ = J) (hJ_unit : IsUnit J)
    {x₀ y₀ : m → ℂ} (hy₀ : star y₀ ⬝ᵥ J *ᵥ y₀ = 0) (ρ : (m → ℂ) → m → ℂ)
    (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_ne : ∀ x, isotropicParameter J y₀ (ρ x) ≠ 0)
    (hρ_eq : ∀ᶠ x in nhds x₀, ρ x = x) :
    let k := isotropicReflectionFamily hJ hJ_unit hy₀ ρ hρ_ne
    ContDiff ℝ ∞ (fun x : m → ℂ ↦ (k x : Matrix m m ℂ)) ∧
      ∀ᶠ x : m → ℂ in nhds x₀, star x ⬝ᵥ J *ᵥ x = 0 → (k x : Matrix m m ℂ) *ᵥ y₀ = x := by
  let σ := isotropicParameter J y₀
  have hσ_smooth : ContDiff ℝ ∞ σ := contDiff_isotropicParameter J y₀
  refine ⟨?_, ?_⟩
  · have h_inv : ContDiff ℝ ∞ fun x ↦ (σ (ρ x))⁻¹ := (hσ_smooth.comp hρ_smooth).inv hρ_ne
    refine contDiff_pi' fun i ↦ contDiff_pi' fun j ↦ ?_
    suffices h_entry : ContDiff ℝ ∞ fun x ↦ (1 : Matrix m m ℂ) i j - (σ (ρ x))⁻¹ *
        ((y₀ i - ρ x i) * ∑ l, starRingEnd ℂ (y₀ l - ρ x l) * J l j) by
      simpa [isotropicReflectionFamily, σ, quasiReflection, vecMulVec_apply, vecMul, dotProduct] using h_entry
    fun_prop
  · filter_upwards [hρ_eq] with x hx h_iso
    have h_ne : σ x ≠ 0 := by simpa only [hx] using hρ_ne x
    have h_form : star (y₀ - x) ⬝ᵥ J *ᵥ y₀ = σ x := by simp [σ, isotropicParameter, hy₀, h_iso]
    -- the quasi-reflection subtracts from `y₀` the vector `y₀ - x`, with coefficient `1`;
    -- `-star_sub` keeps the form in the shape of `h_form`
    suffices h_reflect : y₀ - ((σ x)⁻¹ * (star (y₀ - x) ⬝ᵥ J *ᵥ y₀)) • (y₀ - x) = x by
      simpa [isotropicReflectionFamily, σ, quasiReflection, hx, sub_mulVec, smul_mulVec, vecMulVec_mulVec, ← dotProduct_mulVec,
        smul_smul, -star_sub] using h_reflect
    rw [h_form, inv_mul_cancel₀ h_ne, one_smul, sub_sub_cancel]

/-- Let `J` be an invertible hermitian matrix, and let `x₀` and `y₀` be isotropic and not
orthogonal for the form `(v, w) ↦ star v ⬝ᵥ J *ᵥ w`. There are elements `k x` of the unitary
group `U J` of this form, smooth in `x`, with `k x *ᵥ y₀ = x` for all isotropic `x` near `x₀`. -/
lemma exists_contDiff_carrying_isotropic {J : Matrix m m ℂ} (hJ : Jᴴ = J) (hJ_unit : IsUnit J)
    {x₀ y₀ : m → ℂ} (hx₀ : star x₀ ⬝ᵥ J *ᵥ x₀ = 0) (hy₀ : star y₀ ⬝ᵥ J *ᵥ y₀ = 0)
    (h_pair : star x₀ ⬝ᵥ J *ᵥ y₀ ≠ 0) :
    ∃ k : (m → ℂ) → U J, ContDiff ℝ ∞ (fun x : m → ℂ ↦ (k x : Matrix m m ℂ)) ∧
      ∀ᶠ x : m → ℂ in nhds x₀, star x ⬝ᵥ J *ᵥ x = 0 → (k x : Matrix m m ℂ) *ᵥ y₀ = x := by
  have hσ_smooth := contDiff_isotropicParameter J y₀
  have hσ_ne : ∀ᶠ x in nhds x₀, isotropicParameter J y₀ x ≠ 0 :=
    hσ_smooth.continuous.continuousAt.eventually_ne (by simpa [isotropicParameter, hx₀] using h_pair)
  obtain ⟨r, hr, h_ball⟩ := Metric.mem_nhds_iff.1 hσ_ne
  let b : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨h_smooth, h_mem, h_eq⟩ := smoothNeighborhoodMap_spec b
  exact ⟨_, isotropicReflectionFamily_spec hJ hJ_unit hy₀ (smoothNeighborhoodMap b)
    h_smooth (fun x ↦ h_ball (h_mem x)) h_eq⟩

/-- Normalize a family of isometries by its value at the starting point.
Rewritten from `New.Exchange.exists_contDiff_eventually_mulVec_eq`. -/
noncomputable def normalizeUnitaryFamily {J : Matrix m m ℂ} (r : (m → ℂ) → U J) (x₀ : m → ℂ) :
    (m → ℂ) → U J :=
  fun x ↦ r x * (r x₀)⁻¹

/-- A normalized smooth family sends the starting point to each nearby point it parametrizes. -/
lemma normalizeUnitaryFamily_spec {J : Matrix m m ℂ} {r : (m → ℂ) → U J} {x₀ y₀ : m → ℂ}
    (h_smooth : ContDiff ℝ ∞ (fun x ↦ (r x : Matrix m m ℂ)))
    (h_start : (r x₀ : Matrix m m ℂ) *ᵥ y₀ = x₀) {P : (m → ℂ) → Prop}
    (h_map : ∀ᶠ x in nhds x₀, P x → (r x : Matrix m m ℂ) *ᵥ y₀ = x) :
    ContDiff ℝ ∞ (fun x ↦ (normalizeUnitaryFamily r x₀ x : Matrix m m ℂ)) ∧
      ∀ᶠ x in nhds x₀, P x → (normalizeUnitaryFamily r x₀ x : Matrix m m ℂ) *ᵥ x₀ = x := by
  refine ⟨contDiff_matrix_mul.comp (h_smooth.prodMk contDiff_const), ?_⟩
  have h_inv : (↑(r x₀)⁻¹ : Matrix m m ℂ) *ᵥ x₀ = y₀ :=
    calc _ = (↑(r x₀)⁻¹ : Matrix m m ℂ) *ᵥ (r x₀ : Matrix m m ℂ) *ᵥ y₀ := by rw [h_start]
      _ = y₀ := by rw [mulVec_mulVec, Subgroup.coe_inv, Units.inv_mul, one_mulVec]
  filter_upwards [h_map] with x h_carry hx
  rw [normalizeUnitaryFamily, Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, h_inv, h_carry hx]

/-- Let `x₀ ≠ 0` be isotropic for the form of `signMatrix ε`, the diagonal matrix of the signs `ε`.
There are elements `k x` of its unitary group `USign ε`, smooth in `x`, that carry `x₀` to `x` for
all isotropic `x` near `x₀`.
HANDOFF: use `normalizeUnitaryFamily` when the local reflection family is provided. -/
lemma exists_contDiff_eventually_mulVec_eq {ε : m → ℤˣ} {x₀ : m → ℂ} (h_ne : x₀ ≠ 0)
    (h_iso : star x₀ ⬝ᵥ signMatrix ε *ᵥ x₀ = 0) :
    ∃ k : (m → ℂ) → USign ε, ContDiff ℝ ∞ (fun x : m → ℂ ↦ (k x : Matrix m m ℂ)) ∧
      ∀ᶠ x : m → ℂ in nhds x₀,
        star x ⬝ᵥ signMatrix ε *ᵥ x = 0 → (k x : Matrix m m ℂ) *ᵥ x₀ = x := by
  -- Pass from `x₀` to `J x₀`, which is isotropic and not orthogonal to `x₀`, and from there to `x`.
  let J : Matrix m m ℂ := signMatrix ε
  have hJ : Jᴴ = J := IsHermitianInvolution.isHermitian
  have hJJ : J *ᵥ J *ᵥ x₀ = x₀ := by rw [mulVec_mulVec, IsHermitianInvolution.mul_self, one_mulVec]
  have hy_iso : star (J *ᵥ x₀) ⬝ᵥ J *ᵥ J *ᵥ x₀ = 0 := by
    rwa [hJJ, star_mulVec, hJ, ← dotProduct_mulVec]
  have h_pair : star x₀ ⬝ᵥ J *ᵥ J *ᵥ x₀ ≠ 0 := by
    open ComplexOrder in rwa [hJJ, Ne, dotProduct_star_self_eq_zero]
  obtain ⟨r, hr_smooth, hr⟩ : ∃ r : (m → ℂ) → U J, ContDiff ℝ ∞ (fun x ↦ (r x : Matrix m m ℂ)) ∧
      ∀ᶠ x in nhds x₀, star x ⬝ᵥ J *ᵥ x = 0 → (r x : Matrix m m ℂ) *ᵥ J *ᵥ x₀ = x :=
    exists_contDiff_carrying_isotropic hJ IsHermitianInvolution.isUnit h_iso hy_iso h_pair
  exact ⟨normalizeUnitaryFamily r x₀, normalizeUnitaryFamily_spec hr_smooth (hr.self_of_nhds h_iso) hr⟩

end New.Exchange
