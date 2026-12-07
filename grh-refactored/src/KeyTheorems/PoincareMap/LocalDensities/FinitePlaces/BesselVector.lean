module

public import KeyTheorems.PoincareMap.LocalDensities.FinitePlaces.CongruenceBesselVectors
public import KeyTheorems.PoincareMap.LocalDensities.FinitePlaces.LeadingCoordinateUnits
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorConvolutions
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorMeasures

/-!
# Correlations and norms of the finite Bessel vector

Integrating the extended character along translates by the Bessel
unipotent group computes the two-point correlation. The resulting
integral bounds control the norm of the vector and its pairing.

## Relation to the literature

Source: new. Part of the proof of the Poincaré map estimate, shown for this proof.
-/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap.Floors
open MatrixAlgebra.Floors

open Matrix MeasureTheory Measure ENNReal Fintype FloorGroups InnerProductSpace Subgroup
  IntegralPlace Place Set PlaceData Size SemilocalField QuotientGroup Finset

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  [Fintype ι] [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A}

variable [IsHermitianUnit T.splitGram]

variable {F : PlaceData ι T (m + 1)} {x y : T.G} (Z : F.IntermediateGroup)

namespace IntegralPlace.IsLargeLatticeData

variable [h : IsLargeLatticeData F]

/-- The pairing of two translates of the finite Bessel vector as an integral over the Bessel
unipotent group 𝖴. For a large lattice datum and K(g) ≤ Z ≤ K, let fl = `F.unipotentMass` be the
mass of 𝖴 ∩ K(g), let W_Z = `Z.besselVector`, and let χ_g = `extendedBesselChar F.levelUnit` be the
Bessel character of 𝖴, extended to 𝖴 K(g) and by zero outside it. Then fl·⟨W_Z(y), W_Z(yx)⟩ is the
integral of 1_Z(uy)·χ_g(uyx(uy)⁻¹) over u for `ascConv heisenbergMeasure (𝔰.ϱ + 2)`. This is the
convolution η_0 ∗ ⋯ ∗ η_{ϱ+1} of the measures η_l = `heisenbergMeasure l`, where ϱ = `𝔰.ϱ` is the
number of hyperbolic planes of the shape 𝔰. It is carried by 𝖴. -/
theorem unipotentMass_mul_inner_besselVector (y x : T.G) :
    F.unipotentMass.toReal * ⟪Z.besselVector y, Z.besselVector (y * x)⟫_ℂ =
      ∫ u : T.G, Set.indicator Z (fun z : T.G ↦ extendedBesselChar F.levelUnit (z * x * z⁻¹))
        (u * y)
        ∂ascConv heisenbergMeasure (𝔰.ϱ + 2) := by
  classical
  -- On `besselU` the integrand is the sum over the cosets `c` of `a c` times the indicator of a set
  -- `S c`, and `S c` has mass `F.unipotentMass` whenever `a c` does not vanish.
  let ν : Measure T.G := ascConv heisenbergMeasure (𝔰.ϱ + 2)
  let S : Z.Cosets → Set T.G := fun c ↦ {u : T.G | u * (y * c.out.val⁻¹) ∈ F.congruenceSubgroup}
  let a : Z.Cosets → ℂ := fun c ↦ Z.besselVector (y * x) c * star (Z.besselVector y c)
  have hS_meas (c : Z.Cosets) : MeasurableSet (S c) :=
    measurable_mul_const _ measurableSet_unitaryLevel
  have hg : F.levelUnit.val ∈ integers ∧ star F.levelUnit.val = F.levelUnit := h.integral_data.2.2
  have h_mass (c : Z.Cosets) : ν (S c) = F.unipotentMass *
      dirac 1 {z : T.G | ∃ u ∈ T.besselU, u * (z * (y * c.out.val⁻¹)) ∈ F.congruenceSubgroup} := by
    simpa only [mconv_dirac_one] using h.ascConv_mconv_unitaryLevel_coset (θ := dirac 1) hg
  have h_integrand (u : T.G) (hu : u ∈ T.besselU) :
      Set.indicator Z (fun z : T.G ↦ extendedBesselChar F.levelUnit (z * x * z⁻¹)) (u * y) =
        ∑ c : Z.Cosets, (S c).indicator (fun _ ↦ a c) u := by
    by_cases huy : u * y ∈ Z.val
    · -- `u` lies in exactly one `S d`; there the characters of `u⁻¹` in the two factors cancel.
      let d := Z.congruenceCoset huy
      have hS (c : Z.Cosets) : u ∈ S c ↔ c = d := by
        simpa [S, mul_assoc] using Z.congruenceCoset_spec huy c
      have hu_mem : u * (y * d.out.val⁻¹) ∈ F.congruenceSubgroup := (hS d).2 rfl
      have h_right : Z.besselVector y d = P.ψ (F.levelUnit⁻¹.val * simpleRootSum u⁻¹) :=
        extendedBesselChar_eq (inv_mem hu) (by simpa using hu_mem)
      have h_left : Z.besselVector (y * x) d =
          P.ψ (F.levelUnit⁻¹.val * simpleRootSum u⁻¹) * extendedBesselChar F.levelUnit
            (u * y * x * (u * y)⁻¹) := by
        rw [← extendedBesselChar_mul_of_mem_unitaryLevel hu_mem,
          ← extendedBesselChar_besselU_mul (inv_mem hu)]
        simp [IntermediateGroup.besselVector, mul_assoc]
      have h_cancel : a d = extendedBesselChar F.levelUnit (u * y * x * (u * y)⁻¹) := by
        simp [a, h_left, h_right, mul_comm (P.ψ _), mul_assoc, Complex.conj_mul']
      simpa [huy, hS, Set.indicator] using h_cancel.symm
    · -- `u` lies in no `S c`, as K(g) ≤ `Z`.
      obtain ⟨h_lower, -⟩ : F.congruenceSubgroup ≤ Z.val ∧ Z.val ≤ unitaryLevel integers 1
        T.splitGram :=
        Z.prop
      have hS (c : Z.Cosets) : u ∉ S c := fun hc ↦
        huy (by simpa [mul_assoc] using mul_mem (h_lower hc) c.out.prop)
      simp [huy, hS]
  have h_ae : ∀ᵐ u : T.G ∂ν, Set.indicator Z
    (fun z : T.G ↦ extendedBesselChar F.levelUnit (z * x * z⁻¹)) (u * y) =
      ∑ c : Z.Cosets, (S c).indicator (fun _ ↦ a c) u :=
    ae_ascConv_mem_unipotentBelow.mono fun u hu ↦ h_integrand u (unipotentBelow_le_besselU hu)
  have h_fin (c : Z.Cosets) : ν (S c) ≠ ∞ := by
    rw [h_mass]
    exact ENNReal.mul_ne_top unipotentMass_ne_zero_and_ne_top.2 (measure_ne_top _ _)
  rw [integral_congr_ae h_ae,
    integral_finsetSum _ fun c _ ↦ (integrableOn_const (h_fin c)).integrable_indicator (hS_meas c),
    PiLp.inner_apply, mul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  by_cases hc : Z.besselVector y c = 0
  · simp [a, hc]
  -- Otherwise `y c⁻¹ ∈ u K(g)` for some `u`, so the Dirac mass in `h_mass` is `1`.
  obtain ⟨u, hu, huy⟩ : ∃ u ∈ T.besselU, u⁻¹ * (y * c.out.val⁻¹) ∈ F.congruenceSubgroup :=
    exists_besselU_of_extendedBesselChar_ne_zero hc
  have h_one : (1 : T.G) ∈ {z : T.G | ∃ u ∈ T.besselU, u * (z *
    (y * c.out.val⁻¹)) ∈ F.congruenceSubgroup} :=
    ⟨u⁻¹, inv_mem hu, by simpa using huy⟩
  rw [integral_indicator_const _ (hS_meas c), Measure.real, h_mass, dirac_apply_of_mem h_one,
    mul_one]
  simp [a, Complex.real_smul]

/-- For a large lattice datum `F` and a group `Z` with K(g) ≤ Z ≤ K, the set of `u` with `u y ∈ Z`
has mass at most one for the convolution of the measures `heisenbergMeasure`, which is carried by
the Bessel unipotent group 𝖴. -/
theorem ascConv_setOf_mul_mem_le_one (y : T.G) :
    ascConv heisenbergMeasure (𝔰.ϱ + 2) {u : T.G | u * y ∈ Z.val} ≤ 1 := by
  -- `Z` lies in the integral points, and at level `1` the floor volumes are `1`.
  calc ascConv heisenbergMeasure (𝔰.ϱ + 2) {u : T.G | u * y ∈ Z.val}
    _ ≤ (∏ l ∈ Finset.range 𝔰.ϱ, F.floorModulus l 1) * 1 := by
      grw [Z.le_unitaryLevel_one, ← mconv_dirac_one (ascConv heisenbergMeasure (𝔰.ϱ + 2)),
        h.ascConv_mconv_unitaryLevel_coset (by simp), prob_le_one]
    _ = 1 := by simp [floorModulus]

/-- For a large lattice datum and K(g) ≤ Z ≤ K, let `fl = F.unipotentMass` be the mass of 𝖴 ∩ K(g)
and `W_Z = Z.besselVector`. Then `fl ‖W_Z y‖²` is the mass of the `u` with `u y ∈ Z` for
`ascConv heisenbergMeasure (𝔰.ϱ + 2)`. This is the convolution η_0 ∗ ⋯ ∗ η_{ϱ+1} of the measures
η_l = `heisenbergMeasure l`, where ϱ = `𝔰.ϱ` is the number of hyperbolic planes of the shape 𝔰. It
is carried by the Bessel unipotent group 𝖴. -/
theorem enorm_sq_besselVector_mul_unipotentMass (y : T.G) :
    ‖Z.besselVector y‖ₑ ^ 2 * F.unipotentMass =
      ascConv heisenbergMeasure (𝔰.ϱ + 2) {u : T.G | u * y ∈ Z.val} := by
  -- This is `unipotentMass_mul_inner_besselVector` at `x = 1`, where the extended Bessel character
  -- is constant.
  let ν : Measure T.G := ascConv heisenbergMeasure (𝔰.ϱ + 2)
  have h_meas : MeasurableSet {u : T.G | u * y ∈ Z.val} :=
    measurable_mul_const y Z.isOpen.measurableSet
  have h_phase : ‖extendedBesselChar F.levelUnit (1 : T.G)‖ₑ = 1 := by
    rw [extendedBesselChar_eq (one_mem _) (by simp), ← ofReal_norm]
    simp
  have h_indicator (u : T.G) : Set.indicator Z
    (fun z : T.G ↦ extendedBesselChar F.levelUnit (z * 1 * z⁻¹)) (u * y) =
      {u : T.G | u * y ∈ Z.val}.indicator (fun _ ↦ extendedBesselChar F.levelUnit (1 : T.G)) u := by
    by_cases huy : u * y ∈ Z.val
    · simp [huy]
    · simp [huy]
  have h_unfold : F.unipotentMass.toReal * ⟪Z.besselVector y, Z.besselVector y⟫_ℂ =
      ν.real {u : T.G | u * y ∈ Z.val} • extendedBesselChar F.levelUnit (1 : T.G) := by
    rw [← integral_indicator_const _ h_meas]
    simpa only [mul_one y, h_indicator] using unipotentMass_mul_inner_besselVector Z y 1
  calc ‖Z.besselVector y‖ₑ ^ 2 * F.unipotentMass
    _ = ‖F.unipotentMass.toReal * ⟪Z.besselVector y, Z.besselVector y⟫_ℂ‖ₑ := by
      -- `toReal_prod` would expand the product `F.unipotentMass`.
      simp [← ofReal_norm, mul_comm F.unipotentMass, -toReal_prod]
    _ = ν {u : T.G | u * y ∈ Z.val} := by
      rw [h_unfold, enorm_smul, h_phase, mul_one, Real.enorm_of_nonneg measureReal_nonneg,
        ofReal_measureReal ((ascConv_setOf_mul_mem_le_one Z y).trans_lt one_lt_top).ne]

/-- For a large lattice datum `F` and a group `Z` with K(g) ≤ Z ≤ K, the normalised Bessel vector
`√fl W_Z` has norm at most one at every point, where `fl = F.unipotentMass` is the mass of 𝖴 ∩ K(g)
and `W_Z = Z.besselVector`. -/
theorem enorm_sq_besselVector_mul_le_one (y : T.G) :
    ‖Z.besselVector y‖ₑ ^ 2 * F.unipotentMass ≤ 1 :=
  (enorm_sq_besselVector_mul_unipotentMass Z y).trans_le (ascConv_setOf_mul_mem_le_one Z y)

/-- For a large lattice datum `F` and a group `Z` with K(g) ≤ Z ≤ K, let `fl = F.unipotentMass` be
the mass of 𝖴 ∩ K(g) and `W_Z = Z.besselVector`. The squared norm of `√fl W_Z` on 𝖴∖G is the measure
of `Z`. Functions on 𝖴∖G are integrated against `F.quotientMeasureFrom 0`, the product of
the measures of all floors. -/
theorem lintegral_enorm_sq_besselVector :
    F.unipotentMass * ∫⁻ y : T.G, ‖Z.besselVector y‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 =
      F.groupMeasure Z := by
  let ν : Measure T.G := ascConv heisenbergMeasure (𝔰.ϱ + 2)
  have h_conv : F.groupMeasure = ν ∗ₘ F.quotientMeasureFrom 0 := F.partialGroupMeasure_zero_eq
  obtain ⟨-, h_top⟩ : F.unipotentMass ≠ 0 ∧ F.unipotentMass ≠ ∞ :=
    unipotentMass_ne_zero_and_ne_top
  calc F.unipotentMass * ∫⁻ y : T.G, ‖Z.besselVector y‖ₑ ^ 2 ∂F.quotientMeasureFrom 0
    _ = ∫⁻ y : T.G, ‖Z.besselVector y‖ₑ ^ 2 * F.unipotentMass ∂F.quotientMeasureFrom 0 := by
      rw [mul_comm, lintegral_mul_const' _ _ h_top]
    _ = ∫⁻ y : T.G, ν {u : T.G | u * y ∈ Z.val} ∂F.quotientMeasureFrom 0 :=
      lintegral_congr (enorm_sq_besselVector_mul_unipotentMass Z)
    _ = (ν ∗ₘ F.quotientMeasureFrom 0) Z := (mconv_apply_eq_lintegral Z.isOpen.measurableSet).symm
    _ = F.groupMeasure Z := by rw [h_conv]

/-- For a large lattice datum `F` and a group `Z` with K(g) ≤ Z ≤ K, let `fl = F.unipotentMass` be
the mass of 𝖴 ∩ K(g) and `W_Z = Z.besselVector`. For fixed `x`, the integral of |⟨W_Z(x), W_Z(y)⟩|²
over `y` in 𝖴∖G, that is against `F.quotientMeasureFrom 0`, times fl², is at most
‖W_Z(x)‖² · vol(K(g)). -/
theorem lintegral_inner_besselVector_sq_mul_le (x : T.G) :
    (∫⁻ y : T.G, ‖⟪Z.besselVector x, Z.besselVector y⟫_ℂ‖ₑ ^ 2 ∂F.quotientMeasureFrom 0) *
        F.unipotentMass * F.unipotentMass ≤
      ‖Z.besselVector x‖ₑ ^ 2 * F.groupMeasure F.congruenceSubgroup := by
  classical
  -- Only the `y` in a set `S` of mass vol(K(g)) / fl count, and `√fl ‖W_Z y‖ ≤ 1` bounds
  -- `√fl |⟨W_Z x, W_Z y⟩|` by `‖W_Z x‖`.
  let θ : Measure T.G := F.quotientMeasureFrom 0
  have h_conv : F.groupMeasure = ascConv heisenbergMeasure (𝔰.ϱ + 2) ∗ₘ θ :=
    F.partialGroupMeasure_zero_eq
  by_cases hx : Z.besselVector x = 0
  · simp [hx]
  obtain ⟨u, hu, hux⟩ : ∃ u ∈ T.besselU, u * x ∈ F.boxSet :=
    (isCut_besselVector Z).exists_mul_mem_box hx
  let S : Set T.G := {y : T.G | ∃ v ∈ T.besselU, v * (y * (u * x)⁻¹) ∈ F.congruenceSubgroup}
  -- By right invariance K(g) has the measure of the coset K(g) `u * x`; unfold along `besselU`.
  have h_mass : F.groupMeasure F.congruenceSubgroup = F.unipotentMass * θ S := by
    have hg : F.levelUnit.val ∈ integers ∧ star F.levelUnit.val = F.levelUnit := h.integral_data.2.2
    calc F.groupMeasure F.congruenceSubgroup
      _ = F.groupMeasure {z : T.G | z * (u * x)⁻¹ ∈ F.congruenceSubgroup} :=
        (measure_preimage_mul_right _ (u * x)⁻¹ _).symm
      _ = F.unipotentMass * θ S := by
        rw [h_conv]
        exact h.ascConv_mconv_unitaryLevel_coset hg
  -- The pairing vanishes outside `S`: the integral point `u * x` normalises K(g).
  have h_supp (y : T.G) (hy : ⟪Z.besselVector x, Z.besselVector y⟫_ℂ ≠ 0) : y ∈ S := by
    obtain ⟨v, hv, w, hw, -, h_close⟩ : ∃ v ∈ besselU, ∃ w ∈ besselU,
        v * x ∈ unitaryLevel integers 1 T.splitGram ∧ (v * x)⁻¹ * (w * y) ∈ F.congruenceSubgroup :=
      exists_mem_congruenceSubgroup_of_inner_ne_zero Z hy
    refine ⟨u * v⁻¹ * w, mul_mem (mul_mem hu (inv_mem hv)) hw, ?_⟩
    simpa [mul_assoc] using conj_mem_unitaryLevel (box_eq.le hux) h_close
  have h_bound (y : T.G) :
      ‖⟪Z.besselVector x, Z.besselVector y⟫_ℂ‖ₑ ^ 2 * F.unipotentMass ≤
        S.indicator (fun _ ↦ ‖Z.besselVector x‖ₑ ^ 2) y := by
    by_cases hy : ⟪Z.besselVector x, Z.besselVector y⟫_ℂ = 0
    · simp [hy]
    have h_schwarz : ‖⟪Z.besselVector x, Z.besselVector y⟫_ℂ‖ₑ ≤
        ‖Z.besselVector x‖ₑ * ‖Z.besselVector y‖ₑ :=
      coe_le_coe.2 (nnnorm_inner_le_nnnorm _ _)
    rw [Set.indicator_of_mem (h_supp y hy)]
    grw [h_schwarz, mul_pow, mul_assoc, enorm_sq_besselVector_mul_le_one, mul_one]
  calc
    _ ≤ (∫⁻ y : T.G, S.indicator (fun _ ↦ ‖Z.besselVector x‖ₑ ^ 2) y ∂θ) * F.unipotentMass := by
      grw [lintegral_mul_const_le, lintegral_mono h_bound]
    _ ≤ ‖Z.besselVector x‖ₑ ^ 2 * F.groupMeasure F.congruenceSubgroup := by
      grw [lintegral_indicator_const_le, h_mass, mul_assoc, mul_comm F.unipotentMass]

/-- For a large lattice datum `F` and a group `Z` with K(g) ≤ Z ≤ K, let `fl = F.unipotentMass` be
the mass of 𝖴 ∩ K(g) and `W_Z = Z.besselVector`. The integral `F.pairingNormSq` of |⟨W_Z(x),
W_Z(y)⟩|² over (𝖴∖G)², times fl, is at most `Z.massRatio`, the number vol(Z) · vol(K(g)) / fl² for
the Haar measure vol = `F.groupMeasure`. -/
theorem pairingNormSq_mul_le_massRatio :
    F.pairingNormSq Z.besselVector * F.unipotentMass ≤ Z.massRatio := by
  -- Bound the integral over `y`, then integrate over `x` by `lintegral_enorm_sq_besselVector`.
  let θ : Measure T.G := F.quotientMeasureFrom 0
  let I : T.G → ℝ≥0∞ := fun x ↦ ∫⁻ y : T.G, ‖⟪Z.besselVector x, Z.besselVector y⟫_ℂ‖ₑ ^ 2 ∂θ
  have h_le : F.pairingNormSq Z.besselVector * F.unipotentMass * F.unipotentMass ≤
      ∫⁻ x : T.G, ‖Z.besselVector x‖ₑ ^ 2 * F.groupMeasure F.congruenceSubgroup ∂θ :=
    calc (∫⁻ x : T.G, I x ∂θ) * F.unipotentMass * F.unipotentMass
      _ ≤ ∫⁻ x : T.G, I x * F.unipotentMass * F.unipotentMass ∂θ := by
        grw [lintegral_mul_const_le, lintegral_mul_const_le]
      _ ≤ ∫⁻ x : T.G, ‖Z.besselVector x‖ₑ ^ 2 * F.groupMeasure F.congruenceSubgroup ∂θ :=
        lintegral_mono (lintegral_inner_besselVector_sq_mul_le Z)
  have h_sq_ne_zero : F.unipotentMass ^ 2 ≠ 0 := by simp
  have h_sq_ne_top : F.unipotentMass ^ 2 ≠ ∞ := by simp
  rw [IntermediateGroup.massRatio,
    ENNReal.le_div_iff_mul_le (.inl h_sq_ne_zero) (.inl h_sq_ne_top)]
  calc F.pairingNormSq Z.besselVector * F.unipotentMass * F.unipotentMass ^ 2
    _ = F.unipotentMass * (F.pairingNormSq Z.besselVector * F.unipotentMass * F.unipotentMass) := by
      ring
    _ ≤ F.unipotentMass *
        ∫⁻ x : T.G, ‖Z.besselVector x‖ₑ ^ 2 * F.groupMeasure F.congruenceSubgroup ∂θ := by
      grw [h_le]
    _ = F.groupMeasure Z * F.groupMeasure F.congruenceSubgroup := by
      rw [lintegral_mul_const' _ _ (groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one),
        ← mul_assoc, lintegral_enorm_sq_besselVector]

/-- For a large lattice datum `F`, a group `Z` with K(g) ≤ Z ≤ K and `x` in the unitary group `T.G`,
write χ_g = `extendedBesselChar F.levelUnit` and W_Z = `Z.besselVector`. The absolute value of ∫_Z
χ_g(y x y⁻¹) dy for `F.groupMeasure`, the inner integral of `F.massIntegral Z`, is the absolute
value of an integral times the mass `F.unipotentMass` of 𝖴 ∩ K(g). That integral is the integral of
⟨W_Z(z), W_Z(z x)⟩ over z for `F.quotientMeasureFrom 0`. -/
theorem enorm_integral_extendedBesselChar_eq_enorm_mul :
    ‖∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure‖ₑ =
      ‖F.partialCorrelation 0 (frameCorrelation Z.besselVector 1) 1 x‖ₑ * F.unipotentMass := by
  let ν : Measure T.G := ascConv heisenbergMeasure (𝔰.ϱ + 2)
  let θ : Measure T.G := F.quotientMeasureFrom 0
  have h_conv : F.groupMeasure = ν ∗ₘ θ := F.partialGroupMeasure_zero_eq
  let f : T.G → ℂ := Set.indicator Z fun z : T.G ↦ extendedBesselChar F.levelUnit (z * x * z⁻¹)
  have h_on : IntegrableOn (fun z : T.G ↦ extendedBesselChar F.levelUnit (z * x * z⁻¹)) Z
    F.groupMeasure :=
    integrableOn_of_bounded (groupMeasure_ne_top Z.le_unitaryLevel_one) (by fun_prop)
      (.of_forall fun _ ↦ norm_extendedBesselChar_le_one)
  have h_int : Integrable f (ν ∗ₘ θ) := by
    rw [← h_conv]
    exact h_on.integrable_indicator Z.isOpen.measurableSet
  have h_pairing : F.partialCorrelation 0 (frameCorrelation Z.besselVector 1) 1 x =
      ∫ y : T.G, ⟪Z.besselVector y, Z.besselVector (y * x)⟫_ℂ ∂θ := by
    simp [partialCorrelation, θ]
  -- Integrate `unipotentMass_mul_inner_besselVector` over `y` against `θ`.
  have h_unfold : ∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure =
      F.unipotentMass.toReal * F.partialCorrelation 0 (frameCorrelation Z.besselVector 1) 1 x :=
    calc
      _ = ∫ z : T.G, f z ∂(ν ∗ₘ θ) := by rw [← integral_indicator Z.isOpen.measurableSet, h_conv]
      _ = ∫ y : T.G, ∫ u : T.G, f (u * y) ∂ν ∂θ :=
        (integral_mconv h_int).trans (integral_integral_swap (h_int.comp_measurable measurable_mul))
      _ = ∫ y : T.G, F.unipotentMass.toReal * ⟪Z.besselVector y, Z.besselVector (y * x)⟫_ℂ ∂θ := by
        simp only [unipotentMass_mul_inner_besselVector Z, f, ν]
      _ = F.unipotentMass.toReal * F.partialCorrelation 0 (frameCorrelation Z.besselVector 1) 1
        x := by
        rw [integral_const_mul, h_pairing]
  -- `toReal_prod` would expand the product `F.unipotentMass`.
  simp [h_unfold, mul_comm F.unipotentMass, ← ofReal_norm, -toReal_prod]

end IntegralPlace.IsLargeLatticeData

end PoincareMap.Floors

end
