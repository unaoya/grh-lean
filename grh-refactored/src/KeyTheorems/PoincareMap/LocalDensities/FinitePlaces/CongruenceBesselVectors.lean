module

public import KeyTheorems.PoincareMap.LocalDensities.Places.Densities
public import KeyTheorems.PoincareMap.LocalDensities.FinitePlaces.StandardLevel.FramesStandardLevel
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups

/-!
# Bessel vectors on cosets of the congruence subgroup

The extended character agrees with the Bessel character on the product
of the unipotent group and the principal congruence subgroup, and
vanishes elsewhere. Its translates over the intermediate cosets form
a cut Bessel vector.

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

section Phase

open scoped Classical in
/-- The function χ_g on the unitary group: equal to ψ(σ(u) / g) on u K(g) for `u` in the Bessel
unipotent group 𝖴 = `besselU`, and to 0 off 𝖴 K(g). Here ψ is the character of the place,
σ = `simpleRootSum` is the sum of the entries at the simple roots, and K(g) is the principal
congruence subgroup of level `g`. The value does not depend on the chosen `u`: see
`extendedBesselChar_eq`. -/
def IntegralPlace.extendedBesselChar (g : Aˣ) (z : T.G) : ℂ :=
  ∑ᶠ z' ∈ {t : ℂ | ∃ u ∈ T.besselU, u⁻¹ * z ∈ unitaryLevel integers g T.splitGram ∧
    P.ψ (g⁻¹.val * simpleRootSum u) = t}, z'

/-- The function χ_g = `extendedBesselChar g` vanishes off 𝖴 K(g), the product of the Bessel
unipotent group and the principal congruence subgroup of level `g`. -/
theorem IntegralPlace.extendedBesselChar_eq_zero {y : T.G} {g : Aˣ}
    (hy : ¬∃ u ∈ T.besselU, u⁻¹ * y ∈ unitaryLevel integers g T.splitGram) :
      extendedBesselChar g y = 0 := by
  have hempty : {t : ℂ | ∃ u ∈ T.besselU, u⁻¹ * y ∈ unitaryLevel integers g T.splitGram ∧
      P.ψ (g⁻¹.val * simpleRootSum u) = t} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨u, hu, hlev, _⟩ ↦ hy ⟨u, hu, hlev⟩
  rw [extendedBesselChar, hempty]
  simp

/-- A point where χ_g = `extendedBesselChar g` does not vanish lies in 𝖴 K(g), the product of the
Bessel unipotent group and the principal congruence subgroup of level `g`. -/
theorem IntegralPlace.exists_besselU_of_extendedBesselChar_ne_zero {y : T.G} {g : Aˣ}
    (hy : extendedBesselChar g y ≠ 0) :
    ∃ u ∈ T.besselU, u⁻¹ * y ∈ unitaryLevel integers g T.splitGram :=
  by_contra fun h_none ↦ hy (extendedBesselChar_eq_zero h_none)

/-- If `y` lies in u K(g), with `u` in the Bessel unipotent group and K(g) the principal congruence
subgroup, then χ_g = `extendedBesselChar g` has the value ψ(σ(u) / g) at `y`, where σ =
`simpleRootSum`. -/
lemma IntegralPlace.extendedBesselChar_eq {y u : T.G} {g : Aˣ} (hu : u ∈ T.besselU)
    (huy : u⁻¹ * y ∈ unitaryLevel integers g T.splitGram) :
    extendedBesselChar g y = P.ψ (g⁻¹.val * simpleRootSum u) := by
  have h_single : {t : ℂ | ∃ v ∈ T.besselU, v⁻¹ * y ∈ unitaryLevel integers g T.splitGram ∧
      P.ψ (g⁻¹.val * simpleRootSum v) = t} = {P.ψ (g⁻¹.val * simpleRootSum u)} := by
    ext t
    constructor
    · rintro ⟨v, hv, hvy, rfl⟩
      change P.ψ (g⁻¹.val * simpleRootSum v) = P.ψ (g⁻¹.val * simpleRootSum u)
      have h_lev : v⁻¹ * u ∈ unitaryLevel integers g T.splitGram := by
        simpa using mul_mem hvy (inv_mem huy)
      -- The character `ψ` is trivial on the integers, which are self-dual.
      have h_int : g⁻¹.val * simpleRootSum (v⁻¹ * u) ∈ integers := inv_mul_simpleRootSum_mem h_lev
      have h_triv : P.ψ (g⁻¹.val * simpleRootSum (v⁻¹ * u)) = 1 := by
        simpa using (self_dual _).2 h_int 1 (one_mem _)
      have h_add : simpleRootSum u = simpleRootSum v + simpleRootSum (v⁻¹ * u) := by
        rw [← simpleRootSum_mul (mem_partialUnitriangularGroup_of_mem_besselU hv)
          (mem_partialUnitriangularGroup_of_mem_besselU (mul_mem (inv_mem hv) hu)), mul_inv_cancel_left]
      rw [h_add, mul_add, P.ψ.map_add_eq_mul, h_triv, mul_one]
    · rintro rfl
      exact ⟨u, hu, huy, rfl⟩
  rw [extendedBesselChar, h_single]
  simp

/-- The values of χ_g = `extendedBesselChar g` have absolute value at most 1. -/
theorem IntegralPlace.norm_extendedBesselChar_le_one {y : T.G} {g : Aˣ} :
    ‖extendedBesselChar g y‖ ≤ 1 := by
  by_cases h : ∃ u ∈ T.besselU, u⁻¹ * y ∈ unitaryLevel integers g T.splitGram
  · obtain ⟨u, hu, huy⟩ := h
    rw [extendedBesselChar_eq hu huy]
    exact (P.norm_psi _).le
  · simp [extendedBesselChar_eq_zero h]

/-- Let `x` lie in the Bessel subgroup `besselS`, which contains and normalises the Bessel unipotent
group 𝖴, and in u K(g), with `u` in 𝖴 and K(g) the principal congruence subgroup. Then left
translation by `x` multiplies χ_g = `extendedBesselChar g` by ψ(σ(u) / g). -/
theorem IntegralPlace.extendedBesselChar_besselS_mul {x y u : T.G} {g : Aˣ} (hx : x ∈ T.besselS)
    (hu : u ∈ T.besselU) (hux : u⁻¹ * x ∈ unitaryLevel integers g T.splitGram) :
    extendedBesselChar g (x * y) = P.ψ (g⁻¹.val * simpleRootSum u) * extendedBesselChar g y := by
  -- `x` normalises `besselU`, so `y ∈ v K(g)` gives `x * y ∈ (x * v * x⁻¹ * u) K(g)`, and
  -- conversely.
  by_cases hy : ∃ v ∈ T.besselU, v⁻¹ * y ∈ unitaryLevel integers g T.splitGram
  · obtain ⟨v, hv, hvy⟩ := hy
    have h_conj : x * v * x⁻¹ ∈ T.besselU := (besselS_le_normalizer_besselU hx v).1 hv
    have h_lev : (x * v * x⁻¹ * u)⁻¹ * (x * y) ∈ unitaryLevel integers g T.splitGram := by
      simpa [mul_assoc] using mul_mem hux hvy
    -- `simpleRootSum` is additive on `besselS`, hence unchanged by conjugation.
    have hvS : v ∈ T.besselS := mem_partialUnitriangularGroup_of_mem_besselU hv
    have h_inv : simpleRootSum (x * v * x⁻¹) = simpleRootSum v := by
      apply add_right_cancel (b := simpleRootSum x)
      rw [← simpleRootSum_mul (mul_mem (mul_mem hx hvS) (inv_mem hx)) hx, inv_mul_cancel_right,
        simpleRootSum_mul hx hvS, add_comm]
    have h_add : simpleRootSum (x * v * x⁻¹ * u) = simpleRootSum u + simpleRootSum v := by
      rw [simpleRootSum_mul (mem_partialUnitriangularGroup_of_mem_besselU h_conj)
        (mem_partialUnitriangularGroup_of_mem_besselU hu), h_inv, add_comm]
    rw [extendedBesselChar_eq (mul_mem h_conj hu) h_lev, extendedBesselChar_eq hv hvy, h_add,
      mul_add, P.ψ.map_add_eq_mul]
  · have hxy : ¬∃ v ∈ T.besselU, v⁻¹ * (x * y) ∈ unitaryLevel integers g T.splitGram := by
      rintro ⟨v, hv, hvxy⟩
      refine hy ⟨x⁻¹ * (v * u⁻¹) * x, ?_, ?_⟩
      · simpa using (besselS_le_normalizer_besselU (inv_mem hx) _).1 (mul_mem hv (inv_mem hu))
      · simpa [mul_assoc] using mul_mem (inv_mem hux) hvxy
    rw [extendedBesselChar_eq_zero hy, extendedBesselChar_eq_zero hxy, mul_zero]

/-- The function χ_g = `extendedBesselChar g` is invariant under right translation by the principal
congruence subgroup K(g). -/
theorem IntegralPlace.extendedBesselChar_mul_of_mem_unitaryLevel {y k : T.G} {g : Aˣ}
    (hk : k ∈ unitaryLevel integers g T.splitGram) :
      extendedBesselChar g (y * k) = extendedBesselChar g y := by
  classical
  simp only [extendedBesselChar, ← mul_assoc, mul_mem_cancel_right hk]

/-- Left translation by an element `u` of the Bessel unipotent group multiplies χ_g =
`extendedBesselChar g` by ψ(σ(u) / g), where ψ is the character of the place and σ =
`simpleRootSum`. -/
theorem IntegralPlace.extendedBesselChar_besselU_mul {y u : T.G} {g : Aˣ} (hu : u ∈ T.besselU) :
    extendedBesselChar g (u * y) = P.ψ (g⁻¹.val * simpleRootSum u) * extendedBesselChar g y :=
  extendedBesselChar_besselS_mul (mem_partialUnitriangularGroup_of_mem_besselU hu) hu (by simp)

/-- The function χ_g = `extendedBesselChar g`, the Bessel character extended to 𝖴 K(g) and by zero
outside it, is continuous. -/
@[fun_prop]
theorem IntegralPlace.continuous_extendedBesselChar {g : Aˣ} :
    Continuous (extendedBesselChar (T := T) g) := by
  -- `extendedBesselChar g` is fixed by right translation by the open subgroup K(g), so it is
  -- locally constant.
  have h_fix : ∀ᶠ k : T.G in nhds 1, ∀ y : T.G,
    extendedBesselChar g (y * k) = extendedBesselChar g y := by
    filter_upwards [unitaryLevel_open_compact.1.mem_nhds (one_mem _)] with k hk y
    exact extendedBesselChar_mul_of_mem_unitaryLevel hk
  exact (isLocallyConstant_of_eventually_mul h_fix).continuous

/-- The principal congruence subgroup K(g) = `unitaryLevel integers g T.splitGram` of level `g` lies
in the integral unitary group K(1) = `unitaryLevel integers 1 T.splitGram`. -/
theorem IntegralPlace.unitaryLevel_le_unitaryLevel_one {g : Aˣ} :
    unitaryLevel integers g T.splitGram ≤ unitaryLevel integers 1 T.splitGram := by
  rintro k ⟨hk_int, -⟩
  rw [unitaryLevel_one]
  exact hk_int

end Phase

variable [IsHermitianUnit T.splitGram]

/-- The type of all subgroups Z with K(g) ≤ Z ≤ K. Here K(g) = `F.congruenceSubgroup` is the
principal congruence subgroup of the place datum `F` and K is the integral unitary group. -/
abbrev PlaceData.IntermediateGroup (F : PlaceData ι T (m + 1)) : Type :=
  ↥(Set.Icc F.congruenceSubgroup (unitaryLevel integers 1 T.splitGram))

/-- The product fl over the floors l < ϱ of the volumes `F.floorModulus l`. At a large lattice datum
it is the mass of 𝖴 ∩ K(g) in the Bessel unipotent group 𝖴, where K(g) = `F.congruenceSubgroup`. -/
abbrev PlaceData.unipotentMass (F : PlaceData ι T (m + 1)) : ℝ≥0∞ :=
  ∏ l ∈ Finset.range 𝔰.ϱ, F.floorModulus l

/-- The number ϰ(Z) = ∫_G |∫_Z χ_g(y x y⁻¹) dy|² dx for a subgroup `Z` of the unitary group G, both
integrals for the measure `F.groupMeasure`, with χ_g = `PoincareMap.Floors.IntegralPlace.extendedBesselChar
F.levelUnit`. -/
def PlaceData.massIntegral (F : PlaceData ι T (m + 1)) (Z : Subgroup T.G) : ℝ≥0∞ :=
  ∫⁻ x : T.G, ‖∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure‖ₑ ^ 2
    ∂F.groupMeasure

variable {F : PlaceData ι T (m + 1)} {x y : T.G} (Z : F.IntermediateGroup)

/-- Every intermediate group `Z` of the place datum `F` lies in
`unitaryLevel integers 1 T.splitGram`, the group of unitary elements with integral entries. -/
theorem PlaceData.IntermediateGroup.le_unitaryLevel_one (Z : F.IntermediateGroup) :
    Z.val ≤ unitaryLevel integers 1 T.splitGram :=
  Z.prop.2

/-- The cosets K(g) a of K(g) = `F.congruenceSubgroup` in a group `Z` with K(g) ≤ Z ≤ K, for a in
`Z`. -/
def PlaceData.IntermediateGroup.Cosets (Z : F.IntermediateGroup) : Type :=
  Quotient (rightRel (F.congruenceSubgroup.subgroupOf Z))

/-- The group K(g) has finitely many cosets in `Z`. -/
instance : Fintype Z.Cosets :=
  -- The open subgroup K(g) has finite index in the compact integral group, hence in `Z`.
  letI : Fintype (Z ⧸ F.congruenceSubgroup.subgroupOf Z) :=
    fintypeOfIndexNeZero fun h_zero ↦
      unitaryLevel_open_compact.2.relIndex_ne_zero unitaryLevel_open_compact.1
        (relIndex_eq_zero_of_le_right Z.le_unitaryLevel_one h_zero)
  fintypeQuotientRightRel

/-- The number vol(Z) · vol(K(g)) / fl² for a group `Z` with K(g) ≤ Z ≤ K, where
vol = `F.groupMeasure`, K(g) = `F.congruenceSubgroup` and fl = `F.unipotentMass`. -/
def PlaceData.IntermediateGroup.massRatio (Z : F.IntermediateGroup) : ℝ≥0∞ :=
  F.groupMeasure Z * F.groupMeasure F.congruenceSubgroup / F.unipotentMass ^ 2

/-- The finite Bessel vector of `y`: its coordinate at the coset K(g) z in `Z` is χ_g(y z⁻¹), with
χ_g = `extendedBesselChar F.levelUnit`. The definition uses a chosen representative z of each
coset. -/
def PlaceData.IntermediateGroup.besselVector (y : T.G) : EuclideanSpace ℂ Z.Cosets :=
  WithLp.toLp 2 fun c ↦ extendedBesselChar F.levelUnit (y * c.out.val⁻¹)

/-- The product `F.unipotentMass` of the floor volumes of a place datum `F` is positive and
finite. -/
@[simp]
lemma PlaceData.unipotentMass_ne_zero_and_ne_top : F.unipotentMass ≠ 0 ∧ F.unipotentMass ≠ ∞ := by
  simp [unipotentMass, floorModulus, prod_eq_zero_iff, prod_ne_top, mul_eq_top]

/-- Let `Z` be a group with K(g) ≤ Z ≤ K. If the values at `x` and `y` of the finite Bessel vector
of `Z` are not orthogonal, there are `u`, `v` in the Bessel unipotent group such that `u x` lies in
K and `v y` lies in the coset `u x K(g)`. -/
theorem PlaceData.exists_mem_congruenceSubgroup_of_inner_ne_zero (Z : F.IntermediateGroup)
    (h_inner : ⟪Z.besselVector x, Z.besselVector y⟫_ℂ ≠ 0) :
    ∃ u ∈ T.besselU, ∃ v ∈ T.besselU,
      u * x ∈ unitaryLevel integers 1 T.splitGram ∧ (u * x)⁻¹ * (v * y) ∈ F.congruenceSubgroup := by
  -- Some coset `c` contributes a nonzero term to the inner product: neither vector vanishes there.
  obtain ⟨c, -, hc⟩ : ∃ c ∈ (Finset.univ : Finset Z.Cosets),
      ⟪extendedBesselChar F.levelUnit (x * c.out.val⁻¹),
        extendedBesselChar F.levelUnit (y * c.out.val⁻¹)⟫_ℂ ≠ 0 :=
    exists_ne_zero_of_sum_ne_zero h_inner
  obtain ⟨u, hu, hux⟩ : ∃ u ∈ T.besselU, u⁻¹ * (x * c.out.val⁻¹) ∈ F.congruenceSubgroup :=
    exists_besselU_of_extendedBesselChar_ne_zero fun h_zero ↦ hc (by rw [h_zero, inner_zero_left])
  obtain ⟨v, hv, hvy⟩ : ∃ v ∈ T.besselU, v⁻¹ * (y * c.out.val⁻¹) ∈ F.congruenceSubgroup :=
    exists_besselU_of_extendedBesselChar_ne_zero fun h_zero ↦ hc (by rw [h_zero, inner_zero_right])
  -- The representative of `c` is integral, so it normalises K(g).
  have hc_int : c.out.val ∈ unitaryLevel integers 1 T.splitGram := Z.le_unitaryLevel_one c.out.prop
  refine ⟨u⁻¹, inv_mem hu, v⁻¹, inv_mem hv, ?_, ?_⟩
  · simpa [mul_assoc] using mul_mem (unitaryLevel_le_unitaryLevel_one hux) hc_int
  · simpa [mul_assoc] using conj_mem_unitaryLevel (inv_mem hc_int) (mul_mem (inv_mem hux) hvy)

/-- A group `Z` with K(g) ≤ Z ≤ K is open, since it contains the open subgroup K(g). -/
theorem PlaceData.IntermediateGroup.isOpen : Z.val.IsOpen :=
  isOpen_mono Z.prop.1 unitaryLevel_open_compact.1

-- Keeps definitional checks from unfolding the finite sums.
/-- Let K(g) ≤ Z ≤ K, with K(g) = `F.congruenceSubgroup`. For `y` in `Z` there is exactly one coset
`c` of K(g) in `Z` whose chosen representative `c.out` satisfies `y * c.out⁻¹ ∈ K(g)`. -/
noncomputable def PlaceData.IntermediateGroup.congruenceCoset
    (Z : F.IntermediateGroup) (hy : y ∈ Z.val) : Z.Cosets :=
  ⟦⟨y, hy⟩⟧

/-- Specification of the expression from `exists_forall_mul_inv_mem_congruenceSubgroup_iff_eq`. -/
lemma PlaceData.IntermediateGroup.congruenceCoset_spec
    (Z : F.IntermediateGroup) (hy : y ∈ Z.val) :
    let d := Z.congruenceCoset hy
    ∀ c : Z.Cosets, y * c.out.val⁻¹ ∈ F.congruenceSubgroup ↔ c = d := by
  -- `d` is the coset of `y` itself.
  dsimp only
  intro c
  refine Iff.symm ?_
  calc c = ⟦⟨y, hy⟩⟧ ↔ rightRel (F.congruenceSubgroup.subgroupOf Z) c.out ⟨y, hy⟩ :=
         Quotient.eq_mk_iff_out
    _ ↔ ⟨y, hy⟩ * c.out⁻¹ ∈ F.congruenceSubgroup.subgroupOf Z.val := rightRel_apply
    _ ↔ y * c.out.val⁻¹ ∈ F.congruenceSubgroup := mem_subgroupOf

/-- The inverse modulus of a unit `u` is its generalised index `genIndex u` (the inverse of the
factor by which `u` scales Haar measure), written as the square of its square root. -/
theorem IntegralPlace.inv_modulus_eq_sqrt_genIndex_sq (u : Aˣ) :
    (P.modulus u)⁻¹ = (ENNReal.ofReal √(genIndex u.val)) ^ 2 := by
  simp [modulus_eq_inv_genIndex, ← ofReal_pow, genIndex_pos, le_of_lt]

namespace IntegralPlace.IsLargeLatticeData

variable [h : IsLargeLatticeData F]

/-- The compact set `F.boxSet` of a large lattice datum is the integral unitary group. -/
theorem box_eq : F.boxSet = unitaryLevel integers 1 T.splitGram := by
  obtain ⟨-, h_box, -⟩ := h.volume_le_and_boxSet_closePairs_positions_eq
  exact h_box

/-- For a large lattice datum `F` (hypothesis `IsLargeLatticeData F`), a subgroup `S` of the
integral unitary group `unitaryLevel integers 1 T.splitGram` has finite measure `F.groupMeasure S`,
for the convolution measure `F.groupMeasure` on the unitary group. -/
theorem groupMeasure_ne_top {S : Subgroup (U T.splitGram)}
    (hS : S ≤ unitaryLevel integers 1 T.splitGram) :
    F.groupMeasure S ≠ ∞ :=
  (measure_lt_top_mono hS unitaryLevel_open_compact.2.measure_lt_top).ne

/-- For a large lattice datum and K(g) ≤ Z ≤ K, the number `Z.massRatio` = vol(Z) · vol(K(g)) / fl²,
with fl = `F.unipotentMass`, is positive and finite. -/
theorem massRatio_ne_zero_and_ne_top : Z.massRatio ≠ 0 ∧ Z.massRatio ≠ ∞ := by
  -- `Z` and K(g) are open, so of positive Haar measure, and integral, so of finite measure.
  have hZ_pos : F.groupMeasure Z ≠ 0 := Z.isOpen.measure_ne_zero _ ⟨1, one_mem _⟩
  have hK_pos : F.groupMeasure F.congruenceSubgroup ≠ 0 :=
    unitaryLevel_open_compact.1.measure_ne_zero _ ⟨1, one_mem _⟩
  have hZ_fin : F.groupMeasure Z ≠ ∞ := groupMeasure_ne_top Z.le_unitaryLevel_one
  have hK_fin : F.groupMeasure F.congruenceSubgroup ≠ ∞ :=
    groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one
  simp [IntermediateGroup.massRatio, hZ_pos, hK_pos, hZ_fin, hK_fin, div_eq_top, mul_eq_top]

/-- For a large lattice datum `F` (hypothesis `IsLargeLatticeData F`) and a group `Z` with
K(g) ≤ Z ≤ K, the contribution of K(g) = `F.congruenceSubgroup` to the integral `F.massIntegral Z`
is vol(Z)² · vol(K(g)), where vol = `F.groupMeasure`. -/
theorem setLIntegral_congruenceSubgroup_integral_sq :
    ∫⁻ x : T.G in F.congruenceSubgroup,
        ‖∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure‖ₑ ^ 2
          ∂F.groupMeasure =
      F.groupMeasure Z ^ 2 * F.groupMeasure F.congruenceSubgroup := by
  -- For `x` in K(g) the integrand is a constant of modulus `1` on `Z`, as `Z` normalises K(g).
  have h_const (x : T.G) (hx : x ∈ F.congruenceSubgroup) (y : T.G) (hy : y ∈ Z.val) :
      extendedBesselChar F.levelUnit (y * x * y⁻¹) = P.ψ
        (F.levelUnit⁻¹.val * simpleRootSum (1 : T.G)) := by
    have h_conj : y * x * y⁻¹ ∈ F.congruenceSubgroup :=
      conj_mem_unitaryLevel (Z.le_unitaryLevel_one hy) hx
    exact extendedBesselChar_eq (one_mem _) (by simpa using h_conj)
  have h_inner (x : T.G) (hx : x ∈ F.congruenceSubgroup) :
      ‖∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure‖ₑ ^ 2 =
        F.groupMeasure Z ^ 2 := by
    rw [setIntegral_congr_fun Z.isOpen.measurableSet (h_const x hx)]
    simp [Measure.real, ← ofReal_norm, groupMeasure_ne_top Z.le_unitaryLevel_one]
  rw [setLIntegral_congr_fun measurableSet_unitaryLevel h_inner, setLIntegral_const]

/-- For a large lattice datum `F` (hypothesis `IsLargeLatticeData F`) and `Z` with K(g) ≤ Z ≤ K, the
finite Bessel vector W = `Z.besselVector` is a cut Bessel function (`F.IsCut`). That is: W is
bounded and measurable; W(u x) = ψ(σ(u) / g) W(x) for u in the Bessel unipotent group 𝖴, where
σ = `simpleRootSum` and g = `F.levelUnit`; and W vanishes off the translates by 𝖴 of the compact set
`F.boxSet`. -/
theorem isCut_besselVector : F.IsCut Z.besselVector := by
  -- Each coordinate has norm at most `1`.
  have h_bdd (x : T.G) : ‖Z.besselVector x‖ ≤ √(∑ _ : Z.Cosets, 1 ^ 2) := by
    grw [EuclideanSpace.norm_eq, IntermediateGroup.besselVector, norm_extendedBesselChar_le_one]
  have h_meas : StronglyMeasurable Z.besselVector := by fun_prop [IntermediateGroup.besselVector]
  have h_law (u : T.G) (hu : u ∈ T.besselU) (x : T.G) :
      Z.besselVector (u * x) = P.ψ (F.levelUnit⁻¹.val * simpleRootSum u) • Z.besselVector x := by
    ext c
    simp [IntermediateGroup.besselVector, extendedBesselChar_besselU_mul hu, mul_assoc]
  have h_supp {x : T.G} (hx : Z.besselVector x ≠ 0) : ∃ u ∈ T.besselU, u * x ∈ F.boxSet := by
    obtain ⟨u, hu, -, -, hux, -⟩ : ∃ u ∈ T.besselU, ∃ v ∈ T.besselU,
        u * x ∈ unitaryLevel integers 1 T.splitGram ∧ (u * x)⁻¹ * (v * x) ∈ F.congruenceSubgroup :=
      exists_mem_congruenceSubgroup_of_inner_ne_zero Z (inner_self_ne_zero.2 hx)
    exact ⟨u, hu, box_eq.ge hux⟩
  exact { toIsBoundedMeasurable := ⟨h_meas, _,
    h_bdd⟩, map_unipotent_mul := h_law, exists_mul_mem_box := h_supp }

end IntegralPlace.IsLargeLatticeData

end PoincareMap.Floors

end
