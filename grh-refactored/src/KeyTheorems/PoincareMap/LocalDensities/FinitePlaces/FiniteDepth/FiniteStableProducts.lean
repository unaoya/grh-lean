module

public import KeyTheorems.PoincareMap.LocalDensities.FinitePlaces.BesselVector
public import KeyTheorems.PoincareMap.LocalDensities.Places.OneFrame
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorFrameCoordinates
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups

/-!
# Stable products of integral frame vectors

The stable products on a floor form a fractional ideal of the ring of
integers. A triangular lattice basis supplies a generator. When two
Bessel vectors have nonzero pairing, integral translates of the two
points are congruent at the level.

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
  [Fintype ι] [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]

variable {F : PlaceData ι T (m + 1)} {x y : T.G} (Z : F.IntermediateGroup)

namespace IntegralPlace.IsLargeLatticeData

variable [h : IsLargeLatticeData F]

/-- Let `F` be a large lattice datum, `R = integers` the ring of integers of `A` and `P.intUnits`
its set of units. The hypothesis `hB` has two parts: `B` is at least `2`, and the non-units of `R`
have volume at most `B⁻¹`. Then the group `K = unitaryLevel integers 1 T.splitGram` of integral
points of the unitary group has measure at least `2⁻¹ ^ 𝔰.n` for the measure `F.groupMeasure`. -/
theorem inv_two_pow_le_groupMeasure {B : ℝ≥0∞}
    (hB : 2 ≤ B ∧ volume ((P.integers : Set A) \ P.intUnits) ≤ B⁻¹) :
    2⁻¹ ^ 𝔰.n ≤ F.groupMeasure (unitaryLevel integers 1 T.splitGram) := by
  -- The non-units of `R` have volume at most `B⁻¹ ≤ 2⁻¹` and `R` has volume `1`.
  obtain ⟨hB_two, hB_volume⟩ := hB
  have h_units : 2⁻¹ ≤ volume P.intUnits :=
    calc (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := one_sub_inv_two.symm
      _ ≤ volume (P.integers : Set A) - volume (P.integers \ P.intUnits) := by
        rw [SemilocalField.volume_O]
        gcongr
        exact hB_volume.trans (ENNReal.inv_le_inv.2 hB_two)
      _ ≤ volume (P.integers \ (P.integers \ P.intUnits)) := le_measure_sdiff
      _ ≤ volume P.intUnits := measure_mono sdiff_sdiff_le
  -- The integral group is the box, of measure at least `volume P.intUnits ^ 𝔰.n`.
  grw [h_units, ← h.box_eq]
  exact h.le_partialGroupMeasure_boxSet 𝔰.ϱ 0 (zero_add _)

/-- The two integrality conditions for a stable vector and the difference of its two lifts. -/
def stableProductMatrix (F : PlaceData ι T (m + 1)) (x y : T.G) :
    Matrix (𝔰.BesselIndex ⊕ 𝔰.BesselIndex) (𝔰.BesselIndex ⊕ 𝔰.BesselIndex) A :=
  let M (z : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := z
  fromBlocks (M x⁻¹) 0 (F.levelUnit⁻¹.val • (M x⁻¹ - M (x * y)⁻¹))
    (-F.levelUnit⁻¹.val • M (x * y)⁻¹)

/-- Weights for which the relevant dual coordinate is the only one of its weight. -/
def stableProductWeight (a : Fin 𝔰.ϱ) : 𝔰.BesselIndex ⊕ 𝔰.BesselIndex → ℕ :=
  BesselIndex.level ⊕ᵥ fun k ↦ if BesselIndex.level k < a then 0 else 2 * 𝔰.ϱ + 1

theorem stableProductMatrix_hasLeftInv (F : PlaceData ι T (m + 1)) (x y : T.G) :
    HasLeftInv (stableProductMatrix F x y) := by
  let M (z : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := z
  refine ⟨fromBlocks (M x) 0 (M (x * y) - M x) (-F.levelUnit.val • M (x * y)), ?_⟩
  simp [stableProductMatrix, M, fromBlocks_multiply, smul_smul, mul_sub, sub_mul, mul_assoc]

theorem stableProductWeight_unique (a : Fin 𝔰.ϱ) :
    ∀ l : 𝔰.BesselIndex ⊕ 𝔰.BesselIndex,
      stableProductWeight a l = stableProductWeight a (.inl (eStar a)) → l = .inl (eStar a) := by
  simp only [stableProductWeight, BesselIndex.level, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Sum.inl.injEq]
  grind

/-- Read the generator of the stable products from a supplied triangular integral frame. -/
theorem stableProducts_eq_leadingCoordinateUnit (a : Fin 𝔰.ϱ) (x y : T.G)
    (b : GL (𝔰.BesselIndex ⊕ 𝔰.BesselIndex) A)
    (hb : b.val.BlockTriangular (stableProductWeight a))
    (hXb : IsIntMatrix integers (stableProductMatrix F x y * b.val))
    {L : Matrix (𝔰.BesselIndex ⊕ 𝔰.BesselIndex) (𝔰.BesselIndex ⊕ 𝔰.BesselIndex) A}
    (hL : IsIntMatrix integers L) (hLXb : L * (stableProductMatrix F x y * b.val) = 1) :
    let c := leadingCoordinateUnit b (stableProductWeight a) (.inl (eStar a)) hb
      (stableProductWeight_unique a)
    F.stableProducts a x y = {t : A | c⁻¹.val * t ∈ integers} := by
  let M (z : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := z
  let X := stableProductMatrix F x y
  let wt := stableProductWeight a
  have h_close (w d : 𝔰.BesselIndex → A) : X *ᵥ (w ⊕ᵥ d) ∈ intVectors P.integers _ ↔
      (M x⁻¹ *ᵥ w, M (x * y)⁻¹ *ᵥ (w + d)) ∈ F.closePairs := by
    simp [closePairs_eq, X, stableProductMatrix, M, fromBlocks_mulVec, smul_mulVec, sub_mulVec,
      neg_mulVec, mulVec_add, intVectors, mul_sub, sub_add_eq_sub_sub, ← sub_eq_add_neg]
  have h_zero (w d : 𝔰.BesselIndex → A) :
      (∀ l : 𝔰.BesselIndex ⊕ 𝔰.BesselIndex, wt (.inl (eStar a)) < wt l → (w ⊕ᵥ d) l = 0) ↔
        IsOrthogonalBelow a w ∧ CongrBelow a w (w + d) := by
    simp only [wt, stableProductWeight, IsOrthogonalBelow, CongrBelow, BesselIndex.level,
      Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.add_apply]
    grind
  have h_lead := IntegralPlace.leadingCoordinateUnit_spec wt (.inl (eStar a))
    (stableProductWeight_unique a) b hb hXb hL hLXb
  refine Set.ext fun t ↦ Iff.trans ?_ (h_lead t)
  constructor
  · rintro ⟨w, ⟨h_orth, w', h_congr, hw⟩, rfl⟩
    have h_add : w + (w' - w) = w' := add_sub_cancel w w'
    refine ⟨w ⊕ᵥ (w' - w), (h_close w (w' - w)).2 ?_, (h_zero w (w' - w)).2 ⟨h_orth, ?_⟩, rfl⟩
    · rwa [h_add]
    · rwa [h_add]
  · rintro ⟨v, hv_int, hv_zero, rfl⟩
    rw [← Sum.elim_comp_inl_inr v] at hv_int hv_zero
    obtain ⟨h_orth, h_congr⟩ :
        IsOrthogonalBelow a (v ∘ .inl) ∧ CongrBelow a (v ∘ .inl) (v ∘ .inl + v ∘ .inr) :=
      (h_zero (v ∘ .inl) (v ∘ .inr)).1 hv_zero
    exact ⟨v ∘ .inl,
      ⟨h_orth, v ∘ .inl + v ∘ .inr, h_congr, (h_close (v ∘ .inl) (v ∘ .inr)).1 hv_int⟩, rfl⟩

/-- For a large lattice datum, the set 𝔡_a = `F.stableProducts a x y` (the coordinates at the dual
of e_a of the vectors that are stable, `F.IsStable a`, at the points x and x y) is c R for some unit
c of A, where R = `integers`. -/
theorem exists_stableProducts_eq_unit_mul_integers (a : Fin 𝔰.ϱ) (x y : T.G)
    (ops : Option (ValuationPairOps P.integers) := none) :
    ∃ c : Aˣ, F.stableProducts a x y = {t : A | c⁻¹.val * t ∈ integers} := by
  have hX := stableProductMatrix_hasLeftInv F x y
  obtain ⟨b, hb, hXb, L, hL, hLXb⟩ := match ops with
    | some split => split.exists_primitiveMultiplier hX (stableProductWeight a)
    | none => isValuationPair.exists_isPrimitiveMatrix_mul hX (stableProductWeight a)
  exact ⟨leadingCoordinateUnit b (stableProductWeight a) (.inl (eStar a)) hb
    (stableProductWeight_unique a), stableProducts_eq_leadingCoordinateUnit a x y b hb hXb hL hLXb⟩

/-- For a large lattice datum, let x be near at a + 1. Then the set 𝔡_a = `F.stableProducts a x y`,
the coordinates at the dual of e_a of the vectors that are stable at x and x y, lies in the ring of
integers. -/
theorem stableProducts_subset {a : Fin 𝔰.ϱ} (h_near : F.IsNear (a + 1) x) :
    F.stableProducts a x y ⊆ P.integers := by
  -- If `ξ x` is integral, so is `ξ w = (ξ x) (x⁻¹ w)`, which has the same product with `e_a`.
  obtain ⟨ξ, hξ, h_box⟩ : ∃ ξ ∈ T.partialUnitriangularGroup (a + 1), ξ * x ∈ F.boxSet := h_near
  rintro _ ⟨w, ⟨h_orth, w', -, hw⟩, rfl⟩
  rw [closePairs_eq] at hw
  have hw_int : x⁻¹.val.val *ᵥ w ∈ intVectors integers 𝔰.BesselIndex := hw.left
  obtain ⟨hξx_int, -⟩ : ξ * x ∈ unitaryLevel integers 1 T.splitGram := box_eq.le h_box
  have h_int : (ξ.val.val *ᵥ w) (eStar a) ∈ integers := by
    simpa [mul_assoc] using hξx_int.isIntMatrix.mulVec hw_int (eStar a)
  rwa [partialUnitriangularGroup_mulVec_eStar hξ a.val.lt_succ_self h_orth] at h_int

/-- Integrality and the volume bound for a given stable product generator. -/
theorem stableProductGenerator_spec (a : Fin 𝔰.ϱ) {z : T.G} (y : T.G)
    (h_inner : ⟪Z.besselVector x, Z.besselVector z⟫_ℂ ≠ 0)
    {c : Aˣ} (hc : F.stableProducts a x y = {t : A | c⁻¹.val * t ∈ integers}) :
    c.val ∈ integers ∧ c.val ∈ F.stableProducts a x y ∧
      volume (F.stableProducts a x y) ≤ P.modulus c := by
  obtain ⟨u, hu, v, hv, hux, -⟩ : ∃ u ∈ besselU, ∃ v ∈ besselU,
      u * x ∈ unitaryLevel integers 1 T.splitGram ∧ (u * x)⁻¹ * (v * z) ∈ F.congruenceSubgroup :=
    exists_mem_congruenceSubgroup_of_inner_ne_zero Z h_inner
  have h_near : F.IsNear (a + 1) x := ⟨u, mem_partialUnitriangularGroup_of_mem_besselU hu,
    box_eq.ge hux⟩
  have hc_mem : c.val ∈ F.stableProducts a x y := hc.ge (by simp)
  have h_volume : volume (F.stableProducts a x y) = P.modulus c := by
    rw [hc, volume_setOf_mul_mem, modulus_inv, inv_inv]
  exact ⟨stableProducts_subset h_near hc_mem, hc_mem, h_volume.le⟩

/-- For a large lattice datum and a group Z between the congruence subgroup K(g) and the integral
group K, if the finite Bessel vectors `Z.besselVector` at two points x and z are not orthogonal,
then for each a and each y the set 𝔡_a = `F.stableProducts a x y` contains a unit c of A lying in
the ring `integers`, and has volume at most the modulus of c. -/
theorem exists_unit_mem_stableProducts (a : Fin 𝔰.ϱ) {z : T.G} (y : T.G)
    (h_inner : ⟪Z.besselVector x, Z.besselVector z⟫_ℂ ≠ 0)
    (ops : Option (ValuationPairOps P.integers) := none) :
    ∃ c : Aˣ, c.val ∈ integers ∧ c.val ∈ F.stableProducts a x y ∧
      volume (F.stableProducts a x y) ≤ P.modulus c := by
  obtain ⟨c, hc⟩ : ∃ c : Aˣ, F.stableProducts a x y = {t : A | c⁻¹.val * t ∈ integers} :=
    exists_stableProducts_eq_unit_mul_integers a x y ops
  exact ⟨c, stableProductGenerator_spec Z a y h_inner hc⟩

/-- Let `F` be a large lattice datum with level unit `F.levelUnit`. Let `Z` be a group between the
congruence subgroup K(g) and the integral group K. Let `Γ` be a gauge, a notion of size together
with a scale. If the finite Bessel vectors `Z.besselVector x` and `Z.besselVector y` are not
orthogonal, there are u, v in the Bessel unipotent group `besselU` with (a) u x and v y in the box
`F.boxSet` of integral points, and (b) `Γ.HasMatrixSize 2` holding for (v y − u
x) / `F.levelUnit`. -/
theorem exists_mem_boxSet_hasMatrixSize_of_inner_ne_zero {Γ : Gauge F}
    (h_inner : ⟪Z.besselVector x, Z.besselVector y⟫_ℂ ≠ 0) :
    ∃ u ∈ besselU, ∃ v ∈ besselU,
      -- (a)
      u * x ∈ F.boxSet ∧ v * y ∈ F.boxSet ∧
      -- (b)
      Γ.HasMatrixSize 2 (F.levelUnit⁻¹.val • ((v * y).val.val - (u * x).val.val)) := by
  obtain ⟨u, hu, v, hv, hux, h_close⟩ : ∃ u ∈ besselU, ∃ v ∈ besselU,
      u * x ∈ unitaryLevel integers 1 T.splitGram ∧ (u * x)⁻¹ * (v * y) ∈ F.congruenceSubgroup :=
    exists_mem_congruenceSubgroup_of_inner_ne_zero Z h_inner
  -- `(v y - u x) / g = u x · ((u x)⁻¹ v y - 1) / g` is a product of integral matrices.
  have h_int : IsIntMatrix integers (F.levelUnit⁻¹.val • ((v * y).val.val - (u * x).val.val)) := by
    obtain ⟨hux_int, -⟩ := hux
    obtain ⟨-, h_congr⟩ := h_close
    simpa [mul_sub, mul_assoc, Units.smul_def] using hux_int.isIntMatrix.mul h_congr
  have hvy : v * y ∈ unitaryLevel integers 1 T.splitGram := by
    simpa [mul_assoc] using mul_mem hux (unitaryLevel_le_unitaryLevel_one h_close)
  -- The box is the integral group, and an integral column `ω` has size `1`, as `(ω, ω)` is a
  -- close pair.
  have h_size (ω : 𝔰.BesselIndex → A) (hω : ω ∈ intVectors P.integers 𝔰.BesselIndex) :
      ω ∈ Γ.vecsOfSize 1 := by
    have h_pair : (ω, ω) ∈ F.closePairs := closePairs_eq.ge ⟨hω, by simp⟩
    exact (Γ.mem_vecsOfSize_of_mem_closePairs h_pair).1
  exact ⟨u, hu, v, hv, box_eq.ge hux, box_eq.ge hvy,
    fun i j ↦ mem_ofSize_mono (h_size _ (fun k ↦ h_int k j) i)⟩

end IntegralPlace.IsLargeLatticeData

end PoincareMap.Floors

end
