module

public import KeyTheorems.PoincareMap.SiegelWeil.OneVector.StandardQuadrics
public import KeyTheorems.PoincareMap.LocalDensities.Places.QuadricPlancherel
public import KeyTheorems.PoincareMap.LocalDensities.FinitePlaces.FiniteDepth.BesselFiniteDepth -- shake: keep
public import KeyTheorems.PoincareMap.RealPlace.Basic.FrameLattice
public import NumberTheory.NumberFields.Adelic.SemilocalAnalysis.LocalFactors
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorConvolutions
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorMeasures

/-!
# The finite-place lattice datum

An integral hyperbolic basis gives the datum `F = IntegralPlace.latticePlaceData …`.
Its form and measures describe the congruence subgroup of level `F.levelUnit = g`.

## Relation to the literature

Source: new. Part of the proof of the Poincaré map estimate, shown for this proof.
-/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap.Floors
open MatrixAlgebra.Floors

open Matrix MeasureTheory Measure ENNReal Sum Fintype PlaceData FloorGroups Pointwise Place
  SemilocalField Finset

/-! ### The vector `x - (π π̄)⁻¹ t z` in the lattice basis -/

section TailVector

variable {A : Type} {𝔰 : Shape} [CommRing A] [StarRing A]

/-- The vector x − (ππ̄)⁻¹t z of X₀ ⊕ Az, for x in `𝔰.κ → A` and t in A, written in the lattice
basis `besselLatticeBasis 𝔰 π`. -/
def vectorOfLastEntry (π : Aˣ) (t : A) (x : 𝔰.κ → A) : 𝔰.BesselIndex → A :=
  (besselLatticeBasis 𝔰 π)⁻¹.val *ᵥ (0 ⊕ᵥ ((x ⊕ᵥ fun _ : Unit ↦ -(π * star π)⁻¹ * t) ⊕ᵥ 0))

variable {π : Aˣ} {N t : A} {x : 𝔰.κ → A}

/-- Let `π π̄ = N`, let `h` be the form with Gram matrix `J = (latticeMiddleGram 𝔰 N).splitGram`,
and let `e = vectorOfLastEntry π t x`. Then (a) `h(e, e) = x* x - t t̄ / (π π̄)`, and (b)
`h(z, e) = t`. -/
lemma form_vectorOfLastEntry (hN : π * star ↑π = N) :
    let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := (latticeMiddleGram 𝔰 N).splitGram
    let e : 𝔰.BesselIndex → A := vectorOfLastEntry π t x
    -- (a) the value h(e, e)
    star e ⬝ᵥ J *ᵥ e = star x ⬝ᵥ x - (π * star π)⁻¹.val * t * star t ∧
    -- (b) the pairing h(z, e)
    (J *ᵥ e) 𝔰.z = t := by
  intro J e
  -- in the standard basis `e` has coordinates `v`, and the middle block is `middleGram`
  let B : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := besselLatticeBasis 𝔰 π
  let s : A := (π * star π)⁻¹.val * t
  let v : 𝔰.BesselIndex → A := 0 ⊕ᵥ ((x ⊕ᵥ fun _ : Unit ↦ -s) ⊕ᵥ 0)
  have h_coord : B *ᵥ e = v := by simp [B, e, v, s, vectorOfLastEntry, mulVec_mulVec]
  have h_pair : J *ᵥ e = Bᴴ *ᵥ (𝔰.middleGram N).splitGram *ᵥ v := by
    rw [← h_coord, mulVec_mulVec, mulVec_mulVec, gram_besselLatticeBasis π N hN]
  have h_cancel : N * s = t := by
    rw [← hN, ← mul_assoc, ← Units.coe_star, ← Units.val_mul, Units.mul_inv, one_mul]
  constructor
  · calc star e ⬝ᵥ J *ᵥ e
      _ = star v ⬝ᵥ (𝔰.middleGram N).splitGram *ᵥ v := by
        rw [h_pair, ← star_mulVec_dotProduct, h_coord]
      _ = star x ⬝ᵥ x - star s * (N * s) := by
        simp [v, splitGram, middleGram, mulVec, dotProduct, Matrix.one_apply, sub_eq_add_neg]
      _ = star x ⬝ᵥ x - (π * star π)⁻¹.val * t * star t := by
        rw [h_cancel]
        simp [s, mul_comm, mul_left_comm]
  · rw [h_pair, ← h_cancel]
    simp [B, v, besselLatticeBasis, splitGram, middleGram, mulVec, dotProduct, Matrix.one_apply]

/-- The vector `vectorOfLastEntry π t x` depends continuously on the pair `(t, x)`. -/
@[fun_prop]
lemma continuous_vectorOfLastEntry [TopologicalSpace A] [MeasureSpace A] [P : Place A] :
    Continuous fun z : A × (𝔰.κ → A) ↦ vectorOfLastEntry π z.1 z.2 := by
  refine continuous_const.matrix_mulVec (continuous_pi ?_)
  rintro (i | (i | i) | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

end TailVector

/-! ### The lattice datum of integral vectors -/

variable {ι : Type} {𝔰 : Shape} [Fintype ι] [DecidableEq ι] {m : ℕ}
  {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {g : Aˣ} (F : PlaceData ι T m)

/-- The principal congruence subgroup K(g) of the place datum `F`: the integral isometries congruent
to 1 modulo the unit `g = F.levelUnit`. -/
abbrev PlaceData.congruenceSubgroup : Subgroup (U T.splitGram) :=
  unitaryLevel O F.levelUnit T.splitGram

variable (𝔰 g) in
/-- The pairs (ω₁, ω₂) of vectors with ω₁ integral and ω₂ ≡ ω₁ modulo g. -/
abbrev IntegralPlace.congruentPairs : Set ((𝔰.BesselIndex → A) × (𝔰.BesselIndex → A)) :=
  {ω : (𝔰.BesselIndex → A) × (𝔰.BesselIndex → A) |
    ω.1 ∈ intVectors P.integers 𝔰.BesselIndex ∧ g⁻¹.val • (ω.1 - ω.2) ∈ intVectors P.integers
      𝔰.BesselIndex}

/-- For a unit `g` of the finite place `A`, the set `P.congruentPairs 𝔰 g` of the pairs (ω₁, ω₂)
with ω₁ and g⁻¹ (ω₁ - ω₂) integral is open, contains 0 and has compact closure. -/
lemma IntegralPlace.isOpen_congruentPairs_and_isCompact_closure :
    IsOpen (P.congruentPairs 𝔰 g) ∧ 0 ∈ P.congruentPairs 𝔰 g ∧
      IsCompact (closure (P.congruentPairs 𝔰 g)) := by
  obtain ⟨h_open, h_compact, -⟩ := isOpen_isCompact_volume_intVectors (A := A) (ι := 𝔰.BesselIndex)
  refine ⟨.inter (h_open.preimage continuous_fst) (h_open.preimage (by fun_prop)), by simp, ?_⟩
  -- The set lies in the image of the pairs of integral vectors under (ω, δ) ↦ (ω, ω - g δ).
  have h_image : IsCompact ((fun ω : (𝔰.BesselIndex → A) × (𝔰.BesselIndex → A) ↦
      (ω.1, ω.1 - g.val • ω.2)) ''
        (intVectors P.integers 𝔰.BesselIndex ×ˢ intVectors P.integers 𝔰.BesselIndex)) :=
    (h_compact.prod h_compact).image (by fun_prop)
  exact h_image.closure_of_subset fun ω hω ↦ ⟨(ω.1, g⁻¹.val • (ω.1 - ω.2)), hω, by simp [smul_smul]⟩

/-- The dual of the last frame coordinate, obtained by applying the inverse Gram matrix. -/
def PlaceData.lastIsotropicDual (_F : PlaceData ι T m) : 𝔰.BesselIndex → A :=
  star (Pi.single (𝔰.besselFrame 𝔰.top) 1 ᵥ* T.splitGram⁻¹)

/-- The place datum `F` at a finite place is the one given by the lattice of integral vectors. Its
data are integral (`integral_data`). Its box is the group `K` of integral isometries, and its close
pairs are the pairs of integral vectors congruent modulo the level. Its measures are normalised or
bounded below on `K` (`volume_le_and_boxSet_closePairs_positions_eq`). An isotropic vector is dual
to the last frame vector (`lastIsotropicDual`). -/
structure IntegralPlace.IsLatticeData : Prop where
  /-- The Gram matrix is hermitian and invertible over `integers`, the basis `F.basisMatrix` is
  integral, and the unit `F.levelUnit` is integral and fixed by the involution. -/
  integral_data :
      IsUnimodular integers T.splitGram ∧ IsIntMatrix integers F.basisMatrix ∧ F.levelUnit.1 ∈
        integers ∧
        star F.levelUnit.1 = F.levelUnit
  /-- The box `F.boxSet` is the group of integral isometries. Its `F.topFloorMeasure`-measure is at
  least the volume of the units of `integers`, and its `F.measureH`-measure is `1`. The close pairs
  are the pairs of integral vectors congruent modulo `F.levelUnit`. The positions `F.positions` are
  the `y⁻¹ * u * y
  * k`, with `u` in `T.besselU` and `k` in `F.congruenceSubgroup`. -/
  volume_le_and_boxSet_closePairs_positions_eq :
      volume P.intUnits ≤ F.topFloorMeasure F.boxSet ∧
      F.boxSet = unitaryLevel integers 1 T.splitGram ∧
      F.measureH F.boxSet = 1 ∧
      F.closePairs = P.congruentPairs 𝔰 F.levelUnit ∧
      F.positions = {y⁻¹ * u * y | (y : T.G) (u ∈ T.besselU)} * F.congruenceSubgroup
  /-- The dual to the last frame coordinate is isotropic with h(u, z) = 1. -/
  lastIsotropicDual_spec :
    star F.lastIsotropicDual ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1 ∧
      F.lastIsotropicDual (𝔰.besselFrame 𝔰.top) = 0

/-- The inverse of the standard left Haar measure on the group of the place datum. -/
def PlaceData.unimodularMeasure (_F : PlaceData ι T m) : Measure T.G :=
  (haar (G := T.G)).inv

/-- A lattice datum with `m + 1` further hyperbolic pairs is large if its ranks satisfy the bounds
of `zeta_le_and_le_card`, the character of the place is trivial on traces, and the unitary group is
unimodular. -/
class IntegralPlace.IsLargeLatticeData (F : PlaceData ι T (m + 1)) :
  Prop extends P.IsLatticeData F where
  /-- The ideal zeta sum of `P.integers` at `m` has `𝔰.n`-th power at most `1 + 2⁻¹ ^ 𝔰.n`, the
  number `m` is less than `9 * 𝔰.n`, and the orthonormal part of the basis has at least `53 * 𝔰.n`
  vectors. -/
  zeta_le_and_le_card :
      idealZeta P.integers m ^ 𝔰.n ≤ ENNReal.ofReal (1 + 2⁻¹ ^ 𝔰.n) ∧
      m < 9 * 𝔰.n ∧
      53 * 𝔰.n ≤ Fintype.card ι
  /-- The character of the place is trivial on traces. -/
  psi_add_star (x : A) : P.ψ (x + star x) = 1
  /-- The inverse of the standard Haar measure is both Haar and right invariant. -/
  unimodular_spec : F.unimodularMeasure.IsHaarMeasure ∧ F.unimodularMeasure.IsMulRightInvariant

omit [IsHermitianUnit T.splitGram] in
/-- Let `T.G` be the unitary group of the form with middle block `T` over the finite place `A`, and
K = `unitaryLevel integers 1 T.splitGram` its subgroup of isometries over the ring of integers.
Let H = `T.besselH` be the fixer of the basis vectors outside `𝔰.κ`, and 𝖴 = `T.besselU` the group
of block upper unitriangular isometries. There is an s-finite measure on `T.G`, carried by H and
invariant under right translation by H, that gives K mass `1` and, for every `y`, gives the set
𝖴 K y⁻¹ mass at most `1`. -/
noncomputable def IntegralPlace.besselSubgroupMeasure : Measure T.G :=
  let K : Subgroup (U T.splitGram) := unitaryLevel integers 1 T.splitGram
  let H : Subgroup T.G := T.besselH
  have h_closed : IsClosed (H : Set T.G) := isClosed_of_entries_eq_one mem_floorGroup
  have h_open : IsOpen (K : Set T.G)⁻¹ := IsOpen.inv unitaryLevel_open_compact.1
  let K₀ : TopologicalSpace.PositiveCompacts H :=
    ⟨⟨Subtype.val ⁻¹' (K : Set T.G)⁻¹, unitaryLevel_open_compact.2.inv.preimage_val h_closed⟩,
      1, by rw [h_open.preimage_val.interior_eq]; simp⟩
  (haarMeasure K₀).inv.map Subtype.val

omit [IsHermitianUnit T.splitGram] in
/-- Specification of the expression from `exists_right_invariant_measure_besselH`. -/
lemma IntegralPlace.besselSubgroupMeasure_spec :
    let η := IntegralPlace.besselSubgroupMeasure (T := T)
    SFinite η ∧
      η (unitaryLevel integers 1 T.splitGram) = 1 ∧
      (∀ᵐ x : T.G ∂η, x ∈ T.besselH) ∧
      (∀ s ∈ T.besselH, η ∗ₘ dirac s = η) ∧
      ∀ y : T.G, η {h : T.G | ∃ u ∈ T.besselU, u * (h * y) ∈ unitaryLevel integers 1 T.splitGram} ≤
        1 := by
  -- `ν` is the right Haar measure on the closed subgroup `H` with ν (H ∩ K) = 1, and `η` its
  -- image in the whole group
  let K : Subgroup (U T.splitGram) := unitaryLevel integers 1 T.splitGram
  let H : Subgroup T.G := T.besselH
  have h_closed : IsClosed (H : Set T.G) := isClosed_of_entries_eq_one mem_floorGroup
  have h_emb : MeasurableEmbedding (Subtype.val : H → T.G) :=
    .subtype_coe h_closed.measurableSet
  have h_open : IsOpen (K : Set T.G)⁻¹ := IsOpen.inv unitaryLevel_open_compact.1
  let K₀ : TopologicalSpace.PositiveCompacts H :=
    ⟨⟨Subtype.val ⁻¹' (K : Set T.G)⁻¹, unitaryLevel_open_compact.2.inv.preimage_val h_closed⟩,
      1, by rw [h_open.preimage_val.interior_eq]; simp⟩
  let ν : Measure H := (haarMeasure K₀).inv
  let η : Measure T.G := ν.map Subtype.val
  have η_apply (S : Set T.G) : η S = ν (Subtype.val ⁻¹' S) := h_emb.map_apply ν S
  have η_box : η K = 1 :=
    calc η K = haarMeasure K₀ (Subtype.val ⁻¹' (K : Set T.G))⁻¹ := by rw [η_apply, inv_apply]
      _ = 1 := haarMeasure_self
  have η_right (s : T.G) (hs : s ∈ H) : η ∗ₘ dirac s = η := by
    have h_pres : MeasurePreserving (· * s) η η :=
      (h_emb.measurable.measurePreserving ν).of_semiconj (measurePreserving_mul_right ν ⟨s, hs⟩)
        (fun _ ↦ rfl) (by fun_prop)
    rw [mconv_dirac, h_pres.map_eq]
  -- the `h` in H with `h y ∈ besselU · K` lie in one right coset of H ∩ K
  have η_le (y : T.G) : η {h : T.G | ∃ u ∈ T.besselU, u * (h * y) ∈ K} ≤ 1 := by
    rw [← η_box, η_apply, η_apply]
    exact measure_le_of_div_mem fun h ⟨u, hu, huh⟩ ↦ ⟨h, fun k ⟨w, hw, hwk⟩ ↦
      div_mem_unitaryLevel_of_besselU_mul h.prop k.prop hu hw huh hwk⟩
  change SFinite η ∧
      η (unitaryLevel integers 1 T.splitGram) = 1 ∧
      (∀ᵐ x : T.G ∂η, x ∈ T.besselH) ∧
      (∀ s ∈ T.besselH, η ∗ₘ dirac s = η) ∧
      ∀ y : T.G, η {h : T.G | ∃ u ∈ T.besselU, u * (h * y) ∈ unitaryLevel integers 1 T.splitGram} ≤
        1
  exact ⟨inferInstance, η_box, h_emb.ae_map_iff.mpr (by simp), η_right, η_le⟩

/-- The change of coordinates in the middle lattice from a norm-minus-one element. -/
noncomputable def IntegralPlace.latticeHyperbolicMatrix (N c : A)
    (hm : 𝔰.k = Fintype.card ι + 2 * m + 1) :
    Matrix 𝔰.MiddleIndex (Fin 2 ⊕ SplitIndex m ι) A :=
  let f : SplitIndex m ι ≃ {i : 𝔰.κ // 𝔰.k₀ ≠ i} := equivOfCardEq (by simp +arith [hm])
  let C : Matrix (SplitIndex m ι) (SplitIndex m ι) A :=
    fromBlocks 1 (fromCols 0 (P.element • 1)) (fromRows 0 (c • 1))
      (fromBlocks 1 0 0 ((-star P.element * c) • 1))
  inclMatrix A (![inl 𝔰.k₀, inr ()] ⊕ᵥ fun i ↦ inl (f i)) *
    fromBlocks !![-1, -N * P.element; 0, 1] 0 0 C

/-- The middle change has the Gram matrix of the prescribed hyperbolic basis. -/
lemma IntegralPlace.latticeHyperbolicMatrix_gram {N c : A} (hN_star : star N = N)
    (hc_norm : star c * c = -1) (hm : 𝔰.k = Fintype.card ι + 2 * m + 1) :
    let E := IntegralPlace.latticeHyperbolicMatrix (P := P) N c hm
    Eᴴ * latticeMiddleGram 𝔰 N * E = planeSumGram (hyperbolicGram (Fin m) 1) := by
  let f : SplitIndex m ι ≃ {i : 𝔰.κ // 𝔰.k₀ ≠ i} := equivOfCardEq (by simp +arith [hm])
  let C : Matrix (SplitIndex m ι) (SplitIndex m ι) A :=
    fromBlocks 1 (fromCols 0 (P.element • 1)) (fromRows 0 (c • 1))
      (fromBlocks 1 0 0 ((-star P.element * c) • 1))
  let E : Matrix 𝔰.MiddleIndex (Fin 2 ⊕ SplitIndex m ι) A :=
    inclMatrix A (![inl 𝔰.k₀, inr ()] ⊕ᵥ fun i ↦ inl (f i)) *
      fromBlocks !![-1, -N * P.element; 0, 1] 0 0 C
  change Eᴴ * latticeMiddleGram 𝔰 N * E = planeSumGram (hyperbolicGram (Fin m) 1)
  have h_ne (i : SplitIndex m ι) : (f i : 𝔰.κ) ≠ 𝔰.k₀ := (f i).prop.symm
  have h_trace : P.element + star P.element = 1 := P.element_add_star
  rw [gram_mul, gram_inclMatrix]
  -- each entry reduces to `hc_norm`, `h_trace` or `hN_star`
  simp [← Matrix.ext_iff, Matrix.mul_apply, C, latticeMiddleGram, diagonal, h_ne,
    Subtype.val_inj, fromBlocks_conjTranspose, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, mul_assoc, mul_add, mul_sum,
    sum_add_distrib, Matrix.one_apply]
  grind

/-- The middle basis, constructed from the supplied element of norm `-1`. -/
noncomputable def IntegralPlace.latticeHyperbolicBasis {N c : A} (hN : N ∈ P.integers)
    (hN_star : star N = N) (hc_norm : star c * c = -1) (hm : 𝔰.k = Fintype.card ι + 2 * m + 1) :
    HyperbolicBasis ι (latticeMiddleGram 𝔰 N) m :=
  { basisMatrix := IntegralPlace.latticeHyperbolicMatrix (P := P) N c hm
    gram_eq := IntegralPlace.latticeHyperbolicMatrix_gram hN_star hc_norm hm
    card_eq := by lia
    modulus_det := by
      obtain ⟨V, hV, hV_eq⟩ := (isUnimodular_latticeMiddleGram 𝔰 ⟨hN, hN_star⟩).2
      rw [← hV_eq, modulus_det_eq_one hV] }

lemma IntegralPlace.latticeHyperbolicBasis_spec {N c : A} (hN : N ∈ P.integers)
    (hN_star : star N = N) (hc : c ∈ P.integers) (hc_norm : star c * c = -1)
    (hm : 𝔰.k = Fintype.card ι + 2 * m + 1) :
    let B := IntegralPlace.latticeHyperbolicBasis hN hN_star hc_norm hm
    IsIntMatrix P.integers B.basisMatrix ∧ B.basisMatrix (inr ()) = Pi.single (inl 1) 1 := by
  let f : SplitIndex m ι ≃ {i : 𝔰.κ // 𝔰.k₀ ≠ i} := equivOfCardEq (by simp +arith [hm])
  let C : Matrix (SplitIndex m ι) (SplitIndex m ι) A :=
    fromBlocks 1 (fromCols 0 (P.element • 1)) (fromRows 0 (c • 1))
      (fromBlocks 1 0 0 ((-star P.element * c) • 1))
  let E : Matrix 𝔰.MiddleIndex (Fin 2 ⊕ SplitIndex m ι) A :=
    inclMatrix A (![inl 𝔰.k₀, inr ()] ⊕ᵥ fun i ↦ inl (f i)) *
      fromBlocks !![-1, -N * P.element; 0, 1] 0 0 C
  have E_int : IsIntMatrix P.integers E :=
    .mul (by simp [IsIntMatrix, Matrix.one_apply, ite_mem]) (by
      simp [C, hc, hN, IsIntMatrix, data_normalised, mul_mem, Matrix.one_apply, ite_mem,
        IsStarStable.star_mem])
  change IsIntMatrix P.integers E ∧ E (inr ()) = Pi.single (inl 1) 1
  refine ⟨E_int, ?_⟩
  simp [E, funext_iff, Matrix.mul_apply, Matrix.one_apply]

omit [IsHermitianUnit T.splitGram] in
/-- If a hyperbolic basis of the middle block is integral, so is the basis of each floor. -/
lemma IntegralPlace.isIntMatrix_floorBasis {B : HyperbolicBasis ι T m}
    (hB : IsIntMatrix P.integers B.basisMatrix) (b : Fin 𝔰.n) :
      IsIntMatrix P.integers (B.floorBasis b) := by
  refine .mul (.mul ?_ ?_) ?_
  · simp [IsIntMatrix, Matrix.one_apply, ite_mem]
  · simp [IsIntMatrix, hB _, diagonal, ite_mem]
  · simp [IsIntMatrix, Matrix.one_apply, ite_mem]

omit [IsHermitianUnit T.splitGram] in
/-- A combination of the columns of `B.floorBasis b`, the basis of the space of the floor `b`,
vanishes at every basis index whose floor (`floorOf`) is below `b`. -/
lemma HyperbolicBasis.floorBasis_mulVec_eq_zero (B : HyperbolicBasis ι T m) {b : Fin 𝔰.n}
    (v : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A) {i : 𝔰.BesselIndex}
    (hi : floorOf i < b) : (B.floorBasis b *ᵥ v) i = 0 := by
  have hb : (b : ℕ) < 𝔰.ϱ + 1 := b.is_lt
  -- the columns of `floorBasis b` involve only basis indices of floor at least `b`
  simp only [floorBasis, ← mulVec_mulVec]
  refine sum_eq_zero fun j _ ↦ mul_eq_zero_of_left (one_apply_ne ?_) _
  rintro rfl
  rcases j with (j | j) | ⟨j, hj⟩ | ⟨j, hj⟩
  · -- an index of X₀ has floor `ϱ + 1`
    exact absurd (hi.trans hb) (lt_irrefl (𝔰.ϱ + 1))
  · -- the index of z has floor `ϱ`
    exact absurd hb (Nat.not_lt.2 hi)
  · exact absurd hi (Nat.not_lt.2 hj)
  · exact absurd hi (Nat.not_lt.2 hj)

omit [DecidableEq ι] in
/-- An integral form `J` takes values in `P.integers` on integral vectors. -/
lemma IntegralPlace.star_dotProduct_mulVec_mem_integers {J : Matrix ι ι A}
    (hJ : IsIntMatrix P.integers J) {v w : ι → A} (hv : v ∈ intVectors P.integers ι)
    (hw : w ∈ intVectors P.integers ι) : star v ⬝ᵥ J *ᵥ w ∈ P.integers :=
  sum_mem fun i _ ↦ mul_mem (isAdelic.toIsStarStable.star_mem (hv i)) (hJ.mulVec hw i)

omit [DecidableEq ι] in
/-- For an integral form `J` and integral vectors `v` and `w`, the matrix of the rank one map
`y ↦ h(w, y) v` is integral, where `h` is the form of `J`. -/
lemma IntegralPlace.isIntMatrix_vecMulVec_star_vecMul {J : Matrix ι ι A}
    (hJ : IsIntMatrix P.integers J) {v w : ι → A} (hv : v ∈ intVectors P.integers ι)
    (hw : w ∈ intVectors P.integers ι) : IsIntMatrix P.integers (vecMulVec v (star w ᵥ* J)) :=
  fun i j ↦ mul_mem (hv i)
    (sum_mem fun k _ ↦ mul_mem (isAdelic.toIsStarStable.star_mem (hw k)) (hJ k j))

omit [DecidableEq ι] in
/-- The flat chart `flatChart J β` of the quadric `h(v, v) = δ⁻¹ β` in a hyperbolic plane plus an
integral form `J`, with integral parameter `β`, maps `((t, w), a)` to an integral vector if `t` is a
unit of `P.integers` and `w` and `a` are integral. -/
lemma IntegralPlace.flatChart_mem_intVectors {J : Matrix ι ι A} (hJ : IsIntMatrix P.integers J)
    {β a : skewAdjoint A} (hβ : (β : A) ∈ P.integers) (ha : (a : A) ∈ P.integers)
    {t : Aˣ} (ht : t.val ∈ P.integers) (ht_inv : t⁻¹.val ∈ P.integers)
    {w : ι → A} (hw : w ∈ intVectors P.integers ι) :
    flatChart J β ((t, w), a) ∈ intVectors P.integers (Fin 2 ⊕ ι) := by
  obtain ⟨h_element, -, h_skew_inv, -⟩ := data_normalised (A := A)
  have h_norm : P.skewUnit⁻¹.val * β - star w ⬝ᵥ J *ᵥ w ∈ P.integers :=
    sub_mem (mul_mem h_skew_inv hβ) (star_dotProduct_mulVec_mem_integers hJ hw hw)
  have h_inv : Ring.inverse (star t.val) ∈ P.integers := by
    simpa using isAdelic.toIsStarStable.star_mem ht_inv
  have h_first : Ring.inverse (star t.val) * P.element *
      (P.skewUnit⁻¹.val * β - star w ⬝ᵥ J *ᵥ w) + t * a ∈ P.integers :=
    add_mem (mul_mem (mul_mem h_inv h_element) h_norm) (mul_mem ht ha)
  rintro (i | i)
  · fin_cases i
    · exact h_first
    · exact ht
  · exact hw i


/-- Let `T.splitGram` be unimodular over `P.integers`. Let `u` be an integral vector with
`star u ᵥ* T.splitGram` equal to the dual of the last frame vector z, and with z-coordinate `0`. Let
`e` be integral with z-coordinate `r`, a unit of `P.integers`. Then the scaled Eichler map along `u`
attached to `e` lies in `unitaryLevel P.integers 1 T.splitGram`, the group of integral
isometries. -/
lemma IntegralPlace.topEichler_mem_unitaryLevel_one (hT : IsUnimodular P.integers T.splitGram)
    {u : 𝔰.BesselIndex → A} (hu : u ∈ intVectors P.integers 𝔰.BesselIndex)
    (hu_dual : star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1)
    (hu_last : u (𝔰.besselFrame 𝔰.top) = 0) {e : 𝔰.BesselIndex → A}
    (he : e ∈ intVectors P.integers 𝔰.BesselIndex) {r : Aˣ} (hr_inv : r⁻¹.val ∈ P.integers)
    (he_last : e 𝔰.z = r) :
    topEichler hu_dual hu_last e ∈ unitaryLevel P.integers 1 T.splitGram := by
  -- The map is `1 + r⁻¹ (r u h(v, ·) - (v + s u) h(u, ·))` with `r⁻¹`, `v` and `s` integral.
  let z : 𝔰.BesselIndex → A := Pi.single (𝔰.besselFrame 𝔰.top) 1
  let s : A := star (e - z) ⬝ᵥ T.splitGram *ᵥ e -
    P.element * (star e ⬝ᵥ T.splitGram *ᵥ e - star z ⬝ᵥ T.splitGram *ᵥ z)
  have hJ : IsIntMatrix P.integers T.splitGram := hT.isIntMatrix
  have hz : z ∈ intVectors P.integers 𝔰.BesselIndex := single_mem_intVectors _
  have hv : e - z ∈ intVectors P.integers 𝔰.BesselIndex := sub_mem he hz
  have hs : s ∈ P.integers :=
    sub_mem (star_dotProduct_mulVec_mem_integers hJ hv he) (mul_mem data_normalised.1
      (sub_mem (star_dotProduct_mulVec_mem_integers hJ he he)
        (star_dotProduct_mulVec_mem_integers hJ hz hz)))
  have hru : e 𝔰.z • u ∈ intVectors P.integers 𝔰.BesselIndex := fun i ↦ mul_mem (he 𝔰.z) (hu i)
  have hvs : e - z + s • u ∈ intVectors P.integers 𝔰.BesselIndex :=
    fun i ↦ add_mem (hv i) (mul_mem hs (hu i))
  have h_inv : Ring.inverse (e 𝔰.z) ∈ P.integers := by rwa [he_last, Ring.inverse_unit]
  have h_int : IsIntMatrix P.integers (Ring.inverse (e 𝔰.z) •
      (vecMulVec (e 𝔰.z • u) (star (e - z) ᵥ* T.splitGram) -
        vecMulVec (e - z + s • u) (star u ᵥ* T.splitGram))) :=
    .smul h_inv (.sub (isIntMatrix_vecMulVec_star_vecMul hJ hru hv)
      (isIntMatrix_vecMulVec_star_vecMul hJ hvs hu))
  refine hT.mem_unitaryLevel (one_mem _) ?_
  rw [inv_one, one_smul, coe_topEichler, topEichlerMatrix, add_sub_cancel_left]
  have h_last : e (𝔰.besselFrame 𝔰.top) = e 𝔰.z := by simp
  rw [h_last]
  exact h_int

/-- Let the form be unimodular, let `u` be an integral isotropic vector dual to the last frame
vector z, and let `B` be an integral hyperbolic basis in which the z-coordinate is the coefficient
at the second vector of the first pair. Then there is a measure `θ` on the group of the top floor
(`T.floorGroup 𝔰.ϱ`) that `orbitPoint`, the map `σ ↦ σ⁻¹ z`, carries to the measure
`B.floorQuadricMeasure` of the top quadric, and that gives the group of integral isometries mass at
least the volume of `P.intUnits`, the set of units of the ring of integers. -/
noncomputable def IntegralPlace.topFloorMeasure {u : 𝔰.BesselIndex → A}
    (hu_dual : star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1)
    (hu_last : u (𝔰.besselFrame 𝔰.top) = 0) (B : HyperbolicBasis ι T m) : Measure T.G :=
  let J : Matrix (FloorPairs 𝔰.top m ⊕ ι ⊕ FloorPairs 𝔰.top m)
      (FloorPairs 𝔰.top m ⊕ ι ⊕ FloorPairs 𝔰.top m) A := hyperbolicGram (FloorPairs 𝔰.top m) 1
  let β : skewAdjoint A :=
    P.skewUnitMul (T.splitGram (𝔰.besselFrame 𝔰.top) (𝔰.besselFrame 𝔰.top))
  let φ (p : (A × (FloorPairs 𝔰.top m ⊕ ι ⊕ FloorPairs 𝔰.top m → A)) × skewAdjoint A) :
      𝔰.BesselIndex → A := B.floorBasis 𝔰.top *ᵥ flatChart J β p
  let Φ (p : (A × (FloorPairs 𝔰.top m ⊕ ι ⊕ FloorPairs 𝔰.top m → A)) × skewAdjoint A) : T.G :=
    topEichler hu_dual hu_last (φ p)
  (volume.prod P.skewMeasure).map Φ

/-- Specification of the expression from `exists_measure_floorGroup_top`. -/
lemma IntegralPlace.topFloorMeasure_spec (hT : IsUnimodular P.integers T.splitGram)
    {u : 𝔰.BesselIndex → A} (hu : u ∈ intVectors P.integers 𝔰.BesselIndex)
    (hu_dual : star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1)
    (hu_last : u (𝔰.besselFrame 𝔰.top) = 0) {B : HyperbolicBasis ι T m}
    (hB : IsIntMatrix P.integers B.basisMatrix)
    (hB_last : B.basisMatrix (inr ()) = Pi.single (inl 1) 1) :
    let θ := IntegralPlace.topFloorMeasure (P := P) hu_dual hu_last B
    SFinite θ ∧
      (∀ᵐ x : T.G ∂θ, x ∈ T.floorGroup 𝔰.ϱ) ∧
      θ.map (orbitPoint 𝔰.top) = B.floorQuadricMeasure 𝔰.top ∧
      volume P.intUnits ≤ θ (unitaryLevel P.integers 1 T.splitGram) := by
  -- `θ` is the image of the chart measure under the Eichler maps `Φ p` attached to the points
  -- `φ p` of the quadric through z
  let J : Matrix (FloorPairs 𝔰.top m ⊕ ι ⊕ FloorPairs 𝔰.top m)
      (FloorPairs 𝔰.top m ⊕ ι ⊕ FloorPairs 𝔰.top m) A := hyperbolicGram (FloorPairs 𝔰.top m) 1
  let β : skewAdjoint A :=
    P.skewUnitMul (T.splitGram (𝔰.besselFrame 𝔰.top) (𝔰.besselFrame 𝔰.top))
  let φ (p : (A × (FloorPairs 𝔰.top m ⊕ ι ⊕ FloorPairs 𝔰.top m → A)) × skewAdjoint A) :
      𝔰.BesselIndex → A := B.floorBasis 𝔰.top *ᵥ flatChart J β p
  let Φ (p : (A × (FloorPairs 𝔰.top m ⊕ ι ⊕ FloorPairs 𝔰.top m → A)) × skewAdjoint A) : T.G :=
    topEichler hu_dual hu_last (φ p)
  have φ_last (t : A) (w) (a : skewAdjoint A) : φ ((t, w), a) 𝔰.z = t := by
    simp [φ, Matrix.mul_apply, mulVec, dotProduct, HyperbolicBasis.floorBasis,
      flatChart, Matrix.one_apply, hB_last]
  have Φ_meas : Measurable Φ := (measurable_topEichler hu_dual hu_last).comp (by fun_prop)
  have Φ_orbit (t : A) (w) (a : skewAdjoint A) (ht : IsUnit t) :
      orbitPoint 𝔰.top (Φ ((t, w), a)) = φ ((t, w), a) := by
    have hJ : Jᴴ = J := by
      simp [J, fromBlocks_conjTranspose, conjTranspose_fromRows_eq_fromCols_conjTranspose,
        conjTranspose_fromCols_eq_fromRows_conjTranspose]
    refine orbitPoint_topEichler hu_dual hu_last ?_ (by simpa [φ_last])
    rw [star_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec, B.gram_floorBasis,
      form_flatChart hJ ht]
    simp [β]
  -- integral parameters whose first coordinate is a unit of `integers` give integral isometries
  have Φ_box : (intUnits ×ˢ SetLike.coe (intVectors P.integers _)) ×ˢ
      {a : skewAdjoint A | a.val ∈ P.integers} ⊆ Φ ⁻¹' unitaryLevel P.integers 1 T.splitGram := by
    rintro ⟨⟨_, w⟩, a⟩ ⟨⟨⟨ht, t, ht_inv, rfl⟩, hw⟩, ha⟩
    have hJ : IsIntMatrix P.integers J := by simp [J, IsIntMatrix, Matrix.one_apply, ite_mem]
    obtain ⟨-, h_skew, -⟩ := data_normalised (A := A)
    have hβ : (β : A) ∈ P.integers := mul_mem h_skew (hT.isIntMatrix _ _)
    have φ_int : φ ((t, w), a) ∈ intVectors P.integers 𝔰.BesselIndex :=
      (isIntMatrix_floorBasis hB _).mulVec (flatChart_mem_intVectors hJ hβ ha ht ht_inv hw)
    exact topEichler_mem_unitaryLevel_one hT hu hu_dual hu_last φ_int ht_inv (φ_last t w a)
  dsimp only [IntegralPlace.topFloorMeasure]
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · refine (ae_map_iff Φ_meas.aemeasurable measurableSet_floorGroup).2 (.of_forall fun p ↦ ?_)
    exact topEichler_mem_floorGroup hu_dual hu_last fun i hi ↦ B.floorBasis_mulVec_eq_zero _ hi
  · have h_chart : B.floorQuadricMeasure 𝔰.top = (volume.prod P.skewMeasure).map φ :=
      Measure.map_map (by fun_prop) (by fun_prop)
    rw [Measure.map_map (by fun_prop) Φ_meas, h_chart]
    -- the first coordinate is almost always a unit
    refine map_congr ?_
    filter_upwards [quasiMeasurePreserving_fst.ae (quasiMeasurePreserving_fst.ae ae_isUnit)]
      with ⟨⟨t, w⟩, a⟩ ht using Φ_orbit t w a ht
  · grw [← le_map_apply Φ_meas.aemeasurable, ← Φ_box]
    simp [volume_eq_prod, isOpen_isCompact_volume_intVectors, data_normalised]


/-- The negative of the distinguished middle basis vector, dual to the last frame coordinate. -/
def latticeLastIsotropicDual (𝔰 : Shape) (A : Type*) [Ring A] : 𝔰.BesselIndex → A :=
  Pi.single (𝔰.indexX₀ 𝔰.k₀) (-1)

/-- The last-coordinate dual has integral entries. -/
lemma latticeLastIsotropicDual_mem_intVectors :
    latticeLastIsotropicDual 𝔰 A ∈ intVectors P.integers 𝔰.BesselIndex := fun i ↦ by
  simp [latticeLastIsotropicDual, Pi.single_apply, ite_mem]

omit P in
/-- The vector pairs to one with the last frame vector and to zero with the other basis vectors. -/
lemma latticeLastIsotropicDual_spec {N : A} :
    star (latticeLastIsotropicDual 𝔰 A) ᵥ* (latticeMiddleGram 𝔰 N).splitGram =
      Pi.single (𝔰.besselFrame 𝔰.top) 1 ∧
    latticeLastIsotropicDual 𝔰 A (𝔰.besselFrame 𝔰.top) = 0 := by
  constructor
  · simp [latticeLastIsotropicDual, splitGram, latticeMiddleGram, diagonal, funext_iff]
  · simp [latticeLastIsotropicDual]

/-- The integral place datum for a supplied hyperbolic basis and level. -/
noncomputable def IntegralPlace.latticePlaceData {N : A}
    [IsHermitianUnit (latticeMiddleGram 𝔰 N).splitGram] (hN : N ∈ integers ∧ star N = N)
    (hg : g.val ∈ integers ∧ star g.val = g)
    (B : HyperbolicBasis ι (latticeMiddleGram 𝔰 N) m)
    (hB : IsIntMatrix P.integers B.basisMatrix)
    (hB_last : B.basisMatrix (inr ()) = Pi.single (inl 1) 1) :
    PlaceData ι (latticeMiddleGram 𝔰 N) m :=
  let T : 𝔰.Form A := latticeMiddleGram 𝔰 N
  let K : Subgroup T.G := unitaryLevel integers 1 T.splitGram
  let h_unimod : IsUnimodular integers T.splitGram :=
    (isUnimodular_latticeMiddleGram 𝔰 hN).splitGram
  let hx := latticeLastIsotropicDual_mem_intVectors (P := P) (𝔰 := 𝔰)
  let h_dual := latticeLastIsotropicDual_spec (𝔰 := 𝔰) (N := N)
  let θ := topFloorMeasure (P := P) h_dual.1 h_dual.2 B
  let η := besselSubgroupMeasure (T := T)
  let specθ := topFloorMeasure_spec h_unimod hx h_dual.1 h_dual.2 hB hB_last
  let specη := besselSubgroupMeasure_spec (T := T)
  let θ_mem := specθ.2.1
  let θ_map := specθ.2.2.1
  let hη : η ≠ 0 := fun h ↦ by
    have h_box : η K = 1 := specη.2.1
    simp [h] at h_box
  let η_spec := specη.2.2
  { B with
      topFloorMeasure := θ
      measureH := η
      levelUnit := g
      closePairs := P.congruentPairs 𝔰 g
      boxSet := K
      positions := {y⁻¹ * u * y | (y : T.G) (u ∈ T.besselU)} * unitaryLevel integers g T.splitGram
      sFinite_topFloorMeasure := specθ.1
      sFinite_measureH := specη.1
      neZero_measureH := ⟨hη⟩
      topFloorMeasure_mem_and_map_eq := ⟨θ_mem, θ_map⟩
      measureH_mem_and_invariant_and_le_one := η_spec
      star_levelUnit := hg.2
      isOpen_closePairs_and_zero_mem_and_isCompact_closure :=
        isOpen_congruentPairs_and_isCompact_closure
      isCompact_boxSet_and_measurableSet_positions :=
                                            ⟨unitaryLevel_open_compact.2,
                                              unitaryLevel_open_compact.1.mul_left.measurableSet⟩ }

/-- The datum formed from the supplied basis has the requested lattice and level. -/
theorem IntegralPlace.latticePlaceData_spec {N : A}
    [IsHermitianUnit (latticeMiddleGram 𝔰 N).splitGram] (hN : N ∈ integers ∧ star N = N)
    (hg : g.val ∈ integers ∧ star g.val = g)
    (B : HyperbolicBasis ι (latticeMiddleGram 𝔰 N) m)
    (hB : IsIntMatrix P.integers B.basisMatrix)
    (hB_last : B.basisMatrix (inr ()) = Pi.single (inl 1) 1) :
    let F := IntegralPlace.latticePlaceData hN hg B hB hB_last
    P.IsLatticeData F ∧ F.levelUnit = g := by
  let T : 𝔰.Form A := latticeMiddleGram 𝔰 N
  have h_unimod : IsUnimodular integers T.splitGram :=
    (isUnimodular_latticeMiddleGram 𝔰 hN).splitGram
  let x := latticeLastIsotropicDual 𝔰 A
  let hx := latticeLastIsotropicDual_mem_intVectors (P := P) (𝔰 := 𝔰)
  let h_dual := latticeLastIsotropicDual_spec (𝔰 := 𝔰) (N := N)
  have hx_dual : star x ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1 := h_dual.1
  let F := IntegralPlace.latticePlaceData hN hg B hB hB_last
  have specθ := topFloorMeasure_spec h_unimod hx h_dual.1 h_dual.2 hB hB_last
  set θ := topFloorMeasure (P := P) h_dual.1 h_dual.2 B
  obtain ⟨_, -, -, θ_box⟩ := specθ
  have spec := besselSubgroupMeasure_spec (T := T)
  set η := besselSubgroupMeasure (T := T)
  obtain ⟨_, η_box, -⟩ := spec
  have hx_eq : x = F.lastIsotropicDual := by
    have h_det : IsUnit T.splitGram.det := h_unimod.isUnit_det_and_isIntMatrix_inv.1
    have h_inverse : star x = Pi.single (𝔰.besselFrame 𝔰.top) 1 ᵥ* T.splitGram⁻¹ := by
      calc star x = (star x ᵥ* T.splitGram) ᵥ* T.splitGram⁻¹ := by
             rw [vecMul_vecMul, mul_nonsing_inv _ h_det, vecMul_one]
        _ = _ := by rw [hx_dual]
    simpa only [star_star, lastIsotropicDual] using congrArg star h_inverse
  change P.IsLatticeData F ∧ F.levelUnit = g
  refine ⟨⟨⟨h_unimod, hB, hg⟩, ⟨θ_box, rfl, η_box, rfl, rfl⟩, ?_⟩, rfl⟩
  change star F.lastIsotropicDual ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1 ∧
    F.lastIsotropicDual (𝔰.besselFrame 𝔰.top) = 0
  rw [← hx_eq]
  exact h_dual

end PoincareMap.Floors

end
