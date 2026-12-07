module

public import KeyTheorems.PoincareMap.LocalDensities.Places.NearFloorMass
public import KeyTheorems.PoincareMap.LocalDensities.Places.TwoGauges -- shake: keep
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorFrameCoordinates
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroupConjugation
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorHeisenbergMeasures
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorMeasures

/-!
# A gauge for local floor estimates

The gauge gives the filtration by size, the loss constant, and the
measure bounds used at either kind of place. The coordinate estimates
relate near points to balanced vectors and bound the size of the orbit
coordinates.

## Relation to the literature

Source: new. Part of the proof of the Poincaré map estimate, shown for this proof.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap.Floors
open MatrixAlgebra.Floors

section LevelGauge

open Matrix MeasureTheory Measure BesselIndex ENNReal Fintype FloorGroups Place TraceOne Function
  Filter

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {𝔰 : Shape} {T : 𝔰.Form A} {m : ℕ}
  [IsHermitianUnit T.splitGram] (F : PlaceData ι T m)

/-- The data through which a gauge is used at either kind of place, for the data F: sizes of numbers
for one scale element, together with a number Λ = `loss` whose powers bound moduli and volumes, also
those of the products with close pairs. It is not the length itself: lengths at a point are bounded
by `PoincareMap.Floors.Size.LengthLeAt`, and at a real place the length is `lengthAt`. The last two fields
are the facts that are proved separately at a real place and at the finite places.
The constructor takes the close-pair multiplier as data. -/
structure Gauge extends Size T where
  /-- The constant Λ of the scale: losses are its powers. -/
  loss : ℝ≥0∞
  /-- The set of numbers of size j is compact. -/
  isCompact_ofSize (j : ℕ) : IsCompact (ofSize j)
  /-- Λ is at least 2. -/
  two_le_loss : 2 ≤ loss
  /-- Λ is finite. -/
  loss_ne_top : loss ≠ ∞
  /-- The number m of further hyperbolic pairs is at most 9 n. -/
  pairs_le : m ≤ 9 * 𝔰.n
  /-- The constant `P.kernelBound` in Plancherel's formula is at least 1. -/
  one_le_kernelBound : 1 ≤ P.kernelBound
  /-- The level M has size 1. -/
  levelUnit_mem_ofSize : (F.levelUnit : A) ∈ ofSize 1
  /-- The basis has size 1. -/
  hasMatrixSize_basisMatrix : toSize.HasMatrixSize 1 F.basisMatrix
  /-- The element of trace one, divided by the skew unit, has size 1. -/
  traceOne_div_mem_ofSize : element * skewUnit⁻¹.val ∈ ofSize 1
  /-- The elements of K = `F.boxSet` have size 1. -/
  hasMatrixSize_boxSet ⦃x : T.G⦄ : x ∈ F.boxSet → toSize.HasMatrixSize 1 x.val.val
  /-- For a close pair (ω₁, ω₂), the vectors ω₁ and (ω₁ - ω₂) / M have size 1. -/
  mem_vecsOfSize_of_mem_closePairs ⦃ω₁ ω₂ : 𝔰.BesselIndex → A⦄ : (ω₁, ω₂) ∈ F.closePairs →
    ω₁ ∈ toSize.vecsOfSize 1 ∧ F.levelUnit⁻¹.val • (ω₁ - ω₂) ∈ toSize.vecsOfSize 1
  /-- The unit used to scale two vectors into a close pair. -/
  closePairUnit : ℕ → Aˣ
  /-- If 1 / M has size 1, the multiplier puts vectors of size i into a close pair and its inverse
  has size i + 2. -/
  closePairUnit_spec (i : ℕ) : F.levelUnit⁻¹.val ∈ ofSize 1 →
    (closePairUnit i)⁻¹.val ∈ ofSize (i + 2) ∧
      ∀ ω₁ ∈ toSize.vecsOfSize i, ∀ ω₂ ∈ toSize.vecsOfSize i,
        ((closePairUnit i).val • ω₁, (closePairUnit i).val • ω₂) ∈ F.closePairs
  /-- An invertible number of size j has modulus at most Λ^j. -/
  modulus_le (j : ℕ) (u : Aˣ) : (u : A) ∈ ofSize j → P.modulus u ≤ loss ^ j
  /-- The numbers of size j have volume at most Λ^(j+1). -/
  volume_ofSize_le (j : ℕ) : volume (ofSize j) ≤ loss ^ (j + 1)
  /-- There is room for two blocks among the orthonormal basis vectors. -/
  two_mul_blockRank_le : 2 * F.blockRank ≤ card ι
  /-- The quadrics of a block, of rank p = `F.blockRank`. The volume of A^p disintegrates along the
  standard form into an s-finite kernel, each measure of which gives mass at most Λ^(p (j+1)) to
  the vectors of size j. -/
  exists_blockKernel : ∃ l : ProbabilityTheory.Kernel (skewAdjoint A) (Fin F.blockRank → A),
      ProbabilityTheory.IsSFiniteKernel l ∧ IsDisintegration volume 1 l ∧
      ∀ (β : skewAdjoint A) (j : ℕ), l β (toSize.vecsOfSize j) ≤ loss ^ (F.blockRank * (j + 1))
  /-- Common vectors. For g in K, a position z and ϱ linear forms on X' = `F.FreeIndex → A` (the
  rows of v), let W = `F.commonVectors g z v` be the set of vectors killed by the forms and short
  (`IsShortFrom`) from g and g z. Some φ controls the products ⟨u, ω⟩ with ω ∈ W, in the sense of
  `IsCommonBound`. -/
  exists_commonBound : ∀ g ∈ F.boxSet, ∀ z ∈ F.positions, ∀ v : Matrix (Fin 𝔰.ϱ) F.FreeIndex A,
      ∃ φ : (F.FreeIndex → A) → ℝ≥0∞, F.IsCommonBound toSize loss (F.commonVectors g z v) φ

/-- The constant Λ of a gauge is at least 1. -/
@[simp]
lemma Gauge.one_le_loss (Γ : Gauge F) : 1 ≤ Γ.loss := one_le_two.trans Γ.two_le_loss

/-- The close positions of a gauge Γ for the place datum F: the positions z ∈ `F.positions` for
which the matrix (z - 1) / M has size 1, where M = `F.levelUnit` is the level. -/
def Gauge.positionsOfSize (Γ : Gauge F) : Set T.G :=
  {z ∈ F.positions | Γ.HasMatrixSize 1 (F.levelUnit⁻¹.val • (z.val.val - 1))}

end LevelGauge

end PoincareMap.Floors

end

section

namespace PoincareMap.Floors
open MatrixAlgebra.Floors

open Matrix MeasureTheory Measure ENNReal Sum Set Function FloorGroups Size Place TraceOne PlaceData
  HyperbolicBasis Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {m i j : ℕ} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x σ ξ : T.G}

/-- Coordinates of a Heisenberg element. Let n = `heisenbergElem a t` have the parameters
t = (ω, β) on floor a, so that (n - 1) e*_a = ω + (β - τ ⟨ω, ω⟩) e_a, where τ = `element` has trace
one and ω is extended by zero. If v differs from (n - 1) e*_a only in the coordinates e_b, b < a
(`CongrBelow`), and v / u has size i, then ω / u and (β - τ ⟨ω, ω⟩) / u have size i. -/
lemma Size.mem_vecsOfSize_of_congrBelow_heisenbergElem {S : Size T} {u : Aˣ}
    {t : ({k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) × skewAdjoint A} {v : 𝔰.BesselIndex → A}
    (h_congr : CongrBelow a
      (((heisenbergElem (T := T) a t).val.val - 1) *ᵥ Pi.single (eStar a) 1) v)
    (h_short : u⁻¹.val • v ∈ S.vecsOfSize i) :
    u⁻¹.val • inclMatrix A Subtype.val *ᵥ t.1 ∈ S.vecsOfSize i ∧
    u⁻¹ * (t.2.val - element * star (inclMatrix A Subtype.val *ᵥ t.1) ⬝ᵥ
      T.splitGram *ᵥ inclMatrix A Subtype.val *ᵥ t.1) ∈ S.ofSize i := by
  set ω : 𝔰.BesselIndex → A := inclMatrix A Subtype.val *ᵥ t.1 with hω
  have hω_low (k : 𝔰.BesselIndex) (hk : floorOf k ≤ a) : ω k = 0 := by
    simp [hω, inclMatrix_val_mulVec, hk.not_gt]
  have h_column : ((heisenbergElem (T := T) a t).val.val - 1) *ᵥ Pi.single (eStar a) 1 =
      ω + (t.2.val - element * star ω ⬝ᵥ T.splitGram *ᵥ ω) • Pi.single (inl a) 1 := by
    rw [sub_mulVec, one_mulVec, heisenbergElem_mulVec, ← hω]
    simp [splitGram_col, hω_low, add_assoc]
  rw [h_column] at h_congr
  have h_inl : v (inl a) = t.2.val - element * star ω ⬝ᵥ T.splitGram *ᵥ ω := by
    simp [h_congr (inl a) le_rfl, hω_low]
  refine ⟨fun k ↦ ?_, by simpa [h_inl] using h_short (inl a)⟩
  by_cases hk : floorOf k ≤ a
  · simp [hω_low k hk, S.zero_one_mem_ofSize]
  · have h_ne : k ≠ inl a := fun h ↦ hk (by simp [h])
    have h_level : a ≤ BesselIndex.level k := by grind [floorOf_level_cases k]
    have hv : v k = ω k := by simp [h_congr k h_level, h_ne]
    simpa [hv] using h_short k

omit [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A] in
/-- The vector e*_a is orthogonal to the e_b with b < a. -/
lemma isOrthogonalBelow_single_eStar (a : Fin 𝔰.ϱ) :
    IsOrthogonalBelow a (Pi.single (eStar a) (1 : A) : 𝔰.BesselIndex → A) :=
  fun b hb ↦ Pi.single_eq_of_ne (by grind) 1

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram] in
/-- For n in G^(a) = `floorGroup a` and ν in U_(<a) = `unipotentBelow a`, the vector (ν n - 1) e*_a
differs from (n - 1) e*_a only in the coordinates e_b, b < a. -/
lemma congrBelow_sub_one_mulVec {n ν : T.G} (hn : n ∈ floorGroup a) (hν : ν ∈ unipotentBelow a) :
    CongrBelow a ((n.val.val - 1) *ᵥ Pi.single (eStar a) 1)
      (((ν * n).val.val - 1) *ᵥ Pi.single (eStar a) 1) := by
  have h_orth : IsOrthogonalBelow a (n.val.val *ᵥ Pi.single (eStar a) (1 : A)) :=
    (isOrthogonalBelow_single_eStar a).mulVec (mem_partialUnitriangularGroup_of_mem_floorGroup hn)
      le_rfl
  intro k hk
  have h_fix : ((ν * n).val.val *ᵥ Pi.single (eStar a) (1 : A)) k =
      (n.val.val *ᵥ Pi.single (eStar a) (1 : A)) k := by
    rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec]
    exact h_orth.congrBelow_mulVec hν k hk
  rw [sub_mulVec, sub_mulVec, Pi.sub_apply, Pi.sub_apply, h_fix]

/-- Let the Heisenberg element n = `heisenbergElem a t` have the parameters t = (ω, β) on floor a,
with ω extended by zero, and let τ = `element`. If (ν n - 1) e*_a / u has size i for some ν in
U_(<a) = `T.unipotentBelow a`, then ω / u and (β - τ ⟨ω, ω⟩) / u have size i. -/
lemma Size.mem_vecsOfSize_and_mem_ofSize_of_heisenbergElem {S : Size T} {u : Aˣ}
    {t : ({k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) × skewAdjoint A}
    (h_column : ∃ ν ∈ T.unipotentBelow a, u⁻¹.val • (fun k : 𝔰.BesselIndex ↦
      ((ν * heisenbergElem a t).val.val - 1) k (eStar a)) ∈ S.vecsOfSize i) :
    u⁻¹.val • inclMatrix A Subtype.val *ᵥ t.1 ∈ S.vecsOfSize i ∧
    u⁻¹ * (t.2.val - element * star (inclMatrix A Subtype.val *ᵥ t.1) ⬝ᵥ
      T.splitGram *ᵥ inclMatrix A Subtype.val *ᵥ t.1) ∈ S.ofSize i := by
  obtain ⟨ν, hν, h_short⟩ := h_column
  have h_floor : heisenbergElem (T := T) a t ∈ floorGroup a :=
    (heisenbergElem_mem_floorUnipotent a t).1
  refine mem_vecsOfSize_of_congrBelow_heisenbergElem (congrBelow_sub_one_mulVec h_floor hν) ?_
  rwa [mulVec_single_one]

namespace Gauge

/-- The set of vectors all of whose entries have size `j` for the gauge `Γ` is measurable. -/
lemma measurableSet_vecsOfSize {n : Type} [Countable n] : MeasurableSet (Γ.vecsOfSize (n := n) j) :=
  .univ_pi' fun _ ↦ (Γ.isCompact_ofSize j).measurableSet

/-- If the isometry g is near at j for the place datum `F`, each vector e_a (`a : Fin 𝔰.ϱ`) with
a < j is balanced at g for the gauge `Γ` of `F` with exponent 5: some lift of e_a and some dual of
e_a are moved by g⁻¹ to vectors of size 5. -/
lemma isBalanced_of_isNear {ξ : T.G} (hξ : ξ ∈ partialUnitriangularGroup j)
    (h_box : ξ * g ∈ F.boxSet) (ha : a < j) :
    Γ.IsBalanced g a 5 (ξ⁻¹.val.val *ᵥ Pi.single (eStar a) 1) := by
  -- If `ξ g` lies in the box, take the lift `ξ⁻¹ e_a` and the dual `ξ⁻¹ e*_a`; read at `g`, they
  -- are columns of `(ξ g)⁻¹`.
  have h_size : Γ.HasMatrixSize 5 (ξ * g)⁻¹.val.val := (Γ.hasMatrixSize_boxSet h_box).inv
  have h_col (k : 𝔰.BesselIndex) : Γ.LengthLeAt g 5 (ξ⁻¹.val.val *ᵥ Pi.single k 1) := by
    intro i
    rw [mulVec_mulVec]
    simpa using h_size i k
  have h_orth : IsOrthogonalBelow a (Pi.single (eStar a) (1 : A) : 𝔰.BesselIndex → A) :=
    isOrthogonalBelow_single_eStar a
  have h_lift : CongrBelow a (Pi.single (inl a) 1) (ξ⁻¹.val.val *ᵥ Pi.single (inl a) 1) := by
    intro k hk
    simpa [Matrix.one_apply, Pi.single_apply] using
      mem_partialUnitriangularGroup.1 (inv_mem hξ) k (inl a) hk (.inl ⟨ha, ha⟩)
  have h_dual : (ξ⁻¹.val.val *ᵥ Pi.single (eStar a) (1 : A)) (eStar a) = 1 := by
    simpa using partialUnitriangularGroup_mulVec_eStar (inv_mem hξ) ha h_orth
  exact ⟨⟨_, h_lift, h_col (inl a)⟩, h_orth.mulVec (inv_mem hξ) ha.le, h_dual, h_col (eStar a)⟩

/-- Coordinates of a frame vector. Let g have size i for the gauge `Γ` of the place datum `F`, let σ
lie in G^(b) = `floorGroup b`, and let σ g be near at b + 1. Then `orbitPoint b σ`, the image under
σ⁻¹ of the frame vector number b, has size i + 6. Size i means that all entries lie in
`Γ.ofSize i`. -/
lemma orbitPoint_mem_vecsOfSize (hσ : σ ∈ floorGroup b) (hg : Γ.HasMatrixSize i g.val.val)
    (h_near : F.IsNear (b + 1) (σ * g)) : orbitPoint b σ ∈ Γ.vecsOfSize (i + 6) := by
  obtain ⟨ξ, hξ, h_box⟩ : ∃ ξ ∈ partialUnitriangularGroup (b + 1), ξ * (σ * g) ∈ F.boxSet := h_near
  intro k
  -- The vector is cut from a column of `σ⁻¹ * ξ⁻¹ = g * (ξ * (σ * g))⁻¹`, of size `i + 5 + 1`.
  have h_size : Γ.HasMatrixSize (i + 6) (σ⁻¹ * ξ⁻¹).val.val := by
    have h_eq : σ⁻¹ * ξ⁻¹ = g * (ξ * (σ * g))⁻¹ := by group
    rw [h_eq, Subgroup.coe_mul, Units.val_mul]
    exact hg.mul (Γ.hasMatrixSize_boxSet h_box).inv
  have h_col : orbitPoint b σ k =
      if floorOf k < b then 0 else (σ⁻¹ * ξ⁻¹).val.val k (𝔰.besselFrame b) := by
    rw [orbitPoint, mulVec_single_one]
    exact floorGroup_apply_besselFrame (inv_mem hσ) (inv_mem hξ) k
  rw [h_col]
  split_ifs
  · simp [zero_one_mem_ofSize]
  · exact h_size k (𝔰.besselFrame b)

/-- The set of close positions of the gauge `Γ` of the place datum `F`, the positions z for which
(z - 1) / M has size 1 with M = `F.levelUnit`, is measurable. -/
lemma measurableSet_positionsOfSize : MeasurableSet Γ.positionsOfSize := by
  have h_positions : MeasurableSet F.positions := F.isCompact_boxSet_and_measurableSet_positions.2
  have h_size : MeasurableSet {z : T.G | Γ.HasMatrixSize 1 (F.levelUnit⁻¹.val • (z.val.val - 1))} :=
    (Γ.isCompact_ofSize 1).matrix.measurableSet.preimage (by fun_prop)
  exact h_positions.inter h_size

end Gauge

end PoincareMap.Floors

end
