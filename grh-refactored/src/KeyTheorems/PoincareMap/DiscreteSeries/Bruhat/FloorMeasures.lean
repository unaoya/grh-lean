module

public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import KeyTheorems.PoincareMap.General.Measure.QuadricDisintegration
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorHeisenbergMeasures
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.EichlerIsometries

/-!
# Floor measures and Weyl coordinates

Hyperbolic bases give measure-preserving coordinates on the floors. The Weyl laws
and the Heisenberg measure describe invariant measures on the local unitary group.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

open MatrixAlgebra UnitaryGroups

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

/-! ### Hyperbolic bases, Weyl elements and changes of coordinates -/

/-- A basis of the middle space `V_ϱ`, which has Gram matrix `T` and rank `𝔰.k + 1`: a first
hyperbolic pair, `m` more pairs and an orthonormal part indexed by `ι`. So there are
`card ι + 2 * m + 2` basis vectors, and the field `card_eq` equates the two counts. As the modulus
of `det T` is 1, the change of coordinates preserves volume
(`PoincareMap.Floors.HyperbolicBasis.measurePreserving_mulVec`). -/
structure HyperbolicBasis where
  /-- The matrix whose columns are the basis vectors. -/
  basisMatrix : Matrix 𝔰.MiddleIndex (Fin 2 ⊕ SplitIndex m ι) A
  /-- The Gram matrix of the basis for `T`: m + 1 hyperbolic planes and an orthonormal part. -/
  gram_eq : basisMatrixᴴ * T * basisMatrix = planeSumGram (hyperbolicGram (Fin m) 1)
  /-- The number of basis vectors is the rank of V_ϱ. -/
  card_eq : 𝔰.k + 1 = card ι + 2 * m + 2
  /-- The modulus of the determinant of `T` is 1. -/
  modulus_det : P.modulus T.det = 1

variable {ι T m} (F : HyperbolicBasis ι T m) (b : Fin 𝔰.n) [MeasurableSpace Z] {ζ : Measure Z}

/-- The image of the measure md(c)^{d_l} dc on A under c ↦ w_l(c)⁻¹, where w_l(c) is the Weyl
element of floor l and d_l = `𝔰.k` + 1 + 2(ϱ − (l + 1)), the subtraction being truncated. -/
abbrev Place.weylLaw (l : ℕ) : Measure T.G :=
  (volume.withDensity fun c ↦ modulus c ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (l + 1)))).map fun c ↦
    (floorWeyl l c)⁻¹

/-- Reindexing the coordinates along a bijection preserves the volume. -/
lemma measurePreserving_inclMatrix (g : n ≃ k) : MeasurePreserving (inclMatrix A g *ᵥ ·) := by
  have h_eq : (inclMatrix A g *ᵥ ·) =
      (MeasurableEquiv.piCongrLeft (fun _ : n ↦ A) g.symm).symm := by
    ext v i
    simp [inclMatrix, submatrix_mulVec_equiv, MeasurableEquiv.piCongrLeft]
  rw [h_eq]
  exact (measurePreserving_piCongrLeft _ g.symm).symm

omit [TopologicalSpace A] [MeasureSpace A] [Place A] in
/-- The Gram matrix of the standard basis vectors `e_(g j)` for `J` is the submatrix of `J` on the
indices `g j`. -/
lemma gram_inclMatrix {n : Type*} (g : n → k) (J : Matrix k k A) :
    (inclMatrix A g)ᴴ * J * inclMatrix A g = J.submatrix g g := by
  simp [inclMatrix, mul_apply, ← ext_iff, Matrix.one_apply]

/-- If `f` enumerates the basis indices of `V_l` without repetition, then extension by zero along
`f` carries the volume of `n → A` to the Haar measure of `V_l`. -/
lemma map_inclMatrix_eq_floorVolume (f : n → 𝔰.BesselIndex)
    (hf_inj : Injective f := by intro; simp)
    (hf_range : ∀ i : 𝔰.BesselIndex, i ∈ Set.range f ↔ l ≤ floorOf i := by simp) :
    volume.map (inclMatrix A f *ᵥ ·) = floorVolume l := by
  -- `f` factors through a bijection `e` onto the indices of `V_l`, which permutes the coordinates
  let e : n ≃ {i : 𝔰.BesselIndex // l ≤ floorOf i} :=
    (Equiv.ofInjective f hf_inj).trans (.subtypeEquivRight hf_range)
  have h_incl : inclMatrix A (Subtype.val : {i : 𝔰.BesselIndex // l ≤ floorOf i} → 𝔰.BesselIndex) *
      inclMatrix A e = inclMatrix A f := mul_inclMatrix ..
  rw [floorVolume, ← (measurePreserving_inclMatrix e).map_eq]
  simp (disch := fun_prop) [Measure.map_map, comp_def, h_incl]

/-- Extension by zero from the middle block carries the volume to the Haar measure of `V_ϱ`. -/
lemma map_inclMatrix_middle_eq_floorVolume :
    volume.map (inclMatrix A (inr ∘ inl : 𝔰.MiddleIndex → 𝔰.BesselIndex) *ᵥ ·) =
      floorVolume 𝔰.top :=
  map_inclMatrix_eq_floorVolume _ (inr_injective.comp inl_injective) (by simp)

/-- The indices of the hyperbolic pairs of `V_b` after the first: the `m` other pairs of `V_ϱ`, and
the pairs `e_a`, `e*_a` with `b ≤ a`. -/
abbrev FloorPairs (m : ℕ) : Type := Fin m ⊕ {i : Fin 𝔰.ϱ // b.val ≤ i}

/-- The basis of `V_b` made of the basis `F` of `V_ϱ` and the pairs `e_a`, `e*_a` with `b ≤ a`, as
the columns of a matrix. It is the block matrix of `F.basisMatrix` and the identity on these pairs,
with its rows placed among the basis indices and its columns reordered. The Gram matrix is computed in
`PoincareMap.Floors.HyperbolicBasis.gram_floorBasis`. -/
def HyperbolicBasis.floorBasis :
    Matrix 𝔰.BesselIndex (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m) A :=
  let S : Type := {i : Fin 𝔰.ϱ // b.val ≤ i}
  -- the basis indices of `V_b`: the middle block, then the `e_a` and the `e*_a` with `b ≤ a`
  let incl : 𝔰.MiddleIndex ⊕ S ⊕ S → 𝔰.BesselIndex := inr ∘ inl ⊕ᵥ Sum.map (↑) (inr ∘ (↑))
  -- the new order: the first pair of `F.basisMatrix`; the first vectors of the other pairs; the
  -- orthonormal part; the second vectors of the other pairs
  let order : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → (Fin 2 ⊕ SplitIndex m ι) ⊕ S ⊕ S :=
    inl ∘ inl ⊕ᵥ
      (Sum.map (inr ∘ inl) inl ⊕ᵥ (inl ∘ inr ∘ inr ∘ inl ⊕ᵥ Sum.map (inr ∘ inr ∘ inr) inr))
  inclMatrix A incl * F.basisMatrix.fromBlocks 0 0 (diagonal (n := S ⊕ S) 1) * inclMatrix A order

/-- The Gram matrix of `F.floorBasis b` consists of a hyperbolic plane for the first pair, one for
each pair indexed by `FloorPairs b m`, and an orthonormal part indexed by `ι`. -/
lemma HyperbolicBasis.gram_floorBasis :
    (F.floorBasis b)ᴴ * T.splitGram * F.floorBasis b =
      planeSumGram (hyperbolicGram (FloorPairs b m) (1 : Matrix ι ι A)) := by
  -- on the basis vectors of `V_b` the form is `T` plus hyperbolic planes; `F.gram_eq` handles `T`
  let S : Type := {i : Fin 𝔰.ϱ // b.val ≤ i}
  let incl : 𝔰.MiddleIndex ⊕ S ⊕ S → 𝔰.BesselIndex := inr ∘ inl ⊕ᵥ Sum.map (↑) (inr ∘ (↑))
  have block : T.splitGram.submatrix incl incl = T.fromBlocks 0 0 (fromBlocks 0 1 1 0) := by
    simp [incl, S, splitGram, ← ext_iff, Matrix.one_apply]
  rw [floorBasis, gram_mul, gram_inclMatrix, gram_mul, gram_inclMatrix, block]
  simp [F.gram_eq, fromBlocks_conjTranspose, fromBlocks_multiply, ← ext_iff, Matrix.one_apply]

/-- Multiplication by `F.basisMatrix`, the matrix of the hyperbolic basis `F` of `V_ϱ`, preserves
the volume of coordinate vectors. -/
lemma HyperbolicBasis.measurePreserving_mulVec : MeasurePreserving (F.basisMatrix *ᵥ ·) := by
  -- Reindex the columns by `e` to get a square matrix `M`. Its Gram matrix has square one.
  let e : 𝔰.MiddleIndex ≃ Fin 2 ⊕ SplitIndex m ι := equivOfCardEq (by simp +arith [F.card_eq])
  let M : Matrix 𝔰.MiddleIndex 𝔰.MiddleIndex A := F.basisMatrix * inclMatrix A e
  have gram_sq : (Mᴴ * T * M) ^ 2 = 1 := by
    rw [gram_mul]
    simp [sq, gram_inclMatrix, F.gram_eq, ↓reindex_equiv e.symm, fromBlocks_multiply,
      fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, ← ext_iff,
      Matrix.one_apply]
  have h_left : Mᴴ * T * M * (Mᴴ * T) * M = 1 := by rw [Matrix.mul_assoc _ _ M, ← sq, gram_sq]
  have h_unit : IsUnit M.det := isUnit_det_of_left_inverse h_left
  -- Taking determinants, `modulus M.det ^ 4 = 1`, since `modulus T.det = 1`.
  have h_md : P.modulus M.det = 1 := by
    have h_det : P.modulus ((Mᴴ * T * M) ^ 2).det = 1 := by simp [gram_sq]
    simpa [F.modulus_det, ← sq, toNNReal_eq_one_iff] using congrArg ENNReal.toNNReal h_det
  have h_vol : volume.map (M *ᵥ ·) = volume := by simp [P.map_mulVec_volume _ M h_unit, h_md]
  refine ⟨by fun_prop, ?_⟩
  simpa (disch :=
    fun_prop) [← (measurePreserving_inclMatrix e).map_eq, Measure.map_map, ↓ comp_def] using h_vol

/-- The basis `F.floorBasis b` carries the volume of its coordinates to the Haar measure of
`V_b`. -/
lemma HyperbolicBasis.map_floorBasis_volume :
    volume.map (F.floorBasis b *ᵥ ·) = FloorGroups.floorVolume b := by
  let S : Type := {i : Fin 𝔰.ϱ // b.val ≤ i}
  let incl : 𝔰.MiddleIndex ⊕ S ⊕ S → 𝔰.BesselIndex := inr ∘ inl ⊕ᵥ Sum.map (↑) (inr ∘ (↑))
  let order : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → (Fin 2 ⊕ SplitIndex m ι) ⊕ S ⊕ S :=
    inl ∘ inl ⊕ᵥ
      (Sum.map (inr ∘ inl) inl ⊕ᵥ (inl ∘ inr ∘ inr ∘ inl ⊕ᵥ Sum.map (inr ∘ inr ∘ inr) inr))
  have h_incl : volume.map (inclMatrix A incl *ᵥ ·) = FloorGroups.floorVolume b :=
    map_inclMatrix_eq_floorVolume incl (by simp [incl, S, Injective]) (by simp [incl, S, b.is_le])
  have h_order : Bijective order := by simp [order, S, Bijective, Injective, Surjective]
  simp only [floorBasis, diagonal_one', ← mulVec_mulVec, fromBlocks_mulVec, zero_mulVec, add_zero,
    one_mulVec, zero_add]
  -- The map permutes the coordinates, splits off those of the pairs `e_a`, `e*_a` with `b ≤ a`,
  -- applies `F.basisMatrix` to the others, and includes the result as `V_b`. Each step preserves
  -- volume.
  exact (MeasurePreserving.comp ⟨by fun_prop, h_incl⟩
    (measurePreserving_sumElim.comp
      ((F.measurePreserving_mulVec.prod (.id _)).comp
        ((measurePreserving_sumPiEquivProdPi _).comp
          (measurePreserving_inclMatrix (.ofBijective order h_order)))))).map_eq

variable {μ ν : Measure T.G} [SFinite μ] [SFinite ν]
  (σ : ℕ → Measure T.G) [∀ l, SFinite (σ l)]
  {i j : ℕ} {s : T.G} {S : Subgroup T.G} {f : T.G → ℝ≥0∞}

/-- The measure `η_l` on the unitary group. For `l < ϱ` it is the image of the Haar measure of
`V_(l+1)` times the skew measure of the place, under the Heisenberg parametrisation
`PoincareMap.Floors.TraceOne.heisenbergElem` of `N_l`. Otherwise it is the unit mass at `1`. -/
def Place.heisenbergMeasure [H : IsHermitianUnit T.splitGram] (l : ℕ) : Measure (U T.splitGram) :=
  if h : l < 𝔰.ϱ then (volume.prod P.skewMeasure).map (heisenbergElem (T := T) ⟨l, h⟩) else dirac 1

/-- The group `G_l` is a measurable set: finitely many entries are prescribed. -/
lemma measurableSet_floorGroup : MeasurableSet (T.floorGroup l : Set T.G) :=
  (isClosed_of_entries_eq_one mem_floorGroup).measurableSet

@[simp]
lemma heisenbergMeasure_eq_dirac_one [H : IsHermitianUnit T.splitGram]
    (h : 𝔰.ϱ ≤ l) : heisenbergMeasure l = dirac (1 : T.G) :=
  dite_eq_right h.not_gt

@[fun_prop]
lemma continuous_orbitPoint : Continuous (orbitPoint b : T.G → 𝔰.BesselIndex → A) := by
  fun_prop [orbitPoint]

variable [H : IsHermitianUnit T.splitGram] in
instance : SFinite (heisenbergMeasure l : Measure T.G) := by
  fun_cases heisenbergMeasure <;> infer_instance

/-- The unitary group is closed in the space of matrices, with the subspace topology. -/
lemma isClosedEmbedding_unitary_coe [H : IsHermitianUnit T.splitGram] :
    Topology.IsClosedEmbedding fun g : T.G ↦ (g : GL 𝔰.BesselIndex A).val :=
  isClosedEmbedding_coe H.2

/-- A function with values in the unitary group is measurable if it is measurable as a function
with values in matrices. -/
lemma measurable_unitary_of_coe [H : IsHermitianUnit T.splitGram] {f : Z → T.G}
    (hf : Measurable fun z : Z ↦ (f z : GL 𝔰.BesselIndex A).val) : Measurable f :=
  isClosedEmbedding_unitary_coe.measurableEmbedding.measurable_comp_iff.1 hf

@[fun_prop]
lemma continuous_weylElem [H : IsHermitianUnit T.splitGram] :
    Continuous (weylElem 𝔰.ϱ : (ℕ → Aˣ) → T.G) := by
  refine isClosedEmbedding_unitary_coe.continuous_iff.2 (continuous_matrix fun i j ↦ ?_)
  simp only [Function.comp_apply, weylElem, weylOn, Units.isUnit, and_true, and_self,
    ↓inverse_star_unit, Pi.star_apply, isUnit_star, star_star, Ring.inverse_invertible, invOf_units,
    of_apply]
  -- each entry is constant, a parameter, or its conjugate inverse
  split_ifs <;> fun_prop

@[fun_prop]
lemma measurable_floorWeyl [H : IsHermitianUnit T.splitGram] :
    Measurable (floorWeyl l : A → T.G) := by
  classical
  have h_isUnit : Measurable fun c : A ↦ IsUnit c :=
    measurableEmbedding_units_val.measurableSet_range.mem
  refine measurable_unitary_of_coe
    (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_)
  simp only [floorWeyl, weylOn, eq_ite_iff, not_and, Pi.star_apply, isUnit_star, star_star,
    of_apply]
  -- each entry is constant, `c`, or its conjugate inverse, on pieces cut out by `IsUnit c`
  apply_rules [Measurable.ite] <;> measurability

@[fun_prop]
lemma continuous_heisenbergElem [H : IsHermitianUnit T.splitGram]
    {a : Fin 𝔰.ϱ} : Continuous (heisenbergElem (T := T) a) := by
  refine isClosedEmbedding_unitary_coe.continuous_iff.2 ?_
  simp only [↓comp_def, heisenbergElem, eichlerMap, star_neg, mulVec_mulVec, Pi.star_single,
    star_one, single_vecMul, one_smul, val_of_coe]
  fun_prop

/-- An element `s` of `G_l` acts on the coordinates of floor at least `l` by a block that preserves
their volume. -/
lemma measurePreserving_floor_block_mulVec [H : IsHermitianUnit T.splitGram]
    (h : s ∈ floorGroup l) :
    MeasurePreserving fun v : { a // l ≤ floorOf a } → A ↦
      (s : GL 𝔰.BesselIndex A).val.toSquareBlockProp (l ≤ floorOf ·) *ᵥ v := by
  -- `s` is block triangular with the identity on the indices of floor below `l`, so the block has
  -- the determinant of `s`, which has norm one
  have outside : s.val.val.toSquareBlockProp (¬l ≤ floorOf ·) = 1 := by
    ext i j
    have h_entry : s.val.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i j :=
      h i j (by grind)
    simpa [toSquareBlockProp_def, one_apply, Subtype.ext_iff] using h_entry
  have h_det : s.val.val.det = (s.val.val.toSquareBlockProp (l ≤ floorOf ·)).det := by
    simp [twoBlockTriangular_det' s.val.val (l ≤ floorOf ·) (by grind [one_apply_ne]), outside]
  have h_unitary : s.val.val.det ∈ unitary A := (U.det (H.2.map detMonoidHom) s).property
  refine measurePreserving_mulVec _ ?_
  rw [← h_det]
  exact h_unitary.1

/-- The measure `η_l = heisenbergMeasure l` is carried by `N_l`. -/
lemma ae_mem_floorUnipotent [H : IsHermitianUnit T.splitGram] :
    ∀ᵐ x : T.G ∂heisenbergMeasure l, x ∈ floorUnipotent l := by
  fun_cases heisenbergMeasure
  · exact (ae_map_iff (by fun_prop) (measurableSet_floorGroup.inter
      (isClosed_of_entries_eq_one mem_unipotentBelow).measurableSet)).2
      (.of_forall (heisenbergElem_mem_floorUnipotent _))
  · simp

/-- The measure `η_l = heisenbergMeasure l` on the unitary group `T.G` is invariant under right and
under left translation by every element `s` of `N_l = floorUnipotent l = G_l ∩ N_(<l+1)`, that is,
`η_l ∗ δ_s = η_l` and `δ_s ∗ η_l = η_l`. For `l < ϱ`, `η_l` is the image of Haar measure on
`V_(l+1)` times the skew measure under the Heisenberg parametrisation of `N_l`; otherwise it is the
unit mass at `1`. -/
lemma heisenbergMeasure_mconv_dirac [H : IsHermitianUnit T.splitGram] (h : s ∈ floorUnipotent l) :
    heisenbergMeasure l ∗ₘ dirac s = heisenbergMeasure l ∧
    dirac s ∗ₘ heisenbergMeasure l = heisenbergMeasure l := by
  fun_cases heisenbergMeasure
  case case2 hl =>
    simp [eq_one_of_mem_floorGroup_inf h (by grind)]
  case case1 hl =>
    obtain ⟨⟨v, t⟩, rfl⟩ := exists_eq_heisenbergElem_of_mem (a := ⟨l, hl⟩) h
    -- By `heisenbergElem_mul`, multiplication by `heisenbergElem a (v, t)` on either side
    -- translates the skew parameter, which `P.skewMeasure` absorbs, and translates the vector by
    -- `v`, which volume absorbs.
    have skew_inv (Φ : T.G → ℝ≥0∞) (w : {i : 𝔰.BesselIndex // l + 1 ≤ floorOf i} → A)
        (β₀ : skewAdjoint A) :
        ∫⁻ β, Φ (heisenbergElem ⟨l, hl⟩ (w, β + β₀)) ∂P.skewMeasure =
          ∫⁻ β, Φ (heisenbergElem ⟨l, hl⟩ (w, β)) ∂P.skewMeasure :=
      lintegral_add_right_eq_self (fun β ↦ Φ (heisenbergElem ⟨l, hl⟩ (w, β))) β₀
    have vec_inv (Φ : T.G → ℝ≥0∞) :
        ∫⁻ w, ∫⁻ β, Φ (heisenbergElem ⟨l, hl⟩ (w + v, β)) ∂P.skewMeasure =
          ∫⁻ w, ∫⁻ β, Φ (heisenbergElem ⟨l, hl⟩ (w, β)) ∂P.skewMeasure :=
      lintegral_add_right_eq_self (fun w ↦ ∫⁻ β, Φ (heisenbergElem ⟨l, hl⟩ (w, β)) ∂P.skewMeasure) v
    constructor
    all_goals
      refine ext_of_lintegral _ fun Φ hΦ ↦ ?_
      simp (disch := fun_prop) [heisenbergElem_mul, add_assoc, add_comm t, add_comm v, skew_inv,
        vec_inv, ↓ mconv_dirac, ↓ lintegral_map, ↓ lintegral_prod, ↓ dirac_mconv]

/-- Let `η_l = heisenbergMeasure l` be the measure on the unitary group `T.G` carried by the
Heisenberg group `N_l`. For `l < ϱ` it is the image of Haar measure on `V_(l+1)` times the skew
measure of the place under `heisenbergElem`, and otherwise it is the unit mass at `1`. If `s` lies
in `G_(l+1) = floorGroup (l + 1)`, the unitary elements fixing every basis vector of floor below
`l + 1`, then `dirac s ∗ₘ η_l = η_l ∗ₘ dirac s`. -/
lemma dirac_mconv_heisenbergMeasure_comm [H : IsHermitianUnit T.splitGram]
    (h : s ∈ floorGroup (l + 1)) :
    dirac s ∗ₘ heisenbergMeasure l = heisenbergMeasure l ∗ₘ dirac s := by
  fun_cases heisenbergMeasure
  case case2 => simp
  case case1 hl =>
    -- by `mul_heisenbergElem`, moving `s` across applies its block to the vector, which keeps the
    -- volume
    nth_rw 2 [← ((measurePreserving_floor_block_mulVec h).prod (.id _)).map_eq]
    simp (disch := fun_prop) [↓Measure.map_map, mul_heisenbergElem (a := ⟨l, hl⟩) h, Prod.map_def,
      ↓ dirac_mconv, ↓ comp_def, ↓ mconv_dirac]

end Floors
end PoincareMap

end
