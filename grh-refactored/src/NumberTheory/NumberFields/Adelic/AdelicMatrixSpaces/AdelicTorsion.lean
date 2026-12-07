module

public import NumberTheory.NumberFields.Adelic.Adeles.AdditiveStrongApproximation
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.AdditiveCharacter
public import NumberTheory.NumberFields.Adelic.AdelicMatrixSpaces.FrameCoordinates
public import NumberTheory.NumberFields.General.NumberTheory.CMBase
public import Foundations.Analysis.General.Measure.HaarModulus
public import Foundations.LinearAlgebra.General.Topology

/-! # Torsion classes and lattices in finite adelic frames -/

open Analysis MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

noncomputable section

namespace NumberFields

open NumberField

variable (E : Type) [Field E] [NumberField E] (n : Type) [Fintype n] [IsCMField E]

/-- The torsion `𝓞 E`-module `(𝔸f E / Ô E)ⁿ`: `n`-tuples of finite adeles of `E` modulo integral
ones, an adelic model of `(E / 𝓞 E)ⁿ`. -/
def AdelicTorsion : Type :=
  (n → 𝔸f E) ⧸ Submodule.pi Set.univ fun _ : n ↦
      -- `Ô E` as an `𝓞 E`-subalgebra, then as a submodule
      Subalgebra.toSubmodule (R := 𝓞 E) ⟨(Ô E).toSubsemiring, (algebraMap_mem_Ô.2 ·.2)⟩
  deriving AddCommGroup, Module (𝓞 E)

namespace Variety

variable {E n : Type} [Fintype n]

/-- The `𝓞 E`-linear map sending a vector of finite adeles to its class in `(𝔸f E / Ô E)ⁿ`. -/
def torsionClass {E : Type} [Field E] [NumberField E] : (n → 𝔸f E) →ₗ[𝓞 E] AdelicTorsion E n :=
  Submodule.mkQ _

end Variety

end NumberFields

/-!
## Torsion classes of adelic vectors

* `NumberFields.torsionClass_eq_iff`: two vectors have the same class exactly when their difference is
  integral at every entry.
-/

namespace NumberFields

open Matrix Variety QuotientAddGroup

variable {E n : Type} [Field E] [NumberField E] {x y : n → 𝔸f E} {h : Matrix n n (𝔸f E)}

lemma torsionClass_eq_iff : torsionClass x = torsionClass y ↔ ∀ i : n, x i - y i ∈ Ô E :=
  eq_iff_sub_mem.trans (by aesop)

@[simp]
lemma torsionClass_eq_zero : torsionClass x = 0 ↔ ∀ i : n, x i ∈ Ô E :=
  torsionClass_eq_iff.trans (by simp)

/-- Induction on torsion classes: a property of all classes `torsionClass y` holds for every element
of `AdelicTorsion E n`. -/
lemma torsionClass_induction {p : AdelicTorsion E n → Prop} :
    (∀ y : n → 𝔸f E, p (torsionClass y)) → ∀ s : AdelicTorsion E n, p s := Quot.ind

lemma exists_nsmul_adelicTorsion_eq_zero [Finite n] (s : AdelicTorsion E n) : ∃ m : ℕ, m ≠ 0 ∧ m • s = 0 := by
  induction s using torsionClass_induction with | _ y =>
    let m := minimumCommonDenominator y
    obtain ⟨hm, h_integral⟩ := minimumCommonDenominator_spec y
    exact ⟨m, hm, by simpa [← map_nsmul] using h_integral⟩

/-- `AdelicTorsion E n` is discrete: the preimage of every set under `torsionClass` is open. -/
lemma isOpen_preimage_torsionClass [Finite n] (s : Set (AdelicTorsion E n)) :
    IsOpen (torsionClass (E := E) (n := n) ⁻¹' s) :=
  -- The quotient by the open subgroup Ôⁿ is discrete, so every subset of it is open.
  (discreteTopology (isOpen_set_pi (by simp) fun _ _ ↦ isOpen_Ô)).eq_bot.le s trivial

/-- An integral matrix maps vectors of torsion class zero to vectors of torsion class zero. -/
lemma torsionClass_mulVec_eq_zero [Fintype n] (h_mem : ∀ i j : n, h i j ∈ Ô E) (hx : torsionClass x = 0) :
    torsionClass (h *ᵥ x) = 0 := by
  rw [torsionClass_eq_zero] at hx ⊢
  intro i
  simpa [mulVec, dotProduct] using sum_mem fun j _ ↦ mul_mem (h_mem i j) (hx j)

end NumberFields

section FrameLattices

open NumberField Matrix

namespace NumberFields.Variety

variable (E n : Type) [Field E] [CMBase E] [Fintype n] [DecidableEq n]

variable {E n} {V : Type} [FinComplexSpace.{0} V]

/-! ### Rational vectors, frames and lattices -/

/-- The ring homomorphism `x ↦ (Φ_v(x))_v` from `E` to the product of copies of `ℂ` over the
infinite places `v`, given by the CM type `Φ`. -/
abbrev cmEmbedding {E : Type} [Field E] [CMType E] : E →+* InfinitePlace E → ℂ := RingHom.pi Φ

variable {E : Type} [Field E] [CMType E] (β : Matrix n n E) in
/-- The action of a matrix `β` over `E` on `(E ⊗ ℝ)ⁿ`: `Φ_v(β)` at the infinite place `v`. -/
abbrev realVecAction :
    (n → InfinitePlace E → ℂ) →ₗ[InfinitePlace E → ℂ] n → InfinitePlace E → ℂ :=
  (β.map cmEmbedding).mulVecLin

/-- The additive map `Eⁿ → (∏_v ℂ)ⁿ` applying the CM embedding `x ↦ (Φ_v(x))_v` to each
coordinate. -/
@[simps!]
def toRealVectors {E : Type} [Field E] [CMType E] : (n → E) →+ n → InfinitePlace E → ℂ :=
  (cmEmbedding (E := E)).toAddMonoidHom.compLeft n

section

variable {E : Type} [Field E] [NumberField E] (g : GL n (𝔸f E))

/-- The `𝓞 E`-linear map sending `y` in `Eⁿ` to the class of the adelic vector `g⁻¹ y` in the
torsion module `(𝔸f / Ô)ⁿ`. -/
@[simps! -isSimp apply]
def frameTorsionClass : (n → E) →ₗ[𝓞 E] AdelicTorsion E n :=
  torsionClass ∘ₗ (frameCoords g).restrictScalars (𝓞 E)

end

variable {E : Type} [Field E] [CMType E] (g : GL n (𝔸f E)) (S : AddSubgroup (AdelicTorsion E n))
  (Q : RealVectors E n ≃L[ℝ] V) in
/-- The image in `V`, under the CM embedding followed by `Q`, of the group of `y` in `Eⁿ` such that
the class of `g⁻¹ y` in `(𝔸f / Ô)ⁿ` lies in `S`. -/
def classLattice : Submodule ℤ V :=
  ((S.comap (frameTorsionClass g)).map
    ((Q : RealVectors E n →+ V).comp toRealVectors)).toIntSubmodule

variable {E : Type} [Field E] [CMType E] (g : GL n (𝔸f E)) in
/-- The lattice `Eⁿ ∩ g Ôⁿ`, as an additive subgroup of `(E ⊗ ℝ)ⁿ` through the CM embedding. -/
def frameLattice : AddSubgroup (RealVectors E n) :=
  (classLattice g ⊥ (ContinuousLinearEquiv.refl ℝ (RealVectors E n))).toAddSubgroup

end NumberFields.Variety

end FrameLattices

/-!
## Lattices of rational vectors with given torsion class

Rational vectors `y ∈ Eⁿ` have a torsion class `NumberFields.Variety.frameTorsionClass g y`, the class of
`g⁻¹ y` in `(𝔸_f / Ô)ⁿ`, and an image `NumberFields.Variety.toRealVectors y` in `(E ⊗ ℝ)ⁿ` by the CM type.
-/

section PeriodLattice

open NumberField Matrix Function Submodule Set

namespace NumberFields.Variety

section

variable {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] {g : GL n (𝔸f E)}

/-! ### Torsion classes of rational vectors -/

/-- For the trivial frame `g = 1`, the vectors `y` of `Eⁿ` whose class in `(𝔸f / Ô)ⁿ` vanishes are
those with all coordinates in `𝓞 E` (the submodule `1` of `E` over `𝓞 E`). -/
lemma ker_frameTorsionClass_one : (frameTorsionClass (1 : GL n (𝔸f E))).ker = Submodule.pi ⊤ 1 := by
  -- An element of `E` that is integral at every finite place is integral.
  simp [SetLike.ext_iff, IsIntegralClosure.isIntegral_iff (A := 𝓞 E), frameTorsionClass,
    frameCoords]

/-- The coordinates `g⁻¹ y` of the rational vectors `y` are dense in `(𝔸f E)ⁿ`. -/
lemma denseRange_frameCoords : DenseRange (frameCoords g) :=
  -- `frameCoords g` is the coordinatewise map `E → 𝔸f E`, of dense range, followed by `g⁻¹`.
  (MulAction.surjective g⁻¹).denseRange.comp (.piMap fun _ ↦ denseRange_algebraMap_finAdele)
    (by fun_prop)

/-- Every class in `(𝔸f / Ô)ⁿ` is the class of `g⁻¹ y` for a rational vector `y`. -/
lemma frameTorsionClass_surjective : Surjective (frameTorsionClass g) := fun t ↦
  -- each fibre of `torsionClass` is open and nonempty, so it meets the dense range of
  -- `frameCoords g`
  denseRange_frameCoords.exists_mem_open (isOpen_preimage_torsionClass {t}) (Quot.exists_rep t)

end

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {g g' : GL n (𝔸f E)}
  {V : Type} {S : AddSubgroup (AdelicTorsion E n)} {A : Matrix n n E} {y : n → E}
  [FinComplexSpace V] {Q : RealVectors E n ≃L[ℝ] V}

/-! ### The embedding by the CM type and the lattices -/

omit [Fintype n] [DecidableEq n] in
lemma toRealVectors_injective : Injective (toRealVectors (E := E) (n := n)) :=
  (cmEmbedding (E := E)).injective.comp_left

omit [Fintype n] [DecidableEq n] in
@[simp]
lemma toRealVectors_smul (c : 𝓞 E) : toRealVectors (c • y) = cmEmbedding c.val • toRealVectors y :=
  funext fun i ↦ cmEmbedding.map_mul _ (y i)

/-- `x` lies in `classLattice g S Q` if and only if it is `Q` of the CM embedding of a rational
vector `y` whose class lies in `S`. -/
lemma mem_classLattice {x : V} :
    x ∈ classLattice g S Q ↔ ∃ y : n → E, frameTorsionClass g y ∈ S ∧ Q (toRealVectors y) = x :=
  .rfl

omit [DecidableEq n] in
@[simp↓]
lemma realVecAction_toRealVectors : realVecAction A (toRealVectors y) = toRealVectors (A *ᵥ y) :=
  (funext (cmEmbedding.map_mulVec _ _)).symm

/-- If `g'⁻¹ A g` is integral, then `A` maps the lattice `Eⁿ ∩ g Ôⁿ` into `Eⁿ ∩ g' Ôⁿ`. -/
lemma realVecAction_mem_frameLattice {P : RealVectors E n}
    (h_int : ∀ i j : n,
      ((g'⁻¹ : GL n (𝔸f E)) * A.map (algebraMap E (𝔸f E)) * (g : Matrix n n (𝔸f E))) i j ∈ Ô E)
    (hP : P ∈ frameLattice g) :
    realVecAction A P ∈ frameLattice g' := by
  -- `P` is the CM embedding of a rational vector `y` with `g⁻¹ y` integral.
  obtain ⟨y, hy, rfl⟩ : ∃ y : n → E,
      frameTorsionClass g y ∈ (⊥ : AddSubgroup (AdelicTorsion E n)) ∧ toRealVectors y = P := hP
  have hy_zero : torsionClass (frameCoords g y) = 0 := by simpa [frameTorsionClass_apply] using hy
  -- The coordinates of `A *ᵥ y` in the frame `g'` are the integral matrix of `h_int` applied to
  -- the coordinates of `y` in the frame `g`.
  have hAy : frameTorsionClass g' (A *ᵥ y) ∈ (⊥ : AddSubgroup (AdelicTorsion E n)) := by
    simpa [frameTorsionClass, frameCoords, LinearMap.compLeft, comp_def, RingHom.map_mulVec] using
      torsionClass_mulVec_eq_zero h_int hy_zero
  exact ⟨A *ᵥ y, hAy, realVecAction_toRealVectors.symm⟩

omit [DecidableEq n] in
@[simp]
lemma map_cmEmbedding_mulVec_apply (w : n → InfinitePlace E → ℂ) (i : n) (v : InfinitePlace E) :
    (A.map cmEmbedding *ᵥ w) i v = (A.map (Φ v) *ᵥ fun j : n ↦ w j v) i :=
  Finset.sum_apply v Finset.univ fun j : n ↦ A.map cmEmbedding i j * w j

omit [Fintype n] [DecidableEq n] in
/-- The image of `Eⁿ` under the CM embedding is dense in `(E ⊗ ℝ)ⁿ`. -/
lemma denseRange_toRealVectors : DenseRange (toRealVectors (E := E) (n := n)) :=
  .piMap fun _ ↦ denseRange_Φ

/-- The lattice `classLattice g ⊥ Q` of rational vectors `y` with `g⁻¹ y` integral is discrete in
`V`. -/
instance : DiscreteTopology (classLattice g ⊥ Q) := by
  -- A compact set `K` holds finitely many lattice points: they come from rational vectors in the
  -- compact adelic set `Q⁻¹ K × g Ô ^ n`, and the rational vectors form a lattice
  -- (`isCovolOneLattice_ratVectors`).
  refine continuous_subtype_val.discrete_of_tendsto_cofinite_cocompact
    (tendsto_cofinite_cocompact_iff.mpr fun K hK ↦ ?_)
  let f (p : V × (n → 𝔸f E)) (i : n) : (InfinitePlace E → ℂ) × 𝔸f E :=
    (Q.symm p.fst i, ((g : Matrix n n (𝔸f E)) *ᵥ p.snd) i)
  have h_compact : IsCompact (f '' K ×ˢ {x : n → 𝔸f E | ∀ i : n, x i ∈ Ô E}) :=
    (hK.prod (isCompact_pi_infinite fun _ : n ↦ isCompact_Ô)).image_of_continuous _
  refine isCovolOneLattice_ratVectors.finite_preimage h_compact
    |>.image (fun y : n → E ↦ Q (toRealVectors y)) |>.preimage injOn_subtype_val |>.subset ?_
  rintro ⟨_, y, hy, rfl⟩ hy_mem
  -- `y` comes from the pair `(Q y, g⁻¹ y)` of the compact set, since `g⁻¹ y` is integral.
  have h_image : f (Q (toRealVectors y), frameCoords g y) =
      (toAdele (E := E)).toAddMonoidHom.compLeft n y := by
    aesop (add simp frameCoords)
  exact ⟨y, ⟨(Q (toRealVectors y), frameCoords g y), ⟨hy_mem, torsionClass_eq_zero.mp hy⟩, h_image⟩,
    rfl⟩

/-- A discrete `classLattice g S Q` is a full lattice in `V`: it spans `V` over `ℝ`. -/
instance [DiscreteTopology (classLattice g S Q)] : IsZLattice ℝ (classLattice g S Q) := by
  -- The real span is closed, so it is enough to reach the dense set of rational points; each has
  -- a nonzero multiple in the lattice, since its class is torsion. The `w` with `Q w` in the
  -- real span form the preimage of a finite-dimensional subspace, hence a closed set.
  have h_closed : IsClosed ((span ℝ (classLattice g S Q : Set V)).comap
      (Q : RealVectors E n →ₗ[ℝ] V) : Set (RealVectors E n)) :=
    Submodule.closed_of_finiteDimensional _
  refine ⟨eq_top_iff'.mpr (Q.surjective.forall.mpr
    (isClosed_property denseRange_toRealVectors h_closed fun y ↦ ?_))⟩
  obtain ⟨m, hm, hy⟩ := exists_nsmul_adelicTorsion_eq_zero (frameTorsionClass g y)
  -- `m y` is a lattice vector, and `Q (m y) = m Q y`
  have h_class : frameTorsionClass g (m • y) ∈ S := by simp only [map_nsmul, hy, zero_mem]
  have h_image : ((Q : RealVectors E n →+ V).comp toRealVectors) (m • y) =
      (m : ℝ) • Q (toRealVectors y) := by
    simp [map_nsmul, Nat.cast_smul_eq_nsmul, -nsmul_eq_mul]
  exact (smul_mem_iff (span ℝ (classLattice g S Q : Set V)) (Nat.cast_ne_zero.mpr hm)).mp
    (subset_span ⟨m • y, h_class, h_image⟩)

end NumberFields.Variety

end PeriodLattice

section TorsionMatrix

open Set Matrix NumberField Pointwise

variable {E n : Type} [Field E] [NumberField E] [Fintype n] (φ : (n → E) →ₗ[𝓞 E] AdelicTorsion E n)

/-- An `𝓞 E`-linear map `φ` from `Eⁿ` to the torsion module `(𝔸f / Ô)ⁿ` is given by a matrix
`h` of finite adeles: `φ y` is the class of `h y`. Here `frameCoords 1 y` is `y` as an adelic
vector. -/
lemma NumberFields.Variety.exists_matrix_torsionClass_eq [DecidableEq n] :
    ∃ h : Matrix n n (𝔸f E), ∀ y : n → E, torsionClass (h *ᵥ frameCoords 1 y) = φ y := by
  -- Column `j` of the matrix is an adelic vector `a` with
  -- `torsionClass (x • a) = φ (Pi.single j x)` for all `x`. It is found by compactness: these are
  -- closed conditions on a compact set, and any finitely many of them can be met by clearing
  -- denominators.
  have h_lift (j : n) (x : E) : ∃ a : n → 𝔸f E, torsionClass a = φ (Pi.single j x) :=
    Quot.exists_rep _
  choose r hr using h_lift
  -- `x ↦ torsionClass (r j x)` is `𝓞 E`-linear
  have h_smul (j : n) (c : 𝓞 E) (y : E) :
      torsionClass (c • r j y) = torsionClass (r j (c • y)) := by
    rw [map_smul, hr, hr, ← map_smul, ← Pi.single_smul]
  have h_column (j : n) :
      ∃ a : n → 𝔸f E, ∀ x : E, torsionClass (x • a) = torsionClass (r j x) := by
    -- the condition on `a` for one `x`
    let T (x : E) : Set (n → 𝔸f E) := {a | torsionClass (x • a) = torsionClass (r j x)}
    -- The compact set `C` is the coset of `r j 1` modulo the integral vectors.
    let C : Set (n → 𝔸f E) := r j 1 +ᵥ {x : n → 𝔸f E | ∀ i : n, x i ∈ Ô E}
    have h_compact : IsCompact C :=
      (isCompact_pi_infinite fun _ : n ↦ isCompact_Ô (E := E)).vadd (r j 1)
    -- the complement of `T x` is the preimage under `a ↦ x • a` of the other classes, an open set
    have h_closed (x : E) : IsClosed (T x) := isOpen_compl_iff.mp <|
      (isOpen_preimage_torsionClass {torsionClass (r j x)}ᶜ).preimage (by fun_prop)
    have h_finite (u : Finset E) : (C ∩ ⋂ x ∈ u, T x).Nonempty := by
      -- For a common denominator `m` of the finite set `u`, take `m • r j m⁻¹`.
      obtain ⟨m, hm⟩ :=
        IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 E)) u fun x : E ↦ x
      let v : n → 𝔸f E := (m : 𝓞 E) • r j ((m : 𝓞 E) : E)⁻¹
      have h_coset : torsionClass v = torsionClass (r j 1) := by simp [v, h_smul, Algebra.smul_def]
      have h_cond (x : E) (hx : x ∈ u) : torsionClass (x • v) = torsionClass (r j x) := by
        obtain ⟨b, hb⟩ : ∃ b : 𝓞 E, algebraMap (𝓞 E) E b = (m : 𝓞 E) • x := hm x hx
        -- `x • m = b` is integral, so the left side is the class of `r j (b • m⁻¹) = r j x`
        rw [smul_comm, ← smul_assoc, ← hb, algebraMap_smul, h_smul]
        simp [hb, Algebra.smul_def, ← division_def]
      exact ⟨v, ⟨v - r j 1, fun i ↦ torsionClass_eq_iff.mp h_coset i, add_sub_cancel (r j 1) v⟩,
        mem_biInter h_cond⟩
    obtain ⟨a, -, ha⟩ := h_compact.inter_iInter_nonempty T h_closed h_finite
    exact ⟨a, mem_iInter.mp ha⟩
  choose a ha using h_column
  refine ⟨aᵀ, fun y ↦ ?_⟩
  -- `aᵀ` applied to `y` is `∑ j, y j • a j`; expand `y` in the standard basis.
  calc torsionClass (aᵀ *ᵥ frameCoords 1 y) = ∑ j : n, torsionClass (y j • a j) := by
        simp [← map_sum, mulVec_eq_sum, frameCoords, transpose_transpose a]
    _ = ∑ j : n, φ (Pi.single j (y j)) := by simp only [ha, hr]
    _ = φ y := by rw [← map_sum φ, Finset.univ_sum_single]

end TorsionMatrix

end
