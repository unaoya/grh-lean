module

public import GaloisRepresentations.Existence.General.Geometry.GaloisCovers
public import GaloisRepresentations.Existence.Shimura.ThetaNormality.SerreSaturation
public import GaloisRepresentations.Existence.Shimura.HeckeTower.Model
public import GaloisRepresentations.Existence.Shimura.ThetaFamilies.TorusModel
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELPeriodData
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.TorsionLattices
public import GaloisRepresentations.Existence.Shimura.IntegralModel.ArcModelRigidity
public import GaloisRepresentations.Existence.General.Geometry.LineBundles
public import GaloisRepresentations.Existence.General.Geometry.PicardGroup
public import GaloisRepresentations.Existence.Shimura.ThetaFamilies.AnalyticThetaFamilies
public import GaloisRepresentations.Existence.Shimura.ThetaFamilies.BallModel

/-!
# The universal theta family and its points

Construct the universal family and its fibre powers and identify points carrying linear data.

## Relation to the literature

Source: variant of known. D. Mumford, *On the equations defining abelian varieties I* (1966), §§1–2. Spanning by theta sections is used here on pullbacks of geometric fibres to local rings.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

/-! ## The universal family, its fibre powers and points of linear data -/

namespace Existence

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory NumberField
  Variety ThetaFamily Submodule Matrix ThetaObject Obj Over Fintype nonZeroDivisors TorusModel
  ValuativeArc ThetaTori ModuliPoint Function

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMBase E]

open AutomorphicForm.Variety ClassField.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety UnitaryGroups.Variety in
/-- A universal object for the PEL data D: a theta family 𝒜 → S with S projective and smooth of
relative dimension n - 1 over R, where n = `card D.Index`, and a dense set of complex points of S
whose fibres are uniformised by tori. The points are indexed by pairs a = (f, b) of an analytic
family of tori f and a parameter b; the uniformisations are holomorphic in b on the domain
`f.domain` of f. -/
structure Variety.UniversalFamily (D : PEL E) (R : Subalgebra (𝓞 E) E) where
  /-- The ring `R` is a Dedekind domain. -/
  isDedekindDomain : IsDedekindDomain R
  /-- The base S, a scheme over Spec R. -/
  base : Over (Spec ⟨R⟩)
  /-- The theta family: an abelian scheme 𝒜 = `family.total` over the base S = `base.left`. -/
  family : ThetaFamily D base.left (base.hom ≫ specMap (algebraMap (𝓞 E) R))
  /-- S is projective over `R`. -/
  hasProjEmbedding : HasProjEmbedding base.hom
  /-- S is smooth over `R` of relative dimension n - 1, where n is `card D.Index`. -/
  smooth : SmoothOfRelativeDimension (card D.Index - 1) base.hom
  /-- The complex point of S attached to a pair (f, b) of an analytic family `f` and a parameter
  `b`. -/
  obj : AnalyticFamily D × BallBase D.Index → (specOver R ℂ ⟶ base)
  /-- The fibre over `obj a` is modelled on the torus of the family `a.1` at the parameter `a.2`. -/
  model (a : AnalyticFamily D × BallBase D.Index) :
    TorusModel (X := family) (obj a).left (a.1.torus a.2).toPeriodMap
  /-- The uniformisations give complex points of 𝒜 that are holomorphic in `(b, z)`, for `b` in the
  domain of the family. -/
  holomorphic (f : AnalyticFamily D) : ∀ b ∈ f.domain, ∀ z : BallFibre E D.Index,
    HolomorphicAt
      (fun q ↦
        atGeneric (model (f, q.1)).uniformisation.expMap q.2 ≫ (toFamily (obj (f, q.1)).left).left)
      (b, z)
  /-- The points `obj a` are dense in S. -/
  dense : IsDenseFamily (obj · |>.left)

attribute [instance] UniversalFamily.hasProjEmbedding

variable {D : PEL E} {R : Subalgebra (𝓞 E) E} {κ : Sort _} {ν : ℕ} [Finite κ]
  {T Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {O : Type} [CommRing O] [ValuativeArc O] {U : UniversalFamily D R} {𝔪 : (𝓞 E)⁰}
  {y : ThetaObject X T} {Q : κ → (𝟙_ (Over T) ⟶ y.groupScheme)} {a : ModuliPoint E D.Index ν}

/-- Finite products exist in `Over S`: a diagram indexed by the finite discrete category of κ has a
limit. -/
instance {S : Scheme} {F : Discrete κ ⥤ Over S} : HasLimit F := inferInstance

/-! ### Fibre powers and the points of linear data -/

/-- For a finite set κ, the κ-fold fibre power of the abelian scheme `X.total` over its base, as a
scheme over the base. -/
abbrev ThetaFamily.fibrePower (κ : Type) [Finite.{1} κ] : Over Z := ∏ᶜ fun _ : κ ↦ X.total

/-- For i in κ, the i-th projection from the κ-fold fibre power of `X.total` to `X.total`, as a
morphism of underlying schemes. -/
abbrev ThetaFamily.proj (i : κ) : (∏ᶜ fun (_ : κ) ↦ X.total).left ⟶ X.total.left :=
  (Pi.π _ i : X.fibrePower κ ⟶ X.total).left

/-- Let y be an object of the family X over T, and Q i, for i in κ, sections of its group scheme
`y.groupScheme` over T. This is the T-point of the κ-fold fibre power of `X.total` whose i-th factor
is the section Q i followed by the map of y to the family. -/
def ThetaObject.pointOf (y : ThetaObject X T) (Q : κ → (𝟙_ (Over T) ⟶ y.groupScheme)) :
    T ⟶ (X.fibrePower κ).left :=
  (Pi.lift fun i ↦ y.isGroupBaseChange.pointEquiv (Q i)).left

/-- Let a = (x, ℓ, P) be a point at infinite level with ν marked vectors, and t an O-point, over the
arc O, of the fibre power of `X.total` with one factor for each non-zero 𝔪-torsion class and one for
each marked vector. `IsPointOf 𝔪 a t` says that t is the point of an object over O that has a torus
model (`TorusModel`) on a period map for the frame x and the reflection ℓ: its factors are the
torsion points of the model at the non-zero 𝔪-torsion classes and the images of the vectors P i. -/
@[mk_iff]
inductive ThetaFamily.IsPointOf (𝔪 : (𝓞 E)⁰) (a : ModuliPoint E D.Index ν)
    (t : Spec ⟨O⟩ ⟶ (X.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left) : Prop
  /-- Builds `ThetaFamily.IsPointOf` from a torus model `m` of an object `x` over the arc on a
  period map `Y` for `a.frame` and `a.reflection`. It requires a proof that `t` is the point of `x`
  given by the torsion points of `m.fullStructure` and the images under `m.π` of the vectors
  `a.markedPoint`. -/
  | mk {x : ThetaObject X (Spec (CommRingCat.of O))} {V : Type} [FinComplexSpace V]
      {Y : PeriodMap D a.frame a.reflection V} (m : TorusModel x Y)
      (h : t = x.pointOf ((fun s : NonzeroTorsion 𝔪 D.Index ↦ m.fullStructure.torsionPoint s.val) ⊕ᵥ
        (fun i : Fin ν ↦ m.π (a.markedPoint i))))

/-- The point `y.pointOf Q` lies over the base point of y. -/
@[reassoc (attr := simp)]
lemma ThetaObject.pointOf_hom : y.pointOf Q ≫ hom (fibrePower κ) = y := by simp [pointOf]

/-- The i-th factor of `y.pointOf Q` is the section Q i followed by the map of y to the family. -/
@[reassoc (attr := simp)]
lemma ThetaObject.pointOf_proj (i : κ) : y.pointOf Q ≫ proj i = (Q i).left ≫ y.toFamily.left :=
  congrArg Hom.left (Pi.lift_comp_π _ i)

open AutomorphicForm.Variety ClassField.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety UnitaryGroups.Variety in
/-- For every point a at infinite level there is a complex point t over R of the fibre power of the
family that is the point of a with its 𝔪-torsion (`Existence.ThetaFamily.IsPointOf`). -/
lemma Variety.UniversalFamily.exists_isPointOf (U : UniversalFamily D R) (𝔪 : (𝓞 E)⁰)
    (a : ModuliPoint E D.Index ν) :
    ∃ t :
          specOver R ℂ ⟶
            (Over.map U.base.hom) (U.family.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)),
      U.family.IsPointOf 𝔪 a t.left := by
  -- The point a is the member at the parameter 0 of some analytic family f, and the universal
  -- family carries a model of the fibre at (f, 0).
  obtain ⟨f, hf⟩ := exists_isBallFamily a
  rw [← hf.ballPoint_zero]
  exact ⟨homMk _, U.model (f, 0), rfl⟩

open AutomorphicForm.Variety ClassField.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety UnitaryGroups.Variety in
/-- For a point a = (x, ℓ, P) at infinite level, a chosen complex point over R of the fibre power of
the family that is the point of a with its 𝔪-torsion (`Existence.ThetaFamily.IsPointOf`): an object
modelled on (x, ℓ), with its non-zero 𝔪-torsion points and the images of the vectors P i. -/
def Variety.UniversalFamily.datumPoint (𝔪 : (𝓞 E)⁰) (a : ModuliPoint E D.Index ν) :
    specOver R ℂ ⟶ (Over.map U.base.hom) (U.family.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)) :=
  (U.exists_isPointOf 𝔪 a).choose

/-- Two T-points of the κ-fold fibre power of `X.total` are equal if and only if they have the same
image in the base Z and the same projection to `X.total` for every i in κ. -/
lemma fibrePower_ext_iff {t t' : T ⟶ (X.fibrePower κ).left} :
    t = t' ↔
      t ≫ (X.fibrePower κ).hom = t' ≫ (X.fibrePower κ).hom ∧ ∀ i : κ, t ≫ proj i = t' ≫ proj i := by
  refine ⟨fun h ↦ by simp [h], ?_⟩
  rintro ⟨h_hom, h_proj⟩
  -- Maps with the same base point are maps over the base into a product, which agree when all
  -- their projections agree.
  have h_over :
      (homMk t h_hom : Over.mk (t' ≫ (X.fibrePower κ).hom) ⟶ X.fibrePower κ) = homMk t' :=
    Pi.hom_ext _ _ fun i ↦ OverMorphism.ext (by simpa using h_proj i)
  exact congrArg (fun f ↦ f.left) h_over

variable {t : Spec ⟨O⟩ ⟶ (X.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left}
  {b : ModuliPoint E D.Index ν} {J : Sort _} [Finite J] {γ : J → (𝓞 E)⁰ × GUPlus E D.Index}
  {s : Spec (CommRingCat.of ℂ) ⟶ (X.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left}
  {u : Spec (CommRingCat.of ℂ) ⟶ (U.family.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left}

/-- Let t be an O-point of the fibre power of `X.total` over the arc O. If its generic point
`genericPt ≫ t` is the point of a with its 𝔪-torsion (`Existence.ThetaFamily.IsPointOf`), then so is t. -/
lemma ThetaFamily.IsPointOf.of_generic (h_generic : IsPointOf 𝔪 a (genericPt ≫ t)) :
    IsPointOf 𝔪 a t := by
  -- The object `x` behind the generic point is the generic fibre of the object `t ≫ hom _` over
  -- the arc, so its model extends.
  obtain @⟨x, V, hV, Y, m, h_pt⟩ := h_generic
  have h_gen : x.IsPullbackAlong genericPt (t ≫ hom _) := ((reassoc_of% h_pt) _).trans pointOf_hom
  obtain ⟨m', hm'⟩ : ∃ m' : TorusModel (t ≫ hom _) Y, ∀ w : RealVectors E D.Index,
      genericPt ≫ (m'.π w).left = (m.π w).left ≫ h_gen.schemeMap.left :=
    m.exists_torusModel_of_isPullbackAlong h_gen
  -- Two maps from the arc over the base into a separated scheme that agree at the generic
  -- point are equal.
  refine ⟨m', ext_of_isDominant_of_isSeparated (hom _) (by simp) genericPt ?_⟩
  -- Compare the base points and then each factor; torsion sections are values of `π` by
  -- definition, so `hm'` covers both kinds of factor.
  refine fibrePower_ext_iff.mpr ⟨by simp, ?_⟩
  rintro (s | i) <;> simp [h_pt, reassoc_of% hm', h_gen.comp_toFamily, fullStructure, ← π.eq_1]

/-- A matrix over the finite adeles that sends every vector with entries in Ô to a vector with
entries in Ô has its entries in Ô. Vectors with entries in Ô are those whose class in the torsion
module (𝔸f / Ô)ⁿ is zero. -/
lemma mem_Ô_of_torsionClass_mulVec_eq_zero {n : Type} [Fintype n]
    {l : Matrix n n (𝔸f E)}
    (h_zero : ∀ y : n → 𝔸f E, torsionClass y = 0 → torsionClass (l *ᵥ y) = 0) (i j : n) :
    l i j ∈ Ô E := by
  classical
  -- Apply `l` to the `j`-th standard basis vector.
  simpa using torsionClass_eq_zero.mp (h_zero (Pi.single j 1)
    (torsionClass_eq_zero.mpr fun k ↦ by simp [Pi.single_apply, ite_mem])) i

/-- Let `k` be an adelic similitude (a member of `GU`) with integral entries and integral inverse,
and `𝔞` a non-zero integer of E. If `k` fixes the class in (𝔸f / Ô)ⁿ of every vector whose class is
killed by `𝔞`, then `k` is congruent to 1 modulo `𝔞`: it lies in the level group `levelGU n 𝔞`. -/
lemma mem_levelGU_of_torsionClass_mulVec_eq {n : Type} [Fintype n] [DecidableEq n]
    {k : GL n (𝔸f E)} {𝔞 : 𝓞 E} (h𝔞 : 𝔞 ≠ 0) (h_sim : k ∈ GU E n) (h_int : k ∈ intGL n (Ô E))
    (h_fix : ∀ y : n → 𝔸f E, 𝔞 • torsionClass y = 0 → torsionClass (k.val *ᵥ y) = torsionClass y) :
    k ∈ levelGU n 𝔞 := by
  refine ⟨h_sim, h_int, fun i j ↦ mem_span_singleton_iff_exists_mul.mpr ?_⟩
  -- Test `h_fix` on the vector `y = 𝔞⁻¹ e_j`, whose class is killed by `𝔞`: the difference
  -- `k y - y = 𝔞⁻¹ (k - 1) e_j` is integral.
  let y : n → 𝔸f E := Pi.single j ((isUnit_algebraMap_finAdele h𝔞).unit⁻¹ : (𝔸f E)ˣ)
  have hy : 𝔞 • torsionClass y = 0 := by
    rw [← map_smul, torsionClass_eq_zero]
    simp [y, ite_mem, Algebra.smul_def, Pi.single_apply]
  refine ⟨(k.val *ᵥ y) i - y i, torsionClass_eq_iff.mp (h_fix y hy) i, ?_⟩
  simp [y, mul_sub, mul_left_comm, Matrix.one_apply, Pi.single_apply]

/-- A matrix `k` in the level group `levelGU n 𝔞`, congruent to 1 modulo `𝔞`, fixes the class in
(𝔸f / Ô)ⁿ of every vector whose class is killed by `𝔞`. -/
lemma torsionClass_mulVec_eq_of_mem_levelGU {n : Type} [Fintype n] [DecidableEq n]
    {k : GL n (𝔸f E)} {𝔞 : 𝓞 E} (hk : k ∈ levelGU n 𝔞) {y : n → 𝔸f E}
    (hy : 𝔞 • torsionClass y = 0) :
    torsionClass (k.val *ᵥ y) = torsionClass y := by
  obtain ⟨-, -, hk_cong⟩ := hk
  -- Write `k = 𝔞 • M + 1` with `M` integral; then `k y = M (𝔞 • y) + y`, and `𝔞 • y` is integral.
  have h_entry : ∀ i j : n, ∃ c ∈ Ô E, (k.val - 1) i j = algebraMap (𝓞 E) (𝔸f E) 𝔞 * c :=
    fun i j ↦ mem_span_singleton_iff_exists_mul.mp (hk_cong i j)
  choose M hM_int hM_eq using h_entry
  have hk_eq : k.val = 𝔞 • Matrix.of M + 1 := eq_add_of_sub_eq (Matrix.ext hM_eq)
  have hy_int : torsionClass (𝔞 • y) = 0 := by rwa [map_smul]
  rw [hk_eq, add_mulVec, smul_mulVec, ← mulVec_smul, map_add,
    torsionClass_mulVec_eq_zero (h := Matrix.of M) hM_int hy_int, zero_add, one_mulVec]

/-- The polarisation form of the PEL data D determines its matrix: matrices β, β' over E with the
same polarisation form are equal. The proof compares the forms on the vectors c eⱼ and (ξ⁻¹)* eᵢ,
and uses that the trace form of E is non-degenerate and that ξ ≠ 0. -/
lemma eq_of_polarisationForm_eq {β β' : Matrix D.Index D.Index E}
    (h_form : ∀ y w : RealVectors E D.Index,
      polarisationForm D β y w = polarisationForm D β' y w) :
    β = β' := by
  have hξ : D.ξ ≠ 0 := fun hξ_zero ↦ by
    simpa [hξ_zero] using D.xi_im_pos_and_re_eq_zero v₀
  ext i j
  refine sub_eq_zero.mp ((traceForm_nondegenerate ℚ E).1 (β i j - β' i j) fun c ↦ ?_)
  simpa [hξ, mul_assoc, mul_comm c, sub_eq_zero] using
    h_form (toRealVectors (Pi.single j c)) (toRealVectors (Pi.single i (star D.ξ⁻¹)))

/-- One direction of `Existence.ThetaFamily.IsPointOf.eq_iff`: if z in GL_n(E) is an isomorphism of level
K(𝔑) ∩ K(𝔪) from a to b (`b.frame⁻¹ * toFinGL z * a.frame` in both level groups, `ratConj z` taking
a's reflection to b's, `m'.π` equal on z·(a.markedPoint i) and b.markedPoint i) for the torus models
m of x and m' of x', then x = x' and the two models give the same points of the family at the
𝔪-torsion classes and at the marked vectors. -/
lemma ThetaObject.TorusModel.eq_and_comp_toFamily_eq_of_mem_levelGU
    {x x' : ThetaObject X (Spec (CommRingCat.of ℂ))} {V V' : Type} [FinComplexSpace V]
    [FinComplexSpace V'] {Y : PeriodMap D a.frame a.reflection V}
    {Y' : PeriodMap D b.frame b.reflection V'} (m : TorusModel x Y) (m' : TorusModel x' Y')
    {z : GL D.Index E} (h𝔑 : b.frame⁻¹ * toFinGL z * a.frame ∈ levelGU D.Index D.level)
    (h𝔪 : b.frame⁻¹ * toFinGL z * a.frame ∈ levelGU D.Index 𝔪)
      (hz : ratConj z a.reflection = b.reflection)
    (hP : ∀ i : Fin ν, m'.π (realVecAction z (a.markedPoint i)) = m'.π (b.markedPoint i)) :
    x = x' ∧
      (∀ s : AdelicTorsion E D.Index, (𝔪 : 𝓞 E) • s = 0 →
        (m.fullStructure.torsionPoint s).left ≫ x.toFamily.left =
          (m'.fullStructure.torsionPoint s).left ≫ x'.toFamily.left) ∧
      ∀ i : Fin ν,
        (m.π (a.markedPoint i)).left ≫ x.toFamily.left = (m'.π (b.markedPoint i)).left ≫
          x'.toFamily.left := by
  -- An isomorphism z of level K(𝔑) gives a map ψ of multiplier 1 that acts on torsion classes by
  -- the matrix `b.frame⁻¹ z a.frame`.
  have ⟨_, hk_intGL, _⟩ := h𝔑
  obtain ⟨h_base, ψ, hψ_isog, hψ_lin, h_cls, h_ev, hπ⟩ :=
    exists_isogeny z hz m m' rfl hk_intGL.isIntMatrix (levelGU.isScalarFrame_inv_one h𝔑)
  -- A matrix congruent to 1 modulo 𝔞 acts trivially on the 𝔞-torsion.
  have h_tors {𝔞 : 𝓞 E} (hk : b.frame⁻¹ * toFinGL z * a.frame ∈ levelGU D.Index 𝔞) :
      ∀ s ∈ torsionBy (𝓞 E) (AdelicTorsion E D.Index) 𝔞,
        m.fullStructure.torsionPoint s ≫ ψ = m'.fullStructure.torsionPoint s := by
    rintro ⟨y⟩ (hy : 𝔞 • torsionClass y = 0)
    change m.fullStructure.torsionPoint (torsionClass y) ≫ ψ =
      m'.fullStructure.torsionPoint (torsionClass y)
    rw [h_ev, torsionClass_mulVec_eq_of_mem_levelGU hk hy]
  -- ψ respects the pairing (its multiplier is 1) and the level points, so by rigidity it lies
  -- over the family.
  have h_pair : ∀ ⦃S : Over (Spec (CommRingCat.of ℂ))⦄ (y w : S ⟶ x.groupScheme),
      x.lineBundle.picClass.pairing y w = x'.lineBundle.picClass.pairing (y ≫ ψ) (w ≫ ψ) := by
    simp [← pairing_comp, h_cls]
  have h_level_pts : ∀ l : D.levelTorsion, x.levelPoints l ≫ ψ = x'.levelPoints l := fun l ↦ by
    rw [m.fullStructure.levelPoints_eq, m'.fullStructure.levelPoints_eq, h_tors h𝔑 _ l.prop]
  obtain ⟨hx, hp⟩ : x = x' ∧ ψ.left ≫ x'.toFamily.left = x.toFamily.left :=
    (m.hasSpanningCoords_of_specMap_comp_eq (RingHom.id ℂ)
      (by simp [specMap])).eq_and_comp_toFamily_eq_of_hom (Category.id_comp _)
      h_base.symm ψ h_pair h_level_pts
  -- The torsion points and the marked points of the two models now agree in the family.
  exact ⟨hx, fun s hs ↦ by rw [← hp, ← comp_left_assoc, h_tors h𝔪 s hs],
    fun i ↦ by rw [← hp, ← comp_left_assoc, hπ, hP]⟩

/-- Let s and u be complex points of the fibre power of `X.total` that are the points of a and of b
with their 𝔪-torsion (`Existence.ThetaFamily.IsPointOf`). Then s = u exactly when some z in GL_n(E) is an
isomorphism from a to b at level K(𝔑) ∩ K(𝔪), where 𝔑 is the level of D. -/
lemma ThetaFamily.IsPointOf.eq_iff
    {u : Spec (CommRingCat.of ℂ) ⟶ (X.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left}
    (hs : X.IsPointOf 𝔪 a s) (hu : X.IsPointOf 𝔪 b u) :
    s = u ↔ ∃ z : GL D.Index E, a.IsLevelIso (levelGU D.Index D.level ⊓ levelGU D.Index 𝔪) z b := by
  classical
  -- Both directions translate between maps of modelled objects and rational matrices: a matrix z
  -- comes from the identity map (`exists_matrix_of_hom`), and conversely z gives a map that lies
  -- over the family (`eq_and_comp_toFamily_eq_of_mem_levelGU`).
  -- The level of z is read off from the action of `b.frame⁻¹ * toFinGL z * a.frame` on torsion
  -- classes.
  obtain @⟨x, V, hV, Y, m, rfl⟩ := hs
  obtain @⟨x', V', hV', Y', m', rfl⟩ := hu
  have h_lat (w : RealVectors E D.Index) :
    w ∈ frameLattice b.frame ↔ Y'.realEquiv w ∈ m'.uniformisation.lattice := by
    simp [m'.lattice_eq, mem_classLattice, frameLattice]
  -- s = u says: same base point, same points at the non-zero 𝔪-torsion classes, same marked
  -- points; the level condition says: two level groups, the reflection, the marked points.
  suffices h_iff :
      (x = x' ∧
        (∀ s : AdelicTorsion E D.Index, (𝔪 : 𝓞 E) • s = 0 → s ≠ 0 →
          (m.fullStructure.torsionPoint s).left ≫ x.toFamily.left =
            (m'.fullStructure.torsionPoint s).left ≫ x'.toFamily.left) ∧
        ∀ i : Fin ν,
          (m.π (a.markedPoint i)).left ≫ x.toFamily.left = (m'.π (b.markedPoint i)).left ≫
            x'.toFamily.left) ↔
      ∃ z : GL D.Index E,
        (b.frame⁻¹ * toFinGL z * a.frame ∈ levelGU D.Index D.level ∧
          b.frame⁻¹ * toFinGL z * a.frame ∈ levelGU D.Index 𝔪) ∧
        ratConj z a.reflection = b.reflection ∧
        ∀ i : Fin ν, m'.π (realVecAction z (a.markedPoint i)) = m'.π (b.markedPoint i) by
    simpa [h_lat, ← π.eq_1, fibrePower_ext_iff, isLevelIso_iff, sub_eq_zero] using h_iff
  constructor
  · rintro ⟨rfl, h_tor, hP⟩
    -- A section of the object is determined by its image in the family.
    have p_inj : Injective fun s : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x.groupScheme ↦
        s.left ≫ x.toFamily.left :=
      (Over.forget _).map_injective.comp
        (x.isGroupBaseChange.pointEquiv (T := 𝟙_ (Over (Spec (CommRingCat.of ℂ))))).injective
    -- The identity of the object is induced by a rational matrix z.
    obtain ⟨z, hz_π, hz_form, hz⟩ :=
      m.exists_matrix_of_hom m' (𝟙 x.groupScheme) (hψ := ⟨by simp⟩) one_ne_zero (by simp)
    set k : GL D.Index (𝔸f E) := b.frame⁻¹ * toFinGL z * a.frame
    have hz_tor (y : D.Index → 𝔸f E) :
        m.fullStructure.torsionPoint (torsionClass y) =
          m'.fullStructure.torsionPoint (torsionClass (k.val *ᵥ y)) := by
      simpa [k] using m.torsionPoint_comp m' hz_π y
    -- Equal forms have equal matrices, so k is a similitude: `a.frame` is a frame for
    -- `Y.formMatrix = zᴴ Y'.formMatrix z`, and `b.frame` one for `Y'.formMatrix`.
    have hβ : Y.formMatrix = z.valᴴ * Y'.formMatrix * z :=
      eq_of_polarisationForm_eq fun y w ↦ by simpa using hz_form y w
    have h_sim : k ∈ GU E D.Index := by
      refine ⟨(1 : ℚ), one_pos, ?_⟩
      have h_bx_k : b.frame * k = toFinGL z * a.frame := by simp [k, mul_assoc]
      rw [Rat.cast_one, ← Y'.isFrameFor.mul_iff, one_smul, h_bx_k, ← IsFrameFor.conj_iff, ← hβ]
      exact Y.isFrameFor
    -- `k` and its inverse send integral vectors to integral vectors, so they are integral.
    have h_int : k ∈ intGL D.Index (Ô E) := mem_intGL.mpr
      ⟨mem_Ô_of_torsionClass_mulVec_eq_zero fun y hy ↦
        m'.fullStructure.injective (by simp [← hz_tor, hy]),
      mem_Ô_of_torsionClass_mulVec_eq_zero fun y hy ↦
        m.fullStructure.injective (by simp [hz_tor, hy])⟩
    -- If the two models agree on the 𝔞-torsion, k fixes every class killed by 𝔞, so it is
    -- congruent to 1 modulo 𝔞.
    have h_level {𝔞 : 𝓞 E} (h𝔞 : 𝔞 ≠ 0)
        (h_ev : ∀ s : AdelicTorsion E D.Index, 𝔞 • s = 0 →
          m.fullStructure.torsionPoint s = m'.fullStructure.torsionPoint s) :
        k ∈ levelGU D.Index 𝔞 :=
      mem_levelGU_of_torsionClass_mulVec_eq h𝔞 h_sim h_int fun y hy ↦
        m'.fullStructure.injective ((hz_tor y).symm.trans (h_ev _ hy))
    refine ⟨z, ⟨h_level D.level_ne_zero fun s hs ↦ ?_, h_level (by simp) fun s hs ↦ ?_⟩, hz,
      fun i ↦ ?_⟩
    -- On the 𝔑-torsion both models extend the level points of x.
    · exact (m.fullStructure.levelPoints_eq ⟨s, hs⟩).symm.trans
        (m'.fullStructure.levelPoints_eq ⟨s, hs⟩)
    -- They agree on the 𝔪-torsion: at 0 trivially, elsewhere by `h_tor`.
    · by_cases hs_zero : s = 0
      · simp [hs_zero]
      · exact p_inj (h_tor s hs hs_zero)
    -- `m.π (a.markedPoint i)` is `m'.π (z (a.markedPoint i))` by `hz_π`, and has the image of
    -- `m'.π (b.markedPoint i)` by `hP`.
    · rw [← hz_π, Category.comp_id]
      exact p_inj (hP i)
  · rintro ⟨z, ⟨h𝔑, h𝔪⟩, hz, hP⟩
    obtain ⟨hx, h_tors, h_marked⟩ := m.eq_and_comp_toFamily_eq_of_mem_levelGU m' h𝔑 h𝔪 hz hP
    exact ⟨hx, fun s hs _ ↦ h_tors s hs, h_marked⟩

end Existence
end
