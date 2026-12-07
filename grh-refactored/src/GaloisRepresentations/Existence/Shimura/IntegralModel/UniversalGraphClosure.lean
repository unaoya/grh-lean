module

public import GaloisRepresentations.Existence.General.Geometry.GaloisCovers
public import GaloisRepresentations.Existence.Shimura.ThetaNormality.SerreSaturation
public import GaloisRepresentations.Existence.Shimura.HeckeTower.Model
public import GaloisRepresentations.Existence.Shimura.ThetaFamilies.TorusModel
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELPeriodData
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.TorsionLattices
public import GaloisRepresentations.Existence.Shimura.IntegralModel.UniversalFamily
public import GaloisRepresentations.Existence.General.Geometry.LineBundles
public import GaloisRepresentations.Existence.Shimura.ThetaFamilies.AnalyticThetaFamilies
public import GaloisRepresentations.Existence.Shimura.ThetaFamilies.BallModel

/-!
# Closures of graphs in powers of the universal theta family

Describe the points of reduced graph closures and their smoothness, projectivity and density.

## Relation to the literature

Source: variant of known. D. Mumford, *On the equations defining abelian varieties I* (1966), §§1–2. Spanning by theta sections is used here on pullbacks of geometric fibres to local rings.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace Existence

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory NumberField
  Variety ThetaFamily Submodule Matrix ThetaObject Obj Over Fintype nonZeroDivisors TorusModel
  ValuativeArc ThetaTori ModuliPoint Function

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMBase E]

variable {D : PEL E} {R : Subalgebra (𝓞 E) E} {κ : Sort _} {ν : ℕ} [Finite κ]
  {T Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {O : Type} [CommRing O] [ValuativeArc O] {U : UniversalFamily D R} {𝔪 : (𝓞 E)⁰}
  {y : ThetaObject X T} {Q : κ → (𝟙_ (Over T) ⟶ y.groupScheme)} {a : ModuliPoint E D.Index ν}

variable {t : Spec ⟨O⟩ ⟶ (X.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left}
  {b : ModuliPoint E D.Index ν} {J : Sort _} [Finite J] {γ : J → (𝓞 E)⁰ × GUPlus E D.Index}
  {s : Spec (CommRingCat.of ℂ) ⟶ (X.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left}
  {u : Spec (CommRingCat.of ℂ) ⟶ (U.family.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left}

namespace Variety.UniversalFamily
open AutomorphicForm.Variety ClassField.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety UnitaryGroups.Variety

/-! ### Closures of graphs, smoothness and density -/

/-- For a finite family γ of pairs (𝔪_j, g_j) of a non-zero integer and a similitude whose inverse
has entries in Ô (`GUPlus`), the reduced closure, in a product of fibre powers of the family, of the
tuples (over j) of the points `datumPoint 𝔪_j (a.act g_j)` of the translates of the points a at
infinite level. -/
abbrev GraphClosure (γ : J → (𝓞 E)⁰ × GUPlus E D.Index) (ν : ℕ) : Type 1 :=
  ReducedClosure fun j a ↦ U.datumPoint (ν := ν) (γ j).1 (ModuliPoint.act a (γ j).2)


/-- The chosen point `datumPoint 𝔪 a` is the point of a with its 𝔪-torsion. -/
lemma isPointOf_datumPoint : U.family.IsPointOf 𝔪 a (datumPoint 𝔪 a).left :=
  (U.exists_isPointOf 𝔪 a).choose_spec

/-- The point of a with its 𝔪-torsion is unique: every such point u is
`Existence.Variety.UniversalFamily.datumPoint 𝔪 a`, as the identity is an isomorphism from a to itself
at every level. -/
lemma IsPointOf.eq_datumPoint (h_pt : U.family.IsPointOf 𝔪 a u) : u = (datumPoint 𝔪 a).left := by
  have h_iso : a.IsLevelIso (levelGU D.Index D.level ⊓ levelGU D.Index 𝔪) 1 a := by
    simp [ratConj, isLevelIso_iff]
  exact (h_pt.eq_iff isPointOf_datumPoint).mpr ⟨1, h_iso⟩

/-- The points attached to a and b with their 𝔪-torsion are equal if and only if a and b are
isomorphic at level K(𝔑) ∩ K(𝔪), where 𝔑 is the level of D. -/
lemma datumPoint_eq_iff :
    U.datumPoint 𝔪 a = datumPoint 𝔪 b ↔
      ∃ z : GL D.Index E, a.IsLevelIso (levelGU D.Index D.level ⊓ levelGU D.Index 𝔪) z b :=
  OverMorphism.ext_iff.trans (isPointOf_datumPoint.eq_iff isPointOf_datumPoint)

/-- The abelian scheme of a theta family is projective over the base, by its embedding. -/
instance : HasProjEmbedding X.total.hom := ⟨X.embeds⟩

/-- A fibre power of the abelian scheme of a theta family is projective over the base. -/
instance : HasProjEmbedding (X.fibrePower κ).hom := .of_isClosedImmersion_pi (𝟙 _)

/-- The closure `C.scheme` is projective over the base, as a closed subscheme of a product of fibre
powers. -/
instance (C : U.GraphClosure γ ν) : HasProjEmbedding C.scheme.hom := .of_isClosedImmersion_pi C.incl

/-- There is a level m such that the point of the closure C attached to a depends only on the
isomorphism class of a at level K(m). -/
lemma GraphClosure.exists_level_point_eq (C : U.GraphClosure γ ν) :
    ∃ m : (𝓞 E)⁰, ∀ {a b : ModuliPoint E D.Index ν} {z : GL D.Index E},
      ModuliPoint.IsLevelIso (levelGU D.Index m) z a b → C.point a = C.point b := by
  classical
  -- Take a level `m` so deep that every `γ j` conjugates `K(m)` into `K(𝔑) ⊓ K((γ j).1)`.
  obtain ⟨m, hm⟩ := exists_level_conj_mem D.level_ne_zero (Finset.image γ Finset.univ)
  refine ⟨m, fun {a b z} h_iso ↦ C.hom_ext fun j ↦ ?_⟩
  -- Then `z` is also an isomorphism of the translates by `γ j` at that level.
  have h_iso_γ : IsLevelIso (levelGU D.Index D.level ⊓ levelGU D.Index (γ j).1) z (a.act (γ j).2)
      (b.act (γ j).2) := by
    constructor
    · simpa [mul_assoc, act] using hm (γ j) (by simp) _ h_iso.mem_level
    · exact h_iso.reflection_eq
    · intro i
      -- the inverse of `(γ j).2` is integral, so `(γ j).2` enlarges the lattice
      obtain ⟨-, (h_int : ∀ k l : D.Index, ((γ j).2 : GL D.Index (𝔸f E))⁻¹ k l ∈ Ô E)⟩ :=
        (γ j).2.prop
      simpa [act] using
        realVecAction_mem_frameLattice (A := 1) (by simpa using h_int) (h_iso.sub_mem_lattice i)
  rw [C.point_comp_proj, C.point_comp_proj]
  exact datumPoint_eq_iff.mpr ⟨z, h_iso_γ⟩

/-- For κ with m elements, the κ-fold fibre power of the abelian scheme 𝒜 over the base S is smooth
over S of relative dimension m times the dimension of 𝒜 (`UnitaryGroups.Variety.abelianDim`). -/
lemma smooth_fibrePower {m : ℕ} (e : κ ≃ Fin m) :
    SmoothOfRelativeDimension (m * abelianDim E D.Index) (U.family.fibrePower κ).hom := by
  -- Build one `m`-fold product by induction, one binary product at a time.
  obtain ⟨F, hF⟩ : ∃ F : LimitCone (Discrete.functor fun _ : Fin m ↦ U.family.total),
      SmoothOfRelativeDimension (m * abelianDim E D.Index) F.cone.pt.hom := by
    clear e
    induction m with
    | zero =>
      refine ⟨⟨Fan.mk (𝟙_ _) nofun, .mk fun s ↦ toUnit s.pt⟩, ?_⟩
      simpa using (inferInstance : SmoothOfRelativeDimension 0 (𝟙 _))
    | succ m ih =>
      obtain ⟨F, hF⟩ := ih
      refine ⟨⟨_, extendFanIsLimit _ F.isLimit (tensorProductIsBinaryProduct ..)⟩, ?_⟩
      -- the structure map is a base change of that of `U.family.total` followed by that of `F`
      simpa [extendFan, add_mul, pullback.condition, add_comm] using (inferInstance :
        SmoothOfRelativeDimension (abelianDim E D.Index + m * abelianDim E D.Index)
          (pullback.snd U.family.total.hom F.cone.pt.hom ≫ F.cone.pt.hom))
  -- The chosen product is isomorphic to it over the base.
  let i : U.family.fibrePower κ ≅ F.cone.pt :=
    Pi.reindex e (fun _ ↦ U.family.total) ≪≫ limit.isoLimitCone F
  simpa using smoothOfRelativeDimension_comp 0 (f := i.hom.left) (hg := hF)

/-- At level `1` there is no non-zero torsion class, so the fibre power with one factor for each
of `ν` marked vectors is smooth of relative dimension `ν` times that of 𝒜. -/
private lemma smoothOfRelativeDimension_fibrePower_one (ν : ℕ) :
  SmoothOfRelativeDimension (ν * abelianDim E D.Index)
    (U.family.fibrePower (NonzeroTorsion (E := E) 1 D.Index ⊕ Fin ν)).hom := by
  have h_empty : IsEmpty (NonzeroTorsion (E := E) 1 D.Index) := ⟨by simp⟩
  exact smooth_fibrePower (Equiv.emptySum _ _)

/-- The fibre power of 𝒜 with one factor for each of `ν` marked vectors is smooth over `R` of
relative dimension `card D.Index - 1 + ν * abelianDim`. -/
lemma smoothOfRelativeDimension_fibrePower (ν : ℕ) :
    SmoothOfRelativeDimension (card D.Index - 1 + ν * abelianDim E D.Index)
      ((Over.map U.base.hom)
        (U.family.fibrePower (NonzeroTorsion (E := E) 1 D.Index ⊕ Fin ν))).hom := by
  -- relative dimensions add up in the composite with the structure map of the base
  rw [Nat.add_comm]
  exact smoothOfRelativeDimension_comp (hf := smoothOfRelativeDimension_fibrePower_one ν)
    (hg := U.smooth) ..

/-- The points `datumPoint 1 a` of the points `a` at infinite level with `ν` marked vectors are
dense in the fibre power of 𝒜 with one factor for each marked vector. -/
lemma isDenseFamily_datumPoint (ν : ℕ) :
    IsDenseFamily fun a : ModuliPoint E D.Index ν ↦ (U.datumPoint 1 a).left := by
  -- The base points from `U.dense`, indexed by pairs `(f, p)`, are dense. A point `y` above the
  -- base point of `(f, p)` is a tuple of points of its fibre, each the image of a vector `P i`.
  have h_empty : IsEmpty (NonzeroTorsion (E := E) 1 D.Index) := ⟨by simp⟩
  refine U.dense.of_fibres _ (s := (smoothOfRelativeDimension_fibrePower_one ν).smooth) fun ⟨f, p⟩ y
    hy ↦ ?_
  obtain ⟨P, hP⟩ : ∃ P : Fin ν → BallFibre E D.Index, ∀ i : Fin ν,
      (U.model (f, p)).uniformisation.expMap (P i) =
        (ThetaObject.isGroupBaseChange _).pointEquiv.symm (homMk (y ≫ U.family.proj (.inr i))) :=
    Classical.skolem.mp fun i ↦ (U.model (f, p)).uniformisation.surjective _
  -- `y` is the point of the datum `f.ballPoint 0 (p, P)`: it lies over the base point of
  -- `(f, p)`, there is no non-zero 1-torsion class, and its `i`-th factor is the image of `P i`
  have h_pt : U.family.IsPointOf 1 (f.ballPoint 0 (p, P)) y := by
    refine ⟨U.model (f, p), fibrePower_ext_iff.mpr ⟨by rwa [pointOf_hom], ?_⟩⟩
    rintro (s | i)
    · exact isEmptyElim s
    · simp [π, IsGroupBaseChange.pointEquiv, hP i]
  exact ⟨f.ballPoint 0 (p, P), (IsPointOf.eq_datumPoint h_pt).symm⟩

/-- There is, for each family `α` of integers of `E`, a self-map `m α` of the fibre power of 𝒜
with one factor for each of `ν` marked vectors that sends `datumPoint 1 (a.act g)` to
`datumPoint 1 (a.act g α)`. -/
lemma exists_comp_datumPoint_act (ν : ℕ) :
    ∃ m : (Fin ν → 𝓞 E) →
        ((Over.map U.base.hom) (U.family.fibrePower (NonzeroTorsion (E := E) 1 D.Index ⊕ Fin ν)) ⟶
          (Over.map U.base.hom) (U.family.fibrePower (NonzeroTorsion (E := E) 1 D.Index ⊕ Fin ν))),
      ∀ (g : GUPlus E D.Index) (α : Fin ν → 𝓞 E) (a : ModuliPoint E D.Index ν),
        U.datumPoint 1 (ModuliPoint.act a g) ≫ m α = U.datumPoint 1 (a.act g α) := by
  -- `m α` multiplies the factor of the `i`-th marked point by `α i` and the other factors by `1`.
  -- A model at `a.act g` is also one at `a.act g α` (same frame and reflection), and its
  -- `𝓞 E`-linear uniformisation turns the new marked points into the scaled factors.
  refine ⟨fun α ↦ (Over.map _).map (Limits.Pi.map fun i ↦ Sum.elim (fun _ ↦ 1) α i • 𝟙 _),
    fun g α a ↦ ?_⟩
  obtain ⟨model, h_pt⟩ := U.isPointOf_datumPoint (𝔪 := 1) (a := a.act g)
  ext
  refine IsPointOf.eq_datumPoint ⟨model, (h_pt =≫ _).trans ?_⟩
  refine congrArg Hom.left (Pi.hom_ext (_ ≫ _) _ ?_)
  rintro (s | i) <;> simp [π, model.equivariant, act]

/-- Let Z be the fibre power of 𝒜 with one factor for each of ν marked vectors, over R, and
`c a = datumPoint 1 a`. Then (a) Z is smooth over R of relative dimension
`card D.Index - 1 + ν * abelianDim`; (b) the points `c a` are dense in Z; (c) for each family α of
integers of E a self-map `m α` of Z sends `c (a.act g)` to `c (a.act g α)`. -/
lemma smooth_and_isDenseFamily_and_exists_comp_eq_act (ν : ℕ) :
    let Z := (Over.map U.base.hom) (fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν))
    let c : ModuliPoint E D.Index ν → (specOver R ℂ ⟶ Z) := datumPoint 1
    -- (a)
    SmoothOfRelativeDimension (card D.Index - 1 + ν * abelianDim E D.Index) Z.hom ∧
    -- (b)
    IsDenseFamily (fun a : ModuliPoint E D.Index ν ↦ (c a).left) ∧
    -- (c)
    ∃ m : (Fin ν → 𝓞 E) → (Z ⟶ Z), ∀ (g : GUPlus E D.Index) (α : Fin ν → 𝓞 E)
        (a : ModuliPoint E D.Index ν),
      c (ModuliPoint.act a g) ≫ m α = c (a.act g α) :=
  ⟨smoothOfRelativeDimension_fibrePower ν, isDenseFamily_datumPoint ν, exists_comp_datumPoint_act ν⟩

end Variety.UniversalFamily


end Existence

end
