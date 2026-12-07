module

public import GaloisRepresentations.Existence.General.Geometry.GaloisCovers
public import GaloisRepresentations.Existence.Shimura.ThetaNormality.SerreSaturation
public import GaloisRepresentations.Existence.Shimura.HeckeTower.Model
public import GaloisRepresentations.Existence.Shimura.ThetaFamilies.TorusModel
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELPeriodData
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.TorsionLattices
public import GaloisRepresentations.Existence.General.Geometry.LineBundleFrameDescent
public import GaloisRepresentations.Existence.General.Geometry.LineBundles
public import GaloisRepresentations.Existence.General.Geometry.PicardGroup
public import GaloisRepresentations.Existence.General.Geometry.PointFunctionDescent

/-!
# Extension along arcs and rigidity of modelled theta objects

Extend the model along an arc and use the spanning theta coordinates to detect equality of geometric fibres.

## Relation to the literature

Source: variant of known. D. Mumford, *On the equations defining abelian varieties I* (1966), §§1–2. Spanning by theta sections is used here on pullbacks of geometric fibres to local rings.

Known result: the sections of an ample line bundle on an abelian variety are spanned by theta
functions. Here it is stated for the coordinates of an object with a torus model, on the pull-backs
of its geometric fibres to noetherian local rings (`hasSpanningCoords_of_specMap_comp_eq`). Spanning
of the sections is proved by reduction from the complex numbers rather than by Riemann–Roch, and the
only consequence drawn is that a map of such objects respecting the pairing and the level points
lies over the family, which gives the criterion for equal points (`IsPointOf.eq_iff`). Source: D.
Mumford, On the equations defining abelian varieties I, Invent. Math. 1 (1966), §§1–2; S. W. Shin,
Abelian varieties and Weil representations, Algebra Number Theory 6 (2012), Prop. 2.12 (over a
base); M. Bolognesi, A. Massarenti, Comment. Math. Helv. 91 (2016), Lemma 4.1 (odd type).

See also `Lib.Shimura.ArcExtension` and `GaloisRepresentations.Existence.Shimura.IntegralModel.TowerExistence`.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

/-! ## Models of the generic fibre as models along the arc -/

section ModelAlongArc

open CategoryTheory AlgebraicGeometry Existence.ValuativeArc
open scoped CategoryTheory.MonoidalCategory

/-- Let `O` be a valuation ring with fraction field `ℂ`, `y` an object over `O` and `x` its
pull-back `h_pull` to the generic point. A model `m` of `x` on the period map `Y` (an isomorphism
`Y.realEquiv` of `(E ⊗ ℝ)ⁿ` with `V` and a Hermitian form `Y.automorphyForm`) gives a model `m'` of
`y` on `Y` whose sections `m'.π w` restrict to `m.π w` followed by the map of `h_pull`. A case of
the extension of homomorphisms and line bundles of abelian schemes from the generic fibre. -/
lemma Existence.ThetaObject.TorusModel.exists_torusModel_of_isPullbackAlong {E V : Type} [Field E]
    [CMBase E]
    [FinComplexSpace V] {D : PEL E} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ}
    {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))} {O : Type}
    {X : ThetaFamily D Z τ} [CommRing O] [ValuativeArc O]
    {y : ThetaObject X (Spec (CommRingCat.of O))} {x : ThetaObject X (Spec (CommRingCat.of ℂ))}
    {Y : ThetaTori.PeriodMap D g ℓ V} (m : x.TorusModel Y)
    (h_pull : x.IsPullbackAlong (genericPt (O := O)) y) :
    ∃ m' : y.TorusModel Y, ∀ w : Variety.RealVectors E D.Index,
      genericPt ≫ (m'.π w).left = (m.π w).left ≫ h_pull.schemeMap.left := by
  -- By the valuative criterion, restriction to the generic point is an isomorphism `j` from the
  -- sections of `y.groupScheme` over `O` to those of `x.groupScheme` over `ℂ`. The uniformisation
  -- of `x` is carried along `j⁻¹`; the lattice, the theta coordinates and the rest stay the same.
  let j : (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme) ≃ₗ[NumberField.RingOfIntegers E]
      (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x.groupScheme) :=
    LinearEquiv.ofBijective h_pull.isGroupBaseChange.pullSection
      (h_pull.isGroupBaseChange.pointEquiv.symm.bijective.comp bijective_restrict_genericPt)
  have hj (s : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme) :
      (j s).left ≫ h_pull.schemeMap.left = genericPt ≫ s.left :=
    h_pull.isGroupBaseChange.pullSection_comp s
  let e : V →+ (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme) :=
    j.symm.toAddMonoidHom.comp m.uniformisation.expMap
  -- on complex points, `e` is the old uniformisation followed by the map of `h_pull`
  have h_atGeneric_e :
      atGeneric e = fun w : V ↦ atGeneric m.uniformisation.expMap w ≫ h_pull.schemeMap.left := by
    funext w
    have h_comp : (m.uniformisation.expMap w).left ≫ h_pull.schemeMap.left =
        genericPt ≫ (e w).left := by simp [← hj, e]
    exact h_comp.symm
  -- the universal property: restrict `γ` to the generic fibre and use that of `m.uniformisation`
  have h_universal {W : Type} [FinComplexSpace W]
      (γ : W →+ (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme))
      (hγ : HolomorphicAt (atGeneric γ) 0) : ∃ F : W →L[ℂ] V, ∀ z : W, e (F z) = γ z := by
    -- analytic coordinates `q` of `γ` are also coordinates of its restriction to the generic fibre
    obtain ⟨q, hq_analytic, hq_coords⟩ :=
      hγ.exists_isHomogeneousCoords y.isProjEmbedding.isLinearSystem
    have hq_coords_x : ∀ᶠ w : W in nhds 0,
        x.lineBundle.IsHomogeneousCoords (atGeneric (j.toAddMonoidHom.comp γ) w) (q w) := by
      filter_upwards [hq_coords] with w hw
      rw [h_pull.lineBundle_eq_pull, LineBundle.IsHomogeneousCoords.pull_iff]
      change y.lineBundle.IsHomogeneousCoords ((j (γ w)).left ≫ h_pull.schemeMap.left) (q w)
      rwa [hj]
    obtain ⟨F, hF⟩ : ∃ F : W →L[ℂ] V, ∀ z : W, m.uniformisation.expMap (F z) = j (γ z) :=
      m.uniformisation.universal (j.toAddMonoidHom.comp γ)
        (.of_isHomogeneousCoords x.isProjEmbedding hq_analytic hq_coords_x fun _ ↦ Over.w _)
    exact ⟨F, fun z ↦ by simp [e, hF]⟩
  let u : Uniformisation y.groupScheme V :=
    { m.uniformisation with
      expMap := e
      surjective := j.symm.surjective.comp m.uniformisation.surjective
      eq_zero_iff := by simp [e, Uniformisation.eq_zero_iff]
      immersive z := by
        rw [h_atGeneric_e]
        exact m.uniformisation.isHolomorphicImmersionAt_of_isPullback
          h_pull.isGroupBaseChange.isPullback z
      universal := h_universal }
  have h_spec : x.IsPullbackAlong (specMap (algebraMap O ℂ)) y := by
    rwa [← ValuativeArc.genericPt_eq]
  -- `x.lineBundle` is the pull-back of `y.lineBundle` along `h_pull.schemeMap`, so the theta
  -- coordinates are unchanged
  have h_theta : HasThetaCoords m.uniformisation.lattice (atGeneric e) y.lineBundle Y.automorphyForm
    m.χ m.θ :=
    { m.hasThetaCoords with
      isLinearSystem := y.isProjEmbedding.isLinearSystem
      hasFieldCoords := fun z ↦ by
        rw [h_atGeneric_e, ← LineBundle.IsHomogeneousCoords.pull_iff, ← h_pull.lineBundle_eq_pull]
        exact m.hasThetaCoords.hasFieldCoords z }
  refine ⟨{ m with
    baseHom_eq c := by simp [← m.baseHom_eq c, IsPullbackAlong.baseHom_eq_comp h_spec]
    uniformisation := u
    hasThetaCoords := h_theta
    equivariant := by simp [u, e, m.equivariant]
    level_eq l := ?_ }, fun w ↦ congrFun h_atGeneric_e (Y.realEquiv w)⟩
  -- the level points of `x` are the pull-backs of those of `y`
  have h_level : j (y.levelPoints l) = m.uniformisation.expMap (Y.torsionLift l) :=
    (h_pull.levelPoints_eq_pullSection l).symm.trans (m.level_eq l)
  exact j.eq_symm_apply.mpr h_level

end ModelAlongArc

/-!
## Rigidity of the geometric fibres of a modelled object

The idea: Serre's theorem `Existence.Variety.eventually_span_coordSection` gives the sections of
`[c]^* N ≅ N ^ (c ^ 2)` for large `c`, and the trace over the `c`-torsion brings them down to `N`.
-/

section RigidFibres

open CategoryTheory AlgebraicGeometry Submodule Variety LineBundle Set Nat IsLocalRing Spec
open scoped CategoryTheory.MonoidalCategory

variable {E O W : Type} [Field E] [CMBase E] [CommRing O] [ValuativeArc O] [FinComplexSpace W]
  {D : PEL E} {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {X : ThetaFamily D Z τ} {y : ThetaObject X (Spec (CommRingCat.of O))}
  {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} {Y : ThetaTori.PeriodMap D g ℓ W}
  {B : Type} [CommRing B] {x : ThetaObject X (Spec (CommRingCat.of B))}
  {b : CommRingCat.of O ⟶ CommRingCat.of B}

/-- Let `v z = expMap (z / c)` for a model `a` and `c ≠ 0`. Then multiplication by `c` sends the
complex point of `v z` to that of `expMap z`. -/
private lemma atGeneric_comp_nsmul (a : y.TorusModel Y) {c : ℕ} (hc0 : c ≠ 0)
    (v : W → (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme))
    (hv_eq : ∀ z : W, v z = a.uniformisation.expMap ((c : ℂ)⁻¹ • z)) (z : W) :
    atGeneric v z ≫ (c • 𝟙 y.groupScheme).left = atGeneric a.uniformisation.expMap z := by
  have hv : c • v z = a.uniformisation.expMap z := by
    simp [hv_eq, ← cast_smul_eq_nsmul ℂ, hc0, ← map_nsmul]
  simp [atGeneric, ← hv, ← Over.comp_left, comp_nsmul]

/-- Let `a` model `y` over `O` on a complex torus (uniformisation `expMap : W → y.groupScheme` with
lattice `L`, theta coordinates `a.θ z i` indexed by `i : D.dualTorsion`), `c ≠ 0` and
`v z = expMap (z / c)`. A section `ω` of `[c]^* N`, `N = y.lineBundle`, whose values along `v` are
`L`-periodic is a theta function along `v`: `ω_i (v z) = f z / θ_i z` where `θ_i z ≠ 0`, for a theta
function `f` for the Hermitian form `Y.automorphyForm` of the period map and the multiplier
`a.χ`. -/
lemma Existence.ThetaObject.TorusModel.exists_mem_thetaSpace_of_periodic (a : y.TorusModel Y) {c : ℕ}
    (hc0 : c ≠ 0) (v : W → (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme))
    (hv_eq : ∀ z : W, v z = a.uniformisation.expMap ((c : ℂ)⁻¹ • z))
    (ω : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O)
    (h_per : ∀ l ∈ a.uniformisation.lattice, ∀ (z : W) (i : D.dualTorsion),
      ω.val i (CommRingCat.of ℂ) (atGeneric v (z + l)) =
        ω.val i (CommRingCat.of ℂ) (atGeneric v z)) :
    ∃ f ∈ Y.automorphyForm.thetaSpace (L := a.uniformisation.lattice) a.χ,
      ∀ (i : D.dualTorsion) (z : W), a.θ z i ≠ 0 →
      ω.val i (CommRingCat.of ℂ) (atGeneric v z) = f z / a.θ z i := by
  -- Along `v` the bundle `[c]^* N` has the theta coordinates that `N` has along `expMap`.
  have hθv : HasThetaCoords a.uniformisation.lattice (atGeneric v)
      (y.lineBundle.pull (c • 𝟙 y.groupScheme).left) Y.automorphyForm a.χ a.θ :=
    a.hasThetaCoords.pull 1 (fun z ↦ (atGeneric_comp_nsmul a hc0 v hv_eq z).symm) fun l hl ↦ hl
  have hv_hol (z : W) : HolomorphicAt (atGeneric v) z := by
    rw [funext hv_eq]
    exact (a.uniformisation.holomorphicAt _).comp (by fun_prop)
  have hω_sec : ((y.lineBundle.pull (c • 𝟙 y.groupScheme).left).mul
      (((y.lineBundle.pull (c • 𝟙 y.groupScheme).left).pow 0).inv)).IsSection
        fun q : D.dualTorsion × (Fin 0 → D.dualTorsion) ↦ ω.val q.fst := by
    simpa [IsSection, LineBundle.pow, inf_of_le_left] using ω.prop.left
  -- Compare `[c]^* N` with its power `0`, the trivial bundle with the coordinate `1`: the
  -- theta function of `ω` relative to it is `f`, and `simpa` removes the trivial factor.
  simpa using hθv.exists_theta_of_isSection (hθv.pow 0) hω_sec hv_hol
    fun l hl z q ↦ h_per l hl z q.fst

/-- In the setting of `Existence.ThetaObject.TorusModel.exists_mem_thetaSpace_of_periodic`, let `ω` be
given by `f` along `v`, that is, `ω_i (v z) = f z / θ_i z` where `θ_i z ≠ 0`. If a section `w` of
`N` is given by `β • f` along `expMap`, for some `β` in `O`, then its pull-back along multiplication
by `c` is `β • ω`: the two agree at the points `v z`, which are dense. -/
lemma Existence.ThetaObject.TorusModel.pullSections_eq_smul_of_theta (a : y.TorusModel Y) {c : ℕ}
    (hc0 : c ≠ 0) (v : W → (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme))
    (hv_eq : ∀ z : W, v z = a.uniformisation.expMap ((c : ℂ)⁻¹ • z))
    (ω : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O)
    {f : W → ℂ} (hωf : ∀ (i : D.dualTorsion) (z : W), a.θ z i ≠ 0 →
      ω.val i (CommRingCat.of ℂ) (atGeneric v z) = f z / a.θ z i)
    (w : y.lineBundle.H0 O) (β : O)
    (hw : ∀ (i : D.dualTorsion) (z : W), a.θ z i ≠ 0 →
      w.val i (CommRingCat.of ℂ) (atGeneric a.uniformisation.expMap z) =
        algebraMap O ℂ β * f z / a.θ z i) :
    (pullSections (RingHom.id O) (by simp) rfl :
      y.lineBundle.H0 O →ₗ[O] (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O) w = β • ω := by
  -- Along `v` the bundle `[c]^* N` has the theta coordinates that `N` has along `expMap`.
  have hθv : HasThetaCoords a.uniformisation.lattice (atGeneric v)
      (y.lineBundle.pull (c • 𝟙 y.groupScheme).left) Y.automorphyForm a.χ a.θ :=
    a.hasThetaCoords.pull 1 (fun z ↦ (atGeneric_comp_nsmul a hc0 v hv_eq z).symm) fun l hl ↦ hl
  have hv_surj : Function.Surjective v := by
    rw [funext hv_eq]
    exact a.uniformisation.surjective.comp (MulAction.surjective₀ (by simpa using hc0))
  -- compare the two sides at the dense points `atGeneric v z` that land in the chart `i`
  have h_dense : IsSeparatingFamily (atGeneric v) :=
    isSeparatingFamily_atGeneric_of_surjective hv_surj
  refine H0_ext fun {i} h_reg h_reg' ↦ h_dense.pointFn_ext h_reg h_reg' fun z hz_lands ↦ ?_
  have hθ_ne : a.θ z i ≠ 0 := ((hθv.hasFieldCoords z i).left.mp hz_lands).ne_zero
  calc (pullSections (RingHom.id O) (by simp) rfl w :
          (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O).val i (.of ℂ) (atGeneric v z)
      = w.val i (CommRingCat.of ℂ) (atGeneric a.uniformisation.expMap z) := by
        simp [atGeneric_comp_nsmul a hc0 v hv_eq]
    _ = algebraMap O ℂ β * (f z / a.θ z i) := by rw [hw i z hθ_ne, mul_div_assoc]
    _ = algebraMap O ℂ β * ω.val i (CommRingCat.of ℂ) (atGeneric v z) := by rw [hωf i z hθ_ne]
    _ = (β • ω).val i (CommRingCat.of ℂ) (atGeneric v z) := by
        simp [H0_smul, atGeneric, ValuativeArc.genericPt_eq]

/-- Let `O` be a valuation ring with fraction field `ℂ` (`ValuativeArc`), and `a` a model of `y`
over `O` on a complex torus (uniformisation `expMap` with lattice `L`, line bundle
`N = y.lineBundle`). Let `c ≠ 0`, `v z = expMap (z / c)`, and `Λ` the pull-back of sections along
multiplication `[c]`. A section `ω` of `[c]^* N` whose components `ω_i`, `i : D.dualTorsion`,
evaluated at the generic ℂ-points `v z` are `L`-periodic in `z` lies in the image under `Λ` of the
`O`-span of the coordinate sections of `N`. -/
lemma Existence.ThetaObject.TorusModel.mem_map_span_of_periodic {E O W : Type} [Field E] [CMBase E]
    [CommRing O] [ValuativeArc O] [FinComplexSpace W] {D : PEL E} {Z : Scheme}
    {τ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))} {X : ThetaFamily D Z τ}
    {y : ThetaObject X (Spec (CommRingCat.of O))} {g : GL D.Index (𝔸f E)}
    {ℓ : Matrix D.Index D.Index ℂ} {Y : ThetaTori.PeriodMap D g ℓ W} (a : y.TorusModel Y) {c : ℕ}
    (hc0 : c ≠ 0) (v : W → (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme))
    (hv_eq : ∀ z : W, v z = a.uniformisation.expMap ((c : ℂ)⁻¹ • z))
    (ω : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O)
    (h_per : ∀ l ∈ a.uniformisation.lattice, ∀ (z : W) (i : D.dualTorsion),
      ω.val i (CommRingCat.of ℂ) (atGeneric v (z + l)) =
        ω.val i (CommRingCat.of ℂ) (atGeneric v z)) :
    ω ∈ Submodule.map (pullSections (RingHom.id O) (by simp) rfl :
      y.lineBundle.H0 O →ₗ[O] (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O)
        (span O (range (coordSection y.isProjEmbedding.isLinearSystem))) := by
  -- Suppose not. The periodic section `ω` is a theta function `f` along `v`, and for some `γ ≠ 0`
  -- the theta function `γ • f` comes from a section `w` of the span. As `O` is a valuation ring,
  -- `γ` or `γ⁻¹` is some `β` in `O`. If `γ = β`, then `Λ w = β • ω` by density, so `β` is no unit
  -- of `O`; if `γ⁻¹ = β`, then `Λ (β • w) = ω`. Either case is absurd.
  set Λ : y.lineBundle.H0 O →ₗ[O] (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O :=
    pullSections (RingHom.id O) (by simp) rfl
  by_contra hω
  have hv (z : W) : c • v z = a.uniformisation.expMap z := by
    simp [hv_eq, ← cast_smul_eq_nsmul ℂ, hc0, ← map_nsmul]
  obtain ⟨f, hf, hωf⟩ : ∃ f ∈ Y.automorphyForm.thetaSpace (L := a.uniformisation.lattice) a.χ,
      ∀ (i : D.dualTorsion) (z : W), a.θ z i ≠ 0 → ω.val i (.of ℂ) (atGeneric v z) = f z / a.θ z
        i :=
    a.exists_mem_thetaSpace_of_periodic hc0 v hv_eq ω h_per
  -- A section `w` of the span whose theta function is `β • f` has `Λ w = β • ω`
  -- (`pullSections_eq_smul_of_theta`), so `β` is no unit.
  have h_nonunit (w : span O (range (coordSection a.hasThetaCoords.isLinearSystem))) (β : O)
      (h_eq : Λ w = β • ω) : ¬IsUnit β := fun hβ ↦
    hω ((smul_mem_iff_of_isUnit _ hβ).mp ⟨w, w.prop, h_eq⟩)
  -- `f ≠ 0`: otherwise `0` has the theta function `1 • f`
  have hf0 : f ≠ 0 := fun hf_zero ↦ h_nonunit 0 1
    (a.pullSections_eq_smul_of_theta hc0 v hv_eq ω hωf 0 1 (by simp [hf_zero])) isUnit_one
  -- By `exists_sections_of_translation_stable`, some `γ • f` comes from a `w` in the span of the
  -- coordinates that vanishes on no orbit of a field-valued point under the dual lattice.
  -- (`hw`: `w` has the theta function `γ • f`; `h_orbit`: it vanishes on no such orbit)
  obtain ⟨γ, hγ, w, hw, h_orbit⟩ := exists_sections_of_translation_stable a.uniformisation
    a.hasThetaCoords y.isThetaStructure.isUnit_card
    (fun b hb ↦ (a.exists_isTranslationLift_of_dualLattice b hb).left)
    (fun b hb ↦ (a.exists_isTranslationLift_of_dualLattice b hb).right)
    (fun j ↦ subset_span ⟨j, rfl⟩) (f := fun _ : Unit ↦ f) (fun _ ↦ hf) () hf0
  -- The valuation ring `O` contains `γ` or `γ⁻¹`.
  obtain ⟨β, hβ⟩ | ⟨β, hβ⟩ : IsLocalization.IsInteger O γ ∨ IsLocalization.IsInteger O γ⁻¹ :=
    ValuationRing.isInteger_or_isInteger O γ
  · -- `γ = β` lies in the maximal ideal, so `w` vanishes at the reductions of all the `expMap z`,
    -- in particular on the orbit of the reduction of `expMap 0`.
    have hw_β (i : D.dualTorsion) (z : W) (hz : a.θ z i ≠ 0) :
        (w () : y.lineBundle.H0 O).val i (.of ℂ) (atGeneric a.uniformisation.expMap z) =
          algebraMap O ℂ β * f z / a.θ z i := by rw [hw () i z hz, hβ]
    have h_eq : Λ (w ()) = β • ω :=
      a.pullSections_eq_smul_of_theta hc0 v hv_eq ω hωf (w ()) β hw_β
    obtain ⟨b, -, _j, i, h_ne⟩ := h_orbit _ (specMap (residue O) ≫ (a.uniformisation.expMap 0).left)
    refine h_ne ?_
    -- the translate of the reduction of `expMap 0 = 0` by `expMap b` is `[c]` of that of `v b`
    have h_point : (specMap (residue O) ≫ (a.uniformisation.expMap 0).left) ≫
          (translation (a.uniformisation.expMap b)).left =
        (specMap (residue O) ≫ (v b).left) ≫ (c • 𝟙 y.groupScheme).left := by
      simp [hv, ← Over.comp_left, comp_add, comp_nsmul]
    -- `β` reduces to `0` in the residue field
    have h_smul_zero :
        (β • ω).val i (CommRingCat.of (ResidueField O)) (specMap (residue O) ≫ (v b).left) = 0 := by
      simp [H0_smul, (residue_eq_zero_iff β).mpr (h_nonunit (w ()) β h_eq)]
    rw [h_point, ← h_smul_zero, ← h_eq]
    simp [Λ]
  · -- `γ⁻¹ = β`: then `β • w` has theta function `1 • f`, so `1` would be no unit.
    have hw_one (i : D.dualTorsion) (z : W) (hz : a.θ z i ≠ 0) :
        (β • w () : y.lineBundle.H0 O).val i (.of ℂ) (atGeneric a.uniformisation.expMap z) =
          algebraMap O ℂ 1 * f z / a.θ z i :=
      calc _ = algebraMap O ℂ β * (γ * f z / a.θ z i) := by
            simp [← hw () i z hz, H0_smul, atGeneric, ValuativeArc.genericPt_eq]
        _ = algebraMap O ℂ 1 * f z / a.θ z i := by
            rw [hβ, map_one, one_mul, ← mul_div_assoc, inv_mul_cancel_left₀ hγ]
    exact h_nonunit (β • w ()) 1
      (a.pullSections_eq_smul_of_theta hc0 v hv_eq ω hωf (β • w ()) 1 hw_one) isUnit_one

/-- Let `a` model `y` over `O` on a complex torus, `c ≠ 0`, `F` an enumeration of the sections
`z` with `c • z = 0`, and `M = [c]^* N` (`N = y.lineBundle`), which `h_transl` identifies with its
pull-backs along the translations by these sections. The trace of a section of `M`, the sum of these
pull-backs, is the pull-back along `[c]` of an `O`-linear combination of the coordinates of `N`. -/
lemma Existence.ThetaObject.TorusModel.sum_pullSections_translation_mem_map_span
    (a : y.TorusModel Y) {c : ℕ} (hc0 : c ≠ 0) {n : ℕ}
    (F : Fin n ≃ {z : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme // c • z = 0})
    (h_transl : ∀ i : Fin n, y.lineBundle.pull (c • 𝟙 y.groupScheme).left =
      (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).pull (translation (F i).val).left)
    (s : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O) :
    (∑ i : Fin n, pullSections (RingHom.id O) (by simp) (h_transl i)) s ∈
      Submodule.map (pullSections (RingHom.id O) (by simp) rfl)
        (span O (range (coordSection y.isProjEmbedding.isLinearSystem))) := by
  -- The trace is periodic along `z ↦ expMap (z / c)`: adding a period `l` there adds the
  -- `c`-torsion section `expMap (l / c)`, which permutes the terms of the sum.
  refine a.mem_map_span_of_periodic hc0 (fun z ↦ a.uniformisation.expMap ((c : ℂ)⁻¹ • z))
    (fun _ ↦ rfl) _ fun l hl z i ↦ ?_
  have hl_tors : c • a.uniformisation.expMap ((c : ℂ)⁻¹ • l) = 0 := by
    simpa [← cast_smul_eq_nsmul ℂ, hc0, a.uniformisation.eq_zero_iff, ← map_nsmul] using hl
  let shift : Equiv.Perm {t : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme // c • t = 0} :=
    (Equiv.addLeft (a.uniformisation.expMap ((c : ℂ)⁻¹ • l))).subtypeEquiv
      (by simp [smul_add, hl_tors])
  simp only [translation, LinearMap.coe_sum, Finset.sum_apply, AddSubmonoidClass.coe_finsetSum,
    pullSections_apply_coe]
  refine Fintype.sum_equiv (F.symm.permCongr shift) _ _ fun j ↦ ?_
  simp [atGeneric, add_assoc, shift, comp_add, ← Over.comp_left]

/-- Let `x` over `B` be the pull-back `hx` of `y`, with constant global functions on fibres, `M`
the pull-back of the line bundle along multiplication by `c`, and `Q` a lift of `hx` from sections
of `M` on `y` to those on `x`. If the pulled-back coordinates of `N ^ (c ^ 2)` span over `B`, a
`B`-linear map `T` that sends every `Q s` into a submodule `S` sends every section into `S`. -/
private lemma apply_mem_of_forall_apply_sectionLift_mem (hx : x.IsPullbackAlong (Spec.map b) y)
    (h_cst : HasConstFunctions x.groupScheme.hom) (c : ℕ)
    (h_lin : (y.lineBundle.pow (c ^ 2)).IsLinearSystem)
    (h_span :
      span B (range (coordSection (X := x.groupScheme) (h_lin.pull hx.schemeMap.left))) = ⊤)
    (Q : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O →ₛₗ[b.hom]
      (x.lineBundle.pull (c • 𝟙 x.groupScheme).left).H0 B)
    (hQ : IsSectionLift (x.lineBundle.pull (c • 𝟙 x.groupScheme).left)
      (y.lineBundle.pull (c • 𝟙 y.groupScheme).left) hx.schemeMap.left Q)
    (T : (x.lineBundle.pull (c • 𝟙 x.groupScheme).left).H0 B →ₗ[B]
      (x.lineBundle.pull (c • 𝟙 x.groupScheme).left).H0 B)
    (S : Submodule B ((x.lineBundle.pull (c • 𝟙 x.groupScheme).left).H0 B))
    (hT : ∀ s : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O, T (Q s) ∈ S)
    (s : (x.lineBundle.pull (c • 𝟙 x.groupScheme).left).H0 B) : T s ∈ S := by
  -- Compare `M` with `N ^ (c ^ 2)`, which has the same class in `Pic`: by `Φ` over `O`, and back
  -- by `Θ` over `B`.
  have h_class : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).picClass =
      (y.lineBundle.pow (c ^ 2)).picClass.pull (Over.Hom.left (𝟙 y.groupScheme)) := by
    have h_parallelogram : y.lineBundle.picClass.ParallelogramLaw := y.hasClassLaws.1
    rw [Over.id_left, Pic.pull_id, picClass_pow, ← pull_nsmul_eq_sq_smul h_parallelogram c,
      Pic.pull_picClass]
  obtain ⟨Φ, hΦ⟩ := exists_isSectionLift (𝟙 y.groupScheme) h_class
  have hQΦ : IsSectionLift (x.lineBundle.pull (c • 𝟙 x.groupScheme).left)
      (y.lineBundle.pow (c ^ 2)) (hx.schemeMap.left ≫ Over.Hom.left (𝟙 y.groupScheme)) (Q ∘ Φ) :=
    hQ.comp hΦ
  obtain ⟨Θ, hΘ⟩ := exists_isSectionLift (𝟙 x.groupScheme)
    (L := x.lineBundle.pull (c • 𝟙 x.groupScheme).left) hQΦ.picClass_eq.symm
  -- Plain base change is `u • Θ ∘ Q ∘ Φ` for some `u`, so the monomials of degree `c ^ 2` on `x`,
  -- which span by `h_span`, lie in the image under `Θ` of the sections that `T` sends into `S`.
  obtain ⟨u, hu⟩ :=
    (isSectionLift_pullSections _ hx.schemeMap.w rfl).exists_eq_smul h_cst (hΘ.comp hQΦ)
  have h_coord_mem (j : Fin (c ^ 2) → D.dualTorsion) :
      coordSection (X := x.groupScheme) (h_lin.pull hx.schemeMap.left) j ∈ map Θ (comap T S) :=
    mem_of_eq_of_mem (hu (coordSection h_lin j))
      (smul_mem _ _ ⟨Q (Φ (coordSection h_lin j)), hT (Φ (coordSection h_lin j)), rfl⟩)
  have h_le : span B (range (coordSection (X := x.groupScheme) (h_lin.pull hx.schemeMap.left))) ≤
      map Θ (comap T S) :=
    span_le.mpr (range_subset_iff.mpr h_coord_mem)
  obtain ⟨t, ht, h_eq⟩ : Θ s ∈ map Θ (comap T S) := h_le (eq_top_iff'.mp h_span (Θ s))
  rwa [← hΘ.injective h_eq]

/-- Let `y` over `O` be modelled by `a` on a complex torus, and let `x` over a local ring `B` be the
pull-back of `y` along `b`, with global functions on `x.groupScheme` constant on fibres. Let `c ≠ 0`
be a unit in `B`, and suppose that the coordinates of the pull-back to `x` of `N ^ (c ^ 2)` span its
sections, where `N` is the line bundle of `y`. Then the coordinates of `x` span its sections over
`B`. -/
lemma Existence.ThetaObject.TorusModel.span_coordSection_eq_top_of_isPullbackAlong
    (a : y.TorusModel Y) [IsLocalRing B] (hx : x.IsPullbackAlong (Spec.map b) y)
    (h_cst : HasConstFunctions x.groupScheme.hom) {c : ℕ} (hc0 : c ≠ 0) (hc_unit : IsUnit (c : B))
    (h_span : span B (range (coordSection (X := x.groupScheme)
      ((a.hasThetaCoords.pow (c ^ 2)).isLinearSystem.pull hx.schemeMap.left))) = ⊤) :
    span B (range (coordSection x.isProjEmbedding.isLinearSystem)) = ⊤ := by
  -- The trace over the `c`-torsion sends the sections of `M x = [c]^* N` into `S x`, the image
  -- under `Λ x` (pull-back along `[c]`) of the span of the coordinates, and multiplies `Λ x σ` by
  -- the unit `c ^ (2 dim W)`; `Q` is the base change of sections from `y` to `x`.
  let M {T : Scheme} (x : ThetaObject X T) : LineBundle x.groupScheme.left D.dualTorsion :=
    x.lineBundle.pull (c • 𝟙 x.groupScheme).left
  let Λ {R : Type} [CommRing R] (x : ThetaObject X (Spec (CommRingCat.of R))) :
      x.lineBundle.H0 R →ₗ[R] (M x).H0 R := pullSections (.id R) (by simp) (refl (M x))
  let S {R : Type} [CommRing R] (x : ThetaObject X (Spec (CommRingCat.of R))) :
      Submodule R ((M x).H0 R) :=
    map (Λ x) (span R (range (coordSection x.isProjEmbedding.isLinearSystem)))
  have hM_pull : M x = (M y).pull hx.schemeMap.left := by
    simp [M, hx.lineBundle_eq_pull, ← pull_comp _, hx.isGroupBaseChange.nsmul_id_comp,
      ← Over.comp_left]
  let Q : (M y).H0 O →ₛₗ[b.hom] (M x).H0 B := pullSections _ hx.schemeMap.w hM_pull
  -- Enumerate the `c`-torsion sections over `O` by `F`. The trace `trace j` is the sum of the
  -- translations by their images under a homomorphism `j`.
  let Tors : Type := {z : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme // c • z = 0}
  have h_card : Nat.card Tors = c ^ (Module.finrank ℂ W * 2) := a.uniformisation.card_torsion hc0
  obtain ⟨F⟩ : Nonempty (Fin (Nat.card Tors) ≃ Tors) :=
    ⟨(equivFinOfCardPos (h_card.trans_ne (pow_ne_zero _ hc0))).symm⟩
  -- `M x` is invariant under translation by the image of a `c`-torsion section.
  have h_transl {R : Type} [CommRing R] {x : ThetaObject X (Spec (CommRingCat.of R))}
      (j : (𝟙_ _ ⟶ y.groupScheme) →+ (𝟙_ _ ⟶ x.groupScheme)) (i : Fin (Nat.card Tors)) :
      M x = (M x).pull (translation (j (F i).val)).left := by
    simp [M, ← pull_comp _, ← comp_nsmul _, (F i).prop, ← Over.comp_left, comp_nsmul, ← map_nsmul]
  let trace {R : Type} [CommRing R] {x : ThetaObject X (Spec (CommRingCat.of R))}
      (j : (𝟙_ _ ⟶ y.groupScheme) →+ (𝟙_ _ ⟶ x.groupScheme)) : (M x).H0 R →ₗ[R] (M x).H0 R :=
    ∑ i, pullSections (.id R) (by simp) (h_transl j i)
  -- Over `O`, a trace lies in `S y`; base change along `hx.schemeMap` maps `S y` into `S x` and
  -- commutes with the trace.
  have h_trace (s : (M y).H0 O) : trace (AddMonoidHom.id _) s ∈ S y :=
    a.sum_pullSections_translation_mem_map_span hc0 F (h_transl (AddMonoidHom.id _)) s
  have hQS : S y ≤ comap Q (S x) := by
    refine (map_span_le ..).mpr (forall_mem_range.mpr fun j ↦
      ⟨coordSection x.isProjEmbedding.isLinearSystem j, subset_span ⟨j, rfl⟩, ?_⟩)
    ext
    simp [Λ, Q, hx.isGroupBaseChange.nsmul_id_comp, coordSection, hx.lineBundle_eq_pull]
  have h_comm (s : (M y).H0 O) :
      trace hx.isGroupBaseChange.pullSection (Q s) = Q (trace (AddMonoidHom.id _) s) := by
    ext
    simp [Q, trace, hx.isGroupBaseChange.translation_comp]
  refine eq_top_iff'.mpr fun σ ↦ ?_
  -- By `h_span` (with `h_cst`, `h_comm`, `hQS`, `h_trace`), every trace over `B` lies in `S x`;
  -- take that of `Λ x σ`.
  obtain ⟨w, hw, hws⟩ : trace hx.isGroupBaseChange.pullSection (Λ x σ) ∈ S x :=
    apply_mem_of_forall_apply_sectionLift_mem hx h_cst c
      (a.hasThetaCoords.pow (c ^ 2)).isLinearSystem h_span Q
      (isSectionLift_pullSections _ hx.schemeMap.w hM_pull) _ (S x)
      (fun s ↦ mem_of_eq_of_mem (h_comm s) (hQS (h_trace s))) (Λ x σ)
  -- `Λ x σ` is invariant under `c`-torsion translations, and `Λ x` is injective because `[c]` is
  -- an isogeny (finite, flat, surjective). Hence `w = c ^ (2 dim W) • σ`, a unit multiple of `σ`.
  have h_isog : IsIsogeny (c • 𝟙 x.groupScheme) :=
    mod_cast x.isIsogeny_smul_id (cast_ne_zero.mpr hc0)
  have hΛ_lift : IsSectionLift (M x) x.lineBundle (c • 𝟙 x.groupScheme).left (Λ x) :=
    isSectionLift_pullSections ..
  have hwσ : w = (c : B) ^ (Module.finrank ℂ W * 2) • σ := by
    refine hΛ_lift.injective (hws.trans ?_)
    ext
    simp [trace, Λ, ← comp_nsmul _, (F _).prop, h_card, ← Over.comp_left, comp_nsmul, ← map_nsmul,
      H0_smul]
  rwa [hwσ, SetLike.mem_coe, smul_mem_iff_of_isUnit _ (hc_unit.pow _)] at hw

/-- Rigidity of geometric fibres: let `O` be a valuation ring with fraction field ℂ, and `a` a model
of the `O`-point `y` on the complex torus of `Y` (a uniformisation of its group scheme compatible
with the `𝓞 E`-action, level points and theta coordinates). The pull-back `x₀` of `y` along
`χ : O →+* k`, `k` algebraically closed, satisfies `HasSpanningCoords`: on its pull-backs to
noetherian local rings, global functions are constant on fibres and the coordinates span the
sections. A case of the spanning of the sections of an ample bundle by theta functions. -/
lemma Existence.ThetaObject.TorusModel.hasSpanningCoords_of_specMap_comp_eq {E O W : Type} [Field E]
    [CMBase E] [CommRing O] [ValuativeArc O] [FinComplexSpace W] {D : PEL E} {Z : Scheme}
    {τ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))} {X : ThetaFamily D Z τ}
    {y : ThetaObject X (Spec ⟨O⟩)} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ}
    {Y : ThetaTori.PeriodMap D g ℓ W} (a : y.TorusModel Y) {k : Type}
    [Field k] [IsAlgClosed k] (χ : O →+* k) {x₀ : ThetaObject X (Spec (CommRingCat.of k))}
    (hχ : specMap χ ≫ y = x₀) : x₀.HasSpanningCoords := by
  -- Let `x` over `B` be a pull-back of the fibre `x₀` over `k`. Global functions on `x` are
  -- constant on fibres because `x₀` lives over a field. Take `c` large and non-zero in `k`; by
  -- Serre's theorem the coordinates of `N ^ (c ^ 2)` span on `x`, and the trace over the
  -- `c`-torsion then shows that the coordinates of `N` span.
  intro B inst_ring inst_local inst_noetherian x b hx₀
  obtain ⟨ϕ, rfl⟩ : ∃ ϕ : CommRingCat.of k ⟶ CommRingCat.of B, Spec.map ϕ = b := map_surjective b
  have hx : x.IsPullbackAlong (Spec.map (CommRingCat.ofHom χ ≫ ϕ)) y := by
    change Spec.map (CommRingCat.ofHom χ ≫ ϕ) ≫ y = x
    rwa [Spec.map_comp_assoc, hχ]
  have h_cst : HasConstFunctions x.groupScheme.hom :=
    hasConstFunctions_of_isPullback hx₀.isGroupBaseChange.isPullback
  -- Serre's theorem: for `n ≥ m` the monomials of degree `n` in the coordinates span `H⁰(N ^ n)`
  obtain ⟨m, h_serre⟩ :
      ∃ m : ℕ, ∀ n ≥ m, ∀ h : ((x₀.lineBundle.pull hx₀.schemeMap.left).pow n).IsLinearSystem,
        span B (range (coordSection (X := x.groupScheme) h)) = ⊤ :=
    (eventually_span_coordSection x.groupScheme x₀.isProjEmbedding
      hx₀.isGroupBaseChange.isPullback).exists_forall_of_atTop
  -- `m + 1` and `m + 2` differ by `1`, so they are not both zero in `k`
  obtain ⟨c, hmc, hc⟩ : ∃ c > m, (c : k) ≠ 0 := by
    by_cases h_succ : ((m + 1 : ℕ) : k) = 0
    · refine ⟨m + 2, by omega, fun h_two ↦ one_ne_zero (α := k) ?_⟩
      push_cast at h_two h_succ
      linear_combination h_two - h_succ
    · exact ⟨m + 1, by omega, h_succ⟩
  -- the bundle `N ^ (c ^ 2)` of `y`, pulled back to `x`, is the one in Serre's theorem
  have h_pow_eq : (x₀.lineBundle.pull hx₀.schemeMap.left).pow (c ^ 2) =
      (y.lineBundle.pow (c ^ 2)).pull hx.schemeMap.left := by
    rw [← hx₀.lineBundle_eq_pull, hx.lineBundle_pow_eq_pull]
  have h_span : ∀ h : ((y.lineBundle.pow (c ^ 2)).pull hx.schemeMap.left).IsLinearSystem,
      span B (range (coordSection (X := x.groupScheme) h)) = ⊤ := by
    rw [← h_pow_eq]
    exact h_serre (c ^ 2) (by nlinarith)
  -- `c` is a unit in `k`, hence in `B`
  have hc_unit : IsUnit (c : B) := by simpa using hc.isUnit.map ϕ.hom
  exact ⟨h_cst, a.span_coordSection_eq_top_of_isPullbackAlong hx h_cst hmc.ne_zero hc_unit
    (h_span ((a.hasThetaCoords.pow (c ^ 2)).isLinearSystem.pull hx.schemeMap.left))⟩

end RigidFibres

end
