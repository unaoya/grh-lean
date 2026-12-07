module

public import Representations.UnitaryGroups.Adelic.Unitary.Defs
public import GaloisRepresentations.Existence.Cohomology.Etale.RelativeChains
public import GaloisRepresentations.Existence.Cohomology.Hodge.LerayHirsch
public import GaloisRepresentations.Existence.PadicComparison.Descent.CohomologyBaseChange
public import GaloisRepresentations.Existence.PadicComparison.HodgeTate.ExtCocycles
public import GaloisRepresentations.Existence.Cohomology.Etale.AdditiveYoneda
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality
public import GaloisRepresentations.Existence.Cohomology.Etale.TestCohomology
public import GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TensorClasses

/-!
# Cohomology on slices cut out by quotients

Compare cohomology on a slice with cohomology on the category of elements and prove restriction results.

## Relation to the literature

Source: variant of known. J. S. Milne, *Étale Cohomology*, Chapter VI. The construction uses Ext on test rings with support cut out by families of ideals.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge UnitaryGroups

@[expose] public section

noncomputable section

namespace Existence.Variety
open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety

/-! ## Slices, torsion coefficients, families of ideals and theories -/

section Theories

open CategoryTheory Function QuotientAddGroup AddCommGrpCat ObjectProperty Abelian.Ext
  CategoryOfElements Ideal CommAlgCat CartesianMonoidalCategory TotalH Comparison H Subtype

export CartesianMonoidalCategory (toUnit)

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type 1} [Category C] [Category C']
  {F G M N : AbFunctor C} {α : M ⟶ N} {X E : C ⥤ Type 1} (φ : C' ⥤ C) {F' N' : AbFunctor C'}
  {c : Comparison F F'}

/-! ### A sieve cut out by a map to an acyclic object -/

/-- Let `φ : C' ⥤ C` be full and faithful, `q : φ A ⟶ b`, and `R` a sieve on `A` such that a map `f`
out of `A` lies in `R` exactly when `φ f` factors through `q`, and then it factors uniquely. Let `b`
be acyclic for `F` along `φ` (`Existence.Variety.IsAcyclicAt`: with coefficients `φ ⋙ F`, `Hom (b, φ –)`
has cohomology `F b` in degree `0` only). If `F.map q` is onto, then in every degree `n` restriction
`H^n (h_A, φ ⋙ F) → H^n (R, φ ⋙ F)` is onto; here `h_A = reprBy A` is the functor `Hom (A, –)`,
lifted to a higher universe. -/
lemma surjective_restrict_of_quotient_sieve {A : C'} {R : Subfunctor (reprBy A)} [φ.Full]
    [φ.Faithful] {b : C} (q : φ A ⟶ b)
    (h_factor : ∀ {d : C'} (f : A ⟶ d), ⟨f⟩ ∈ R d → ∃! g : b ⟶ φ.obj d, q ≫ g = φ.map f)
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f → ⟨f⟩ ∈ R d)
    (h_acyclic : IsAcyclicAt φ F b) (h_onto : Surjective (F.map q)) (n : ℕ) :
    Surjective (H.map (φ ⋙ F) (freeAb.map R.ι) n) := by
  -- acyclicity of `b`: the cohomology of `φ ⋙ reprBy b` is `F b` in degree `0` (`h_sec`) and
  -- vanishes in positive degrees (`h_vanish`)
  obtain ⟨h_sec, h_vanish⟩ :
      Bijective ((Comparison.restrict φ F).homOfValue (𝟙 (φ ⋙ reprBy b))) ∧
        ∀ n : ℕ, Subsingleton (H (freeAb (φ ⋙ reprBy b)) (φ ⋙ F) (n + 1)) :=
    isBijective_reprBy_iff.mp h_acyclic
  -- composing with `q` identifies the maps out of `b` with the sieve `R`
  let v : φ ⋙ reprBy b ⟶ R.toFunctor :=
    { app d := ↾fun g ↦ ⟨_, h_mem _ g.down (φ.map_preimage _).symm⟩
      naturality d d' f := by
        ext
        simp [reprBy, reprFunctor, ← Category.assoc] }
  have hv_equiv : IsCohomEquiv (φ ⋙ F) (freeAb.map v) := by
    -- `v` sends `g : b ⟶ φ.obj d` to `f` exactly when `q ≫ g = φ.map f`
    exact .of_bijective fun d ↦ (bijective_iff_existsUnique _).mpr fun f ↦
      (Equiv.ulift.existsUnique_congr fun g ↦ by aesop).mpr (h_factor _ f.property)
  -- it suffices to be onto after pulling back along `v`
  refine (Surjective.of_comp_iff' (hv_equiv n) _).mp ?_
  cases n with
  | zero =>
    -- in degree `0` the target is `F b`, and the map is `F.map q`
    intro y
    -- `y` is `mk₀` of the map `homOfValue (F.map q x)` for some `x`, by `h_onto` and `h_sec`
    obtain ⟨x, rfl⟩ := (mk₀_bijective (freeAb.obj (φ ⋙ reprBy b)) (φ ⋙ F)).surjective.comp
      (h_sec.surjective.comp h_onto) y
    refine ⟨.mk₀ ((homReprEquiv A (φ ⋙ F)).symm x), ?_⟩
    -- both sides are `mk₀` of maps out of `ℤ[Hom (b, φ –)]`, which agree on generators
    -- on a generator `g`, both maps give `F.map (q ≫ g) x`
    have h_gen (d : C') (g : (φ ⋙ reprBy b).obj d) :
        F.map (φ.map (φ.preimage (q ≫ g.down))) x = F.map g.down (F.map q x) := by
      simp
    -- (on a generator both sides unfold to a value plus `0`; `add_left_inj` drops the `0`)
    have h_maps : freeAb.map v ≫ freeAb.map R.ι ≫ (homReprEquiv A (φ ⋙ F)).symm x =
        (Comparison.restrict φ F).homOfValue (𝟙 (φ ⋙ reprBy b)) (F.map q x) :=
      freeAb.hom_ext fun d g ↦ (add_left_inj 0).2 (h_gen d g)
    simpa [H.map] using congrArg mk₀ h_maps
  | succ n =>
    -- the target is zero
    have := h_vanish n
    exact surjective_to_subsingleton _

/-- Let `φ : C' ⥤ C` be full and faithful, `q : φ A ⟶ b`, and `R` a sieve on `A` that
contains every `f` such that `φ f` factors through `q`. Let `b` be acyclic for `F` along `φ`
(`Existence.Variety.IsAcyclicAt`). Then a section `x` of `F` at `φ A` that dies along every map in `R`
dies along `q`. -/
lemma map_eq_zero_of_dies_along_quotient_sieve {A : C'} {R : Subfunctor (reprBy A)} [φ.Full]
    {b : C} (q : φ A ⟶ b)
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f → ⟨f⟩ ∈ R d)
    (h_acyclic : IsAcyclicAt φ F b) (x : (φ ⋙ F).obj A)
    (h_dies : ∀ (d : C') (f : A ⟶ d), ⟨f⟩ ∈ R d → (φ ⋙ F).map f x = 0) :
    F.map q x = 0 := by
  -- acyclicity of `b` in degree `0`: a section of `F` at `b` is determined by its images under
  -- all `g : b ⟶ φ.obj d`
  have h_sec : Bijective ((Comparison.restrict φ F).homOfValue (𝟙 (φ ⋙ reprBy b))) :=
    (isBijective_reprBy_iff.mp h_acyclic).1
  -- so it suffices to check `F.map q x` under each `g`, and `q ≫ g` lies in `R`
  refine h_sec.injective (freeAb.hom_ext fun d g ↦ ?_)
  rw [homOfValue_app]
  have h_zero : (φ ⋙ F).map (φ.preimage (q ≫ g.down)) x = 0 :=
    h_dies d _ (h_mem _ g.down (φ.map_preimage _).symm)
  simpa using h_zero

/-- Let `φ : C' ⥤ C` be full and faithful, `q : φ A ⟶ b`, and `R` the sieve of the maps `f` out of
`A` such that `φ f` factors, uniquely, through `q`. Let `b` be acyclic for `F` along `φ`
(`Existence.Variety.IsAcyclicAt`: with coefficients `φ ⋙ F`, `Hom (b, φ –)` has cohomology `F b` in
degree `0` only). (a) If `F.map q` is onto, restriction `H^n (h_A, φ ⋙ F) → H^n (R, φ ⋙ F)` is
onto for all `n`. (b) A section of `F` at `φ A` that dies along every map in `R` dies along `q`.
Part (a) is `Existence.Variety.surjective_restrict_of_quotient_sieve`, part (b) is
`Existence.Variety.map_eq_zero_of_dies_along_quotient_sieve`. -/
lemma surjective_and_map_eq_zero_of_quotient_sieve {A : C'} {R : Subfunctor (reprBy A)} [φ.Full]
    [φ.Faithful] {b : C} (q : φ A ⟶ b)
    (h_factor : ∀ {d : C'} (f : A ⟶ d), ⟨f⟩ ∈ R d → ∃! g : b ⟶ φ.obj d, q ≫ g = φ.map f)
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f → ⟨f⟩ ∈ R d)
    (h_acyclic : IsAcyclicAt φ F b) :
    (Surjective (F.map q) → ∀ n : ℕ, Surjective (H.map (φ ⋙ F) (freeAb.map R.ι) n)) ∧
    ∀ x : (φ ⋙ F).obj A, (∀ (d : C') (f : A ⟶ d), ⟨f⟩ ∈ R d → (φ ⋙ F).map f x = 0) →
      F.map q x = 0 :=
  ⟨fun h_onto n ↦ surjective_restrict_of_quotient_sieve φ q h_factor h_mem h_acyclic h_onto n,
    fun x h_dies ↦ map_eq_zero_of_dies_along_quotient_sieve φ q h_mem h_acyclic x h_dies⟩

/-! ### Slices: the category of elements of a set-valued functor -/

/-- For φ: C' → C and a section q of X∘φ, the functor a ↦ (φ(a), q(a)) from C' to the category
of elements of X. -/
def sectionLift (q : (φ ⋙ X).sections) : C' ⥤ X.Elements where
  obj c := X.elementsMk (φ.obj c) (q.1 c)
  map f := ⟨φ.map f, q.2 f⟩

/-- For a section q of a set-valued functor X, the morphism from the constant one-point functor
to X sending the point at c to q(c). -/
def sectionMap (q : X.sections) : onePointFunctor C ⟶ X := X.sectionsEquivHom PUnit.{2} q

/-- For a set-valued functor X on C, the projection (c, x) ↦ c to C from the category of elements of
X, whose objects are the pairs (c, x) with x ∈ X(c). -/
abbrev elementsProj (X : C ⥤ Type 1) : X.Elements ⥤ C := Functor.Elements.π X

/-- Universal points pass to categories of elements. Let `u : E' ⟶ c.functor ⋙ E` have universal
points (`Existence.Variety.Comparison.HasUniversalPoints`) for the comparison `c` from `F` to `F'`, and
let `X` be a set-valued functor on `C`. Then `u`, pulled back to the category of elements of
`c.functor ⋙ X`, has universal points for the comparison that `c` induces from the elements of `X`
(coefficient `F` restricted there) to those of `c.functor ⋙ X`. -/
lemma Comparison.HasUniversalPoints.on_elements {E' : C' ⥤ Type 1} {u : E' ⟶ c.functor ⋙ E}
    (hu : c.HasUniversalPoints u) :
    HasUniversalPoints (F := elementsProj X ⋙ F)
      (.of (Functor.Elements.precomp c.functor X)
        ((elementsProj (c.functor ⋙ X)).whiskerLeft c.coeffHom))
      (Y := elementsProj X ⋙ E) ((elementsProj (c.functor ⋙ X)).whiskerLeft u) := by
  intro a y
  -- the universal point `(x, s)` over `y`, with the element of `X` transported along `s`
  obtain ⟨b, x, s, hx_over, h_univ, h_coeff_bij⟩ := hu a.obj y
  refine ⟨(c.functor ⋙ X).elementsMk b (X.map s a.val), x, ⟨s, rfl⟩, hx_over, fun d w f hw ↦ ?_,
    h_coeff_bij⟩
  obtain ⟨g, ⟨hg_x, hg_comp⟩, h_uniq⟩ := h_univ d.obj w f.1 hw
  -- `g` respects the elements of `X` because `f = s ≫ c.functor.map g` does
  have hg_el : X.map (c.functor.map g) (X.map s a.val) = d.val := by
    rw [← Functor.map_comp_apply, hg_comp]
    exact f.2
  refine ⟨⟨g, hg_el⟩, ⟨hg_x, ?_⟩, ?_⟩
  · ext
    exact hg_comp
  · rintro g' ⟨hg'_x, hg'_comp⟩
    ext
    exact h_uniq g'.1 ⟨hg'_x, congrArg (·.1) hg'_comp⟩

private lemma bijective_map_id (G : AbFunctor C) (b : C) :
    Bijective fun v : G.obj b ↦ G.map (𝟙 b) v := by
  rw [G.map_id]
  exact bijective_id

/-- For an element a = (c, x) of E, the forgetful map from morphisms out of a to morphisms out of c
has universal points (`Existence.Variety.Comparison.HasUniversalPoints`) for the restriction of G to the
category of elements of E. -/
lemma hasUniversalPoints_reprBy_elements (a : E.Elements) :
    HasUniversalPoints (Comparison.restrict (elementsProj E) G) (Y := reprBy a.obj) (Y' := reprBy a)
      { app _ := ↾fun f ↦ ⟨f.down.1⟩ } := by
  intro b y
  -- the universal point over `y : a.fst ⟶ b` is `y` itself, read as a map from `a` to the
  -- point `E.map y a.snd` over `b`; the coefficient map is the identity of `G b`
  refine ⟨E.elementsMk b (E.map y.down a.val), ⟨⟨y.down, rfl⟩⟩, 𝟙 b, by aesop, ?_,
    bijective_map_id G b⟩
  rintro d ⟨z, hz⟩ f ⟨⟩
  -- the map `f : b ⟶ d.fst` respects the elements of `E`, as `y ≫ f` does; it gives the unique
  -- lift, as maps between elements are determined by their underlying maps
  have hf_el : E.map f (E.map y.down a.val) = d.val :=
    (E.map_comp_apply y.down f a.val).symm.trans hz
  refine ⟨⟨f, hf_el⟩, ?_⟩
  aesop

/-- The tautological section (c, x) ↦ x of the pull-back of X to its own category of elements. -/
def tautologicalSection : onePointFunctor X.Elements ⟶ elementsProj X ⋙ X :=
  sectionMap ⟨fun a ↦ a.2, fun f ↦ f.2⟩

/-- The tautological section `Existence.Variety.tautologicalSection` has universal points
(`Existence.Variety.Comparison.HasUniversalPoints`) for the restriction of any coefficient G to the
category of elements of X. -/
lemma hasUniversalPoints_elements :
    HasUniversalPoints (Comparison.restrict (elementsProj X) G) tautologicalSection := by
  intro a y
  -- the universal point over `y` is `(a, y)` itself, with the identity of `a`; the coefficient
  -- map is `G.map (𝟙 a)`, the identity of `G a`
  refine ⟨X.elementsMk a y, PUnit.unit, 𝟙 a, ?_, fun d z f hf ↦ ?_, bijective_map_id G a⟩
  · -- the tautological section at `(a, y)` is `y`
    aesop
  · refine ⟨⟨f, hf.symm⟩, ?_⟩
    -- it is unique, as maps between elements are determined by their underlying maps
    aesop

/-- The relative cohomology of a pair `U ⊆ X` is computed on the category of elements of `X`, as
that of the point relative to the preimage of `U`: restricting to the elements of `X` and pulling
back along the tautological section (`Existence.Variety.tautologicalSection`) gives bijections
`Ext^n (ℤ[X]/ℤ[U], G) → Ext^n (ℤ[pt]/ℤ[U'], G')` for all `n`, where `U'` is the preimage of `U`
and `G'` is `G` restricted to the elements of `X`. -/
lemma isBijective_relFreeAb_tautologicalSection (U : Subfunctor X) :
    IsBijective (Comparison.restrict (elementsProj X) G) (N := relFreeAb U)
      (relFreeAb.map (U := U.whisker (Comparison.restrict (elementsProj X) G).functor)
        tautologicalSection
        le_rfl) := by
  -- the tautological section maps the sequence `ℤ[U'] → ℤ[pt] → ℤ[pt]/ℤ[U']` of the preimage
  -- `U'` of `U` to the restriction of `ℤ[U] → ℤ[X] → ℤ[X]/ℤ[U]`. Five lemma for the long exact
  -- sequences: the comparison is bijective on `U` and on `X` (`hasUniversalPoints_elements`), hence
  -- on the quotient.
  let c₀ := Comparison.restrict (elementsProj X) G
  exact ((pull_hom_contravariant (relFreeAb.shortExact U).2 (relFreeAb.shortExact _).2 c₀
        { τ₁ := freeAbMap ((U.whisker c₀.functor).fromPreimage tautologicalSection)
          τ₂ := freeAbMap tautologicalSection
          τ₃ := relFreeAb.map (U := U.whisker c₀.functor) tautologicalSection le_rfl
          comm₁₂ := freeAb.hom_ext
          comm₂₃ := rfl }).five_lemma
      (hasUniversalPoints_elements.isBijective_subfunctor U)).mp
        hasUniversalPoints_elements.isBijective

/-! ### Total cohomology over a slice -/

/-- A comparison is bijective on total cohomology (restrict along `c.functor`, push along
`c.coeffHom`, then pull back along `α`) if and only if it is bijective in each degree. -/
lemma bijective_totalH_iff_isBijective {α : N' ⟶ c.functor ⋙ N} :
    (Bijective fun x : TotalH N F ↦
        pullbackAlong α (TotalH.mapThenComp (restrictAlong c.functor) (TotalH.homClass c.coeffHom)
          x)) ↔
      c.IsBijective α := by
  -- the map on total cohomology is the direct sum of the maps `c.pull α n`
  have h_total_eq_sum :
      (TotalH.comp (.homClass α)).comp
          (TotalH.mapThenComp (N := N) (restrictAlong _) (.homClass c.coeffHom)) =
        DirectSum.map (c.pull α) := by
    ext n x : 2
    calc
      TotalH.comp (.homClass α)
        (TotalH.comp (TotalH.map (restrictAlong c.functor) (.of _ n x)) (.homClass c.coeffHom))
      _ = TotalH.comp (.homClass α)
          (.of _ n (H.push _ c.coeffHom n (x.mapExactFunctor (restrictAlong c.functor)))) := by
        rw [TotalH.map_of, of_comp_homClass]
        rfl
      _ = .of _ n (c.pull α n x) := pullbackAlong_of ..
      _ = DirectSum.map (c.pull α) (.of _ n x) := by rw [DirectSum.map_of]
  -- a direct sum of maps is bijective if and only if each summand is
  show Bijective ((TotalH.comp (.homClass α)).comp
    (TotalH.mapThenComp (N := N) (restrictAlong c.functor) (.homClass c.coeffHom))) ↔ _
  rw [h_total_eq_sum]
  exact .trans (.and (DirectSum.map_injective _) (DirectSum.map_surjective _)) forall_and.symm

alias ⟨_, Comparison.IsBijective.bijective_totalH⟩ := bijective_totalH_iff_isBijective

/-- The additive isomorphism from total Ext(N ⊗ ℤ[X], F) to total Ext between the pull-backs of N
and F to the category of elements of X: restrict there, then precompose with
n ↦ n ⊗ [tautological point]. -/
def sliceEquiv :
    TotalH (abTensor N (freeAb X)) F ≃+ TotalH (elementsProj X ⋙ N) (elementsProj X ⋙ F) :=
  -- restrict to the points of `X`, then pull back along
  -- `tensorPoint (freeAbMap tautologicalSection)`, the map `n ↦ n ⊗ [tautological point]`
  AddEquiv.ofBijective ((TotalH.comp (.homClass
    ((tensorPoint (freeAbMap tautologicalSection)).app (elementsProj X ⋙ N)))).comp
      (TotalH.map (restrictAlong (elementsProj X)))) <| by
    -- by dévissage it suffices to treat `N = ℤ[Y]`, `Y` a sum of representable functors
    -- `h_bij`: the comparison is bijective in every degree at `N`
    have h_bij :=
      (devissage (.restrict _ F) (abTensor.flip (freeAb X))
          ((restrictAlong _).whiskerLeft
            (tensorPoint (freeAbMap
              tautologicalSection)))).allBijective_of_allBijective_sigma_reprBy (fun ι c ↦ ?_) N
    · -- bijective in each degree, so bijective on total cohomology
      -- (`using!`: after `simp` the two sides differ only by unfolding `elementsProj`)
      simpa [mapThenComp] using! IsBijective.bijective_totalH h_bij
    · -- the case `N = ℤ[Y]`: `ℤ[Y] ⊗ ℤ[X] = ℤ[Y × X]`, and over the points of `X` the functor `Y`
      -- is the pull-back of the tautological point along the projection `Y × X → X`
      refine (IsCohomEquiv.of_isIso (freeAb.prod (sigma fun i ↦ reprBy (c i)) X)).bij.trans
        (hasUniversalPoints_elements.isBijective_of_isPullback
          (v := lift (𝟙 (elementsProj X ⋙ sigma fun i ↦ reprBy (c i)))
            (toUnit (elementsProj X ⋙ sigma fun i ↦ reprBy (c i)) ≫ tautologicalSection))
          (toUnit (elementsProj X ⋙ sigma fun i ↦ reprBy (c i)))
          (snd (sigma fun i ↦ reprBy (c i)) X) ?_)
        (freeAb.hom_ext fun _ _ ↦ rfl)
      refine isPullback_iff.mpr ⟨fun B z ↦ rfl, fun B w x h_snd ↦ ?_⟩
      -- the unique point over `x` is its first coordinate
      refine ⟨x.fst, ⟨rfl, Prod.ext rfl h_snd.symm⟩, ?_⟩
      rintro z' ⟨_, h_lift⟩
      exact congrArg Prod.fst h_lift

end Theories
end Existence.Variety
end
