module

public import Foundations.LinearAlgebra.Base
public import GaloisRepresentations.Existence.General.Geometry.LineBundles

/-!
# Descent for point functions and morphisms

Glue morphisms along an open cover, evaluate sections on ring-valued points and descend regularity.

## Relation to the literature

Source: known. These are standard facts on line bundles and faithfully flat descent, in the language of ring-valued points.
-/

open MatrixAlgebra

namespace Existence.LandsIn
end Existence.LandsIn
namespace Existence.LineBundle
end Existence.LineBundle
namespace Existence.LineBundle.IsIsomorphic
end Existence.LineBundle.IsIsomorphic
namespace Existence.PointFn
end Existence.PointFn

@[expose] public section

noncomputable section

namespace Existence

/-!
## Gluing of morphisms, evaluation of sections and fpqc descent

* `Existence.PointFn.IsRegularOn.ext_of_dominant_of_isOpenCover`: regular functions are determined by
  their pull-backs along a quasi-compact, scheme-theoretically dominant morphism.
-/

section PointFunctions

open CategoryTheory AlgebraicGeometry TopologicalSpace.Opens Scheme TopCat.Presheaf Hom Spec
  Limits.pullback EffectiveEpi Category IsLocalRing IsOpenImmersion
open TopologicalSpace (IsOpenCover)

variable {X Y : Scheme} {κ : Type}
  {U : X.Opens} {A B : CommRingCat} {f g : PointFn X} {t : Spec A ⟶ X} (p : Y ⟶ X) (s : Γ(X, U))

/-! ### Points that land in an open -/

lemma LandsIn.mono {t : Y ⟶ X} {V : X.Opens} (ht : LandsIn t U) (h_le : U ≤ V) : LandsIn t V :=
  ht.trans (t.preimage_mono h_le)

/-- For a local ring `B`, a point `z : Spec B ⟶ X` lands in `U` exactly when the image of the closed
point lies in `U`. -/
lemma landsIn_iff_mem {z : Spec B ⟶ X} [IsLocalRing B] : LandsIn z U ↔ z (closedPoint B) ∈ U :=
  top_le_iff.trans closed_point_mem_iff.symm

/-- For a local ring `B`, a point `t : Spec B ⟶ Y` lands in some member of an open cover `V` of
`Y`. -/
lemma exists_landsIn_of_isOpenCover {V : κ → Y.Opens} (hV : IsOpenCover V) [IsLocalRing B]
    (t : Spec B ⟶ Y) : ∃ i : κ, LandsIn t (V i) := by
  simpa only [landsIn_iff_mem] using hV.exists_mem (t (closedPoint B))

lemma LineBundle.isOpenCover (M : LineBundle Y κ) : IsOpenCover M.opens := M.cover

/-- For a local ring `B`, a point `t : Spec B ⟶ Y` lands in some member of the open cover
`M.opens` of `Y`. -/
lemma LineBundle.exists_landsIn (M : LineBundle Y κ) [IsLocalRing B] (t : Spec B ⟶ Y) :
    ∃ i : κ, LandsIn t (M.opens i) := exists_landsIn_of_isOpenCover M.isOpenCover t

/-- A morphism that factors through `Spec Γ(X, U) ⟶ X`, for an affine open `U`, lands in `U`. -/
lemma landsIn_fromSpec (hU : IsAffineOpen U) (t : Y ⟶ Spec Γ(X, U)) :
    LandsIn (Y := Y) (t ≫ hU.fromSpec) U := by simp [LandsIn, hU.fromSpec_preimage_self]

/-- A point lands in the image of an open immersion `c : Spec R ⟶ X` exactly when it factors
through `c`. -/
lemma landsIn_opensRange {R : CommRingCat} {c : Spec R ⟶ X} [IsOpenImmersion c] :
    LandsIn t c.opensRange ↔ ∃ φ : R ⟶ A, Spec.map φ ≫ c = t := by
  refine ⟨fun ht ↦ ?_, fun ⟨φ, hφ⟩ ↦ by simp [← hφ, LandsIn]⟩
  have h_range : Set.range t ⊆ Set.range c := Set.range_subset_iff.2 fun y ↦ ht (mem_top y)
  exact ⟨preimage (IsOpenImmersion.lift c t h_range), by simp⟩

/-- A morphism that factors through the inclusion of `U` lands in `U`. -/
lemma landsIn_comp_incl {t : Y ⟶ U} : LandsIn (Y := Y) (t ≫ U.ι) U := by simp [LandsIn]

lemma landsIn_iInf {V : κ → X.Opens} (p : Y ⟶ X) [Finite κ] :
    LandsIn p (iInf V) ↔ ∀ a : κ, LandsIn p (V a) := by simp [LandsIn, ← coe_inj, coe_iInf]

/-! ### Testing and gluing on a cover -/

lemma isOpenCover_top : IsOpenCover fun _ : Unit ↦ (⊤ : Y.Opens) := iSup_const

lemma isOpenCover_preimage {V : κ → X.Opens} (hV : IsOpenCover V) (p : Y ⟶ X) :
    IsOpenCover fun i : κ ↦ p ⁻¹ᵁ V i := p.iSup_preimage_eq_top hV

/-- The intersections of the members of two open covers form an open cover. -/
lemma isOpenCover_inf {ι : Type} {V : κ → Y.Opens} {W : ι → Y.Opens} (hV : IsOpenCover V)
    (hW : IsOpenCover W) : IsOpenCover fun i : κ × ι ↦ V i.1 ⊓ W i.2 := by
  rw [IsOpenCover, ← iSup_inf_iSup, hV.iSup_eq_top, hW.iSup_eq_top, top_inf_eq]

/-- Two morphisms from `Y` are equal if they agree on every ring-valued point that lands in a member
of an open cover `V` of `Y`. -/
lemma hom_ext_of_isOpenCover {V : κ → Y.Opens} (hV : IsOpenCover V) {f g : Y ⟶ X}
    (h : ∀ (i : κ) (A : CommRingCat) (t : Spec A ⟶ Y), LandsIn t (V i) → t ≫ f = t ≫ g) :
    f = g := by
  -- The members of an affine refinement of the cover are such points.
  let 𝒰 : Y.OpenCover := (Y.openCoverOfIsOpenCover V hV).affineRefinement.openCover
  exact 𝒰.hom_ext f g fun k ↦ h k.1 _ (𝒰.f k) landsIn_comp_incl

lemma hom_ext_of_points {f g : Y ⟶ X}
    (h : ∀ (A : CommRingCat) (t : Spec A ⟶ Y), t ≫ f = t ≫ g) : f = g :=
  hom_ext_of_isOpenCover isOpenCover_top fun _ A t _ ↦ h A t

/-- Two morphisms from `Y` are equal if they agree on every ring-valued point that lands in a
trivialising open of a line bundle `M` on `Y`. -/
lemma hom_ext_of_cover (M : LineBundle Y κ) {f g : Y ⟶ X}
    (h : ∀ (i : κ) (A : CommRingCat) (t : Spec A ⟶ Y), LandsIn t (M.opens i) → t ≫ f = t ≫ g) :
    f = g :=
  hom_ext_of_isOpenCover M.isOpenCover h

/-- Gluing on an open cover `V` of `Y`. Attach to each point `t : Spec A ⟶ Y` landing in
`V i` (that is, with image inside it) a morphism `F i A t _ : Spec A ⟶ X`, compatibly with
ring maps `φ : A ⟶ B` and change of the index `i`. Then some `f : Y ⟶ X` has `t ≫ f = F i A t _`
for all such `t`. -/
lemma exists_hom_of_cover {V : κ → Y.Opens} (hV : IsOpenCover V)
    (F : (i : κ) → (A : CommRingCat) → (t : Spec A ⟶ Y) → LandsIn t (V i) → (Spec A ⟶ X))
    (h : ∀ (i j : κ) (A B : CommRingCat) (φ : A ⟶ B) (t : Spec A ⟶ Y)
      (hi : LandsIn t (V i)) (hj : LandsIn (Spec.map φ ≫ t) (V j)),
      F j B (Spec.map φ ≫ t) hj = Spec.map φ ≫ F i A t hi) :
    ∃ f : Y ⟶ X, ∀ (i : κ) (A : CommRingCat) (t : Spec A ⟶ Y) (hi : LandsIn t (V i)),
      t ≫ f = F i A t hi := by
  -- Every morphism of affine schemes comes from a ring map, so `h` applies to it.
  have h_hom (i j : κ) {A B : CommRingCat} (x : Spec B ⟶ Spec A) {t : Spec A ⟶ Y}
      (hi : LandsIn t (V i)) (hj : LandsIn (x ≫ t) (V j)) :
      x ≫ F i A t hi = F j B (x ≫ t) hj := by
    obtain ⟨φ, rfl⟩ := Spec.map_surjective x
    exact (h i j A B φ t hi hj).symm
  -- Two points `t`, `s` give morphisms that agree on the fibre product of `t` and `s`: test on
  -- ring-valued points `r` of it, where both are `F j` of the common point.
  have agree {i j : κ} {A B : CommRingCat} {t : Spec A ⟶ Y} {s : Spec B ⟶ Y}
      (hi : LandsIn t (V i)) (hj : LandsIn s (V j)) :
      fst t s ≫ F i A t hi = snd t s ≫ F j B s hj := by
    refine hom_ext_of_points fun C r ↦ ?_
    have hj_fst : LandsIn ((r ≫ fst t s) ≫ t) (V j) := by
      simpa [condition] using hj.comp (r ≫ snd t s)
    rw [← assoc, ← assoc, h_hom i j _ hi hj_fst, h_hom j j _ hj (hj.comp _)]
    simp only [assoc, condition]
  -- Glue along an affine refinement of the cover.
  let 𝒰 : Y.OpenCover := (Y.openCoverOfIsOpenCover V hV).affineRefinement.openCover
  let G (k : 𝒰.I₀) : 𝒰.X k ⟶ X := F k.1 _ (𝒰.f k) landsIn_comp_incl
  have hG (k l : 𝒰.I₀) : fst (𝒰.f k) (𝒰.f l) ≫ G k = snd (𝒰.f k) (𝒰.f l) ≫ G l :=
    agree landsIn_comp_incl landsIn_comp_incl
  refine ⟨𝒰.glueMorphisms G hG, fun i A t hi ↦ ?_⟩
  -- Compare the glued morphism with `F i A t hi` on the pull-back of the cover along `t`.
  refine Cover.hom_ext (𝒰.pullback₁ t) _ _ fun k : 𝒰.I₀ ↦ ?_
  change fst t (𝒰.f k) ≫ t ≫ 𝒰.glueMorphisms G hG = fst t (𝒰.f k) ≫ F i A t hi
  rw [condition_assoc, 𝒰.ι_glueMorphisms]
  exact (agree hi landsIn_comp_incl).symm

/-- `U ≤ W` holds if every ring-valued point that lands in `U` and in a member of an open cover
`V` of `Y` lands in `W`. -/
lemma le_of_cover {V : κ → Y.Opens} (hV : IsOpenCover V) {U W : Y.Opens}
    (h : ∀ (i : κ) (A : CommRingCat) (t : Spec A ⟶ Y), LandsIn t (V i) → LandsIn t U →
      LandsIn t W) : U ≤ W := by
  -- Test on the point `Spec 𝒪_x → Y`, which lies in an open exactly when `x` does.
  intro x hx
  obtain ⟨i, hi⟩ := exists_landsIn_of_isOpenCover hV (Y.fromSpecStalk x)
  simpa [landsIn_iff_mem] using h i _ _ hi (by simpa [landsIn_iff_mem] using hx)

/-! ### Effective epimorphisms -/

/-- An effective epimorphism of schemes is scheme-theoretically dominant. -/
instance instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_galoisRepresentations
    [EffectiveEpi p] : IsSchemeTheoreticallyDominant p := by
  -- `p` factors through the closed immersion of its image, which is thus an isomorphism.
  have : IsIso p.imageι := ExtremalEpi.isIso p p.toImage p.imageι p.toImage_imageι
  have h_ker : p.imageι.ker = ⊥ := p.imageι.ker_eq_bot_of_isIso
  exact ⟨by rwa [IdealSheafData.ker_subschemeι] at h_ker⟩

namespace PointFn

/-! ### Evaluation of sections -/

/-- At a point `t` that lands in `U`, the function of a section `s` is evaluation of `s` at `t`. -/
lemma ofSection_eq (h : LandsIn t U) (s : Γ(X, U)) : ofSection s A t = evalSection t h s :=
  dite_eq_left h

lemma ofSection_eq_zero (h : ¬LandsIn t U) (s : Γ(X, U)) : ofSection s A t = 0 := dite_eq_right h

/-- Let `W ≤ p ⁻¹ᵁ U`, let `s` be a section over `U`, and let the point `x` land in `W`. The value
at `x` of the pull-back of `s` along `p`, restricted to `W`, is the value of `s` at `x ≫ p`. -/
lemma ofSection_appLE {x : Spec A ⟶ Y} (p : Y ⟶ X) {W : Y.Opens} (h_le : W ≤ p ⁻¹ᵁ U)
    (s : Γ(X, U)) (h : LandsIn x W) :
    ofSection (p.appLE U W h_le s) A x = ofSection s A (x ≫ p) := by
  have h_comp : LandsIn (x ≫ p) U := landsIn_preimage.1 (h.mono h_le)
  have h_eval : evalSection (x ≫ p) h_comp = p.appLE U W h_le ≫ evalSection x h :=
    (appLE_comp_appLE_assoc x p U W ⊤ h_le h (ΓSpecIso A).hom).symm
  simp [ofSection_eq h, ofSection_eq h_comp, h_eval]

lemma isRegularOn_ofSection : (ofSection s).IsRegularOn U := by
  intro A B φ t ht
  have h_eval : evalSection (Spec.map φ ≫ t) (ht.comp _) = evalSection t ht ≫ φ := by
    rw [evalSection, evalSection, assoc, ← ΓSpecIso_naturality, appTop, app_eq_appLE]
    exact (appLE_comp_appLE_assoc (Spec.map φ) t U ⊤ ⊤ ht le_rfl (ΓSpecIso B).hom).symm
  simp [ofSection_eq (ht.comp _), ofSection_eq ht, h_eval]

/-- At a point that lands in `V`, a section over `U` and its restriction to `V` have the same
value. -/
lemma ofSection_map {V : X.Opens} (i : Opposite.op U ⟶ Opposite.op V) (ht : LandsIn t V) :
    ofSection (U := V) (X.presheaf.map i s) A t = ofSection s A t := by
  -- restriction is pull-back along the identity of `X`
  have h_res : X.presheaf.map i = appLE (𝟙 X) U V (leOfHom i.unop) := by
    rw [appLE, Subsingleton.elim i (homOfLE (leOfHom i.unop)).op]
    exact (id_comp _).symm
  rw [h_res, ofSection_appLE (𝟙 X) _ s ht, comp_id]

/-- For `x ∈ U`, the point `Spec 𝒪_x ⟶ X` lands in `U`. -/
lemma landsIn_fromSpecStalk {x : X} (hx : x ∈ U) : LandsIn (X.fromSpecStalk x) U := by
  simpa [landsIn_iff_mem] using hx

/-- A point of an affine open `U` is `Spec` of its evaluation map, followed by
`Spec Γ(X, U) → X`. -/
lemma map_evalSection_fromSpec (hU : IsAffineOpen U) (h : LandsIn t U) :
    Spec.map (evalSection t h) ≫ hU.fromSpec = t := by
  simp [evalSection, hU.SpecMap_appLE_fromSpec t (isAffineOpen_top _) h, IsAffineOpen.fromSpec_top]

/-- Two `A`-valued points of an affine open `U` are equal if all sections over `U` have the same
value at them. -/
lemma point_eq_of_ofSection_eq {x t : Spec A ⟶ X} (hU : IsAffineOpen U) (ht : LandsIn t U)
    (hx : LandsIn x U) (h_val : ∀ s : Γ(X, U), ofSection s A t = ofSection s A x) : t = x := by
  have h_eval : evalSection t ht = evalSection x hx :=
    ConcreteCategory.hom_ext _ _ fun s ↦ by rw [← ofSection_eq ht, ← ofSection_eq hx, h_val]
  rw [← map_evalSection_fromSpec hU ht, h_eval, map_evalSection_fromSpec hU hx]

/-- At the point of an affine open `U` given by a ring map `φ : Γ(X, U) ⟶ A`, the value of `s` is
`φ s`. -/
@[simp]
lemma ofSection_map_fromSpec (hU : IsAffineOpen U) (s : Γ(X, U)) (φ : Γ(X, U) ⟶ A) :
    ofSection s A (Spec.map φ ≫ hU.fromSpec) = φ s := by
  have h_eval : evalSection (Spec.map φ ≫ hU.fromSpec) (landsIn_fromSpec hU _) = φ := by
    apply map_injective
    rw [← cancel_mono hU.fromSpec, map_evalSection_fromSpec]
  rw [ofSection_eq (landsIn_fromSpec hU _), h_eval]

/-- For `x ∈ U`, the value of a section `s` over `U` at the point `Spec 𝒪_x ⟶ X` is the germ of
`s` at `x`. -/
lemma ofSection_fromSpecStalk {x : X} (hx : x ∈ U) (s : Γ(X, U)) :
    ofSection s (X.presheaf.stalk x) (X.fromSpecStalk x) = X.presheaf.germ U x hx s := by
  have h_eval : evalSection (X.fromSpecStalk x) (landsIn_fromSpecStalk hx) =
      X.presheaf.germ U x hx := by
    -- the two restriction maps that occur compose to the identity of `Γ(Spec 𝒪_x, ⊤)`
    simp [evalSection, appLE, fromSpecStalk_app hx, ← Functor.map_comp_assoc,
      Subsingleton.elim _ (𝟙 _)]
  rw [ofSection_eq (landsIn_fromSpecStalk hx), h_eval]

/-- A point of `U` lands in the basic open of the section `s` exactly when the value of `s` there
is a unit. -/
lemma landsIn_basicOpen (h : LandsIn t U) (s : Γ(X, U)) :
    LandsIn t (X.basicOpen s) ↔ IsUnit (ofSection s A t) := by
  -- The preimage of the basic open of `s` is the basic open of its value `a` in `A`, and the
  -- latter is all of `Spec A` exactly when `a` generates the unit ideal.
  have h_preimage : t ⁻¹ᵁ X.basicOpen s = PrimeSpectrum.basicOpen (evalSection t h s) := by
    rw [← top_inf_eq (t ⁻¹ᵁ X.basicOpen s), ← basicOpen_appLE t ⊤ U h s]
    exact basicOpen_eq_of_affine' (t.appLE U ⊤ h s)
  have h_unit (a : A) : PrimeSpectrum.basicOpen a = ⊤ ↔ IsUnit a := by
    simpa using PrimeSpectrum.iSup_basicOpen_eq_top_iff (f := ![a])
  rw [LandsIn, top_le_iff, h_preimage, ofSection_eq h]
  exact h_unit _

/-- The value at `t` of the pull-back of a global section `c` along `p : Y ⟶ X` is the value of `c`
at `t ≫ p`. -/
lemma ofSection_appTop (c : Γ(X, ⊤)) (A : CommRingCat) (t : Spec A ⟶ Y) :
    ofSection (p.appTop c) A t = ofSection c A (t ≫ p) := rfl

/-- An element `r` of a ring `B`, read as a global section of `Spec B`, has the value `φ r` at the
point given by a ring map `φ : B ⟶ A`. -/
lemma ofSection_ΓSpecIso_inv (φ : B ⟶ A) (r : B) :
    ofSection ((ΓSpecIso B).inv r) A (Spec.map φ) = φ r := by
  have h_eval : evalSection (Spec.map φ) landsIn_top = (ΓSpecIso B).hom ≫ φ :=
    ΓSpecIso_naturality φ
  rw [ofSection_eq landsIn_top, h_eval, CommRingCat.comp_apply, Iso.inv_hom_id_apply]

/-- A global section `c` of the open subscheme `U`, read as a section of `X` over `U`, has at
`x ≫ U.ι` the value of `c` at `x`. -/
lemma ofSection_topIso_hom (c : Γ(U, ⊤)) (x : Spec A ⟶ U.toScheme) :
    ofSection (U.topIso.hom c) A (x ≫ U.ι) = ofSection c A x := by
  have h_pull : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := U.ι_appLE U ⊤ (by simp)
  rw [← ofSection_appLE U.ι (by simp) _ landsIn_top, h_pull, Iso.hom_inv_id_apply]

/-- Descent of functions along a flat, surjective, quasi-compact `p : Y ⟶ X`. Let `V` be an open
cover of `Y`. If the functions `f a`, regular on `p ⁻¹ᵁ U ⊓ V a`, agree at points with the same
image in `X`, they are pull-backs of one section over `U`. -/
lemma exists_ofSection_glue (p : Y ⟶ X) [Flat p] [Surjective p] [QuasiCompact p]
    {V : κ → Y.Opens} (hV : IsOpenCover V) (f : κ → PointFn Y)
    (hf : ∀ a : κ, IsRegularOn (f a) (p ⁻¹ᵁ U ⊓ V a))
    (h : ∀ (a b : κ) (A : CommRingCat) (t s : Spec A ⟶ Y), t ≫ p = s ≫ p → LandsIn (t ≫ p) U →
      LandsIn t (V a) → LandsIn s (V b) → f a A t = f b A s) :
    ∃ s : Γ(X, U), ∀ (a : κ) (A : CommRingCat) (t : Spec A ⟶ Y),
      LandsIn (t ≫ p) U → LandsIn t (V a) → ofSection s A (t ≫ p) = f a A t := by
  -- A function is a morphism to the affine line `𝔸 = Spec ℤ[T]`. Glue the `f a` to a morphism
  -- `q` on `p ⁻¹ᵁ U`, descend it along the effective epimorphism `p ⁻¹ᵁ U → U`, and pull back `T`.
  have in_U {Z : Scheme} (r : Z ⟶ Limits.pullback p U.ι) : LandsIn ((r ≫ fst p U.ι) ≫ p) U := by
    simpa only [assoc, condition] using landsIn_comp_incl (t := r ≫ snd p U.ι)
  let 𝔸 : Scheme := Spec (CommRingCat.of (FreeCommRing (Fin 1)))
  obtain ⟨q, hq⟩ : ∃ q : Limits.pullback p U.ι ⟶ 𝔸,
      ∀ (a : κ) (A : CommRingCat) (t : Spec A ⟶ Limits.pullback p U.ι),
        LandsIn t (fst p U.ι ⁻¹ᵁ V a) →
        t ≫ q = specMap (FreeCommRing.lift ![f a A (t ≫ fst p U.ι)]) := by
    refine exists_hom_of_cover (isOpenCover_preimage hV _) _ fun i j A B φ t hi hj ↦ ?_
    have natural : f j B ((map φ ≫ t) ≫ fst p U.ι) = φ (f i A (t ≫ fst p U.ι)) := by
      rw [← hf i φ _ (landsIn_inf.2 ⟨in_U t, landsIn_preimage.1 hi⟩), ← assoc]
      exact h j i B _ _ rfl (in_U _) hj (landsIn_preimage.1 (hi.comp _))
    rw [← map_comp]
    -- both ring maps send the variable to the value in `natural`
    refine congrArg Spec.map (CommRingCat.hom_ext (FreeCommRing.hom_ext fun k ↦ ?_))
    simpa using natural
  -- By `h`, the morphism `q` is constant on the fibres of `p`.
  have descends {Z : Scheme} (a b : Z ⟶ Limits.pullback p U.ι)
      (hab : a ≫ snd p U.ι = b ≫ snd p U.ι) : a ≫ q = b ≫ q := by
    refine hom_ext_of_isOpenCover (isOpenCover_inf (isOpenCover_preimage hV (a ≫ fst p U.ι))
      (isOpenCover_preimage hV (b ≫ fst p U.ι))) fun i A r hr ↦ ?_
    -- At a point `r` of `Z`, `hq` computes both sides; `r ≫ a` and `r ≫ b` have the same image
    -- in `X` by `hab` and `condition`, so the values of the `f` there agree by `h`.
    obtain ⟨ha, hb⟩ : LandsIn ((r ≫ a) ≫ fst p U.ι) (V i.1) ∧
        LandsIn ((r ≫ b) ≫ fst p U.ι) (V i.2) := by simpa using hr
    have h_image : ((r ≫ a) ≫ fst p U.ι) ≫ p = ((r ≫ b) ≫ fst p U.ι) ≫ p := by
      simp [condition, reassoc_of% hab]
    rw [← assoc, ← assoc, hq i.1 A _ ha, hq i.2 A _ hb, h i.1 i.2 A _ _ h_image (in_U _) ha hb]
  let d : U.toScheme ⟶ 𝔸 := desc (snd p U.ι) q descends
  let T : Γ(𝔸, ⊤) := (ΓSpecIso _).inv (FreeCommRing.of 0)
  refine ⟨U.topIso.hom (d.appTop T), fun a A t ht hta ↦ ?_⟩
  -- Factor `t ≫ p` through `U`, and `t` through the fibre product.
  obtain ⟨tU, htU⟩ : ∃ tU : Spec A ⟶ U.toScheme, tU ≫ U.ι = t ≫ p :=
    ⟨_, IsOpenImmersion.lift_fac U.ι (t ≫ p)
      (by simpa [Set.range_subset_iff] using fun y ↦ ht (mem_top y))⟩
  have value : tU ≫ d = specMap (FreeCommRing.lift ![f a A t]) := by
    rw [← lift_snd t tU htU.symm, assoc, fac,
      hq a A (Limits.pullback.lift t tU htU.symm) (by rwa [landsIn_preimage, lift_fst]), lift_fst]
  -- The value of `d^* T` at `tU` is the value of `T` at `tU ≫ d`, which is `f a A t` by `value`.
  rw [← htU, ofSection_topIso_hom, ofSection_appTop, value, ofSection_ΓSpecIso_inv]
  simp

namespace IsRegularOn

/-! ### Regular functions -/

/-- A function that is regular on `U` agrees, at the points of `U`, with the function of a section
over `U`. -/
lemma exists_ofSection (hf : f.IsRegularOn U) :
    ∃ s : Γ(X, U), ∀ (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t U → ofSection s A t = f A t := by
  -- this is descent along the identity of `X`, with the cover of `X` by one open
  simpa using exists_ofSection_glue (𝟙 X) isOpenCover_top (fun _ ↦ f)
    (fun _ ↦ by simpa [IsRegularOn] using hf) (by simp +contextual)

/-- If `f` is regular on `U`, its pull-back along `p : Y ⟶ X` is regular on the preimage of `U`. -/
lemma pull (hf : f.IsRegularOn U) : (f.pull p).IsRegularOn (p ⁻¹ᵁ U) := by aesop_cat

lemma mono (hf : f.IsRegularOn U) {V : X.Opens} (h_le : V ≤ U) : f.IsRegularOn V :=
  fun _ _ φ t ht ↦ hf φ t (ht.mono h_le)

lemma mul (hf : f.IsRegularOn U) {V : X.Opens} (hg : g.IsRegularOn V) :
    (f * g).IsRegularOn (U ⊓ V) := by
  intro A B φ t ht
  obtain ⟨htU, htV⟩ : LandsIn t U ∧ LandsIn t V := landsIn_inf.1 ht
  simp [hf φ t htU, hg φ t htV]

/-- Let `p : Y ⟶ X` be quasi-compact and scheme-theoretically dominant, and let `V` be an open
cover of `Y`. Functions `f`, `g` regular on `U` agree at the points of `U` if their pull-backs
agree at the points of each `p ⁻¹ᵁ U ⊓ V a`. -/
lemma ext_of_dominant_of_isOpenCover (p : Y ⟶ X) [IsSchemeTheoreticallyDominant p]
    [QuasiCompact p] (hf : f.IsRegularOn U) (hg : g.IsRegularOn U)
    {V : κ → Y.Opens} (hV : IsOpenCover V)
    (h : ∀ (a : κ) (A : CommRingCat) (t : Spec A ⟶ Y), LandsIn (t ≫ p) U → LandsIn t (V a) →
      f A (t ≫ p) = g A (t ≫ p))
    (A : CommRingCat) (t : Spec A ⟶ X) (ht : LandsIn t U) : f A t = g A t := by
  -- `f` and `g` come from sections `s`, `s'` over `U`, and pulling back sections along `p` is
  -- injective. The pull-backs have the same germ at every point `x` of `p ⁻¹ᵁ U`.
  obtain ⟨s, hs⟩ := hf.exists_ofSection
  obtain ⟨s', hs'⟩ := hg.exists_ofSection
  have sections_eq : s = s' := by
    refine p.app_injective _ (section_ext Y.sheaf _ _ _ fun x hx ↦ ?_)
    have in_U : LandsIn (Y.fromSpecStalk x) (p ⁻¹ᵁ U) := landsIn_fromSpecStalk hx
    obtain ⟨a, ha⟩ := exists_landsIn_of_isOpenCover hV (Y.fromSpecStalk x)
    -- germs are values at the point `Spec 𝒪_x → Y`, where `h` applies
    change Y.presheaf.germ (p ⁻¹ᵁ U) x hx (p.app U s) = Y.presheaf.germ (p ⁻¹ᵁ U) x hx (p.app U s')
    rw [← ofSection_fromSpecStalk hx, ← ofSection_fromSpecStalk hx, app_eq_appLE,
      ofSection_appLE p le_rfl s in_U, ofSection_appLE p le_rfl s' in_U, hs _ _ in_U, hs' _ _ in_U]
    exact h a _ _ in_U ha
  rw [← hs A t ht, ← hs' A t ht, sections_eq]

/-- Let `p : Y ⟶ X` be quasi-compact and scheme-theoretically dominant, and let `M` be a line
bundle on `Y`. Functions `f`, `g` regular on `U` agree at the points of `U` if their pull-backs
agree at the points of each `p ⁻¹ᵁ U ⊓ M.opens a`. -/
lemma ext_of_dominant (p : Y ⟶ X) (hf : f.IsRegularOn U) (hg : g.IsRegularOn U)
    (M : LineBundle Y κ) [IsSchemeTheoreticallyDominant p] [QuasiCompact p]
    (h : ∀ (a : κ) (A : CommRingCat) (t : Spec A ⟶ Y), LandsIn (t ≫ p) U → LandsIn t (M.opens a) →
      f A (t ≫ p) = g A (t ≫ p))
    (A : CommRingCat) (t : Spec A ⟶ X) (ht : LandsIn t U) : f A t = g A t :=
  hf.ext_of_dominant_of_isOpenCover p hg M.isOpenCover h A t ht

end IsRegularOn

end PointFn

end PointFunctions

end Existence
end
namespace Existence

open CategoryTheory AlgebraicGeometry Spec Over IsLocalRing

variable {X : Scheme} {B : CommRingCat}

/-- A point of X with values in a local ring B lands in some affine open of X. -/
lemma exists_isAffineOpen_landsIn [IsLocalRing B] (t : Spec B ⟶ X) :
    ∃ V : X.Opens, IsAffineOpen V ∧ LandsIn t V := by
  simpa [landsIn_iff_mem] using
    exists_isAffineOpen_mem_and_subset (x := t (closedPoint B)) (U := ⊤) trivial

end Existence
