module

public import GaloisRepresentations.Existence.General.Algebra.FunctorConstructions

/-! # Pointwise constructions and exactness for abelian-group-valued functors -/

open Existence MatrixAlgebra

@[expose] public section

noncomputable section

namespace Existence.Variety

open CategoryTheory CategoryTheory.Limits Functor AddCommGrpCat Function Abelian ShortComplex

section ExactFunctors

variable {D : Type _} {C' : Type 1} [Category D] [Category C']
  (Ξ : (D ⥤ Ab) ⥤ AbFunctor C')

/-- The functor is exact: it is additive and preserves finite limits and finite colimits. -/
class abbrev IsExactFunctor :=
  Additive Ξ, PreservesFiniteLimits Ξ, PreservesFiniteColimits Ξ

end ExactFunctors

variable {C C' : Type 1} [Category.{0, 1} C] [Category.{0, 1} C']

section SumsAndProducts

variable {J : Type 1} (X : J → C ⥤ Type 1) {Y : C ⥤ Type 1}

/-- The inclusion of X_i into the disjoint union of the family of functors X. -/
def sigma.ι (i : J) : X i ⟶ sigma X where
  app _ := ↾fun x ↦ ⟨i, x⟩

/-- For maps f_i: X_i → Y of set-valued functors, the map from the disjoint union of the X_i to
Y that is f_i on X_i. -/
def sigma.desc {ι : Type 1} {X : ι → C ⥤ Type 1} (f : ∀ i : ι, X i ⟶ Y) : sigma X ⟶ Y where
  app A := ↾fun x ↦ (f x.1).app A x.2
  naturality := by aesop (add simp sigma)

variable {ι : Type} (F : ι → AbFunctor C)

/-- For a family `F : ι → AbFunctor C` of abelian-group-valued functors on C (here `ι` is an index
type), the functor sending A to the product of the groups F_i(A). -/
def piAbFunctor : AbFunctor C :=
  CategoryTheory.Functor.mk _ fun f ↦ ofHom (AddMonoidHom.piMap fun i ↦ ((F i).map f).hom)

end SumsAndProducts

variable {D : Type*} [Category D] (F : AbFunctor C) {φ : C' ⥤ C}

/-- A comparison from F on C to F' on C': a functor φ: C' → C (the field `functor`) with a natural
transformation (the field `coeffHom`) β: F∘φ → F'. -/
structure Comparison (F' : AbFunctor C') where of ::
  /-- The functor `C' ⥤ C` between the categories of tests. -/
  functor : C' ⥤ C
  /-- The map from the restriction of `F` along `functor` to `F'`. -/
  coeffHom : functor ⋙ F ⟶ F'

/-- For u: Y' → Y∘φ, the induced map of free abelian group functors Z[Y'] → Z[Y]∘φ. -/
abbrev freeAbMap {Y : C ⥤ Type 1} {Y' : C' ⥤ Type 1} (u : Y' ⟶ φ ⋙ Y) : freeAb Y' ⟶ φ ⋙ freeAb Y :=
  freeAb.map u

/-- A natural transformation with values in a concrete category whose forgetful functor reflects
isomorphisms is an isomorphism if it is bijective at every object. -/
abbrev isoOfAppBijective {C : Type*} [Category C] {P : D → D → Type _} {T : D → Type _}
    [∀ X Y, FunLike (P X Y) (T X) (T Y)] {F G : C ⥤ D} [ConcreteCategory D P]
    [(forget D).ReflectsIsomorphisms] (γ : F ⟶ G) (h : AllBijective fun A : C ↦ γ A) :
    F ≅ G :=
  haveI h_iso : IsIso γ := by
    simpa [γ.isIso_iff_isIso_app, ConcreteCategory.isIso_iff_bijective] using h
  asIso γ

/-- Functors from `C` to abelian groups form a Grothendieck abelian category. -/
instance : IsGrothendieckAbelian.{1} (AbFunctor C) :=
  { ab5OfSize := { ofShape := fun _ ↦ inferInstance }
    hasSeparator := .of_equivalence (opOpEquivalence C).congrLeft }

/-- A closed class P of functors D → Ab: (a) P contains every zero functor N (written `𝟙 N = 0`);
(b) for a short exact sequence 0 → X₁ → X₂ → X₃ → 0 with X₁ in P, the middle term X₂ is in P exactly
when the quotient X₃ is. Nothing is asked about X₁ when X₂ and X₃ are in P. -/
def IsClosedClass (P : (D ⥤ Ab.{1}) → Prop) : Prop :=
  (∀ N : D ⥤ Ab, 𝟙 N = 0 → P N) ∧
  ∀ S : ShortComplex (CategoryTheory.Functor.{_, 1, _, 2} D Ab),
    ShortExact S → P S.X₁ → (P S.X₂ ↔ P S.X₃)

end Existence.Variety

end
