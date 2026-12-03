module

public import Foundations.LinearAlgebra.Base

/-! # Constructions on set-valued and abelian-group-valued functors -/

open MatrixAlgebra

namespace CategoryTheory.Subfunctor
end CategoryTheory.Subfunctor

@[expose] public section

noncomputable section

namespace Existence.Variety

open CategoryTheory Functor AddCommGrpCat AddMonoidHom Function Abelian Ext FreeAbelianGroup

variable (C : Type 1) {C' : Type 1} [Category.{0, 1} C] [Category.{0, 1} C']
  {D T : Type*} [Category* D] [Category* T]

/-- A functor is applied to an object. -/
scoped instance : CoeFun (D ⥤ T) fun _ ↦ D → T := ⟨obj⟩

/-- A map of functors is applied to an object. -/
scoped instance {F G : D ⥤ T} : CoeFun (F ⟶ G) fun _ ↦ ∀ A : D, F A ⟶ G A := ⟨(·.app)⟩

/-- A subfunctor is applied to an object. -/
scoped instance {F : D ⥤ Type _} : CoeFun (Subfunctor F) fun _ ↦ ∀ A : D, Set (F A) := ⟨(·.obj)⟩

/-- The category of covariant functors from C to abelian groups. -/
abbrev AbFunctor : Type 2 := C ⥤ AddCommGrpCat.{1}

section

variable {C : Type _} [Category C]

/-- The universal property of `freeAb`: for a functor `X` to sets and a functor `Y` to abelian
groups, the bijection between maps ℤ[X] → Y and maps X → Y. -/
abbrev freeAb.homEquiv :
    (X : C ⥤ Type _) → (Y : C ⥤ AddCommGrpCat) →
      (((Functor.whiskeringRight C (Type _) AddCommGrpCat).obj free).obj X ⟶ Y) ≃
        (X ⟶ ((Functor.whiskeringRight C AddCommGrpCat (Type _)).obj (forget AddCommGrpCat)).obj
          Y) := (adj.whiskerRight C).homEquiv

end

section

/-- The category of (small) commutative algebras over a commutative ring k. -/
abbrev CommAlg (k : Type) [CommRing k] : Type 1 := CommAlgCat.{0, 0} k

end

section

/-- For a family of maps f_i : A_i → B_i, the assertion that every f_i is bijective. -/
abbrev AllBijective {ι : Sort*} {A B : ι → Type*} (f : ∀ i : ι, A i → B i) : Prop :=
  ∀ i : ι, Bijective (f i)

end

section

variable {C} {Y E : C ⥤ Type 1} (p : E ⟶ Y)

/-- The property of p: E → Y that E(A) → Y(A) is surjective for every object A. -/
def IsPointwiseSurjective : Prop := ∀ A : C, Surjective (p A)

end

section

variable {C} {Y : C ⥤ Type 1} (ι : C ⥤ CommRingCat.{0}) (U : Subfunctor Y)

/-- The subfunctor `U` of `Y` is locally everything for the rings `ι A`: for every `y ∈ Y(A)` and
maximal ideal `m` of the ring `ι A` there is `a ∉ m` such that `y` maps into `U` along every
`A ⟶ B` that makes `a` invertible. -/
abbrev IsZariskiLocallyTop : Prop :=
  ∀ (A : C) (y : Y.obj A) (m : Ideal (ι.obj A)), Ideal.IsMaximal m →
    ∃ a ∉ m, ∀ (B : C) (f : A ⟶ B), IsUnit (ι.map f a) → Y.map f y ∈ U B

end

section

variable {C}
  {Y : C ⥤ Type 1} (U : Subfunctor Y) (φ : C' ⥤ C)

/-- For a subfunctor U of Y and φ: C' → C, the subfunctor U∘φ of Y∘φ. -/
def _root_.CategoryTheory.Subfunctor.whisker : Subfunctor (φ ⋙ Y) where
  obj A := U (φ A)
  map f := U.map (φ.map f)

end

section

variable {C} (φ : C' ⥤ C)

/-- For φ: C' → C, the functor N ↦ N∘φ from functors on C to functors on C', with values in D. -/
abbrev restrictAlong : (C ⥤ D) ⥤ C' ⥤ D := (whiskeringLeft C' C D) φ

end

section

/-- The functor sending a set-valued functor Y to Z[Y], whose value at A is the free abelian group
on Y(A). -/
def freeAb : (D ⥤ Type 1) ⥤ D ⥤ Ab.{1} := (whiskeringRight D (Type 1) Ab) free

end

section

variable {C} {J : Type 1} (X : J → C ⥤ Type 1)

/-- For a family X_i of set-valued functors on C, the functor sending A to the disjoint union of
the X_i(A). -/
def sigma : C ⥤ Type 1 :=
  CategoryTheory.Functor.mk (fun A ↦ Σ i : J, X i A) fun f ↦ ↾fun x ↦ ⟨x.1, (X x.1).map f x.2⟩

end

end Existence.Variety

end

namespace Existence.Variety

open CategoryTheory Limits Subfunctor Types

variable {C : Type _} [Category C] {Y E : C ⥤ Type 1} {g : E ⟶ Y}

lemma mono_of_app_injective (h : ∀ A : C, Function.Injective (g A)) : Mono g := by
  simpa [g.mono_iff_mono_app, mono_iff_injective] using h

end Existence.Variety
