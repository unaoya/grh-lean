module

public import GaloisRepresentations.Existence.General.Algebra.FunctorConstructions

/-!
# Representable functors and points over a ring

This file defines the functor represented by an object and the map to the base ring for
a functor of points. It includes the functor of points of a scheme over an affine base.
-/

open Existence MatrixAlgebra

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Spec

namespace Existence.Variety

variable {C : Type 1} [Category.{0, 1} C]

/-- The contravariant functor sending an object A of C to the set-valued functor h_A = Hom(A,−),
lifted to the next universe. -/
def reprFunctor : Cᵒᵖ ⥤ C ⥤ Type 1 := uliftCoyoneda.{1} (C := C)

/-- The functor h_A = Hom(A,−) represented by the object A. -/
abbrev reprBy (A : C) : C ⥤ Type 1 := reprFunctor ⟨A⟩

/-- For a morphism f: A → B of C, the map of representable functors h_B → h_A given by
precomposition with f. -/
abbrev reprMap {A B : C} (f : A ⟶ B) :
    reprFunctor.obj (Opposite.op B) ⟶ reprFunctor.obj (Opposite.op A) := reprFunctor.map f.op

/-- The category of covariant functors from (small) commutative rings to sets of the next
universe. -/
abbrev PointFunctor : Type 2 := CommRingCat.{0} ⥤ Type 1

section YonedaPoints

variable {Y E : C ⥤ Type 1} {A : C}

/-- The map h_A → Y corresponding to a point y of Y(A) by the Yoneda lemma. -/
def pointMap {A : C} (y : Y A) : reprBy A ⟶ Y := uliftCoyonedaEquiv.symm y

lemma pointMap_comp (y : E.obj A) (p : E ⟶ Y) : pointMap y ≫ p = pointMap (p A y) := by
  ext
  apply p.naturality_apply

end YonedaPoints

variable {X : PointFunctor} {R : CommRingCat} (s : X ⟶ reprBy R) {B : CommRingCat}

/-- For a morphism s: X → Spec R, the map from the functor of points of X to h_R sending a
point x ∈ X(A) to the ring map R → A whose spectrum is s∘x. -/
def pointsToBase {X : Scheme} {R : CommRingCat} (s : X ⟶ Spec R) :
    Scheme.Spec.rightOp ⋙ uliftYoneda.obj X ⟶ reprBy R where
  -- a point `x : Spec B ⟶ X` goes to the ring map `R ⟶ B` whose spectrum is `x ≫ s`
  app B := ↾fun x ↦ ULift.up (Spec.preimage (x.1 ≫ s))
  naturality := by
    -- the goal is the naturality of `Spec.preimage` under precomposition, after unfolding `h_R`
    delta reprBy reprFunctor
    aesop

/-- For s: X → h_R and a point x ∈ X(B), the ring homomorphism R → B that is the image of x
under s. -/
def baseRingMap (x : X B) : R ⟶ B := (s B x).down

/-- The map of `h_R` along `f : B ⟶ B'` sends a ring map `R ⟶ B` to its composite with `f`. -/
private lemma reprBy_map_down {B' : CommRingCat} (f : B ⟶ B') (y : (reprBy R).obj B) :
    ((reprBy R).map f y).down = y.down ≫ f :=
  rfl

@[simp]
lemma baseRingMap_map {B' : CommRingCat} (f : B ⟶ B') (x : X.obj B) :
    baseRingMap s (X.map (X := B) (Y := B') f x) = baseRingMap s x ≫ f := by
  simp [baseRingMap, NatTrans.naturality_apply, reprBy_map_down]

end Existence.Variety

end
