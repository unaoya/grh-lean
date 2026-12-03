module

public import GaloisRepresentations.Existence.General.Algebra.FunctorConstructions
public import GaloisRepresentations.Existence.General.Geometry.SchemesOver

/-!
# Points of schemes over commutative algebras

The spectrum functor on algebras yields the functor of points of a scheme over an affine base.
-/

open Existence MatrixAlgebra

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat Functor

namespace Existence.Variety

section

variable {k : Type} [CommRing k]

/-! ### Commutative algebras and functors of points -/

/-- A ring map of k-algebras that respects the structure maps, as a morphism of k-algebras. -/
abbrev CommAlg.homOfRingHom {A T : CommAlg k} (f : A →+* T)
    (e : ∀ (r : k), f.toFun ((algebraMap k A) r) = (algebraMap k T) r) : A ⟶ T :=
  (ConcreteCategory.ofHom ⟨f, e⟩ : A ⟶ T)

variable (k) (k' : Type) [CommRing k'] [Algebra k k'] (R : CommRingCat.{0}) [Algebra R k]

/-- Restriction of scalars along k → k': the functor regarding a commutative k'-algebra as a
k-algebra. -/
def restrictAlg : CommAlg k' ⥤ CommAlg k :=
  CategoryTheory.Functor.mk
    (id (@CommAlgCat.of k _ · _ {Algebra.restrictScalars .. with smul := (algebraMap k k' · • ·)}))
    (@id _ fun f ↦ CommAlg.homOfRingHom f.hom'.toRingHom fun _ ↦ f.hom'.commutes' _)

/-- For an R-algebra k, the contravariant functor from commutative k-algebras to schemes over
Spec R sending A to Spec A, with structure map given by R → k → A. -/
def specAlg : CommAlg k ⥤ (Over (Spec R))ᵒᵖ :=
  { restrictAlg R k ⋙ (algSpec R).rightOp with
    obj A := ⟨Over.mk (Spec.map (ofHom ((algebraMap k A).comp (algebraMap R k))))⟩ }

/-- For an R-algebra k, the functor sending a scheme X over Spec R to its functor of points
A ↦ X(A) on commutative k-algebras A. -/
def algPoints : Over (Spec R) ⥤ CommAlg k ⥤ Type 1 := uliftYoneda.{1} ⋙ restrictAlong (specAlg k R)

/-- For an R-algebra k and a scheme X over Spec R, the functor sending a commutative k-algebra A
to the set X(A) of morphisms Spec A → X over Spec R. -/
abbrev algPointsOf : Over (Spec R) → CommAlg k ⥤ Type 1 := (algPoints k R).obj

end

variable {k : Type} [CommRing k] {R : CommRingCat} [Algebra R k]
  {W : Over (Spec R)} {A B : CommAlg k}

/-- The points X(A) of a scheme X over Spec R with values in the k-algebra A, that is, the
morphisms Spec A → X over Spec R. -/
abbrev PointsIn (X : Over (Spec R)) (A : CommAlg k) : Type 1 := algPointsOf k R X A

/-- For a k-algebra homomorphism φ: A → B and a point y in W(A), the point in W(B) obtained by
composing y with Spec φ. -/
noncomputable abbrev PointsIn.map (φ : A ⟶ B) : PointsIn W A → PointsIn W B :=
  (algPointsOf k R W).map φ

end Existence.Variety

end
