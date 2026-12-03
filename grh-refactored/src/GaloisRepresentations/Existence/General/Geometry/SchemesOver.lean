module

public import Foundations.LinearAlgebra.Base

/-! # Group objects and affine schemes over a base -/

open MatrixAlgebra

@[expose] public section

namespace Existence.Variety

open CategoryTheory AlgebraicGeometry Spec Over MorphismProperty AddMonObj

/-- The pull-back of an affine morphism `f` along a point `Spec C ⟶ Y` is `Spec` of a ring map
`C ⟶ P`. -/
lemma exists_isPullback_SpecMap {X Y : Scheme} (f : X ⟶ Y) [IsAffineHom.{0} f] {C : CommRingCat}
    (i : Spec C ⟶ Y) :
    ∃ (P : CommRingCat) (φ : C ⟶ P) (j : Spec P ⟶ X),
      IsPullback j (Spec.map (R := C) (S := P) φ) f i := by
  -- The pull-back is affine over `Spec C`, so it is `Spec` of its ring of global sections.
  let e : Spec Γ(Limits.pullback f i, ⊤) ≅ Limits.pullback f i := (Scheme.isoSpec _).symm
  refine ⟨Γ(Limits.pullback f i, ⊤), Spec.preimage (e.hom ≫ Limits.pullback.snd f i),
    e.hom ≫ Limits.pullback.fst f i, ?_⟩
  exact .of_iso_pullback ⟨by simp [Limits.pullback.condition]⟩ e rfl (Spec.map_preimage _).symm

end Existence.Variety

noncomputable section

namespace Existence

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Adjunction
  CommRingCat Over Equiv Obj AddMonObj AddGrpObj Functor

variable {S : Scheme.{0}} {X Y : Over S} (f : X ⟶ Y)

/-- An isomorphism over `S` is an isomorphism of schemes. -/
instance [IsIso f] : IsIso f.left := map_isIso (forget S) f

/-- A morphism `f` over `S` from a proper `S`-scheme to a separated `S`-scheme is proper; `f.1`
is the underlying morphism of schemes `f.left`. -/
instance [IsProper X.hom] [IsSeparated Y.hom] : IsProper f.1 := by
  -- `f.left ≫ Y.hom` is the proper structure morphism `X.hom`
  have h_comp : IsProper (f.left ≫ Y.hom) := by simpa
  exact IsProper.of_comp f.left Y.hom

/-- Smoothness of relative dimension `d` is stable under base change: if `f : X ⟶ S` is smooth of
relative dimension `d`, so is the projection `X ×_S Y ⟶ Y` for any `g : Y ⟶ S`. -/
instance {X Y S : Scheme} {d : ℕ} (f : X ⟶ S) (g : Y ⟶ S) [SmoothOfRelativeDimension d f] :
    SmoothOfRelativeDimension d (Limits.pullback.snd f g) :=
  (smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback (.of_hasPullback f g)
    inferInstance

/-- The spectrum of an R-algebra B, as a scheme over Spec R. -/
abbrev specOver (R B : Type) [CommRing.{0} R] [CommRing B] [Algebra R B] :
    Over (Spec (CommRingCat.of R)) :=
  Over.mk (Spec.map (ofHom (algebraMap R B)))

end Existence

end

namespace Existence

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Adjunction
  CommRingCat Over Equiv Obj AddMonObj AddGrpObj Functor

variable {S : Scheme.{0}} (A : Over S)

/-- A commutative group object in schemes over `S`: an additive group object whose addition is
commutative. -/
class abbrev AddObj :=
  AddGrpObj A, IsCommAddMonObj A

attribute [instance] Hom.addCommGroup

export AddMonObj (comp_add add_comp comp_nsmul nsmul_comp comp_zero)

end Existence

namespace Existence.Variety

open CategoryTheory AlgebraicGeometry

variable {R : CommRingCat} {Z W : Over (Spec R)} (c : W ⟶ Z)

/-- `c : W ⟶ Z` is a Galois covering with the finite group `Δ`, which acts on `W` through `a`:
every `a δ` is an automorphism of `W` over `Z`, `c` is surjective, and on points with values in
fields of characteristic `0`, `Δ` acts simply transitively on each fibre of `c`. -/
structure IsGaloisCovering {Δ : FiniteGrp.{0}} (a : Δ →* CategoryTheory.End W) where
  /-- Every `δ ∈ Δ` acts over `Z`: `a δ` followed by `c` is `c`. -/
  comp_eq (δ : Δ) : (a δ).asHom ≫ c = c
  /-- The morphism of schemes underlying `c` is surjective. -/
  surjective : Surjective c.left
  /-- Two points with values in a field of characteristic 0 and with the same image under `c` differ
  by a unique element of `Δ` (`c.1` and `(a δ).1` are the underlying morphisms of schemes). -/
  torsor (k : Type*) [Field k] [CharZero k] (x y : Spec (CommRingCat.of k) ⟶ W.left) :
      x ≫ c.1 = y ≫ c.1 → ∃! g : Δ, x ≫ (a g).asHom.1 = y

end Existence.Variety
