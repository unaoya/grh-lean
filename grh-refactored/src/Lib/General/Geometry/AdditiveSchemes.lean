module

public import Lib.General.Geometry.SchemesOver
public import Lib.General.Geometry.LineBundles

/-!
# Additive structures on schemes over a base

This file defines the abelian-scheme property and additive morphisms over a base scheme.
It equips pullbacks with their commutative group structure and identifies translation by
a section as an automorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Adjunction
  CommRingCat Over Equiv Obj AddMonObj AddGrpObj Functor

namespace New

variable {S S' : Scheme.{0}} (b : S' ⟶ S) (A : Over S)

/-- The commutative group scheme A over S is an abelian scheme: it is smooth and proper over S,
and multiplication by every m ≠ 0 is surjective. -/
class IsAbelianScheme extends AddObj A, Smooth A.hom, IsProper A.hom where
  /-- Multiplication by every natural number `m ≠ 0` is surjective. -/
  nsmul_surjective : ∀ m ≠ (0 : ℕ), Surjective (m • 𝟙 A).left

variable {A B : Over S} [AddObj A] [AddObj B] (f : A ⟶ B)

/-- The morphism f : A → B of commutative group objects is a homomorphism: composing with f is
additive on U-points for every U. -/
abbrev IsAdditive : Prop := IsAddMonHom f

/-- The pull-back of a commutative group object A along b is a commutative group object. -/
@[irreducible]
instance pullbackAddObj : AddObj ((pullback b).obj A) where
  -- `↓` rewrites with `map_comp` backwards before `simp` visits the subterms
  add_comm := by simp [← LaxBraided.braided_assoc, ↓← map_comp, IsCommAddMonObj.add_comm]

variable (z : 𝟙_ (Over S) ⟶ A)

/-- Translation by a section z of A over S: the S-morphism x ↦ x + z from A to itself. -/
@[simp]
abbrev translation : A ⟶ A := 𝟙 A + toUnit A ≫ z

/-- Translation by `z` is an isomorphism, with inverse the translation by `-z`. -/
instance : IsIso (translation z) where
  out := ⟨translation (-z), by simp [comp_neg, comp_add]⟩

end New
