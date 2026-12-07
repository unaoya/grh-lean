module

public import Foundations.PowerSeries.General.Algebra.MultivariatePolynomials
public import GaloisRepresentations.Existence.General.Geometry.ProjectiveSpace
public import GaloisRepresentations.Existence.General.Geometry.SchemesOver
public import GaloisRepresentations.Existence.General.Geometry.LineBundles
public import GaloisRepresentations.Existence.General.Geometry.PicardGroup
public import GaloisRepresentations.Existence.General.Geometry.PointFunctionDescent

/-!
# Absolute Frobenius, Serre's theorem on sections of powers, and projective embeddings

A line bundle (`Existence.LineBundle`) is an open cover `U i` with a cocycle `g i j`, and `L.picClass` is
its class in the additively written Picard group. `Existence.LineBundle.IsLinearSystem` says that the
transition functions behave like the affine coordinates `s j / s i` of a map to a projective space.
The file shows that the absolute `l ^ f`-Frobenius multiplies the class of a linear system by
`l ^ f`.

## Main definitions and results

* `Existence.Variety.absFrobenius f X`: the absolute `l ^ f`-Frobenius of a scheme `X` over a field of
  characteristic `l`. It acts on `B`-valued points through `x ↦ x ^ l ^ f` on `B`
  (`Existence.Variety.comp_absFrobenius`), commutes with all morphisms and fixes the underlying space.
* The instance `Existence.isProper_pi`: the product in `Over S` of a finite family of proper schemes over
  `S` is proper over `S`.
* `Existence.Variety.HasProjEmbedding.of_isClosedImmersion_pi`: if finitely many `S`-schemes have
  projective embeddings over `S`, so does every closed subscheme of their fibre product.

Notions from other files:
* `Existence.LineBundle.pull`, `Existence.LineBundle.pow`: the pull-back of a line bundle along a morphism, and
  its `m`-th tensor power, whose charts are indexed by `m`-tuples of indices.
* `Existence.LineBundle.IsProjEmbedding`: a linear system on a proper scheme whose affine coordinates
  `g i j` separate the ring-valued points of each chart `U i` over the base.
* `Existence.Variety.coordSection`: the `j`-th coordinate `s j` of a linear system as a global section.

## Relation to the literature

Known result: a case of the surjectivity half of Serre's theorem on sections of powers of a
projective embedding.
-/

open Existence FormalSeries MatrixAlgebra

@[expose] public section

universe u v

namespace Existence.Variety
open FormalSeries.Variety

/-! ## The absolute Frobenius and classes of linear systems -/

section AbsoluteFrobenius

open CategoryTheory AlgebraicGeometry CommRingCat LineBundle Spec

/-- If `Spec B` maps to the spectrum of a field `k` of characteristic `l`, then `l = 0` in `B`. -/
lemma natCast_eq_zero_of_over_charP {k : Type} [Field k] {l : ℕ} {B : CommRingCat} [CharP k l]
    (s : Spec B ⟶ Spec ⟨k⟩) : (l : B) = 0 := by
  rw [← map_natCast (preimage s).hom, CharP.cast_eq_zero, map_zero]

variable {k : Type} {l : ℕ} [Field k] [CharP k l] [Fact l.Prime] (f : ℕ) (X Y : Over (Spec ⟨k⟩))

/-- For a scheme `X` over a field `k` of prime characteristic `l`, there is an endomorphism of the
underlying scheme that acts on `B`-valued points through `x ↦ x ^ l ^ f` on `B`, for every ring
`B`. -/
lemma exists_absFrobenius :
    ∃ F : X.left ⟶ X.left, ∀ (B : CommRingCat) (t : Spec B ⟶ X.left),
      t ≫ F =
        specMap (frobPow (natCast_eq_zero_of_over_charP (l := l) (B := B) (t ≫ X.hom)) f) ≫ t := by
  -- Glue the maps `Spec (x ↦ x ^ l ^ f) ≫ t` over all ring-valued points `t` of `X`.
  let twist (B : CommRingCat) (t : Spec B ⟶ X.left) : Spec B ⟶ X.left :=
    specMap (frobPow (natCast_eq_zero_of_over_charP (l := l) (B := B) (t ≫ X.hom)) f) ≫ t
  -- Ring maps commute with `x ↦ x ^ l ^ f`.
  have frob_comm {A B : CommRingCat} (φ : A ⟶ B) (hA : (l : A) = 0) (hB : (l : B) = 0) :
      φ ≫ ofHom (frobPow hB f) = ofHom (frobPow hA f) ≫ φ := by
    ext x
    simp
  have twist_comp (A B : CommRingCat) (φ : A ⟶ B) (t : Spec A ⟶ X.left) :
      twist B (Spec.map φ ≫ t) = Spec.map φ ≫ twist A t := by
    simp only [twist, ← map_comp_assoc]
    rw [frob_comm]
  -- Glue on the cover of `X` by the single open set `⊤`.
  obtain ⟨F, hF⟩ := exists_hom_of_cover isOpenCover_top (fun (_ : Unit) B t _ ↦ twist B t)
    fun _ _ A B φ t _ _ ↦ twist_comp A B φ t
  exact ⟨F, fun B t ↦ hF () B t landsIn_top⟩

/-- For a scheme `X` over a field `k` of prime characteristic `l`, the absolute `l ^ f`-Frobenius of
the underlying scheme. It acts on `B`-valued points through `x ↦ x ^ l ^ f` on `B`
(`comp_absFrobenius`: `t ≫ absFrobenius f X = specMap (frobPow _ f) ≫ t`, where `frobPow` is that
map on `B` and `specMap` its map on spectra), and this determines it. -/
noncomputable def absFrobenius : X.left ⟶ X.left :=
  (exists_absFrobenius (l := l) f X).choose

lemma comp_absFrobenius {B : CommRingCat} (t : Spec B ⟶ X.left) :
    t ≫ absFrobenius f X =
      specMap (frobPow (natCast_eq_zero_of_over_charP (B := B) (t ≫ X.hom)) f) ≫ t :=
  (exists_absFrobenius f X).choose_spec B t

lemma absFrobenius_comm (g : X.left ⟶ Y.left) : absFrobenius f X ≫ g = g ≫ absFrobenius f Y :=
  -- Test on ring-valued points, where both sides are given by `comp_absFrobenius`.
  hom_ext_of_points (by simp [← Category.assoc, comp_absFrobenius])

lemma absFrobenius_apply (x : X.left) : absFrobenius f X x = x := by
  -- Test on the spectrum of the residue field at `x`, which has a single point.
  let t := X.left.fromSpecResidueField x
  have ht (s : Spec (X.left.residueField x)) : t s = x := X.left.fromSpecResidueField_apply x s
  calc absFrobenius f X x = (t ≫ absFrobenius f X) default := by rw [Scheme.Hom.comp_apply, ht]
    _ = x := by rw [comp_absFrobenius, Scheme.Hom.comp_apply, ht]

/-- Let `L` be a linear system (the data of a map to projective space) on a scheme `X` over a field
of characteristic `l`. The pull-back of `L` along the absolute `l ^ f`-Frobenius has class `l ^ f`
times that of `L` in the additively written Picard group. -/
lemma picClass_pull_absFrobenius {ι : Type} {L : LineBundle X.left ι} (hL : L.IsLinearSystem) :
    l ^ f • L.picClass = (L.pull (absFrobenius f X)).picClass := by
  -- `L.pow (l ^ f)` is indexed by tuples of indices. On the constant tuples its cover is that of
  -- `L` and its cocycle the `l ^ f`-th power of that of `L`.
  rw [← picClass_pow]
  -- The Frobenius does not move the charts.
  have h_opens (a : ι) : (L.pull (absFrobenius f X)).opens a = L.opens a := by
    ext x
    simp [absFrobenius_apply]
  refine picClass_eq_of_le (fun a _ ↦ a) (fun a ↦ ?_) fun a b A t ht ↦ ?_
  · exact le_iInf fun _ ↦ (h_opens a).le
  · -- `L.transition a b` is regular on `L.opens a`, so it commutes with `x ↦ x ^ l ^ f`.
    rw [h_opens] at ht
    have h_frob : L.transition a b A (t ≫ absFrobenius f X) = L.transition a b A t ^ l ^ f := by
      rw [comp_absFrobenius]
      exact hL.isRegularOn_transition a b _ t ht
    simpa [pow] using h_frob

end AbsoluteFrobenius

end Existence.Variety

/-! ## Finite products of proper schemes -/

section ProperProduct

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

/-- A finite product of proper schemes over `S` is proper over `S`. -/
instance Existence.isProper_pi {S : Scheme} {J : Type*} [Finite J] {A : J → Over S}
    [h : ∀ l : J, IsProper (A l).hom] : IsProper (∏ᶜ A).hom := by
  -- Form the product in the category of proper schemes over `S`; the forgetful functor to
  -- `Over S` preserves it.
  let P : MorphismProperty Scheme := @IsProper
  have : P.HasOfPostcompProperty @IsProper :=
    HasOfPostcompProperty.of_le P @IsSeparated @IsProper.toIsSeparated
  let A' (l : J) : P.Over ⊤ S := ⟨A l, h l⟩
  let e := PreservesProduct.iso (Over.forget P ⊤ S) A'
  exact (P.over_iso_iff e).mp (∏ᶜ A').prop

end ProperProduct

/-!
## Projective embeddings of composites and products

The property `Existence.Variety.HasProjEmbedding` (proper, with a finite linear system that separates
points over the base) passes to composites.
-/

namespace Existence.Variety
open FormalSeries.Variety

open CategoryTheory AlgebraicGeometry LineBundle Limits

/-- If `A` has a projective embedding over `X`, and `X` has one over `S`, then `A` has one over `S`,
given by the Segre product of the two linear systems. -/
instance {X S : Scheme} {s : X ⟶ S} {A : Over X} [hA : HasProjEmbedding A.hom]
    [hs : HasProjEmbedding (X := X) (S := S) s] :
    HasProjEmbedding ((Over.map s).obj A).hom := by
  obtain ⟨⟨hA⟩, ⟨hs⟩⟩ := And.intro hA hs
  exact ⟨hA.mul hs⟩

/-- If an `S`-scheme `W` has a closed immersion over `S` into the fibre product of finitely many
`S`-schemes `A l`, each with a projective embedding over `S` (proper, with a finite linear system
that separates points), then `W` has a projective embedding over `S`. -/
lemma HasProjEmbedding.of_isClosedImmersion_pi {S : Scheme} {ι : Type} {W : Over S} [Finite ι]
    {A : ι → Over S}
    (i : W ⟶ ∏ᶜ A) [IsClosedImmersion i.left] [h : ∀ l : ι, HasProjEmbedding (A l).hom] :
    HasProjEmbedding W.hom := by
  choose κ N _ hN using fun l ↦ (hasProjEmbedding_iff (A l).hom).1 (h l)
  have := Fintype.ofFinite ι
  -- The Segre product embeds the fibre product; restrict it to the closed subscheme `W`.
  have h_prod : (LineBundle.pi fun l ↦ (N l).pull (Pi.π A l).left).IsProjEmbedding (∏ᶜ A).hom :=
    isProjEmbedding_pi (Pi.π A) hN (Pi.hom_ext _ _)
  rw [← i.w]
  exact ⟨h_prod.comp i.left⟩

end Existence.Variety
