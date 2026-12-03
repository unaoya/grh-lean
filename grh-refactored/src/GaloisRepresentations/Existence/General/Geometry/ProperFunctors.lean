module

public import GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors

/-!
# Proper functors of points

Properness for a functor over a representable functor consists of a closed diagonal and
a single affine cover for points over valuation rings.
-/

open Existence MatrixAlgebra

@[expose] public section

noncomputable section

open CategoryTheory CommRingCat RingHom Ideal

namespace Existence.Variety

variable {Z : CommRingCat ⥤ Type 1} {D C : CommRingCat} {s : Z ⟶ reprBy D}
  {F : Type} [Field.{0} F]

/-! ### Proper functors -/

/-- The functor `Z` on rings, with structure map `s : Z ⟶ reprBy D`, is proper over `D`: its
diagonal is closed, and it satisfies a valuative criterion with one ring `T` and one point
`a ∈ Z(T)` serving all valuation rings of algebraically closed fields (which includes
quasi-compactness). -/
structure IsProperOver (s : Z ⟶ reprBy D) where
  /-- The diagonal is closed: for points `x`, `y` over `C`, some ideal `I` of `C` is killed exactly
  by the maps `C ⟶ C'` that make `x` and `y` equal. -/
  diagonal_closed (C : CommRingCat) (x y : Z.obj C) :
    ∃ I : Ideal C, ∀ (C' : CommRingCat) (f : C ⟶ C'),
    Z.map f x = Z.map f y ↔ I ≤ ker f.hom
  /-- For one ring `T` and one point `a` over it, each point in an algebraically closed field `K`
  that maps `D` into a valuation ring `O` of `K` is the image of `a` under some `T → O ⊆ K`. -/
  valuative_cover : ∃ (T : CommRingCat) (a : Z.obj T),
    ∀ {K : Type} [Field K] [IsAlgClosed K] (O : ValuationSubring K) (z : Z.obj (of K)),
    (∀ d : D, baseRingMap (B := of K) s z d ∈ O) →
      ∃ u : T ⟶ of O, Z.map (u ≫ ofHom O.subtype) a = z

/-- Two points of a proper functor over `C` are equal if they become equal along a jointly
injective family of ring maps `C ⟶ K j`. -/
lemma IsProperOver.ext_of_jointly_injective (hs : IsProperOver s) {J : Sort*} {K : J → CommRingCat}
    (π : ∀ j : J, C ⟶ K j) (hπ : ∀ c : C, (∀ j : J, π j c = 0) → c = 0) {x y : Z.obj C}
    (h_eq : ∀ j : J, Z.map (π j) x = Z.map (π j) y) :
    x = y := by
  -- The ideal where `x = y` dies under every `π j`, so it is zero; now use the identity map.
  obtain ⟨I, hI⟩ : ∃ I : Ideal C, ∀ (C' : CommRingCat) (f : C ⟶ C'),
      Z.map f x = Z.map f y ↔ I ≤ ker f.hom := hs.diagonal_closed C x y
  have h_le : I ≤ ker (𝟙 C : C ⟶ C).hom := fun c hc ↦
    hπ c fun j ↦ (hI (K j) (π j)).mp (h_eq j) hc
  simpa using (hI C (𝟙 C)).mpr h_le

/-- For `Z` proper over `D` and a valuation subring `U` of a field `F`, the map `Z(U) → Z(F)` is
injective. -/
lemma IsProperOver.injective_map_valuationSubring (hs : IsProperOver s) (U : ValuationSubring F) :
    (Z.map (ofHom U.subtype) ·).Injective := fun _ _ hxy ↦
  hs.ext_of_jointly_injective (fun _ : Unit ↦ ofHom U.subtype) (by simp) fun _ ↦ hxy

end Existence.Variety

end
