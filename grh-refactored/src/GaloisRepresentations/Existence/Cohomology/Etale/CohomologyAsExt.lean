module

public import Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosedLocalInstances
public import GaloisRepresentations.Existence.General.Geometry.AlgebraPoints
public import GaloisRepresentations.Existence.General.Algebra.PreValuationTestRings
public import GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations
public import GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors
public import GaloisRepresentations.Existence.General.Geometry.SchemesOver

/-!
# Cohomology as Ext on a category of tests

Define cohomology of a functor by Ext, comparisons and the condition for Zariski descent.

## Relation to the literature

Source: undetermined. See the source notes in `GaloisRepresentations.Existence.Cohomology.Etale.FilteredLimits` for the mathematical context.
-/

open Existence FormalSeries MatrixAlgebra

namespace FormalSeries.Variety.IsComparableRing
end FormalSeries.Variety.IsComparableRing
namespace Existence.Variety.CoeffAction
end Existence.Variety.CoeffAction
namespace Existence.Variety.H
end Existence.Variety.H

@[expose] public section

noncomputable section

/-!
## Cohomology as Ext, comparisons and Zariski descent

* `Existence.Variety.Comparison`: a comparison of two theories, with the induced map
  `Existence.Variety.Comparison.pull`.
* `Existence.Variety.HasPartitions` and `Existence.Variety.HasZariskiDescent`: for tests with rings `ι A`,
  cutting along idempotents, and Zariski descent (a subfunctor that holds near every maximal ideal,
  `Existence.Variety.IsZariskiLocallyTop`, is dense).
-/

section Defs

open CategoryTheory Functor AddCommGrpCat AddMonoidHom Function Abelian Ext FreeAbelianGroup

namespace Existence.Variety
open FormalSeries.Variety

variable (C : Type 1)
  {C' : Type 1} [Category.{0, 1} C] [Category.{0, 1} C']
  {D T : Type*} [Category* D] [Category* T]

-- `HasAbFunctorExt` is a reducible `def` and not an `abbrev`: the kernel then compares these
-- instances by `C` alone instead of unfolding them.
/-- The assertion that Ext groups in the category of functors from C to abelian groups exist,
with values in a larger universe. -/
@[reducible]
def HasAbFunctorExt : Prop := HasExt.{2} (AbFunctor C)

variable {C} {Y E : D ⥤ Type 1} (p : E ⟶ Y) {J : Type 1} (X : J → C ⥤ Type 1)

/-! ### Fibre powers and disjoint unions -/

/-- For p: E → Y, the (m+1)-fold fibre power of E over Y: tuples of m+1 points of E(A) with the
same image in Y(A). -/
def cech (m : ℕ) : D ⥤ Type 1 where
  obj A := {e : Fin (m + 1) → E A // ∀ i j : Fin (m + 1), p.app A (e i) = p.app A (e j)}
  map f := ↾fun e ↦ ⟨fun i ↦ E.map f (e.1 i), fun i j ↦ by simp [e.2 i j]⟩

/-- The projection from the (m+1)-fold fibre power of p: E → Y to E taking the j-th coordinate. -/
def cech.proj (m : ℕ) (j : Fin (m + 1)) : cech p m ⟶ E where
  app _ := ↾fun e ↦ e.1 j

variable {Y E W : C ⥤ Type 1} (ι : C ⥤ CommRingCat.{0}) (R : Type*) [Ring R]
  (N F G : AbFunctor C) (n : ℕ) (U : Subfunctor Y) (φ : C' ⥤ C) (u : W ⟶ Y) (p : E ⟶ Y)

instance : HasAbFunctorExt C := .standard _

/-! ### Cohomology, equivalences and comparisons -/

/-- The group Ext^n(N,F) in the category of functors from C to abelian groups; for N = Z[Y] it
is the cohomology H^n(Y,F). -/
abbrev H : Type 2 := Abelian.Ext N F n

/-- A functor from C to small abelian groups, regarded as taking values in abelian groups of the
next universe. -/
def liftCoeff (F : C ⥤ Ab.{0}) : AbFunctor C := F ⋙ AddCommGrpCat.uliftFunctor

/-- For α: N' → N, the homomorphism Ext^n(N,F) → Ext^n(N',F) given by precomposition with α. -/
def H.map {N N' : AbFunctor C} (F : AbFunctor C) (α : N' ⟶ N) (n : ℕ) : H N F n →+ H N' F n :=
  (mk₀ α).precomp F n.zero_add

/-- For β: F → F', the homomorphism Ext^n(N,F) → Ext^n(N,F') given by postcomposition with β. -/
def H.push {F F' : AbFunctor C} (β : F ⟶ F') (n : ℕ) : H N F n →+ H N F' n := (mk₀ β).postcomp N rfl

/-- The additive map sending a morphism β: F → G to the induced homomorphism
Ext^n(N,F) → Ext^n(N,G). -/
def H.pushHom : (F ⟶ G) →+ H N F n →+ H N G n :=
  AddMonoidHom.mk' (fun β : F ⟶ G ↦ push N β n) (by simp [push, mk₀_add])

/-- An action of the ring R on the functor F, that is, a ring homomorphism from R to the
endomorphism ring of F. -/
class CoeffAction where
  /-- The ring homomorphism from `R` to the endomorphisms of `F`. -/
  act : R →+* End F

instance [CoeffAction R F] (n : ℕ) : Module R (H N F n) :=
  (ModuleCat.mkOfSMul
    (.comp (.mk' ((extFunctorObj N n).mapEnd F) fun _ _ ↦ End.ext (extFunctorObj N n).map_add)
      CoeffAction.act)).isModule

/-- α: N' → N is an equivalence for F: the pull-back Ext^n(N,F) → Ext^n(N',F) is bijective for
every n. -/
def IsCohomEquiv {N N' : AbFunctor C} (α : N' ⟶ N) : Prop := ∀ n : ℕ, Bijective (H.map F α n)

/-- The comparison from F to itself given by the identity functor of C and the identity of F. -/
abbrev Comparison.id : Comparison F F := of (𝟭 C) (𝟙 F)

/-- For a comparison (φ,β) and α: N' → N∘φ, the homomorphism Ext^n(N,F) → Ext^n(N',F') obtained
by restricting along φ, pushing by β and pulling by α. -/
def Comparison.pull {F : AbFunctor C} {F' : AbFunctor C'} (c : Comparison F F') {N : AbFunctor C}
    {N' : AbFunctor C'} (α : N' ⟶ c.functor ⋙ N) (n : ℕ) : H N F n →+ H N' F' n :=
  (H.map F' α n).comp
    ((H.push (c.functor ⋙ N) c.coeffHom n).comp ((restrictAlong c.functor).mapExtAddHom N F n))

/-! ### Fibre products, points and dense subfunctors -/

/-- The functor sending a natural transformation p between functors D → T to the functor A ↦ p_A
from D to the category of arrows of T. -/
def toArrowFunctor {T : Type*} [Category* T] :
    CategoryTheory.Arrow (D ⥤ T) ⥤ D ⥤ CategoryTheory.Arrow T :=
  (evaluation D T ⋙ mapArrowFunctor (D ⥤ T) T).flip

/-- The functor sending a map p: E → Y of set-valued functors on C to the (m+1)-fold fibre power
of E over Y. -/
def cechFunctor (m : ℕ) : Arrow (C ⥤ Type 1) ⥤ C ⥤ Type 1 :=
  toArrowFunctor ⋙ (whiskeringRight C (Arrow (Type 1)) (Type 1)) (cech Arrow.leftToRight m)

/-- For u: W → Y and p: E → Y, the fibre product of W and E over Y. -/
def fibreProd : C ⥤ Type 1 :=
  CategoryTheory.Functor.mk (fun A ↦ {x : W A × E A // u A x.1 = p A x.2}) fun f ↦
    ↾fun x ↦ ⟨(W.map f x.1.1, E.map f x.1.2), by aesop⟩

/-- The first projection from the fibre product of W and E over Y to W. -/
def fibreProd.fst : fibreProd u p ⟶ W where
  app _ := ↾fun x ↦ x.1.1

/-- The second projection from the fibre product of W and E over Y to E. -/
def fibreProd.snd : fibreProd u p ⟶ E where
  app _ := ↾fun x ↦ x.1.2

/-- The subfunctor U of Y is dense for F: for every point h_A → Y, the inclusion of the preimage
of U in h_A is an equivalence for F. -/
def IsCohomDense : Prop :=
  ∀ (A : C) (y : Y A), IsCohomEquiv F (freeAb.map (U.preimage (pointMap y)).ι)

/-! ### Tests with rings: idempotents and Zariski descent -/

/-- The map `π : A ⟶ B` cuts `A` along the element `e` of the ring `ι A`: (a) `ι π` kills `e`;
(b) every `f : A ⟶ B'` such that `ι f` kills `e` factors uniquely through `π`; (c) `ι π` is
surjective; (d) its kernel lies in the ideal `(e)`. By (a), (c), (d), `ι B = ι A ⧸ (e)`. -/
def IsQuotientByElem {A B : C} (e : ι.obj A) π :=
  ι.map (X := A) (Y := B) π e = 0 ∧
  (∀ (B' : C) (f : A ⟶ B'), ι.map f e = 0 → ∃! g : B ⟶ B', π ≫ g = f) ∧
  Surjective (ι.map π) ∧
  RingHom.ker (ι.map π).hom ≤ Ideal.span {e}

/-- The tests `C`, with rings `ι A`, can be cut along idempotents, compatibly with the coefficients
`F`: each idempotent e ≠ 1 of ι(A) has a `Existence.Variety.IsQuotientByElem` A → B, and
ι(A) ≅ ι(B₁) × ι(B₂) via maps A → B₁, B₂ implies F(A) ≅ F(B₁) × F(B₂). -/
structure HasPartitions where
  /-- Every idempotent `e ≠ 1` of the ring of `A` is killed by a universal map `π : A ⟶ B`, and the
  ring of `B` is the quotient by `e`. -/
  exists_quotient (A : C) (e : ι.obj A) :
      IsIdempotentElem e → e ≠ 1 → ∃ B π, IsQuotientByElem ι (B := B) e π
  /-- If two maps from `A` make the ring of `A` the product of the rings of `B₁` and `B₂`, they make
  the group `F.obj A` the product of `F.obj B₁` and `F.obj B₂`. -/
  bijective_prod {A B₁ B₂ : C} (π₁ : A ⟶ B₁) (π₂ : A ⟶ B₂) :
      Bijective (fun x : ι.obj A ↦ (ι.map (Y := B₁) π₁ x, ι.map (Y := B₂) π₂ x)) →
      Bijective fun x : F.obj A ↦ (F.map π₁ x, F.map π₂ x)

/-- Zariski descent for `F`: a subfunctor `U` of `Y` that is locally everything
(`Existence.Variety.IsZariskiLocallyTop`) is dense for `F` (`Existence.Variety.IsCohomDense`). -/
def HasZariskiDescent : Prop :=
  ∀ ⦃Y : C ⥤ Type 1⦄ ⦃U : Subfunctor Y⦄, IsZariskiLocallyTop ι U → IsCohomDense F U

/-- If the subfunctor `U` of `Y` is locally everything for the rings `ι A`
(`Existence.Variety.IsZariskiLocallyTop`), then its restriction `U.whisker φ` along `φ : C' ⥤ C` is
locally everything for the rings `ι (φ A')`. -/
lemma IsZariskiLocallyTop.whisker {ι : C ⥤ CommRingCat} {U : Subfunctor Y}
    (h : IsZariskiLocallyTop ι U) : IsZariskiLocallyTop (φ ⋙ ι) (U.whisker φ) := by
  intro A y m hm_max
  obtain ⟨a, ha_not_mem, h_mem_of_unit⟩ : ∃ a ∉ m, ∀ (B : C) (f : φ.obj A ⟶ B),
      IsUnit (ι.map f a) → Y.map f y ∈ U B := h (φ.obj A) y m hm_max
  exact ⟨a, ha_not_mem, fun B f ↦ h_mem_of_unit (φ.obj B) (φ.map f)⟩

/-! ### Pointwise surjections, integer relations and products of coefficients -/

variable {R φ} {ι : Type} (F : ι → AbFunctor C) {I V V' : Type*} [Fintype I]

/-- The integers `m i` add up to zero on every fibre of `v`, that is, `∑ m i • [v i] = 0` in the
free abelian group on `V`. -/
def Cancels (m : I → ℤ) (v : I → V) : Prop := ∑ i : I, m i • FreeAbelianGroup.of (v i) = 0

/-- If the integers `m i` cancel on the fibres of `v` and `v'` factors through `v` (equal values
of `v` give equal values of `v'`), then they cancel on the fibres of `v'`. -/
lemma Cancels.mono {m : I → ℤ} {v : I → V} {v' : I → V'} (h : Cancels m v)
    (hv : FactorsThrough v' v) : Cancels m v' := by
  -- Apply to `∑ m i • of (v i) = 0` the additive map that sends `of (v i)` to `of (v' i)`;
  -- it exists because `v'` factors through `v`.
  let g : V → FreeAbelianGroup V' := extend v (of ∘ v') 0
  have hg (i : I) : g (v i) = of (v' i) := (hv.comp_left of).extend_apply 0 i
  unfold Cancels at h ⊢
  calc ∑ i : I, m i • of (v' i)
      = lift g (∑ i : I, m i • of (v i)) := by
        simp [_root_.map_sum, _root_.map_zsmul, lift_apply_of, hg]
    _ = 0 := by rw [h, map_zero]

/-- The projection from the product of the family `F : ι → AbFunctor C` of functors to its i-th
factor F_i. -/
def piAbFunctor.π (i : ι) : piAbFunctor F ⟶ F i where
  app _ := ofHom (Pi.evalAddMonoidHom _ i)

end Existence.Variety

end Defs

end
