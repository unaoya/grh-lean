module

public import Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosedLocalInstances
public import GaloisRepresentations.Existence.General.Geometry.AlgebraPoints
public import GaloisRepresentations.Existence.General.Algebra.PreValuationTestRings
public import GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations
public import GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors
public import GaloisRepresentations.Existence.General.Geometry.SchemesOver

/-!
# Additive Yoneda and objectwise exactness

Construct projective representables and use them to test exactness in a category of abelian-group-valued functors.

## Relation to the literature

Source: known. Yoneda lemma for free abelian-group-valued representables.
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
## Additive Yoneda and objectwise exactness for functors to abelian groups

* `Existence.Variety.freeAb.desc`, `Existence.Variety.freeAb.hom_ext`: maps out of ℤ[Y] are natural families
  of elements indexed by the points of `Y`.
* `Existence.Variety.homReprEquiv`: the additive Yoneda lemma; it follows that ℤ[h_A] is projective.
* `Existence.Variety.exact_of_app`, `Existence.Variety.shortExact_of_app`: exactness is checked objectwise.
-/

section Representable

open CategoryTheory NatTrans Function FreeAbelianGroup AddCommGrpCat ShortComplex QuotientAddGroup

namespace Existence.Variety
open FormalSeries.Variety

variable {C : Type _} [Category C]
  {F M N : C ⥤ Ab} {Y : C ⥤ Type 1} (A : C) (α : M ⟶ N) (U : Subfunctor Y)

/-- For maps `s A : Y(A) → F(A)` natural in `A` (this is `h`), the morphism ℤ[Y] → F sending each
generator [y] to `s A y`. -/
def freeAb.desc (s : (A : C) → Y.obj A → F.obj A)
    (h : ∀ (A B : C) (f : A ⟶ B) (y : Y.obj A), s B (Y.map f y) = F.map f (s A y)) :
    freeAb.obj Y ⟶ F where
  app A := ofHom (FreeAbelianGroup.lift (s A))
  naturality := by aesop (add simp [freeAb, free])

@[simp]
lemma freeAb.desc_of (s : (A : C) → Y.obj A → F.obj A)
    (h : ∀ (A B : C) (f : A ⟶ B) (y : Y.obj A),
      s B ((ConcreteCategory.hom (Y.map f)) y) = (ConcreteCategory.hom (F.map f)) (s A y))
    (A : C) (y : Y.obj A) :
    desc (F := F) (Y := Y) s h A (FreeAbelianGroup.of y) = s A y := by
  -- at `A` the map is the lift of `s A` to the free abelian group
  show FreeAbelianGroup.lift (s A) (FreeAbelianGroup.of y) = s A y
  exact FreeAbelianGroup.lift_apply_of (s A) y

/-- Two maps ℤ[Y] → F agree if they agree on every generator [y]. -/
lemma freeAb.hom_ext {z z' : freeAb Y ⟶ F}
    (h : ∀ (A : C) (y : Y.obj A), z A (.of y) = z' A (.of y) := by tauto) : z = z' := by
  ext A : 2
  -- at `A` both maps are additive maps out of a free abelian group, so generators decide
  exact AddCommGrpCat.hom_ext (FreeAbelianGroup.lift_ext _ _ (h A))

@[simp]
lemma freeAb.map_of {E : C ⥤ Type 1} (u : E ⟶ Y) (A : C) (y : E.obj A) :
    freeAb.map u A (FreeAbelianGroup.of y) = FreeAbelianGroup.of (u A y) :=
  rfl

/-- The additive Yoneda lemma: maps ℤ[h_A] → F correspond to elements of F(A), compatibly with
addition; here h_A = Hom(A, −) is the functor represented by `A` (`Existence.Variety.reprBy`). -/
def homReprEquiv (F : C ⥤ Ab) : (freeAb (reprBy A) ⟶ F) ≃+ F A :=
  -- The universal property of `freeAb`, then the Yoneda lemma.
  ⟨(freeAb.homEquiv (reprBy A) F).trans uliftCoyonedaEquiv, by tauto⟩

/-- The additive Yoneda bijection is natural in the target: composing with `e : E ⟶ F` corresponds
to applying `e` at `A`. -/
private lemma homReprEquiv_comp {E : C ⥤ Ab} (f : freeAb (reprBy A) ⟶ E) (e : E ⟶ F) :
    homReprEquiv A F (f ≫ e) = e.app A (homReprEquiv A E f) :=
  rfl

/-- The free abelian group ℤ[h_A] on a represented functor is projective. -/
instance : Projective (freeAb (reprBy A)) where
  factors {E X} f e h_epi := by
    -- By `homReprEquiv` a lift of `f` along `e` is a preimage of `homReprEquiv A X f` under the
    -- value of `e` at `A`, which is surjective since `e` is an epimorphism.
    obtain ⟨x, hx⟩ :=
      (AddCommGrpCat.epi_iff_surjective (e.app A)).mp inferInstance (homReprEquiv A X f)
    refine ⟨(homReprEquiv A E).symm x, (homReprEquiv A X).injective ?_⟩
    rw [homReprEquiv_comp, AddEquiv.apply_symm_apply, hx]

/-- The value at `x ∈ N(A)` of a finite sum of maps `N ⟶ F` is the sum of their values. -/
lemma sum_app_apply {ι : Type*} {A : C} {x : N.obj A} [Fintype ι] {g : ι → (N ⟶ F)} :
    (∑ i : ι, g i) A x = ∑ i : ι, g i A x := by
  simp [← homAddEquiv_apply]

/-! ### Cokernels and relative chains -/

/-- The cokernel of a map α: M → N of functors to abelian groups, formed objectwise: A ↦
N(A)/α(M(A)). -/
def abCoker : C ⥤ Ab where
  obj A := AddCommGrpCat.of (N.obj A ⧸ (α A).hom.range)
  map f := ofHom (QuotientAddGroup.map _ _ (N.map f).hom (by simp [LE.le, ← naturality_apply]))

/-- The quotient map N → coker α, sending an element of N(A) to its class modulo α(M(A)). -/
def abCoker.π : N ⟶ abCoker α where
  app A := ofHom (QuotientAddGroup.mk' (α A).hom.range)

/-- The quotient map `abCoker.π α` is an epimorphism. -/
instance : Epi (abCoker.π α) where
  left_cancellation f g h := by
    ext A ⟨x⟩
    -- the class of `x` is the value of `abCoker.π α` at `x`
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h A) x

/-- For a subfunctor `U` of a set-valued functor `Y`, the functor to abelian groups ℤ[Y]/ℤ[U], the
cokernel of the map ℤ[U] → ℤ[Y]. -/
def relFreeAb : C ⥤ Ab := abCoker (freeAb.map U.ι)

/-- For a subfunctor `U` of `Y`, the quotient morphism ℤ[Y] → ℤ[Y]/ℤ[U]. -/
def relFreeAb.π : freeAb Y ⟶ relFreeAb U := abCoker.π (freeAb.map U.ι)

/-- For `x ∈ Y(A)`, the class of the generator [x] in ℤ[Y(A)]/ℤ[U(A)]. -/
abbrev relFreeAb.mk {A : C} (x : Y.obj A) : (relFreeAb U).obj A := π U A (FreeAbelianGroup.of x)

variable {U α} {g : N ⟶ F}

/-- If the maps `α : M ⟶ N` and `g : N ⟶ F` of functors to abelian groups give an exact sequence
`M(A) → N(A) → F(A)` at every object `A`, then `α ≫ g = 0` (the witness `w`) and the short complex
`M ⟶ N ⟶ F` is exact. -/
lemma exact_of_app (h : ∀ A : C, Function.Exact (α A) (g A)) :
    ∃ w : α ≫ g = 0, ShortComplex.Exact ⟨α, g, w⟩ := by
  have h_zero : α ≫ g = 0 := by
    ext A x
    simpa using (h A).apply_apply_eq_zero x
  refine ⟨h_zero, ?_⟩
  -- The evaluation functors jointly reflect isomorphisms, so exactness is checked objectwise.
  -- (The reflection stays inside the call: its target `Ab` has a universe that cannot be named.)
  apply (JointlyReflectIsomorphisms.exact_iff (F := (evaluation C _).obj)
    ⟨NatIso.isIso_of_isIso_app⟩ _).mpr
  exact fun A ↦ (ab_exact_iff_function_exact _).mpr (h A)

/-- If at every object `A` the map `α A` is injective, the sequence `M(A) → N(A) → F(A)` is exact
in the middle and `g A` is surjective, then `α ≫ g = 0` (the witness `w`) and the short complex
`M ⟶ N ⟶ F` of functors to abelian groups is short exact. -/
lemma shortExact_of_app (h_inj : ∀ A : C, Function.Injective (α A))
    (h_exact : ∀ A : C, Function.Exact (α A) (g A)) (h_surj : ∀ A : C, Surjective (g A)) :
    ∃ w : α ≫ g = 0, ShortExact ⟨α, g, w⟩ := by
  obtain ⟨w, hw⟩ := exact_of_app h_exact
  have h_mono : Mono α := by grind [mono_iff_mono_app, AddCommGrpCat.mono_iff_injective]
  have h_epi : Epi g := by grind [epi_iff_epi_app, AddCommGrpCat.epi_iff_surjective]
  exact ⟨w, .mk' hw h_mono h_epi⟩

/-- For `f : N ⟶ F` with `α ≫ f = 0`, the induced morphism `coker α ⟶ F` through which `f`
factors. -/
def abCoker.desc (f : N ⟶ F) (h : α ≫ f = 0) : abCoker α ⟶ F where
  app A :=
    ofHom (QuotientAddGroup.lift (α A).hom.range (f A).hom (by simp [LE.le, ← comp_app_apply, h]))
  naturality := by aesop (add simp abCoker)

/-- For a subfunctor `U` of `Y`, two maps ℤ[Y]/ℤ[U] → F agree if they agree on the class of every
generator [x]. -/
lemma relFreeAb.hom_ext {f g : relFreeAb U ⟶ F}
    (h : ∀ (A : C) (x : Y.obj A), f A (mk U x) = g A (mk U x) := by tauto) :
    f = g := by
  -- the quotient map ℤ[Y] → ℤ[Y]/ℤ[U] is an epimorphism, so it suffices to compare both maps after
  -- it, on generators
  exact (cancel_epi (abCoker.π (freeAb.map U.ι))).mp (freeAb.hom_ext h)

end Existence.Variety

end Representable

end
