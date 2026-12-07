module

public import Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosedLocalInstances
public import GaloisRepresentations.Existence.General.Geometry.AlgebraPoints
public import GaloisRepresentations.Existence.General.Algebra.PreValuationTestRings
public import GaloisRepresentations.Existence.General.Algebra.AbelianFunctorOperations
public import GaloisRepresentations.Existence.General.Algebra.RepresentablePointFunctors
public import GaloisRepresentations.Existence.General.Geometry.SchemesOver
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt

/-!
# Functoriality of cohomology and dimension shifting

Show naturality of comparison, and construct coefficients from modules and their short exact sequences.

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

namespace Existence.Variety
open FormalSeries.Variety

/-!
## Functoriality of cohomology and induction by dimension shifting

For a comparison `c = (φ, β)` (`Existence.Variety.Comparison`), `c.pull α` restricts along the functor
`φ`, pushes by `β` and pulls by `α`.

* `Existence.Variety.Comparison.map_pull_eq_pull_map`, `Existence.Variety.Comparison.pull_push`,
  `Existence.Variety.Comparison.pull_trans`: comparisons commute with pull-back and push-forward, and they
  compose.
-/

section Functoriality

open CategoryTheory Limits Abelian.Ext Functor Function H ShortComplex ShortExact

variable {D : Type _}
  {C C' C'' : Type 1} [Category D] [Category C] [Category C'] [Category C'']
  {F G N M K : AbFunctor C} {F' G' N' M' : AbFunctor C'} {F'' N'' : AbFunctor C''} {n : ℕ}
  (c : Comparison F F') (c' : Comparison F' F'') (a' : M' ⟶ N') (a : N' ⟶ c.functor ⋙ N)
  (α' : K ⟶ M) (α : M ⟶ N) (β : F ⟶ G) (β' : G ⟶ K) (Ξ : (D ⥤ Ab) ⥤ AbFunctor C')
  {R : Type _} [Ring R]

/-! ### Induction on classes and exact functors -/

/-- A ring `R` acting on `F` acts on `Ext^n(N,F)` by push-forward along the endomorphism of `F`
by which `r` acts. -/
lemma H.smul_eq_push [CoeffAction R F] (r : R) (x : H N F n) : r • x = push N
  (CoeffAction.act r : End F).asHom n x := rfl

variable (R)
  {Φ Ψ : (C ⥤ Ab) ⥤ AbFunctor C'} [IsExactFunctor (D := C) (C' := C') Φ] [IsExactFunctor Ψ]
  {Θ : (C' ⥤ Ab) ⥤ AbFunctor C''} [IsExactFunctor (D := C') (C' := C'') Θ] (η : Φ ⟶ Ψ) (x : H N F n)

/-- Induction on Ext classes out of `N`: a property `P` holds for every class `x` in `Ext^n(N,F)` if
it holds for the classes `mk₀ f` of morphisms `f : N ⟶ F` (`h₀`) and, for each short exact
sequence `S` of functors `0 → S.X₁ → S.X₂ → S.X₃ → 0` and each `y` in `Ext^n(N,S.X₃)`, passes from
`y` to its image in `Ext^{n+1}(N,S.X₁)` under the connecting class (`h`). -/
@[induction_eliminator]
lemma H.dimension_shift_induction {P : ∀ {F : AbFunctor C} {n : ℕ}, H N F n → Prop}
    (h₀ : ∀ (F : AbFunctor C) (f : N ⟶ F), P (F := F) (n := 0) (mk₀ f))
    (h : ∀ (S : ShortComplex (AbFunctor C)) (hS : ShortExact S) (n : ℕ) (y : H N S.X₃ n),
      P y → P (y.comp hS.extClass rfl)) :
    P x := by
  -- Dimension shifting: induction on the degree `n`, for all coefficients `F` at once.
  induction n generalizing F with
  | zero =>
    obtain ⟨f, rfl⟩ := (mk₀_bijective N F).surjective x
    exact h₀ F f
  | succ n ih =>
    -- Embed `F` in an injective object `I`; `x` dies in `Ext^{n+1}(N,I)`, so it is the image of a
    -- class on the cokernel `I/F` under the connecting map.
    let S : ShortComplex (AbFunctor C) :=
      ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
    have hS : ShortExact S := ⟨exact_cokernel (Injective.ι F)⟩
    obtain ⟨y, rfl⟩ : ∃ y : H N S.X₃ n, y.comp hS.extClass rfl = x :=
      x.covariant_sequence_exact₁ N hS (eq_zero_of_injective _) rfl
    exact h S hS n y (ih y)

set_option backward.isDefEq.respectTransparency false

lemma mapExactFunctor_mapExactFunctor :
    (x.mapExactFunctor Φ).mapExactFunctor Θ = x.mapExactFunctor (Φ ⋙ Θ) := by
  induction x with
  | h₀ F f => simp [mapExactFunctor_mk₀]
  | h S hS n x ih => simp [ih, mapExactFunctor_comp, mapExactFunctor_extClass]

/-- For a natural transformation η: Φ → Ψ of exact functors and x in Ext^n(N,F), pushing Φ(x)
forward along η_F equals pulling Ψ(x) back along η_N, in Ext^n(ΦN,ΨF). -/
lemma mapExactFunctor_naturality :
    push (Φ.obj N) (η F) n (x.mapExactFunctor Φ) =
      H.map (Ψ.obj F) (η N) n (x.mapExactFunctor Ψ) := by
  induction x with
  | h₀ => simp [H.push, mapExactFunctor_mk₀, H.map]
  | h S hS n x ih =>
    -- The connecting classes of `Φ S` and `Ψ S` are compatible with `η` (`h_nat`). After
    -- unfolding, reassociate the composites and use `h_nat`, then `ih`.
    have h_nat : (hS.map_of_exact Φ).extClass.comp (mk₀ (η.app S.X₁)) (add_zero 1) =
        (mk₀ (η.app S.X₃)).comp (hS.map_of_exact Ψ).extClass (zero_add 1) :=
      extClass_naturality (hS.map_of_exact Φ) (hS.map_of_exact Ψ) (mapNatTrans S η)
    simp_all [← comp_assoc_of_second_deg_zero, comp_assoc (h₂₃ := rfl), H.push, H.map,
      mapExactFunctor_comp, mapExactFunctor_extClass]

namespace H

@[simp]
lemma map_id : map F (𝟙 N) n x = x := by simp [map]

lemma map_comp : map F (α' ≫ α) n x = map F α' n (map F α n x) := by simp [map]

lemma push_comp : push N (β ≫ β') n x = push N β' n (push N β n x) := by simp [H.push]

/-- The additive map sending a morphism α: M → N to the pull-back Ext^n(N,F) → Ext^n(M,F). -/
def mapHom (F M N : AbFunctor C) (n : ℕ) : (M ⟶ N) →+ H N F n →+ H M F n :=
  AddMonoidHom.mk' (fun α : M ⟶ N ↦ map F α n) (by simp [map, mk₀_add])

lemma map_push : map G α n (push N β n x) = push M β n (map F α n x) := by simp [map, H.push]

/-- For a ring R acting on F and α: M → N, the pull-back Ext^n(N,F) → Ext^n(M,F) as an R-linear
map. -/
def mapₗ (F : AbFunctor C) [CoeffAction R F] (α : M ⟶ N) (n : ℕ) : H N F n →ₗ[R] H M F n :=
  { map F α n with map_smul' r := map_push α (CoeffAction.act r : End F).asHom }

lemma mapExactFunctor_restrictAlong_id : x.mapExactFunctor (restrictAlong (𝟭 C)) = x := by
  induction x with
  | h₀ F f => simp [mapExactFunctor_mk₀, show (𝟭 C).whiskerLeft f = f from rfl]
  | h S hS n x ih => simp [ih, mapExactFunctor_comp, mapExactFunctor_extClass]

end H

/-- An isomorphism `α : M ⟶ N` induces bijections `Ext^n(N,F) → Ext^n(M,F)` in every degree. -/
lemma IsCohomEquiv.of_isIso [IsIso α] : IsCohomEquiv F α := by
  intro n
  -- pull-back along `inv α` is inverse to pull-back along `α`
  refine bijective_iff_has_inverse.mpr ⟨map F (inv α) n, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    simp [← H.map_comp]

/-- If `γ : F ⟶ G` and `γ' : F' ⟶ G'` intertwine the coefficient maps of two comparisons with the
same functor `c.functor`, then the comparison maps commute with push-forward along `γ` and `γ'`. The
target of `α` is `c.functor ⋙ N`, written through the comparison `⟨c.functor, β⟩`. -/
lemma Comparison.pull_push (β : c.functor ⋙ G ⟶ G') (γ : F ⟶ G) (γ' : F' ⟶ G')
    (h : whiskerLeft c.functor γ ≫ β = c.coeffHom ≫ γ')
    (α : N' ⟶ { functor := c.functor, coeffHom := β : Comparison G G' }.functor ⋙ N) (x : H N F n) :
    pull ⟨c.functor, β⟩ α n (push N γ n x) = push N' γ' n (c.pull α n x) := by
  -- after unfolding, both sides push along `whiskerLeft c.functor γ ≫ β = c.coeffHom ≫ γ'`
  simp [h, pull, H.map, H.push, mapExtAddHom, mapExactFunctor_comp, mapExactFunctor_mk₀]

@[simp]
lemma Comparison.id_pull : (id F).pull α = H.map F α := by
  ext n x
  simp [mapExactFunctor_restrictAlong_id, x.comp_mk₀_id, pull, H.map, H.push, mapExtAddHom]

/-- The composite of comparisons (φ,β) from F to F' and (φ',β') from F' to F'': the functor φ∘φ'
with the map Fφφ' → F'φ' → F''. -/
abbrev Comparison.trans : Comparison F F'' where
  functor := c'.functor ⋙ c.functor
  coeffHom := c'.functor.whiskerLeft c.coeffHom ≫ c'.coeffHom

variable {c c' a a' α' α}

/-- If `α' : K ⟶ M` induces bijections on cohomology with coefficients `F`, then `α' ≫ α` does if
and only if `α : M ⟶ N` does. -/
lemma IsCohomEquiv.comp_iff (h' : IsCohomEquiv F α') :
    IsCohomEquiv F (α' ≫ α) ↔ IsCohomEquiv F α := by
  refine forall_congr' fun n ↦ ?_
  rw [show ⇑(H.map F (α' ≫ α) n) = H.map F α' n ∘ H.map F α n from funext (H.map_comp α' α)]
  exact (h' n).of_comp_iff' _

namespace Comparison

/-- The comparison map of `(𝟭 C, β)` along the identity of `N` is the push-forward along `β`. -/
lemma pull_id_eq_push : pull ⟨𝟭 C, β⟩ (𝟙 N) n = push N β n := by
  ext
  simp [mapExactFunctor_restrictAlong_id, pull, H.map, H.push, mapExtAddHom]

/-- For `η : φ ⟶ ψ` and `β : ψ ⋙ F ⟶ F'`, moving `η` from the coefficient map (`η F` before
`β`) to the source map (`η N` after `α`) does not change the comparison map. The target of `α` is
`φ ⋙ N`, written through the comparison `⟨φ, whiskerRight η F ≫ β⟩`. -/
lemma pull_whiskerRight {φ ψ : C' ⥤ C} (η : φ ⟶ ψ) (β : ψ ⋙ F ⟶ F')
    (α : N' ⟶ { functor := φ, coeffHom := whiskerRight η F ≫ β : Comparison F F' }.functor ⋙ N) :
    pull ⟨φ, whiskerRight η F ≫ β⟩ α n = pull ⟨ψ, β⟩ (α ≫ whiskerRight η N) n := by
  ext x
  -- `η` induces a map of restriction functors; push its naturality by `β` and pull it by `α`.
  have h_nat : push (φ ⋙ N) (whiskerRight η F) n (x.mapExactFunctor (restrictAlong φ)) =
      H.map (ψ ⋙ F) (whiskerRight η N) n (x.mapExactFunctor (restrictAlong ψ)) :=
    mapExactFunctor_naturality ((whiskeringLeft C' C Ab).map η) x
  change H.map F' α n (push (φ ⋙ N) (whiskerRight η F ≫ β) n
      (x.mapExactFunctor (restrictAlong φ))) =
    H.map F' (α ≫ whiskerRight η N) n (push (ψ ⋙ N) β n (x.mapExactFunctor (restrictAlong ψ)))
  rw [H.push_comp, h_nat, H.map_comp, ← H.map_push]

/-! ### Squares and composites of comparisons -/

/-- The comparison `c` is natural in the source of cohomology: if `a' : M' ⟶ N'` lies over
`α : M ⟶ N`, in the sense that the square formed with `a` and `b` commutes, then pulling a class
back by `c` along `a` and then along `a'` is pulling it back along `α` and then by `c` along `b`. -/
lemma map_pull_eq_pull_map {a' : M' ⟶ N'} {a : N' ⟶ c.functor ⋙ N} {α : M ⟶ N}
    {b : M' ⟶ c.functor ⋙ M} (h_comm : a' ≫ a = b ≫ whiskerLeft c.functor α) (n : ℕ) (x : H N F n) :
    H.map F' a' n (c.pull a n x) = c.pull b n (H.map F α n x) := by
  -- both sides precompose the restricted and pushed class with one side of the square
  simp [H.map, pull, H.push, mapExtAddHom, mapExactFunctor_comp, mapExactFunctor_mk₀, h_comm]

/-- Comparison maps compose. Applying the comparison map of c along a and then that of c' along α'
gives the comparison map of the composite `Existence.Variety.Comparison.trans` c c', taken along
`α' ≫ whiskerLeft c'.functor a`, the map `a` restricted along the functor of c'. -/
lemma pull_trans {α' : N'' ⟶ c'.functor ⋙ N'} (x : H N F n) :
    c'.pull α' n (c.pull a n x) = (c.trans c').pull (α' ≫ whiskerLeft c'.functor a) n x := by
  -- restricting along `c.functor` and then along `c'.functor` is restricting along
  -- `c'.functor ⋙ c.functor`
  have h_restrict : (x.mapExactFunctor (restrictAlong c.functor)).mapExactFunctor
    (restrictAlong c'.functor) =
      x.mapExactFunctor (restrictAlong (c'.functor ⋙ c.functor)) :=
    mapExactFunctor_mapExactFunctor x
  simp [h_restrict, pull, H.map, H.push, mapExtAddHom, mapExactFunctor_comp, mapExactFunctor_mk₀]

end Comparison

end Functoriality

end Existence.Variety

/-!
## Module coefficients and points of an `R`-scheme in `k`-algebras

* `Existence.Variety.algPoints`: a scheme `X` over `R` gives the functor `A ↦ X(A)` on commutative
  `k`-algebras.
-/

section AlgebraPoints

open CategoryTheory AlgebraicGeometry CommRingCat Functor

namespace Existence.Variety
open FormalSeries.Variety

variable {k : Type} [CommRing k] {C : Type 1} [Category C] (F : C ⥤ ModuleCat k)

/-- A functor F from C to k-modules, regarded as a functor to abelian groups, so that it can
serve as the coefficients of cohomology. -/
def moduleCoeff : AbFunctor C := liftCoeff (F ⋙ forget₂ (ModuleCat k) Ab)

/-- The ring `k` acts on `moduleCoeff F` through the action of `k` on the values of `F`. -/
instance : CoeffAction k (moduleCoeff F) where
  act :=
    .comp ⟨((whiskeringRight ..) (forget₂ .. ⋙ AddCommGrpCat.uliftFunctor)).mapEnd F, rfl, by tauto⟩
      (algebraMap ..)

end Existence.Variety

end AlgebraPoints

namespace Existence.Variety
open FormalSeries.Variety

open CategoryTheory Functor

variable {S : Type _} [CommRing S]

/-- For an additive functor `F` of modules, `moduleCoeff F` is additive. -/
instance (F : ModuleCat S ⥤ ModuleCat S) [F.Additive] : (moduleCoeff F).Additive :=
  instAdditiveComp ..

end Existence.Variety

noncomputable section

namespace Existence.Variety
open FormalSeries.Variety

open CategoryTheory

/-- The multiplicative group: the functor sending a commutative ring R to its unit group R^×,
written additively. `liftCoeff` wraps each value in `ULift`, so for `u : Gm A` the underlying unit
is `u.down`. -/
def Gm : AbFunctor CommRingCat :=
  liftCoeff (forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp)

end Existence.Variety

end
namespace Existence.Variety
open FormalSeries.Variety

open CategoryTheory CoeffAction

variable {C : Type 1} [Category C] {S : Type} [CommRing S]
  {Φ : C ⥤ ModuleCat S} {G : AbFunctor C}

/-- The sequence `0 → Φ → Φ → G → 0` formed by multiplication by `a` and by `q` is short exact. -/
abbrev ModShortExact (a : S) (q : moduleCoeff Φ ⟶ G) : Prop :=
  ∃ zero_comp : End.asHom (act a) ≫ q = 0,
    (ShortComplex.mk (End.asHom (act a)) q zero_comp).ShortExact

end Existence.Variety

end
