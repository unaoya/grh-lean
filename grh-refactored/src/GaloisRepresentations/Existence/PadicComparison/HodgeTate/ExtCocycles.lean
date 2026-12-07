module

public import GaloisRepresentations.Existence.Cohomology.Hodge.Site
public import GaloisRepresentations.Existence.Cohomology.Hodge.ExtSigns
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality

/-!
# Ext¹ classes of cocycles of functors, and contraction on exterior algebras

For functors `N`, `F` from `C` to abelian groups (`Existence.Variety.AbFunctor C`),
`Existence.Variety.TotalH N F = ⨁ₙ Extⁿ(N, F)` is the total Ext group. Its Yoneda product is
`Existence.Variety.TotalH.comp x y`, with `x` first. A morphism `f` gives the class
`Existence.Variety.TotalH.homClass f` of degree 0, and `Existence.Variety.TotalH.map Φ` applies an exact functor
`Φ` degree by degree. The file attaches to a 1-cocycle a class in `Ext¹`. For a semilinear map `φ = (φ₀, φ₁) : M → T' × M'`, it also defines
`Existence.Variety.contraction φ : ⋀ M → ⋀ M'`, which contracts with `φ₀` and applies `φ₁` to the
remaining factors, and proves a product rule for it.

## Main definitions and results

* `Existence.Variety.Cocycle`, `Existence.Variety.Cocycle.cohomClass`: a 1-cocycle from `F` to `G` twists
  `G × F` into an extension of `F` by `G`, hence a class in `Ext¹(F, G)`.
* `Existence.Variety.contraction_mul`: `Existence.Variety.contraction φ` is a graded derivation along
  `Existence.Variety.exteriorMapSnd φ`, the ring map of `φ₁`.

Notions from other files:
* `Existence.Variety.abTensor`: The pointwise tensor product over ℤ of two such functors, as a bifunctor.
* `Existence.Variety.restrictAlong`: For φ: C' → C, the functor N ↦ N∘φ from functors on C to functors on
  C', with values in D.

## Relation to the literature

Known; see `GaloisRepresentations.Existence.PadicComparison.HodgeTate.PeriodMap` for sources.
-/

/-!
## Ext¹ classes of 1-cocycles and signs of connecting classes

* `Existence.Variety.abTensor_shortExact`: tensoring with a short exact sequence of functors whose
  quotient is flat gives a short exact sequence.
* `Existence.Variety.Gm`: the unit group of a commutative ring, as a functor to abelian groups.
-/

open Existence FormalSeries MatrixAlgebra

@[expose] public section

namespace Existence.Variety
open FormalSeries.Variety

open CategoryTheory Limits Abelian.Ext AddCommGrpCat ShortComplex LinearMap TotalH pushout

variable {C : Type 1} [Category C] {F G F' G' : AbFunctor C}

set_option backward.isDefEq.respectTransparency false

lemma Gm.ext {A : CommRingCat} {u v : Gm A} : u = v ↔ u.down.val = v.down.val :=
  ULift.ext_iff.trans Units.ext_iff

/-! ### Cocycles and their extension classes -/

namespace Cocycle

variable (D : Cocycle F G)

attribute [local simp] extension

/-- The class of a cocycle `D` compared with that of a short exact sequence `S`. Let
`α : F ⟶ S.X₃` and `β : G ⟶ S.X₁`, and let `σ c : F(c) → S.X₂(c)` lift `α` at each object `c`.
If the failure of `σ` to be natural along `f : c ⟶ d` is `D(f)` carried into `S.X₂(d)` by `β`
and `S.f`, then the class of `D` followed by `β` is `α` followed by the class of `S`. -/
lemma cohomClass_comp_eq_extClass {S : ShortComplex (AbFunctor C)} (hS : ShortExact S)
    (α : F ⟶ S.X₃) (β : G ⟶ S.X₁) (σ : ∀ c : C, F.obj c ⟶ S.X₂.obj c)
    (h_lift : ∀ c : C, σ c ≫ S.g c = α c)
    (h_cocycle : ∀ (c d : C) (f : c ⟶ d),
      σ c ≫ S.X₂.map f = D.component f ≫ β d ≫ S.f d + F.map f ≫ σ d) :
    D.cohomClass.comp (TotalH.homClass β) = pullbackAlong α hS.extClass.toTotalH := by
  -- Map `D.extension.X₂ = G × F` to `S.X₂` by `β ≫ S.f` on `G` and `σ` on `F`. This is natural
  -- by `h_cocycle` and gives a map of short exact sequences `D.extension ⟶ S`.
  let τ : D.extension.X₂ ⟶ S.X₂ :=
    { app c := ofHom (((β ≫ S.f).app c).hom.coprod (σ c).hom)
      naturality c d f := by simp [AddCommGrpCat.ext_iff, add_assoc, elementwise_of% h_cocycle] }
  have h_left : β ≫ S.f = D.extension.f ≫ τ := by aesop
  have h_right : τ ≫ S.g = D.extension.g ≫ α := by
    ext
    simp [τ, ← h_lift, ← S.f.comp_app_apply]
  have h_nat : D.shortExact_extension.extClass.comp (mk₀ β) (add_zero 1) =
      (mk₀ α).comp hS.extClass (zero_add 1) :=
    D.shortExact_extension.extClass_naturality hS ⟨β, τ, α, h_left, h_right⟩
  simp [comp_of, h_nat]

/-- If `α : F ⟶ F'` and `β : G ⟶ G'` intertwine the cocycles `D` and `D'`, the class of `D`
followed by `β` is `α` followed by the class of `D'`. -/
lemma cohomClass_naturality (D' : Cocycle F' G') (α : F ⟶ F') (β : G ⟶ G')
    (h_comm : ∀ (c d : C) (f : c ⟶ d), α.app c ≫ D'.component f = D.component f ≫ β.app d) :
    D.cohomClass.comp (TotalH.homClass β) = pullbackAlong α D'.cohomClass := by
  -- `α` lifts to `D'.extension.X₂ = G' × F'` by `x ↦ (0, α x)`
  let σ (c : C) : F.obj c ⟶ D'.extension.X₂.obj c := α.app c ≫ ofHom (AddMonoidHom.inr ..)
  refine D.cohomClass_comp_eq_extClass D'.shortExact_extension α β σ (fun c ↦ rfl) fun c d f ↦ ?_
  -- on `G'` this is `h_comm`, on `F'` the naturality of `α`
  have h_cd (x : F.obj c) : D'.component f (α.app c x) = β.app d (D.component f x) :=
    AddCommGrpCat.ext_iff.mp (h_comm c d f) x
  simp [σ, AddCommGrpCat.ext_iff, h_cd]

/-- Restricting the class of `D` along a functor `φ : C ⥤ C` gives the class of the cocycle
`f ↦ D(φ f)`. -/
lemma map_cohomClass_restrict {φ : C ⥤ C} :
    D.cohomClass.map (restrictAlong φ) =
      cohomClass ⟨fun f ↦ by exact D.component (φ.map f), by simp [cocycle_comp]⟩ :=
  map_extClass D.shortExact_extension

end Cocycle

end Existence.Variety

/-!
## Contraction of exterior algebras along a semilinear map

* `Existence.Variety.contraction_one`, `Existence.Variety.contraction_ι_mul`: the recursion that determines
  `Existence.Variety.contraction φ`.
-/

section Contraction

open ExteriorAlgebra CliffordAlgebra

namespace Existence.Variety
open FormalSeries.Variety

variable {T T' M M' : Type} [CommRing T] [CommRing T'] [AddCommGroup M] [AddCommGroup M']
  [Module T M] [Module T' M'] {a : T →+* T'} (φ : M →ₛₗ[a] T' × M')

/-- The map `exteriorMap m` acts on the scalar (degree zero) part through the ring map `a`. -/
lemma algebraMapInv_exteriorMap (m : M →ₛₗ[a] M') (x : ExteriorAlgebra T M) :
    algebraMapInv (exteriorMap m x) = a (algebraMapInv x) := by
  induction x using left_induction with
  | algebraMap r => simp [algebraMapInv, Algebra.algebraMap_eq_smul_one]
  | add x x' ih ih' => simp [ih, ih']
  | ι_mul x m ih => simp [algebraMapInv]

@[simp]
lemma contraction_one : contraction φ 1 = 0 := by simp [contraction]

/-- For semilinear φ: M→T'×M', the map of exterior algebras ΛM→ΛM' induced by the second
component M→M' of φ. -/
noncomputable abbrev exteriorMapSnd : ExteriorAlgebra T M →+* ExteriorAlgebra T' M' :=
  exteriorMap (LinearMap.snd T' T' M' ∘ₛₗ φ)

/-- The recursion: contracting `m ∧ x` gives `φ₀ m` times the image of `x`, minus `φ₁ m ∧` the
contraction of `x`. -/
@[simp]
lemma contraction_ι_mul (m : M) (x : ExteriorAlgebra T M) :
    contraction φ (ExteriorAlgebra.ι T m * x) =
      (φ m).1 • exteriorMapSnd φ x - ExteriorAlgebra.ι T' (φ m).2 * contraction φ x := by
  have h_snd :
      ExteriorAlgebra.map (LinearMap.snd T' T' M') (exteriorMap φ x) = exteriorMapSnd φ x := by
    induction x using left_induction with
    | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
    | add x x' ih ih' => simp [ih, ih']
    | ι_mul x m ih => simp [ih]
  simp [contraction, contractLeft_ι_mul, h_snd]

/-- The graded Leibniz rule for `contraction φ` along the ring map `exteriorMapSnd φ`. The sign
when the contraction passes `x` comes from the grade involution `exteriorMap s`, induced by the
map `s = -1` on `M'`. -/
lemma contraction_mul {s : M' →ₗ[T'] M'} (hs : ∀ m : M', s m = -m) (x y : ExteriorAlgebra T M) :
    contraction φ (x * y) =
      exteriorMap s (exteriorMapSnd φ x) * contraction φ y +
        contraction φ x * exteriorMapSnd φ y := by
  induction x using left_induction with
  | algebraMap => simp [Algebra.algebraMap_eq_smul_one]
  | add x x' ih ih' =>
    simp only [add_mul, map_add, ih, ih']
    abel
  | ι_mul x m ih =>
    -- Expand both sides by `contraction_ι_mul`; the sign comes from `s m = -m`.
    simp [ih, hs, mul_assoc, mul_add, sub_mul]
    abel

end Existence.Variety

end Contraction
