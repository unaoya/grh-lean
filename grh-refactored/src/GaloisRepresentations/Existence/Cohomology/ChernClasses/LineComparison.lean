module

public import GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass
public import GaloisRepresentations.Existence.Cohomology.ChernClasses.ProjectiveLineFormula
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.SliceCohomology
public import GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TensorClasses
public import GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories

/-!
# Naturality of the projective line formula

A comparison with universal points preserves the Leray–Hirsch basis `(1, η)` of
the projective line and identifies the corresponding cohomology maps.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge UnitaryGroups

@[expose] public section

noncomputable section

namespace Existence.Variety
open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety

open CategoryTheory Fin TotalH Functor.Elements Finsupp
open Function hiding comp comp_id id_comp

set_option backward.isDefEq.respectTransparency false

variable {C : Type 1}
  {C' D : Type _} [Category C] [Category C'] [Category D] {ℓ : ℕ}
  {A : Type} [CommRing A] [InvertsPrime A ℓ]
  {g : C ⥤ TestOver A} {M : TorsionCoeff g} {S F : AbFunctor C} (φ : C' ⥤ C) (ψ : D ⥤ C')
  (x : TotalH S F)

lemma map_restrictAlong_restrictAlong :
    TotalH.map (restrictAlong ψ) (TotalH.map (restrictAlong φ) x) =
      TotalH.map (restrictAlong (ψ ⋙ φ)) x :=
  TotalH.map_map (restrictAlong φ) (restrictAlong ψ) x

variable (h : M.HasLineFormula) {φ} {M' : TorsionCoeff (φ ⋙ g)} (β : φ ⋙ M.functor ⟶ M'.functor)

-- Keeps definitional checks from unfolding the Ext groups.
seal CategoryTheory.Abelian.Ext in
/-- Restriction along `φ` followed by the product with a class `T` from `M.functor` restricted along
`φ` to `M'.functor` commutes with the two maps `x ↦ x · 1` and `x ↦ x · η` to the cohomology over
the points of the line. -/
lemma lineBasis_naturality (T : TotalH ((restrictAlong φ).obj M.functor) M'.functor) (i : Bool)
    (x : TotalH S M.functor) :
    mapThenComp (restrictAlong (elementsProj (projLineAlong (φ ⋙ g)))) (M'.lineBasis i).toTotalH
        (mapThenComp (restrictAlong φ) T x) =
      mapThenComp (F := elementsProj (projLineAlong g) ⋙ M.functor)
        (restrictAlong (precomp φ (projLineAlong g)))
        (TotalH.map (restrictAlong (elementsProj (φ ⋙ projLineAlong g))) T)
        (mapThenComp (restrictAlong (elementsProj (projLineAlong g))) (M.lineBasis i).toTotalH
          x) := by
  -- Both sides are products of three factors, and the two restrictions of `x` agree; it remains
  -- to commute the restriction of `T` with the member of the family.
  -- (erw: `mapThenComp` unfolds to these products only up to definitional equality)
  erw [map_comp_assoc, map_comp_assoc, map_restrictAlong_restrictAlong,
    map_restrictAlong_restrictAlong]
  cases i
  · -- `T` commutes with the class η by naturality of `TorsionCoeff.etaAt`.
    erw [M.onElements.etaAt_naturality (precomp φ _) M'.onElements, TorsionCoeff.lineBasis_false]
    rfl
  · -- the class `1` is the identity, so the products with it drop out
    erw [map_homClass, comp_id, pullbackAlong_id]
    rfl

namespace TorsionCoeff.HasLineFormula

/-- If the comparison `(φ, β)` has universal points along `u : Y' ⟶ φ ⋙ Y`, the projective line
formula holds for `M` at `ℤ[Y]` (each class from ℤ[Y] over the points of ℙ¹ is a·1 + b·η for unique
a, b from the base) if and only if it holds for `M'` at `ℤ[Y']`. -/
lemma bijective_iff_of_hasUniversalPoints {Y : C ⥤ Type 1} {Y' : C' ⥤ Type 1} {u : Y' ⟶ φ ⋙ Y}
    (hu : (Comparison.of φ β).HasUniversalPoints u) :
    IsLerayHirschBasis M.lineBasis (freeAb Y) ↔ IsLerayHirschBasis M'.lineBasis (freeAb Y') := by
  -- The two maps `lerayHirsch` form a commutative square with the comparison maps from `C` to `C'`,
  -- on the base (one for each member of the family) and on the points of the line; these are
  -- bijective by `hu`.
  refine Comparison.bijective_iff_of_comm_sq
    (lerayHirsch_naturality _ (.comp ..) (r' := .comp ..) fun i x ↦ ?_)
    (mapRange_bijective _ _ hu.isBijective.bijective_totalH)
    hu.on_elements.isBijective.bijective_totalH
  -- The square commutes on each member of the family by `lineBasis_naturality`.
  refine (mapThenComp_comp map_homClass).trans
    (congrArg _ ((lineBasis_naturality (homClass β) i x).trans ?_))
  rw [map_homClass]
  rfl

end TorsionCoeff.HasLineFormula

end Existence.Variety

end
