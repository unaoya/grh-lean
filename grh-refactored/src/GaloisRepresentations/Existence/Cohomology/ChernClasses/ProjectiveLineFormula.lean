module

public import GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories
public import GaloisRepresentations.Existence.Cohomology.ChernClasses.KummerTateAction
public import GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.SliceCohomology
public import GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TensorClasses

/-!
# The projective line formula for torsion coefficients

Formulate the basis given by 1 and η and its naturality for restriction and change of coefficients.

## Relation to the literature

Source: variant of known. SGA 4½, Cycle. The Kummer sequence and the first Chern class of O(1) are used here in the category of functors to abelian groups.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge UnitaryGroups

namespace Existence.Variety.projLine
end Existence.Variety.projLine

@[expose] public section

noncomputable section

namespace Existence.Variety
open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety

section EtaProduct

open CategoryTheory AddCommGrpCat Abelian TotalH FreeAbelianGroup Ideal projLine

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type _} [Category C] [Category C'] {ℓ : ℕ} {A : Type} [CommRing A]
  {g : C ⥤ TestOver A} {S : AbFunctor C} {Y : C ⥤ Type 1} (φ : C' ⥤ C)
/-- `mapThenComp Φ u x` is `Φ x` followed by `u`. -/
private lemma mapThenComp_eq_comp_map {E E' : Type 1} [Category E] [Category E']
    (Φ : AbFunctor E ⥤ AbFunctor E') [IsExactFunctor Φ] {N F : AbFunctor E} {K : AbFunctor E'}
    (u : TotalH (Φ.obj F) K) (x : TotalH N F) :
    mapThenComp Φ u x = comp (map Φ x) u :=
  rfl

namespace TorsionCoeff

variable [InvertsPrime A ℓ]
  (M K : TorsionCoeff g) (M' : TorsionCoeff (φ ⋙ g)) (T : TotalH (φ ⋙ K.functor) M'.functor)

/-- The product with `η` at `b : ℤ[pt] ⟶ ℤ[ℙ¹]`, an additive map in `b`: the class in `Ext²(M, M)`
of the composite `M → M ⊗ ℤ[ℙ¹] → (M ⊗ T)[2] → M[2]` of `x ↦ x ⊗ b` (`tensorPoint b`), of `M ⊗ η`
(`etaTensorClass`) and of the action `M.tateAction` of the Tate module `T`. -/
@[irreducible]
def etaAt : (freeAb (onePointFunctor C) ⟶ freeAb (projLineAlong g)) →+ H M.functor M.functor 2 :=
  AddMonoidHom.mk'
    (fun b ↦ H.map M.functor (tensorPoint b M.functor) 2
      ((etaTensorClass g M.functor).comp M.tateAction rfl))
    fun a b ↦ by
      have h_add : tensorPoint (a + b) M.functor = tensorPoint a M.functor + tensorPoint b
        M.functor := by
        ext
        apply TensorProduct.tmul_add
      simp [H.map, h_add, Ext.mk₀_add]

/-- As a total class, `M.etaAt b` is the pullback along `x ↦ x ⊗ b` of the product of `M ⊗ η` and
`M.tateAction`. -/
lemma toTotalH_etaAt (b : freeAb (onePointFunctor C) ⟶ freeAb (projLineAlong g)) :
    (M.etaAt b).toTotalH = pullbackAlong (tensorPoint b M.functor)
      (comp (etaTensorClass g M.functor).toTotalH M.tateAction.toTotalH) := by
  rw [comp_of (h := rfl), pullbackAlong_of, etaAt, AddMonoidHom.mk'_apply]
  -- the degrees `2` and `2 + 0` agree by definition
  rfl

/-- The product of a class `y` from `S` to `M` with `M.etaAt b` is the composite of `x ↦ x ⊗ b`,
`S ⊗ η`, `y ⊗ T` and the action `M.tateAction`. -/
lemma comp_etaAt (b : freeAb (onePointFunctor C) ⟶ freeAb (projLineAlong g))
    (y : TotalH S M.functor) :
    comp y (M.etaAt b).toTotalH = pullbackAlong (tensorPoint b S)
      (comp (etaTensorClass g S).toTotalH
        (mapThenComp (abTensor.flip (tateModule g)) M.tateAction.toTotalH y)) := by
  -- Both `tensorPoint b` and `etaTensorClass g` are natural in the coefficient: move `y` past them.
  have h_point : comp y (homClass (tensorPoint b M.functor)) =
      pullbackAlong (tensorPoint b S) (map (abTensor.flip (freeAb (projLineAlong g))) y) := by
    nth_rw 1 [← TotalH.map_id (x := y)]
    exact y.naturality (tensorPoint b)
  calc comp y (M.etaAt b).toTotalH
      = comp y (comp (homClass (tensorPoint b M.functor))
          (comp (etaTensorClass g M.functor).toTotalH M.tateAction.toTotalH)) :=
        congrArg (comp y) (toTotalH_etaAt M b)
    _ = comp (homClass (tensorPoint b S)) (comp (map (abTensor.flip (freeAb (projLineAlong g))) y)
          (comp (etaTensorClass g M.functor).toTotalH M.tateAction.toTotalH)) :=
        TotalH.comp_assoc_of_sq h_point _
    _ = comp (homClass (tensorPoint b S)) (comp (etaTensorClass g S).toTotalH
          (comp (map (abTensor.flip (tateModule g)) y) M.tateAction.toTotalH)) :=
        congrArg (comp (homClass (tensorPoint b S)))
          (TotalH.comp_assoc_of_sq (etaTensorClass_naturality y) _)

/-- Let `K` be a coefficient along `g`, `M'` one along `φ ⋙ g`, and `T` (not the Tate module) a
class of any degree in total Ext from `K` restricted along `φ` to `M'`. Then `T` commutes with the
product with `η` at `b`: restricting `K.etaAt b` along `φ` and composing with `T` is `T` followed by
`M'.etaAt` at `b` restricted. -/
lemma etaAt_naturality (b : freeAb (onePointFunctor C) ⟶ freeAb (projLineAlong g)) :
    mapThenComp (restrictAlong φ) T (K.etaAt b).toTotalH =
      comp T (M'.etaAt (φ.whiskerLeft b)).toTotalH := by
  -- `T` commutes with `tateAction`, and `etaTensorClass` is compatible with restriction along `φ`.
  calc mapThenComp (restrictAlong φ) T (K.etaAt b).toTotalH
      = comp (map (restrictAlong φ) (comp (homClass (tensorPoint b K.functor))
          (comp (etaTensorClass g K.functor).toTotalH K.tateAction.toTotalH))) T :=
        congrArg (fun x ↦ comp (map (restrictAlong φ) x) T) (toTotalH_etaAt K b)
    _ = comp (homClass (tensorPoint (φ.whiskerLeft b) (φ ⋙ K.functor)))
          (comp (etaTensorClass (φ ⋙ g) (φ ⋙ K.functor)).toTotalH
            (mapThenComp (restrictAlong φ) T K.tateAction.toTotalH)) := by
        rw [map_comp_assoc, map_comp_assoc, mapThenComp_eq_comp_map, map_homClass,
          map_restrictAlong_etaTensorClass]
        -- the sides differ only in implicit objects, `(restrictAlong φ).obj F` against `φ ⋙ F`
        rfl
    _ = comp (homClass (tensorPoint (φ.whiskerLeft b) (φ ⋙ K.functor)))
          (comp (etaTensorClass (φ ⋙ g) (φ ⋙ K.functor)).toTotalH
            (comp (map (abTensor.flip (tateModule (φ ⋙ g))) T) M'.tateAction.toTotalH)) := by
        rw [K.tateAction_comm φ M' T]
    _ = comp T (M'.etaAt (φ.whiskerLeft b)).toTotalH := (comp_etaAt M' (φ.whiskerLeft b) T).symm

/-- Pulling `M.mulClass ζ y` back along `x ↦ x ⊗ σ` equals pulling `M.mulClass (σ^* ζ) y` back along
`x ↦ x ⊗ 1`, where `σ^* ζ` is `ζ` pulled back along `σ`. -/
private lemma pullbackAlong_tensorPoint_mulClass {S : AbFunctor C} [HasFlatValues S]
    {Q : AbFunctor C} (σ : freeAb (onePointFunctor C) ⟶ Q) (ζ : TotalH Q (tateModule g))
    (y : TotalH S M.functor) :
    pullbackAlong (tensorPoint σ S) (M.mulClass ζ y) =
      pullbackAlong (tensorPoint (𝟙 (freeAb (onePointFunctor C))) S)
        (M.mulClass (pullbackAlong σ ζ) y) := by
  -- `x ↦ x ⊗ σ` is `x ↦ x ⊗ 1` followed by `S ⊗ σ`, by definition
  have h_tp : tensorPoint σ S =
      tensorPoint (𝟙 (freeAb (onePointFunctor C))) S ≫ (abTensor S).map σ := rfl
  have h_map : map (abTensor S) (pullbackAlong σ ζ) =
      pullbackAlong ((abTensor S).map σ) (map (abTensor S) ζ) :=
    map_pullbackAlong
  rw [h_tp, ← pullbackAlong_pullbackAlong, mulClass_apply, mulClass_apply, h_map, comp_assoc]
  rfl -- `pullbackAlong` is composition with `homClass`

/-- Let `S` have flat values. If `ξ` pulled back along `ρ` is `η` pulled back along `b`, then the
product `M.mulClass ξ y` of `y` with `ξ`, pulled back along `x ↦ x ⊗ ρ`, is the product of `y`
with `M.etaAt b`. -/
lemma mulClass_eq_comp_etaAt [HasFlatValues S] {P : AbFunctor C} (ξ : TotalH P (tateModule g))
    (ρ : freeAb (onePointFunctor C) ⟶ P) {b : freeAb (onePointFunctor C) ⟶ freeAb (projLineAlong g)}
    (hξ : pullbackAlong ρ ξ = pullbackAlong b (etaClass g).toTotalH) (y : TotalH S M.functor) :
    pullbackAlong (tensorPoint ρ S) (M.mulClass ξ y) = comp y (M.etaAt b).toTotalH := by
  -- For flat `S` the class `etaTensorClass g S` is `S ⊗ η`, so the right side is the product of `y`
  -- with `η` pulled back along `x ↦ x ⊗ b`. Move both pullbacks to `x ↦ x ⊗ 1` and use `hξ`.
  have h_right : comp y (M.etaAt b).toTotalH =
      pullbackAlong (tensorPoint b S) (M.mulClass (etaClass g).toTotalH y) := by
    rw [comp_etaAt, etaTensorClass_of_hasFlatValues, mulClass_apply]
    rfl -- the sides differ only in implicit objects
  rw [h_right, pullbackAlong_tensorPoint_mulClass M ρ ξ y,
    pullbackAlong_tensorPoint_mulClass M b (etaClass g).toTotalH y, hξ]

/-- For `S` with flat values, the product of every class `y` from `S` to `M` with `η` at the base
point of the line is zero. -/
lemma comp_etaAt_basePt [HasFlatValues S] (y : TotalH S M.functor) :
    comp y (M.etaAt (freeAbSectionMap (basePt g))).toTotalH = 0 := by
  -- The row of the base point has a unit as first coordinate, so `η` pulls back to zero.
  have h_zero : pullbackAlong (freeAbSectionMap (basePt g)) (etaClass g).toTotalH = 0 :=
    pullbackAlong_etaClass_eq_zero_of_isUnit (sectionMap (basePt g)) fun _ _ ↦
      isUnit_unimodularRow_affinePt_iff.mpr isUnit_one
  have h_mul_zero : M.mulClass (0 : TotalH (freeAb (onePointFunctor C)) (tateModule g)) y = 0 := by
    simp [mulClass]
  -- With `ρ = 𝟙`, the product with `η` at the base point is the product with `0`.
  rw [← M.mulClass_eq_comp_etaAt
      (pullbackAlong (freeAbSectionMap (basePt g)) (etaClass g).toTotalH)
      (𝟙 (freeAb (onePointFunctor C))) pullbackAlong_id y,
    h_zero, h_mul_zero, map_zero]

/-- The product with `η` on the category of points of the line: `etaAt` at the tautological
point. -/
abbrev cupClass :
    H (M.onElements (X := projLineAlong g)).functor (M.onElements (X := projLineAlong g)).functor
      2 :=
  M.onElements.etaAt (freeAb.map (tautologicalSection (X := projLineAlong g)))

/-- The degrees of the classes `1` (index `true`) and `η` (index `false`). -/
abbrev lineDegree : Bool → ℕ
  | true => 0
  | false => 2

/-- The two classes `1` (index `true`, degree 0) and `η` (index `false`, degree 2) on the category
of points of the line. -/
def lineBasis : ∀ i : Bool, H (restrictAlong (elementsProj (projLineAlong g)) M.functor)
    (elementsProj (projLineAlong g) ⋙ M.functor) (lineDegree i)
  | true => Ext.mk₀ (𝟙 (elementsProj (projLineAlong g) ⋙ M.functor))
  | false => M.cupClass

lemma lineBasis_false : M.lineBasis false = M.cupClass := rfl

/-- The projective line formula `H(ℙ¹ × S) = H(S) ⊕ η H(S)`: the classes `1` and `η` are a basis
over the cohomology of every `S`. -/
def HasLineFormula : Prop := ∀ S : AbFunctor C, IsLerayHirschBasis M.lineBasis S

/-- Restricting `M.etaAt b` to the category of points of `X` gives `etaAt` of the restrictions. -/
lemma map_etaAt_onElements (X : C ⥤ Type 1)
    (b : freeAb (onePointFunctor C) ⟶ freeAb (projLineAlong g)) :
    map (restrictAlong (elementsProj X)) (M.etaAt b).toTotalH =
      (M.onElements.etaAt ((elementsProj X).whiskerLeft b)).toTotalH := by
  -- `etaAt_naturality` for the identity class of `M` restricted to the points of `X`
  exact comp_id.symm.trans ((etaAt_naturality (elementsProj X) M M.onElements
    (homClass (𝟙 (elementsProj X ⋙ M.functor))) b).trans pullbackAlong_id)

end TorsionCoeff

end EtaProduct

end Existence.Variety

end
