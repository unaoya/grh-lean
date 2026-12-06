module

public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts
public import AutomorphicTheory.ThetaLift.DescentPair.ResidueFormAction
public import AutomorphicTheory.ThetaLift.PairLifts.CentralTranslationKernel

/-!
# Central translations and orthogonality to false lifts

## Main definitions and results

Central translation preserves the image of the residue-group algebra action and
commutes with the split-place Hecke polynomial. For a level with trivial class
stabilizers, a sum of inverse translations along class representatives carries
orthogonality to false lifts from the kernel of descent to the pair lift's orthogonal
complement.

## Notions from other files

`IsOrthogonalToFalseLifts` tests orthogonality on the intersection with the
residue-group image and the relevant Hecke-polynomial kernel.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift.LValueData

open Submodule Seesaw

variable {E n : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] (Y : LValueData E n)

/-- On algebraic forms of the weight of `Y`, translation by a scalar matrix commutes with every
translation. -/
private lemma commute_algFormRep_scalarFin (ν : unitary (𝔸f E)) (g : Gf E n) :
    Commute (algFormRep Y.descentPair.columnCount Y.descentPair.detExp (scalarFin n ν))
      (algFormRep Y.descentPair.columnCount Y.descentPair.detExp g) :=
  (commute_scalarFin g).map _

/-- On an algebraic form `φ` of the weight of `Y`, translation (`algFormRep`) by the scalar matrix
`scalarFin n ν` commutes with translation by `g`: applying the two in either order gives the same
form. -/
private lemma algFormRep_scalarFin_apply_comm (ν : unitary (𝔸f E)) (g : Gf E n)
    (φ : AlgForm (E := E) n Y.descentPair.columnCount Y.descentPair.detExp) :
    algFormRep Y.descentPair.columnCount Y.descentPair.detExp (scalarFin n ν)
        (algFormRep Y.descentPair.columnCount Y.descentPair.detExp g φ) =
      algFormRep Y.descentPair.columnCount Y.descentPair.detExp g
        (algFormRep Y.descentPair.columnCount Y.descentPair.detExp (scalarFin n ν) φ) := by
  rw [← Module.End.mul_apply, (Y.commute_algFormRep_scalarFin ν g).eq, Module.End.mul_apply]

/-- Central translations preserve the image of an element `e` of the group algebra of the residue
units at the chosen places. -/
private lemma centralRep_mem_range_groupAlgAction (z : Gf E Unit)
    {e : MonoidAlgebra ℂ (Y.descentPair.ChosenGL Unit)} {y : Y.descentPair.FormV}
    (hy : y ∈ (Y.descentPair.groupAlgAction e).range) :
    Y.centralRep z y ∈ (Y.descentPair.groupAlgAction e).range := by
  refine DescentPair.range_groupAlgAction_mem_invtSubmodule _
    (fun g ↦ LinearMap.ext fun x ↦ Subtype.ext ?_) hy
  -- The action `Y.descentPair.formAction g` is a right translation times a number.
  rw [Module.End.mul_apply, Module.End.mul_apply, coe_centralRep_apply, DescentPair.coe_formAction,
    DescentPair.coe_formAction, coe_centralRep_apply, map_smul,
    algFormRep_scalarFin_apply_comm]

/-- Let `Y` be data for a theta lift from `U(1)` to the definite `U(n)` over the CM field `E`,
with space of algebraic forms `Y.descentPair.FormV` on `U(n)`. Translation `Y.centralRep z` by a
scalar `z ∈ U(1)(𝔸_f)` commutes with the operator
`heckePolyOnForms = ∑ i, (-X) ^ i q ^ (i (i - 1) / 2) T_{w,i}`, for any number `X` and any split
place `w` of norm `q` such that `w` and its conjugate are off the level. -/
private lemma centralRep_heckePolyOnForms (z : Gf E Unit) {w : FinPlace E}
    (hw : star w ≠ w) (hS : w ∉ Y.descentPair.places.conjClosure) (X : ℂ)
      (y : Y.descentPair.FormV) :
    Y.centralRep z (Y.descentPair.heckePolyOnForms hw hS X y) =
      Y.descentPair.heckePolyOnForms hw hS X (Y.centralRep z y) := by
  -- `Y.centralRep z` is translation by a scalar matrix, which commutes with every translation.
  have h_coe (x : Y.descentPair.FormV) : (Y.descentPair.heckePolyOnForms hw hS X x).val =
      heckePolyOp (algFormRep Y.descentPair.columnCount Y.descentPair.detExp) hw X x.val := rfl
  refine Subtype.ext ?_
  rw [coe_centralRep_apply, h_coe, h_coe, coe_centralRep_apply]
  refine map_heckePolyOp (σ := RingHom.id ℂ) _ X fun g _ ↦ ?_
  exact Y.algFormRep_scalarFin_apply_comm _ g y.val

variable [WeilData E]

/-- Let `Y` be data for a theta lift from `U(1)` to the definite `U(n)` over the CM field `E`,
with space of algebraic forms `Y.descentPair.FormV` on `U(n)`, lift `Y.pairLift`, and
`T z = Y.normalizedCentralOp z` the translation by the scalar `z ∈ U(1)(𝔸_f) = Gf E Unit` times
the value of the character `Y.descentPair.charV` at `z`. Let all stabilisers of `U(1)` at the chosen
level be trivial and let `s c` represent the class `c`. Let `e` be an element of the group algebra
of the residue units at the chosen places. For a subspace `Z` the false lifts at a split place `w`
off the level are the forms in `Z` and in the image of `e` that the Hecke polynomial
`heckePolyOnForms` of `w`, evaluated at `liftHeckeRoot w`, kills. Let `Ξ` be orthogonal to them at
all such `w` for `Z` the kernel of the descent `normalizedDescent` to `U(1)`. Then
`∑ c, T (s c)⁻¹ Ξ` is orthogonal to them for `Z` the orthogonal complement of the line
`ℂ ∙ Y.pairLift`. -/
lemma isOrthogonalToFalseLifts_sum_normalizedCentralOp_inv
    (h_aut : ∀ g : Gf E Unit, classAut stdRatPoints Y.chosenLevel g = ⊥)
    {s : StdClasses Y.chosenLevel → Gf E Unit}
    (hs : ∀ c : StdClasses Y.chosenLevel,
      DoubleCoset.mk (stdSpace E Unit).Γf Y.chosenLevel (s c) = c)
    {e : MonoidAlgebra ℂ (Y.descentPair.ChosenGL Unit)} {Ξ : Y.descentPair.FormV}
    (hΞ : Y.descentPair.IsOrthogonalToFalseLifts e Y.descentPair.normalizedDescent.ker Ξ) :
    Y.descentPair.IsOrthogonalToFalseLifts e (ℂ ∙ Y.pairLift)ᗮ
      (∑ c : StdClasses Y.chosenLevel, Y.normalizedCentralOp (s c)⁻¹ Ξ) := by
  rintro w hw hS y ⟨⟨hy_range, hy_hecke⟩, hy_orth⟩
  -- The scalars preserve the image of `e` and the kernel of the Hecke polynomial.
  have h_mem (z : Gf E Unit) :
      Y.normalizedCentralOp z y ∈ (Y.descentPair.groupAlgAction e).range ⊓
        (Y.descentPair.heckePolyOnForms hw hS (Y.descentPair.liftHeckeRoot w)).ker := by
    refine smul_mem _ _ ⟨Y.centralRep_mem_range_groupAlgAction z hy_range, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← centralRep_heckePolyOnForms,
      LinearMap.mem_ker.1 hy_hecke, map_zero]
  -- So the sum of the translates of `y` lies in the space to which `Ξ` is orthogonal.
  have h_zero : inner ℂ (∑ c, Y.normalizedCentralOp (s c) y) Ξ = 0 :=
    hΞ w hw hS _ ⟨sum_mem fun c _ ↦ h_mem (s c),
      Y.sum_normalizedCentralOp_mem_ker_normalizedDescent h_aut hs hy_orth⟩
  simpa [inner_sum, inner_normalizedCentralOp, ← sum_inner] using h_zero

end ThetaLift.LValueData

end
