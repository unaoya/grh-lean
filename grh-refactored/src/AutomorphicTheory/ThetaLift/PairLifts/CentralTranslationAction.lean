module

public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.ThetaLift.DescentPair.CharacterPairLift

/-!
# Central translation on the target of a pair lift

## Main definitions and results

For lift data `Y`, finite adelic `U(1)` acts on `Y.descentPair.FormV` by right
translation through scalar matrices. Twisting by the character of the kernel gives
`Y.normalizedCentralOp z`, whose adjoint is `Y.normalizedCentralOp z⁻¹`.

## Notions from other files

`algFormCentralRep` is the finite adelic scalar action on algebraic level forms.
`LValueData` specifies the character and level of the pair lift.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift.LValueData

open Seesaw

variable {E n : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] (Y : LValueData E n)

/-- The finite points of `U(1)` act on the forms on `U(n)` for the lift data `Y` through translation
by scalar matrices. -/
def centralRep : Representation ℂ (Gf E Unit) Y.descentPair.FormV :=
  algFormCentralRep.comp (U.det (by simp))

variable [WeilData E] in
/-- Translation by the scalar `z`, multiplied by the value at `det z` of `Y.descentPair.charV`, the
character by which the kernel of the lift twists the action of `U(1)`. -/
def normalizedCentralOp (z : Gf E Unit) : Module.End ℂ Y.descentPair.FormV :=
  (Y.descentPair.charV.val (detFin 1 z) : ℂ) • Y.centralRep z

/-- Under `Y.centralRep`, an element `z` of `Gf E Unit` acts on the underlying algebraic forms by
right translation (`algFormRep`) by the scalar matrix `scalarFin n` of `det z`. -/
lemma coe_centralRep_apply (z : Gf E Unit) (y : Y.descentPair.FormV) :
    (Y.centralRep z y).val =
      algFormRep Y.descentPair.columnCount Y.descentPair.detExp (scalarFin n (U.det (by simp) z))
        y.val :=
  rfl

/-- Translation by a scalar preserves the inner product of forms on `U(n)`. -/
private lemma inner_centralRep_centralRep (z : Gf E Unit) (x y : Y.descentPair.FormV) :
    inner ℂ (Y.centralRep z x) (Y.centralRep z y) = inner ℂ x y := by
  change (Y.centralRep z x).innerAt 1 (Y.centralRep z y) = x.innerAt 1 y
  -- The product is a multiple of the translation-invariant pairing `smoothPairing`.
  unfold LevelPlaces.LevelForm.innerAt
  exact congrArg (_ * ·) (smoothPairing_formTranslation _ _ x.toSmoothForm y.toSmoothForm)

variable [WeilData E] in
/-- For data `Y` of a lift from `U(1)` to `U(n)` and `z` in `U(1)(𝔸_f)`, the adjoint of the
normalized translation `T z = Y.normalizedCentralOp z` is `T z⁻¹`: `⟪x, T z y⟫ = ⟪T z⁻¹ x, y⟫`. -/
lemma inner_normalizedCentralOp (z : Gf E Unit) (x y : Y.descentPair.FormV) :
    inner ℂ x (Y.normalizedCentralOp z y) = inner ℂ (Y.normalizedCentralOp z⁻¹ x) y := by
  have h_adj : inner ℂ x (Y.centralRep z y) = inner ℂ (Y.centralRep z⁻¹ x) y := by
    rw [← Y.inner_centralRep_centralRep z (Y.centralRep z⁻¹ x), Representation.self_inv_apply]
  have h_conj :
      starRingEnd ℂ (Y.descentPair.charV.val (detFin 1 z⁻¹)) = Y.descentPair.charV.val
        (detFin 1 z) := by
    simp [← Circle.coe_inv_eq_conj, ← MonoidHom.inr_apply]
  simp only [normalizedCentralOp, LinearMap.smul_apply, inner_smul_left, inner_smul_right, h_adj,
    h_conj]

end ThetaLift.LValueData

end
