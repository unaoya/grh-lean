module

public import AutomorphicTheory.ThetaLift.Weil.Lift
public import AutomorphicTheory.ThetaLift.Weil.Periods.Unfolding
public import Representations.UnitaryGroups.Adelic.Reduction.LatticeTransference

/-!
# Bessel unfolding against a transposed theta lift

The Bessel period of a transposed lift can be read on the next unitary group.
The source level index gives its normalization.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField NumberFields ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

namespace UnitaryGroups.Grading

open MeasureTheory UnitaryGroups.Space

variable {E ι ι' X X' : Type} [Field E] [CMType E] [WeilData E]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [DecidableEq X] [DecidableEq X']
  {s : ℕ} {N : E} {ε : ι → ℤˣ} {ε' : ι' → ℤˣ}
  {V : Space E ι ε} {V' : Space E ι' ε'}
  {Y : Grading V N X s}

/-- Move a normalized transposed theta lift across an equivariant Bessel
period. The source translation of the period moves to the Weil datum. -/
theorem integral_mul_transposedFormLift
    (Y' : Grading V' N X' (s - 1))
    (α : (n : Type) → [Fintype n] → AutChar E) (datum : 𝒮 (V.hom V'))
    (J : Subgroup (Gf E ι)) (g : G E ε) {W : Y.besselGroup → ℂ} (hW : Y.IsEquivariant W)
    {e : GInf E ε → ℂ} {e' : GInf E ε' → ℂ} (z : V'.Form e')
    (hArrow : IsArrow (pairThetaKer V V' (α ι) (α ι')).swap e' e datum) :
    ∫ r : Y.besselGroup,
      W r * ((stdLevelIndex J : ℂ) • formLift (pairThetaKer V V' (α ι) (α ι')).swap e' e datum)
        z (r.val * g) ∂Y.besselMeasure =
      stdLevelIndex J * ∫ h : G E ε',
        Y.unfoldStep Y' α (twistedPairWeil α (g, 1) datum) W h * z h ∂Y'.ratBessel.quotMeasure := by
  have hz : V'.IsRapid z := (hArrow z).1.2
  have h_step := (integral_besselGroup_unfold Y' α (twistedPairWeil α (g, 1) datum)
    hW z.2.toIsAutomorphic hz).2
  simp only [rep_apply_apply, Prod.mk_mul_mk, mul_one] at h_step
  rw [← h_step, ← integral_const_mul]
  congr with r
  change W r * ((stdLevelIndex J : ℂ) *
    formLift (pairThetaKer V V' (α ι) (α ι')).swap e' e datum z (r.val * g)) = _
  rw [congrFun (hArrow.coe_formLift z) (r.val * g)]
  exact mul_left_comm _ _ _

end UnitaryGroups.Grading

end
