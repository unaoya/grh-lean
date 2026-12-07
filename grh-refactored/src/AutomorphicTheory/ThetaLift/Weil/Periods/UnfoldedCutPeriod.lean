module

public import AutomorphicTheory.ThetaLift.Weil.Periods.BesselOrbitCuts
public import AutomorphicTheory.ThetaLift.Weil.Periods.Unfolding
public import Representations.UnitaryGroups.Adelic.Reduction.LatticeTransference

/-!
# Finite cuts for an unfolded Bessel period

Once a finite cut meets the bounded orbits supporting an unfolded function,
the period integrals on the cut give its integral against a test form.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField NumberFields UnitaryGroups Weil

@[expose] public section


open Exchange

namespace UnitaryGroups.Grading

open AutomorphicForm.Seesaw MeasureTheory

variable {E ι ι' X X' : Type} [Field E] [CMType E] [WeilData E]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [DecidableEq X] [DecidableEq X']
  {s : ℕ} {N : E} {ε : ι → ℤˣ} {ε' : ι' → ℤˣ}
  {V : Space E ι ε} {V' : Space E ι' ε'} {Y : Grading V N X s}

/-- Integrate the output of one unfolding step against a rapidly decreasing
form, using a finite cut of the bounded Bessel orbits in its support.
The summand at a level class is weighted by its reciprocal cover multiplicity. -/
theorem integral_unfoldStep_mul_form_eq_cutIntegral
    (Y' : Grading V' N X' (s - 1))
    (α : (n : Type) → [Fintype n] → AutChar E) (Φ : 𝒮 (V.hom V'))
    {W : Y.besselGroup → ℂ} (hW : Y.IsEquivariant W) {e : GInf E ε' → ℂ}
    (z : V'.Form e) (hzRapid : V'.IsRapid z)
    (β : G E ε' → ENNReal) (hβ : IsCutoff (Measure.haar : Measure Y'.besselGroup) β)
    {J : Subgroup (Gf E ι')} [IsLevel J]
    {Q : Finset (FinPlace E)} {q : (𝔸f E)ˣ} {k : ℕ} {T : Finset (Gf E ι' ⧸ J)}
    (hCut : Y'.IsIntegralBoundedOrbitCover J Q q k T)
    (a : GInf E ε' → ℂ) (b : Gf E ι' ⧸ J → ℂ)
    (hSupport : ∀ g : G E ε', Y.unfoldStep Y' α Φ W g * z g ≠ 0 →
      Y'.HasBoundedOrbit q.val k g.2)
    (hPeriod : ∀ g : G E ε', ↑g.2 ∈ T →
      ∫ r : Y'.besselGroup, Y.unfoldStep Y' α Φ W (r.val * g) * z (r.val * g) ∂Y'.besselMeasure =
        stdLevelIndex J * (a g.1 * b g.2)) :
    ∫ g : G E ε', Y.unfoldStep Y' α Φ W g * z g ∂Y'.ratBessel.quotMeasure =
      Y'.cutIntegral (stdLevel E ι') β a *
        ∑ c ∈ T, (coverMultiplicity Y'.besselFin (stdLevel E ι') T c : ℂ)⁻¹ * b c := by
  let f (g : G E ε') := Y.unfoldStep Y' α Φ W g * z g
  have hz := z.2.toIsAutomorphic
  have h_cont := continuous_unfoldStep (Y' := Y') (α := α) (f := Φ) hW
  have h_unfold : Y'.ratBessel.FixesLeft (Y.unfoldStep Y' α Φ W) := unfoldStep_rat_mul
  have h_fix : Y'.ratBessel.FixesLeft f := fun γ hγ g ↦ by
    simp only [f, h_unfold γ hγ g, hz.rat_mul γ hγ.1]
  have h_int := (integral_besselGroup_unfold Y' α Φ hW hz hzRapid).1
  exact Y'.cutIntegral_spec (stdLevel E ι') β hβ a (f := f) b
    (h_cont.mul hz.continuous) h_fix h_int hCut.mem_iff_smul_mem
    (fun g hg ↦ hCut.ne_zero_of_hasBoundedOrbit g.2 (hSupport g hg)) hPeriod

end UnitaryGroups.Grading

end
