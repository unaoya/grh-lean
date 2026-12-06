module

public import AutomorphicTheory.ThetaLift.EdgePairs.BesselConstantTerms
public import AutomorphicTheory.ThetaLift.Weil.Periods.BesselUnfoldingChain

/-!
# Two Bessel unfolding steps

Two consecutive Bessel unfolding steps give a double theta integral over the definite groups.

## Relation to the literature

Source: undetermined.
-/

open ClassField MeasureTheory NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section


open Exchange

namespace ThetaLift.Seesaw

open Space Grading Weil.Seesaw

variable {E ι ι' ι'' X X' X'' X₀ q : Type} [Field E] [CMType E] [WeilData E] [Fintype ι]
  [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι''] [Fintype X]
  [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X''] [Fintype X₀]
  [DecidableEq X₀] [Fintype q] [DecidableEq q] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ} {N : E}
  {s s' s'' : ℕ} {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''}
  {Y : Grading V N X s} {Y' : Grading V' N X' s'} {Y'' : Grading V'' N X₀ s''}

/-- Transfer the three adelic translations to the two Weil data and take the mean of the product
of their constant terms. The two remaining integrals are over the definite unitary groups. -/
lemma DoubleLiftData.unfoldStep_unfoldStep_eq_doubleBesselIntegral (R : DoubleLiftData X'' q Y Y' Y'')
    (a b : AutChar E) (f : 𝒮 (V.hom V')) (f' : 𝒮 (V'.hom V''))
    (g₀ : G E ε) (g₁ : G E ε') (g₂ : G E ε'')
    (W : Y.besselGroup → ℂ) (hW : Y.IsEquivariant W) (k : G E (1 : X₀ → ℤˣ)) :
    let f₁ := twistedPairWeil (rankTwist a) (g₀, g₁) f
    let f₂ := twistedPairWeil (rankTwist b) (g₁, g₂) f'
    Y'.unfoldStep Y'' (rankTwist b) (twistedPairWeil (rankTwist b) (g₁, 1) f')
      (fun r ↦ Y.unfoldStep Y' (rankTwist a) (twistedPairWeil (rankTwist a) (g₀, 1) f) W
        (r.val * g₁)) (Y''.inclX k * g₂) =
      ∫ g : G E (1 : X → ℤˣ), W ⟨Y.inclX g, Y.inclX_mem_besselGroup g⟩ *
        (doubleBesselMeanFactor Y Y' * ∫ r : G E (1 : X' → ℤˣ),
          θ ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X'')))
            (tripleWeil a b (g, r, R.embX k)
              (R.splitting.zeroTerm (homHeisenbergOp (stackedStringMap Y Y' Y'')
                (arrowProduct f₁ f₂)))) ∂(stdSpace E X').quotMeasure)
        ∂(stdSpace E X).quotMeasure := by
  simp only [unfoldStep, constTermAtStringMap_targetTranslate, ← integral_mul_const]
  exact R.doubleBesselMeanFactor_spec a b _ _ k W hW

end ThetaLift.Seesaw
