module

public import AutomorphicTheory.ThetaLift.EdgePairs.DoubleUnfoldingCoefficients
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicLeviRadical

/-!
# Bessel coefficients of integrated data

When the two translated arrows have real vectors `v` and `v'`, the real zero
term determines the linear form `t''` in the coefficient of the double
unfolding. The finite tensor is `R.finEval g (arrowProduct w.val w'.val)`.

## Relation to the literature

Source: new. This expresses the double-unfolding coefficient for integrated
real and finite data.
-/

open AutomorphicForm ClassField NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section

open Weil


open Exchange

/-! ## The functions produced by the unfolding -/

namespace ThetaLift.Seesaw

open Fock LinearMap Space Grading Weil.Seesaw
open scoped TensorProduct

variable {E ι ι' ι'' X X' X'' X₀ q : Type} [Field E] [CMType E] [WeilData E]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι'']
  [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X'']
  [Fintype X₀] [DecidableEq X₀] [Fintype q] [DecidableEq q]
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ} {N : E} {s s' s'' : ℕ}
  {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''}
  {Y : Grading V N X s} {Y' : Grading V' N X' s'} {Y'' : Grading V'' N X₀ s''}

/-- With the real parts of both translated arrows fixed, the coefficient of the
double unfolding is independent of their finite data. The finite tensor comes from
evaluating the product at the adapted point. -/
theorem DoubleLiftData.exists_unfoldStep_unfoldStep_eq_algFormCoeff_of_integrated
    (R : DoubleLiftData X'' q Y Y' Y'')
    {κ : NumberField.InfinitePlace E → ℕ → ℕ}
    {e e' e'' : NumberField.InfinitePlace E → ℤ} {O : Type*}
    {k : O → ↥((stdSpace E X).hom (stdSpace E X')).finitePart →ₗ[ℂ]
      ↥(AlgForm X κ e) →ₗ[ℂ] ↥(AlgForm X' κ e')}
    {k' : O → ↥((stdSpace E X').hom (stdSpace E X'')).finitePart →ₗ[ℂ]
      ↥(AlgForm X' κ e') →ₗ[ℂ] ↥(AlgForm X'' κ e'')}
    {a b : O → AutChar E}
    (hk : IsThetaLift κ e e' (fun o : O ↦ rankTwist (a o)) k)
    (hk' : IsThetaLift κ e' e'' (fun o : O ↦ rankTwist (b o)) k')
    (g : G E (homSigns ε' (Sum.elim (-ε) ε''))) (hg : R.splitting.IsAdapted g 1)
    (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns ε ε'))))
    (v' : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns ε' ε''))))
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) :
    let L (o : O) : ((stdSpace E X).hom (stdSpace E X')).finitePart ⊗[ℂ]
        ((stdSpace E X').hom (stdSpace E X'')).finitePart →ₗ[ℂ]
          ↥(AlgForm X κ e) →ₗ[ℂ] ↥(AlgForm X'' κ e'') :=
      TensorProduct.lift (LinearMap.flip
        (compl₁₂ (llcomp ℂ (AlgForm X κ e) (AlgForm X' κ e') (AlgForm X'' κ e'')) (k' o) (k o)))
    ∃ t'' : (WeylIndex X'' κ → ℂ) →ₗ[ℂ] ℂ,
      ∀ (o : O) (f : 𝒮 (V.hom V')) (f' : 𝒮 (V'.hom V''))
        (g₀ : G E ε) (g₁ : G E ε') (g₂ : G E ε'')
        (w : (V.hom V').finitePart) (w' : (V'.hom V'').finitePart) (ψ : AlgForm X κ e),
      twistedPairWeil (rankTwist (a o)) (g₀, g₁) f = (V.hom V').integrated v w.val →
      twistedPairWeil (rankTwist (b o)) (g₁, g₂) f' = (V'.hom V'').integrated v' w'.val →
      ∀ x : G E (1 : X₀ → ℤˣ),
        Y'.unfoldStep Y'' (rankTwist (b o)) (twistedPairWeil (rankTwist (b o)) (g₁, 1) f')
          (fun r ↦ Y.unfoldStep Y' (rankTwist (a o)) (twistedPairWeil (rankTwist (a o)) (g₀, 1) f)
            (Y.sourceFn t ψ) (r.val * g₁)) (Y''.inclX x * g₂) =
          algFormCoeff 1 t'' (L o (R.finEval g (arrowProduct w.val w'.val)) ψ) (R.embX x) := by
  intro L
  obtain ⟨t'', ht⟩ := R.exists_unfoldStep_unfoldStep_eq_algFormCoeff hk hk' (R.realZeroTerm g v v') t
  refine ⟨t'', fun o f f' g₀ g₁ g₂ w w' ψ h₁ h₂ x ↦ ?_⟩
  apply ht o f f' g₀ g₁ g₂ _ ψ _ x
  simp only [h₁, h₂]
  exact R.zeroTerm_arrowProduct_integrated g hg v v' w w'

end ThetaLift.Seesaw

end
