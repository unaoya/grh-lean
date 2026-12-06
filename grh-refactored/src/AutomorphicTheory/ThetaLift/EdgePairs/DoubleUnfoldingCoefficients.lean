module

public import AutomorphicTheory.ThetaLift.EdgePairs.DoubleUnfolding
public import AutomorphicTheory.ThetaLift.EdgePairs.CompositeThetaIntegral

/-!
# Algebraic coefficients after two Bessel unfolding steps

The zero term of the paired data separates the real vector from the evaluated finite tensor.
The unfolded coefficient is then a coefficient of the composite theta lift.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField MeasureTheory NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Weil


open Exchange

namespace ThetaLift.Seesaw

open Fock Matrix Space Grading Weil.Seesaw LinearMap
open scoped TensorProduct

variable {E ι ι' ι'' X X' X'' X₀ q : Type} [Field E] [CMType E] [WeilData E] [Fintype ι]
  [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι''] [Fintype X]
  [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X''] [Fintype X₀]
  [DecidableEq X₀] [Fintype q] [DecidableEq q] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ} {N : E}
  {s s' s'' : ℕ} {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''}
  {Y : Grading V N X s} {Y' : Grading V' N X' s'} {Y'' : Grading V'' N X₀ s''}

/-- Given the real part of the paired zero term, there is a linear functional on the target
Weyl module of the composite theta lift. It evaluates two unfolded steps on the definite
part of the last grading whenever the zero term of the two translated Schwartz data is the
given real vector times the evaluated finite tensor. The functional works for all parameters
of the two theta kernels, the adelic points, the finite tensors and the source forms. -/
theorem DoubleLiftData.exists_unfoldStep_unfoldStep_eq_algFormCoeff
    (R : DoubleLiftData X'' q Y Y' Y'')
    {κ : NumberField.InfinitePlace E → ℕ → ℕ}
    {e e' e'' : NumberField.InfinitePlace E → ℤ} {O : Type*}
    {k : O → ↥((stdSpace E X).hom (stdSpace E X')).finitePart →ₗ[ℂ]
      ↥(AlgForm X κ e) →ₗ[ℂ] ↥(AlgForm X' κ e')}
    {k' : O → ↥((stdSpace E X').hom (stdSpace E X'')).finitePart →ₗ[ℂ]
      ↥(AlgForm X' κ e') →ₗ[ℂ] ↥(AlgForm X'' κ e'')}
    {a b : O → AutChar E} (hk : IsThetaLift κ e e' (fun o : O ↦ rankTwist (a o)) k)
    (hk' : IsThetaLift κ e' e'' (fun o : O ↦ rankTwist (b o)) k')
    (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E
      (homSigns (1 : X' → ℤˣ) (-(1 : X → ℤˣ) ⊕ᵥ (1 : X'' → ℤˣ))))))
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) :
    let L (o : O) : ((stdSpace E X).hom (stdSpace E X')).finitePart ⊗[ℂ]
        ((stdSpace E X').hom (stdSpace E X'')).finitePart →ₗ[ℂ]
          ↥(AlgForm X κ e) →ₗ[ℂ] ↥(AlgForm X'' κ e'') :=
      TensorProduct.lift (LinearMap.flip
        (compl₁₂ (llcomp ℂ (AlgForm X κ e) (AlgForm X' κ e') (AlgForm X'' κ e'')) (k' o) (k o)))
    ∃ t'' : (WeylIndex X'' κ → ℂ) →ₗ[ℂ] ℂ,
      ∀ (o : O) (f : 𝒮 (V.hom V')) (f' : 𝒮 (V'.hom V''))
        (g₀ : G E ε) (g₁ : G E ε') (g₂ : G E ε'')
        (y : ((stdSpace E X).hom (stdSpace E X')).finitePart ⊗[ℂ]
          ((stdSpace E X').hom (stdSpace E X'')).finitePart) (ψ : AlgForm X κ e),
      let f₁ := twistedPairWeil (rankTwist (a o)) (g₀, g₁) f
      let f₂ := twistedPairWeil (rankTwist (b o)) (g₁, g₂) f'
      R.splitting.zeroTerm (homHeisenbergOp (stackedStringMap Y Y' Y'') (arrowProduct f₁ f₂)) =
        ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X''))).integrated v (arrowTensor y) →
      ∀ x : G E (1 : X₀ → ℤˣ),
        Y'.unfoldStep Y'' (rankTwist (b o)) (twistedPairWeil (rankTwist (b o)) (g₁, 1) f')
          (fun r ↦ Y.unfoldStep Y' (rankTwist (a o)) (twistedPairWeil (rankTwist (a o)) (g₀, 1) f)
            (Y.sourceFn t ψ) (r.val * g₁)) (Y''.inclX x * g₂) =
          algFormCoeff 1 t'' (L o y ψ) (R.embX x) := by
  intro L
  obtain ⟨t'', ht⟩ := integral_theta_tripleWeil_eq_lift_comp hk hk'
    (doubleBesselMeanFactor Y Y' • v) t
  refine ⟨t'', fun o f f' g₀ g₁ g₂ y ψ h_zero x ↦ ?_⟩
  have h_mean := R.unfoldStep_unfoldStep_eq_doubleBesselIntegral (a o) (b o) f f' g₀ g₁ g₂
    (Y.sourceFn t ψ) (Y.isEquivariant_sourceFn R.odd_length t ψ) x
  refine h_mean.trans (Eq.trans ?_ (ht o y ψ (R.embX x)))
  simp [h_zero, sourceFn_inclX, integral_const_mul]

end ThetaLift.Seesaw
