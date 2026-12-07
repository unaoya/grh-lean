module

public import AutomorphicTheory.ThetaFunction.JetScale.Periods
public import AutomorphicTheory.ThetaFunction.Weil.ThetaExpansions.ThetaJets

/-!
# The normalized Schur jet

The matrix of derivatives of a theta series for the definite pair, at the
product of a chosen scale with the cyclotomic period scale.
-/

@[expose] public section

open CyclotomicTower Matrix NumberFields SchurModule ThetaFunction UnitaryGroups Weil

noncomputable section

namespace CyclotomicTower.Parameters

variable (P : Parameters) {s : ℕ} {n n' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n']

/-- The Schur matrix of the theta jet at scale `c * P.jetScale s`. -/
abbrev normalizedSchurJet (κ : P.Φ s → ℕ → ℕ) (c : ℂ) :
    𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) →ₗ[ℂ]
      Matrix (WeylIndex n' κ) (WeylIndex n κ) ℂ :=
  schurJet κ ∘ₗ Space.jetSeries ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))
    (c * P.jetScale s)

end CyclotomicTower.Parameters
