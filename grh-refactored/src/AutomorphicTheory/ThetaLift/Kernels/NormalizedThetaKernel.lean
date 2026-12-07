module

public import AutomorphicTheory.ThetaFunction.JetScale.SchurJets
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs

/-!
# The normalized definite theta kernel

The derivatives in the jet matrix use the cyclotomic period scale multiplied
by the scale of the kernel.
-/

@[expose] public section

open ClassField CyclotomicTower NumberFields ThetaLift UnitaryGroups Weil

noncomputable section

namespace CyclotomicTower.Parameters

variable (P : Parameters) {s : ℕ} {n n' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] {κ : P.Φ s → ℕ → ℕ}

/-- The definite theta kernel whose jet map on a datum `f` is the linear map
with matrix `P.normalizedSchurJet κ c f.val`. -/
abbrev normalizedThetaKernel {eb e ea : P.Φ s → ℤ}
    (hκ : IsLiftWeight n n' κ eb e) (c : ℂ) {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ} (ha : a.HasWeight ea ψ)
    (hb : b.HasWeight eb ψ') (K : Subgroup (Gf (P.E s) n)) :
    Kernel n n' κ e ea K ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart :=
  thetaKernel hκ (c * P.jetScale s) ha hb K

end CyclotomicTower.Parameters
