module

public import New.Derivatives.FormalGroup.CMCurve

/-!
# Bounds for torsion values on the chosen CM curve

The supremum bounds the conjugates of theta values at torsion points of the CM curve.
The ceiling of this bound plus two is the constant used to scale the integral vacuum.
-/

@[expose] public section

noncomputable section

namespace New.Parameters

open Real CMLattice

/-- The supremum of the norms of all Galois conjugates of the torsion values.
The rewritten vacuum bound uses this fixed real number. -/
def torsionValueBound (P : Parameters) : ℝ :=
  ⨆ (σ : Gal(ℂ/K P)) (x : K P), ‖σ (P.cmCurve.twistedTranslate 1 (x * P.cmPeriod) P.cmCurve.θ 0)‖

/-- The constant `⌈P.torsionValueBound⌉₊ + 2` in the integral vacuum estimate. -/
def vacuumBoundConst (P : Parameters) : ℕ := ⌈P.torsionValueBound⌉₊ + 2

end New.Parameters
