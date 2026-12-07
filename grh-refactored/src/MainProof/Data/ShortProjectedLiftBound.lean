module

public import MainProof.Data.CompositeLiftBounds
public import MainProof.Data.ProjectedPoincare
public import MainProof.Data.PrimeLosses

/-! # Logarithmic squared-norm bound for short projected lifts -/

open CyclotomicTower Real Finset

@[expose] public section

namespace AdmissibleData

/-- The short form's logarithmic squared-norm bound after the lift and projection. -/
noncomputable abbrev shortProjectedLiftLogNormSqBound {P : Parameters} (D : AdmissibleData P)
    (B : ℝ) : ℝ :=
  D.mainAmount - D.m * D.totalRemainder +
    2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) + B + D.compositeLiftLogError +
    log D.projectedPoincareClassFactor

end AdmissibleData

end
