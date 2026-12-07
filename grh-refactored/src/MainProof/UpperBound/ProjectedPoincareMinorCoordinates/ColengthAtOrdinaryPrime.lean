module

public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.SourceCoordinates
public import AutomorphicTheory.ThetaLift.Divisibility.SourceMinorCoordinates

/-!
# Source colength at an ordinary prime

## Relation to the literature

Source: undetermined.
-/

open CyclotomicTower AutomorphicForm NumberFields PadicHodge SchurModule ThetaFunction ThetaLift ProductFormula

@[expose] public section

noncomputable section

open scoped NNReal ENNReal Pointwise

namespace AdmissibleData

open Finset Real

/-- The integral source coordinates have colength at most one at an ordinary prime. -/
theorem exists_ramifiedSourceCoordinates_at_ordinaryPrime
    {P : Parameters} (D : AdmissibleData P) (ι : PrimePadicIso)
    (hN : (ι.prime : ℕ) ≠ D.N)
    (hm : ¬ ((ι.prime : ℕ) ∈ D.smallNonsplitPrimes ∧ D.IsExceptional ι.prime)) :
    ∃ cs : D.RamifiedSourceForm →ₗ[ℂ] (D.ramifiedSourceCoordinateIndex → ℂ),
      coordinateLattice ι cs ≤ D.ramifiedLocalSourceModuleAt ι ∧
      colengthNorm ι cs (D.ramifiedIntegralLatticeAt ι) ≤ 1 := by
  classical
  let : PadicPlace ι.prime := ι.place
  obtain ⟨cs, h_coords, h_norm⟩ := AutomorphicForm.exists_pullback_coordinateLattice_integralFormAt_one
    (κ := D.liftColumnCounts)
    (e := D.lastEntry 0) (K := D.levelX 0) ι D.RamifiedSourceForm.subtype
  have h_local : D.localSourceModule ι.prime = D.IntegralSourceForm :=
    D.localSourceModule_eq_integral hN hm
  refine ⟨cs, fun φ hφ ↦ ?_, h_norm.le⟩
  · simpa only [ramifiedLocalSourceModuleAt, h_local] using h_coords.le hφ

end AdmissibleData

end
