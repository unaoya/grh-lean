module

public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.SourceCoordinates
public import AutomorphicTheory.ThetaLift.Divisibility.SourceMinorCoordinates
public import MainProof.Data.PrimeLosses
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.LevelsAndForms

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

/-- Pulling back the integral coordinates to the ramified source gives colength norm at most one. -/
private theorem exists_ramifiedSourceCoordinates_integral
    {P : Parameters} (D : AdmissibleData P) (ι : PrimePadicIso) :
    ∃ cs : D.RamifiedSourceForm →ₗ[ℂ] (D.ramifiedSourceCoordinateIndex → ℂ),
      coordinateLattice ι cs ≤ D.ramifiedIntegralLatticeAt ι ∧
      colengthNorm ι cs (D.ramifiedIntegralLatticeAt ι) ≤ 1 := by
  let : PadicPlace ι.prime := ι.place
  obtain ⟨cs, h_coords, h_norm⟩ := AutomorphicForm.exists_pullback_coordinateLattice_integralFormAt_one
    (κ := D.liftColumnCounts)
    (e := D.lastEntry 0) (K := D.levelX 0) ι D.RamifiedSourceForm.subtype
  exact ⟨cs, h_coords.le, h_norm.le⟩

/-- At a small nonsplit prime with `¬ D.IsExceptional ι.prime`, the coordinate lattice lies
in `D.ramifiedIntegralLatticeAt ι` and its colength norm there is at most one. -/
theorem exists_ramifiedSourceCoordinates_at_ordinarySmallNonsplitPrime
    {P : Parameters} (D : AdmissibleData P) (ι : PrimePadicIso)
    (_h : (ι.prime : ℕ) ∈ D.smallNonsplitPrimes ∧ ¬ D.IsExceptional ι.prime) :
    ∃ cs : D.RamifiedSourceForm →ₗ[ℂ] (D.ramifiedSourceCoordinateIndex → ℂ),
      coordinateLattice ι cs ≤ D.ramifiedIntegralLatticeAt ι ∧
      colengthNorm ι cs (D.ramifiedIntegralLatticeAt ι) ≤ 1 :=
  exists_ramifiedSourceCoordinates_integral D ι

/-- When `ι.prime` lies outside `D.smallNonsplitPrimes` and differs from `D.N`,
the coordinate lattice lies in `D.ramifiedIntegralLatticeAt ι` with colength norm at most one. -/
theorem exists_ramifiedSourceCoordinates_at_remainingPrime
    {P : Parameters} (D : AdmissibleData P) (ι : PrimePadicIso)
    (_h : (ι.prime : ℕ) ∉ D.smallNonsplitPrimes ∧ (ι.prime : ℕ) ≠ D.N) :
    ∃ cs : D.RamifiedSourceForm →ₗ[ℂ] (D.ramifiedSourceCoordinateIndex → ℂ),
      coordinateLattice ι cs ≤ D.ramifiedIntegralLatticeAt ι ∧
      colengthNorm ι cs (D.ramifiedIntegralLatticeAt ι) ≤ 1 :=
  exists_ramifiedSourceCoordinates_integral D ι

end AdmissibleData

end
