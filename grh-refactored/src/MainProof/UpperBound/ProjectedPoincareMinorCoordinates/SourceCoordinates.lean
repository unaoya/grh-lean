module

public import AutomorphicTheory.ThetaLift.Divisibility.PrimeKindPartition
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LocalSourceModule
public import MainProof.Data.LevelsAndForms
public import MainProof.Data.PrimeLosses.PrimeKinds
public import MainProof.Data.PrimeLosses
public import NumberTheory.ProductFormula.CoordinateColength
public import MainProof.Data.Defs
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.Sizes.LevelPrimes
import AutomorphicTheory.AutomorphicForm.General.AdaptedGaugeCoordinates

/-!
# Source coordinates and lattices for the minor bounds

## Relation to the literature

Source: undetermined.
-/

open CyclotomicTower AutomorphicForm NumberFields PadicHodge SchurModule ThetaFunction ThetaLift ProductFormula

@[expose] public section

noncomputable section

open scoped NNReal ENNReal Pointwise

namespace AdmissibleData

open Finset Real

variable {P : Parameters} (D : AdmissibleData P)

/-- The class representatives and Weyl basis indices of a source coordinate system. -/
abbrev ramifiedSourceCoordinateIndex :=
  StdClasses (D.levelX 0) × WeylIndex (D.X 0) D.liftColumnCounts

/-- Integral source forms restricted to the ramified subspace at the given embedding. -/
abbrev ramifiedIntegralLatticeAt (ι : PrimePadicIso) :
    Submodule ι.integers D.RamifiedSourceForm :=
  letI := ι.place
  D.IntegralSourceForm.comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers)

/-- The Hecke enlargement restricted to ramified source forms at an exceptional prime. -/
abbrev exceptionalSourceLatticeAt (ι : PrimePadicIso)
    (h : IsExceptionalSmallPrime D.smallNonsplitPrimes D.IsExceptional ι.prime) :
    Submodule ι.integers D.RamifiedSourceForm :=
  let : PadicPlace ι.prime := ι.place
  (D.exceptionalSourceModule ι.prime h.1 h.2).comap
    (D.RamifiedSourceForm.subtype.restrictScalars ι.integers)

/-- The pullback of the Up-integral forms to the ramified source at the level prime. -/
abbrev upIntegralSourceLatticeAt (ι : PrimePadicIso) (hN : (ι.prime : ℕ) = D.N) :
    Submodule ι.integers D.RamifiedSourceForm :=
  match ι, hN with
  | ⟨⟨_, hp⟩, iso⟩, rfl =>
    let iN : PrimePadicIso := ⟨⟨D.N, hp⟩, iso⟩
    let : PadicPlace D.N := iN.place
    (D.UpIntegralForm.comap (D.SourceForm.subtype.restrictScalars iN.integers)).comap
      (D.RamifiedSourceForm.subtype.restrictScalars iN.integers)

/-- The local source module restricted to the ramified subspace at the given embedding. -/
abbrev ramifiedLocalSourceModuleAt (ι : PrimePadicIso) :
    Submodule ι.integers D.RamifiedSourceForm :=
  letI := ι.place
  (D.localSourceModule ι.prime).comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers)

/-- Pulling back the integral coordinates to the ramified source gives colength norm at most one. -/
theorem exists_ramifiedSourceCoordinates_integral
    (ι : PrimePadicIso) :
    ∃ cs : D.RamifiedSourceForm →ₗ[ℂ] (D.ramifiedSourceCoordinateIndex → ℂ),
      coordinateLattice ι cs ≤ D.ramifiedIntegralLatticeAt ι ∧
      colengthNorm ι cs (D.ramifiedIntegralLatticeAt ι) ≤ 1 := by
  let : PadicPlace ι.prime := ι.place
  obtain ⟨cs, h_coords, h_norm⟩ := AutomorphicForm.exists_pullback_coordinateLattice_integralFormAt_one
    (κ := D.liftColumnCounts)
    (e := D.lastEntry 0) (K := D.levelX 0) ι D.RamifiedSourceForm.subtype
  exact ⟨cs, h_coords.le, h_norm.le⟩

end AdmissibleData

end
