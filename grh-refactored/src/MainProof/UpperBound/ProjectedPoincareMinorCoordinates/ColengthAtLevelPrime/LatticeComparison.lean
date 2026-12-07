module

public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.SourceCoordinates
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.PrimeLosses
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.LevelsAndForms
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LevelPrimeCharacters

/-!
# The ramified lattice of the level-prime Up pullback

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil HeckeColength ProductFormula

@[expose] public section

noncomputable section

open scoped NNReal ENNReal Pointwise

namespace AdmissibleData

open Finset Real

open AutomorphicForm.IsSplitLevel
open Matrix Equiv IsSplitLevel NumberField Gf

variable {P : Parameters} (D : AdmissibleData P)

/-- The initial source space is the level-fixed algebraic form space of last entry zero. -/
lemma sourceForm_eq_levelSpace_zero :
    D.SourceForm = levelSpace (algFormRep D.liftColumnCounts 0) (D.levelX 0) 1 := rfl

/-- The pullback obtained from the last-diagonal coordinates lies in the
ramified Up-integral lattice at the level prime. -/
lemma levelPrimeCoordinatePullback_le (hp : D.N.Prime) (iso : ℂ ≃+* PadicAlgCl D.N) :
    let ι : PrimePadicIso := ⟨⟨D.N, hp⟩, iso⟩
    let : PadicPlace D.N := ι.place
    let : IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N :=
      P.isSplitLevel_conjugateInducedPlaces D.towerExp D.N D.N_modEq_one_conductor
    let S := levelSpace (algFormRep D.liftColumnCounts 0) (D.levelX 0) 1
    let incl := (S.subtype.comp D.RamifiedSourceForm.subtype).restrictScalars ι.integers
    let U := IsSplitLevel.upOperator (N := D.N) (D.formRepAtN 0)
    ((IntegralFormAt S (D.diagPointN 0)).comap ((U ^ (D.ϱ + 1)).restrictScalars ι.integers)).comap incl ≤
      D.upIntegralSourceLatticeAt ι rfl := by
  let ι : PrimePadicIso := ⟨⟨D.N, hp⟩, iso⟩
  let : PadicPlace D.N := ι.place
  let : IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N :=
    P.isSplitLevel_conjugateInducedPlaces D.towerExp D.N D.N_modEq_one_conductor
  dsimp only [upIntegralSourceLatticeAt]
  intro φ hφ
  simp only [UpIntegralForm, integralFormPreimageOfPow, D.sourceForm_eq_levelSpace_zero]
  exact hφ

end AdmissibleData

end
