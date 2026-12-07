module

public import AutomorphicTheory.AutomorphicForm.Levels.FirstFactorModulus
public import KeyTheorems.ChainVolume.ComparisonGeometry.LineCoordinateData
public import KeyTheorems.Exchange.DefiniteSpace.CarrierIndices
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.Sizes.Ranks

/-! # Standard data for the first-factor bounds -/

open AutomorphicForm CyclotomicTower NumberField

@[expose] public section

namespace AdmissibleData

variable {P : Parameters} {D : AdmissibleData P}

/-- The twist norm times the square of the level norm belongs to the first-factor modulus. -/
lemma twistNorm_mul_M_sq_mem_twistModulus (ϑ : ClassField.Twist D.E (D.M * D.N)) :
    (↑(ϑ.normQ * D.M ^ 2) : 𝓞 D.E) ∈ (D.twistModulus ϑ 2).ideal :=
  LevelPlaces.mul_twistNorm_mem_levelModulus_of_splitPrimeProductNorm
    D.levelPrime D.levelPrime_isSplitPrimeProductNorm
    ϑ.toTameChar.Q (D.levelPlaces ϑ.toTameChar).apart 2

/-- The positive-column numbering for the first factor at the standard stage `j`. -/
abbrev firstFactorPositiveColumnEquiv (j : D.LiftIndex) :
    (Fin (2 * D.m) ⊕ Exchange.FirstFactorIndex D.RowIndex D.m j) ≃
      (Fin (D.posRank j) ⊕ Exchange.AddedIndex D.m j) :=
  Exchange.positiveColumnEquiv D.basisNumber D.m j (D.posRank j)
    (Exchange.rowRank_add_stage_eq_posRank_add_chainLength D.r D.k D.m j D.r_add_one D.k_pos)

end AdmissibleData
