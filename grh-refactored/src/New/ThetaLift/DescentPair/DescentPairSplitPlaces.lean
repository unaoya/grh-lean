module

public import Lib.ClassField.HeckeL.EulerProduct
public import Lib.ClassField.Places.CMExtensions
public import Lib.General.NumberTheory.FrobeniusOrbits
public import New.ThetaLift.DescentPair.AuxiliaryPair
public import New.Setting.AdmissibleData
public import New.NumberTheory.Fields.DataExistence.LevelRange
public import New.NumberTheory.PrimeSums
public import New.Setting.CMConstants.VacuumCMConstants
public import New.ThetaFunction.SpaceTheta.VacuumData
public import Lib.CM.FiniteLattices
public import Lib.Weil.ThetaFunctionals.CanonicalTheta
public import New.ThetaFunction.SpaceTheta.ResolutionProducts
public import New.NumberTheory.Zeros.PrimeError

/-! # Split places away from the descent level -/

@[expose] public section

namespace New.Selmer

open GaloisRep

variable {P : Parameters} {D : Data P} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]

/-- Infinitely many places of `E` are split and are, with their conjugates, outside the places of
the descent pair `O`. -/
lemma frequently_isSplit_notMem_places (O : DescentPair D.E r n) :
    ∃ᶠ w : FinPlace D.E in Filter.cofinite, w.IsSplit ∧ w ∉ O.places.conjClosure := by
  classical
  -- Places of prime norm are split and infinite in number; finitely many lie in
  -- `O.places.conjClosure`.
  exact frequently_prime_q.mp ((eventually_notMem_star_notMem 1 O.places.toFinset).mono
    fun w h_off h_prime ↦ ⟨isSplit_of_q_prime h_prime, by grind⟩)

end New.Selmer
