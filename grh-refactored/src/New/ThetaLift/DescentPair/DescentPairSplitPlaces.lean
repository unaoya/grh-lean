module

public import Lib.ClassField.HeckeL.EulerProduct
public import Lib.ClassField.Places.CMExtensions
public import Lib.General.NumberTheory.FrobeniusOrbits
public import New.ThetaLift.DescentPair.AuxiliaryPair
public import New.Setting.Data
public import New.NumberTheory.Levels.LevelN.LevelRange
public import New.NumberTheory.PrimeSums.PrimeSums
public import New.ThetaFunction.CMConstants.VacuumCMConstants
public import New.ThetaFunction.SpaceTheta.VacuumData
public import Lib.CM.FiniteLattices
public import Lib.Weil.ThetaFunctionals.CanonicalTheta
public import New.ThetaFunction.SpaceTheta.ResolutionProducts
public import New.NumberTheory.Zeros.PrimeError

/-! # Split places away from the descent level -/

@[expose] public section

namespace New.Selmer

open NumberField

variable {E r n : Type} [Field E] [CMType E]
  [Fintype r] [DecidableEq r] [Fintype n]

/-- Infinitely many places of a CM field are split and avoid a finite set `S` and its conjugate. -/
lemma _root_.New.frequently_isSplit_notMem_conjClosure {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {S : Set (FinPlace E)} (hS : S.Finite) :
    ∃ᶠ w : FinPlace E in Filter.cofinite, w.IsSplit ∧ w ∉ S.conjClosure := by
  refine frequently_prime_q.mp ?_
  filter_upwards [(finite_prime_q_star_eq E).eventually_cofinite_notMem,
    hS.conjClosure.eventually_cofinite_notMem] with w h_split h_off h_prime
  exact ⟨fun hw ↦ h_split ⟨h_prime, hw⟩, h_off⟩

/-- Infinitely many places of `E` are split and are, with their conjugates, outside the places of
the descent pair `O`. -/
lemma frequently_isSplit_notMem_places (O : DescentPair E r n) :
    ∃ᶠ w : FinPlace E in Filter.cofinite, w.IsSplit ∧ w ∉ O.places.conjClosure :=
  frequently_isSplit_notMem_conjClosure (Set.finite_range O.placeAt)

end New.Selmer
