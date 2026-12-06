module

public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import MainProof.Data.GridCentres
public import New.LowerBound.NormalizedChainVolume.IndexCounts
public import MainProof.Data.PrincipalForms
public import MainProof.Data.TwistLevelPlaces
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.SingleLifts.SignedBlockDescentPair
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.Reproduction
public import KeyTheorems.Exchange.DefiniteSpace.CarrierClassSumIntegrals
public import KeyTheorems.ChainVolume.CarrierForms.ClassSumExchanges
public import KeyTheorems.Exchange.DefiniteSpace.CarrierHeckeIndices
public import KeyTheorems.ChainVolume.CarrierForms.ExchangePairBounds
public import KeyTheorems.Exchange.DefiniteSpace.DeterminantKernels
public import KeyTheorems.Exchange.DefiniteClassSums
public import KeyTheorems.Exchange.DefiniteSpace.ClassSumConjugation
public import KeyTheorems.ChainVolume.CarrierForms.FirstFactorBounds
public import MainProof.Data.CriticalPairs

/-!
# Three exchanges for the comparison operator

Successive exchanges identify the comparison integral with the carrier form.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

open PoincareMap

noncomputable section

namespace ThetaLift.Rows

/-- A form of cuspidal type that is fixed by the kernel of reduction at a family of
places is rapid at any principal level whose generator lies in every ideal of
the family. -/
private lemma mem_rapidOfLevel_of_isCuspKernel {E n I : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s}
    {F : UnitaryGroups.G E s → ℂ} {e : GInf E s → ℂ} {B : ℕ}
    (he : IsCuspKernel B e) (hF : V.IsForm e F)
    (w : I → FinPlace E) (h_level : HasLevel F (levelOf (n := n) w ⊥))
    {π a : NumberField.RingOfIntegers E} (hπ : ∀ i, π ∈ (w i).asIdeal) (ha : π ∣ a) :
    F ∈ rapidOfLevel V a := by
  exact ⟨hF.mem_rapidAutomorphicForm he,
    fun k ↦ funext (h_level k (principalLevel_le_levelOf_of_dvd hπ ha k.prop))⟩

end ThetaLift.Rows

end
