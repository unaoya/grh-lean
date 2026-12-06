module

public import KeyTheorems.GoodTwists.RegularFamily.Statement
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPart
public import KeyTheorems.Exchange.NumberTheory.Twists.LValueRatios
public import KeyTheorems.Exchange.SiegelWeil.Tower.FiniteTateIntegral
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.CriticalPairRatios
public import MainProof.Data.CriticalPairs
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPartIntegrality
public import MainProof.Data.SourceFormSpace
public import MainProof.Data.TargetParameter
public import NumberTheory.ClassField.NumberTheory.Twists.TrivialTwist
public import MainProof.Data.CharacterLiftNorm
public import MainProof.LowerBound.NormalizedChainVolume.ClassNumberBounds
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPartJetBounds
public import NumberTheory.ProductFormula.PrimePadicIso
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormReciprocal
public import AutomorphicTheory.ThetaLift.DescentPair.EmptyRowPair
public import AutomorphicTheory.ThetaLift.PairLifts.UntwistedPairNorm

/-!
# Standard empty-row pair for a main pair

The standard empty-row pair has trivial twist data and the same rank as the main pair.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

open ThetaLift.Rows

open Rows

open ProductFormula

noncomputable section

namespace ClassField.CriticalPair

open Fintype NumberField Real

variable {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
  {pointUpper : ℕ} {weightUpper : ℝ} {p : CriticalPair E allowed pointUpper weightUpper}
  {j m r : ℕ} {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
  {liftWeightAtJ : InfinitePlace E → ℕ}

/-- A main pair has rank at least four. Its rank is at most `pointUpper` if twice the upper
bound on its point is at most `pointUpper`. -/
private lemma IsMainPair.card_rankOneIndex_mem_Icc (hp : p.IsMainPair j m r ω liftWeightAtJ)
    (hr : 2 * r ≤ pointUpper) : card (RankOneIndex p.z) ∈ Set.Icc 4 pointUpper := by
  obtain ⟨h_card, h_two⟩ := hp.hasLiftRank
  have hz := hp.z_mem.2
  rw [h_card]
  exact ⟨by omega, (Nat.mul_le_mul_left 2 hz).trans hr⟩

end ClassField.CriticalPair

/-! ## Standard data -/

namespace AdmissibleData

variable {P : Parameters} {D : AdmissibleData P}

open Fintype Real WeilData CriticalPair AutChar

/-- The empty-row pair of trivial twist data at the rank of a supplied main pair. -/
noncomputable def mainPairEmptyRow {j : ℕ} {p : D.CriticalPair} (hp : p.IsMainPair j) : D.CriticalPair :=
  have hr : Fintype.card (RankOneIndex p.z) ∈ Set.Icc 4 D.t := by
    exact ClassField.CriticalPair.IsMainPair.card_rankOneIndex_mem_Icc hp
      (Nat.mul_le_mul_right D.r (by decide : 2 ≤ 5))
  ThetaLift.emptyRowPair D.finite_isChosen D.le_of_hasLogBound (RankOneIndex p.z) hr.1 hr.2 1

/-- The comparison pair has the same rank as the main pair and has an empty row. -/
lemma mainPairEmptyRow_hasEmptyRow {j : ℕ} {p : D.CriticalPair} (hp : p.IsMainPair j) :
    (mainPairEmptyRow hp).HasEmptyRow (RankOneIndex p.z) := by
  have hr := ClassField.CriticalPair.IsMainPair.card_rankOneIndex_mem_Icc hp
    (Nat.mul_le_mul_right D.r (by decide : 2 ≤ 5))
  exact (ThetaLift.emptyRowPair_spec D.finite_isChosen D.le_of_hasLogBound _
    hr.1 hr.2 ⟨p.z, hp.hasLiftRank.1⟩ 1).2

end AdmissibleData

end
