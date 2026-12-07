module

import MainProof.Data.GoodTupleLabels
public import MainProof.Data.DescentPairOfData

public import KeyTheorems.GoodTwists.RegularFamily.LiftSettings
public import MainProof.Data.GoodTypes
public import MainProof.Data.CharacterLiftNorm
public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import MainProof.Data.GridCentres
public import MainProof.Data.IndexCounts
public import MainProof.Data.PrincipalForms
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.GradedLiftSpaces
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.SingleLifts.SignedBlockDescentPair
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import MainProof.Data.CriticalPairs
public import MainProof.Data.Defs
public import MainProof.Data.RowIndices
public import MainProof.Data.Sizes.Field
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales

/-!
# Lift settings used in the regular-family theorem
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil GoodTwists

@[expose] public section

open Selmer

open ThetaLift.Rows

open Rows

open GoodTwists FiniteGL

open GoodTwists.Selmer Fintype Polynomial in
/-- A standard good tuple family gives an admissible lift setting for any twist. -/
lemma Selmer.isLiftSetting_of_goodTupleFamilies {P : Parameters} {D : AdmissibleData P}
    (ϑ : ClassField.Twist D.E (D.M * D.N)) (j : D.LiftIndex)
    {c : ∀ i : (D.descentPair ϑ j).ChosenIndex, (ResField ((D.descentPair ϑ j).chosenPlace i))[X]}
    (hc : c ∈ D.goodTupleFamilies) :
    IsLiftSetting D.levelPrime {w | D.IsChosen w} D.chiMLocal D.m D.r D.t
      (D.descentPair ϑ j) c (D.levelPlaces ϑ) ϑ.tamePart := by
  classical
  have h_card : card (RowBasisIndex (D.n 0) D.m) = D.r := D.card_rowIndex
  have h_string : (D.descentPair ϑ j).rankDiff = D.t := by
    simp only [DescentPair.rankDiff, Fintype.card_sum, Fintype.card_fin, Nat.add_sub_cancel_left, h_card]
  refine isLiftSetting_of_levelGeneratorAllowedLabels (order := P.q₂ D.towerExp)
    D.levelPrime_prime D.piM_mul_star
    (fun w hw ↦ D.q_eq_levelPrime (w.firstLevelPrimeIndex_mem_of_divides D.levelPrime D.piM_mul_star hw))
    D.dvd_levelPrime_sub_one (Equiv.refl (Σ k : Fin 2, D.ChosenPlace k)) (fun _ ↦ rfl)
    ϑ.toTameChar rfl Subtype.range_coe j rfl
    ⟨by simpa only [h_card] using D.r_odd, h_string.symm ▸ D.t_odd⟩ h_card h_string.le ?_
  intro k
  exact mem_goodTuples.1 (D.goodTupleFamily_mem_goodTuples hc k)

open GoodTwists.Selmer Fintype Polynomial in
/-- A standard main pair has the rank-one lift setting for any twist. -/
lemma Selmer.isLiftSetting_of_mainPair {P : Parameters} {D : AdmissibleData P}
    (ϑ : ClassField.Twist D.E (D.M * D.N)) {pair : D.CriticalPair} {j : ℕ}
    (hp : pair.IsMainPair j) :
    IsLiftSetting D.levelPrime {w | D.IsChosen w} D.chiMLocal D.m D.r D.t
      (pair.lValueData hp.hasLiftRank ϑ).descentPair (fun _ ↦ X - 1) (D.levelPlaces ϑ) ϑ.tamePart := by
  have h_fit : pair.HasLiftRank (AdmissibleData.RankOneIndex pair.z) := hp.hasLiftRank
  have hz : pair.z ∈ Set.Ioc D.m D.r := hp.z_mem
  have h_size : 8 * D.m < P.q₁ D.towerExp * P.d := D.nat_lt_of_hasLogBound
  have h_order : j < P.q₂ D.towerExp := by
    exact (hp.j_mem.2.trans (by omega : D.m ≤ 8 * D.m)).trans_lt
      (h_size.trans_le (Nat.le_of_dvd (NeZero.pos _) P.q₁_mul_d_dvd_q₂))
  exact GoodTwists.Selmer.isLiftSetting_of_splitLevelDegreeOneLabels D.levelPrime_isSplitPrimeProductNorm
    (fun w hw ↦ D.q_eq_levelPrime (w.firstLevelPrimeIndex_mem_of_divides D.levelPrime D.piM_mul_star hw))
    D.dvd_levelPrime_sub_one (Equiv.refl _) (fun _ ↦ rfl) ϑ.toTameChar
    rfl Subtype.range_coe ⟨j, hp.j_mem⟩ h_order (congrArg (· * ϑ.tamePart) hp.tamePart_eq)
    (by grind [Fintype.card_unique]) (by grind [Fintype.card_unique]) (by grind [Fintype.card_unique])
