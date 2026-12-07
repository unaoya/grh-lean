module

public import KeyTheorems.ChainVolume.HeckeValues.MainPairTestBounds
public import MainProof.Data.CriticalPairs
public import MainProof.LowerBound.NormalizedChainVolume.MainPairReciprocal
public import MainProof.LowerBound.NormalizedChainVolume.HeckeValueFactors
public import MainProof.LowerBound.NormalizedChainVolume.TestFormPairings
public import MainProof.LowerBound.NormalizedChainVolume.UntwistedPairNorm
import MainProof.LowerBound.NormalizedChainVolume.TestCoefficientBounds
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.Sizes.Field
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.Sizes.Weights
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.LevelsAndForms
public import MainProof.Data.Defs
public import MainProof.LowerBound.NormalizedChainVolume.ClassSumExchanges

/-!
# Main-pair reciprocal at the vacuum point

At the trivial twist, the nonzero test coefficient and its conjugate bound
give the nonvanishing and archimedean estimate for the reciprocal.
-/

open AutomorphicForm ClassField CyclotomicTower Finset NumberFields Real
open _root_.Exchange (heckeMainIndices)

@[expose] public section

namespace AdmissibleData

variable {P : Parameters} {D : AdmissibleData P}

section VacuumPoint

open _root_.Exchange (heckeMainIndices)

variable {q₂ : D.CriticalPair} (hq₂ : q₂.HasEmptyRow (Fin 4))
  (y₀ : Fin 12 × Unit → 𝔸f D.E)

/-- The normalized main-pair reciprocal using the test coefficient at the
supplied vacuum point. -/
noncomputable def mainPairReciprocalAtVacuumPoint (j : D.LiftIndex) (a : ↥(heckeMainIndices D.m D.k)) :
    (ClassField.Twist D.E (D.M * D.N)) → ℂ :=
  let hp := isMainPair_lowerPoint_exchangePair_none j a.2
  normalizedMainPairReciprocal hp (mainPairEmptyRow_hasEmptyRow hp) (mainPairTestCoefficient hp hq₂ y₀)

end VacuumPoint

/-- The underlying weight is at most the jet degree of the main pair. -/
private lemma weight_le_mainPair_jetDegree {j : D.LiftIndex} {p : D.CriticalPair}
    (hp : p.IsMainPair j) (τ : D.Φ) : D.weight τ ≤ p.negWeight τ - p.z := by
  have h_lower : D.weight τ + D.t ≤ D.liftWeight j τ := by
    rw [D.liftWeight_eq j τ]
    have h_gap := D.k_add_t_add_one_le_halfGap
    omega
  have h_weight := hp.le_negWeight τ
  have h_point := hp.z_mem.2
  omega

/-- The level is at least the period scale used to compare jet costs. -/
private lemma mainPair_periodScale_le : 1 ≤ (D.M : ℝ) / P.bigOmega D.towerExp :=
  D.le_of_hasLogBound

/-- The denominator contribution of the empty-row pair fits the base log budget. -/
private lemma mainPair_denominatorLog_le (q : D.CriticalPair) :
    log D.chosenGroupOrder + 8 * D.f * q.z * log D.M ≤ D.x ^ 33 := by
  let : D.HasLogUpper q.z (5 * D.logX + 8) := D.hasLogUpper_of_le q.z_mem.2
  exact D.le_of_hasLogBound

/-- At the trivial twist, the vacuum-point reciprocal is nonzero and obeys
the main-pair Hecke bound with the jet cost subtracted. -/
private theorem mainPairReciprocalAtVacuumPoint_untwisted_spec
    {q₂ : D.CriticalPair} (hq₂ : q₂.HasEmptyRow (Fin 4))
    (y₀ : Fin 12 × Unit → 𝔸f D.E)
    (j : D.LiftIndex) (a : ↥(heckeMainIndices D.m D.k))
    (h_ne : mainPairTestCoefficient (isMainPair_lowerPoint_exchangePair_none j a.2) hq₂ y₀ ≠ 0)
    (h_arch : ∀ σ : ℂ ≃+* ℂ,
      ‖σ (mainPairTestCoefficient (isMainPair_lowerPoint_exchangePair_none j a.2) hq₂ y₀)‖ ≤
        exp (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)) :
    mainPairReciprocalAtVacuumPoint hq₂ y₀ j a 1 ≠ 0 ∧
      ∀ σ : ℂ ≃+* ℂ, ‖σ (mainPairReciprocalAtVacuumPoint hq₂ y₀ j a 1)‖ ≤
        exp (D.mainPairBaseHeckeLogBound - D.mainPairHeckeJetLog) := by
  have hp := isMainPair_lowerPoint_exchangePair_none j a.2
  have h_norm : ((1 : ClassField.Twist D.E (D.M * D.N)).toTameChar).normQ = 1 :=
    ClassField.Twist.normQ_one
  simpa only [mainPairBaseHeckeLogBound, mainPairReciprocalAtVacuumPoint,
    mainPairHeckeJetLog, ThetaLift.mainPairHeckeJetLog, AdmissibleData.jetSize, Parameters.jetLogSize,
    normalizedMainPairReciprocal, ClassField.CriticalPair.normalizedTestFormReciprocal,
    h_norm, one_pow] using!
    ClassField.CriticalPair.untwistedTestFormReciprocalAtLevel_spec_of_logBounds
      (levelModulus := D.M * D.N) hp.hasLiftRank (mainPairEmptyRow_hasEmptyRow hp)
      (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) (fun χ ↦ (D.levelPlaces χ).apart)
      D.range_chosenPlace D.piMBar (M := D.M) (order := D.chosenGroupOrder)
      (by simpa [AdmissibleData.M] using D.piMBar_mul_star) h_ne h_arch
      (mainPair_periodScale_le (D := D)) (weight_le_mainPair_jetDegree hp)
      (mainPair_denominatorLog_le _)

/-- A nonvanishing vacuum gives the nonzero untwisted reciprocal and its archimedean bound. -/
theorem mainPairReciprocalAtVacuumPoint_untwisted_spec_of_ne_zero_vacuum
    {q₂ : D.CriticalPair} (hq₂ : q₂.HasEmptyRow (Fin 4))
    (y₀ : Fin 12 × Unit → 𝔸f D.E)
    (hy₀ : P.intVacuum (ThetaFunction.V₁₂ P D.towerExp) (Weil.finVec y₀) ≠ 0)
    (j : D.LiftIndex) (a : ↥(heckeMainIndices D.m D.k)) :
    mainPairReciprocalAtVacuumPoint hq₂ y₀ j a 1 ≠ 0 ∧
      ∀ σ : ℂ ≃+* ℂ, ‖σ (mainPairReciprocalAtVacuumPoint hq₂ y₀ j a 1)‖ ≤
        exp (D.mainPairBaseHeckeLogBound - D.mainPairHeckeJetLog) :=
  let hp := isMainPair_lowerPoint_exchangePair_none j a.2
  mainPairReciprocalAtVacuumPoint_untwisted_spec hq₂ y₀ j a
    (mainPairTestCoefficient_ne_zero hp hq₂ y₀ hy₀)
    (norm_mainPairTestCoefficient_conjugate_le hp hq₂ y₀ hy₀)

end AdmissibleData
