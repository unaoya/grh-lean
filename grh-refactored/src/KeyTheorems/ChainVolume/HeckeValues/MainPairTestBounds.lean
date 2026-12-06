module

public import KeyTheorems.ChainVolume.MainPairFiniteBounds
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
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormMultiplier
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormColumns
public import Foundations.LinearAlgebra.General.Groups.FiniteProductCancellation
public import AutomorphicTheory.ThetaFunction.IntegralVacuum
public import AutomorphicTheory.ThetaLift.PairLifts.MonomialWeylCoefficients
public import AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.AdmissibleData
public import New.LowerBound.CarrierForms.ClassSumExchanges
public import New.LowerBound.NormalizedChainVolume.NearPairs
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import NumberTheory.ClassField.NumberTheory.Twists.TrivialTwist
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.CriticalPairRatios
public import MainProof.Data.CriticalPairs
public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs
public import KeyTheorems.GoodTwists.RegularFamily.Statement
public import MainProof.Data.CharacterLiftNorm
public import AutomorphicTheory.ThetaLift.DescentPair.PointForms
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts
public import Representations.FiniteGL.Shintani.LabelCharacters
public import NumberTheory.ProductFormula.PrimePadicIso
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeSumBounds
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts.PeriodVanishing
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPartJetBounds
public import AutomorphicTheory.ThetaLift.PairLifts.UntwistedPairNorm
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPartIntegrality
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPart
public import KeyTheorems.Exchange.NumberTheory.Twists.LValueRatios
public import KeyTheorems.Exchange.SiegelWeil.Tower.FiniteTateIntegral
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.ThetaLift.PairLifts.CentralTranslationKernel
public import AutomorphicTheory.AutomorphicForm.General.StandardLevelBlocks
public import KeyTheorems.ChainVolume.HeckeValues.TestFormPairings
public import New.LowerBound.NormalizedChainVolume.HeckeValueFactors
public import KeyTheorems.GoodTwists.RegularFamily.LocalExponents
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormReciprocal
public import KeyTheorems.ChainVolume.HeckeValues.MainPairReciprocal
public import AutomorphicTheory.ThetaLift.DescentPair.EmptyRowPair
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.FinitePlaceRatioBounds

/-!
# Archimedean and finite bounds for the main-pair reciprocal

The archimedean estimate uses the jet degrees and the two Euler costs.
At a finite place, the estimate uses the critical-pair ratio and local tests.
A ramified empty-row pair supplies the auxiliary critical pair for the tests.
-/

open AutomorphicForm ClassField CyclotomicTower GoodTwists NumberFields ProductFormula Weil

@[expose] public section

namespace ThetaLift

open AutChar Finset Real SchurModule

/-- A weight-zero character whose tame part is nontrivial at every allowed
place gives a ramified critical pair with an empty row. -/
lemma emptyRowPair_hasEmptyRow_and_isRamified
    {E : Type} [Field E] [CMType E] [WeilData E]
    {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}
    (h_allowed : allowed.Finite) (h_bound : (pointUpper : ℝ) ≤ weightUpper)
    (n : Type) [Fintype n] (h_four : 4 ≤ Fintype.card n) (h_card : Fintype.card n ≤ pointUpper)
    (h_even : 2 ∣ Fintype.card n) (χ : tameChars h_allowed.toFinset)
    (h_ramified : ∀ w ∈ allowed, χ.val.2 w ≠ 1) :
    let p := emptyRowPair h_allowed h_bound n h_four h_card χ
    p.HasEmptyRow n ∧ p.IsRamified := by
  intro p
  obtain ⟨⟨_, h_tame⟩, h_empty⟩ :=
    emptyRowPair_spec h_allowed h_bound n h_four h_card h_even χ
  refine ⟨h_empty, fun w ↦ ⟨?_, ?_⟩⟩
  · exact fun hw ↦ of_not_not fun hw_off ↦ hw (p.tamePart_eq_one w hw_off)
  · have hp_tame : p.tamePart = χ.val.2 := h_tame
    rw [hp_tame]
    exact h_ramified w

/-- At a critical point at least two, the Euler logarithmic bound is at most twice the field degree. -/
private theorem _root_.New.pairLiftEulerLogBound_le_twice_finrank
    (E : Type) [Field E] [NumberField E] {k : ℕ} (hk : 2 ≤ k) :
    New.pairLiftEulerLogBound E k ≤ 2 * (Module.finrank ℚ E : ℝ) := by
  have h_power : (2 : ℝ) ^ (2 - (k : ℝ)) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by norm_num) (sub_nonpos.2 (by exact_mod_cast hk))
  unfold New.pairLiftEulerLogBound
  exact mul_le_of_le_one_right (by positivity) h_power

/-- Increasing the derivative order increases its logarithmic cost when the level
is at least the period scale. -/
private theorem _root_.CyclotomicTower.Parameters.jetLogSize_mono
    (P : Parameters) (s M : ℕ) (h_period : 1 ≤ (M : ℝ) / P.bigOmega s) :
    Monotone (P.jetLogSize s M) := by
  intro d₁ d₂ h_degree
  simpa only [Parameters.jetLogSize, jetRowSize, Nat.add_zero, Nat.cast_zero, mul_zero, add_zero] using
    (jetRowSize_le_add h_period (e := 0) (by simpa only [Nat.add_zero] using h_degree))

/-- Given the denominator log bound and a lower bound on each jet degree, the
two Euler terms add at most eight times the number of infinite places. -/
private theorem testFormReciprocal_logBudget_le_of_jetDegree
    (P : Parameters) {s M p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h_period : 1 ≤ (M : ℝ) / P.bigOmega s) {base degree : P.Φ s → ℕ}
    (h_degree : ∀ τ, base τ ≤ degree τ) {denominator upper : ℝ}
    (h_denom : denominator ≤ upper) :
    denominator + New.pairLiftEulerLogBound (P.E s) q + New.pairLiftEulerLogBound (P.E s) p -
      (∑ τ : P.Φ s, P.jetLogSize s M (degree τ)) ≤
      upper + 8 * Core.numInfPlaces (P.E s) -
        (∑ τ : P.Φ s, P.jetLogSize s M (base τ)) := by
  have h_jet : (∑ τ : P.Φ s, P.jetLogSize s M (base τ)) ≤
      ∑ τ : P.Φ s, P.jetLogSize s M (degree τ) :=
    Finset.sum_le_sum fun τ _ ↦ CyclotomicTower.Parameters.jetLogSize_mono P s M h_period (h_degree τ)
  have h_euler {k : ℕ} (hk : 2 ≤ k) :
      New.pairLiftEulerLogBound (P.E s) k ≤ 4 * Core.numInfPlaces (P.E s) := by
    calc
      _ ≤ 2 * (Module.finrank ℚ (P.E s) : ℝ) := New.pairLiftEulerLogBound_le_twice_finrank (P.E s) hk
      _ = _ := by norm_num [NumberFields.finrank_eq_two_mul_card_infinitePlace, ← mul_assoc]
  linarith [h_euler hq, h_euler hp]

end ThetaLift

namespace ClassField.CriticalPair

open Finset NumberField Real LevelPlaces UnitaryGroups

/-- The untwisted reciprocal is nonzero. Its conjugate norm bound combines
the denominator and test coefficient bounds with the Euler allowance and the
jet cost for any pointwise lower bound on the jet degrees. -/
theorem untwistedTestFormReciprocalAtLevel_spec_of_logBounds
    {P : Parameters} {s : ℕ} {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]
    {allowed : Set (FinPlace (P.E s))} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    {p q : CriticalPair (P.E s) allowed pointUpper weightUpper}
    (hp : p.HasLiftRank n) (hq : q.HasEmptyRow n) (chosen : I → FinPlace (P.E s))
    (h_apart : ∀ ϑ : TameChar (P.E s) levelModulus,
      IsConjApart (Sum.elim chosen (Subtype.val : ↥ϑ.Q → FinPlace (P.E s))))
    (h_chosen : Set.range chosen = allowed) (generator : RingOfIntegers P.K)
    {M order : ℕ} [NeZero M] [NeZero order]
    (h_generator : generator * star generator = (M : RingOfIntegers P.K))
    {c : ℂ} {denominatorLog coefficientLog : ℝ} (h_ne : c ≠ 0)
    (h_coefficient : ∀ σ : ℂ ≃+* ℂ, ‖σ c‖ ≤ exp coefficientLog)
    (h_period : 1 ≤ (M : ℝ) / P.bigOmega s) {base : P.Φ s → ℕ}
    (h_degree : ∀ τ, base τ ≤ p.negWeight τ - p.z)
    (h_denominator : log order + 8 * Core.numInfPlaces (P.E s) * q.z * log M ≤ denominatorLog) :
    let u : TameChar (P.E s) levelModulus := .one
    let places := LevelPlaces.ofFamilyAndFinset chosen u.Q (h_apart u)
    let h_twist : (u.Q : Set (FinPlace (P.E s))) ⊆ Set.range places.twistPlace := by simp [u]
    let unram (a : CriticalPair (P.E s) allowed pointUpper weightUpper) :=
      a.mul_tamePart_eq_one_of_subset u places h_chosen.symm.subset h_twist
    let R := ThetaLift.testFormReciprocal 1
      (q.integralAlgebraicPartAtLevel hq.hasLiftRank u places (unram q)
        generator M (Core.numInfPlaces (P.E s)) order) c
      (p.normalizedPairLiftAtLevel hp u places (unram p) generator)
    R ≠ 0 ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ R‖ ≤
      exp (denominatorLog + 8 * Core.numInfPlaces (P.E s) + 2 * coefficientLog -
        ∑ τ : P.Φ s, P.jetLogSize s M (base τ)) := by
  intro u places h_twist unram R
  have h_norm := ThetaLift.testFormReciprocal_logBudget_le_of_jetDegree P hp.2 hq.hasLiftRank.2
    h_period h_degree h_denominator
  have h_gen : generator ≠ 0 := by
    intro h
    rw [h, zero_mul] at h_generator
    exact (Nat.cast_ne_zero.mpr (NeZero.ne M)) h_generator.symm
  refine ⟨untwistedTestFormReciprocalAtLevel_ne_zero hp hq.hasLiftRank chosen h_apart
    h_chosen (generator : ℂ) (by simp [h_gen]) M (Core.numInfPlaces (P.E s)) order h_ne,
    fun σ ↦ ?_⟩
  refine (norm_map_untwistedTestFormReciprocalAtLevel_le (levelModulus := levelModulus)
    hp hq places ⟨nofun⟩ h_chosen.symm.subset generator h_generator σ h_coefficient).trans ?_
  rw [← exp_nat_mul, ← exp_add, Nat.cast_ofNat]
  exact exp_le_exp.2 (by simpa only [sub_add_eq_add_sub] using add_le_add h_norm le_rfl)

end ClassField.CriticalPair
