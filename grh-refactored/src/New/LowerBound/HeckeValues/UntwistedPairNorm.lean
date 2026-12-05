module

public import New.LowerBound.RegularFamily.Statement
public import New.ThetaLift.PairLifts.AlgebraicPart
public import New.ThetaLift.PairLifts.AlgebraicPartIntegrality
public import New.ThetaLift.PairLifts.AlgebraicPartJetBounds
public import NumberTheory.ProductFormula.PrimePadicIso
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormReciprocal
public import AutomorphicTheory.ThetaLift.DescentPair.EmptyRowPair

/-!
# Norm multiplier of a normalized pair lift

An explicit multiplier with separate archimedean and p-adic bounds.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

noncomputable section

/-!
## Critical pairs with an empty row and the squared norm of the lift

* `ThetaLift.emptyRowPair_spec`: critical pairs with an empty row over a given character of weight
  zero.
* `ThetaLift.algebraicPartDivNormSq`: an explicit multiplier for the norm of the untwisted main lift.
* `ClassField.CriticalPair.IsMainPair.rowLength_mem_Icc`: the range of the jet degrees of a main
  pair.
-/

/-! ### Row lengths and ranks of main pairs -/

namespace ClassField.CriticalPair

open Fintype NumberField Real

variable {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
  {pointUpper : ℕ} {weightUpper : ℝ} {p : CriticalPair E allowed pointUpper weightUpper}
  {j m r : ℕ} {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
  {liftWeightAtJ : InfinitePlace E → ℕ}

/-- The row length is between the comparison weight and that weight plus `δ` when the lift
weight satisfies the two indicated bounds. -/
lemma IsMainPair.rowLength_mem_Icc (hp : p.IsMainPair j m r ω liftWeightAtJ)
    (τ : InfinitePlace E) {w : ℕ} {δ : ℝ} (h_lower : w + pointUpper ≤ liftWeightAtJ τ)
    (h_upper : (liftWeightAtJ τ : ℝ) ≤ w + δ) :
    ((p.negWeight τ - p.z : ℕ) : ℝ) ∈ Set.Icc (w : ℝ) (w + δ) := by
  have hz := hp.z_mem.2
  have h_row_lower := hp.le_negWeight τ
  have h_row_upper := hp.negWeight_le τ
  exact ⟨Nat.cast_le.2 (by omega), (Nat.cast_le.2 (by omega)).trans h_upper⟩

/-- A main pair has rank at least four. Its rank is at most `pointUpper` if twice the upper
bound on its point is at most `pointUpper`. -/
lemma IsMainPair.card_rankOneIndex_mem_Icc (hp : p.IsMainPair j m r ω liftWeightAtJ)
    (hr : 2 * r ≤ pointUpper) : card (RankOneIndex p.z) ∈ Set.Icc 4 pointUpper := by
  obtain ⟨h_card, h_two⟩ := hp.hasLiftRank
  have hz := hp.z_mem.2
  rw [h_card]
  exact ⟨by omega, (Nat.mul_le_mul_left 2 hz).trans hr⟩

/-- For two normalized lifts of the same rank and level, the empty row in the first lift
eliminates its log jet cost and gives the upper Euler-product bound for its log norm error. -/
lemma log_norm_map_norm_sq_normalizedPairLiftAtLevel_sub_le_of_hasEmptyRow
    {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {allowed : Set (FinPlace (P.E s))} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    (places : LevelPlaces (P.E s)) (h_no_twist : IsEmpty places.TwistIndex)
    (ϑ : ClassField.TameChar (P.E s) levelModulus) (generator : 𝓞 P.K) {M : ℕ} [NeZero M]
    (h_generator : generator * star generator = (M : 𝓞 P.K)) (σ : Gal(ℂ/P.K))
    {p q : CriticalPair (P.E s) allowed pointUpper weightUpper}
    (hp : p.HasLiftRank n) (hq : q.HasEmptyRow n)
    (h_p : ∀ w ∉ places.places, p.tamePart w * ϑ.tamePart w = 1)
    (h_q : ∀ w ∉ places.places, q.tamePart w * ϑ.tamePart w = 1) :
    log ‖σ (‖CriticalPair.normalizedPairLiftAtLevel hq.hasLiftRank ϑ places h_q generator‖ ^ 2)‖ -
        log ‖σ (‖CriticalPair.normalizedPairLiftAtLevel hp ϑ places h_p generator‖ ^ 2)‖ ≤
      pairLiftEulerLogBound (P.E s) q.z + pairLiftEulerLogBound (P.E s) p.z -
        ∑ τ : P.Φ s, P.jetLogSize s M (p.negWeight τ - p.z) := by
  let Yq := (ClassField.CriticalPair.lValueData hq.hasLiftRank ϑ places h_q).conj σ
  let Yp := (ClassField.CriticalPair.lValueData hp ϑ places h_p).conj σ
  have h_empty (τ : P.Φ s) : Yq.rowLength τ = 0 := by
    obtain ⟨τ, rfl⟩ := (Parameters.placePerm s σ).surjective τ
    have h_length : Yq.rowLength (Parameters.placePerm s σ τ) = q.negWeight τ - q.z := by
      simp [Yq, LValueData.conj]
    rw [h_length, hq.1, Nat.sub_self]
  have hq_error := (pairLiftLogError_spec Yq hq.hasLiftRank.2).2.2 h_empty
  have hp_error := (pairLiftLogError_spec Yp hp.2).2.1
  have h_empty_jet : ∑ τ : P.Φ s, P.jetLogSize s M (q.negWeight τ - q.z) = 0 := by
    simp [hq, Parameters.jetLogSize]
  rw [q.log_norm_map_norm_sq_normalizedPairLiftAtLevel_sub_eq places h_no_twist ϑ generator
    h_generator σ p hq.hasLiftRank hp h_q h_p, h_empty_jet]
  linarith [hq_error, hp_error]

/-- The ratio with the integral algebraic part of the empty-row lift cancels the
common norm factor. The remaining archimedean costs are the denominator,
the two Euler errors and the jet sizes of the other lift. -/
lemma norm_map_untwistedNormMultiplierAtLevel_le
    {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {allowed : Set (FinPlace (P.E s))} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    {p q : CriticalPair (P.E s) allowed pointUpper weightUpper}
    (hp : p.HasLiftRank n) (hq : q.HasEmptyRow n)
    (places : LevelPlaces (P.E s)) (h_no_twist : IsEmpty places.TwistIndex)
    (h_allowed : allowed ⊆ Set.range places.chosenPlace) (generator : 𝓞 P.K)
    {M order : ℕ} [NeZero M] [NeZero order]
    (h_generator : generator * star generator = (M : 𝓞 P.K))
    (weight : P.Φ s → ℕ) {bound : ℝ} (h_period : 1 ≤ (M : ℝ) / P.bigOmega s)
    (h_weight : ∀ τ, weight τ ≤ p.negWeight τ - p.z)
    (h_budget : log order + 8 * Core.numInfPlaces (P.E s) * q.z * log M ≤ bound)
    (σ : ℂ ≃+* ℂ) :
    let χ : TameChar (P.E s) levelModulus := TameChar.one
    let h_twist : (χ.Q : Set (FinPlace (P.E s))) ⊆ Set.range places.twistPlace := by simp [χ]
    let h_p := p.mul_tamePart_eq_one_of_subset χ places h_allowed h_twist
    let h_q := q.mul_tamePart_eq_one_of_subset χ places h_allowed h_twist
    ‖σ (algebraicPartDivNormSq (q.integralAlgebraicPartAtLevel hq.hasLiftRank χ places h_q
      generator M (Core.numInfPlaces (P.E s)) order)
      (p.normalizedPairLiftAtLevel hp χ places h_p generator))‖ ≤
      exp (bound + 8 * Core.numInfPlaces (P.E s) - ∑ τ : P.Φ s, P.jetLogSize s M (weight τ)) := by
  intro χ h_twist h_p h_q
  let normSqP : ℂ := ‖p.normalizedPairLiftAtLevel hp χ places h_p generator‖ ^ 2
  let normSqQ : ℂ := ‖q.normalizedPairLiftAtLevel hq.hasLiftRank χ places h_q generator‖ ^ 2
  let f := Core.numInfPlaces (P.E s)
  let A : ℕ := order * q.liftDenominator M f P.d ^ 2
  have h_χ : χ.normQ = 1 := by simp [χ, TameChar.normQ]
  have h_formula : algebraicPartDivNormSq
      (q.integralAlgebraicPartAtLevel hq.hasLiftRank χ places h_q generator M f order)
      (p.normalizedPairLiftAtLevel hp χ places h_p generator) = (A : ℂ) * normSqQ / normSqP := by
    simp [CriticalPair.integralAlgebraicPartAtLevel, CriticalPair.algPartAtLevel_eq_norm_sq_div,
      algebraicPartDivNormSq, A, normSqP, normSqQ, h_χ]
  rw [h_formula]
  by_cases h_zero : (A : ℂ) * normSqQ / normSqP = 0
  · simpa [h_zero] using (exp_nonneg _)
  have h_p_ne : normSqP ≠ 0 := fun h ↦ h_zero (by simp [h])
  have h_q_ne : normSqQ ≠ 0 := fun h ↦ h_zero (by simp [h])
  have h_A_ne : (A : ℂ) ≠ 0 := fun h ↦ h_zero (by simp [h])
  have h_A_nat : A ≠ 0 := by exact_mod_cast h_A_ne
  have h_bound (k : ℕ) (hk : 2 ≤ k) : pairLiftEulerLogBound (P.E s) k ≤ 4 * f := by
    have h_power : (2 : ℝ) ^ (2 - (k : ℝ)) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos (by norm_num) (sub_nonpos.2 (by exact_mod_cast hk))
    calc
      _ ≤ 2 * (Module.finrank ℚ (P.E s) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left h_power (by positivity)
      _ = _ := by norm_num [f, finrank_eq_two_mul_card_infinitePlace, ← mul_assoc]
  have h_size : ∑ τ : P.Φ s, P.jetLogSize s M (weight τ) ≤
      ∑ τ : P.Φ s, P.jetLogSize s M (p.negWeight τ - p.z) :=
    Finset.sum_le_sum fun τ _ ↦ by
      simpa [ThetaLift.jetRowSize, Parameters.jetLogSize] using
        ThetaLift.jetRowSize_le_add h_period (e := 0) (h_weight τ)
  let σ' := P.normPreservingAut σ
  refine (P.normPreservingAut_spec σ _).trans_le (le_exp_of_log_le ?_)
  have h_diff : log ‖σ' normSqQ‖ - log ‖σ' normSqP‖ ≤
      pairLiftEulerLogBound (P.E s) q.z + pairLiftEulerLogBound (P.E s) p.z -
        ∑ τ : P.Φ s, P.jetLogSize s M (p.negWeight τ - p.z) :=
    log_norm_map_norm_sq_normalizedPairLiftAtLevel_sub_le_of_hasEmptyRow
      places h_no_twist χ generator h_generator σ' hp hq h_p h_q
  have h_log : log ‖σ' ((A : ℂ) * normSqQ / normSqP)‖ =
      log A + log ‖σ' normSqQ‖ - log ‖σ' normSqP‖ := by
    simp [log_mul, log_div, h_A_nat, h_p_ne, h_q_ne]
  have h_denom : log A = log order + 8 * f * q.z * log M := by
    simpa only [A, Nat.cast_mul, Nat.cast_pow] using
      q.log_groupOrder_mul_liftDenominator_sq hq M f P.d order
  rw [h_log, h_denom]
  dsimp only [f] at h_bound ⊢
  linarith [h_bound q.z hq.hasLiftRank.2, h_bound p.z hp.2]

end ClassField.CriticalPair

/-! ## Standard data -/

namespace New.Data

variable {P : Parameters} {D : Data P}

open Fintype Real WeilData CriticalPair AutChar

/-- The empty-row pair of trivial twist data at the rank of a supplied main pair. -/
noncomputable def mainPairEmptyRow {j : ℕ} {p : D.CriticalPair} (hp : p.IsMainPair j) : D.CriticalPair :=
  have hr := hp.card_rankOneIndex_mem_Icc (Nat.mul_le_mul_right D.r (by decide : 2 ≤ 5))
  ThetaLift.emptyRowPair D.finite_isChosen D.le_of_hasLogBound (RankOneIndex p.z) hr.1 hr.2 1

/-- The comparison pair has the same rank as the main pair and has an empty row. -/
lemma mainPairEmptyRow_hasEmptyRow {j : ℕ} {p : D.CriticalPair} (hp : p.IsMainPair j) :
    (mainPairEmptyRow hp).HasEmptyRow (RankOneIndex p.z) := by
  have hr := hp.card_rankOneIndex_mem_Icc (Nat.mul_le_mul_right D.r (by decide : 2 ≤ 5))
  exact (ThetaLift.emptyRowPair_spec D.finite_isChosen D.le_of_hasLogBound _
    hr.1 hr.2 ⟨p.z, hp.hasLiftRank.1⟩ 1).2

end New.Data

end
