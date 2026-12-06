module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import KeyTheorems.GoodTwists.Denominators.ProjectionValuationBounds
public import KeyTheorems.GoodTwists.LiftRepresentations.SelmerHypotheses
public import KeyTheorems.GoodTwists.RegularFamily.SelmerHypothesesData
public import Representations.DiscreteSeries.YoungDiagram.General.ColumnBasis

/-!
# Projection costs for a lift setting

The source residue group, the target rank used to control the stabilizer,
and the projection valuation are bounded by the rank and string length of the lift setting.
-/

@[expose] public section



namespace GoodTwists.Selmer

open AutomorphicForm ClassField Fintype NumberFields Polynomial ThetaLift UnitaryGroups
open scoped ENNReal

variable {E : Type} [Field E] [CMType E] [EmbeddedNumberField E]
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]
  {levelPrime : Fin 2 → ℕ} {chosenPlaces : Set (FinPlace E)}
  {tamePart ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
  {liftCount maxRank maxString : ℕ} {O : DescentPair E r n}
  {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]} {L : LevelPlaces E}

/-- The chosen residue group embeds at any ambient rank at least the source rank bound. -/
lemma IsLiftSetting.chosenGL_dvd_residueLinearGroupOrder
    (h : IsLiftSetting levelPrime chosenPlaces tamePart liftCount maxRank maxString O c L ψ)
    {ambientRank : ℕ} (h_ambient : maxRank ≤ ambientRank) :
    Nat.card (O.ChosenGL r) ∣ residueLinearGroupOrder L.chosenPlace ambientRank := by
  rw [h.toLevelPlaces_eq]
  exact card_GL_dvd_residueLinearGroupOrder L.chosenPlace (h.rank_le.1.trans h_ambient)

/-- If the source rank bound is one less than the sum of the initial rank and
the lift count, the target fits within the final column rank of a nonempty chain. -/
lemma IsLiftSetting.card_target_le_finalColumnRank [Weil.WeilData E] [DecidableEq n]
    (h : IsLiftSetting levelPrime chosenPlaces tamePart liftCount maxRank maxString O c L ψ)
    {initialRank : ℕ} (h_rank : maxRank + 1 = initialRank + liftCount)
    (h_count : 1 ≤ liftCount) :
    card n ≤ DiscreteSeries.columnStageRank initialRank maxString liftCount := by
  apply h.card_target_le_add_rank_bounds.trans
  have h_string : maxString ≤ liftCount * maxString := by
    simpa only [one_mul] using Nat.mul_le_mul_right maxString h_count
  rw [DiscreteSeries.columnStageRank, Nat.mul_add, Nat.mul_one]
  omega

/-- The odd source rank and the string length bound give the projection and stabilizer budget. -/
lemma IsLiftSetting.liftValuationBound_add_stabilizer_le
    (h : IsLiftSetting levelPrime chosenPlaces tamePart liftCount maxRank maxString O c L ψ)
    {sel ram : NNReal} (localDefect : NNReal) (error stabilizerValuation : ℕ) :
    liftValuationBound (card r) O.rankDiff ram sel localDefect error + stabilizerValuation ≤
      card r * projectionDenominatorValuationBudget maxString sel ram localDefect error
        stabilizerValuation :=
  GoodTwists.Selmer.liftValuationBound_add_stabilizer_le h.odd.1.pos h.rank_le.2 le_rfl le_rfl
    localDefect error stabilizerValuation

/-- A single lift setting supplies all three costs of the projection: the source group
order, the target stabilizers, and the valuation budget. -/
lemma IsLiftSetting.projectionCosts [Weil.WeilData E] [DecidableEq n]
    (h : IsLiftSetting levelPrime chosenPlaces tamePart liftCount maxRank maxString O c L ψ)
    {initialRank ambientRank order : ℕ}
    (h_rank : maxRank + 1 = initialRank + liftCount) (h_count : 1 ≤ liftCount)
    (h_source : maxRank ≤ ambientRank)
    (h_order : order = residueLinearGroupOrder L.chosenPlace ambientRank)
    (h_stabilizer : card n ≤ 2 * DiscreteSeries.columnStageRank initialRank maxString liftCount →
      ∀ K ≤ stdLevel E n, ∀ g : Gf E n, Nat.card (classAut stdRatPoints K g) ∣ order)
    {sel ram : NNReal} (localDefect : NNReal) (error stabilizerValuation : ℕ) :
    Nat.card (O.ChosenGL r) ∣ order ∧
      (∀ K ≤ stdLevel E n, ∀ g : Gf E n, Nat.card (classAut stdRatPoints K g) ∣ order) ∧
      liftValuationBound (card r) O.rankDiff ram sel localDefect error + stabilizerValuation ≤
        card r * projectionDenominatorValuationBudget maxString sel ram localDefect error
          stabilizerValuation := by
  refine ⟨?_, h_stabilizer ((h.card_target_le_finalColumnRank h_rank h_count).trans
    (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)),
    h.liftValuationBound_add_stabilizer_le localDefect error stabilizerValuation⟩
  rw [h_order]
  exact h.chosenGL_dvd_residueLinearGroupOrder h_source

end GoodTwists.Selmer
