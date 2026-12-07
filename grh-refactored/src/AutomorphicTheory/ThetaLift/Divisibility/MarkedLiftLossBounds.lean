module

public import AutomorphicTheory.ThetaLift.Divisibility.PrimeLossTotals

/-!
# Invariance and bounds for marked lift losses

## Relation to the literature

Source: undetermined.
-/

public section

open NumberFields PadicHodge ThetaLift

open Finset in
/-- Marked lift losses agree when the marks have the same cardinality, their
inducing sets coincide, and the summed scaled a-place counts agree. -/
lemma AdmissibleData.markedLiftLoss_eq_of_card_and_scalingSum_eq {E : Type} [Field E] [NumberField E]
    [DecidableEq (NumberField.InfinitePlace E)]
    {marks marks' : Finset (FinPlace E)}
    {inducing inducing' : Finset (NumberField.InfinitePlace E)}
    {scaledCount scaledCount' : FinPlace E → ℕ}
    (h_card : marks.card = marks'.card) (h_inducing : inducing = inducing')
    (h_count : ∑ w ∈ marks, scaledCount w = ∑ w ∈ marks', scaledCount' w)
    (aPlaces : Finset (NumberField.InfinitePlace E))
    (columns : NumberField.InfinitePlace E → ℕ → ℕ) (rankAt : ℕ → ℕ)
    (m f p : ℕ) (transfer restored : ℝ) (collision : ℕ) :
    markedLiftLoss marks inducing aPlaces columns rankAt m f p transfer restored scaledCount
        collision =
      markedLiftLoss marks' inducing' aPlaces columns rankAt m f p transfer restored scaledCount'
        collision := by
  have h_colength :
      marks.markedColengthLoss scaledCount m f p collision =
        marks'.markedColengthLoss scaledCount' m f p collision := by
    simp only [Finset.markedColengthLoss, sum_add_distrib, ← sum_div, ← mul_sum,
      sum_const, nsmul_eq_mul, ← Nat.cast_sum, h_card, h_count]
  have h_neighbor :
      markedNeighborLoss marks inducing aPlaces columns rankAt m (p.clog m) transfer restored =
        markedNeighborLoss marks' inducing' aPlaces columns rankAt m (p.clog m)
          transfer restored := by
    unfold markedNeighborLoss
    rw [h_card, h_inducing]
  exact congrArg₂ (fun neighbor colength ↦ max 0 neighbor + colength) h_neighbor h_colength

/-- A loss independent of the embedding equals its value at any specified embedding. -/
lemma AdmissibleData.uniformMarkedLiftLoss_eq (p : ℕ) [Fact p.Prime] {I : Type*}
    (marks : PadicPlace p → Finset I) (cost : PadicPlace p → Finset I → ℝ)
    (ι : PadicPlace p) (h_eq : ∀ i, cost i (marks i) = cost ι (marks ι)) :
    uniformMarkedLiftLoss p marks cost = cost ι (marks ι) := by
  unfold uniformMarkedLiftLoss
  rw [dite_eq_left (Nonempty.intro ι)]
  exact h_eq _

/-- A nonnegative upper bound for each marked loss bounds the loss at the
chosen embedding. -/
lemma AdmissibleData.uniformMarkedLiftLoss_le (p : ℕ) [Fact p.Prime] {I : Type*}
    (marks : PadicPlace p → Finset I) (cost : PadicPlace p → Finset I → ℝ)
    {bound : ℝ} (h_nonneg : 0 ≤ bound) (h_cost : ∀ i, cost i (marks i) ≤ bound) :
    uniformMarkedLiftLoss p marks cost ≤ bound := by
  unfold uniformMarkedLiftLoss
  split_ifs with h
  · exact h_cost (Classical.choice h)
  · exact h_nonneg
