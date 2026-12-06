module

public import AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeGains
public import AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.DiagramComparison
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.SmallNonsplitPrimes
public import Representations.SchurModule.YoungDiagram.General.TruncatedDiagramCounts

/-! # A lower bound for the divisibility bound by the gain -/

open DiscreteSeries Finset MatrixAlgebra NumberFields SchurModule

@[expose] public section


open Exchange

namespace ThetaFunction

/-- The diagram bounds for a stage of the lift tower follow from the first weight
and the column counts at the initial and subsequent ranks. -/
lemma diagramWeightBounds_columnCountsAt
    {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    (k t halfGap a j : ℕ) (A : Finset Φ) (W firstWeight : Φ → ℕ) (x x₁ : ℝ)
    (hk : 1 < k) (h_gap : k + t + 1 ≤ halfGap)
    (h_range : ∀ τ, a / x₁ ≤ (W τ : ℝ) ∧ (W τ : ℝ) ≤ a)
    (h_first : ∀ τ, firstWeight τ = W τ + 3 * halfGap)
    (h_weight : ∀ τ, (firstWeight τ : ℝ) ≤ W τ + x ^ 42)
    (h_columns : x ^ 42 + columnStageRank k t (j + 1) * (2 * halfGap : ℕ) ≤ x ^ 60)
    (h_boxes : k * x ^ 42 + (columnStageRank k t (j + 1) : ℝ) ^ 2 * (2 * halfGap : ℕ) ≤ x ^ 60) :
    DiagramWeightBounds (columnCountsAt k t (2 * halfGap) firstWeight (firstRowExcessAt A a)) W A
      (columnStageRank k t (j + 1)) k a x₁ (x ^ 60) := by
  have h_rank : 1 < columnStageRank k t (j + 1) :=
    hk.trans_le (le_columnStageRank k t (j + 1))
  exact ⟨fun τ ↦ by simp [heightOneColumns, columnCountsAt, columnCountAt_one, firstRowExcessAt, h_rank],
    h_range, fun τ ↦
      (lowColumnsAt_le k t (2 * halfGap) a A firstWeight (columnStageRank k t (j + 1)) τ).trans (by
        grw [h_weight τ, add_assoc, h_columns]),
    fun τ ↦ ⟨mul_weight_le_lowBoxesAt k t (2 * halfGap) a A firstWeight hk h_gap j τ (h_first τ),
      lowBoxesAt_le k t (2 * halfGap) a A firstWeight (columnStageRank k t (j + 1))
        τ (W τ) x (h_weight τ) h_boxes⟩⟩

/-- For a single lift, the divisibility bound is the gain per stage less the collision
and diagram comparison losses, with the credit for erased long rows restored. -/
private lemma le_divisibilityBound_sub_liftDiagramLoss
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Group Φ]
    (d p N k a m : ℕ) [Fact d.Prime] [Fact p.Prime]
    (columns : Φ → ℕ → ℕ) (W : Φ → ℕ) (partner : ℕ → Φ) (A S : Finset Φ)
    (x₁ ε : ℝ) (hm : (m : ℝ) ≠ 0) (hp : IsSmallNonsplit d x₁ p)
    (hε : 0 ≤ ε) (h_diagram : DiagramWeightBounds columns W A N k a x₁ ε) :
    gainAtPrime d p m k a A partner W / m - collisionSum d p a A S partner +
        piPrimeValuation d p * #(A ∩ S) * (a / x₁) -
        diagramComparisonLoss d p N columns (fun e ↦ Equiv.mulLeft (partner e)) S x₁ ε ≤
      diagramDivisibilityAt d p (fun e τ ↦ partner e * τ) columns N S := by
  let pr (e : ℕ) : Equiv.Perm Φ := Equiv.mulLeft (partner e)
  have h := le_divisibilityBound_for_diagrams d p N k a columns W pr A S x₁ ε hp.1 hp.2 hε h_diagram
  have h_weight (y : ℝ) (τ : Φ) :
      weightPrimeSum d p pr W y τ = localPrimeSum d p partner W y τ := rfl
  have h_collision : rowCollisionSum d p a pr A S = collisionSum d p a A S partner := by
    classical
    unfold rowCollisionSum collisionSum
    refine sum_congr rfl fun τ _ ↦ tsum_congr fun e ↦ ?_
    have h_iff : (e ∈ positivePartnerExponents d p ∧ τ ∈ A \ S ∧ pr e τ ∈ A \ S) ↔
        IsCollision d p A S partner τ e := Iff.rfl
    exact ite_congr (propext h_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  simp only [h_weight, h_collision] at h
  rw [gainAtPrime, mul_div_cancel_left₀ _ hm, localPrimeSumTotal]
  exact h

/-- Sum the stagewise diagram comparisons for a single erasure set. The erased
a-places contribute a credit in each stage, and the stagewise gains sum to the full gain. -/
lemma sum_neg_diagramDivisibilityAt_le_comparison
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Group Φ]
    (d p m k a : ℕ) [Fact d.Prime] [Fact p.Prime]
    (rank : ℕ → ℕ) (columns : Φ → ℕ → ℕ) (W : Φ → ℕ) (partner : ℕ → Φ) (A S : Finset Φ)
    (x₁ ε : ℝ) (hm : (m : ℝ) ≠ 0) (hp : IsSmallNonsplit d x₁ p)
    (hε : 0 ≤ ε) (h_diagram : ∀ j < m, DiagramWeightBounds columns W A (rank j) k a x₁ ε) :
    (∑ j ∈ range m, -diagramDivisibilityAt d p (fun e τ ↦ partner e * τ) columns (rank j) S) ≤
      m * (collisionSum d p a A S partner - piPrimeValuation d p * #(A ∩ S) * (a / x₁)) +
        diagramComparisonLossSum d p m rank columns (fun e ↦ Equiv.mulLeft (partner e)) S x₁ ε -
        gainAtPrime d p m k a A partner W := by
  calc
    _ ≤ ∑ j ∈ range m, (collisionSum d p a A S partner -
        piPrimeValuation d p * #(A ∩ S) * (a / x₁) - gainAtPrime d p m k a A partner W / m +
        diagramComparisonLoss d p (rank j) columns (fun e ↦ Equiv.mulLeft (partner e)) S x₁ ε) := by
      refine sum_le_sum fun j hj ↦ ?_
      have h := le_divisibilityBound_sub_liftDiagramLoss d p (rank j) k a m
        columns W partner A S x₁ ε hm hp hε (h_diagram j (mem_range.1 hj))
      linarith only [h]
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, diagramComparisonLossSum]
      rw [mul_sub, mul_div_cancel₀ _ hm]
      ring

end ThetaFunction
