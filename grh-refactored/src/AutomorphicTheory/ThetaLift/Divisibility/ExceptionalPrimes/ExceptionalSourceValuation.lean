module

public import AutomorphicTheory.AutomorphicForm.General.GaugeBounds
import AutomorphicTheory.AutomorphicForm.General.GaugeLatticeSum
public import Representations.SchurModule.YoungDiagram.General.ColumnCounts
public import AutomorphicTheory.ThetaLift.Divisibility.GainComparison
public import AutomorphicTheory.ThetaLift.Divisibility.NeighborLiftValuation

/-! # Neighbor costs and sums of marked source lattices -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction UnitaryGroups Weil

@[expose] public section

open ThetaLift

open Exchange

open Module Finset Submodule Real

namespace ThetaLift

/-- The gain returned across all stages for the erased places carrying a long row. -/
def markedErasedGainRefund {Φ : Type*} [DecidableEq Φ]
    (inducing aPlaces : Finset Φ) (m : ℕ) (restoredPerPlace : ℝ) : ℝ :=
  m * ((aPlaces ∩ inducing).card * restoredPerPlace)

/-- Transfer and low-column costs for the marked chain, less the gain restored
at the erased a-places. The ranks are indexed by the steps of the chain. -/
noncomputable def markedNeighborLoss {E : Type} [Field E]
    [DecidableEq (NumberField.InfinitePlace E)]
    (Λ : Finset (FinPlace E)) (S A : Finset (NumberField.InfinitePlace E))
    (κ : NumberField.InfinitePlace E → ℕ → ℕ) (rankAt : ℕ → ℕ)
    (m orderBound : ℕ) (transfer restoredPerPlace : ℝ) : ℝ :=
  (∑ j ∈ range m, ((#Λ : ℝ) * transfer +
    orderBound * ∑ σ ∈ S, (lowColumnCount κ (rankAt j) σ : ℝ))) -
    markedErasedGainRefund S A m restoredPerPlace

/-- A bound for each stage by an allowance plus the restored gain gives
`markedNeighborLoss Λ S A κ rankAt m orderBound transfer restoredPerPlace ≤ m * allowance`. -/
lemma markedNeighborLoss_le_mul_of_step_le
    {E : Type} [Field E] [DecidableEq (NumberField.InfinitePlace E)]
    (Λ : Finset (FinPlace E)) (S A : Finset (NumberField.InfinitePlace E))
    (κ : NumberField.InfinitePlace E → ℕ → ℕ) (rankAt : ℕ → ℕ)
    (m orderBound : ℕ) (transfer restoredPerPlace allowance : ℝ)
    (h_step : ∀ j < m, (#Λ : ℝ) * transfer +
      orderBound * (∑ σ ∈ S, (lowColumnCount κ (rankAt j) σ : ℝ)) ≤
        allowance + #(A ∩ S) * restoredPerPlace) :
    markedNeighborLoss Λ S A κ rankAt m orderBound transfer restoredPerPlace ≤ m * allowance := by
  unfold markedNeighborLoss markedErasedGainRefund
  apply sub_le_iff_le_add.2
  calc
    _ ≤ ∑ _j ∈ range m, (allowance + #(A ∩ S) * restoredPerPlace) :=
      sum_le_sum fun j hj ↦ h_step j (mem_range.1 hj)
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul, mul_add]

end ThetaLift

namespace AutomorphicForm.GaugeLe

open scoped Pointwise in
/-- Combine the image lattice with a lattice scaled by a prime power. If the power
pays for the collision loss on the latter, only the positive part of the marked loss remains. -/
lemma rpow_of_mem_map_sup_smul_of_collision_le
    {E n V : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [AddCommGroup V] [Module ℂ V]
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (F : V →ₗ[ℂ] AlgForm (E := E) n κ e) {M : Submodule embValRing V}
    {T : Module.End embValRing V} {cut : ℕ} {loss marked collision gain : ℝ}
    (hM : ∀ v ∈ M, GaugeLe 1 ((p : ℝ) ^ (loss + marked - gain)) (F (T v)))
    (h_unmarked : ∀ v ∈ M, GaugeLe 1 ((p : ℝ) ^ (loss + collision - gain)) (F v))
    (h_paid : collision ≤ cut) {v : V} (hv : v ∈ M.map T ⊔ (p : embValRing) ^ cut • M) :
    GaugeLe 1 ((p : ℝ) ^ (loss + max 0 marked - gain)) (F v) := by
  refine (rpow_of_mem_sup F (a := loss + marked - gain) (b := loss - gain) ?_ ?_ hv).rpow_mono ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact hM u hu
  · rintro _ ⟨u, hu, rfl⟩
    have h_norm : ‖ιₚ ((p : ℂ) ^ cut)‖ = p ^ (-cut : ℝ) := by
      simp [norm_p_eq_inv, rpow_neg]
    have h_scaled := (h_unmarked u hu).smul ((p : ℂ) ^ cut)
    rw [h_norm, ← rpow_add (Nat.cast_pos.2 hp.1.pos), ← map_smul] at h_scaled
    exact h_scaled.rpow_mono (by linarith only [h_paid])
  exact max_le (by linarith only [le_max_right 0 marked]) (by linarith only [le_max_left 0 marked])

end AutomorphicForm.GaugeLe

namespace ThetaLift

/-- When the erased places remove every collision, the marked chain pays only the
diagram comparison and the net marked neighbor costs, less the gain. -/
lemma gaugeLe_of_marked_diagram_comparison
    {P : Parameters} {s p m k a : ℕ} [Fact p.Prime] [PadicPlace p]
    {n : Type} [Fintype n] [DecidableEq n]
    {columns : P.Φ s → ℕ → ℕ} {e : P.Φ s → ℤ}
    (Λ : Finset (FinPlace (P.E s))) (S A : Finset (P.Φ s))
    (rank : ℕ → ℕ) (orderBound transfer : ℕ) (W : P.Φ s → ℕ) (x₁ ε : ℝ)
    (hm : (m : ℝ) ≠ 0) (hp_small : IsSmallNonsplit P.d x₁ p) (hε : 0 ≤ ε)
    (h_ne : p ≠ P.d)
    (h_noCollision : collisionSum P.d p a A S (fun i ↦ P.placeOfInt s (-p ^ i)) = 0)
    (h_diagram : ∀ j < m, DiagramWeightBounds columns W A (rank j) k a x₁ ε)
    {v : AlgForm (E := P.E s) n columns e}
    (h_gauge : GaugeLe 1 ((p : ℝ) ^ ∑ j ∈ range m,
      ((#Λ : ℝ) * transfer +
        neighborLiftGaugeExponent (E := P.E s) P.d p S columns (P.partner s p) (rank j) orderBound)) v) :
    let partner (i : ℕ) := P.placeOfInt s (-p ^ i)
    GaugeLe 1 ((p : ℝ) ^
      (diagramComparisonLossSum P.d p m rank columns (fun i ↦ Equiv.mulLeft (partner i)) ∅ x₁ ε +
        markedNeighborLoss (E := P.E s) Λ S A columns rank m orderBound transfer (a / x₁) -
        gainAtPrime P.d p m k a A partner W)) v := by
  let partner (i : ℕ) := P.placeOfInt s (-p ^ i)
  have h_noCollision' : collisionSum P.d p a A S partner = 0 := h_noCollision
  have h_loss :
      diagramComparisonLossSum P.d p m rank columns (fun i ↦ Equiv.mulLeft (partner i)) S x₁ ε =
        diagramComparisonLossSum P.d p m rank columns (fun i ↦ Equiv.mulLeft (partner i)) ∅ x₁ ε := by
    simp [diagramComparisonLossSum, diagramComparisonLoss, h_ne]
  have h_div := sum_neg_diagramDivisibilityAt_le_comparison P.d p m k a rank columns W partner A S
    x₁ ε hm hp_small hε h_diagram
  simp only [h_noCollision', piPrimeValuation_of_ne h_ne, one_mul, zero_sub, h_loss] at h_div
  refine h_gauge.rpow_mono ?_
  have h_partner : P.partner s p = fun i τ ↦ partner i * τ := rfl
  unfold markedNeighborLoss markedErasedGainRefund neighborLiftGaugeExponent
  rw [h_partner]
  simp only [partner, sum_add_distrib, sum_sub_distrib, sum_neg_distrib, Nat.cast_sum] at h_div ⊢
  linarith only [h_div]

end ThetaLift

end
