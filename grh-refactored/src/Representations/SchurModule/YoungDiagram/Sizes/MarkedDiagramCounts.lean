module

public import Representations.SchurModule.YoungDiagram.General.TruncatedDiagramCounts
public import NumberTheory.CyclotomicTower.NumberTheory.Places.InducedPlaces

/-!
# Bounds for the low columns inducing marked places

## Relation to the literature

Source: undetermined.
-/

open CyclotomicTower Finset MatrixAlgebra Nat NumberFields SchurModule

@[expose] public section


namespace SchurModule

variable (P : Parameters) {s p : ℕ} [Fact p.Prime] [PadicPlace p]
  (residueClass : P.Φ s →* (ZMod P.q₀)ˣ) (k t gap N m a : ℕ) (A B S : Finset (P.Φ s)) (W firstWeight : P.Φ s → ℕ) (x x₁ : ℝ)

local notation "columns" => columnCountsAt k t gap firstWeight (firstRowExcessAt A a)

variable (hm : 2 ≤ m) (hx₁ : 0 < x₁)
  (h_a : ∀ v, v ∈ A ↔ residueClass v = 1)
  (h_b : ∀ v ∈ B, residueClass v = -1)
  (h_mark : ∀ v ∈ S, ∃ u ∈ A, inducedPlace (p := p) v = inducedPlace (p := p) u)
  (h_weight : ∀ v, (W v : ℝ) = a / (if v ∈ B then x else x₁))
  (h_inert : chiK P.d p = -1)
  (h_odd : Odd (orderOf (residueClass (P.placeOfInt s (-(p : ℤ))))))
  (h_order : orderOf (residueClass (P.placeOfInt s (-(p : ℤ)))) ≤ p.clog m)
  (h_first : ∀ v ∈ S, (firstWeight v : ℝ) ≤ W v + x ^ 42)
  (h_budget : x ^ 42 + N * gap ≤ x ^ 60)
  (h_small : (p.clog m : ℝ) * ((a : ℝ) / x₁ + x ^ 60) ≤ (a : ℝ) / m / m)
  (h_large : x ^ 60 ≤ (a : ℝ) / p / m)

include hm hx₁ h_a h_b h_mark h_weight h_inert h_odd h_order h_first h_budget h_small h_large

/-- A place above a marked prime has the small weight. If the prime is at least the
number of lifts, its orbit stays in the a-places and contributes the long-row credit. -/
private lemma clog_mul_lowColumnCount_at_markedPlace_le (v : P.Φ s) (hv : v ∈ S) :
    (p.clog m : ℝ) * lowColumnCount columns N v ≤
      (a : ℝ) / p / m + (if v ∈ A then (a : ℝ) / x₁ else 0) := by
  obtain ⟨u, hu, h_same⟩ := h_mark v hv
  obtain ⟨i, hi⟩ := (inducedPlace_eq_or_star_iff h_inert v u).1 (.inl h_same)
  let c := residueClass (P.placeOfInt s (-p))
  have h_class : residueClass v = c ^ i := by
    rw [hi, map_mul, map_pow, (h_a u).1 hu, mul_one]
  have h_order_one : c ^ orderOf c = 1 := pow_orderOf_eq_one c
  have h_nb : v ∉ B := by
    intro h_mem
    have h_neg : c ^ i = -1 := h_class.symm.trans (h_b v h_mem)
    have h_bad : (1 : (ZMod P.q₀)ˣ) = -1 := by
      calc
        1 = (c ^ orderOf c) ^ i := by rw [h_order_one, one_pow]
        _ = (c ^ i) ^ orderOf c := pow_right_comm _ _ _
        _ = -1 := by
          rw [h_neg]
          exact h_odd.neg_one_pow (α := (ZMod P.q₀)ˣ)
    exact P.d_pow_ne_neg_one 0 (by simpa using congrArg Units.val h_bad)
  have h_low : (lowColumnCount columns N v : ℝ) ≤ W v + x ^ 60 :=
    (lowColumnsAt_le k t gap a A firstWeight N v).trans (by
      grw [h_first v hv, add_assoc, h_budget])
  rw [h_weight v, ite_eq_right h_nb] at h_low
  refine (mul_le_mul_of_nonneg_left h_low (Nat.cast_nonneg _)).trans ?_
  obtain hpm | hmp := le_total p m
  · have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have h_credit : 0 ≤ (if v ∈ A then (a : ℝ) / x₁ else 0) := by
      split_ifs
      · exact div_nonneg (Nat.cast_nonneg _) hx₁.le
      · exact le_rfl
    calc
      _ ≤ (a : ℝ) / m / m := h_small
      _ ≤ (a : ℝ) / p / m :=
        div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp (Nat.cast_le.2 hpm)) (Nat.cast_nonneg _)
      _ ≤ _ := le_add_of_nonneg_right h_credit
  · have h_one : p.clog m = 1 := clog_eq_one hm hmp
    have h_order_le : orderOf c ≤ 1 := h_order.trans_eq h_one
    have h_order_pos : 0 < orderOf c := h_odd.pos
    have h_order_eq : orderOf c = 1 := by omega
    have hc : c = 1 := by simpa only [h_order_eq, pow_one] using h_order_one
    have ha : v ∈ A := (h_a v).2 (by rw [h_class, hc, one_pow])
    rw [h_one, Nat.cast_one, one_mul, ite_eq_left ha]
    linarith

/-- Summing the place estimates adds the credits at the a-places and a uniform
allowance for each place inducing a marked prime. -/
lemma card_mul_transfer_add_sum_lowColumnCount_at_markedPlaces_le
    (markCount transfer : ℕ) (budget : ℝ)
    (h_total : (markCount : ℝ) * transfer + #S * ((a : ℝ) / p / m) ≤ budget) :
    (markCount : ℝ) * transfer + (p.clog m : ℝ) * ∑ v ∈ S, (lowColumnCount columns N v : ℝ) ≤
      budget + #(A ∩ S) * ((a : ℝ) / x₁) := by
  rw [mul_sum]
  have h_sum := sum_le_sum (s := S) (fun v hv ↦
    clog_mul_lowColumnCount_at_markedPlace_le P (p := p) residueClass k t gap N m a A B S W firstWeight x x₁
      hm hx₁ h_a h_b h_mark h_weight h_inert h_odd h_order h_first h_budget h_small h_large v hv)
  simp [sum_add_distrib, inter_comm, nsmul_eq_mul] at h_sum
  linarith

end SchurModule
