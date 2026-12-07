module

public import KeyTheorems.ChainVolume.CarrierForms.FirstFactorKernelBounds

/-!
# The size bound for the first-factor series

Class counts, kernel estimates and the denominator bound give an exponential size bound.
-/

open AutomorphicForm Analysis NumberFields UnitaryGroups Exchange

@[expose] public section

open Real Fintype NeZero in
/-- Bound the squared first-factor size by adding the logarithmic bounds for the
class numbers, the kernel factors, the residue general linear group and the denominator. -/
lemma Exchange.firstFactorSize_sq_le_exp
    {E : Type} [Field E] [CMType E]
    (𝔪 : Modulus E) (φ : ℂ ≃+* ℂ) {m g M n e d : ℕ} {H : ℤ} {a b : ℝ}
    (hg : 0 < g) (hM : 0 < M) (hH : 0 < H)
    (h_denominator : H ≤ ((M : ℤ) ^ n) ^ 3)
    (h_carrier : Nat.card (StdClasses (stdLevel E (CarrierIndex m))) ≤ exp a)
    (h_source : Nat.card (StdClasses (stdLevel E (Fin m))) ≤ exp a)
    (h_residue : Nat.card 𝔪.ResidueRing ≤ (M ^ 2) ^ e) :
    ‖φ (g ^ 2)‖ ^ 2 *
        (Nat.card (StdClasses (stdLevel E (CarrierIndex m))) *
          (Nat.card (StdClasses (stdLevel E (Fin m))) *
            (exp b * exp b *
              (exp b * Fintype.card (GL (CarrierIndex m) 𝔪.ResidueRing) *
                √((H : ℝ) ^ 2 * (M ^ 9) ^ d))))) ^ 2 ≤
      exp (4 * log g + 2 * (2 * a + 3 * b + 2 * e * (3 * m) ^ 2 * log M +
        3 * n * log M + 9 * d * log M / 2)) := by
  have : NeZero g := ⟨hg.ne'⟩
  have : NeZero M := ⟨hM.ne'⟩
  have h_group : card (GL (CarrierIndex m) 𝔪.ResidueRing) ≤
      ((M ^ 2) ^ e) ^ Fintype.card (CarrierIndex m) ^ 2 := by
    rw [card_eq_nat_card]
    exact (card_GL_le _).trans (Nat.pow_le_pow_left h_residue _)
  grw [h_carrier, h_source, h_denominator, h_group, ← le_exp_of_log_le]
  all_goals simp [log_mul, ne, log_sqrt, pos, sqrt_eq_zero', ← pow_mul]
  ring_nf
  exact le_rfl
