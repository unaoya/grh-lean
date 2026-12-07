module

public import AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeNotation

/-!
# A bound for the prime coefficient of a diagram

## Relation to the literature

Source: new.
-/

public section

namespace ThetaFunction

/-- A bound for twice the weight gives a bound for the prime coefficient times the weight. -/
lemma gammaPrime_mul_le_div_of_two_mul_le
    {d p : ℕ} [Fact d.Prime] [Fact p.Prime] {w B : ℝ}
    (hw : 0 ≤ w) (hB : 2 * w ≤ B) :
    gammaPrime d p * w ≤ B / p := by
  have hp_two : (2 : ℝ) ≤ p := mod_cast (Fact.out : p.Prime).two_le
  have hp_one : (1 : ℝ) < p := one_lt_two.trans_le hp_two
  have h_inv : (1 / (p - 1) : ℝ) ≤ 2 / p :=
    (div_le_div_iff₀ (sub_pos.2 hp_one) (zero_lt_one.trans hp_one)).2 (by linarith)
  calc
    gammaPrime d p * w ≤ 2 / p * w :=
      mul_le_mul_of_nonneg_right ((gammaPrime_le_one_div d p).trans h_inv) hw
    _ = (2 * w) / p := div_mul_eq_mul_div _ _ _
    _ ≤ B / p := div_le_div_of_nonneg_right hB p.cast_nonneg

end ThetaFunction

end
