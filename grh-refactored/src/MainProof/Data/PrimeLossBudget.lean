module

public import MainProof.Data.PrimeSumsDivisibility
import MainProof.Data.PrimeSumsLevelLoss
import MainProof.Data.PrimeDiagramLossBounds
import MainProof.Data.PrimeMarkedLossBounds

/-! # Prime loss budget

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm CyclotomicTower NumberFields ThetaFunction

public section

open Selmer

namespace AdmissibleData

open Finset Real

variable {P : Parameters} (D : AdmissibleData P)

/-- The total prime loss fits the error unit used in rounding and in the product formula. -/
lemma sum_allowedLoss_mul_log_le_errorUnit (U : Finset ℕ) :
    ∑ p ∈ U, D.allowedLoss p * log p ≤ D.errorUnit := by
  classical
  let marked (p : ℕ) (hp : p ∈ D.smallNonsplitPrimes) : ℝ :=
    letI : Fact p.Prime := ⟨ThetaFunction.prime_of_mem_smallNonsplitPrimes hp⟩
    D.uniformFullMarkLoss p
  have h_diagram (p : ℕ) (hp : p ∈ D.smallNonsplitPrimes) : D.liftDiagramComparisonLoss p ≤ 5 * D.f * D.a / p := by
    let : Fact p.Prime := ⟨ThetaFunction.prime_of_mem_smallNonsplitPrimes hp⟩
    exact D.liftDiagramComparisonLoss_le_at_smallNonsplit (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hp)
  have h_level : D.N ∉ D.smallNonsplitPrimes := by
    simp [Parameters.chiK_eq_one_of_modEq_one (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq)]
  have ha : (0 : ℝ) ≤ D.a := Nat.cast_nonneg _
  have hf_nonneg : (0 : ℝ) ≤ D.f := Nat.cast_nonneg _
  have h_level_log : 0 ≤ log D.N := log_nonneg (Nat.one_le_cast.2 D.N_prime.one_le)
  have h_budget_nonneg : 0 ≤ (2 * D.m * D.f * D.b * log D.N : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      hf_nonneg) (HasLogBound.pos D).le) h_level_log
  have h_sum := ThetaLift.sum_primeLossByKind_mul_log_le U D.smallNonsplitPrimes P.d D.m D.N
    D.IsExceptional D.o₀ D.aPlaces (fun p e ↦ D.placeOfInt (-p ^ e))
    D.x₁ D.a (5 * D.f * D.a) (17 * D.f * D.a) (2 * D.m * D.f * D.b * log D.N)
    D.levelPrimeLoss D.liftDiagramComparisonLoss marked ((by decide : 2 < 10000).trans_le D.ten_thousand_le_m)
    D.le_of_hasLogBound ha
    (mul_nonneg (mul_nonneg (by norm_num) hf_nonneg) ha)
    (mul_nonneg (mul_nonneg (by norm_num) hf_nonneg) ha) h_budget_nonneg h_level
    (fun p hp ↦
      let : Fact p.Prime := ⟨ThetaFunction.prime_of_mem_smallNonsplitPrimes hp⟩
      ⟨Fact.out, (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hp).1.le⟩)
    (fun hc ↦
      let h := ThetaFunction.IsCollision.ne_and_odd_and_dvd_of_classOne P D.towerExp hc
      ⟨h.1, h.2.2⟩)
    (fun _ h ↦ h) h_diagram
    (fun p hp he ↦
      let : Fact p.Prime := ⟨ThetaFunction.prime_of_mem_smallNonsplitPrimes hp⟩
      D.uniformFullMarkLoss_le_at_exceptional (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hp) he)
    D.levelPrimeLoss_mul_log_le
  have hf : Fintype.card D.Φ = D.f := rfl
  have h_coeff : (4 * (2 * D.f * D.a + 5 * D.f * D.a) + (2 * D.f * D.a + 5 * D.f * D.a) +
      (5 * D.f * D.a + 17 * D.f * D.a) : ℝ) = 57 * D.f * D.a := by ring
  dsimp only at h_sum
  rw [hf, h_coeff] at h_sum
  exact h_sum.trans (by rw [Real.log_exp]; exact D.le_of_hasLogBound)

end AdmissibleData

end
