module

public import AutomorphicTheory.AutomorphicForm.General.CompactSubgroupCosets
public import AutomorphicTheory.AutomorphicForm.General.IntegralAsCosetSum
public import AutomorphicTheory.ThetaLift.Weil.CutAdmissibility
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels

/-!
# Admissibility of cuts in finite adelic level classes

Multiplicities dividing powers of a modulus norm give integral reciprocal
weights away from that modulus. At the empty modulus, integral classes are
bounded in number by a principal congruence index.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm NumberFields UnitaryGroups

@[expose] public section


open Exchange

namespace ThetaLift.Seesaw

open Finset Ideal NumberField

variable {E : Type} [Field E] [CMType E] {I : ℕ → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Evaluate an iterated weighted cut on level classes as an admissible
combination of evaluations at tuples integral away from the modulus.
For an empty modulus, the bound at each stage counts matrices modulo `β`
of rank at most `r`. -/
theorem isAdmissibleCombination_weightedLevelCuts {m : ℕ}
    (J : ∀ i, Subgroup (Gf E (I i))) (Q : Finset (FinPlace E))
    (β : 𝓞 E) (hβ : β ≠ 0) (r : ℕ)
    (hRank : ∀ i < m, Fintype.card (I i) ≤ r)
    (hLevel : ∀ i < m, Q = ∅ → principalLevel (I i) β ≤ J i)
    (points : ∀ i, i < m → Finset (Gf E (I i) ⧸ J i))
    (μ : ∀ i, i < m → (Gf E (I i) ⧸ J i) → ℕ)
    (hIntegral : ∀ i hi (x : Gf E (I i)), ↑x ∈ points i hi →
      x ∈ localLevel (I i) {w : FinPlace E | ↑(∏ v ∈ Q, v.q) ∉ w.asIdeal})
    (hDivides : ∀ i hi (x : Gf E (I i)), ↑x ∈ points i hi →
      μ i hi x ∣ (∏ v ∈ Q, v.q) ^ AutomorphicForm.Seesaw.divisorPowerExponent (μ i hi x))
    (k : ℕ) (hk : k ≤ m) (evaluate : (∀ i, Gf E (I i) ⧸ J i) → M) :
    IsAdmissibleCombination
      (fun y : ∀ i, localLevel (I i) {w : FinPlace E | ↑(∏ v ∈ Q, v.q) ∉ w.asIdeal} ↦
        evaluate fun i ↦ ((y i).val : Gf E (I i) ⧸ J i))
      Set.univ (∏ v ∈ Q, v.q) 1 (Q = ∅) (((absNorm (span {β}) ^ r ^ 2 : ℕ) : ℝ) ^ k)
      (weightedCutSum (fun i ↦ ↑(1 : Gf E (I i))) points μ k hk evaluate) := by
  let q := ∏ v ∈ Q, v.q
  let A (i : ℕ) := localLevel (I i) {w : FinPlace E | ↑q ∉ w.asIdeal}
  let embed (i : ℕ) (a : A i) : Gf E (I i) ⧸ J i := ↑a.val
  let B := absNorm (span {β}) ^ r ^ 2
  have h_fin : Finite (𝓞 E ⧸ span {β}) := finiteQuotientOfFreeOfNeBot _ (by simp [hβ])
  have h_base : 1 ≤ absNorm (span {β}) :=
    Nat.one_le_iff_ne_zero.mpr ((absNorm_ne_zero_iff _).2 h_fin)
  have hLift (i) (hi : i < m) (c) (hc : c ∈ points i hi) : ∃ a, embed i a = c := by
    induction c using QuotientGroup.induction_on with | H x =>
    exact ⟨⟨x, hIntegral i hi x hc⟩, rfl⟩
  have hInt (i) (hi : i < m) (c) (hc : c ∈ points i hi) :
      (1 : ℂ) * (μ i hi c : ℂ)⁻¹ ∈ integralAway q := by
    induction c using QuotientGroup.induction_on with | H x =>
    simpa [div_eq_mul_inv] using div_mem_integralAway ((hDivides i hi x hc).mul_left 1)
  have hSize (i) (hi : i < m) (hQ : Q = ∅) (σ : ℂ ≃+* ℂ) :
      ∑ c ∈ points i hi, ‖σ (μ i hi c : ℂ)⁻¹‖ ≤ B := by
    have hOut (c : points i hi) : c.val.out ∈ stdLevel E (I i) := by
      have hc : (↑c.val.out : Gf E (I i) ⧸ J i) ∈ points i hi := by simp
      simpa [hQ, mem_stdLevel_iff, localLevel, Ideal.one_notMem] using hIntegral i hi c.val.out hc
    have : Fact (β ≠ 0) := ⟨hβ⟩
    have hCard : (points i hi).card ≤ B := calc
      _ ≤ (principalLevel (I i) β).relIndex (stdLevel E (I i)) :=
        QuotientGroup.card_finset_le_relIndex_of_out_mem (hLevel i hi hQ)
          (relIndex_ne_zero_of_isLevel _) _ hOut
      _ ≤ absNorm (span {β}) ^ Fintype.card (I i) ^ 2 := relIndex_principalLevel_le hβ
      _ ≤ B := Nat.pow_le_pow_right h_base (Nat.pow_le_pow_left (hRank i hi) 2)
    grw [sum_le_card_nsmul _ _ (1 : ℝ) (by simp [Nat.cast_inv_le_one]), nsmul_one, hCard]
  exact isAdmissibleCombination_weightedCutSum embed (Nat.cast_nonneg B)
    (fun _ ↦ 1) points μ hLift hInt hSize k hk evaluate

end ThetaLift.Seesaw

end
