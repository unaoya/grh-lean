module

public import AutomorphicTheory.ThetaFunction.NumberTheory.Marked.MarkedPlaces
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeLossBounds
public import AutomorphicTheory.ThetaLift.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation
import Foundations.Analysis.General.Analysis.HarmonicSums

/-!
# Loss bounds and totals by kind of prime

## Relation to the literature

Source: undetermined.
-/

open Analysis NumberFields ThetaFunction ThetaLift

@[expose] public section

open ThetaLift

open Exchange

noncomputable section

/-- Every `p ∈ smallNonsplitPrimes d cutoff` is prime. -/
lemma ThetaFunction.prime_of_mem_smallNonsplitPrimes {d p : ℕ} [Fact d.Prime] {cutoff : ℝ}
    (hp : p ∈ smallNonsplitPrimes d cutoff) : p.Prime :=
  (Finset.mem_filter.1 hp).2.1

namespace ThetaLift

open Finset in
/-- The loss at the marked places is the nonnegative part of the neighbor
loss plus the colength loss of the marked Hecke product. -/
def markedLiftLoss {E : Type} [Field E] [NumberField E]
    [DecidableEq (NumberField.InfinitePlace E)]
    (marks : Finset (FinPlace E)) (inducing aPlaces : Finset (NumberField.InfinitePlace E))
    (columns : NumberField.InfinitePlace E → ℕ → ℕ) (rankAt : ℕ → ℕ)
    (m f p : ℕ) (transfer restored : ℝ) (scaledCount : FinPlace E → ℕ) (collision : ℕ) : ℝ :=
  max 0 (markedNeighborLoss marks inducing aPlaces columns rankAt m (p.clog m) transfer restored) +
    marks.markedColengthLoss scaledCount m f p collision

open scoped Classical in
/-- The loss for the marks chosen at an embedding over `p`, or zero when
there is no such embedding. -/
def uniformMarkedLiftLoss (p : ℕ) [Fact p.Prime] {I : Type*}
    (marks : PadicPlace p → Finset I) (cost : PadicPlace p → Finset I → ℝ) : ℝ :=
  if h : Nonempty (PadicPlace p) then
    let ι := Classical.choice h
    cost ι (marks ι)
  else 0

/-- At an exceptional prime, add the diagram comparison loss to the loss of
the marks at the chosen embedding. -/
def exceptionalMarkedLiftLoss {Φ : Type} {I : Type*} [Fintype Φ] [DecidableEq Φ]
    (d p m : ℕ) [Fact d.Prime] [Fact p.Prime]
    (rankAt : ℕ → ℕ) (columns : Φ → ℕ → ℕ) (partners : ℕ → Equiv.Perm Φ) (x₁ ε : ℝ)
    (marks : PadicPlace p → Finset I) (cost : PadicPlace p → Finset I → ℝ) : ℝ :=
  diagramComparisonLossSum d p m rankAt columns partners ∅ x₁ ε +
    uniformMarkedLiftLoss p marks cost

open scoped Classical in
/-- Ordinary small nonsplit primes congruent to one or minus one modulo the number of lifts. -/
def ordinaryPrimesModLifts (smallNonsplit : Finset ℕ)
    (exceptional congruent : ℕ → Prop) : Finset ℕ :=
  smallNonsplit.filter fun p ↦ ¬exceptional p ∧ congruent p

open scoped Classical in
/-- Ordinary small nonsplit primes outside the two congruence classes for the number of lifts. -/
def ordinaryPrimesOffModLifts (smallNonsplit : Finset ℕ)
    (exceptional congruent : ℕ → Prop) : Finset ℕ :=
  smallNonsplit.filter fun p ↦ ¬exceptional p ∧ ¬congruent p

open scoped Classical in
/-- The small nonsplit exceptional primes, where the marked source module is used. -/
def exceptionalSmallPrimes (smallNonsplit : Finset ℕ) (exceptional : ℕ → Prop) : Finset ℕ :=
  smallNonsplit.filter exceptional

private lemma mem_ordinaryPrimesModLifts {smallNonsplit : Finset ℕ}
    {exceptional congruent : ℕ → Prop} {p : ℕ} :
    p ∈ ordinaryPrimesModLifts smallNonsplit exceptional congruent ↔
      p ∈ smallNonsplit ∧ ¬exceptional p ∧ congruent p := by
  classical
  exact Finset.mem_filter

private lemma mem_ordinaryPrimesOffModLifts {smallNonsplit : Finset ℕ}
    {exceptional congruent : ℕ → Prop} {p : ℕ} :
    p ∈ ordinaryPrimesOffModLifts smallNonsplit exceptional congruent ↔
      p ∈ smallNonsplit ∧ ¬exceptional p ∧ ¬congruent p := by
  classical
  exact Finset.mem_filter

private lemma mem_exceptionalSmallPrimes {smallNonsplit : Finset ℕ}
    {exceptional : ℕ → Prop} {p : ℕ} :
    p ∈ exceptionalSmallPrimes smallNonsplit exceptional ↔ p ∈ smallNonsplit ∧ exceptional p := by
  classical
  exact Finset.mem_filter

/-- At a small ordinary nonsplit prime, add the loss from the row collisions to the comparison
loss of the column diagrams at the successive ranks. -/
def ordinaryPrimeLoss {E : Type} [Field E] [NumberField E]
    [DecidableEq (NumberField.InfinitePlace E)] (d p m : ℕ) [Fact d.Prime]
    (rankAt : ℕ → ℕ) (κ : NumberField.InfinitePlace E → ℕ → ℕ)
    (pr : ℕ → Equiv.Perm (NumberField.InfinitePlace E))
    (cutoff ε collisionLoss : ℝ) : ℝ :=
  collisionLoss + diagramComparisonLossSum d p m rankAt κ pr ∅ cutoff ε

/-- The ordinary prime loss is nonnegative when the collision loss and diagram error are nonnegative. -/
lemma ordinaryPrimeLoss_nonneg {E : Type} [Field E] [NumberField E]
    [DecidableEq (NumberField.InfinitePlace E)] (d p m : ℕ) [Fact d.Prime] [Fact p.Prime]
    (rankAt : ℕ → ℕ) (κ : NumberField.InfinitePlace E → ℕ → ℕ)
    (pr : ℕ → Equiv.Perm (NumberField.InfinitePlace E))
    {cutoff ε collisionLoss : ℝ} (hε : 0 ≤ ε) (h_collision : 0 ≤ collisionLoss) :
    0 ≤ ordinaryPrimeLoss d p m rankAt κ pr cutoff ε collisionLoss :=
  add_nonneg h_collision (diagramComparisonLossSum_nonneg d p m rankAt κ pr ∅ hε)

open scoped Classical in
/-- Choose the exceptional or ordinary cost at a small nonsplit prime. Outside the
small primes only the level prime contributes. -/
noncomputable def primeLossByKind (small : Finset ℕ) (exceptional : ℕ → Prop) (level : ℕ)
    (ordinaryLoss : ℕ → ℝ) (exceptionalLoss : ∀ p, p ∈ small → ℝ) (levelLoss : ℝ) (p : ℕ) : ℝ :=
  if hp : p ∈ small then
    if exceptional p then exceptionalLoss p hp else ordinaryLoss p
  else if p = level then levelLoss else 0

open scoped Classical in
/-- The loss sum splits into the two ordinary congruence classes, the exceptional primes,
and the level prime. -/
private lemma sum_primeLoss_mul_log_eq (U small : Finset ℕ) (exceptional congruent : ℕ → Prop)
    (level : ℕ) (h_level : level ∉ small) (loss : ℕ → ℝ)
    (h_zero : ∀ p, p ∉ small → p ≠ level → loss p = 0) :
    (∑ p ∈ U, loss p * Real.log p) =
      (∑ p ∈ U.filter (· ∈ ordinaryPrimesModLifts small exceptional congruent), loss p * Real.log p) +
      (∑ p ∈ U.filter (· ∈ ordinaryPrimesOffModLifts small exceptional congruent), loss p * Real.log p) +
      (∑ p ∈ U.filter (· ∈ exceptionalSmallPrimes small exceptional), loss p * Real.log p) +
      ∑ p ∈ U.filter (· = level), loss p * Real.log p := by
  simp only [Finset.sum_filter, mem_ordinaryPrimesModLifts, mem_ordinaryPrimesOffModLifts,
    mem_exceptionalSmallPrimes, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : p = level
  · subst p
    simp [h_level]
  · by_cases hp : p ∈ small
    · by_cases he : exceptional p <;> by_cases hc : congruent p <;> simp [h, hp, he, hc]
    · simp [h, hp, h_zero p hp h]

/-- For a nonexceptional prime outside the two congruence classes, every collision
exponent lies above the logarithmic cutoff for the number of lifts. -/
lemma mul_collisionSum_le_div_of_nonexceptional_offModLifts {Φ : Type}
    [Fintype Φ] [Mul Φ] [DecidableEq Φ] (d p m : ℕ) [Fact d.Prime] [Fact p.Prime]
    (a : ℝ) (places : Finset Φ) (partner : ℕ → Φ) (order : ℕ) (ha : 0 ≤ a)
    (h : ¬ IsExceptional d p m order ∧ ¬ IsPlusMinusOneModLifts m p)
    (h_order : ∀ {τ e}, IsCollision d p places ∅ partner τ e → p ≠ d ∧ order ∣ e) :
    (m : ℝ) * collisionSum d p a places ∅ partner ≤ (2 * Fintype.card Φ * a : ℝ) / p := by
  let C : ℝ := 2 * Fintype.card Φ * a
  have h_start {τ : Φ} {e : ℕ} (hc : IsCollision d p places ∅ partner τ e) :
      p.clog m + 1 ≤ e := by
    obtain ⟨h_ne, h_dvd⟩ := h_order hc
    obtain ⟨h_inert, h_odd⟩ :=
      (mem_partnerExponents.1 (mem_positivePartnerExponents.1 hc.1).2).resolve_left h_ne
    by_contra! h_short
    exact h.1 ⟨h_inert, h.2, Odd.of_dvd_nat h_odd h_dvd,
      (Nat.le_of_dvd h_odd.pos h_dvd).trans (Nat.lt_succ_iff.1 h_short)⟩
  have h_bound : collisionSum d p a places ∅ partner ≤ C / p ^ (p.clog m + 1) :=
    collisionSum_le_of_exponent_ge d p ha places ∅ partner h_start
  have hp : p.Prime := Fact.out
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  calc
    _ ≤ m * (C / p ^ (p.clog m + 1)) := mul_le_mul_of_nonneg_left h_bound (Nat.cast_nonneg _)
    _ ≤ (p : ℝ) ^ p.clog m * (C / p ^ (p.clog m + 1)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_pow_clog hp.one_lt m)
        (by dsimp [C]; positivity)
    _ = C / p := by rw [pow_succ]; field_simp

open Finset in
/-- The level-prime sum `∑ p ∈ U.filter (· = level), loss p * log p` is at most
`levelBound`. -/
private lemma sum_levelPrimeLoss_mul_log_le (U : Finset ℕ) (level : ℕ)
    (loss : ℕ → ℝ) {levelBound : ℝ} (h_nonneg : 0 ≤ levelBound)
    (h_level : loss level * Real.log level ≤ levelBound) :
    ∑ p ∈ U.filter (· = level), loss p * Real.log p ≤ levelBound := by
  by_cases h : level ∈ U
  · have h_single : U.filter (· = level) = {level} := by ext p; simp +contextual [h]
    simpa only [h_single, sum_singleton] using h_level
  · have h_empty : U.filter (· = level) = ∅ := filter_eq_empty_iff.2 fun ⦃p⦄ hp he ↦ h (he ▸ hp)
    simpa only [h_empty, sum_empty] using h_nonneg

open Finset in
/-- Sum the pointwise bounds for the two ordinary classes, the exceptional primes, and the level. -/
lemma sum_primeLoss_mul_log_le_of_pointwise
    (U small : Finset ℕ) (m level : ℕ) (exceptional : ℕ → Prop) (loss : ℕ → ℝ)
    {cutoff modBound offBound exceptionalBound levelBound : ℝ}
    (hm : 2 < m) (hx : 1 ≤ cutoff)
    (hmod_nonneg : 0 ≤ modBound) (hoff_nonneg : 0 ≤ offBound)
    (hexceptional_nonneg : 0 ≤ exceptionalBound) (hlevel_nonneg : 0 ≤ levelBound)
    (hlevel_out : level ∉ small)
    (hsmall : ∀ p ∈ small, p.Prime ∧ (p : ℝ) ≤ cutoff)
    (hmod : ∀ p, p ∈ small ∧ ¬ exceptional p ∧ IsPlusMinusOneModLifts m p →
      loss p ≤ modBound / p)
    (hoff : ∀ p, p ∈ small ∧ ¬ exceptional p ∧ ¬ IsPlusMinusOneModLifts m p →
      loss p ≤ offBound / p)
    (hexceptional : ∀ p, p ∈ small ∧ exceptional p → loss p ≤ exceptionalBound / p)
    (hlevel : loss level * Real.log level ≤ levelBound)
    (hzero : ∀ p, p ∉ small ∧ p ≠ level → loss p = 0) :
    ∑ p ∈ U, loss p * Real.log p ≤
      (4 * (modBound / m) + offBound + exceptionalBound) * Real.log cutoff * (1 + Real.log cutoff) + levelBound := by
  classical
  let on := U.filter (· ∈ ordinaryPrimesModLifts small exceptional (IsPlusMinusOneModLifts m))
  let off := U.filter (· ∈ ordinaryPrimesOffModLifts small exceptional (IsPlusMinusOneModLifts m))
  let exc := U.filter (· ∈ exceptionalSmallPrimes small exceptional)
  let L := U.filter (· = level)
  have hparts : (∑ p ∈ U, loss p * Real.log p) =
      (∑ p ∈ on, loss p * Real.log p) + (∑ p ∈ off, loss p * Real.log p) +
        (∑ p ∈ exc, loss p * Real.log p) + ∑ p ∈ L, loss p * Real.log p :=
    sum_primeLoss_mul_log_eq U small exceptional (IsPlusMinusOneModLifts m) level hlevel_out loss
      (fun p hs hne ↦ hzero p ⟨hs, hne⟩)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hon : ∑ p ∈ on, loss p * Real.log p ≤ 4 * (modBound / m) * Real.log cutoff * (1 + Real.log cutoff) := by
    refine Analysis.sum_mul_log_le_of_two_congruence_classes on loss m cutoff hx
      (div_nonneg hmod_nonneg hm_pos.le) ?_ ?_
    · intro p hp
      obtain ⟨_, hs, he, hc⟩ := by
        simpa only [on, ordinaryPrimesModLifts, mem_filter] using hp
      have hcoef : modBound / (m : ℝ) * m = modBound := div_mul_cancel₀ _ hm_pos.ne'
      exact ⟨(hsmall p hs).1.pos, (hsmall p hs).2, by simpa only [hcoef] using hmod p ⟨hs, he, hc⟩⟩
    · intro p hp
      obtain ⟨_, hs, _, hc⟩ := by
        simpa only [on, ordinaryPrimesModLifts, mem_filter] using hp
      exact ⟨(p + 1) / m, Nat.add_one_div_spec_of_dvd_sub_or_add_one hm (hsmall p hs).1.two_le hc⟩
  have hoff_total : ∑ p ∈ off, loss p * Real.log p ≤ offBound * Real.log cutoff * (1 + Real.log cutoff) := by
    refine Analysis.sum_mul_log_le_of_le_div off loss cutoff hx hoff_nonneg fun p hp ↦ ?_
    obtain ⟨_, hs, he, hc⟩ := by
      simpa only [off, ordinaryPrimesOffModLifts, mem_filter] using hp
    exact ⟨(hsmall p hs).1.pos, (hsmall p hs).2, hoff p ⟨hs, he, hc⟩⟩
  have hexc : ∑ p ∈ exc, loss p * Real.log p ≤ exceptionalBound * Real.log cutoff * (1 + Real.log cutoff) := by
    refine Analysis.sum_mul_log_le_of_le_div exc loss cutoff hx hexceptional_nonneg fun p hp ↦ ?_
    obtain ⟨_, hs, he⟩ := by simpa only [exc, exceptionalSmallPrimes, mem_filter] using hp
    exact ⟨(hsmall p hs).1.pos, (hsmall p hs).2, hexceptional p ⟨hs, he⟩⟩
  have hL := sum_levelPrimeLoss_mul_log_le U level loss hlevel_nonneg hlevel
  rw [hparts]
  exact (add_le_add (add_le_add (add_le_add hon hoff_total) hexc) hL).trans_eq (by ring)

end ThetaLift

end
