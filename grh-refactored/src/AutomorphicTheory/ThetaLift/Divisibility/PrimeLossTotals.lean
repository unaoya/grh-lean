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

open Finset in
/-- The sum `∑ p ∈ on, loss p * log p` is at most
`4 * (C + diagramBound) * log cutoff * (1 + log cutoff)` for the ordinary primes in the
two congruence classes. Here `C = 2 * Fintype.card Φ * a`. -/
private lemma sum_loss_modLifts_mul_log_le {Φ : Type} [Fintype Φ] [Mul Φ] [DecidableEq Φ]
    (U small : Finset ℕ) {d m : ℕ} [Fact d.Prime] (exceptional : ℕ → Prop)
    (places : Finset Φ) (partner : ℕ → ℕ → Φ) (loss diagram : ℕ → ℝ)
    {cutoff a diagramBound : ℝ} (h_m : 2 < m) (h_cutoff : 1 ≤ cutoff) (ha : 0 ≤ a)
    (h_diagram_nonneg : 0 ≤ diagramBound)
    (h_small : ∀ p ∈ small, p.Prime ∧ (p : ℝ) ≤ cutoff)
    (h_diagram : ∀ p ∈ small, diagram p ≤ diagramBound / p)
    (h_loss : ∀ p ∈ small, ¬exceptional p →
      loss p = m * ThetaFunction.collisionSum d p a places ∅ (partner p) + diagram p) :
    let C : ℝ := 2 * Fintype.card Φ * a
    let on := U.filter (· ∈ ordinaryPrimesModLifts small exceptional (ThetaFunction.IsPlusMinusOneModLifts m))
    ∑ p ∈ on, loss p * Real.log p ≤ 4 * (C + diagramBound) * Real.log cutoff * (1 + Real.log cutoff) := by
  classical
  intro C on
  refine Analysis.sum_mul_log_le_of_two_congruence_classes on loss m cutoff h_cutoff
    (A := C + diagramBound) (by dsimp [C]; positivity) ?_ ?_
  · intro p hp
    obtain ⟨hs, he, -⟩ := mem_ordinaryPrimesModLifts.1 (mem_filter.1 hp).2
    obtain ⟨hp_prime, hp_cut⟩ := h_small p hs
    let : Fact p.Prime := ⟨hp_prime⟩
    refine ⟨hp_prime.pos, hp_cut, ?_⟩
    rw [h_loss p hs he]
    have hc : ThetaFunction.collisionSum d p a places ∅ (partner p) ≤ C / p := by
      simpa only [C, pow_one] using
        ThetaFunction.collisionSum_le_of_exponent_ge d p ha places ∅ (partner p) (o := 1)
          (fun h ↦ (mem_positivePartnerExponents.1 h.1).1)
    have hm_one : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have hdp : diagramBound / p ≤ m * (diagramBound / p) :=
      le_mul_of_one_le_left (by positivity) hm_one
    exact (add_le_add (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
      ((h_diagram p hs).trans hdp)).trans_eq (by ring)
  · intro p hp
    obtain ⟨hs, -, hmod⟩ := mem_ordinaryPrimesModLifts.1 (mem_filter.1 hp).2
    exact ⟨(p + 1) / m, Nat.add_one_div_spec_of_dvd_sub_or_add_one h_m (h_small p hs).1.two_le hmod⟩

open Finset in
/-- The sum `∑ p ∈ off, loss p * log p` is at most `(C + diagramBound) * log cutoff * (1 + log cutoff)`
for ordinary primes outside the two congruence classes. Their collision exponents exceed
the cutoff for the lift count. Here `C = 2 * Fintype.card Φ * a`. -/
private lemma sum_loss_offModLifts_mul_log_le {Φ : Type} [Fintype Φ] [Mul Φ] [DecidableEq Φ]
    (U small : Finset ℕ) {d m : ℕ} [Fact d.Prime] (exceptional : ℕ → Prop) (order : ℕ → ℕ)
    (places : Finset Φ) (partner : ℕ → ℕ → Φ) (loss diagram : ℕ → ℝ)
    {cutoff a diagramBound : ℝ} (h_cutoff : 1 ≤ cutoff) (ha : 0 ≤ a) (h_diagram_nonneg : 0 ≤ diagramBound)
    (h_small : ∀ p ∈ small, p.Prime ∧ (p : ℝ) ≤ cutoff)
    (h_order : ∀ {p τ e}, ThetaFunction.IsCollision d p places ∅ (partner p) τ e →
      p ≠ d ∧ order p ∣ e)
    (h_exceptional : ∀ p, ThetaFunction.IsExceptional d p m (order p) → exceptional p)
    (h_diagram : ∀ p ∈ small, diagram p ≤ diagramBound / p)
    (h_loss : ∀ p ∈ small, ¬exceptional p →
      loss p = m * ThetaFunction.collisionSum d p a places ∅ (partner p) + diagram p) :
    let C : ℝ := 2 * Fintype.card Φ * a
    let off := U.filter (· ∈ ordinaryPrimesOffModLifts small exceptional (ThetaFunction.IsPlusMinusOneModLifts m))
    ∑ p ∈ off, loss p * Real.log p ≤ (C + diagramBound) * Real.log cutoff * (1 + Real.log cutoff) := by
  classical
  intro C off
  refine Analysis.sum_mul_log_le_of_le_div off loss cutoff h_cutoff (by dsimp [C]; positivity) ?_
  intro p hp
  obtain ⟨hs, he, hmod⟩ := mem_ordinaryPrimesOffModLifts.1 (mem_filter.1 hp).2
  obtain ⟨hp_prime, hp_cut⟩ := h_small p hs
  let : Fact p.Prime := ⟨hp_prime⟩
  refine ⟨hp_prime.pos, hp_cut, ?_⟩
  rw [h_loss p hs he]
  have h_start {τ : Φ} {e : ℕ} (hc : ThetaFunction.IsCollision d p places ∅ (partner p) τ e) :
      p.clog m + 1 ≤ e := by
    obtain ⟨h_ne, h_dvd⟩ := h_order hc
    obtain ⟨h_inert, h_odd⟩ :=
      (mem_partnerExponents.1 (mem_positivePartnerExponents.1 hc.1).2).resolve_left h_ne
    by_contra! h_short
    exact he (h_exceptional p ⟨h_inert, hmod, Odd.of_dvd_nat h_odd h_dvd,
      (Nat.le_of_dvd h_odd.pos h_dvd).trans (Nat.lt_succ_iff.1 h_short)⟩)
  have h_collision : m * ThetaFunction.collisionSum d p a places ∅ (partner p) ≤ C / p := by
    have h_bound : ThetaFunction.collisionSum d p a places ∅ (partner p) ≤ C / p ^ (p.clog m + 1) :=
      ThetaFunction.collisionSum_le_of_exponent_ge d p ha places ∅ (partner p) h_start
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
    calc
      _ ≤ m * (C / p ^ (p.clog m + 1)) :=
        mul_le_mul_of_nonneg_left h_bound (Nat.cast_nonneg _)
      _ ≤ (p : ℝ) ^ p.clog m * (C / p ^ (p.clog m + 1)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_pow_clog hp_prime.one_lt m)
          (by dsimp [C]; positivity)
      _ = C / p := by rw [pow_succ]; field_simp
  exact (add_le_add h_collision (h_diagram p hs)).trans_eq (by ring)

open Finset in
/-- The sum `∑ p ∈ exc, loss p * log p` over exceptional small primes is at most
`(diagramBound + markBound) * log cutoff * (1 + log cutoff)`. -/
private lemma sum_exceptionalLoss_mul_log_le (U small : Finset ℕ) (exceptional : ℕ → Prop)
    (loss diagram : ℕ → ℝ) (marked : ∀ p, p ∈ small → ℝ) {cutoff diagramBound markBound : ℝ}
    (h_cutoff : 1 ≤ cutoff) (h_diagram_nonneg : 0 ≤ diagramBound) (h_mark_nonneg : 0 ≤ markBound)
    (h_small : ∀ p ∈ small, p.Prime ∧ (p : ℝ) ≤ cutoff)
    (h_diagram : ∀ p ∈ small, diagram p ≤ diagramBound / p)
    (h_marked : ∀ p (hp : p ∈ small), exceptional p → marked p hp ≤ markBound / p)
    (h_loss : ∀ p (hp : p ∈ small), exceptional p → loss p = diagram p + marked p hp) :
    let exc := U.filter (· ∈ exceptionalSmallPrimes small exceptional)
    ∑ p ∈ exc, loss p * Real.log p ≤ (diagramBound + markBound) * Real.log cutoff * (1 + Real.log cutoff) := by
  classical
  intro exc
  refine Analysis.sum_mul_log_le_of_le_div exc loss cutoff h_cutoff (by positivity) ?_
  intro p hp
  obtain ⟨hs, he⟩ := mem_exceptionalSmallPrimes.1 (mem_filter.1 hp).2
  refine ⟨(h_small p hs).1.pos, (h_small p hs).2, ?_⟩
  rw [h_loss p hs he]
  exact (add_le_add (h_diagram p hs) (h_marked p hs he)).trans_eq (by ring)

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
open scoped Classical in
/-- Bound the sum of `loss p * Real.log p` over `p ∈ U` for the four cases in
`primeLossByKind`. In the ordinary small case, quotient slots control the primes congruent
to `1` or `-1` modulo `m`; at the other ordinary small primes the first nonexceptional
collision starts after the logarithmic cutoff. -/
lemma sum_primeLossByKind_mul_log_le
    {Φ : Type} [Fintype Φ] [Mul Φ] [DecidableEq Φ]
    (U small : Finset ℕ) (d m level : ℕ) [Fact d.Prime]
    (exceptional : ℕ → Prop) (order : ℕ → ℕ)
    (places : Finset Φ) (partner : ℕ → ℕ → Φ)
    (cutoff a diagramBound markBound levelBound levelLoss : ℝ)
    (diagram : ℕ → ℝ) (marked : ∀ p, p ∈ small → ℝ)
    (h_m : 2 < m) (h_cutoff : 1 ≤ cutoff) (ha : 0 ≤ a)
    (h_diagram_nonneg : 0 ≤ diagramBound) (h_mark_nonneg : 0 ≤ markBound)
    (h_level_nonneg : 0 ≤ levelBound) (h_level_out : level ∉ small)
    (h_small : ∀ p ∈ small, p.Prime ∧ (p : ℝ) ≤ cutoff)
    (h_order : ∀ {p τ e}, ThetaFunction.IsCollision d p places ∅ (partner p) τ e →
      p ≠ d ∧ order p ∣ e)
    (h_exceptional : ∀ p, ThetaFunction.IsExceptional d p m (order p) → exceptional p)
    (h_diagram : ∀ p ∈ small, diagram p ≤ diagramBound / p)
    (h_marked : ∀ p (hp : p ∈ small), exceptional p → marked p hp ≤ markBound / p)
    (h_level : levelLoss * Real.log level ≤ levelBound) :
    let C : ℝ := 2 * Fintype.card Φ * a
    let loss := primeLossByKind small exceptional level
      (fun p ↦ m * ThetaFunction.collisionSum d p a places ∅ (partner p) + diagram p)
      (fun p hp ↦ diagram p + marked p hp) levelLoss
    ∑ p ∈ U, loss p * Real.log p ≤
      (4 * (C + diagramBound) + (C + diagramBound) + (diagramBound + markBound)) *
        Real.log cutoff * (1 + Real.log cutoff) + levelBound := by
  classical
  intro C loss
  let congruent (p : ℕ) := m ∣ p - 1 ∨ m ∣ p + 1
  let on := U.filter (· ∈ ordinaryPrimesModLifts small exceptional congruent)
  let off := U.filter (· ∈ ordinaryPrimesOffModLifts small exceptional congruent)
  let exc := U.filter (· ∈ exceptionalSmallPrimes small exceptional)
  let L := U.filter (· = level)
  have h_part : (∑ p ∈ U, loss p * Real.log p) =
      (∑ p ∈ on, loss p * Real.log p) + (∑ p ∈ off, loss p * Real.log p) +
        (∑ p ∈ exc, loss p * Real.log p) + ∑ p ∈ L, loss p * Real.log p :=
    sum_primeLoss_mul_log_eq U small exceptional congruent level h_level_out loss
      (fun p hp hN ↦ by simp [loss, primeLossByKind, hp, hN])
  have h_ordinary (p : ℕ) (hp : p ∈ small) (he : ¬exceptional p) :
      loss p = m * ThetaFunction.collisionSum d p a places ∅ (partner p) + diagram p := by
    simp only [loss, primeLossByKind, hp, he, dite_true, ite_false]
  have h_on := sum_loss_modLifts_mul_log_le (d := d) (m := m) U small exceptional places partner
    loss diagram h_m h_cutoff ha h_diagram_nonneg h_small h_diagram h_ordinary
  have h_off := sum_loss_offModLifts_mul_log_le (d := d) (m := m) U small exceptional order
    places partner loss diagram h_cutoff ha h_diagram_nonneg h_small h_order h_exceptional h_diagram h_ordinary
  have h_exc := sum_exceptionalLoss_mul_log_le U small exceptional loss diagram marked
    h_cutoff h_diagram_nonneg h_mark_nonneg h_small h_diagram h_marked
    (fun p hp he ↦ by simp only [loss, primeLossByKind, hp, he, dite_true, ite_true])
  have h_level_total := sum_levelPrimeLoss_mul_log_le U level loss h_level_nonneg
    (by simpa only [loss, primeLossByKind, h_level_out, dite_false, ite_true] using h_level)
  rw [h_part]
  exact (add_le_add (add_le_add (add_le_add h_on h_off) h_exc) h_level_total).trans_eq (by ring)

end ThetaLift

end
