module

public import New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation
import Foundations.Analysis.General.Analysis.HarmonicSums

/-!
# Allowed losses by kind of prime

## Relation to the literature

Source: new.
The local losses for the theta lift and its source colength give a single rational-prime
allowance for the product formula.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New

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

/-- Away from the level prime, a split prime or a prime at or above the cutoff incurs no loss. -/
def IsLossFreePrime (d levelPrime : ℕ) [Fact d.Prime] (cutoff : ℝ) (p : ℕ) : Prop :=
  p ≠ levelPrime ∧ (chiK d p = 1 ∨ cutoff ≤ p)

/-- At a small ordinary nonsplit prime, add the loss from the row collisions to the comparison
loss of the column diagrams at the successive ranks. -/
def ordinaryPrimeLoss {E : Type} [Field E] [NumberField E]
    [DecidableEq (NumberField.InfinitePlace E)] (d p m : ℕ) [Fact d.Prime]
    (rankAt : ℕ → ℕ) (κ : NumberField.InfinitePlace E → ℕ → ℕ)
    (pr : ℕ → Equiv.Perm (NumberField.InfinitePlace E))
    (cutoff ε collisionLoss : ℝ) : ℝ :=
  collisionLoss + diagramComparisonLossSum d p m rankAt κ pr ∅ cutoff ε

end New

namespace New.Data

open Finset Real

variable {P : Parameters} (D : Data P)

/-- The neighbor and colength losses for the full mark at a chosen embedding over `p`.
The nonnegative part of the neighbor loss also covers the branch scaled by the collision exponent. -/
def fullMarkLoss (p : ℕ) [Fact p.Prime] [PadicPlace p] : ℝ :=
  max 0 (markedNeighborLoss (E := D.E) (D.fullMark (p := p))
      (placesInducing (D.fullMark (p := p))) D.aPlaces D.columnCount (fun j ↦ D.n (j + 1))
      D.m (D.ceilLogLifts p) (D.transferExponent p) (D.a / D.x₁)) +
    D.markedColengthLoss (D.fullMark (p := p))

/-- The diagram loss and the uniform allowance for the neighbor and colength losses. -/
def exceptionalPrimeLoss (p : ℕ) [Fact p.Prime] : ℝ :=
  (diagramComparisonLossSum P.d p D.m (fun j ↦ D.n (j + 1)) D.columnCount (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) ∅ D.x₁ (D.x ^ 60)) + sSup (insert 0 (Set.range fun ι : PadicPlace p ↦ @fullMarkLoss P D p _ ι))

open scoped Classical in
/-- The allowed loss is the indicated local cost at each kind of prime. -/
def allowedLoss (p : ℕ) : ℝ :=
  if hp : p ∈ D.smallNonsplitPrimes then
    if D.IsExceptional p then
      letI : Fact p.Prime := ⟨(mem_filter.1 hp).2.1⟩
      D.exceptionalPrimeLoss p
    else ordinaryPrimeLoss (E := D.E) P.d p D.m (fun j ↦ D.n (j + 1)) D.columnCount
      (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) D.x₁ (D.x ^ 60) (D.collisionLoss p)
  else if p = D.N then D.levelPrimeLoss else 0

/-- The integer `g_p = ⌊gain_p - err_p⌋`. -/
def gainExponent (p : ℕ) : ℤ := ⌊D.gain p - D.allowedLoss p⌋

private lemma fullMarkLoss_upper_bound {p : ℕ} [Fact p.Prime]
    (hp : D.IsSmallNonsplit p) (he : D.IsExceptional p) :
    (17 * D.f * D.a / (p : ℝ)) ∈
      upperBounds (insert 0 (Set.range fun ι : PadicPlace p ↦ @fullMarkLoss P D p _ ι)) := by
  rintro _ (rfl | ⟨ι, rfl⟩)
  · positivity
  · let : PadicPlace p := ι
    let Λ := D.fullMark (p := p)
    have hΛ := (D.fullMark_spec hp.1 he).toIsMarked
    have h_psize : D.HasLogUpper p D.logX₁ :=
      D.hasLogUpper_of_le_of_nonneg hp.1.le p.cast_nonneg
    have h_m : (p : ℝ) / D.m ≤ D.f * D.a := D.le_of_hasLogBound
    have h_col : D.markedColengthLoss Λ ≤ 15 * D.f * D.a / p := calc
      _ ≤ (14 * D.f * D.a + (p : ℝ) / D.m) / p := hΛ.markedColengthLoss_le
      _ ≤ _ := by
        have h_coeff : (15 * D.f * D.a : ℝ) = 14 * D.f * D.a + D.f * D.a := by ring
        rw [h_coeff]
        gcongr
    have h_neighbor : max 0 (markedNeighborLoss (E := D.E) Λ
        (placesInducing Λ) D.aPlaces D.columnCount (fun j ↦ D.n (j + 1))
        D.m (D.ceilLogLifts p) (D.transferExponent p) (D.a / D.x₁)) ≤ 2 * D.f * D.a / p :=
      max_le (by positivity) hΛ.markedNeighborLoss_le
    exact (add_le_add h_neighbor h_col).trans_eq (by ring)

/-- The diagram and marked neighbor losses bound the lift on the marked source module. -/
lemma markedGaugeLoss_le_exceptionalPrimeLoss {p : ℕ} [Fact p.Prime] [ι : PadicPlace p]
    (hp : D.IsSmallNonsplit p) (he : D.IsExceptional p) :
    diagramComparisonLossSum P.d p D.m (fun j ↦ D.n (j + 1)) D.columnCount
      (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) ∅ D.x₁ (D.x ^ 60)
      + max 0 (markedNeighborLoss (E := D.E) (D.fullMark (p := p))
      (placesInducing (D.fullMark (p := p))) D.aPlaces D.columnCount (fun j ↦ D.n (j + 1))
      D.m (D.ceilLogLifts p) (D.transferExponent p) (D.a / D.x₁)) ≤
      D.exceptionalPrimeLoss p := by
  have h_col : 0 ≤ D.markedColengthLoss (D.fullMark (p := p)) := by
    unfold markedColengthLoss
    positivity
  have h_full : max 0 (markedNeighborLoss (E := D.E) (D.fullMark (p := p))
      (placesInducing (D.fullMark (p := p))) D.aPlaces D.columnCount (fun j ↦ D.n (j + 1))
      D.m (D.ceilLogLifts p) (D.transferExponent p) (D.a / D.x₁)) ≤ D.fullMarkLoss p :=
    le_add_of_nonneg_right h_col
  exact add_le_add le_rfl (h_full.trans (le_csSup
    ⟨_, D.fullMarkLoss_upper_bound hp he⟩ (Set.mem_insert_of_mem _ (Set.mem_range_self ι))))

/-- The allowed exceptional-prime loss also bounds the colength per source dimension. -/
lemma markedColengthLoss_le_exceptionalPrimeLoss {p : ℕ} [Fact p.Prime] [ι : PadicPlace p]
    (hp : D.IsSmallNonsplit p) (he : D.IsExceptional p) :
    D.markedColengthLoss (D.fullMark (p := p)) ≤ D.exceptionalPrimeLoss p := by
  have h_full : D.markedColengthLoss (D.fullMark (p := p)) ≤ D.fullMarkLoss p := by
    exact le_add_of_nonneg_left (le_max_left _ _)
  unfold exceptionalPrimeLoss
  exact (h_full.trans (le_csSup
    ⟨_, D.fullMarkLoss_upper_bound hp he⟩ (Set.mem_insert_of_mem _ (Set.mem_range_self ι)))).trans
    (le_add_of_nonneg_left (diagramComparisonLossSum_nonneg P.d p D.m (fun j ↦ D.n (j + 1)) D.columnCount (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) ∅ (x₁ := D.x₁) (ε := D.x ^ 60) (by positivity)))

/-- The level term and the three small-prime sums together fit in the error budget. -/
lemma sum_allowedLoss_mul_log_le (U : Finset ℕ) :
    ∑ p ∈ U, D.allowedLoss p * log p ≤ D.errorUnit := by
  classical
  let ordinaryModLifts := U.filter (· ∈ ordinaryPrimesModLifts D.smallNonsplitPrimes
    D.IsExceptional D.IsPlusMinusOneModLifts)
  let ordinaryOffModLifts := U.filter (· ∈ ordinaryPrimesOffModLifts D.smallNonsplitPrimes
    D.IsExceptional D.IsPlusMinusOneModLifts)
  let exceptional := U.filter (· ∈ exceptionalSmallPrimes D.smallNonsplitPrimes D.IsExceptional)
  let L := U.filter (· = D.N)
  have h_level_not_small : D.N ∉ D.smallNonsplitPrimes := by
    simp [Parameters.chiK_eq_one_of_modEq_one D.N_modEq_one]
  have h_part :
      (∑ p ∈ U, D.allowedLoss p * log p) =
        (∑ p ∈ ordinaryModLifts, D.allowedLoss p * log p) + (∑ p ∈ ordinaryOffModLifts, D.allowedLoss p * log p) +
        (∑ p ∈ exceptional, D.allowedLoss p * log p) + ∑ p ∈ L, D.allowedLoss p * log p := by
    simp only [ordinaryModLifts, ordinaryOffModLifts, exceptional, L, sum_filter,
      mem_ordinaryPrimesModLifts, mem_ordinaryPrimesOffModLifts, mem_exceptionalSmallPrimes,
      ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    by_cases hN : p = D.N
    · subst p
      simp [h_level_not_small]
    · by_cases hsmall : p ∈ D.smallNonsplitPrimes
      · by_cases he : D.IsExceptional p <;> by_cases hmod : D.IsPlusMinusOneModLifts p <;>
          simp [hsmall, hN, he, hmod]
      · simp [allowedLoss, hsmall, hN]
  have h_diagram {p : ℕ} [Fact p.Prime] (hp : D.IsSmallNonsplit p) :
      diagramComparisonLossSum P.d p D.m (fun j ↦ D.n (j + 1)) D.columnCount
        (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) ∅ D.x₁ (D.x ^ 60) ≤
      5 * D.f * D.a / p := by
    unfold diagramComparisonLossSum
    refine Analysis.sum_range_le_of_le_div (HasLogBound.pos D : (0 : ℝ) < D.m).ne' ?_
    exact fun j hj ↦ (D.liftDiagramLoss_le (mem_range.1 hj) hp ∅).trans_eq (by ring)
  have hx : 1 ≤ D.x₁ := D.le_of_hasLogBound
  have h_ordinary_mod_lifts : ∑ p ∈ ordinaryModLifts, D.allowedLoss p * log p ≤
      28 * D.f * D.a * D.logX₁ * (1 + D.logX₁) := by
    have h_local (p : ℕ) (hp : p ∈ ordinaryModLifts) :
        0 < p ∧ (p : ℝ) ≤ D.x₁ ∧ D.allowedLoss p ≤ (7 * D.f * D.a : ℝ) * D.m / p := by
      obtain ⟨hm, he, -⟩ := mem_ordinaryPrimesModLifts.1 (mem_filter.1 hp).2
      let h_prime : Fact p.Prime := ⟨(mem_filter.1 hm).2.1⟩
      have h_small := mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hm
      have h_loss : D.allowedLoss p ≤ 7 * D.m * D.f * D.a / p := by
        simp only [allowedLoss, hm, he, dite_true, ite_false, ordinaryPrimeLoss]
        have h_collision : D.collisionLoss p ≤ 2 * D.m * D.f * D.a / p := by
          unfold collisionLoss
          grw [collisionSum_le (o := 1) (by grind [IsCollision, mem_positivePartnerExponents])]
          ring_nf
          rfl
        have h_m : (1 : ℝ) ≤ D.m := by
          exact_mod_cast (le_trans (by decide : 1 ≤ 10000) D.ten_thousand_le_m)
        have h_diagram_bound :
            5 * D.f * D.a / (p : ℝ) ≤ 5 * D.m * D.f * D.a / p := calc
          _ = 5 * (1 : ℝ) * D.f * D.a / p := by ring
          _ ≤ _ := by gcongr
        exact (add_le_add h_collision ((h_diagram h_small).trans h_diagram_bound)).trans_eq (by ring)
      exact ⟨h_prime.1.pos, h_small.1.le, h_loss.trans_eq (by ring)⟩
    have h_slots (p : ℕ) (hp : p ∈ ordinaryModLifts) : ∃ c : ℕ, 0 < c ∧ c ≤ p ∧ D.m ≤ 2 * p / c ∧
        (D.m * c - 1 = p ∨ D.m * c + 1 = p) := by
      obtain ⟨hm, -, hmod⟩ := mem_ordinaryPrimesModLifts.1 (mem_filter.1 hp).2
      exact ⟨D.liftQuotient p, D.liftQuotient_spec (mem_filter.1 hm).2.1.two_le hmod⟩
    have h_sum := Analysis.sum_mul_log_le_of_two_congruence_classes ordinaryModLifts D.allowedLoss D.m D.x₁
      hx (A := 7 * D.f * D.a) (by positivity) h_local h_slots
    rw [show (4 * (7 * D.f * D.a) : ℝ) = 28 * D.f * D.a by ring] at h_sum
    simpa only [log_exp] using h_sum
  have h_ordinary_off_mod_lifts : ∑ p ∈ ordinaryOffModLifts, D.allowedLoss p * log p ≤
      7 * D.f * D.a * D.logX₁ * (1 + D.logX₁) := by
    rw [← log_exp D.logX₁]
    refine Analysis.sum_mul_log_le_of_le_div ordinaryOffModLifts D.allowedLoss D.x₁ hx (by positivity) ?_
    intro p hp
    obtain ⟨hm, he, hmod⟩ := mem_ordinaryPrimesOffModLifts.1 (mem_filter.1 hp).2
    let : Fact p.Prime := ⟨(mem_filter.1 hm).2.1⟩
    have hsmall := mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hm
    refine ⟨(Fact.out : p.Prime).pos, hsmall.1.le, ?_⟩
    simp only [allowedLoss, hm, he, dite_true, ite_false, ordinaryPrimeLoss]
    have h_far {τ : D.Φ} {e : ℕ} (hc : D.IsCollision p ∅ τ e) : D.ceilLogLifts p + 1 ≤ e := by
      obtain ⟨h_ne, h_odd, h_dvd⟩ := hc.ne_and_odd_and_dvd
      grind [IsExceptional, chiK_cases, Odd.of_dvd_nat, Nat.le_of_dvd h_odd.pos h_dvd]
    have h_collision : D.collisionLoss p ≤ 2 * D.f * D.a / p := by
      unfold collisionLoss
      have h_prime : p.Prime := Fact.out
      grw [collisionSum_le h_far, Nat.le_pow_clog h_prime.one_lt D.m, ← ceilLogLifts]
      have hp_ne : p ≠ 0 := h_prime.ne_zero
      simp [pow_succ, field]
    exact (add_le_add h_collision (h_diagram hsmall)).trans_eq (by ring)
  have h_exceptional : ∑ p ∈ exceptional, D.allowedLoss p * log p ≤
      22 * D.f * D.a * D.logX₁ * (1 + D.logX₁) := by
    rw [← log_exp D.logX₁]
    refine Analysis.sum_mul_log_le_of_le_div exceptional D.allowedLoss D.x₁ hx (by positivity) ?_
    intro p hp
    obtain ⟨hm, he⟩ := mem_exceptionalSmallPrimes.1 (mem_filter.1 hp).2
    let : Fact p.Prime := ⟨(mem_filter.1 hm).2.1⟩
    have hsmall := mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hm
    refine ⟨(Fact.out : p.Prime).pos, hsmall.1.le, ?_⟩
    simp only [allowedLoss, hm, he, dite_true, ite_true, exceptionalPrimeLoss]
    have h_sup : sSup (insert 0 (Set.range fun ι : PadicPlace p ↦ @fullMarkLoss P D p _ ι)) ≤
        17 * D.f * D.a / p :=
      csSup_le (Set.insert_nonempty _ _) (D.fullMarkLoss_upper_bound hsmall he)
    exact (add_le_add (h_diagram hsmall) h_sup).trans_eq (by ring)
  have h_level : ∑ p ∈ L, D.allowedLoss p * log p ≤ 2 * D.m * D.f * D.b * log D.N := by
    unfold L
    by_cases hm : D.N ∈ U
    · rw [show U.filter (· = D.N) = {D.N} by ext p; simp +contextual [hm]]
      simpa only [sum_singleton, allowedLoss, h_level_not_small, dite_false, ite_eq_left rfl, ite_true] using
        D.levelPrimeLoss_mul_log_le
    · rw [show U.filter (· = D.N) = ∅ from filter_eq_empty_iff.2 (fun ⦃p⦄ hp he ↦ hm (he ▸ hp)), sum_empty]
      have : 0 ≤ D.b := (HasLogBound.pos D).le
      positivity
  rw [h_part]
  calc
    _ ≤ 57 * D.f * D.a * D.logX₁ * (1 + D.logX₁) +
        2 * D.m * D.f * D.b * log D.N :=
      (add_le_add (add_le_add (add_le_add h_ordinary_mod_lifts h_ordinary_off_mod_lifts) h_exceptional) h_level).trans_eq (by ring)
    _ ≤ D.errorUnit := D.le_of_hasLogBound

end New.Data
