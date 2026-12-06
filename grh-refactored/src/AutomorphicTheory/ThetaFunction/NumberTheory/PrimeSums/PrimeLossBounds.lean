module

public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.SmallNonsplitPrimes
public import NumberTheory.CyclotomicTower.NumberTheory.Places.PlaceClasses
public import NumberTheory.CyclotomicTower.NumberTheory.Places.InducedPlaces
public import NumberTheory.NumberFields.General.NumberTheory.PadicAlgebraicClosure
public import NumberTheory.CyclotomicTower.NumberTheory.Field.PrimePartners
public import NumberTheory.NumberFields.General.Algebra.AdicCompletion
public import Mathlib.NumberTheory.Harmonic.Bounds
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeSumBounds

/-!
# Local prime gains and loss bounds

## Relation to the literature

Source: undetermined.
-/

open ClassField CyclotomicTower NumberFields ThetaFunction

@[expose] public section


noncomputable section

namespace ThetaFunction

/-- The sum of the direct lift exponents `2 f n_{j+1} n_j` for `m` steps. -/
noncomputable def directLiftExponentSum (m f : ℕ) (n : ℕ → ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, ((2 * f * (n (j + 1) * n j) : ℕ) : ℝ)

/-- A bound `b` on twice each adjacent rank product gives a bound `m * f * b` on the exponent sum. -/
lemma directLiftExponentSum_le (m f : ℕ) (n : ℕ → ℕ) {b : ℝ}
    (hb : ∀ j < m, ((2 * (n (j + 1) * n j) : ℕ) : ℝ) ≤ b) :
    directLiftExponentSum m f n ≤ m * f * b := by
  unfold directLiftExponentSum
  calc
    _ ≤ ∑ _j ∈ Finset.range m, (f : ℝ) * b := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      simpa only [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, mul_comm (f : ℝ) 2] using
        mul_le_mul_of_nonneg_left (hb j (Finset.mem_range.1 hj)) (Nat.cast_nonneg f)
    _ = _ := by simp [mul_assoc]

open Finset in
/-- Each choice of weights in a glued lift contributes at most the supremum
of the glued weights. The direct Fourier denominator term is fixed. -/
lemma gluedAndDirectLiftLossAt_le {Φ I : Type} [Fintype Φ]
    (m pairs : ℕ) (n : ℕ → ℕ) (w : ℕ → Φ → ℕ) (first : I → Φ → Prop)
    [decFirst : ∀ i τ, Decidable (first i τ)] (a : I) :
    let glued (i : I) := ∑ j ∈ range pairs, ∑ τ : Φ,
      if first i τ then w (2 * j + 1) τ else w (2 * j + 2) τ
    (glued a : ℝ) + directLiftExponentSum m (Fintype.card Φ) n ≤
      (↑(sSup (Set.range glued)) : ℝ) + directLiftExponentSum m (Fintype.card Φ) n := by
  intro glued
  have h_bound : BddAbove (Set.range glued) := by
    refine ⟨∑ j ∈ range pairs, ∑ τ : Φ, max (w (2 * j + 1) τ) (w (2 * j + 2) τ), ?_⟩
    rintro _ ⟨i, rfl⟩
    refine sum_le_sum fun j _ ↦ sum_le_sum fun τ _ ↦ ?_
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h_glued : (glued a : ℝ) ≤ (sSup (Set.range glued) : ℕ) :=
    Nat.cast_le.2 (le_csSup h_bound (Set.mem_range_self a))
  exact add_le_add h_glued le_rfl

open Finset Real in
open scoped Classical in
/-- The logarithmic level loss is at most `(m * card Φ * b + directLiftExponentSum m (card Φ) n) * log N`.
The weight bound applies to the glued term, and the direct Fourier exponent sum enters unchanged. -/
lemma gluedAndDirectLiftLoss_mul_log_le {Φ I : Type} [Fintype Φ]
    (m pairs N b : ℕ) (n : ℕ → ℕ) (liftWeight : ℕ → Φ → ℕ) (first : I → Φ → Prop)
    (hm : m = 2 * pairs) (h_weight : ∀ j ≤ m, ∀ τ, (liftWeight j τ : ℝ) ≤ 2 * b) :
    let glued (ι : I) := ∑ i ∈ range pairs, ∑ τ : Φ,
      if first ι τ then liftWeight (2 * i + 1) τ else liftWeight (2 * i + 2) τ
    ((sSup (Set.range glued) : ℕ) + directLiftExponentSum m (Fintype.card Φ) n) * log N ≤
      (m * Fintype.card Φ * b + directLiftExponentSum m (Fintype.card Φ) n) * log N := by
  intro glued
  have h_glued (ι : I) : glued ι ≤ m * Fintype.card Φ * b := by
    calc
      _ ≤ ∑ _i ∈ range pairs, ∑ _τ : Φ, 2 * b := by
        refine sum_le_sum fun i hi ↦ sum_le_sum fun τ _ ↦ ?_
        have hi' := mem_range.1 hi
        split
        · exact_mod_cast h_weight (2 * i + 1) (by omega) τ
        · exact_mod_cast h_weight (2 * i + 2) (by omega) τ
      _ = _ := by simp [hm]; ring
  have h_sup : sSup (Set.range glued) ≤ m * Fintype.card Φ * b := by
    apply csSup_le'
    rintro _ ⟨ι, rfl⟩
    exact h_glued ι
  have h_real : (↑(sSup (Set.range glued)) : ℝ) ≤ m * Fintype.card Φ * b := by
    exact_mod_cast h_sup
  exact mul_le_mul_of_nonneg_right (add_le_add h_real le_rfl) (log_natCast_nonneg _)

end ThetaFunction

namespace ThetaFunction

open Nat

/-- When `p ≥ x₁ ≥ 1`, every positive partner exponent gives a denominator at least `x₁`.
A lower bound of `a / x₁` on the weights then makes the local sum vanish for `y ≤ a`. -/
lemma localPrimeSum_eq_zero_of_le {Φ : Type*} [Mul Φ]
    (d p : ℕ) [Fact d.Prime] (partner : ℕ → Φ) (weight : Φ → ℕ)
    {a : ℕ} {x₁ : ℝ} (hx : 1 ≤ x₁) (hp : x₁ ≤ p)
    (h_weight : ∀ τ, (a : ℝ) / x₁ ≤ weight τ) {y : ℝ} (hy : y ≤ a) (τ : Φ) :
    localPrimeSum d p partner weight y τ = 0 := by
  simp +contextual [localPrimeSum, mem_positivePartnerExponents, fun (e : ℕ) (he : 0 < e) ↦
    posPart_div_sub_weight_eq_zero (x₁ := x₁) (zero_lt_one.trans_le hx) hy
      (hp.trans (le_self_pow₀ (hx.trans hp) he.ne')) (h_weight (partner e * τ))]

/-- A split prime has no partner exponents and contributes no gain. -/
lemma gainAtPrime_eq_zero_of_split {Φ : Type*} [Fintype Φ] [Mul Φ]
    (d p m k : ℕ) [Fact d.Prime] (a : ℝ) (places : Finset Φ) (partner : ℕ → Φ)
    (weight : Φ → ℕ) (hp : chiK d p = 1) : gainAtPrime d p m k a places partner weight = 0 := by
  simp [gainAtPrime, localPrimeSumTotal, localPrimeSum, positivePartnerExponents_of_split hp]

/-- The gain is zero for split primes and beyond the cutoff. In the first
case there are no partner exponents. In the second every positive part in
the sum is zero by the lower bound on the partner weight. -/
lemma gainAtPrime_eq_zero_of_split_or_cutoff {Φ : Type*} [Fintype Φ] [Mul Φ]
    (d p m k : ℕ) [Fact d.Prime] {a : ℕ} {cutoff : ℝ} (places : Finset Φ)
    (partner : ℕ → Φ) (weight : Φ → ℕ) (h_cutoff : 1 ≤ cutoff)
    (h_lower : ∀ τ, (a : ℝ) / cutoff ≤ weight τ) (h_upper : ∀ τ, (weight τ : ℝ) ≤ a)
    (h_prime : chiK d p = 1 ∨ cutoff ≤ p) :
    gainAtPrime d p m k a places partner weight = 0 := by
  rcases h_prime with h_split | h_large
  · exact gainAtPrime_eq_zero_of_split d p m k a places partner weight h_split
  · have h_local {y : ℝ} (hy : y ≤ a) (τ : Φ) : localPrimeSum d p partner weight y τ = 0 :=
      localPrimeSum_eq_zero_of_le d p partner weight h_cutoff h_large h_lower hy τ
    simp [gainAtPrime, localPrimeSumTotal, h_local le_rfl, fun τ : Φ ↦ h_local (h_upper τ) τ]

/-- If the collisions at each place start at exponent `o` or later, their
contribution is bounded by a geometric series with ratio at most one half. -/
lemma collisionSum_le_of_exponent_ge
    {Φ : Type*} [Fintype Φ] [Mul Φ] [DecidableEq Φ]
    (d p : ℕ) [Fact d.Prime] [hp : Fact p.Prime] {a : ℝ} (ha : 0 ≤ a)
    (places erased : Finset Φ) (partner : ℕ → Φ) {o : ℕ}
    (h_start : ∀ {τ e}, IsCollision d p places erased partner τ e → o ≤ e) :
    collisionSum d p a places erased partner ≤ 2 * Fintype.card Φ * a / p ^ o := by
  classical
  have h_place (τ : Φ) :
      ∑' e : ℕ, (if IsCollision d p places erased partner τ e then a / p ^ e else 0) ≤
        a / p ^ o * 2 := by
    let t (e : ℕ) : ℝ := if IsCollision d p places erased partner τ e then a / p ^ e else 0
    have h_support : Function.support t ⊆ Set.range (o + ·) := by
      intro e he
      by_cases h : IsCollision d p places erased partner τ e
      · exact ⟨e - o, Nat.add_sub_of_le (h_start h)⟩
      · exact (he (by simp [t, h])).elim
    have h_bound (e : ℕ) : ‖t (o + e)‖ ≤ a / p ^ o * 2 / 2 / 2 ^ e :=
      calc
        _ ≤ a / p ^ o / p ^ e := by
          unfold t
          split
          · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_add, div_div]
          · rw [norm_zero]
            positivity
        _ ≤ a / p ^ o / 2 ^ e := by gcongr; exact_mod_cast hp.1.two_le
        _ = _ := by ring
    grw [← (add_right_injective o).tsum_eq h_support, Real.le_norm_self (tsum _)]
    exact tsum_of_norm_bounded (hasSum_geometric_two' _) h_bound
  grw [collisionSum, h_place]
  simp [field]

/-- For a collision between two places of class one, the exponent is odd and is a
multiple of the order of the class of the place indexed by `-p`. -/
lemma IsCollision.ne_and_odd_and_dvd_of_classOne (P : Parameters) (s : ℕ)
    {p e : ℕ} {S : Finset (P.Φ s)} {τ : P.Φ s}
    (h : IsCollision P.d p
      (Finset.univ.filter fun u : P.Φ s ↦ P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) u = 1)
      S (fun j ↦ P.placeOfInt s (-p ^ j)) τ e) :
    p ≠ P.d ∧ Odd e ∧ orderOf (P.placeClass (P.q₀.dvd_mul_right (towerDeg s))
      (P.placeOfInt s (-p))) ∣ e := by
  have h_start := (Finset.mem_filter.1 (Finset.mem_sdiff.1 h.2.1).1).2
  have h_end := (Finset.mem_filter.1 (Finset.mem_sdiff.1 h.2.2).1).2
  have h_ne := P.ne_d_of_placeClass_eq s (h_end.trans h_start.symm)
  have h_odd := ((mem_partnerExponents.1 (mem_positivePartnerExponents.1 h.1).2).resolve_left h_ne).2
  refine ⟨h_ne, h_odd, orderOf_dvd_iff_pow_eq_one.2 ?_⟩
  simpa only [← h_odd.neg_pow, ← Parameters.placeOfInt_pow, map_mul, map_pow, h_start, mul_one] using h_end

end ThetaFunction

/-- A bound by a power of two also bounds the ceiling logarithm in any base at least two. -/
lemma Nat.clog_le_of_le_two_pow {p m s : ℕ} (hp : 2 ≤ p) (hm : m ≤ 2 ^ s) :
    p.clog m ≤ s :=
  Nat.clog_le_of_le_pow (hm.trans (Nat.pow_le_pow_left hp s))

/-- For `p ≡ ±1` modulo `m > 2`, the same integer quotient `(p+1)/m`
recovers the multiple in both congruence classes. -/
lemma Nat.add_one_div_spec_of_dvd_sub_or_add_one {m p : ℕ} (hm : 2 < m) (hp : 2 ≤ p)
    (hmod : m ∣ p - 1 ∨ m ∣ p + 1) :
    let c := (p + 1) / m
    1 ≤ c ∧ c ≤ p ∧ m ≤ 2 * p / c ∧ (m * c - 1 = p ∨ m * c + 1 = p) := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, m * c = p + 1 ∨ m * c + 1 = p := by
    obtain ⟨c, hc⟩ | ⟨c, hc⟩ := hmod <;> exact ⟨c, by omega⟩
  have hc_pos : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have h_two : 2 * c ≤ m * c := Nat.mul_le_mul_right c hm.le
  have h_quot : (p + 1) / m = c := by
    rcases hc with h | h
    · rw [← h, Nat.mul_div_cancel_left _ (by omega)]
    · have h_add : m * c + 1 + 1 = 2 + m * c := by omega
      rw [← h, h_add, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hm, Nat.zero_add]
  dsimp only
  rw [h_quot]
  exact ⟨hc_pos, by omega, (Nat.le_div_iff_mul_le hc_pos).2 (by omega), by omega⟩

/-- Every member of a finite set filtered for primes, with one prime added, is prime. -/
lemma Nat.prime_of_mem_filter_prime_union_singleton {s : Finset ℕ}
    {good : ℕ → Prop} [DecidablePred good] {q p : ℕ} (hq : q.Prime)
    (hp : p ∈ s.filter (fun n ↦ n.Prime ∧ good n) ∪ {q}) : p.Prime := by
  rcases Finset.mem_union.1 hp with h | h
  · exact (Finset.mem_filter.1 h).2.1
  · exact (Finset.mem_singleton.1 h).symm ▸ hq

/-- Below a real cutoff, prime membership in a filtered range reduces to the cutoff and the filter. -/
lemma Nat.mem_filter_prime_range_ceil_iff {x : ℝ} {good : ℕ → Prop}
    [DecidablePred good] {p : ℕ} (hp : p.Prime) :
    p ∈ (Finset.range ⌈x⌉₊).filter (fun q ↦ q.Prime ∧ good q) ↔ (p : ℝ) < x ∧ good p := by
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_ceil, hp, true_and]

/-- A prime outside a filtered range lies above the cutoff or fails the filter. -/
lemma Nat.notMem_filter_prime_range_ceil_iff {x : ℝ} {good : ℕ → Prop}
    [DecidablePred good] {p : ℕ} (hp : p.Prime) :
    p ∉ (Finset.range ⌈x⌉₊).filter (fun q ↦ q.Prime ∧ good q) ↔ ¬ good p ∨ x ≤ p := by
  rw [Nat.mem_filter_prime_range_ceil_iff hp, not_and_or, not_lt, or_comm]

namespace ThetaFunction

open Finset

/-- Primes below the cutoff at which the quadratic character is nontrivial. -/
abbrev smallNonsplitPrimes (d : ℕ) [Fact d.Prime] (x₁ : ℝ) : Finset ℕ :=
  {p ∈ range ⌈x₁⌉₊ | Nat.Prime p ∧ chiK d p ≠ 1}

/-- The level residue is one or minus one modulo the number of lifts. -/
abbrev IsPlusMinusOneModLifts (m p : ℕ) : Prop := m ∣ p - 1 ∨ m ∣ p + 1

/-- The exponent pays for transferring a local lattice through the lifts. -/
abbrev transferExponent (logLifts f terminalRank : ℕ) : ℕ :=
  logLifts * f * (terminalRank + logLifts)

/-- The exponent charged for collisions in all lifts. -/
abbrev collisionExponent (p m f a : ℕ) : ℕ := ⌈(m * (2 * f * a / p) : ℝ)⌉₊

/-- At an inert prime, exceptionality is determined by the lift residue
and by the parity and size of the order of its place class. -/
abbrev IsExceptional (d : ℕ) [Fact d.Prime] (p m order : ℕ) : Prop :=
  chiK d p = -1 ∧ ¬IsPlusMinusOneModLifts m p ∧ Odd order ∧ order ≤ p.clog m

end ThetaFunction

namespace ThetaFunction

open Finset

/-- The glued pair uses the first or second weight according to the chosen place. -/
abbrev gluedPairLiftWeightSum {Φ : Type} [Fintype Φ]
    (w : ℕ → Φ → ℕ) (first : Φ → Prop) [DecidablePred first] (i : ℕ) : ℕ :=
  ∑ τ, if first τ then w (2 * i + 1) τ else w (2 * i + 2) τ

/-- At one place the glued exponent and the direct Fourier costs add. -/
abbrev gluedAndDirectLiftLossAt (glued : ℕ) (direct : ℝ) : ℝ := (glued : ℝ) + direct

/-- Take the supremum of the glued exponent over allowed places, retaining
the common direct Fourier cost. -/
abbrev gluedAndDirectLiftLoss {I : Type} (glued : I → ℕ) (direct : ℝ) : ℝ :=
  (↑(sSup (Set.range glued)) : ℝ) + direct

end ThetaFunction

open Finset Real in
/-- Bounding each logarithm by the cutoff gives a bound by the number of terms times the cutoff,
with one additional term at `N`. -/
lemma Finset.sum_log_union_singleton_le_of_subset_range {S : Finset ℕ} {x : ℝ} {N : ℕ}
    (hx : 0 ≤ x) (hS : S ⊆ range ⌈x⌉₊) :
    ∑ p ∈ S ∪ {N}, log p ≤ ⌈x⌉₊ * x + log N := by
  have h_term : ∀ p ∈ S, log p ≤ x := fun p hp ↦
    (log_le_self p.cast_nonneg).trans (Nat.lt_ceil.1 (mem_range.1 (hS hp))).le
  have h_card : #S ≤ ⌈x⌉₊ := (card_le_card hS).trans_eq (card_range _)
  calc ∑ p ∈ S ∪ {N}, log p ≤ ∑ p ∈ S, log p + log N := by
        rw [← sum_singleton (fun p : ℕ ↦ log p) N, ← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun p _ ↦ log_natCast_nonneg p)
    _ ≤ ⌈x⌉₊ * x + log N := by grw [sum_le_card_nsmul _ _ _ h_term, nsmul_eq_mul, h_card]

end
