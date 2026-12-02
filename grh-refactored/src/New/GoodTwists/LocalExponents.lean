module

public import Lib.Cyclotomic.Kolyvagin.OddSha -- shake: keep
public import New.GoodTwists.LiftRepresentations.SelmerHypotheses
public import New.GoodTwists.Statement
public import New.AutomorphicForm.ClassCounts.ClassNumberBounds

/-!
# Primewise exponents and their sums for the good twists

Each prime has an allowance for inverse L-value ratios, an allowance for
clearing projections to lifted forms, and an allowance for main-pair line
pairings. The finite sums are estimated before comparison with the global budgets.
-/

@[expose] public section

open New Selmer Submodule Data GaloisRep Polynomial Multiset Finset Real

namespace New.Selmer

variable {P : Parameters}

/-- The negligible number `e'_ℓ = (4 f + 3) r v_ℓ(D.chosenGroupOrder) + 2 ^ (-ℓ)` that bounds the
Selmer groups, the ramification and the valuations of the `L`-values of a good twist. The integer
`New.Data.chosenGroupOrder` is the order of the product of `GL (D.r * D.t)` over the residue fields
at the chosen places. -/
noncomputable def twistError (ℓ : ℕ) (D : Data P) : NNReal :=
  (4 * D.f + 3) * D.r * padicValNat ℓ D.chosenGroupOrder + (1 / 2) ^ ℓ

variable (D : Data P) (ℓ : ℕ)

/-- The unit at `p` of the bound on the loss of a lift, for the data `D`:
`10⁶ (m/k) (natB v_p(M) + crystallineLoss halfGap natB p)`, where `v_p` is the `p`-adic valuation
and `M = D.M` is the product of the two level primes. -/
noncomputable def defectBound (p : ℕ) : NNReal :=
  10 ^ 6 * (D.m / D.k * (D.natB * padicValNat p D.M + crystallineLoss D.halfGap D.natB p))

open scoped Classical in
/-- A positive integer, at most `2 ^ (4 (N + t + 3) ^ 27) h_E` for the conductor `N` and the class
number `h_E`, whose valuation in large coefficient rings bounds, for each `0 < e < t`, the length of
the odd classes (`shaOdd`) in `(O/ℓ^ν)(-e)`, and for `e = 0` the length of the unramified
homomorphisms. -/
noncomputable def oddClassBound : ℕ :=
  Nat.find (exists_length_shaOdd_le D.cyclotomicConductor D.t D.E D.algebraMap_mem_cycloField)

/-- The number `loc_ℓ = 4 f defect_ℓ`: a bound, per unit of rank, for the local defect above `ℓ`.
Here `f = D.f` is the number of infinite places of `E`, and `defect_ℓ = defectBound D ℓ` is an
explicit number that depends only on `D` and `ℓ`. -/
noncomputable def localDefectBound : NNReal := 4 * D.f * defectBound D ℓ

/-- The error term `e_ℓ`, with crude constants. Its four terms pay for the class group and the odd
classes, the places above `p₀ p₁` (the principal level `D.M`), the idempotent and the automorphisms,
and the congruences between the characters `O(-e)`. Here `D.f` is the number of infinite places of
`E`, `D.halfGap = D.r ^ 8`, and `D.chosenGroupOrder` is the product of the orders of
`GL (D.r * D.t)` over the residue fields at the chosen places above `p₀` and `p₁`. -/
noncomputable def denominatorError : ℕ :=
  D.t * padicValNat ℓ (oddClassBound D) + 8 * D.f * D.t * padicValNat ℓ D.chosenGroupOrder +
    2 * padicValNat ℓ D.chosenGroupOrder +
    ((4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap) * padicValNat ℓ D.chosenGroupOrder

/-- The clearing bound `β_ℓ = loc_ℓ + (1 + 2 t) e'_ℓ + e_ℓ + v_ℓ(N)` per unit of rank of a main
summand at `ℓ`, where `N = D.chosenGroupOrder`. Here `loc_ℓ = localDefectBound D ℓ` bounds the local
defect, `e'_ℓ = twistError ℓ D` is the number `(4 f + 3) r v_ℓ(N) + 2 ^ (-ℓ)` allowed for the Selmer
length and for the ramification of a twist, and `e_ℓ` is the error term `denominatorError`. -/
noncomputable def clearingBound : NNReal :=
  localDefectBound D ℓ + (1 + 2 * D.t) * twistError ℓ D + denominatorError D ℓ +
    padicValNat ℓ D.chosenGroupOrder

open scoped Classical in
/-- The odd-class bound `oddClassBound D` satisfies `oddClassBound D ≠ 0`. -/
lemma oddClassBound_ne_zero : oddClassBound D ≠ 0 :=
  (Nat.find_spec (exists_length_shaOdd_le D.cyclotomicConductor D.t D.E D.algebraMap_mem_cycloField)).1

open scoped Classical in
/-- The least bound for the odd classes is at most `2 ^ (4 (N + t + 3) ^ 27)` times the class
number of `E`, where `N` is the conductor of the cyclotomic field that contains `E`. -/
lemma oddClassBound_le : oddClassBound D ≤
    2 ^ (4 * (D.cyclotomicConductor + D.t + 3) ^ 27) * NumberField.classNumber D.E := by
  obtain ⟨-, h_size, -⟩ :=
    (Nat.find_spec (exists_length_shaOdd_le D.cyclotomicConductor D.t D.E D.algebraMap_mem_cycloField))
  exact h_size

end New.Selmer

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- The logarithmic allowance for an inverse ratio at the prime `ℓ`. -/
noncomputable def regularRatioLogBound (ℓ : ℕ) : ℝ := twistError ℓ D * log ℓ

/-- The logarithmic allowance for clearing a projection at the prime `ℓ`. -/
noncomputable def regularProjectionLogBound (ℓ : ℕ) : ℝ := clearingBound D ℓ * log ℓ

/-- The allowance for a main-pair projection pairing includes the valuation of the rank-one
class number. -/
noncomputable def regularDenominatorBound (ℓ : ℕ) : ℝ :=
  ((clearingBound D ℓ : ℝ) +
    padicValNat ℓ (Nat.card (StdClasses (n := Unit) D.chosenLevel))) * log ℓ

lemma regularDenominatorBound_eq_add (ℓ : ℕ) :
    D.regularDenominatorBound ℓ = D.regularProjectionLogBound ℓ +
      padicValNat ℓ (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log ℓ :=
  add_mul _ _ _

/-- The group-order contribution to the inverse ratios, plus the sum of the geometric losses. -/
noncomputable def regularRatioLogSumBound : ℝ :=
  (4 * D.f + 3) * D.r * log D.chosenGroupOrder + 2

/-- The sum of the local-defect, group-order, odd-class and geometric allowances. -/
noncomputable def regularProjectionLogSumBound : ℝ :=
  let a : ℝ := (1 + 2 * D.t) * (4 * D.f + 3) * D.r + 8 * D.f * D.t + 3 +
    (4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap
  4 * 10 ^ 6 * 27 * (D.f * ((D.m : ℝ) / D.k) * D.b * D.logB) +
    a * log D.chosenGroupOrder +
    D.t * (4 * (D.cyclotomicConductor + D.t + 3) ^ 27 * log 2 + D.x ^ 30) + (1 + 2 * D.t) * 2

/-- The sum of the main-pair allowances includes the logarithmic rank-one class-number bound. -/
noncomputable def regularDenominatorLogSumBound : ℝ := D.regularProjectionLogSumBound + D.x ^ 30

end New.Data

/-- Summed over a finite set `T` of primes `p` with weights `log p`, the `p`-adic valuations of a
natural number `a` are at most `log b` for every natural number `b ≥ a`. -/
lemma New.Selmer.sum_padicValNat_mul_log_le (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) {a b : ℕ}
    (hab : a ≤ b) : ∑ p ∈ T, (padicValNat p a : ℝ) * log p ≤ log b :=
  calc ∑ p ∈ T, (padicValNat p a : ℝ) * log p = ∑ p ∈ T, a.factorization p * log p :=
      sum_congr rfl fun p hp ↦ by rw [a.factorization_def (hT p hp)]
    _ ≤ ∑ p ∈ T ∪ a.factorization.support, a.factorization p * log p := by
      grw [← T.subset_union_left]
    _ = log a := by
      rw [log_nat_eq_sum_factorization,
        Finsupp.sum_of_support_subset _ subset_union_right _ (by simp)]
    _ ≤ log b := by
      rw [← log_of_nat_eq_posLog, ← log_of_nat_eq_posLog]
      exact posLog_le_posLog (by linarith [a.cast_nonneg (α := ℝ)]) (Nat.cast_le.2 hab)

lemma New.Selmer.sum_half_pow_mul_log_le (T : Finset ℕ) :
    ∑ l ∈ T, (1 / 2 : ℝ) ^ l * log l ≤ 2 :=
  calc ∑ l ∈ T, (1 / 2 : ℝ) ^ l * log l ≤ ∑ l ∈ T, l * (1 / 2 : ℝ) ^ l :=
      sum_le_sum fun l _ ↦ by grw [log_le_self l.cast_nonneg, mul_comm]
    _ ≤ 1 / 2 / (1 - 1 / 2) ^ 2 :=
      sum_le_hasSum T (by simp) (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num))
    _ = 2 := by norm_num

private lemma sum_mul_log_le_of_weighted_add (T : Finset ℕ) {f g : ℕ → ℝ}
    {a b c d : ℝ} (ha : ∑ p ∈ T, f p * log p ≤ a) (hb : ∑ p ∈ T, g p * log p ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∑ p ∈ T, (c * f p + d * g p) * log p ≤ c * a + d * b := by
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left ha hc) (mul_le_mul_of_nonneg_left hb hd)

/-- Let `natB` be the weight `b` of the data `D` as a natural number, and `halfGap = r ^ 8`. The
product of the natural numbers `k` with `natB - 30 halfGap³ < k ≤ natB + 30 halfGap³` (truncated
subtraction), which enters the crystalline loss `crystallineLoss`, is at most
`(natB + 30 halfGap³) ^ (60 halfGap³)`. -/
lemma New.Selmer.prod_Ioc_natB_le_pow {P : Parameters} (D : Data P) :
    ∏ k ∈ Finset.Ioc (D.natB - 30 * D.halfGap ^ 3) (D.natB + 30 * D.halfGap ^ 3), k ≤
      (D.natB + 30 * D.halfGap ^ 3) ^ (60 * D.halfGap ^ 3) := by
  have h_pos : 0 < D.halfGap := Nat.zero_lt_of_lt D.k_add_t_add_one_le_halfGap
  set hCube : ℕ := D.halfGap ^ 3
  have h_card : #(Finset.Ioc (D.natB - 30 * hCube) (D.natB + 30 * hCube)) ≤ 60 * hCube := by
    rw [Nat.card_Ioc]
    omega
  calc _ ≤ (D.natB + 30 * hCube) ^ #(Finset.Ioc (D.natB - 30 * hCube) (D.natB + 30 * hCube)) :=
      prod_le_pow_card _ _ _ fun k hk ↦ (Finset.mem_Ioc.1 hk).2
    _ ≤ (D.natB + 30 * hCube) ^ (60 * hCube) := Nat.pow_le_pow_right (by positivity) h_card

/-- Let `m` be the number of lifts, `r` the rank of the target, `k = r + 1 - m` the rank of the
source, `b = D.natB` the weight as a natural number, `h = D.halfGap = r ^ 8`, and `M = D.M` the
product of the two level primes. The local loss `defectBound D p` is
`10⁶ (m / k) (b v_p(M) + v_p((2 b)! Π ^ h³))`, where `v_p` is the `p`-adic valuation and `Π` is the
product of the positive integers in `(b - 30 h³, b + 30 h³]`. Summed over any finite set `T` of
primes `p` with weights `log p`, these losses are at most
`10⁶ (m / k) (b log M + log ((2 b)! (b + 30 h³) ^ (60 h⁶)))`. -/
lemma New.Selmer.sum_defectBound_mul_log_le {P : Parameters} (D : Data P) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, (defectBound D p : ℝ) * log p ≤
      10 ^ 6 * ((D.m : ℝ) / D.k) * (D.natB * log D.M +
        log ((2 * D.natB).factorial *
          ((D.natB + 30 * D.halfGap ^ 3) ^ (60 * D.halfGap ^ 3)) ^ D.halfGap ^ 3 : ℕ)) := by
  -- `defectBound` is a combination of two valuations; bound each weighted sum by a logarithm
  set hCube : ℕ := D.halfGap ^ 3
  let N : ℕ := (2 * D.natB).factorial *
    (∏ k ∈ Finset.Ioc (D.natB - 30 * hCube) (D.natB + 30 * hCube), k) ^ hCube
  have hN : N ≤ (2 * D.natB).factorial * ((D.natB + 30 * hCube) ^ (60 * hCube)) ^ hCube :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (prod_Ioc_natB_le_pow D) _)
  calc
    _ = (10 ^ 6 * ((D.m : ℝ) / D.k)) *
        ∑ p ∈ T, ((D.natB : ℝ) * padicValNat p D.M + padicValNat p N) * log p := by
      rw [mul_sum]
      refine sum_congr rfl fun p _ ↦ ?_
      push_cast [defectBound, crystallineLoss, N, hCube]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      simpa only [one_mul] using sum_mul_log_le_of_weighted_add T
        (sum_padicValNat_mul_log_le T hT (a := D.M) le_rfl)
        (sum_padicValNat_mul_log_le T hT hN)
        (c := D.natB) (d := 1) (by positivity) zero_le_one) (by positivity)

/-- The tame and crystalline contributions have total logarithm at most `27 b log b`. -/
private lemma log_defectProduct_le {P : Parameters} (D : Data P) :
    D.natB * log D.M + log ((2 * D.natB).factorial *
      ((D.natB + 30 * D.halfGap ^ 3) ^ (60 * D.halfGap ^ 3)) ^ D.halfGap ^ 3 : ℕ) ≤
        27 * D.b * D.logB := by
  have h_two : (2 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have h_b : 0 < D.b := exp_pos _
  have h_natB : 0 < D.natB := Nat.cast_pos.1 (D.cast_natB.symm ▸ h_b)
  have h_logb : log D.b = D.logB := Real.log_exp _
  have h_log_nonneg : 0 ≤ D.logB := by
    rw [← h_logb]
    exact log_nonneg (by linarith)
  have h_width : (30 : ℝ) * D.halfGap ^ 3 ≤ D.b := D.le_of_hasLogBound
  have h_window : (D.natB : ℝ) + 30 * D.halfGap ^ 3 ≤ 2 * D.b := by
    rw [D.cast_natB]
    linarith
  have h_count : (120 : ℝ) * D.halfGap ^ 6 ≤ D.b := D.le_of_hasLogBound
  have h_log_two : log (2 * D.b) ≤ 2 * D.logB := by
    rw [log_mul (by norm_num) h_b.ne', h_logb]
    linarith [(log_le_log (by norm_num) h_two).trans_eq h_logb]
  have h_M : log D.M ≤ 22 * D.logB := by
    have hm : 0 < (D.M : ℝ) := (pow_pos h_b 20).trans_le D.M_mem_Icc.1
    simpa only [log_pow, h_logb, Nat.cast_ofNat] using log_le_log hm D.M_mem_Icc.2
  have h_fact : log ((2 * D.natB).factorial : ℕ) ≤ 4 * D.b * D.logB := by
    have hfac := log_le_log (Nat.cast_pos.2 (Nat.factorial_pos (2 * D.natB)))
      (Nat.cast_le.2 (Nat.factorial_le_pow (2 * D.natB)) : (_ : ℝ) ≤ _)
    push_cast at hfac
    rw [log_pow] at hfac
    push_cast at hfac
    rw [D.cast_natB] at hfac
    have h_mul := mul_le_mul_of_nonneg_left h_log_two (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h_b.le)
    exact hfac.trans (by linarith only [h_mul])
  have h_prod : log ((((D.natB + 30 * D.halfGap ^ 3) ^ (60 * D.halfGap ^ 3)) ^
      D.halfGap ^ 3 : ℕ) : ℝ) ≤ D.b * D.logB := by
    have h_log := (log_le_log (by positivity) h_window).trans h_log_two
    push_cast
    rw [log_pow, log_pow]
    push_cast
    calc
      _ ≤ (D.halfGap : ℝ) ^ 3 * (60 * D.halfGap ^ 3 * (2 * D.logB)) := by gcongr
      _ = (120 * D.halfGap ^ 6) * D.logB := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h_count h_log_nonneg
  rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.2 (by positivity)), D.cast_natB]
  nlinarith [mul_le_mul_of_nonneg_left h_M h_b.le]

/-- The weighted local losses satisfy
`∑ p ∈ T, localDefectBound D p * log p ≤ 4 · 10⁶ · 27 f (m/k) b log b`. -/
private lemma sum_localDefectBound_mul_log_le_27 {P : Parameters} (D : Data P) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, (localDefectBound D p : ℝ) * log p ≤
      4 * 10 ^ 6 * 27 * (D.f * ((D.m : ℝ) / D.k) * D.b * D.logB) := by
  calc
    _ = 4 * D.f * (∑ p ∈ T, (defectBound D p : ℝ) * log p) := by
      simp [localDefectBound, mul_sum, mul_assoc]
    _ ≤ 4 * D.f * (10 ^ 6 * ((D.m : ℝ) / D.k) * (27 * D.b * D.logB)) := by
      grw [sum_defectBound_mul_log_le D T hT, log_defectProduct_le D]
    _ = _ := by ring

/-- **Bound for the local loss.** The numbers `localDefectBound D p = 4 f · defectBound D p` have
`∑ localDefectBound D p · log p ≤ 4 · 10⁶ e¹⁸⁰ f (m / k) b log b` over every finite set `T` of
primes. Here `f` is the number of infinite places of `D.E`, `m` the number of lifts, `k = r + 1 - m`
the rank of the source, `b = exp D.logB` the weight, and `defectBound D p` is `10⁶ (m / k)` times a
sum of `p`-adic valuations of integers attached to `D`. -/
lemma New.Selmer.sum_localDefectBound_mul_log_le {P : Parameters} (D : Data P) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, (localDefectBound D p : ℝ) * log p ≤
      4 * 10 ^ 6 * exp 180 * (D.f * ((D.m : ℝ) / D.k) * D.b * D.logB) := by
  have h27 : (27 : ℝ) ≤ exp 180 := by linarith [add_one_le_exp 180]
  have h_logB : 0 < D.logB := Data.HasLogBound.pos D
  exact (sum_localDefectBound_mul_log_le_27 D T hT).trans (by grw [h27])

/-- The odd-class bound has logarithm at most `4 (N + t + 3)²⁷ log 2 + x³⁰`. -/
private lemma log_oddClassBound_le {P : Parameters} (D : Data P) :
    log (oddClassBound D) ≤ 4 * (D.cyclotomicConductor + D.t + 3) ^ 27 * log 2 + D.x ^ 30 :=
  calc
    _ ≤ log (2 ^ (4 * (D.cyclotomicConductor + D.t + 3) ^ 27) * NumberField.classNumber D.E : ℕ) := by
      rw [← log_of_nat_eq_posLog, ← log_of_nat_eq_posLog]
      exact posLog_le_posLog (by linarith [Nat.cast_nonneg (α := ℝ) (oddClassBound D)])
        (Nat.cast_le.2 (oddClassBound_le D))
    _ = 4 * (D.cyclotomicConductor + D.t + 3) ^ 27 * log 2 + log (NumberField.classNumber D.E) := by
      push_cast
      rw [log_mul (by positivity) (mod_cast NumberField.classNumber_ne_zero D.E), log_pow]
      push_cast
      ring
    _ ≤ _ := by grw [D.log_classNumber_le]

/-- The sum of the logarithmic inverse-ratio bounds over any finite set of primes. -/
lemma New.Data.sum_regularRatioLogBound_le {P : Parameters} (D : Data P) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) : ∑ p ∈ T, D.regularRatioLogBound p ≤ D.regularRatioLogSumBound := by
  simpa [Data.regularRatioLogBound, Data.regularRatioLogSumBound, twistError] using
    sum_mul_log_le_of_weighted_add T
      (sum_padicValNat_mul_log_le T hT (a := D.chosenGroupOrder) le_rfl)
      (sum_half_pow_mul_log_le T) (c := (4 * D.f + 3) * D.r) (d := 1)
      (by positivity) zero_le_one

/-- The numerical parameter `x₁` bounds the sum allowed for the inverse ratios. -/
lemma New.Data.regularRatioLogSumBound_le_x₁ {P : Parameters} (D : Data P) :
    D.regularRatioLogSumBound ≤ D.x₁ := by
  unfold Data.regularRatioLogSumBound
  exact D.le_of_hasLogBound

/-- The rank-one class number satisfies `log (Nat.card (StdClasses _)) ≤ D.x ^ 30`. -/
private lemma log_card_stdClasses_le {P : Parameters} (D : Data P) :
    log (Nat.card (StdClasses (n := Unit) D.chosenLevel)) ≤ D.x ^ 30 :=
  (log_le_iff_le_exp (Nat.cast_pos.2 Nat.card_pos)).2
    (D.card_stdClasses_le_exp (D.principalLevel_le_chosenLevel (dvd_mul_right ..))
      (Fintype.card_unit.trans_le D.nat_le_of_hasLogBound))

/-- The logarithmic projection allowances sum to the bound without the rank-one class number. -/
lemma New.Data.sum_regularProjectionLogBound_le {P : Parameters} (D : Data P) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, D.regularProjectionLogBound p ≤ D.regularProjectionLogSumBound := by
  let a : ℝ := (1 + 2 * D.t) * (4 * D.f + 3) * D.r + 8 * D.f * D.t + 3 +
    (4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap
  have h_group := sum_padicValNat_mul_log_le T hT (a := D.chosenGroupOrder) le_rfl
  have h_odd := (sum_padicValNat_mul_log_le T hT (a := oddClassBound D) le_rfl).trans
    (log_oddClassBound_le D)
  calc
    _ = (∑ p ∈ T, (localDefectBound D p : ℝ) * log p) +
        a * (∑ p ∈ T, (padicValNat p D.chosenGroupOrder : ℝ) * log p) +
        D.t * (∑ p ∈ T, (padicValNat p (oddClassBound D) : ℝ) * log p) +
        (1 + 2 * D.t) * (∑ p ∈ T, (1 / 2 : ℝ) ^ p * log p) := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p _ ↦ ?_
      push_cast [Data.regularProjectionLogBound, clearingBound, denominatorError, twistError, a]
      ring
    _ ≤ 4 * 10 ^ 6 * 27 * (D.f * ((D.m : ℝ) / D.k) * D.b * D.logB) +
        a * log D.chosenGroupOrder +
        D.t * (4 * (D.cyclotomicConductor + D.t + 3) ^ 27 * log 2 + D.x ^ 30) +
        (1 + 2 * D.t) * 2 := by
      grw [sum_localDefectBound_mul_log_le_27 D T hT, h_group, h_odd, sum_half_pow_mul_log_le T]
    _ = D.regularProjectionLogSumBound := rfl

/-- The main-pair allowances add the logarithmic valuations of the rank-one class number. -/
lemma New.Data.sum_regularDenominatorBound_le {P : Parameters} (D : Data P) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, D.regularDenominatorBound p ≤ D.regularDenominatorLogSumBound := by
  let h₁ := Nat.card (StdClasses (n := Unit) D.chosenLevel)
  have h_classes := (sum_padicValNat_mul_log_le T hT (a := h₁) le_rfl).trans
    (log_card_stdClasses_le D)
  rw [Data.regularDenominatorLogSumBound]
  simp only [Data.regularDenominatorBound_eq_add, sum_add_distrib]
  exact add_le_add (D.sum_regularProjectionLogBound_le T hT) h_classes

/-- The numerical denominator budget bounds the sum allowed at the main pairs. -/
lemma New.Data.regularDenominatorLogSumBound_le_denominatorBudget {P : Parameters} (D : Data P) :
    D.regularDenominatorLogSumBound ≤ D.denominatorBudget := by
  let a : ℝ := (1 + 2 * D.t) * (4 * D.f + 3) * D.r + 8 * D.f * D.t + 3 +
    (4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap
  calc
    _ = 4 * 10 ^ 6 * 27 * (D.f * ((D.m : ℝ) / D.k) * D.b * D.logB) +
        a * log D.chosenGroupOrder +
        D.t * (4 * (D.cyclotomicConductor + D.t + 3) ^ 27 * log 2 + D.x ^ 30) +
        D.x ^ 30 + (1 + 2 * D.t) * 2 := by
      unfold Data.regularDenominatorLogSumBound Data.regularProjectionLogSumBound
      dsimp only [a]
      ring
    _ ≤ D.denominatorBudget := by
      dsimp [a]
      exact D.le_of_hasLogBound

/-- The numerical denominator budget also bounds the projection allowance. -/
lemma New.Data.regularProjectionLogSumBound_le_denominatorBudget {P : Parameters} (D : Data P) :
    D.regularProjectionLogSumBound ≤ D.denominatorBudget :=
  (le_add_of_nonneg_right (by positivity : 0 ≤ D.x ^ 30)).trans
    D.regularDenominatorLogSumBound_le_denominatorBudget
