module

public import New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation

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

namespace New.Data

open Finset Real

variable {P : Parameters} (D : Data P)

/-- The small nonsplit, nonexceptional primes congruent to `±1` modulo `m`. -/
def ordinaryPrimesModLifts : Finset ℕ := by
  classical
  exact D.smallNonsplitPrimes.filter fun p ↦ ¬D.IsExceptional p ∧ D.IsPlusMinusOneModLifts p

/-- The other small nonsplit, nonexceptional primes. -/
def ordinaryPrimesOffModLifts : Finset ℕ := by
  classical
  exact D.smallNonsplitPrimes.filter fun p ↦ ¬D.IsExceptional p ∧ ¬D.IsPlusMinusOneModLifts p

/-- The small nonsplit exceptional primes, which require the marked source module. -/
def exceptionalSmallPrimes : Finset ℕ := by
  classical
  exact D.smallNonsplitPrimes.filter D.IsExceptional

/-- Away from the level prime, a split prime or a prime above the cutoff has zero loss. -/
abbrev IsLossFreePrime (p : ℕ) : Prop := p ≠ D.N ∧ (chiK P.d p = 1 ∨ D.x₁ ≤ p)

/-- The cost on an ordinary small nonsplit prime is the collision loss and the diagram loss. -/
def ordinaryPrimeLoss (p : ℕ) : ℝ :=
  D.collisionLoss p + D.chainDiagramLoss p

/-- The neighbor and colength losses for the full mark at a chosen embedding over `p`.
The nonnegative part of the neighbor loss also covers the branch scaled by the collision exponent. -/
def fullMarkLoss (p : ℕ) [Fact p.Prime] [PadicPlace p] : ℝ :=
  max 0 (D.markedNeighborLoss (D.fullMark (p := p))) +
    D.markedColengthLoss (D.fullMark (p := p))

/-- The diagram loss and the uniform allowance for the neighbor and colength losses. -/
def exceptionalPrimeLoss (p : ℕ) [Fact p.Prime] : ℝ :=
  D.chainDiagramLoss p + sSup (insert 0 (Set.range fun ι : PadicPlace p ↦ @fullMarkLoss P D p _ ι))

open scoped Classical in
/-- The allowed loss is the indicated local cost at each kind of prime. -/
def allowedLoss (p : ℕ) : ℝ :=
  if hp : p ∈ D.smallNonsplitPrimes then
    if D.IsExceptional p then
      letI : Fact p.Prime := ⟨(mem_filter.1 hp).2.1⟩
      D.exceptionalPrimeLoss p
    else D.ordinaryPrimeLoss p
  else if p = D.N then D.levelPrimeLoss else 0

/-- The allowed loss at a small nonsplit prime with no mark. -/
lemma allowedLoss_eq_ordinary {p : ℕ} (hp : p ∈ D.smallNonsplitPrimes)
    (he : ¬D.IsExceptional p) : D.allowedLoss p = D.ordinaryPrimeLoss p := by
  simp [allowedLoss, hp, he]

/-- The allowed loss at an exceptional prime below the cutoff. -/
lemma allowedLoss_eq_exceptional {p : ℕ} [Fact p.Prime] (hp : p ∈ D.smallNonsplitPrimes)
    (he : D.IsExceptional p) : D.allowedLoss p = D.exceptionalPrimeLoss p := by
  simp [allowedLoss, hp, he]

/-- The allowed loss at the level prime. -/
lemma allowedLoss_at_levelPrime : D.allowedLoss D.N = D.levelPrimeLoss := by
  have h_split : chiK P.d D.N = 1 := Parameters.chiK_eq_one_of_modEq_one D.N_modEq_one
  have h_not : D.N ∉ D.smallNonsplitPrimes := by
    simp [smallNonsplitPrimes, h_split]
  simp [allowedLoss, h_not]

/-- Split and large primes away from the level prime have zero loss. -/
lemma allowedLoss_eq_zero {p : ℕ} (hp : D.IsLossFreePrime p) : D.allowedLoss p = 0 := by
  have h_not : p ∉ D.smallNonsplitPrimes := by
    simp only [mem_filter, mem_range, Nat.lt_ceil]
    exact fun ⟨h_lt, _, h_nonsplit⟩ ↦ hp.2.elim h_nonsplit h_lt.not_ge
  simp [allowedLoss, h_not, hp.1]

/-- The error is zero off the small nonsplit primes and the level prime. -/
lemma divisibilityError_eq_zero {p : ℕ} (hN : p ≠ D.N) (hp : chiK P.d p = 1 ∨ D.x₁ ≤ p) :
    D.allowedLoss p = 0 := D.allowedLoss_eq_zero ⟨hN, hp⟩

/-- The integer `g_p = ⌊gain_p - err_p⌋`. -/
def gainExponent (p : ℕ) : ℤ := ⌊D.gain p - D.allowedLoss p⌋

/-- The collision and diagram losses on the full source diagrams are nonnegative. -/
lemma ordinaryPrimeLoss_nonneg (p : ℕ) [Fact p.Prime] : 0 ≤ D.ordinaryPrimeLoss p := by
  have h_coll : 0 ≤ D.collisionLoss p := by
    unfold collisionLoss collisionSum
    exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun τ _ ↦ tsum_nonneg fun e ↦ by
      split <;> positivity)
  exact add_nonneg h_coll (D.chainDiagramLoss_nonneg p)

private lemma fullMarkLoss_le {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp : D.IsSmallNonsplit p) (he : D.IsExceptional p) :
    D.fullMarkLoss p ≤ 17 * D.f * D.a / p := by
  have hΛ := (D.fullMark_spec hp.1 he).toIsMarked
  have h_psize : D.HasLogUpper p D.logX₁ :=
    D.hasLogUpper_of_le_of_nonneg hp.1.le p.cast_nonneg
  have h_m : (p : ℝ) / D.m ≤ D.f * D.a := D.le_of_hasLogBound
  have h_col : D.markedColengthLoss (D.fullMark (p := p)) ≤ 15 * D.f * D.a / p := calc
    _ ≤ (14 * D.f * D.a + (p : ℝ) / D.m) / p := hΛ.markedColengthLoss_le
    _ ≤ _ := by
      rw [show (15 * D.f * D.a : ℝ) = 14 * D.f * D.a + D.f * D.a by ring]
      gcongr
  have h_neighbor : max 0 (D.markedNeighborLoss (D.fullMark (p := p))) ≤ 2 * D.f * D.a / p :=
    max_le (by positivity) hΛ.markedNeighborLoss_le
  exact (add_le_add h_neighbor h_col).trans_eq (by ring)

private lemma fullMarkLoss_upper_bound {p : ℕ} [Fact p.Prime]
    (hp : D.IsSmallNonsplit p) (he : D.IsExceptional p) :
    (17 * D.f * D.a / (p : ℝ)) ∈
      upperBounds (insert 0 (Set.range fun ι : PadicPlace p ↦ @fullMarkLoss P D p _ ι)) := by
  rintro _ (rfl | ⟨ι, rfl⟩)
  · positivity
  · let : PadicPlace p := ι
    exact D.fullMarkLoss_le hp he

private lemma fullMarkLoss_le_sSup {p : ℕ} [Fact p.Prime] [ι : PadicPlace p]
    (hp : D.IsSmallNonsplit p) (he : D.IsExceptional p) :
    D.fullMarkLoss p ≤ sSup (insert 0 (Set.range fun κ : PadicPlace p ↦ @fullMarkLoss P D p _ κ)) :=
  le_csSup ⟨_, D.fullMarkLoss_upper_bound hp he⟩ (Set.mem_insert_of_mem _ (Set.mem_range_self ι))

/-- The diagram and marked neighbor losses bound the lift on the marked source module. -/
lemma markedGaugeLoss_le_exceptionalPrimeLoss {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp : D.IsSmallNonsplit p) (he : D.IsExceptional p) :
    D.chainDiagramLoss p + max 0 (D.markedNeighborLoss (D.fullMark (p := p))) ≤
      D.exceptionalPrimeLoss p := by
  have h_col : 0 ≤ D.markedColengthLoss (D.fullMark (p := p)) := by
    unfold markedColengthLoss
    positivity
  have h_full : max 0 (D.markedNeighborLoss (D.fullMark (p := p))) ≤ D.fullMarkLoss p :=
    le_add_of_nonneg_right h_col
  exact add_le_add le_rfl (h_full.trans (D.fullMarkLoss_le_sSup hp he))

/-- The allowed exceptional-prime loss also bounds the colength per source dimension. -/
lemma markedColengthLoss_le_exceptionalPrimeLoss {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp : D.IsSmallNonsplit p) (he : D.IsExceptional p) :
    D.markedColengthLoss (D.fullMark (p := p)) ≤ D.exceptionalPrimeLoss p := by
  have h_full : D.markedColengthLoss (D.fullMark (p := p)) ≤ D.fullMarkLoss p := by
    exact le_add_of_nonneg_left (le_max_left _ _)
  unfold exceptionalPrimeLoss
  exact (h_full.trans (D.fullMarkLoss_le_sSup hp he)).trans
    (le_add_of_nonneg_left (D.chainDiagramLoss_nonneg p))

/-- The exceptional loss is at most `22 f a / p`. -/
lemma exceptionalPrimeLoss_le {p : ℕ} [Fact p.Prime]
    (hp : D.IsSmallNonsplit p) (he : D.IsExceptional p) :
    D.exceptionalPrimeLoss p ≤ 22 * D.f * D.a / p := by
  have h_sup : sSup (insert 0 (Set.range fun ι : PadicPlace p ↦ @fullMarkLoss P D p _ ι)) ≤
      17 * D.f * D.a / p :=
    csSup_le (Set.insert_nonempty _ _) (D.fullMarkLoss_upper_bound hp he)
  exact (add_le_add (D.chainDiagramLoss_le hp) h_sup).trans_eq (by ring)


/-- At an ordinary small prime congruent to `±1` modulo `m`, the collision bound retains a
factor of `m`. -/
lemma ordinaryPrimeLoss_le_modLifts {p : ℕ} [Fact p.Prime] (hp : D.IsSmallNonsplit p) :
    D.ordinaryPrimeLoss p ≤ 7 * D.m * D.f * D.a / p := by
  have h_collision : D.collisionLoss p ≤ 2 * D.m * D.f * D.a / p := by
    unfold collisionLoss
    grw [collisionSum_le (o := 1) (by grind [IsCollision, mem_positivePartnerExponents])]
    ring_nf
    rfl
  have h_diagram : D.chainDiagramLoss p ≤ 5 * D.m * D.f * D.a / p := calc
    _ ≤ 5 * D.f * D.a / (p : ℝ) := D.chainDiagramLoss_le hp
    _ ≤ 5 * (D.m : ℝ) * D.f * D.a / p := by
      have hm : (1 : ℝ) ≤ D.m := by exact_mod_cast (show 1 ≤ D.m from (le_trans (by decide : 1 ≤ 10000) D.ten_thousand_le_m))
      simpa using (show 5 * (1 : ℝ) * D.f * D.a / p ≤ _ from by gcongr)
  exact (add_le_add h_collision h_diagram).trans_eq (by ring)

/-- The absence of a short collision at the other ordinary small primes removes the factor
of `m` from their collision bound. -/
lemma ordinaryPrimeLoss_le_offModLifts {p : ℕ} [q : Fact p.Prime]
    (hp : D.IsSmallNonsplit p) (he : ¬D.IsExceptional p) (hm : ¬D.IsPlusMinusOneModLifts p) :
    D.ordinaryPrimeLoss p ≤ 7 * D.f * D.a / p := by
  have h_far {τ : D.Φ} {e : ℕ} (hc : D.IsCollision p ∅ τ e) : D.ceilLogLifts p + 1 ≤ e := by
    obtain ⟨h_ne, h_odd, h_dvd⟩ := hc.ne_and_odd_and_dvd
    grind [IsExceptional, chiK_cases, Odd.of_dvd_nat, Nat.le_of_dvd h_odd.pos h_dvd]
  have h_collision : D.collisionLoss p ≤ 2 * D.f * D.a / p := by
    unfold collisionLoss
    grw [collisionSum_le h_far, Nat.le_pow_clog q.1.one_lt D.m, ← ceilLogLifts]
    have hp_ne : p ≠ 0 := q.1.ne_zero
    simp [pow_succ, field]
  exact (add_le_add h_collision (D.chainDiagramLoss_le hp)).trans_eq (by ring)

private lemma sum_harmonic_cutoff_le :
    ∑ c ∈ Icc 1 ⌊D.x₁⌋₊, (c : ℝ)⁻¹ ≤ 1 + D.logX₁ := by
  simpa [harmonic_eq_sum_Icc] using harmonic_floor_le_one_add_log D.x₁ D.le_of_hasLogBound

private lemma sum_loss_le_of_le_div (U : Finset ℕ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ p ∈ U, p.Prime ∧ (p : ℝ) < D.x₁ ∧ D.allowedLoss p ≤ A / p) :
    ∑ p ∈ U, D.allowedLoss p * log p ≤ A * D.logX₁ * (1 + D.logX₁) := by
  have h_logX₁ : 0 ≤ D.logX₁ := (HasLogBound.pos D).le
  have h_sub : U ⊆ Icc 1 ⌊D.x₁⌋₊ := fun p hp ↦
    mem_Icc.2 ⟨(h p hp).1.pos, Nat.le_floor (h p hp).2.1.le⟩
  calc ∑ p ∈ U, D.allowedLoss p * log p
    _ ≤ ∑ p ∈ U, A * D.logX₁ * (p : ℝ)⁻¹ := by
      refine sum_le_sum fun p hp ↦ ?_
      have h_p : (0 : ℝ) < p := Nat.cast_pos.2 (h p hp).1.pos
      have h_log : log p ≤ D.logX₁ := by
        simpa only [log_exp] using Real.log_le_log h_p (h p hp).2.1.le
      calc
        _ ≤ (A / p) * log p := mul_le_mul_of_nonneg_right (h p hp).2.2 (log_natCast_nonneg _)
        _ ≤ (A / p) * D.logX₁ := by gcongr
        _ = _ := by ring
    _ ≤ ∑ p ∈ Icc 1 ⌊D.x₁⌋₊, A * D.logX₁ * (p : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg h_sub fun _ _ _ ↦ by positivity
    _ = A * D.logX₁ * ∑ p ∈ Icc 1 ⌊D.x₁⌋₊, (p : ℝ)⁻¹ := by rw [mul_sum]
    _ ≤ _ := by gcongr; exact D.sum_harmonic_cutoff_le

/-- Ordinary primes off the two congruence classes contribute one harmonic sum. -/
lemma sum_ordinaryOffModLiftsLoss_mul_log_le (U : Finset ℕ)
    (hU : U ⊆ D.ordinaryPrimesOffModLifts) :
    ∑ p ∈ U, D.allowedLoss p * log p ≤ 7 * D.f * D.a * D.logX₁ * (1 + D.logX₁) := by
  classical
  apply D.sum_loss_le_of_le_div U (by positivity)
  intro p hp
  obtain ⟨hm, he, hmod⟩ := mem_filter.1 (hU hp)
  let : Fact p.Prime := ⟨(mem_filter.1 hm).2.1⟩
  have hsmall := mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hm
  exact ⟨Fact.out, hsmall.1, (D.allowedLoss_eq_ordinary hm he).le.trans
    (D.ordinaryPrimeLoss_le_offModLifts hsmall he hmod)⟩

/-- The marked-source contribution at small exceptional primes also costs one harmonic sum. -/
lemma sum_exceptionalLoss_mul_log_le (U : Finset ℕ)
    (hU : U ⊆ D.exceptionalSmallPrimes) :
    ∑ p ∈ U, D.allowedLoss p * log p ≤ 22 * D.f * D.a * D.logX₁ * (1 + D.logX₁) := by
  classical
  apply D.sum_loss_le_of_le_div U (by positivity)
  intro p hp
  obtain ⟨hm, he⟩ := mem_filter.1 (hU hp)
  let : Fact p.Prime := ⟨(mem_filter.1 hm).2.1⟩
  have hsmall := mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hm
  exact ⟨Fact.out, hsmall.1, (D.allowedLoss_eq_exceptional hm he).le.trans
    (D.exceptionalPrimeLoss_le hsmall he)⟩

/-- For the congruence classes `±1`, use the quotient `c` with `p = m c ± 1` in the harmonic
sum. Each quotient has two slots. -/
lemma sum_ordinaryModLiftsLoss_mul_log_le (U : Finset ℕ)
    (hU : U ⊆ D.ordinaryPrimesModLifts) :
    ∑ p ∈ U, D.allowedLoss p * log p ≤ 28 * D.f * D.a * D.logX₁ * (1 + D.logX₁) := by
  classical
  let T : ℝ := 14 * D.f * D.a * D.logX₁
  let J : Finset (ℕ × Bool) := Icc 1 ⌊D.x₁⌋₊ ×ˢ univ
  let served (u : ℕ × Bool) : ℕ := if u.2 then D.m * u.1 + 1 else D.m * u.1 - 1
  have h_logX₁ : 0 ≤ D.logX₁ := (HasLogBound.pos D).le
  have hT : 0 ≤ T := by positivity
  have h_term (p : ℕ) (hp : p ∈ U) :
      D.allowedLoss p * log p ≤ ∑ u ∈ J with served u = p, T / u.1 := by
    obtain ⟨hm, he, hmod⟩ := mem_filter.1 (hU hp)
    let h_prime : Fact p.Prime := ⟨(mem_filter.1 hm).2.1⟩
    have hsmall := mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hm
    obtain ⟨hc_pos, hc_le, h_factor, h_slot⟩ := D.liftQuotient_spec h_prime.1.two_le hmod
    let c := D.liftQuotient p
    have h_p : (0 : ℝ) < p := Nat.cast_pos.2 h_prime.1.pos
    have h_log : log p ≤ D.logX₁ := by
      simpa only [log_exp] using Real.log_le_log h_p hsmall.1.le
    have h_c : c ∈ Icc 1 ⌊D.x₁⌋₊ := mem_Icc.2 ⟨hc_pos, hc_le.trans (Nat.le_floor hsmall.1.le)⟩
    obtain ⟨b, hb⟩ : ∃ b : Bool, served (c, b) = p := by
      rcases h_slot with h | h
      · exact ⟨false, by simpa [served] using h⟩
      · exact ⟨true, by simpa [served] using h⟩
    have h_fc : (D.m : ℝ) ≤ 2 * p / c := calc
      _ ≤ (↑(2 * p / c) : ℝ) := Nat.cast_le.2 h_factor
      _ ≤ (↑(2 * p) : ℝ) / c := Nat.cast_div_le
      _ = _ := by push_cast; ring
    have h_local := (D.allowedLoss_eq_ordinary hm he).le.trans (D.ordinaryPrimeLoss_le_modLifts hsmall)
    calc D.allowedLoss p * log p
      _ ≤ (7 * D.m * D.f * D.a / p) * D.logX₁ := by
        exact (mul_le_mul_of_nonneg_right h_local (log_natCast_nonneg _)).trans (by gcongr)
      _ ≤ (7 * (2 * p / c) * D.f * D.a / p) * D.logX₁ := by gcongr
      _ = T / c := by unfold T; field_simp; ring
      _ ≤ _ := single_le_sum (f := fun u : ℕ × Bool ↦ T / u.1) (a := (c, b))
        (fun u _ ↦ div_nonneg hT (Nat.cast_nonneg u.1)) (by simp [J, h_c, hb])
  calc ∑ p ∈ U, D.allowedLoss p * log p
    _ ≤ ∑ u ∈ J, T / u.1 := by
      grw [sum_le_sum h_term, sum_fiberwise_eq_sum_filter, filter_subset]
    _ = T * (2 * ∑ c ∈ Icc 1 ⌊D.x₁⌋₊, (c : ℝ)⁻¹) := by
      simp [J, sum_product, division_def, ← mul_sum]
    _ ≤ T * (2 * (1 + D.logX₁)) := by gcongr; exact D.sum_harmonic_cutoff_le
    _ = _ := by unfold T; ring

/-- The sum over the level-prime part of a finite prime set. -/
lemma sum_allowedLoss_at_levelPrime_mul_log_le (U : Finset ℕ) :
    ∑ p ∈ U with p = D.N, D.allowedLoss p * log p ≤ 2 * D.m * D.f * D.b * log D.N := by
  classical
  by_cases hm : D.N ∈ U
  · rw [show U.filter (· = D.N) = {D.N} by ext p; simp +contextual [hm]]
    simpa only [sum_singleton, D.allowedLoss_at_levelPrime] using D.levelPrimeLoss_mul_log_le
  · rw [show U.filter (· = D.N) = ∅ from filter_eq_empty_iff.2 (fun ⦃p⦄ hp he ↦ hm (he ▸ hp)), sum_empty]
    have : 0 ≤ D.b := (HasLogBound.pos D).le
    positivity

/-- The level term and the three small-prime sums together fit in the error budget. -/
lemma sum_allowedLoss_mul_log_le (U : Finset ℕ) :
    ∑ p ∈ U, D.allowedLoss p * log p ≤ D.errorUnit := by
  classical
  let A := U.filter (· ∈ D.ordinaryPrimesModLifts)
  let B := U.filter (· ∈ D.ordinaryPrimesOffModLifts)
  let C := U.filter (· ∈ D.exceptionalSmallPrimes)
  let L := U.filter (· = D.N)
  have h_part :
      (∑ p ∈ U, D.allowedLoss p * log p) =
        (∑ p ∈ A, D.allowedLoss p * log p) + (∑ p ∈ B, D.allowedLoss p * log p) +
        (∑ p ∈ C, D.allowedLoss p * log p) + ∑ p ∈ L, D.allowedLoss p * log p := by
    simp only [A, B, C, L, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    by_cases hN : p = D.N
    · subst p
      have hsmall : D.N ∉ D.smallNonsplitPrimes := by
        simp [Parameters.chiK_eq_one_of_modEq_one D.N_modEq_one]
      simp [ordinaryPrimesModLifts, ordinaryPrimesOffModLifts, exceptionalSmallPrimes, hsmall]
    · by_cases hsmall : p ∈ D.smallNonsplitPrimes
      · by_cases he : D.IsExceptional p <;> by_cases hmod : D.IsPlusMinusOneModLifts p <;>
          simp [ordinaryPrimesModLifts, ordinaryPrimesOffModLifts, exceptionalSmallPrimes,
            hsmall, hN, he, hmod]
      · simp [ordinaryPrimesModLifts, ordinaryPrimesOffModLifts, exceptionalSmallPrimes,
          allowedLoss, hsmall, hN]
  have hA := D.sum_ordinaryModLiftsLoss_mul_log_le A (fun p hp ↦ (mem_filter.1 hp).2)
  have hB := D.sum_ordinaryOffModLiftsLoss_mul_log_le B (fun p hp ↦ (mem_filter.1 hp).2)
  have hC := D.sum_exceptionalLoss_mul_log_le C (fun p hp ↦ (mem_filter.1 hp).2)
  have hL := D.sum_allowedLoss_at_levelPrime_mul_log_le U
  rw [h_part]
  calc
    _ ≤ 57 * D.f * D.a * D.logX₁ * (1 + D.logX₁) +
        2 * D.m * D.f * D.b * log D.N :=
      (add_le_add (add_le_add (add_le_add hA hB) hC) hL).trans_eq (by ring)
    _ ≤ D.errorUnit := D.le_of_hasLogBound

end New.Data
