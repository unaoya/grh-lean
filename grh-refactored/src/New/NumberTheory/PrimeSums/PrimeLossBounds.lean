module

public import NumberTheory.CyclotomicTower.NumberTheory.Places.PlaceClasses
public import NumberTheory.CyclotomicTower.NumberTheory.Places.InducedPlaces
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import NumberTheory.NumberFields.General.NumberTheory.PadicAlgebraicClosure
public import NumberTheory.CyclotomicTower.NumberTheory.Field.PrimePartners
public import NumberTheory.NumberFields.General.Algebra.AdicCompletion
public import Mathlib.NumberTheory.Harmonic.Bounds
public import New.NumberTheory.PrimeSums.PrimeSumBounds
public import New.Setting.Sizes.ScaleAndTowerBounds

/-!
# Prime gains and loss bounds

The upper-bound estimates compare the jump and the gain at each prime and bound the total
allowed loss.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New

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

end New

section SizeEstimates

namespace New.Data

open Nat Finset Real

variable {P : Parameters} (D : Data P)

section

variable (p : ℕ)

/-- The natural number p satisfies p < x₁ and χ_K(p) ≠ 1; for prime p, this says that p is below
x₁ and inert or ramified in the quadratic field of the character χ_K = `NumberFields.chiK`. -/
abbrev IsSmallNonsplit : Prop := p < D.x₁ ∧ chiK P.d p ≠ 1

/-- The divisibility asked of the chain of m lifts at p: gain(p) = m(∑_τ s_p(a, τ) + k F(p)). The
sum runs over the a-places τ (`New.Data.aPlaces`, the infinite places of class 1 modulo q₀), s_p is
`New.Data.localPrimeSum` p and F(p) is `New.Data.localPrimeSumTotal` p. -/
def gain : ℝ := D.m * (∑ τ ∈ D.aPlaces, D.localPrimeSum p D.a τ + D.k * D.localPrimeSumTotal p)

/-- The number m of lifts divides p − 1 (truncated at 0) or p + 1; for a prime p, this says
p ≡ ±1 modulo m. -/
def IsPlusMinusOneModLifts : Prop := D.m ∣ p - 1 ∨ D.m ∣ p + 1

open scoped Classical in
/-- The unit of the allowed losses at a non-split p < x₁: f a (log b)²/p, times m if p ≡ ±1 modulo
m. -/
def loss : ℝ := D.f * D.logB ^ 2 * (D.a / p * (if D.IsPlusMinusOneModLifts p then D.m else 1))

/-- The least natural number 𝔯 with m ≤ p^𝔯 (for p > 1). -/
def ceilLogLifts : ℕ := p.clog D.m

/-- The natural number ν_p = 𝔯f(n_m + 𝔯), with 𝔯 = `New.Data.ceilLogLifts` p and f the number of
infinite places of E. Here n_j = k + j(t + 1) (`New.Data.n`) is the rank of the space X_j of stage
j, and m is the number of lifts. -/
def transferExponent : ℕ := D.ceilLogLifts p * D.f * (D.n D.m + D.ceilLogLifts p)

/-- The natural number j_p = ⌈2mfa/p⌉, with f the number of infinite places of E. -/
def collisionExponent : ℕ := ⌈(D.m * (2 * D.f * D.a / p) : ℝ)⌉₊

/-- The order o₀ in (ℤ/q₀)^× of the class of the infinite place named by −p
(`New.Data.placeOfInt`). The places form the group (ℤ/q₁)^×, where q₁ = q₀ · `CyclotomicTower.towerDeg` s and
s = `D.towerExp`, and `CyclotomicTower.Parameters.placeClass` reduces modulo the divisor q₀ of q₁. For p prime
to q₀, o₀ is the order of −p in (ℤ/q₀)^×. -/
def o₀ : ℕ := orderOf (P.placeClass ⟨towerDeg D.towerExp, rfl⟩ (D.placeOfInt (-p)))

/-- p is exceptional if χ_K(p) = −1, p is not ±1 modulo the number m of lifts, and the order
o₀ = `New.Data.o₀` p is odd and at most 𝔯 = `New.Data.ceilLogLifts` p. Then, for e = o₀, the
infinite place named by −p^e is an a-place. -/
def IsExceptional : Prop :=
  chiK P.d p = -1 ∧ ¬D.IsPlusMinusOneModLifts p ∧ Odd (D.o₀ p) ∧ D.o₀ p ≤ D.ceilLogLifts p

/-- A collision outside ev: e lies in I_p = `ThetaFunction.positivePartnerExponents`, and both τ and its
product with the place named by −p^e are a-places not in ev. -/
def IsCollision (ev : Finset D.Φ) (τ : D.Φ) (e : ℕ) : Prop :=
  e ∈ positivePartnerExponents P.d p ∧ τ ∈ D.aPlaces \ ev ∧
    D.placeOfInt (-p ^ e) * τ ∈ D.aPlaces \ ev

open scoped Classical in
/-- The sum of a/p^e over all pairs (τ, e) that are collisions outside ev
(`New.Data.IsCollision`). -/
def collisionSum (ev : Finset D.Φ) : ℝ :=
  ∑ τ : D.Φ, ∑' e : ℕ, if D.IsCollision p ev τ e then (D.a / p ^ e : ℝ) else 0

/-- The collision loss across all lifts when no a-place has its long row erased. -/
def collisionLoss : ℝ := D.m * D.collisionSum p ∅

end

section

variable {D} {p : ℕ} [hq : Fact p.Prime]

/-- `D.ceilLogLifts p`, the least natural number `k` with `m ≤ p ^ k`, is at most `D.towerExp`, the
exponent `s` with `2 ^ s = m ^ 22`. -/
lemma ceilLogLifts_le_towerExp : D.ceilLogLifts p ≤ D.towerExp := by
  obtain ⟨hm, hs⟩ := D.binaryPowerIndex_spec
  generalize rankPowerIndex 2 D.m = e at hm hs
  refine clog_le_of_le_pow (hm.trans_le ?_)
  exact (Nat.pow_le_pow_right two_pos (by lia)).trans (Nat.pow_le_pow_left hq.out.two_le D.towerExp)

/-- The least `r` with `m ≤ p ^ r` is at most `l₀`, the least power of `3` above `27 s`, because
`m ≤ 2 ^ l₀`. -/
lemma ceilLogLifts_le_l₀ : D.ceilLogLifts p ≤ l₀ D.towerExp := by
  refine clog_le_of_le_pow ?_
  calc D.m ≤ D.m ^ 594 := Nat.le_self_pow (by norm_num) _
    _ ≤ 2 ^ l₀ D.towerExp := D.m_pow_le_two_pow_l₀
    _ ≤ p ^ l₀ D.towerExp := Nat.pow_le_pow_left hq.out.two_le _

/-- The number `ceilLogLifts p`, the least `𝔯` with `m ≤ p ^ 𝔯`, is bounded in order of magnitude by
`log (log x₁)`: it is at most `s` (`ceilLogLifts_le_towerExp`). -/
instance : D.HasLogUpper (D.ceilLogLifts p) (Real.log D.logX₁) :=
  D.hasLogUpper_of_le (A := D.towerExp) ceilLogLifts_le_towerExp

end

section

variable {D} {p : ℕ} [q : Fact p.Prime]

variable (D) in
/-- The loss `D.loss p` is at least `f * logB ^ 2 * (a / p)`: for `p ≡ ±1` modulo `m` it carries
the additional factor `m ≥ 1`. -/
lemma le_loss (p : ℕ) : D.f * D.logB ^ 2 * (D.a / p) ≤ D.loss p := by
  unfold loss
  bound [D.ten_thousand_le_m]

variable (D) in
/-- For odd `e` and an `a`-place `τ`, the place `D.placeOfInt (-p ^ e) * τ` is an `a`-place if and
only if `D.o₀ p` divides `e`. -/
lemma placeOfInt_mul_mem_aPlaces_iff {p e : ℕ} (he : Odd e) (τ : D.Φ) (hτ : τ ∈ D.aPlaces) :
    D.placeOfInt (-p ^ e) * τ ∈ D.aPlaces ↔ D.o₀ p ∣ e := by
  simp_all [← he.neg_pow, ← Parameters.placeOfInt_pow, o₀, aPlaces, orderOf_dvd_iff_pow_eq_one]

/-- Let `p` be a prime and `S` a set of infinite places of `E` (`D.Φ` is the type of these places,
`f` their number). If every collision has `e ≥ o`, then `collisionSum p S`, the sum of `a / p ^ e`
over the collisions, is at most `2 f a / p ^ o`; here `a = D.a` is the length of a long row. -/
lemma collisionSum_le {S : Finset D.Φ} {o : ℕ}
    (h_le : ∀ {τ : D.Φ} {e : ℕ}, D.IsCollision p S τ e → o ≤ e) :
    D.collisionSum p S ≤ 2 * D.f * D.a / p ^ o := by
  classical
  -- At each of the `f` places the series starts at `e = o`, and as `p ≥ 2` its terms are at most
  -- those of the geometric series with first term `a / p ^ o` and ratio `1 / 2`.
  have h_place (τ : D.Φ) :
      ∑' e : ℕ, ite (D.IsCollision p S τ e) (D.a / p ^ e : ℝ) 0 ≤ D.a / p ^ o * 2 := by
    set t : ℕ → ℝ := fun e ↦ ite (D.IsCollision p S τ e) (D.a / p ^ e : ℝ) 0
    have h_support : Function.support t ⊆ Set.range (o + ·) :=
      fun e he ↦ le.dest (by grind)
    have h_bound (e : ℕ) : ‖t (o + e)‖ ≤ D.a / p ^ o * 2 / 2 / 2 ^ e :=
      calc ‖t (o + e)‖ ≤ (D.a / p ^ o / p ^ e : ℝ) := by
            unfold t
            split <;> simp [pow_add, ← div_div]; positivity
        _ ≤ D.a / p ^ o / 2 ^ e := by gcongr; exact mod_cast q.1.two_le
        _ = _ := by ring
    grw [← (add_right_injective o).tsum_eq h_support, le_norm_self (tsum _)]
    exact tsum_of_norm_bounded (hasSum_geometric_two' _) h_bound
  grw [collisionSum, h_place]
  simp [field]

end

/-- The set of primes `p < x₁` with Legendre symbol `(p / d) ≠ 1`, that is the primes below `x₁`
that do not split in `K = ℚ(√-d)`. -/
abbrev smallNonsplitPrimes : Finset ℕ := {p ∈ range ⌈D.x₁⌉₊ | Nat.Prime p ∧ chiK P.d p ≠ 1}

section

variable {D} {p : ℕ} [hp : Fact p.Prime]

/-- A prime `p` lies in `D.smallNonsplitPrimes` if and only if `p < x₁` and `χ_K(p) ≠ 1`. -/
lemma mem_smallNonsplitPrimes_iff_isSmallNonsplit :
    p ∈ D.smallNonsplitPrimes ↔ D.IsSmallNonsplit p := by
  simp [Nat.lt_ceil, hp.1]

/-- A prime `p` outside `D.smallNonsplitPrimes` splits in `K`, that is `χ_K(p) = 1`, or is at least
`x₁`. -/
lemma chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes (h_notMem : p ∉ D.smallNonsplitPrimes) :
    chiK P.d p = 1 ∨ D.x₁ ≤ p := by
  rwa [mem_smallNonsplitPrimes_iff_isSmallNonsplit, not_and_or, not_lt, not_ne_iff, or_comm]
    at h_notMem

end

/-- For a natural number `p ≥ x₁` and `y ≤ a` the local term `D.localPrimeSum p y σ` vanishes,
since every weight is at least `a / x₁`. -/
lemma localPrimeSum_eq_zero {p : ℕ} (hp : D.x₁ ≤ p) {y : ℝ} (hy : y ≤ D.a) (σ : D.Φ) :
    D.localPrimeSum p y σ = 0 := by
  simp +contextual [localPrimeSum, mem_positivePartnerExponents, fun (e : ℕ) (he : 0 < e) ↦
    D.posPart_div_sub_weight_eq_zero hy
      (hp.trans (le_self_pow₀ (le_trans D.le_of_hasLogBound hp) he.ne'))]

/-- The gain `D.gain p`, which is `m` times a sum of local terms `s_p`, is zero if `p` splits in
`K`, that is `χ_K(p) = 1`, or if `p ≥ x₁`. -/
lemma gain_eq_zero {p : ℕ} (hp : chiK P.d p = 1 ∨ D.x₁ ≤ p) : D.gain p = 0 := by
  have h_local_zero {y : ℝ} (hy : y ≤ D.a) (σ : D.Φ) : D.localPrimeSum p y σ = 0 := by
    rcases hp with h_split | h_large
    · simp [localPrimeSum, positivePartnerExponents_of_split h_split]
    · exact D.localPrimeSum_eq_zero h_large hy σ
  simp [gain, localPrimeSumTotal, h_local_zero le_rfl,
    fun σ : D.Φ ↦ h_local_zero (y := D.weight σ) D.le_of_hasLogBound σ]

section

variable [PadicPlace D.N]

open scoped Classical in
/-- The exponent for a glued pair of lifts. At each conjugate induced place, use the weight of
the first lift on `piNPlaces` and the weight of the second lift on its complement. -/
noncomputable def gluedPairLiftWeightSum (i : ℕ) : ℕ :=
  ∑ τ : D.Φ, if star (inducedPlace τ) ∈ D.piNPlaces then D.liftWeight (2 * i + 1) τ
    else D.liftWeight (2 * i + 2) τ

/-- The exponent of the glued scalar at the chosen place above `N`. -/
def gluedLiftExponent : ℕ :=
  ∑ i ∈ range (D.ϱ + 1), D.gluedPairLiftWeightSum i

/-- The loss at a chosen place above `N`: the glued weight sum plus the Fourier denominators. -/
def levelPrimeLossAt : ℝ :=
  (D.gluedLiftExponent : ℝ) + New.directLiftExponentSum D.m D.f D.n

end

private lemma bddAbove_gluedLiftExponent :
    BddAbove (Set.range fun ι : PadicPlace D.N ↦ @gluedLiftExponent P D ι) := by
  classical
  refine ⟨∑ i ∈ range (D.ϱ + 1), ∑ τ : D.Φ, D.liftWeight (2 * i + 2) τ, ?_⟩
  rintro _ ⟨ι, rfl⟩
  let : PadicPlace D.N := ι
  exact sum_le_sum fun i _ ↦ sum_le_sum fun τ _ ↦ by
    split
    · simp only [Data.liftWeight, Data.shiftedWeight]
      gcongr
      omega
    · exact le_rfl

private lemma nonempty_gluedLiftExponent :
    (Set.range fun ι : PadicPlace D.N ↦ @gluedLiftExponent P D ι).Nonempty := by
  obtain ⟨iso⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (Cardinal.mk_complex ▸ Cardinal.cantor Cardinal.aleph0)
    (Quotient.exact (mk_complex_eq_mk_padicAlgCl (p := D.N)))
  exact ⟨_, ⟨⟨complexToCp iso⟩, rfl⟩⟩

/-- The uniform loss at `N`. The maximum glued weight sum over the places is attained, and the
Fourier denominators are independent of the place. -/
def levelPrimeLoss : ℝ :=
  (↑(sSup (Set.range fun ι : PadicPlace D.N ↦ @gluedLiftExponent P D ι)) : ℝ) +
    New.directLiftExponentSum D.m D.f D.n

/-- The loss at the chosen place is bounded by the uniform level-prime loss. -/
lemma levelPrimeLossAt_le [ι : PadicPlace D.N] : D.levelPrimeLossAt ≤ D.levelPrimeLoss := by
  unfold levelPrimeLossAt levelPrimeLoss
  gcongr
  exact le_csSup D.bddAbove_gluedLiftExponent (Set.mem_range_self ι)

/-- Quotient at a prime congruent to either sign. -/
def liftQuotient (p : ℕ) : ℕ := (p + 1) / D.m

/-- If `p ≥ 2` satisfies `D.IsPlusMinusOneModLifts p`, that is `p ≡ ±1` modulo the number `m = D.m`
of lifts, then `p = m c ± 1` for some `c` with `1 ≤ c ≤ p` and `m ≤ 2 p / c`. -/
lemma liftQuotient_spec {p : ℕ} (hp : 2 ≤ p)
    (hp_mod : D.IsPlusMinusOneModLifts p) :
    let c := D.liftQuotient p
    1 ≤ c ∧ c ≤ p ∧ D.m ≤ 2 * p / c ∧ (D.m * c - 1 = p ∨ D.m * c + 1 = p) := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, D.m * c = p + 1 ∨ D.m * c + 1 = p := by
    obtain ⟨c, hc⟩ | ⟨c, hc⟩ := hp_mod <;> exact ⟨c, by omega⟩
  have hc_pos : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have h_two : 2 * c ≤ D.m * c := Nat.mul_le_mul_right c
    (le_trans (by norm_num) D.ten_thousand_le_m)
  have hm := D.ten_thousand_le_m
  have hquot : D.liftQuotient p = c := by
    unfold liftQuotient
    rcases hc with h | h
    · rw [← h, Nat.mul_div_cancel_left _ (by omega)]
    · rw [← h, show D.m * c + 1 + 1 = 2 + D.m * c by omega,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  dsimp only
  rw [hquot]
  exact ⟨hc_pos, by omega, (Nat.le_div_iff_mul_le hc_pos).2 (by omega), by omega⟩

/-- In the prime sum, the level-prime term is bounded using the scales of the two exponent sums. -/
lemma levelPrimeLoss_mul_log_le :
    D.levelPrimeLoss * Real.log D.N ≤ 2 * D.m * D.f * D.b * Real.log D.N := by
  classical
  have h_level : D.levelPrimeLoss ≤ 2 * D.m * D.f * D.b := by
    obtain ⟨ι, hι⟩ := Nat.sSup_mem D.nonempty_gluedLiftExponent D.bddAbove_gluedLiftExponent
    let : PadicPlace D.N := ι
    have h_m := D.m_eq_two_mul_varrho_add_two
    have h_pair (i : ℕ) (hi : i ∈ range (D.ϱ + 1)) :
        (D.gluedPairLiftWeightSum i : ℝ) ≤ D.f * (2 * D.b) := by
      have hi' := mem_range_succ_iff.1 hi
      simp only [gluedPairLiftWeightSum, Nat.cast_sum, Nat.cast_ite]
      calc
        _ ≤ ∑ _τ : D.Φ, 2 * D.b := by
          refine sum_le_sum fun τ _ ↦ ?_
          split
          · exact D.liftWeight_le_two_mul_b (by omega) τ
          · exact D.liftWeight_le_two_mul_b (by omega) τ
        _ = _ := by simp
    have h_glued : (D.gluedLiftExponent : ℝ) ≤ D.m * D.f * D.b := by
      simp only [gluedLiftExponent, Nat.cast_sum]
      calc
        _ ≤ ∑ _i ∈ range (D.ϱ + 1), (D.f : ℝ) * (2 * D.b) := sum_le_sum h_pair
        _ = _ := by
          simp [h_m]
          ring
    have h_direct := New.directLiftExponentSum_le D.m D.f D.n (b := D.b) (by
      intro j hj
      push_cast
      grw [D.n_mono hj, D.n_mono hj.le]
      exact D.le_of_hasLogBound)
    rw [levelPrimeLoss, ← hι]
    linarith
  exact mul_le_mul_of_nonneg_right h_level (log_natCast_nonneg _)

end New.Data

end SizeEstimates

namespace New.Data

open Finset Real

variable {P : Parameters} (D : Data P)

/-- The small non-split primes and the level prime `N` are prime. -/
lemma prime_of_mem_smallNonsplitPrimes_union {p : ℕ} (hp : p ∈ D.smallNonsplitPrimes ∪ {D.N}) :
    p.Prime := by
  rcases mem_union.1 hp with h_nonsplit | hN
  · obtain ⟨-, h_prime, -⟩ := mem_filter.1 h_nonsplit
    exact h_prime
  · rw [mem_singleton.1 hN]
    exact D.N_prime

/-- The sum of `log p` over the non-split primes `p` below `x₁` and `p = N` is at most the
weight `b = D.b`, which is `exp D.logB`. It bounds the loss from rounding the exponents `g_p` down
to integers. -/
lemma sum_log_smallNonsplitPrimes_union_le : ∑ p ∈ D.smallNonsplitPrimes ∪ {D.N}, log p ≤ D.b := by
  have h_term : ∀ p ∈ D.smallNonsplitPrimes, log p ≤ D.x₁ := by
    intro p hp
    have h_lt : p < ⌈D.x₁⌉₊ := mem_range.1 (mem_of_mem_filter p hp)
    exact (log_le_self p.cast_nonneg).trans (Nat.lt_ceil.1 h_lt).le
  have h_card : #D.smallNonsplitPrimes ≤ ⌈D.x₁⌉₊ := (card_filter_le _ _).trans_eq (card_range _)
  calc ∑ p ∈ D.smallNonsplitPrimes ∪ {D.N}, log p
      ≤ ∑ p ∈ D.smallNonsplitPrimes, log p + log D.N := by
        rw [← sum_singleton (fun p : ℕ ↦ log p) D.N, ← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun p _ ↦ log_natCast_nonneg p)
    _ ≤ ⌈D.x₁⌉₊ * D.x₁ + log D.N := by grw [sum_le_card_nsmul _ _ _ h_term, nsmul_eq_mul, h_card]
    _ ≤ D.b := D.le_of_hasLogBound

section

open Nat Parameters

variable {D} {p : ℕ} [q : Fact p.Prime]

/-- If `(τ, e)` is a collision at `p` outside `S`, that is, `τ` and `placeOfInt (-p ^ e) * τ` are
`a`-places outside `S` and `e ∈ I_p` (it is odd, or `p = d`), then `p ≠ d`, and `e` is odd and
divisible by the order `o₀ p` of `-p` modulo `q₀`. -/
lemma IsCollision.ne_and_odd_and_dvd {p : ℕ} {S : Finset D.Φ} {τ : D.Φ} {e : ℕ}
    (h : D.IsCollision p S τ e) : p ≠ P.d ∧ Odd e ∧ D.o₀ p ∣ e := by
  grind [IsCollision, mem_positivePartnerExponents, mem_partnerExponents, aPlaces,
    P.ne_d_of_placeClass_eq D.towerExp, placeOfInt_mul_mem_aPlaces_iff]

/-- Every collision has positive exponent, so the collision exponent pays for them in all lifts. -/
lemma mul_collisionSum_le_collisionExponent : D.m * D.collisionSum p ∅ ≤ D.collisionExponent p := by
  have h_sum : D.collisionSum p ∅ ≤ 2 * D.f * D.a / p ^ 1 :=
    collisionSum_le fun h_coll ↦ (mem_positivePartnerExponents.1 h_coll.1).1
  rw [collisionExponent]
  grw [h_sum, pow_one, ← Nat.le_ceil]

end

end New.Data

end
