module

public import Lib.General.Algebra.AdicCompletion
public import Mathlib.NumberTheory.Harmonic.Bounds
public import New.NumberTheory.Size.PrimeSumBounds

/-!
# Prime gains and loss bounds

The upper-bound estimates compare the jump and the gain at each prime and bound the total
allowed loss.
-/

@[expose] public section

noncomputable section

section SizeEstimates

namespace New.Data

open Nat Finset Real

variable {P : Parameters} (D : Data P)

section

variable (p : ℕ)

/-- The natural number p satisfies p < x₁ and χ_K(p) ≠ 1; for prime p, this says that p is below
x₁ and inert or ramified in the quadratic field of the character χ_K = `New.chiK`. -/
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
(`New.Data.placeOfInt`). The places form the group (ℤ/q₁)^×, where q₁ = q₀ · `New.towerDeg` s and
s = `D.towerExp`, and `New.Parameters.placeClass` reduces modulo the divisor q₀ of q₁. For p prime
to q₀, o₀ is the order of −p in (ℤ/q₀)^×. -/
def o₀ : ℕ := orderOf (P.placeClass ⟨towerDeg D.towerExp, rfl⟩ (D.placeOfInt (-p)))

/-- p is exceptional if χ_K(p) = −1, p is not ±1 modulo the number m of lifts, and the order
o₀ = `New.Data.o₀` p is odd and at most 𝔯 = `New.Data.ceilLogLifts` p. Then, for e = o₀, the
infinite place named by −p^e is an a-place. -/
def IsExceptional : Prop :=
  chiK P.d p = -1 ∧ ¬D.IsPlusMinusOneModLifts p ∧ Odd (D.o₀ p) ∧ D.o₀ p ≤ D.ceilLogLifts p

/-- A collision outside ev: e lies in I_p = `New.positivePartnerExponents`, and both τ and its
product with the place named by −p^e are a-places not in ev. -/
def IsCollision (ev : Finset D.Φ) (τ : D.Φ) (e : ℕ) : Prop :=
  e ∈ positivePartnerExponents P.d p ∧ τ ∈ D.aPlaces \ ev ∧
    D.placeOfInt (-p ^ e) * τ ∈ D.aPlaces \ ev

open scoped Classical in
/-- The sum of a/p^e over all pairs (τ, e) that are collisions outside ev
(`New.Data.IsCollision`). -/
def collisionSum (ev : Finset D.Φ) : ℝ :=
  ∑ τ : D.Φ, ∑' e : ℕ, if D.IsCollision p ev τ e then (D.a / p ^ e : ℝ) else 0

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

/-- The allowed loss at `p`: it is `2 · D.loss p` for a non-split prime `p < x₁`, else `2 m f b` if
`p` is the level `N`, and `0` otherwise. -/
def allowedLoss (p : ℕ) : ℝ :=
  if p ∈ D.smallNonsplitPrimes then 2 * D.loss p else if p = D.N then (2 * D.m * D.f * D.b : ℝ) else
    0

lemma allowedLoss_nonneg (p : ℕ) : 0 ≤ D.allowedLoss p := by
  unfold allowedLoss loss
  positivity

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

/-- The admissible data `D` give a real number `x₁`, integers `x`, `b`, `a = x b`, `m`, a prime `N`
and a field `D.E` with `f` infinite places that contains `K = ℚ(√-d)`, for the prime `d = P.d`. For
every finite set `U` of natural numbers, the sum over `p ∈ U` of the allowed loss at `p` times
`log p` is at most `D.errorUnit = f a (log b)³`. -/
lemma sum_allowedLoss_mul_log_le (U : Finset ℕ) :
    ∑ p ∈ U, D.allowedLoss p * Real.log p ≤ D.errorUnit := by
  classical
  -- Each term is at most `T / c` for some `1 ≤ c ≤ x₁`, and each `c` serves at most the four
  -- numbers `N`, `m c - 1`, `c`, `m c + 1`. So the sum is at most `4 T` times a harmonic sum.
  -- The last factor `2` of `T` comes from `m ≤ 2 p / c` for `p = m c ± 1`.
  let T : ℝ := 2 * D.f * D.a * D.logB ^ 2 * D.logX₁ * 2
  let J : Finset (ℕ × ℕ) := Icc 1 ⌊D.x₁⌋₊ ×ˢ range 4
  -- `served (c, r)` is the `r`-th of the four numbers served by `c`.
  let served : ℕ × ℕ → ℕ := fun (c, r) ↦ [D.N, D.m * c - 1, c, D.m * c + 1][r]!
  have h_logX₁_nonneg : 0 ≤ D.logX₁ := (HasLogBound.pos D).le
  have h_single {p c r : ℕ} (hc_pos : 1 ≤ c) (hc_le : c ≤ ⌊D.x₁⌋₊) (hr : r < 4)
      (h_served : served (c, r) = p) : T / c ≤ ∑ u ∈ J with served u = p, T / u.1 :=
    single_le_sum (f := fun u : ℕ × ℕ ↦ T / u.1) (a := (c, r)) (fun u _ ↦ by positivity)
      (by simp [J, hc_pos, hc_le, hr, h_served])
  have h_term (p : ℕ) : D.allowedLoss p * .log p ≤ ∑ u ∈ J with served u = p, T / u.1 := by
    rw [allowedLoss]
    split_ifs with hp hN
    · -- A non-split prime `p < x₁`: take `c = p`, or `c` with `p = m c ± 1` if `p ≡ ±1` mod `m`.
      obtain ⟨hp_lt, hp_prime, -⟩ : p < D.x₁ ∧ p.Prime ∧ chiK P.d p ≠ 1 := by
        simpa [lt_ceil] using hp
      obtain ⟨c, r, hc_pos, hc_le, hr, h_served, h_factor⟩ : ∃ c r : ℕ, 1 ≤ c ∧ c ≤ p ∧ r < 4 ∧
          served (c, r) = p ∧ (if D.IsPlusMinusOneModLifts p then D.m else 1) ≤ 2 * p / c := by
        split_ifs with hp_mod
        · let c := D.liftQuotient p
          obtain ⟨hc_pos, hc_le, h_factor, h_eq | h_eq⟩ :=
            D.liftQuotient_spec hp_prime.two_le hp_mod
          exacts [⟨c, 1, hc_pos, hc_le, by norm_num, h_eq, h_factor⟩,
            ⟨c, 3, hc_pos, hc_le, by norm_num, h_eq, h_factor⟩]
        · exact ⟨p, 2, hp_prime.pos, le_rfl, by norm_num, rfl, by simp [hp_prime.pos]⟩
      have hp_pos : (0 : ℝ) < p := cast_pos.2 hp_prime.pos
      have h_log_p : Real.log p ≤ D.logX₁ := by grw [hp_lt, log_exp]
      calc 2 * D.loss p * Real.log p
        _ ≤ 2 * (D.f * D.logB ^ 2 * (D.a / p * (↑(2 * p) / c))) * D.logX₁ := by
          grw [loss, h_factor, h_log_p, cast_div_le]
        _ = T / c := by simp [T, field]
        _ ≤ _ := h_single hc_pos (hc_le.trans (le_floor hp_lt.le)) hr h_served
    · -- The level `N` takes `c = 1`.
      calc 2 * D.m * D.f * D.b * Real.log p
        _ ≤ T / (1 : ℕ) := by
          rw [hN]
          exact D.le_of_hasLogBound (by grind [log_nonneg, scale_inequalities])
        _ ≤ _ := h_single (r := 0) le_rfl (le_floor (by simpa)) (by norm_num) hN.symm
    · exact (zero_mul _).trans_le (by positivity)
  have h_harmonic : ∑ c ∈ Icc 1 ⌊D.x₁⌋₊, (c : ℝ)⁻¹ ≤ 1 + D.logX₁ := by
    simpa [harmonic_eq_sum_Icc] using harmonic_floor_le_one_add_log D.x₁ D.le_of_hasLogBound
  calc ∑ p ∈ U, D.allowedLoss p * .log p
    _ ≤ ∑ u ∈ J, T / u.1 := by grw [sum_le_sum fun p _ ↦ h_term p,
      sum_fiberwise_eq_sum_filter, filter_subset]
    _ = T * (4 * ∑ c ∈ Icc 1 ⌊D.x₁⌋₊, (c : ℝ)⁻¹) := by
      simp [J, sum_product, division_def, ← mul_sum]
    _ ≤ T * (4 * (1 + D.logX₁)) := by gcongr
    _ ≤ D.errorUnit := D.le_of_hasLogBound

end New.Data

end SizeEstimates

namespace New.Data

open Finset Real

variable {P : Parameters} (D : Data P)

/-- The explicit allowed loss `err_l` in the divisibility estimate for the composite lift.
This is the loss `D.allowedLoss` at the given prime. -/
def divisibilityError : ℕ → ℝ := D.allowedLoss

/-- The error is nonnegative. The proof now applies the nonnegativity of the allowed loss directly. -/
lemma divisibilityError_nonneg (l : ℕ) : 0 ≤ D.divisibilityError l :=
  D.allowedLoss_nonneg l

/-- The error `err_l` is zero if `l ≠ N` and either `l` splits in `K` (that is, the value at `l` of
the character `chiK P.d` of the imaginary quadratic field `K = ℚ(√-d)` is `1`) or `l` is at least
the cut-off `x₁`. The proof now evaluates the branches of `allowedLoss`. -/
lemma divisibilityError_eq_zero {l : ℕ} (hN : l ≠ D.N) (hl : chiK P.d l = 1 ∨ D.x₁ ≤ l) :
    D.divisibilityError l = 0 := by
  have h_notMem : l ∉ D.smallNonsplitPrimes := by
    simp only [mem_filter, mem_range, Nat.lt_ceil]
    exact fun ⟨h_lt, _, h_nonsplit⟩ ↦ hl.elim h_nonsplit h_lt.not_ge
  rw [divisibilityError, allowedLoss, ite_eq_right h_notMem, ite_eq_right hN]

/-- For every finite set `U` of natural numbers, the sum over `l ∈ U` of `err_l log l`, with
`err_l = D.divisibilityError l`, is at most the unit of loss `D.errorUnit = f a log³ b`.
The proof now applies the sum bound for `allowedLoss` directly. -/
lemma sum_divisibilityError_mul_log_le (U : Finset ℕ) :
    ∑ l ∈ U, D.divisibilityError l * log l ≤ D.errorUnit :=
  D.sum_allowedLoss_mul_log_le U

/-- The integer `g_l = ⌊gain_l - err_l⌋`. For a prime `l` it vanishes unless `l` is non-split and
below `x₁` or `l = N`. -/
def gainExponent (l : ℕ) : ℤ := ⌊D.gain l - D.divisibilityError l⌋

/-- The positive rational number `c_B = ∏ l ^ (-g_l)`, the product taken over the non-split primes
below `x₁` and the level `N`. -/
def invGainFactor : ℚ := ∏ l ∈ D.smallNonsplitPrimes ∪ {D.N}, (l : ℚ) ^ (-D.gainExponent l)

/-- Every `l` in `D.smallNonsplitPrimes ∪ {D.N}`, the set of primes indexing the product
`c_B = D.invGainFactor`, is prime. The non-split primes below `x₁` are prime by definition, and the
level `N` is prime. -/
lemma prime_of_mem_smallNonsplitPrimes_union {l : ℕ} (hl : l ∈ D.smallNonsplitPrimes ∪ {D.N}) :
    l.Prime := by
  rcases mem_union.1 hl with h_nonsplit | hN
  · obtain ⟨-, h_prime, -⟩ := mem_filter.1 h_nonsplit
    exact h_prime
  · rw [mem_singleton.1 hN]
    exact D.N_prime

lemma invGainFactor_pos : 0 < D.invGainFactor :=
  prod_pos fun _ hl ↦ zpow_pos (mod_cast (D.prime_of_mem_smallNonsplitPrimes_union hl).pos) _

/-- The sum of `log l` over the non-split primes `l` below `x₁` and `l = N` is at most the
weight `b = D.b`, which is `exp D.logB`. It bounds the loss from rounding the exponents `g_l` down
to integers. -/
lemma sum_log_smallNonsplitPrimes_union_le : ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, log l ≤ D.b := by
  have h_term : ∀ l ∈ D.smallNonsplitPrimes, log l ≤ D.x₁ := by
    intro l hl
    have h_lt : l < ⌈D.x₁⌉₊ := mem_range.1 (mem_of_mem_filter l hl)
    exact (log_le_self l.cast_nonneg).trans (Nat.lt_ceil.1 h_lt).le
  have h_card : #D.smallNonsplitPrimes ≤ ⌈D.x₁⌉₊ := (card_filter_le _ _).trans_eq (card_range _)
  calc ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, log l
      ≤ ∑ l ∈ D.smallNonsplitPrimes, log l + log D.N := by
        rw [← sum_singleton (fun l : ℕ ↦ log l) D.N, ← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun l _ ↦ log_natCast_nonneg l)
    _ ≤ ⌈D.x₁⌉₊ * D.x₁ + log D.N := by grw [sum_le_card_nsmul _ _ _ h_term, nsmul_eq_mul, h_card]
    _ ≤ D.b := D.le_of_hasLogBound

/-- The number `c_B = D.invGainFactor` satisfies `log c_B ≤ -∑ gain_l log l + f a log³ b + b`, the
sum taken over the non-split primes `l` below the cut-off `x₁ = D.x₁`. -/
lemma log_invGainFactor_le :
    log D.invGainFactor ≤ -∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l + D.errorUnit + D.b := by
  have h_ne : ∀ l ∈ D.smallNonsplitPrimes ∪ {D.N}, (l : ℝ) ^ (-D.gainExponent l) ≠ 0 := fun l hl ↦
    zpow_ne_zero _ (mod_cast (D.prime_of_mem_smallNonsplitPrimes_union hl).ne_zero)
  -- The level `N` is at least `x₁`, so it has no gain.
  have h_gain : ∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l =
      ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, D.gain l * log l := by
    refine sum_subset subset_union_left fun l hl hl_notMem ↦ ?_
    rw [mem_singleton.1 ((mem_union.1 hl).resolve_left hl_notMem),
      D.gain_eq_zero (.inr D.le_of_hasLogBound), zero_mul]
  calc log D.invGainFactor = ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, -D.gainExponent l * log l := by
        push_cast [invGainFactor, log_prod h_ne, log_zpow]
        rfl
    _ ≤ ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, (-D.gain l + D.divisibilityError l + 1) * log l := by
        gcongr with l
        grw [gainExponent, ← Int.sub_one_lt_floor]
        linarith
    _ = -∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l +
          ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, D.divisibilityError l * log l +
          ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, log l := by
        simp only [h_gain, add_mul, neg_mul, one_mul, sum_add_distrib, sum_neg_distrib]
    _ ≤ -∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l + D.errorUnit + D.b := by
        grw [sum_divisibilityError_mul_log_le, sum_log_smallNonsplitPrimes_union_le]

/-- For a prime `l`, the absolute value in `ℂ_l` of `c_B = D.invGainFactor` is that of
`l ^ (-g_l)`. -/
lemma norm_invGainFactor (l : ℕ) [hl : Fact l.Prime] :
    ‖(D.invGainFactor : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ (-D.gainExponent l) := by
  push_cast [invGainFactor]
  rw [norm_prod, prod_eq_single l, norm_zpow]
  · intro p hp hpl
    have h_coprime : l.Coprime p :=
      (Nat.coprime_primes hl.out (D.prime_of_mem_smallNonsplitPrimes_union hp)).2 hpl.symm
    rw [norm_zpow, h_coprime.norm_natCast_eq_one, one_zpow]
  · -- If `l` is not in the product, then `g_l = 0`.
    rw [notMem_union, notMem_singleton]
    rintro ⟨h_notMem, hN⟩
    have h_cases : chiK P.d l = 1 ∨ D.x₁ ≤ l :=
      chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes h_notMem
    simp [gainExponent, D.gain_eq_zero h_cases, D.divisibilityError_eq_zero hN h_cases]

end New.Data

end
