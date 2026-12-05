module

public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PartnerWeightSums
public import NumberTheory.CyclotomicTower.NumberTheory.Places.PlaceClasses
public import Foundations.PowerSeries.General.Algebra.IntegralPowerSeries
public import Foundations.LinearAlgebra.NumberTheory.General.PadicFactorials
public import NumberTheory.CyclotomicTower.NumberTheory.Field.PrimePartners
public import New.NumberTheory.Sizes.ArithmeticScaleBounds
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.LocalPrimeSums
public import New.Setting.Sizes.ScaleAndTowerBounds

/-!
# Near pairs of `b`-places and the losses in the sharpness bound

This file studies places at a prime `p` that does not split in `K = ℚ(√-d)`, their partners, and the
`b`-places among them. A near pair is a `b`-place whose partner at an exponent `e < l₀ / 2` in `I_p`
is a `b`-place; `I_p` is the set of odd numbers, or of all `e ≥ 1` if `p = d`. For non-split `p ≤ k`
the `b`-places are sparse along the powers `(-p) ^ j` with `j < l₀`. For `p = d` there are no near
pairs. Writing `v` for the `p`-adic valuation, the file then bounds the losses in the sharpness
bound: for `p ≤ k` the terms of the sums `R_τ = D.partnerMinSum p τ` not coming from a near pair are
covered by `v(B)` for a product `B` of consecutive integers.

Notions from other files:
* `New.Data P`: the data over the parameters `P = (q₀, d)`, with the size parameters `b`, `x`, `x₁`,
  `k`, the exponent `s` and the group `D.Φ` of infinite places of the field `E`.
* `l₀ = CyclotomicTower.l₀ D.towerExp`: the least power of `3` above `27 s`, where `2 ^ s = m ^ 22`.
* `D.bPlaces`, `D.weight`: the set of `b`-places and the weight `κ` of a place, equal to `b` at the
  `b`-places and to `a / x₁` elsewhere, where `a = x b`.
* `D.placeOfInt ν`: the place named by the integer `ν`; the partner of `τ` at the exponent `e` is
  `P.partner D.towerExp p e τ = D.placeOfInt (-p ^ e) * τ`.
* `P.placeClass`: the class of a place modulo a divisor of `q₁ = towerDeg s * q₀`.
* `chiK d`: the character `χ_K = (· / d)`; `p` does not split in `K` if `χ_K(p) ≠ 1`.
* `positivePartnerExponents d p`, `piPrimeValuation d p`, `gammaPrime d p`: the set `I_p`, which is
  empty if `p` splits, and the numbers `v(π_p)` and `γ_p = v(π_p) ∑_{e ∈ I_p} p⁻ᵉ`.

## Main definitions and results

* `ThetaFunction.summable_posPart_sub_weight`: the series in the predicted valuation `S_p` converges.
* `CyclotomicTower.Parameters.IsSparse.notMem_of_two_partners`: sparseness of the `b`-places along the powers of `-p`.
* `CyclotomicTower.Parameters.IsNearPair.exponent_unique`,
  `CyclotomicTower.Parameters.IsNearPair.eq_and_eq_of_partner_eq`, and
  `CyclotomicTower.Parameters.IsNearPair.end_ne_start`: for non-split primes in the sparsity range,
  two distinct near pairs cannot have the same start, have the same end, or meet end to start.
* `New.Data.lossProduct`: a product `B` of `n♯ = ⌈6 b / k⌉` consecutive integers, the last ones up
  to `l` if `n♯ ≤ l`, with `v(n♯!) ≤ v(B)` and `v(l!) ≤ v((l - n♯)₊!) + v(B)`.
* `ThetaFunction.gammaPrime_mul_weight_sub_weightPrimeSum`: the local identity relating the predicted
  valuation and the overlap of the weights.
* `ThetaFunction.partnerMinAt_le_of_nearPair` bounds the overlap by the near pair and the tail.
  `New.add_partnerErrors_le_padicValNat_ascFactorial` bounds the other terms by `v(B)` when `p ≤ k`.

## Relation to the literature

Legendre's formula for `v(n!)` is classical.
-/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Finset Real Nat CyclotomicTower.Parameters

namespace CyclotomicTower.Parameters

/-! ## Partners of places at a non-split prime

For `p = d` a place and its partner lie in different classes modulo `q₀`. For a non-split `p ≤ k`
the `b`-places are sparse along the powers of `-p`.
-/

/-- A sparse set cannot contain three places along the powers of a non-split prime `-p`,
with exponents `0 < i < j < l₀ s`. -/
lemma IsSparse.notMem_of_two_partners {P : Parameters} {s L : ℕ} {S : Finset (P.Φ s)}
    (hS : P.IsSparse s L S) {p : ℕ} (hp : p.Prime) (h_nonsplit : chiK P.d p ≠ 1)
    (hpL : p ≤ L) (σ : P.Φ s) (i j : ℕ) (hi : 0 < i) (hij : i < j) (hj : j < l₀ s)
    (hσ : σ ∈ S) (hσi : P.placeOfInt s (-p) ^ i * σ ∈ S)
    (hσj : P.placeOfInt s (-p) ^ j * σ ∈ S) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have h_not_dvd : ¬p ∣ P.q₁ 0 := fun h ↦ h_nonsplit (P.chiK_eq_one_of_dvd hp h)
  have h_coprime : IsCoprime (-p : ℤ) P.q₀ := (isCoprime_q₀_of_not_dvd h_not_dvd).neg_left
  -- The two ratios are `(-p) ^ i = ± p ^ i` and `(-p) ^ j = ± p ^ j`.
  -- Sparseness is stated modulo `ordCompl[p] q₁`, the part of `q₁` prime to `p`.
  have h_ratio (n : ℕ) :
      (P.placeClass (Nat.ordCompl_dvd (P.q₁ s) p) (P.placeOfInt s (-p) ^ n * σ / σ)).val =
        (((-1) ^ n : ℤˣ) : ℤ) * (p : ZMod (ordCompl[p] (P.q₁ s))) ^ n := by
    simp [placeClass_placeOfInt h_coprime, neg_pow (Nat.cast p)]
  exact hS p hp hpL i j hi hij hj
    ⟨σ, hσ, _, hσi, _, hσj, (-1) ^ i, (-1) ^ j, h_ratio i, h_ratio j⟩

/-- A partner exponent with the same residue class at both places is odd and belongs to an inert
prime. The prime `d` is excluded by the equality of the classes. -/
lemma inert_and_odd_of_partner_placeClass_eq (P : Parameters) {s p e : ℕ} {τ : P.Φ s}
    (he : e ∈ positivePartnerExponents P.d p)
    (h_class : P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) (P.partner s p e τ) =
      P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) τ) : chiK P.d p = -1 ∧ Odd e := by
  obtain ⟨-, h_mem⟩ := mem_positivePartnerExponents.1 he
  exact (mem_partnerExponents.1 h_mem).resolve_left (P.ne_d_of_placeClass_eq s h_class)

/-- For an odd exponent, the partner translates by the corresponding power of the place named
by `-p`. -/
lemma partner_eq_pow_of_odd (P : Parameters) {s p e : ℕ} {τ : P.Φ s} (he : Odd e) :
    P.partner s p e τ = P.placeOfInt s (-p) ^ e * τ := by
  rw [partner, ← he.neg_pow, placeOfInt_pow]

/-- `(τ, e)` is a near pair with start `τ` and end `-p ^ e τ`: the exponent `e` lies in `I_p` (odd
if `p` is inert, positive if `p = d`), `e < l₀ / 2`, and both places belong to `S`. -/
structure IsNearPair (P : Parameters) (s : ℕ) (S : Finset (P.Φ s))
    (p : ℕ) (τ : P.Φ s) (e : ℕ) : Prop where
  /-- The exponent lies in `I_p`. -/
  exponent_mem : e ∈ positivePartnerExponents P.d p
  /-- The exponent is less than `l₀ / 2`. -/
  two_mul_lt : 2 * e < l₀ s
  /-- The start belongs to `S`. -/
  start_mem : τ ∈ S
  /-- The end belongs to `S`. -/
  end_mem : P.partner s p e τ ∈ S

/-- For an odd near-pair exponent, the corresponding power of `-p` carries the start into `S`. -/
lemma IsNearPair.pow_mul_mem_of_odd {P : Parameters} {s p e : ℕ} {S : Finset (P.Φ s)} {τ : P.Φ s}
    (h : P.IsNearPair s S p τ e) (he : Odd e) : P.placeOfInt s (-p) ^ e * τ ∈ S := by
  simpa only [P.partner_eq_pow_of_odd (p := p) (τ := τ) he] using h.end_mem

/-- In a set sparse up to `L`, for a prime `p ≤ L` that does not split in `K = ℚ(√-d)`,
near pairs `(τ, e)`, `(τ, e')` with the same start have the same exponent. -/
lemma IsNearPair.exponent_unique {P : Parameters} {s L : ℕ} {S : Finset (P.Φ s)}
    (hS : P.IsSparse s L S) {p : ℕ} {τ : P.Φ s} {e e' : ℕ} (hp : p.Prime)
    (h_nonsplit : chiK P.d p ≠ 1) (hpL : p ≤ L) (h : P.IsNearPair s S p τ e)
    (h' : P.IsNearPair s S p τ e') (he : Odd e) (he' : Odd e') : e = e' := by
  by_contra hne
  wlog hlt : e < e' generalizing e e' with h_symm
  · exact h_symm h' h he' he (Ne.symm hne) (by lia)
  -- For `e < e'` the three places `τ`, `-p ^ e τ`, `-p ^ e' τ` in `S` contradict sparseness.
  exact hS.notMem_of_two_partners hp h_nonsplit hpL τ e e' he.pos hlt
    (by linarith [h'.two_mul_lt]) h.start_mem (h.pow_mul_mem_of_odd he) (h'.pow_mul_mem_of_odd he')

/-- In a set sparse up to `L`, for a prime `p ≤ L` that does not split in `K = ℚ(√-d)`, two
near pairs `(τ, e)`, `(τ', e')` with the same end are equal. -/
lemma IsNearPair.eq_and_eq_of_partner_eq {P : Parameters} {s L : ℕ} {S : Finset (P.Φ s)}
    (hS : P.IsSparse s L S) {p : ℕ} {τ τ' : P.Φ s} {e e' : ℕ} (hp : p.Prime)
    (h_nonsplit : chiK P.d p ≠ 1) (hpL : p ≤ L) (h : P.IsNearPair s S p τ e)
    (h' : P.IsNearPair s S p τ' e') (he : Odd e) (he' : Odd e')
    (h_end : P.partner s p e τ = P.partner s p e' τ') : τ = τ' ∧ e = e' := by
  suffices h_eq : e = e' by
    subst e'
    exact ⟨mul_left_cancel h_end, rfl⟩
  by_contra hne
  wlog hlt : e < e' generalizing τ τ' e e' with h_symm
  · exact h_symm h' h he' he h_end.symm (Ne.symm hne) (by lia)
  -- For `e < e'` the places `τ'`, `τ = p ^ (e' - e) τ'`, `-p ^ e' τ'` belong to `S`.
  obtain rfl : τ = P.placeOfInt s (-p) ^ (e' - e) * τ' := by
    apply mul_left_cancel (a := P.placeOfInt s (-p) ^ e)
    rw [← P.partner_eq_pow_of_odd (p := p) (τ := τ) he, h_end,
      P.partner_eq_pow_of_odd (p := p) (τ := τ') he', ← mul_assoc, pow_mul_pow_sub _ hlt.le]
  exact hS.notMem_of_two_partners hp h_nonsplit hpL τ' (e' - e) e' (Nat.sub_pos_of_lt hlt)
    (Nat.sub_lt he'.pos he.pos) (by linarith [h'.two_mul_lt]) h'.start_mem h.start_mem (h'.pow_mul_mem_of_odd he')

/-- In a set sparse up to `L`, for a prime `p ≤ L` that does not split in `K = ℚ(√-d)`, the end
`-p ^ e τ` of a near pair `(τ, e)` is not the start `τ'` of a near pair `(τ', e')`. -/
lemma IsNearPair.end_ne_start {P : Parameters} {s L : ℕ} {S : Finset (P.Φ s)}
    (hS : P.IsSparse s L S) {p : ℕ} {τ τ' : P.Φ s} {e e' : ℕ} (hp : p.Prime)
    (h_nonsplit : chiK P.d p ≠ 1) (hpL : p ≤ L) (h : P.IsNearPair s S p τ e)
    (h' : P.IsNearPair s S p τ' e') (he : Odd e) (he' : Odd e') : P.partner s p e τ ≠ τ' := by
  -- Otherwise `τ`, `-p ^ e τ`, `p ^ (e + e') τ` belong to `S`; note that `e, e'` are odd.
  rintro rfl
  have h_end : P.placeOfInt s (-p) ^ (e' + e) * τ ∈ S := by
    simpa only [pow_add, mul_assoc, P.partner_eq_pow_of_odd (p := p) (τ := τ) he] using h'.pow_mul_mem_of_odd he'
  exact hS.notMem_of_two_partners hp h_nonsplit hpL τ e (e' + e) he.pos
    (lt_add_of_pos_left e he'.pos) (by linarith [h.two_mul_lt, h'.two_mul_lt]) h.start_mem
      (h.pow_mul_mem_of_odd he) h_end

end CyclotomicTower.Parameters

namespace New.Data

variable {P : Parameters}

/-! ## Near pairs of `b`-places -/

/-- A near pair at the tower level of `D` with both places in `D.bPlaces`. -/
abbrev IsNearPair (D : Data P) (p : ℕ) (τ : D.Φ) (e : ℕ) : Prop :=
  P.IsNearPair D.towerExp D.bPlaces p τ e

end New.Data

/-! ## The losses allowed in the sharpness bound -/

namespace New

/-- For a prime `p`, the first term of Legendre's formula gives `n / p - 1 ≤ v(n!)`, with
`v = padicValNat p` and `n / p` taken as real division. -/
lemma div_sub_one_le_padicValNat_factorial {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (n / p - 1 : ℝ) ≤ padicValNat p n ! := by
  grw [sub_one_lt_floor (n / p : ℝ), floor_div_eq_div, padicValNat_factorial_eq_div_add n,
    ← Nat.le_add_right]

/-- The valuation of the product of the `h` integers after `(l - h)₊` is at least `h / p - 1`.
The product is a nonzero multiple of `h!`. -/
lemma div_sub_one_le_padicValNat_ascFactorial {p : ℕ} [Fact p.Prime] (h l : ℕ) :
    (h / p - 1 : ℝ) ≤ padicValNat p ((l - h + 1).ascFactorial h) :=
  (div_sub_one_le_padicValNat_factorial h).trans (Nat.cast_le.2
    (padicValNat_mono_of_dvd (factorial_dvd_ascFactorial _ _) (ascFactorial_pos _ _).ne'))

/-- The valuation of the consecutive factors pays for the short partner
terms and the remaining geometric tail. -/
lemma add_partnerErrors_le_padicValNat_ascFactorial
    (s k l : ℕ) {p : ℕ} [hp : Fact p.Prime] (hs : s ≠ 0) (hk : 0 < k) (hpk : p ≤ k)
    {b w small : ℝ} (hb : 0 ≤ b) (hw : 1 ≤ w) (h_small : small ≤ w)
    (h_scale : (81 * s + 1) * w ≤ b / (k * k)) :
    let count : ℕ := ⌈6 * b / k⌉₊
    small + l₀ s * w + 2 * b / (k * p) ≤ padicValNat p ((l - count + 1).ascFactorial count) := by
  intro count
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have h_one : (1 : ℝ) ≤ (l₀ s + 1) * w :=
    one_le_mul_of_one_le_of_one_le (by simp) hw
  have h_gap : (l₀ s + 1) * w ≤ b / (k * p) := by
    calc
      _ ≤ (81 * s + 1) * w := by grw [l₀_le_mul hs, cast_mul, cast_ofNat]
      _ ≤ b / (k * k) := h_scale
      _ ≤ _ := by grw [hpk]
  have h_length : 6 * (b / (k * p)) ≤ count / p := by
    dsimp only [count]
    grw [← le_ceil, ← mul_div_assoc, div_div]
  calc
    _ ≤ 3 * (b / (k * p)) := by linarith [h_small, h_gap, mul_div_assoc 2 b (k * p)]
    _ ≤ count / p - 1 := by linarith [h_one, h_gap, h_length]
    _ ≤ _ := div_sub_one_le_padicValNat_ascFactorial count l

/-- Legendre's formula up to `L + 2`: if `n ≤ 2 exp L` and `p ≥ 3`, the valuation of `n!` is
at most `n / (p - 1)`, and differs from it by at most `L + 2`. -/
lemma padicValNat_factorial_mem_Icc_of_le_exp {L : ℝ} (hL : 0 ≤ L)
    {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {n : ℕ} (hn : n ≤ 2 * exp L) :
    (padicValNat p n ! : ℝ) ∈ Set.Icc (n / (p - 1) - (L + 2)) (n / (p - 1) : ℝ) := by
  -- At most `⌈L⌉ + 1` digits are needed in base `p ≥ e`.
  have h_digits : n < p ^ (⌈L⌉₊ + 1) := by
    rify
    calc (n : ℝ) ≤ 2 * exp L := hn
      _ < exp 1 * exp L := mul_lt_mul_of_pos_right exp_one_gt_two (exp_pos _)
      _ ≤ exp 1 ^ (⌈L⌉₊ + 1) := by grw [_root_.pow_succ', exp_one_pow, ← le_ceil]
      _ ≤ p ^ (⌈L⌉₊ + 1) := by grw [exp_one_lt_three.le, ← hp3, cast_ofNat]
  refine Set.Icc_subset_Icc_left ?_ (padicValNat_factorial_mem_Icc h_digits)
  push_cast
  linarith [ceil_lt_add_one hL]

/-- For `p ≥ 3` and `n₁ + n₂ + n₃ ≤ 2 exp L`, the multinomial coefficient
`(n₁ + n₂ + n₃)! / (n₁! n₂! n₃!)` has valuation at most `3 (L + 2)`.

This is a consequence of Legendre's formula for the `p`-adic valuation of factorials, applied
through two-sided bounds on `v(n!)` for `n ≤ 2 exp L`. -/
lemma padicValNat_factorial_add_add_le_of_le_exp {L : ℝ} (hL : 0 ≤ L)
    {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {n₁ n₂ n₃ : ℕ} (hn : (n₁ + n₂ + n₃ : ℕ) ≤ 2 * exp L) :
    (padicValNat p (n₁ + n₂ + n₃)! : ℝ) ≤
      padicValNat p n₁ ! + padicValNat p n₂ ! + padicValNat p n₃ ! + 3 * (L + 2) := by
  -- In Legendre's formula the main terms `n / (p - 1)` cancel.
  have h_lower {n : ℕ} (h_le : n ≤ n₁ + n₂ + n₃) :
      (n / (p - 1) - (L + 2) : ℝ) ≤ padicValNat p n ! :=
    (padicValNat_factorial_mem_Icc_of_le_exp hL hp3 ((cast_le.2 h_le).trans hn)).1
  have h_upper : (padicValNat p (n₁ + n₂ + n₃)! : ℝ) ≤ (n₁ + n₂ + n₃ : ℕ) / (p - 1) :=
    (padicValNat_factorial_mem_Icc_of_le_exp hL hp3 hn).2
  rw [cast_add, cast_add, add_div, add_div] at h_upper
  linarith [h_lower (n := n₁) (by lia), h_lower (n := n₂) (by lia), h_lower (n := n₃) (by lia)]

namespace Data

variable {P : Parameters}

/-- The number `n♯ = ⌈6 b / k⌉` of factors given up at each place, for the numbers `b` and `k` of
the data `D`. -/
noncomputable def lossFactorCount (D : Data P) : ℕ := ⌈6 * D.b / D.k⌉₊

/-- The product `B = (l⁻ + 1) ⋯ (l⁻ + n♯)` of the `n♯` integers after `l⁻ = (l - n♯)₊`, where
`n♯ = D.lossFactorCount`. -/
noncomputable def lossProduct (D : Data P) (l : ℕ) : ℕ :=
  (l - D.lossFactorCount + 1).ascFactorial D.lossFactorCount

/-- `x ^ 42 ≤ n♯ = ⌈6 b / k⌉` for the numbers `x`, `b` and `k` of the data `D`, as `b` is far larger
than `x` and `k`. -/
lemma x_pow_le_lossFactorCount (D : Data P) : D.x ^ 42 ≤ D.lossFactorCount :=
  (D.le_of_hasLogBound : D.x ^ 42 ≤ (⌈6 * D.b / D.k⌉₊ : ℝ))

end Data

end New

namespace ThetaFunction

variable {P : Parameters} {s : ℕ} (W : P.Φ s → ℕ)

/-- The overlap of the weight at `τ` with its partner at exponent `e ∈ I_p`. -/
private noncomputable def partnerMinTerm (p : ℕ) (τ : P.Φ s) (e : ℕ) : ℝ :=
  if e ∈ positivePartnerExponents P.d p then
    min (W τ / p ^ e : ℝ) (W (P.partner s p e τ)) else 0

private lemma partnerMinTerm_nonneg (p : ℕ) (τ : P.Φ s) (e : ℕ) :
    0 ≤ partnerMinTerm W p τ e := by
  unfold partnerMinTerm
  positivity

private lemma partnerMinTerm_le_div (p : ℕ) (τ : P.Φ s) (e : ℕ) :
    partnerMinTerm W p τ e ≤ W τ / p ^ e := by
  unfold partnerMinTerm
  split_ifs
  · exact min_le_left _ _
  · positivity

/-- At exponent `e + n`, the overlap is at most a geometric term of ratio `1 / 2`. -/
private lemma partnerMinTerm_add_le {p : ℕ} [hp : Fact p.Prime] (τ : P.Φ s)
    {b : ℝ} (hW : (W τ : ℝ) ≤ b) (n e : ℕ) :
    partnerMinTerm W p τ (e + n) ≤ 2 * b / p ^ n / 2 / 2 ^ e := by
  have hp2 : (2 : ℝ) ≤ p := mod_cast hp.out.two_le
  have hb : 0 ≤ b := (Nat.cast_nonneg _).trans hW
  calc partnerMinTerm W p τ (e + n) ≤ W τ / p ^ (e + n) := partnerMinTerm_le_div W p τ _
    _ ≤ b / (2 ^ e * p ^ n) := by grw [hW, pow_add, ← pow_le_pow_left₀ zero_le_two hp2 e]
    _ = 2 * b / p ^ n / 2 / 2 ^ e := by field

private lemma summable_partnerMinTerm {p : ℕ} [Fact p.Prime] (τ : P.Φ s) :
    Summable (partnerMinTerm W p τ) :=
  (summable_geometric_two' _).of_nonneg_of_le (partnerMinTerm_nonneg W p τ)
    (partnerMinTerm_add_le W τ le_rfl 0)

/-- Beyond half the cutoff `l₀ s`, the sum of the overlaps is at most `2 b / (k p)`
when the weight is bounded by `b` and `0 < k ≤ 2 ^ s`. -/
private lemma tsum_partnerMinTerm_add_le {p : ℕ} [hp : Fact p.Prime] (τ : P.Φ s)
    {b : ℝ} (hW : (W τ : ℝ) ≤ b) {k : ℕ} (hk : (0 : ℝ) < k) (hk_le : (k : ℝ) ≤ 2 ^ s)
    {n : ℕ} (hn : l₀ s ≤ 2 * n) :
    ∑' e : ℕ, partnerMinTerm W p τ (e + n) ≤ 2 * b / (k * p) := by
  have hp2 : (2 : ℝ) ≤ p := mod_cast hp.out.two_le
  have hb : 0 ≤ b := (Nat.cast_nonneg _).trans hW
  have hs : s < n := by linarith [mul_lt_l₀ s]
  obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = n' + 1 := exists_eq_succ_of_ne_zero hs.ne_bot
  have hkp : (k : ℝ) ≤ p ^ n' :=
    calc (k : ℝ) ≤ 2 ^ s := hk_le
      _ ≤ 2 ^ n' := pow_le_pow_right₀ one_le_two (Nat.le_of_lt_succ hs)
      _ ≤ p ^ n' := pow_le_pow_left₀ zero_le_two hp2 n'
  calc ∑' e : ℕ, partnerMinTerm W p τ (e + (n' + 1)) ≤ 2 * b / p ^ (n' + 1) :=
        hasSum_le (partnerMinTerm_add_le W τ hW _)
          ((summable_nat_add_iff _).2 (summable_partnerMinTerm W τ)).hasSum
          (hasSum_geometric_two' _)
    _ ≤ 2 * b / (k * p) := by grw [_root_.pow_succ, ← hkp]

/-- If the endpoints cannot both belong to `S`, the overlap is bounded by the common weight off
`S`. -/
private lemma partnerMinTerm_le_of_not_both_mem {p : ℕ} [hp : Fact p.Prime] {τ : P.Φ s} {e : ℕ} {S : Finset (P.Φ s)} {w : ℝ}
    (hW : ∀ u ∉ S, (W u : ℝ) = w) (hw : 0 ≤ w)
    (h_not_both : e ∈ positivePartnerExponents P.d p → τ ∈ S → P.partner s p e τ ∉ S) :
    ThetaFunction.partnerMinTerm W p τ e ≤ w := by
  by_cases h_start : τ ∈ S
  · unfold ThetaFunction.partnerMinTerm
    split_ifs with h_exponent
    · exact min_le_of_right_le (hW _ (h_not_both h_exponent h_start)).le
    · exact hw
  · calc ThetaFunction.partnerMinTerm W p τ e ≤ W τ / p ^ e :=
          ThetaFunction.partnerMinTerm_le_div W p τ e
      _ ≤ W τ := div_le_self (cast_nonneg _) (one_le_pow₀ (mod_cast hp.out.one_le))
      _ = w := hW _ h_start


/-- Cut the overlap series at half the tower cutoff. The near pair contributes at most `C`, the
other exponents below the cutoff contribute at most the common weight `w` off `S` each, and the
geometric tail contributes at most `2 b / (k p)`. -/
lemma partnerMinAt_le_of_nearPair {p : ℕ} [Fact p.Prime]
    {S : Finset (P.Φ s)} {τ : P.Φ s} {e₀ k : ℕ} {C b w : ℝ} (hC : 0 ≤ C) (hw : 0 ≤ w)
    (h_weight_off : ∀ u ∉ S, (W u : ℝ) = w) (h_weight : (W τ : ℝ) ≤ b)
    (hk : (0 : ℝ) < k) (hk_le : (k : ℝ) ≤ 2 ^ s)
    (h_near : ∀ e : ℕ, P.IsNearPair s S p τ e → e = e₀ ∧ (W τ : ℝ) / p ^ e ≤ C) :
    partnerMinAt P.d p (fun e ↦ Equiv.mulLeft (P.placeOfInt s (-p ^ e))) W τ ≤
      C + l₀ s * w + 2 * b / (k * p) := by
  classical
  -- Cut the series at `n = ⌈l₀ / 2⌉`.
  let n := (l₀ s + 1) / 2
  have hn_lower : l₀ s ≤ 2 * n := by dsimp [n]; omega
  have hn_upper : 2 * n ≤ l₀ s + 1 := by dsimp [n]; omega
  have hn_le : n ≤ l₀ s := by omega
  have h_term_le (e : ℕ) (he : e ∈ range n) :
      partnerMinTerm W p τ e ≤ (if e = e₀ then C else 0) + w := by
    by_cases h_pair : P.IsNearPair s S p τ e
    · obtain ⟨rfl, h_term⟩ := h_near e h_pair
      rw [ite_eq_left rfl]
      exact le_add_of_le_of_nonneg ((partnerMinTerm_le_div W p τ e).trans h_term) hw
    · have h_cutoff : 2 * e < l₀ s := by
        have := mem_range.1 he
        omega
      exact le_add_of_nonneg_of_le (by positivity)
        (partnerMinTerm_le_of_not_both_mem W h_weight_off hw
          (fun h_exponent h_start h_end ↦ h_pair ⟨h_exponent, h_cutoff, h_start, h_end⟩))
  have h_single : ∑ e ∈ range n, (if e = e₀ then C else 0) ≤ C := by
    simp [sum_ite_eq', apply_ite (· ≤ C), hC]
  calc partnerMinAt P.d p (fun e ↦ Equiv.mulLeft (P.placeOfInt s (-p ^ e))) W τ =
        ∑ e ∈ range n, partnerMinTerm W p τ e + ∑' e : ℕ, partnerMinTerm W p τ (e + n) :=
      ((summable_partnerMinTerm W τ).sum_add_tsum_nat_add n).symm
    _ ≤ ∑ e ∈ range n, ((if e = e₀ then C else 0) + w) + 2 * b / (k * p) :=
      add_le_add (sum_le_sum h_term_le) (tsum_partnerMinTerm_add_le W τ h_weight hk hk_le hn_lower)
    _ ≤ C + l₀ s * w + 2 * b / (k * p) := by
      grw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, h_single, hn_le]

end ThetaFunction

namespace New.Data

variable {P : Parameters}

/-- The sum `R_τ` of `min (κ(τ) / p ^ e) (κ(-p ^ e τ))` over `e ∈ I_p` (the odd numbers if `p` is
inert, all `e ≥ 1` if `p = d`); `κ` is the weight of a place. -/
noncomputable def partnerMinSum (D : Data P) (p : ℕ) (τ : D.Φ) : ℝ :=
  partnerMinAt P.d p (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) D.weight τ

/-- A `b`-place has weight at least `b`, since its weight is exactly `b`. -/
lemma b_le_weight (D : Data P) {τ : D.Φ} (hτ : τ ∈ D.bPlaces) : D.b ≤ D.weight τ := by
  rw [D.weight_eq_ite, ite_eq_left hτ, D.cast_natB]

end New.Data
