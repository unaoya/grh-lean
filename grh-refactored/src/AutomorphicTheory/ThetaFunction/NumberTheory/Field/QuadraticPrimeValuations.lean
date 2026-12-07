module

public import AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeNotation
public import Foundations.PowerSeries.General.Algebra.IntegralPowerSeries

/-!
# Valuations at primes of an imaginary quadratic field

For `K = ℚ(√-d)` with `d ≡ 7 mod 8`, a prime that does not split in `K` is odd.
At such a prime the norm `q_p = primeNorm d p` and the parameter `π_p = piPrime d p` give
norm estimates in `ℂ_[p]`. The reduction modulo `π_p` of its valuation ring is nontrivial
and has characteristic `p`.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups

@[expose] public section


namespace ThetaFunction

section FrobeniusCongruence

variable {d p : ℕ} [PrimeSevenModEight d] [Fact p.Prime]

/-- A prime `p` with `chiK d p ≠ 1`, that is, with Legendre symbol `(p / d) ≠ 1`, so that `p` does
not split in `ℚ(√-d)`, is odd (`p ≠ 2`), as `2` splits. -/
lemma ne_two_of_chiK_ne_one (hp : chiK d p ≠ 1) : p ≠ 2 := by
  rintro rfl
  exact hp QuadField.chiK_two

/-- Let `d ≡ 7` modulo `8` be a prime. If the prime `p` does not split in `ℚ(√-d)`, that is
`chiK d p ≠ 1`, then `primeNorm d p`, which is `p ^ 2` or `p`, is odd, since the prime `2`
splits. -/
lemma odd_primeNorm (hp : chiK d p ≠ 1) : Odd (primeNorm d p) := by
  rw [primeNorm_eq_pow]
  exact ((Fact.out : p.Prime).odd_of_ne_two (ne_two_of_chiK_ne_one hp)).pow

/-- If `p` is inert in `ℚ(√-d)`, then `p < q_p = primeNorm d p = p ^ 2`. -/
lemma lt_primeNorm_of_chiK_eq_neg_one (hp : chiK d p = -1) : p < primeNorm d p := by
  rw [primeNorm, ite_eq_left hp]
  exact lt_self_pow₀ (Fact.out : p.Prime).one_lt one_lt_two

variable [PadicPlace p]

/-- Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split in `ℚ(√-d)`. Then
`|q_p| = |π_p| ^ 2` in `ℂ_[p]`, as `q_p = ± π_p ^ 2`. -/
lemma norm_primeNorm (hp : chiK d p ≠ 1) : ‖(primeNorm d p : ℂ_[p])‖ = ‖ιₚ (piPrime d p)‖ ^ 2 := by
  obtain ⟨rfl, h_ram⟩ | ⟨hd, h_split | h_inert⟩ := chiK_cases d p
  · rw [piPrime, ite_eq_left rfl, ← norm_pow, map_I_mul_sqrt_sq, norm_neg, primeNorm, h_ram,
      ite_eq_right (by norm_num)]
  · exact absurd h_split hp
  · rw [piPrime, ite_eq_right hd, map_natCast, primeNorm, ite_eq_left h_inert, Nat.cast_pow,
      norm_pow]

/-- Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split in `ℚ(√-d)`. Then
`|π_p| ≤ p ^ (-1 / (p - 1))` in `ℂ_[p]`, as `p ≥ 3` (the prime `2` splits) and the valuation of
`π_p` is at least `1 / 2`. -/
lemma norm_piPrime_le_rpow (hp : chiK d p ≠ 1) :
    ‖ιₚ (piPrime d p)‖ ≤ p ^ (-(1 / (p - 1)) : ℝ) := by
  have h_three : (3 : ℝ) ≤ p :=
    mod_cast (Fact.out : p.Prime).two_le.lt_of_ne' (ne_two_of_chiK_ne_one hp)
  have h_exponent : 1 / (p - 1 : ℝ) ≤ piPrimeValuation d p :=
    (one_div_le_one_div_of_le two_pos (by linarith)).trans (half_le_piPrimeValuation d p)
  rw [norm_piPrime]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg h_exponent)

/-- Let `d ≡ 7` modulo `8` and `p` be primes. Then `|π_p| ≤ |√-d|` in `ℂ_[p]`, via the homomorphism
`ιₚ : ℂ →+* ℂ_[p]` that `PadicPlace p` chooses. -/
lemma norm_piPrime_le_norm_sqrt_neg : ‖ιₚ (piPrime d p)‖ ≤ ‖ιₚ (.I * √d)‖ := by
  obtain rfl | hd := eq_or_ne p d
  · rw [piPrime, ite_eq_left rfl]
  · have h_sq : ‖ιₚ (.I * √d)‖ ^ 2 = 1 := by
      rw [← norm_pow, map_I_mul_sqrt_sq, norm_neg,
        ((Nat.coprime_primes Fact.out Fact.out).2 hd).norm_natCast_eq_one]
    rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h_sq]
    exact (norm_piPrime_lt_one d).le

/-- Let `d ≡ 7` modulo `8` and `p` be primes. Then `|π_p| ≤ |n|` in `ℂ_[p]` for `0 < n < q_p`. -/
lemma norm_piPrime_le_norm_natCast {n : ℕ} (hn_ne : n ≠ 0) (hn : n < primeNorm d p) :
    ‖ιₚ (piPrime d p)‖ ≤ ‖(n : ℂ_[p])‖ := by
  have hp : p.Prime := Fact.out
  by_cases h_inert : chiK d p = -1
  · have hd : p ≠ d := by
      rintro rfl
      simp [chiK, ZMod.natCast_self] at h_inert
    have hn_lt : n < p ^ 2 := by rwa [primeNorm, ite_eq_left h_inert] at hn
    have h_pow_le : p ^ padicValNat p n ≤ n := Nat.le_of_dvd hn_ne.bot_lt pow_padicValNat_dvd
    have h_val : padicValNat p n ≤ 1 :=
      Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hp.one_lt).1 (h_pow_le.trans_lt hn_lt))
    rw [piPrime, ite_eq_right hd, map_natCast, norm_p_eq_inv,
      norm_natCast_eq_inv_pow_padicValNat hn_ne]
    calc (p : ℝ)⁻¹ = (p : ℝ)⁻¹ ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ)⁻¹ ^ padicValNat p n :=
        pow_le_pow_of_le_one (by positivity) p.cast_inv_le_one h_val
  · have hn_lt : n < p := by rwa [primeNorm, ite_eq_right h_inert] at hn
    rw [(Nat.coprime_of_lt_prime hn_ne hn_lt hp).norm_natCast_eq_one]
    exact (norm_piPrime_lt_one d).le

/-- Let `d ≡ 7` modulo `8` and `p` be primes. Then `|π_p| ≤ |(k + 2) (k + 1)|` in `ℂ_[p]` for
`k + 2 < q_p`, as one of the two factors is prime to `p`. -/
lemma norm_piPrime_le_norm_mul_succ {k : ℕ} (hk : k + 2 < primeNorm d p) :
    ‖ιₚ (piPrime d p)‖ ≤ ‖((k + 2 : ℕ) : ℂ_[p]) * (k + 1 : ℕ)‖ := by
  have hp : p.Prime := Fact.out
  rw [norm_mul]
  by_cases h_dvd : p ∣ k + 1
  · have h_coprime : p.Coprime (k + 2) := hp.coprime_iff_not_dvd.2
      fun h_dvd_succ ↦ hp.not_dvd_one ((Nat.dvd_add_right h_dvd).1 h_dvd_succ)
    rw [h_coprime.norm_natCast_eq_one, one_mul]
    exact norm_piPrime_le_norm_natCast k.succ_ne_zero (by omega)
  · rw [(hp.coprime_iff_not_dvd.2 h_dvd).norm_natCast_eq_one, mul_one]
    exact norm_piPrime_le_norm_natCast (k + 1).succ_ne_zero hk

end FrobeniusCongruence

section Numbers

variable {p : ℕ} [Fact p.Prime] {d : ℕ} [PrimeSevenModEight d]

/-- For a prime `d ≡ 7` mod `8` the Legendre symbol `chiK d p = (p / d)` vanishes at `p = d`. -/
lemma chiK_eq_zero_of_ramified (hd : p = d) : chiK d p = 0 :=
  (chiK_cases d p).elim (·.2) fun h ↦ absurd hd h.1

/-- Let `d ≡ 7` mod `8` be a prime. A prime `p` with Legendre symbol `chiK d p = (p / d) ≠ 1` is
ramified in `ℚ(√-d)`, with norm `q_p = primeNorm d p = p`, or inert, with `(p / d) = -1` and
`q_p = p²`. -/
lemma ramified_or_inert (hp : chiK d p ≠ 1) :
    p = d ∧ primeNorm d p = p ∨ p ≠ d ∧ chiK d p = -1 ∧ primeNorm d p = p ^ 2 := by
  rcases chiK_cases d p with ⟨hd, h_zero⟩ | ⟨hd, h_split | h_inert⟩
  · exact .inl ⟨hd, by simp [primeNorm, h_zero]⟩
  · exact absurd h_split hp
  · exact .inr ⟨hd, h_inert, by rw [primeNorm, ite_eq_left h_inert]⟩

variable [PadicPlace p]

omit [PrimeSevenModEight d] in
lemma piPrime_sq_of_ramified (hd : p = d) : ιₚ (piPrime d p) ^ 2 = -(p : ℂ_[p]) := by
  rw [piPrime, ite_eq_left hd, map_I_mul_sqrt_sq, ← hd]

/-- Let `d ≡ 7` mod `8` be a prime and `p` a prime that is non-split in `ℚ(√-d)`. Let
`π_p = piPrime d p` be `√-d` if `p = d` and `p` otherwise, mapped to `ℂ_p` by the place `ιₚ`, and
let `q_p = primeNorm d p` be the norm of a prime above `p`. For `n > 2` we have
`‖π_p ^ n / q_p‖ ≤ ‖π_p‖`: the number `π_p ^ n / q_p` is `p ^ (n - 2)` if `p` is inert, and
`-π_p ^ (n - 2)` if `p = d`. -/
lemma norm_piPrime_pow_div_le (hp : chiK d p ≠ 1) {n : ℕ} (hn : 2 < n) :
    ‖ιₚ (piPrime d p) ^ n / primeNorm d p‖ ≤ ‖ιₚ (piPrime d p)‖ := by
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 2 + (k + 1) := ⟨n - 3, by omega⟩
  have h_eq : ‖ιₚ (piPrime d p) ^ (2 + (k + 1)) / primeNorm d p‖ =
      ‖ιₚ (piPrime d p)‖ ^ (k + 1) := by
    rcases ramified_or_inert hp with ⟨hd, hq⟩ | ⟨hpd_ne, -, hq⟩
    · -- Here `π_p ^ 2 = -p`.
      simp [hq, pow_add, piPrime_sq_of_ramified hd, hp0]
    · simp [hq, piPrime, hpd_ne, pow_add, hp0]
  rw [h_eq]
  exact pow_le_of_le_one (norm_nonneg _) (norm_piPrime_lt_one d).le k.succ_ne_zero

end Numbers

section Reduction

variable {p : ℕ} [Fact p.Prime] {d : ℕ} [PrimeSevenModEight d] [PadicPlace p]

/-- The reduction map `𝒪 → 𝒪 / π_p`, where `𝒪 = PadicComplexInt p` and `π_p = piPrimeInt d`. -/
noncomputable abbrev reducePiPrime (d : ℕ) [PrimeSevenModEight d] :
    PadicComplexInt p →+* PadicComplexInt p ⧸ Ideal.span {piPrimeInt d} :=
  Ideal.Quotient.mk (Ideal.span {piPrimeInt d})

lemma reducePiPrime_eq_iff {a b : PadicComplexInt p} :
    reducePiPrime d a = reducePiPrime d b ↔ piPrimeInt d ∣ a - b := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

/-- The ring `𝒪 / π_p` is nontrivial, because `π_p` has norm less than one. -/
instance : Nontrivial (PadicComplexInt p ⧸ Ideal.span {(piPrimeInt d : PadicComplexInt p)}) := by
  rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top,
    isUnit_integer_iff_norm_eq_one]
  exact (norm_piPrime_lt_one d).ne

/-- The ring `𝒪 / π_p` has characteristic `p`, because `π_p` divides `p`. -/
instance : CharP (PadicComplexInt p ⧸ Ideal.span {(piPrimeInt d : PadicComplexInt p)}) p := by
  rw [CharP.charP_iff_prime_eq_zero Fact.out, ← map_natCast (reducePiPrime d),
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact piPrimeInt_dvd_natCast d

/-- A residue congruence modulo `π_p` preserves being a unit. -/
lemma isUnit_of_piPrimeInt_dvd_sub {a b : PadicComplexInt p} (ha : IsUnit a)
    (h_dvd : piPrimeInt d ∣ a - b) : IsUnit b := by
  have h_local : IsLocalHom (reducePiPrime (p := p) d) :=
    .of_surjective _ Ideal.Quotient.mk_surjective
  rw [← isUnit_map_iff (reducePiPrime d), ← reducePiPrime_eq_iff.2 h_dvd]
  exact ha.map _

end Reduction

end ThetaFunction
