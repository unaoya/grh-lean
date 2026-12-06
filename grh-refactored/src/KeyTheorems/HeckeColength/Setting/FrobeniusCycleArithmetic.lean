module

public import NumberTheory.NumberFields.General.Algebra.FrobeniusCycles

/-!
# Arithmetic of a cycle of ring maps

Congruences, residue fields and estimates for the successive Frobenius powers.

## Relation to the literature

Source: new. Part of the proof of `HeckeColength.FrobeniusCycle.elementary_divisors`, shown for
this proof.
-/

open MatrixAlgebra

@[expose] public section



/-- The natural representative of a difference after subtracting one, shifted back by one.
The former `HeckeColength.FrobeniusCycle.one_add_val_sub_one_sub` computed exponents for a cycle of ring maps. -/
@[simp]
lemma ZMod.one_add_val_sub_one_sub {N : ℕ} [NeZero N] {i : ZMod N} (s : ZMod N) :
    1 + (s - 1 - i).val = if s = i then N else (s - i).val := by
  zify
  simp [sub_right_comm, ZMod.cast_sub_one, sub_eq_zero]

namespace HeckeColength.FrobeniusCycle

open Finset IsLocalRing Ideal

section CycleArithmetic

variable {N k : ℕ} {W R : Type} [CommRing W] [IsLocalRing W] [CommRing R]
  [NeZero N] (T : FrobeniusCycle N W R) (n : ℕ) (s : ZMod N)

omit [NeZero N] in
lemma one_lt_P : (1 : ℝ) < T.P := mod_cast Nat.one_lt_ofNat.trans_le T.five_le_P

lemma one_lt_q : (1 : ℝ) < T.q := by simpa using one_lt_pow₀ T.one_lt_P (NeZero.ne N)

omit [NeZero N] in
/-- For a Frobenius cycle `T` and natural `n`, the ring map of the letter `s + n` is the `P ^ n`-th
power of that of the letter `s` modulo `p`. -/
lemma frobenius_pow_congr (x : W) : (T.p : R) ∣ T.embedding (s + n) x - T.embedding s x ^ T.P ^
  n := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- Raise the induction hypothesis to the power `P`, then take one step by `T.frobenius_congr`.
    have h_pow : (T.p : R) ∣ T.embedding (s + n) x ^ T.P - (T.embedding s x ^ T.P ^ n) ^ T.P :=
      ih.trans (sub_dvd_pow_sub_pow ..)
    simpa [← add_assoc, pow_succ, pow_mul] using (T.frobenius_congr (s + n) x).add h_pow

omit [NeZero N] in
lemma sqrtPrime_ne_zero [CharZero R] : T.sqrtPrime ≠ 0 := by
  intro hw
  have hp : (T.p : R) = 0 := by simp [← T.sqrtPrime_sq, hw]
  exact T.prime.ne_zero (Nat.cast_eq_zero.1 hp)

omit [NeZero N] in
lemma finite_residueField (T : FrobeniusCycle N W R) : Finite (IsLocalRing.ResidueField W) :=
  Nat.finite_of_card_ne_zero (by simp [T.card_residueField, T.prime.ne_zero])

/-- The ring map `T.embedding s : W → R` of the letter `s` sends the maximal ideal of `W` into
`(p)`. -/
lemma p_dvd_embedding_of_mem_maximalIdeal {y : W} (hy_mem : y ∈ maximalIdeal W) :
    (T.p : R) ∣ T.embedding s y := by
  -- As `ι s y ≡ (ι s y) ^ q` modulo `p`, the prime `p` divides `ι s y * ι s (1 - y ^ (q - 1))`,
  -- whose last factor is a unit.
  have hq : 1 < T.q := mod_cast T.one_lt_q
  have h_unit : IsUnit (1 - y ^ (T.q - 1)) :=
    isUnit_one_sub_self_of_mem_nonunits _ (pow_mem_of_mem _ hy_mem _ (Nat.sub_pos_of_lt hq))
  have h_factor : T.embedding s y * T.embedding s (1 - y ^ (T.q - 1)) = T.embedding s y -
    T.embedding s y ^ T.q := by
    simp [mul_sub, mul_pow_sub_one, T.prime.ne_zero]
  rw [← (h_unit.map (T.embedding s)).dvd_mul_right, h_factor]
  simpa [ZMod.natCast_self] using T.frobenius_pow_congr N s y

/-- For a Frobenius cycle `T`, let `P = T.P` be its prime power, which is at least `5`, and let
`q = T.q = P ^ N`. For every letter `s` one has `5 P ^ s ≤ q`, where `s` is read in
`{0, …, N - 1}`. -/
lemma five_mul_P_pow_le_q : 5 * T.P ^ s.val ≤ T.q :=
  calc 5 * T.P ^ s.val ≤ T.P ^ (s.val + 1) := by grw [pow_succ', T.five_le_P]
    _ ≤ T.P ^ N := Nat.pow_le_pow_right (pow_pos T.prime.pos T.frobExp) s.val_lt

lemma five_le_q : (5 : ℝ) ≤ T.q := mod_cast T.five_le_P.trans (Nat.le_self_pow (NeZero.ne N) T.P)

/-- Let `P = T.P` be the prime power of the Frobenius cycle, which is at least `5`, and let
`q = T.q = P ^ N`. As `s` runs over the letters, the exponent `1 + (s - 1 - i).val` runs over
`1, …, N`, and the sum `P + P ^ 2 + ⋯ + P ^ N` is at most `2 (q - 1)`. -/
lemma sum_P_pow_le (T : FrobeniusCycle N W R) (i : ZMod N) :
    ∑ s : ZMod N, (T.P : ℝ) ^ (1 + (s - 1 - i).val) ≤ 2 * (T.q - 1) := by
  -- With `S = 1 + P + ⋯ + P ^ (N - 1)` the sum is both `P S` and `S + (q - 1)`.
  set S : ℝ := ∑ s : ZMod N, (T.P : ℝ) ^ (s - i).val with hS
  have h_mul : ∑ s : ZMod N, (T.P : ℝ) ^ (1 + (s - 1 - i).val) = T.P * S := by
    simp only [pow_add, pow_one, ← mul_sum]
    exact congrArg _ ((Equiv.subRight 1).sum_comp fun s : ZMod N ↦ (T.P : ℝ) ^ (s - i).val)
  have h_term (s : ZMod N) : (T.P : ℝ) ^ (1 + (s - 1 - i).val) =
      T.P ^ (s - i).val + if s = i then (T.q - 1 : ℝ) else 0 := by
    rw [ZMod.one_add_val_sub_one_sub]
    split_ifs with hs <;> simp [hs]
  have h_add : ∑ s : ZMod N, (T.P : ℝ) ^ (1 + (s - 1 - i).val) = S + (T.q - 1) := by
    simp only [h_term, sum_add_distrib, Fintype.sum_ite_eq', hS]
  have hP : 5 * S ≤ T.P * S := mul_le_mul_of_nonneg_right (mod_cast T.five_le_P) (by positivity)
  linarith [T.one_lt_q]

variable {n}

omit [NeZero N] in
/-- An upper bound at half the cycle length gives a degree bound at the full cycle length. -/
lemma average_degree_lt {ℓ : ℕ} (hℓ : ℓ + ℓ = N)
    (h_size : N * k * (ℓ + 2) * n + n + k < T.P ^ ℓ) :
    N * n * k * (ℓ + 2) * T.P ^ ℓ + k < T.P ^ N := by
  calc _ < N * n * k * (ℓ + 2) * T.P ^ ℓ + T.P ^ ℓ := by lia
    _ = (N * k * (ℓ + 2) * n + 1) * T.P ^ ℓ := by ring
    _ ≤ T.P ^ ℓ * T.P ^ ℓ := Nat.mul_le_mul_right _ (by lia)
    _ = T.P ^ N := by rw [← pow_add, hℓ]

end CycleArithmetic

section ResidueFields

variable {N : ℕ} {W K : Type} [CommRing W] [IsLocalRing W] [Field K]
  (T : FrobeniusCycle N W K)

/-- The even letter in the pair of offsets. -/
def evenLetterOffset (i : ZMod N) (b : ℕ) : ℕ :=
  if T.isEven (i - (2 * b : ℕ)) then 2 * b else 2 * b + 1

/-- Even and odd letters alternate, so for every `b` the letter `i - j` is even for one of
`j = 2 b` and `j = 2 b + 1`. -/
theorem evenLetterOffset_spec (i : ZMod N) (b : ℕ) :
    T.evenLetterOffset i b / 2 = b ∧ T.isEven (i - T.evenLetterOffset i b) := by
  have h_succ : T.isEven (i - (2 * b : ℕ)) = !T.isEven (i - (2 * b + 1 : ℕ)) := by
    rw [← T.isEven_succ, Nat.cast_succ, sub_add_eq_sub_sub, sub_add_cancel]
  unfold evenLetterOffset
  cases h_even : T.isEven (i - (2 * b : ℕ))
  · exact ⟨by simp; omega, by rwa [h_even, eq_comm, Bool.not_eq_false'] at h_succ⟩
  · exact ⟨by simp, by simpa using h_even⟩

/-- Elements of the local ring `W` with the same image under the ring map `T.embedding s` to the
field `K` have the same residue. -/
theorem residue_eq_of_embedding_eq {s : ZMod N} {u v : W}
    (huv : T.embedding s u = T.embedding s v) :
    residue W u = residue W v := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
  exact fun h_unit ↦ (h_unit.map (T.embedding s)).ne_zero (by rw [map_sub, huv, sub_self])

/-- In characteristic `T.p`, the values of the embedding `T.embedding s` of each letter `s` are
fixed by raising to the power `q ^ j`, with `q = T.q = P ^ N`. -/
lemma embedding_pow_q_pow (T : FrobeniusCycle N W K) [CharP K T.p]
    (s : ZMod N) (y : W) (j : ℕ) :
    T.embedding s y ^ T.q ^ j = T.embedding s y := by
  have h_dvd := T.frobenius_pow_congr (N * j) s y
  rw [show s + (N * j : ℕ) = s by simp [ZMod.natCast_self], CharP.cast_eq_zero K T.p,
    zero_dvd_iff, sub_eq_zero] at h_dvd
  rw [q, ← pow_mul, ← h_dvd]

end ResidueFields

end HeckeColength.FrobeniusCycle
