module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Lib.Base

/-!
# Cycles of ring maps related by Frobenius
-/

@[expose] public section

namespace New

/-- A Frobenius cycle: a prime `p` with `P = p ^ frobExp ≥ 5`, where the residue field of `W` has
`P ^ N` elements. It also gives ring maps `embedding s : W → R` for `s` in `ℤ/N`, alternately even
and odd, with `embedding (s + 1) ≡ embedding s ^ P` modulo `p`, and an element `sqrtPrime` of `R`
with `sqrtPrime ^ 2 = p`. -/
structure FrobeniusCycle (N : ℕ) (W R : Type) [CommRing W] [IsLocalRing W] [CommRing R] where
  /-- The prime `p`. -/
  p : ℕ
  /-- The exponent `frobExp`, with `P = p ^ frobExp`. -/
  frobExp : ℕ
  /-- The ring maps `ι_s : W → R`, one for each letter `s ∈ ℤ/N`. -/
  embedding : ZMod N → W →+* R
  /-- Whether the letter `s` is even (`true`) or odd (`false`). -/
  isEven : ZMod N → Bool
  /-- A square root of `p` in `R`. -/
  sqrtPrime : R
  /-- `p` is prime. -/
  prime : p.Prime
  /-- `P = p ^ frobExp` is at least `5`. -/
  five_le_P : 5 ≤ p ^ frobExp
  /-- `sqrtPrime ^ 2 = p` in `R`. -/
  sqrtPrime_sq : sqrtPrime ^ 2 = p
  /-- `embedding (s + 1) ≡ embedding s ^ P` modulo `p`. -/
  frobenius_congr (s : ZMod N) (x : W) : (p : R) ∣ embedding (s + 1) x - embedding s x ^ p ^ frobExp
  /-- Even and odd letters alternate. -/
  isEven_succ (s : ZMod N) : isEven (s + 1) = !isEven s
  /-- The residue field of `W` has `(p ^ frobExp) ^ N` elements. -/
  card_residueField : Nat.card (IsLocalRing.ResidueField W) = (p ^ frobExp) ^ N

namespace FrobeniusCycle

open Finset IsLocalRing

variable {N k : ℕ} {W R R' : Type} [CommRing W] [IsLocalRing W] [CommRing R] [CommRing R']
  (φ : R →+* R') [NeZero N] (T : FrobeniusCycle N W R) (s : ZMod N)

/-- The prime power `P = p ^ frobExp` of the Frobenius cycle. -/
abbrev P : ℕ := T.p ^ T.frobExp

/-- The number `q = P ^ N` of elements of the residue field of `W`. -/
abbrev q : ℕ := T.P ^ N

/-- For a Frobenius cycle over `R` and a ring map `φ : R →+* R'`, the Frobenius cycle over `R'`
obtained by composing each ring map `embedding s` with `φ` and applying `φ` to `sqrtPrime`. -/
def map : FrobeniusCycle N W R' :=
  { T with
    embedding := φ.comp ∘ T.embedding
    sqrtPrime := φ T.sqrtPrime
    sqrtPrime_sq := by simp [← map_pow, sqrtPrime_sq]
    frobenius_congr s x := by simpa using map_dvd φ (T.frobenius_congr s x) }

omit [NeZero N] in
/-- The mapped embedding sends `x` to `φ (T.embedding s x)`. -/
@[simp]
lemma map_embedding (x : W) : (T.map φ).embedding s x = φ (T.embedding s x) := rfl

omit [NeZero N] in
/-- Mapping the coefficient ring preserves the parity `T.isEven s`. -/
@[simp]
lemma map_isEven : (T.map φ).isEven s = T.isEven s := rfl

omit [NeZero N] in
/-- The square root in the mapped cycle is `φ T.sqrtPrime`. -/
@[simp]
lemma map_sqrtPrime : (T.map φ).sqrtPrime = φ T.sqrtPrime := rfl

/-- Half of the letters are even. -/
lemma card_isEven_add_self : #{s : ZMod N | T.isEven s} + #{s : ZMod N | T.isEven s} = N := by
  have h_shift : #({s | T.isEven s} : Finset (ZMod N))ᶜ = #{s | T.isEven s} :=
    card_equiv (.addRight 1) (by simp [T.isEven_succ])
  simpa only [h_shift, ZMod.card] using card_add_card_compl {s | T.isEven s}

include T in
/-- The number of letters is positive and even, hence at least `2`. -/
lemma two_le_card_letters : 2 ≤ N :=
  Nat.le_of_dvd (NeZero.pos N) (even_iff_two_dvd.1 ⟨_, T.card_isEven_add_self.symm⟩)

/-- The number `c₀ = k² log_p q`, where `q = p ^ (T.frobExp * N)` is the size of the residue field
of `W`. Here `T.frobExp` is the exponent of the power `P = p ^ T.frobExp` that links consecutive
letters: the ring map of the letter `s + 1` is the `P`-th power of that of `s` modulo `p`. A
multinomial coefficient of degree less than `q` with at most `k²` parts has `p`-adic valuation at
most `c₀`. -/
def multinomialExponent (k : ℕ) : ℕ := k ^ 2 * (T.frobExp * N)

/-- For rank `k ≥ 2` one has `N c₀ ≥ 2`, where `N` is the number of letters and
`c₀ = T.multinomialExponent k = k ^ 2 * (frobExp * N)` with `P = p ^ frobExp`. -/
lemma two_le_mul_multinomialExponent (hk : 2 ≤ k) : 2 ≤ N * T.multinomialExponent k := by
  have h_frobExp : 0 < T.frobExp := Nat.pos_of_ne_zero fun h ↦ by simpa [h] using T.five_le_P
  have hN : 0 < N := NeZero.pos N
  calc 2 ≤ k ^ 2 := hk.trans (Nat.le_self_pow two_ne_zero k)
    _ ≤ k ^ 2 * (T.frobExp * N) := Nat.le_mul_of_pos_right _ (Nat.mul_pos h_frobExp hN)
    _ ≤ N * T.multinomialExponent k := Nat.le_mul_of_pos_left _ hN

omit [NeZero N] in
/-- Let `T` be a Frobenius cycle with `N` letters and prime `p = T.p`, and let
`q = T.q = p ^ (T.frobExp * N)` be the size of the residue field of `W`. Then the number
`c₀ = T.multinomialExponent k = k ^ 2 log_p q` is at most `3 / 2 * k ^ 2 * log q`, because
`log p ≥ log 2 ≥ 2 / 3`. -/
lemma multinomialExponent_le_mul_log (k : ℕ) :
    (T.multinomialExponent k : ℝ) ≤ 3 / 2 * k ^ 2 * Real.log T.q := by
  have h_p : Real.log 2 ≤ Real.log T.p := Real.log_le_log two_pos (by exact_mod_cast T.prime.two_le)
  have h_eq : Real.log T.q = T.frobExp * N * Real.log T.p := by
    rw [FrobeniusCycle.q, FrobeniusCycle.P, ← pow_mul, Nat.cast_pow, Real.log_pow, Nat.cast_mul]
  have h_log : (T.frobExp * N : ℝ) ≤ 3 / 2 * Real.log T.q := by
    nlinarith [Real.log_two_gt_d9, show (0 : ℝ) ≤ T.frobExp * N by positivity]
  calc (T.multinomialExponent k : ℝ) = k ^ 2 * (T.frobExp * N) := by simp [multinomialExponent]
    _ ≤ k ^ 2 * (3 / 2 * Real.log T.q) := by gcongr
    _ = 3 / 2 * k ^ 2 * Real.log T.q := by ring

section ResidueField

variable {N : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
  [NeZero N] (T : FrobeniusCycle N W O)

omit [NeZero N] in
/-- If the prime `T.p` is not a unit of the local ring `O`, then its square root `T.sqrtPrime` (with
`T.sqrtPrime ^ 2 = T.p`) lies in the maximal ideal `maximalIdeal O`. -/
lemma sqrtPrime_mem_maximalIdeal [IsLocalRing O] (hp : ¬IsUnit (T.p : O)) :
    T.sqrtPrime ∈ maximalIdeal O :=
  fun hw ↦ hp (by simpa only [T.sqrtPrime_sq] using hw.pow 2)

omit [NeZero N] in
/-- If `p` is not a unit of `O`, then the residue field of `O` has characteristic `p`, the prime of
the reduced Frobenius cycle. -/
lemma charP_residueField [IsLocalRing O] (hp : ¬IsUnit (T.p : O)) :
    CharP (ResidueField O) (T.map (residue O)).p := by
  refine (CharP.charP_iff_prime_eq_zero T.prime).2 ?_
  simpa only [map_natCast] using (residue_eq_zero_iff (T.p : O)).2 hp

end ResidueField

end FrobeniusCycle

end New
