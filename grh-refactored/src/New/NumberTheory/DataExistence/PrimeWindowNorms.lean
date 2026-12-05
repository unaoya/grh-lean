module

public import NumberTheory.ClassField.Analytic.PrimeNumberTheorem.Primes
public import New.Setting.Data
public import New.NumberTheory.Levels.LevelN.LevelRange

/-!
# Primes in logarithmic windows and their norm elements

Choosing primes in disjoint windows supplies the family for the ideal-class
pigeonhole argument. A pair with equal ideal class has product the norm of an
integer of `K`. For a prime congruent to one modulo four, the sum of two
squares gives the norm element in `E`.
-/

open New Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

namespace CyclotomicTower.Parameters
end CyclotomicTower.Parameters
namespace CyclotomicTower.Parameters.IsLevelPrimeInWindow
end CyclotomicTower.Parameters.IsLevelPrimeInWindow

@[expose] public section

namespace New

open Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField

/-- The ideal class of a finite place. -/
noncomputable def primePlaceClass {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) : ClassGroup (𝓞 K) :=
  mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

/-- Ordered pairs of indices for a family of `h + 1` finite places. -/
def primePlacePairs (h : ℕ) : List (Fin (h + 1) × Fin (h + 1)) :=
  (List.finRange (h + 1)).flatMap fun i ↦ (List.finRange (h + 1)).map fun j ↦ (i, j)

open scoped Classical in
/-- The first pair of distinct indices whose prime ideals have the same ideal class. -/
noncomputable def firstRepeatedPrimeClass {K : Type*} [Field K] [NumberField K]
    (I : Fin (classNumber K + 1) → FinPlace K) : Fin (classNumber K + 1) × Fin (classNumber K + 1) :=
  ((primePlacePairs (classNumber K)).find? fun ij ↦
    decide (ij.1 ≠ ij.2 ∧ primePlaceClass (I ij.1) = primePlaceClass (I ij.2))).getD (0, 0)

open scoped Classical in
/-- Pigeonhole ensures that the first pair of repeated classes yields a principal product. -/
lemma firstRepeatedPrimeClass_spec {K : Type*} [Field K] [NumberField K]
    {I J : Fin (classNumber K + 1) → FinPlace K}
    (h_principal : ∀ i : Fin (classNumber K + 1), ((I i).asIdeal * (J i).asIdeal).IsPrincipal) :
    let ij := firstRepeatedPrimeClass I
    ij.1 ≠ ij.2 ∧ ((I ij.1).asIdeal * (J ij.2).asIdeal).IsPrincipal := by
  let test (ij : Fin (classNumber K + 1) × Fin (classNumber K + 1)) :=
    decide (ij.1 ≠ ij.2 ∧ primePlaceClass (I ij.1) = primePlaceClass (I ij.2))
  obtain ⟨i, j, hij, h_same⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (primePlaceClass ∘ I) (by simp [← classNumber.eq_1])
  have h_mem : (i, j) ∈ primePlacePairs (classNumber K) :=
    List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
  have h_iff (v w : FinPlace K) :
      (v.asIdeal * w.asIdeal).IsPrincipal ↔ primePlaceClass v * primePlaceClass w = 1 := by
    simp only [primePlaceClass, ← map_mul, MulMemClass.mk_mul_mk, mk0_eq_one_iff]
  cases h_find : (primePlacePairs (classNumber K)).find? test with
  | none =>
    exact ((List.find?_eq_none.mp h_find _ h_mem) (decide_eq_true ⟨hij, h_same⟩)).elim
  | some ij =>
    have h_first : firstRepeatedPrimeClass I = ij := congrArg (fun o ↦ o.getD (0, 0)) h_find
    have h_test : test ij = true := List.find?_some h_find
    obtain ⟨hne, heq⟩ : ij.1 ≠ ij.2 ∧ primePlaceClass (I ij.1) = primePlaceClass (I ij.2) :=
      of_decide_eq_true h_test
    dsimp only
    rw [h_first]
    exact ⟨hne, by simpa only [h_iff, heq] using h_principal ij.2⟩

open CyclotomicTower.Parameters in
/-- The conditions on each of the two primes `p₀`, `p₁` of admissible data, whose product
`M = p₀ p₁` is called the principal level: `p` is a prime `≡ 1` modulo `q₂² = P.q₂ s ^ 2` in
`[b ^ 10, b ^ 11]`, where `b = exp L`. The former name `IsPrincipalLevelPrime` referred to the
prime as a factor of the principal level. -/
structure _root_.CyclotomicTower.Parameters.IsLevelPrimeInWindow (P : Parameters) (s : ℕ) (L : ℝ) (p : ℕ) : Prop where
  /-- `p` is prime. -/
  prime : p.Prime
  /-- `p ≡ 1` modulo `q₂²`. -/
  modEq_one : p ≡ 1 [MOD P.q₂ s ^ 2]
  /-- `p` lies in `[b ^ 10, b ^ 11]`. -/
  mem_Icc : (p : ℝ) ∈ Set.Icc (exp L ^ 10) (exp L ^ 11)

open CyclotomicTower.Parameters CyclotomicTower.Parameters.IsLevelPrimeInWindow in
/-- The product `M = p₀ p₁` of the two primes of the principal level lies in `[b ^ 20, b ^ 22]`,
where `b = exp L`. -/
lemma _root_.CyclotomicTower.Parameters.IsLevelPrimeInWindow.mul_mem_Icc {P : Parameters} {s p₀ p₁ : ℕ} {L : ℝ}
    (hp₀ : P.IsLevelPrimeInWindow s L p₀) (hp₁ : P.IsLevelPrimeInWindow s L p₁) :
    ((p₀ * p₁ : ℕ) : ℝ) ∈ Set.Icc (exp L ^ 20) (exp L ^ 22) :=
  ⟨by grw [Nat.cast_mul, ← hp₀.mem_Icc.1, ← hp₁.mem_Icc.1, ← pow_add],
    by grw [Nat.cast_mul, hp₀.mem_Icc.2, hp₁.mem_Icc.2, ← pow_add]⟩

open scoped Classical in
/-- The first prime in the specified logarithmic window and congruence class. The search is in
increasing order up to `⌊exp U⌋₊` and returns zero if there is no match.
`firstPrimeInLogWindow_spec` gives the conditions on the output when a matching prime exists. -/
noncomputable def firstPrimeInLogWindow (m : ℕ) (L U : ℝ) : ℕ :=
  ((List.range (⌊exp U⌋₊ + 1)).find? fun n ↦
    decide (n.Prime ∧ n ≡ 1 [MOD m] ∧ L ≤ log n ∧ log n ≤ U)).getD 0

open scoped Classical in
/-- An existing prime in the window ensures that the bounded search succeeds. -/
lemma firstPrimeInLogWindow_spec {m : ℕ} {L U : ℝ}
    (h_exists : ∃ n : ℕ, n.Prime ∧ n ≡ 1 [MOD m] ∧ log n ∈ Set.Icc L U) :
    let N := firstPrimeInLogWindow m L U
    N.Prime ∧ N ≡ 1 [MOD m] ∧ log N ∈ Set.Icc L U := by
  obtain ⟨n, hp, hmod, hL, hU⟩ := h_exists
  let test (j : ℕ) := decide (j.Prime ∧ j ≡ 1 [MOD m] ∧ L ≤ log j ∧ log j ≤ U)
  let candidates := List.range (⌊exp U⌋₊ + 1)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hp.pos
  have hn : n ≤ ⌊exp U⌋₊ := Nat.le_floor ((log_le_iff_le_exp hn_pos).1 hU)
  have h_mem : n ∈ candidates := List.mem_range.2 (Nat.lt_succ_of_le hn)
  have h_test : test n = true := decide_eq_true ⟨hp, hmod, hL, hU⟩
  cases h_find : candidates.find? test with
  | none => exact False.elim ((List.find?_eq_none.mp h_find _ h_mem) h_test)
  | some N =>
    have h_result := List.find?_some h_find
    have h_first : firstPrimeInLogWindow m L U = N :=
      congrArg (fun o ↦ o.getD 0) h_find
    dsimp only
    rw [h_first]
    exact of_decide_eq_true h_result

/-- The coordinates in the basis `1, β` of the imaginary quadratic integers. -/
private lemma exists_intCoordinates_betaK (d : ℕ) [PrimeSevenModEight d] (x : 𝓞 (QuadField d)) :
    ∃ a b : ℤ, x = (a : 𝓞 (QuadField d)) + b * betaK d := by
  have hx : x ∈ Algebra.adjoin ℤ ({betaK d} : Set (𝓞 (QuadField d))) := by
    rw [(different_eq_span_and_adjoin_betaK (d := d)).2]
    trivial
  have h_sq : betaK d ^ 2 = betaK d - (((d + 1) / 4 : ℕ) : 𝓞 (QuadField d)) := by
    linear_combination -betaK_mul_one_sub d
  refine Algebra.adjoin_induction (p := fun x _ ↦ ∃ a b : ℤ, x = a + b * betaK d)
    ?_ ?_ ?_ ?_ hx
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    exact ⟨0, 1, by simpa using hx⟩
  · intro a
    exact ⟨a, 0, by simp⟩
  · rintro _ _ _ _ ⟨a, b, rfl⟩ ⟨c, e, rfl⟩
    exact ⟨a + c, b + e, by push_cast; ring⟩
  · rintro _ _ _ _ ⟨a, b, rfl⟩ ⟨c, e, rfl⟩
    refine ⟨a * c - b * e * ((d + 1) / 4 : ℕ), a * e + b * c + b * e, ?_⟩
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast]
    linear_combination ((b : 𝓞 (QuadField d)) * e) * h_sq

/-- The norm of `a + b β` with `β + β̄ = 1`. -/
def betaKNorm (d : ℕ) (a b : ℤ) : ℤ :=
  a ^ 2 + a * b + ((d + 1) / 4 : ℕ) * b ^ 2

private lemma betaKNorm_spec (d : ℕ) [Fact (d % 4 = 3)] (a b : ℤ) :
    ((a : 𝓞 (QuadField d)) + b * betaK d) * star ((a : 𝓞 (QuadField d)) + b * betaK d) =
      (betaKNorm d a b : 𝓞 (QuadField d)) := by
  simp only [star_add, star_mul', star_intCast, star_betaK, betaKNorm, Int.cast_add, Int.cast_pow,
    Int.cast_mul, Int.cast_natCast]
  linear_combination ((b : 𝓞 (QuadField d)) ^ 2) * betaK_mul_one_sub d

/-- Candidate coordinates in increasing order, with an integral bound on either coordinate. -/
def primePairNormCandidates (N : ℕ) : List (ℤ × ℤ) :=
  let B := 2 * N + 1
  let coords := (List.range (2 * B + 1)).map (fun j : ℕ ↦ (j : ℤ) - B)
  coords.flatMap fun a ↦ coords.map fun b ↦ (a, b)

/-- Read the first integral solution to the binary quadratic norm equation. -/
noncomputable def primePairNormElement (d : ℕ) [Fact (d % 4 = 3)] (N : ℕ) : 𝓞 (QuadField d) :=
  let ab := ((primePairNormCandidates N).find? fun ab ↦ betaKNorm d ab.1 ab.2 == (N : ℤ)).getD (0, 0)
  (ab.1 : 𝓞 (QuadField d)) + ab.2 * betaK d

/-- If `betaKNorm d a b = N`, the search returns an integer `α` with `α * star α = N`. -/
lemma primePairNormElement_spec_of_betaKNorm_eq (d : ℕ) [Fact (d % 4 = 3)] {N : ℕ} {a b : ℤ}
    (h_norm : betaKNorm d a b = (N : ℤ)) :
    primePairNormElement d N * star (primePairNormElement d N) = N := by
  have hd : d % 4 = 3 := Fact.out
  have hc : (1 : ℤ) ≤ ((d + 1) / 4 : ℕ) := by omega
  have hab : a ^ 2 + b ^ 2 ≤ 2 * (N : ℤ) := by
    have h_nonneg := mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg b)
    unfold betaKNorm at h_norm
    nlinarith [sq_nonneg (a + b)]
  let B := 2 * N + 1
  have h_coord (z : ℤ) (hz : z ^ 2 ≤ 2 * (N : ℤ)) :
      z ∈ (List.range (2 * B + 1)).map (fun j : ℕ ↦ (j : ℤ) - B) := by
    have hB : (B : ℤ) = 2 * N + 1 := by simp [B]
    have hlo : -(B : ℤ) ≤ z := by
      by_contra! hlt
      nlinarith [mul_nonneg (show 0 ≤ -z - 1 by omega) (show 0 ≤ -z by omega)]
    have hhi : z ≤ B := by
      by_contra! hlt
      nlinarith [mul_nonneg (show 0 ≤ z - 1 by omega) (show 0 ≤ z by omega)]
    let j := (z + B).toNat
    have hj : (j : ℤ) = z + B := Int.toNat_of_nonneg (by omega)
    have hj_lt : j < 2 * B + 1 := by omega
    have hj_sub : (j : ℤ) - B = z := by omega
    rw [← hj_sub]
    exact List.mem_map_of_mem (f := fun j : ℕ ↦ (j : ℤ) - B) (List.mem_range.mpr hj_lt)
  have h_mem : (a, b) ∈ primePairNormCandidates N :=
    List.mem_flatMap.mpr ⟨a, h_coord a (by nlinarith [sq_nonneg b]), List.mem_map.mpr
      ⟨b, h_coord b (by nlinarith [sq_nonneg a]), rfl⟩⟩
  let test (ab : ℤ × ℤ) := betaKNorm d ab.1 ab.2 == (N : ℤ)
  cases h_find : (primePairNormCandidates N).find? test with
  | none =>
    exact False.elim ((List.find?_eq_none.mp h_find _ h_mem) (by simp [test, h_norm]))
  | some ab =>
    have h_result : betaKNorm d ab.1 ab.2 = (N : ℤ) := by
      simpa [test] using List.find?_some h_find
    have h_eq : primePairNormElement d N = (ab.1 : 𝓞 (QuadField d)) + ab.2 * betaK d := by
      unfold primePairNormElement
      change (((primePairNormCandidates N).find? test).getD (0, 0)).1 +
        (((primePairNormCandidates N).find? test).getD (0, 0)).2 * betaK d = _
      rw [h_find]
      rfl
    rw [h_eq, betaKNorm_spec, h_result, Int.cast_natCast]

/-- Any solution of the norm equation guarantees that the bounded search succeeds. -/
lemma primePairNormElement_spec (d : ℕ) [PrimeSevenModEight d] {N : ℕ}
    (h : ∃ α : 𝓞 (QuadField d), α * star α = N) :
    primePairNormElement d N * star (primePairNormElement d N) = N := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨a, b, rfl⟩ := exists_intCoordinates_betaK d α
  have h_norm : betaKNorm d a b = (N : ℤ) := by
    rw [betaKNorm_spec] at hα
    exact_mod_cast hα
  exact primePairNormElement_spec_of_betaKNorm_eq d h_norm

/-- Among more split primes of `ℚ(√-d)` than the class number, choose a place above each.
Some two indices have prime product equal to the norm of the integral element
`primePairNormElement d (p i * p j)`. -/
lemma exists_indexPair_norm_of_splitPrimes (d : ℕ) [PrimeSevenModEight d]
    (p : Fin (classNumber (QuadField d) + 1) → ℕ)
    (I : Fin (classNumber (QuadField d) + 1) → FinPlace (QuadField d))
    (hp : ∀ i, (p i).Prime) (h_chi : ∀ i, chiK d (p i) = 1)
    (hI : ∀ i, (p i : 𝓞 (QuadField d)) ∈ (I i).asIdeal) :
    ∃ i j, i ≠ j ∧
      primePairNormElement d (p i * p j) * star (primePairNormElement d (p i * p j)) =
        (p i : 𝓞 (QuadField d)) * p j := by
  let J (i : Fin (classNumber (QuadField d) + 1)) : FinPlace (QuadField d) :=
    letI : Fact (p i).Prime := ⟨hp i⟩
    cofactorPlace (I i) (hI i)
  have h_split (i : Fin (classNumber (QuadField d) + 1)) :
      (I i).q = p i ∧ (J i).q = p i ∧ Ideal.span {↑(p i)} = (I i).asIdeal * (J i).asIdeal := by
    let : Fact (p i).Prime := ⟨hp i⟩
    have hI_norm : (I i).q = p i := by
      simp [q_eq_iff_chiK_ne_neg_one (I i) (hI i), h_chi i]
    obtain ⟨-, h_inert : (I i).q = p i ^ 2⟩ | h_two := (cofactorPlace_spec (I i) (hI i)).2
    · nlinarith only [hI_norm, h_inert, (hp i).one_lt]
    · exact h_two
  -- pigeonhole: some `I i * J j` with `i ≠ j` is principal; a generator has norm `p i * p j`
  let ij := firstRepeatedPrimeClass I
  obtain ⟨hij, α, hα : (I ij.1).asIdeal * (J ij.2).asIdeal = .span {α}⟩ :=
    firstRepeatedPrimeClass_spec (I := I) (J := J) fun i ↦ ⟨p i, (h_split i).2.2.symm⟩
  let N := p ij.1 * p ij.2
  have h_norm : ∃ a : 𝓞 (QuadField d), a * star a = N := ⟨α, by
    simp [N, ← absNorm_span_eq_mul_star, ← hα, (h_split ij.1).1, (h_split ij.2).2.1]⟩
  exact ⟨ij.1, ij.2, hij, by simpa [N] using primePairNormElement_spec d h_norm⟩

open CyclotomicTower.Parameters in
/-- The primes `p₀`, `p₁`. Let `0 < W` and `(2 h + 2) W ≤ L`, with `h` the class number of `K`.
If each window `[U, U + W]` with `10 L ≤ U ≤ 11 L` holds the logarithm of a prime `≡ 1` modulo
`q₂² = P.q₂ s ^ 2`, there are two distinct such primes `p₀`, `p₁` in `[b ^ 10, b ^ 11]`,
`b = exp L`, whose product is the norm `α ᾱ` of an integer `α` of `K`. -/
lemma _root_.CyclotomicTower.Parameters.exists_prime_pair_norm (P : Parameters) (s : ℕ) {W L : ℝ} (hW : 0 < W)
    (h_classNumber_le : (2 * classNumber P.K + 2) * W ≤ L)
    (h_window : ∀ U ∈ Set.Icc (10 * L) (11 * L), ∃ p : ℕ,
      p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧ log p ∈ Set.Icc U (U + W)) :
    ∃ (p₀ p₁ : ℕ) (α : 𝓞 P.K),
      p₀ ≠ p₁ ∧
      P.IsLevelPrimeInWindow s L p₀ ∧
      P.IsLevelPrimeInWindow s L p₁ ∧
      α * star α = p₀ * p₁ := by
  -- one prime from each of the `h + 1` disjoint windows starting at `10 L + 2 i W`
  have h_shift (i : Fin (classNumber P.K + 1)) : 0 ≤ i * W ∧ 2 * i * W + W ≤ L :=
    ⟨by positivity, by nlinarith [(mod_cast i.is_le : (i : ℝ) ≤ classNumber P.K)]⟩
  have h_exists (i : Fin (classNumber P.K + 1)) : ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧
      log p ∈ Set.Icc (10 * L + 2 * i * W) (10 * L + 2 * i * W + W) :=
    h_window (10 * L + 2 * i * W) ⟨by linarith [h_shift i], by linarith [h_shift i]⟩
  let p (i : Fin (classNumber P.K + 1)) :=
    firstPrimeInLogWindow (P.q₂ s ^ 2) (10 * L + 2 * i * W) (10 * L + 2 * i * W + W)
  have hp (i : Fin (classNumber P.K + 1)) : (p i).Prime :=
    (firstPrimeInLogWindow_spec (h_exists i)).1
  have h_mod (i : Fin (classNumber P.K + 1)) : p i ≡ 1 [MOD P.q₂ s ^ 2] :=
    (firstPrimeInLogWindow_spec (h_exists i)).2.1
  have h_log (i : Fin (classNumber P.K + 1)) :
      log (p i) ∈ Set.Icc (10 * L + 2 * i * W) (10 * L + 2 * i * W + W) :=
    (firstPrimeInLogWindow_spec (h_exists i)).2.2
  have h_level (i : Fin (classNumber P.K + 1)) : P.IsLevelPrimeInWindow s L (p i) := by
    have hp_pos : (0 : ℝ) < p i := mod_cast (hp i).pos
    refine ⟨hp i, h_mod i, ?_⟩
    simp only [Set.mem_Icc, ← exp_nat_mul, ← le_log_iff_exp_le hp_pos, ← log_le_iff_le_exp hp_pos,
      Nat.cast_ofNat]
    exact ⟨by linarith [h_shift i, (h_log i).1], by linarith [h_shift i, (h_log i).2]⟩
  have h_inj : p.Injective := .of_lt_imp_ne fun i j (hij : i.val + 1 ≤ j) h_eq ↦ by
    rify at hij
    have h_lower : 10 * L + 2 * j * W ≤ log (p i) := by simpa only [h_eq] using (h_log j).1
    nlinarith only [hW, (h_log i).2, h_lower, hij]
  -- each `p i` is `≡ 1` mod `q₁ d`, so it splits in `K` as `I i * J i`
  have h_place (i : Fin (classNumber P.K + 1)) :
      ∃ I : FinPlace P.K, (p i : 𝓞 P.K) ∈ I.asIdeal := by
    let : Fact (p i).Prime := ⟨hp i⟩
    exact FinPlace.exists_natCast_mem P.K (p i)
  choose I hI using h_place
  have h_chi (i : Fin (classNumber P.K + 1)) : chiK P.d (p i) = 1 :=
    P.chiK_eq_one_of_modEq_one ((h_mod i).of_dvd (P.q₁_mul_d_dvd_q₂.pow two_ne_zero))
  obtain ⟨i, j, hij, h_norm⟩ := exists_indexPair_norm_of_splitPrimes P.d p I hp h_chi hI
  exact ⟨p i, p j, primePairNormElement P.d (p i * p j),
    h_inj.ne hij, h_level i, h_level j, h_norm⟩

/-- First coordinate of a two-square representation, in increasing order. -/
def firstSquareCoordinate (N : ℕ) : ℕ :=
  ((List.range (N.sqrt + 1)).find? fun a ↦ a ^ 2 + (N - a ^ 2).sqrt ^ 2 == N).getD 0

/-- The remaining coordinate is the square root of the remainder. -/
def secondSquareCoordinate (N : ℕ) : ℕ := (N - firstSquareCoordinate N ^ 2).sqrt

/-- Fermat's theorem ensures the bounded search succeeds. -/
lemma squareCoordinates_spec {N : ℕ} (hN : N.Prime) (h_mod : N ≡ 1 [MOD 4]) :
    firstSquareCoordinate N ^ 2 + secondSquareCoordinate N ^ 2 = N := by
  have : Fact N.Prime := ⟨hN⟩
  obtain ⟨a, b, hab : a ^ 2 + b ^ 2 = N⟩ := Nat.Prime.sq_add_sq (h_mod.trans_ne (by norm_num))
  let test (a : ℕ) := a ^ 2 + (N - a ^ 2).sqrt ^ 2 == N
  have ha : a ≤ N.sqrt := Nat.le_sqrt.mpr (by nlinarith [hab] : a * a ≤ N)
  have ht : test a := by simp [test, ← hab]
  have hs : ((List.range (N.sqrt + 1)).find? test).isSome :=
    List.find?_isSome.mpr ⟨a, List.mem_range.mpr (by omega), ht⟩
  cases he : (List.range (N.sqrt + 1)).find? test with
  | none => simp [he] at hs
  | some k =>
    have hk := List.find?_some he
    have hfirst : firstSquareCoordinate N = k := congrArg (fun o ↦ o.getD 0) he
    simpa [secondSquareCoordinate, hfirst] using (beq_iff_eq.mp hk)

open CyclotomicTower.Parameters in
/-- Gaussian integer of norm N, using the explicit tower root. -/
noncomputable def _root_.CyclotomicTower.Parameters.primeNormElement (P : Parameters) (s N : ℕ) :
    𝓞 (P.E s) := firstSquareCoordinate N + secondSquareCoordinate N * HasPrimitiveRoot5040.fourthRoot (P.towerRoot5040_spec s).toInteger

open CyclotomicTower.Parameters in
/-- The product with the conjugate is the given prime. -/
lemma _root_.CyclotomicTower.Parameters.primeNormElement_spec (P : Parameters) (s : ℕ) {N : ℕ}
    (hN : N.Prime) (h_mod : N ≡ 1 [MOD 4]) :
    P.primeNormElement s N * star (P.primeNormElement s N) = N := by
  obtain ⟨hi_sq, hi_star⟩ := HasPrimitiveRoot5040.fourthRoot_spec (P.towerRoot5040_spec s).toInteger_isPrimitiveRoot
  have hab := congrArg (Nat.cast : ℕ → 𝓞 (P.E s)) (squareCoordinates_spec hN h_mod)
  push_cast at hab
  simp only [primeNormElement, star_add, star_mul, hi_star, star_natCast]
  linear_combination hab - (secondSquareCoordinate N : 𝓞 (P.E s)) ^ 2 * hi_sq

end New
