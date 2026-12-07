module

public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.PrimeLossBounds
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.CyclotomicTower.Setting.Parameters.SparsePlacesAndLevelBounds
public import NumberTheory.ClassField.NumberTheory.Zeros.WeightedPrimeSums
public import NumberTheory.DirichletL.LegendrePrimeSum
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-! # Remainders in weighted prime sums

## Main definitions and results

The sum `∑ Λ_K(n) (a / n - a / z)₊` in the residue class `1` modulo `q` equals
`a * (R_q(z) + log z / φ(q) + c_q)`. The comparison with the jet size separates
the Stirling error and the excess from the level window.

Notions from other files are the quadratic von Mangoldt weight `LegendrePrimeSum.lambdaKResidueClass`,
the remainder `LegendrePrimeSum.primeRemainder`, and the logarithmic derivative mean `LegendrePrimeSum.logDerivMean`.

## Relation to the literature

Source: undetermined.
-/

open ClassField CyclotomicTower ThetaFunction

@[expose] public section

open ThetaFunction

noncomputable section

open Real Finset

namespace ThetaFunction

variable {d : ℕ} [Fact d.Prime] {q : ℕ}

/-- The function `LegendrePrimeSum.lambdaKResidueClass d q` is the restriction of `Λ_K = LegendrePrimeSum.lambdaKResidueClass d 1` to
the integers `n ≡ 1` modulo `q`. -/
lemma lambdaKResidueClass_eq_ite (n : ℕ) :
    LegendrePrimeSum.lambdaKResidueClass d q n = if (n : ZMod q) = 1 then LegendrePrimeSum.lambdaKResidueClass d 1 n else 0 := by
  simp [LegendrePrimeSum.lambdaKResidueClass, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator,
    Subsingleton.elim (n : ZMod 1) 1]

/-- For `0 < z ≤ A` with `A` an integer, the sum of `Λ_K(n) (A / n - A / z)₊` over the `n ≤ A` with
`n ≡ 1` modulo `q` equals `A (R_q(z) + log z / φ(q) + c_q)`. -/
lemma sum_lambdaKResidueClass_mul_posPart [NeZero q] (A : ℕ) {z : ℝ} (hz : 0 < z) (hzA : z ≤ A) :
    ∑ n ∈ Icc 1 A, LegendrePrimeSum.lambdaKResidueClass d q n * (A / n - A / z : ℝ)⁺ =
      A * (LegendrePrimeSum.primeRemainder d q z + log z / q.totient + (LegendrePrimeSum.logDerivMean d q 1).re) := by
  have hA : (A : ℝ) ≠ 0 := (hz.trans_le hzA).ne'
  rw [LegendrePrimeSum.remainder_eq_sum A hz hzA, ← sum_div]
  field_simp
  ring

/-- Left multiplication sends those elements of the identity fiber landing in `T` bijectively
to `T` when `φ g = c` and `T` is contained in the fiber over `c`. For any other image of `g`,
there are no such elements. -/
private lemma card_filter_mul_mem_of_constant_image {G H : Type*}
    [Fintype G] [Group G] [Group H] [DecidableEq G] [DecidableEq H]
    (φ : G →* H) (T : Finset G) (c : H) (g : G) (hT : ∀ τ ∈ T, φ τ = c) :
    #{τ ∈ (univ.filter fun z ↦ φ z = 1) | g * τ ∈ T} = if φ g = c then #T else 0 := by
  have h_image (τ : G) (hτ : g * τ ∈ T) : φ τ = 1 ↔ φ g = c := by
    have h_mul : φ g * φ τ = c := (map_mul _ _ _).symm.trans (hT _ hτ)
    rw [← h_mul, left_eq_mul]
  split_ifs with hg
  · refine card_equiv (Equiv.mulLeft g) fun τ ↦ ?_
    simp only [Equiv.coe_mulLeft, mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun hτ ↦ ⟨(h_image τ hτ).2 hg, hτ⟩⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro τ hτ h_mem
    exact hg ((h_image τ h_mem).1 (mem_filter.1 hτ).2)

/-- A weight taking the values `a / x` on `T` and `a / x₁` elsewhere has a log sum given
by the constant contribution outside `T` and the correction on `T`. -/
private lemma sum_log_weight_of_two_values {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    (T : Finset Φ) (W : Φ → ℕ) {a x x₁ : ℝ} (ha : 0 < a) (hx : 0 < x) (hx₁ : 0 < x₁)
    (hW : ∀ τ, (W τ : ℝ) = a / if τ ∈ T then x else x₁) :
    ∑ τ : Φ, log (W τ) = (Fintype.card Φ : ℝ) * (log a - log x₁) -
      #T * (log x - log x₁) := by
  have h_log (τ : Φ) :
      log (W τ) = log a - log x₁ - if τ ∈ T then log x - log x₁ else 0 := by
    rw [hW]
    split_ifs <;> simp [log_div, ha.ne', hx.ne', hx₁.ne']
  simp [h_log, sum_sub_distrib, mul_sub]

/-- For a weight constant on each side of `T`, the translated sum over `S` separates into
a contribution for all of `S` and a correction for the elements landing in `T`. -/
private lemma sum_lambdaKResidueClass_mul_posPart_of_two_values {G : Type*} [Mul G] [DecidableEq G]
    (S T : Finset G) (W : G → ℕ) (g : G) (n : ℕ) {y k₀ k₁ : ℝ}
    (hW : ∀ τ, (W τ : ℝ) = if τ ∈ T then k₁ else k₀)
    (h_card : #{τ ∈ S | g * τ ∈ T} = if (n : ZMod q) = 1 then #T else 0) :
    ∑ τ ∈ S, LegendrePrimeSum.lambdaKResidueClass d 1 n * (y - W (g * τ) : ℝ)⁺ =
      #S * (LegendrePrimeSum.lambdaKResidueClass d 1 n * (y - k₀)⁺) +
        #T * (LegendrePrimeSum.lambdaKResidueClass d q n * (y - k₁)⁺ - LegendrePrimeSum.lambdaKResidueClass d q n * (y - k₀)⁺) := by
  have h_term (τ : G) : (y - W τ : ℝ)⁺ = (y - k₀)⁺ +
      if τ ∈ T then (y - k₁)⁺ - (y - k₀)⁺ else 0 := by
    rw [hW]
    split_ifs <;> ring
  have h_sum : ∑ τ ∈ S, (y - W (g * τ) : ℝ)⁺ =
      #S * (y - k₀)⁺ + #{τ ∈ S | g * τ ∈ T} * ((y - k₁)⁺ - (y - k₀)⁺) := by
    simp only [h_term, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [← mul_sum, h_sum, h_card, lambdaKResidueClass_eq_ite (q := q)]
  split_ifs <;> simp [mul_add, mul_sub, mul_left_comm]

/-- A summand with weight at least `a / x₁` is bounded by `2 y Λ(n) / n` up to the cutoff
and vanishes above it. -/
private lemma lambdaKResidueClass_mul_posPart_le_cutoff {a : ℕ} {x₁ y : ℝ}
    (hx : 0 < x₁) (hy : 0 ≤ y) (hya : y ≤ a) {w n : ℕ}
    (hw : a / x₁ ≤ (w : ℝ)) (hn : 0 < n) :
    LegendrePrimeSum.lambdaKResidueClass d 1 n * (y / n - w : ℝ)⁺ ≤
      if n ∈ Ioc 0 ⌊x₁⌋₊ then 2 * y * (ArithmeticFunction.vonMangoldt n / n) else 0 := by
  split_ifs with h_mem
  · have h_part : (y / n - w : ℝ)⁺ ≤ y / n :=
      sup_le (sub_le_self _ (Nat.cast_nonneg _)) (by positivity)
    calc _ ≤ 2 * ArithmeticFunction.vonMangoldt n * (y / n) :=
          mul_le_mul (LegendrePrimeSum.weight_le_two_mul_vonMangoldt n) h_part (posPart_nonneg _)
            (by positivity)
      _ = 2 * y * (ArithmeticFunction.vonMangoldt n / n) := by ring
  · have hxn : x₁ ≤ n := (Nat.lt_of_floor_lt (by simpa [hn] using h_mem)).le
    rw [ThetaFunction.posPart_div_sub_weight_eq_zero hx hya hxn hw, mul_zero]

/-- Only integers at most `x₁` contribute, and summing their von Mangoldt bounds gives
`4 y log x₁`. -/
private lemma weightedPrimeSum_le_of_weight_lower {Φ : Type*} [Mul Φ]
    (placeOfInt : ℤ → Φ) (W : Φ → ℕ) {a : ℕ} {x₁ y : ℝ}
    (hx : 1 ≤ x₁) (hW : ∀ σ, (a : ℝ) / x₁ ≤ W σ) (hy : 0 ≤ y) (hya : y ≤ a) (τ : Φ) :
    weightedPrimeSum d a placeOfInt W y τ ≤ 4 * y * log x₁ := by
  have hx_pos : 0 < x₁ := zero_lt_one.trans_le hx
  have h_log : log ⌊x₁⌋₊ ≤ log x₁ :=
    log_le_log (mod_cast Nat.floor_pos.2 hx) (Nat.floor_le hx_pos.le)
  calc weightedPrimeSum d a placeOfInt W y τ
      ≤ ∑ n ∈ Icc 1 a,
          if n ∈ Ioc 0 ⌊x₁⌋₊ then 2 * y * (ArithmeticFunction.vonMangoldt n / n) else 0 :=
        sum_le_sum fun n hn ↦ lambdaKResidueClass_mul_posPart_le_cutoff hx_pos hy hya
          (hW _) (mem_Icc.1 hn).1
    _ ≤ ∑ n ∈ Ioc 0 ⌊x₁⌋₊, 2 * y * (ArithmeticFunction.vonMangoldt n / n) := by
        rw [sum_ite_mem]
        exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun n _ _ ↦ by positivity
    _ ≤ 2 * y * (2 * log x₁) := by grw [← mul_sum, sum_vonMangoldt_div_le, h_log]
    _ = 4 * y * log x₁ := by ring

/-- Twice the sum of the gains weighted by `log p` at the non-split primes below the cutoff is the sum of the
prime contributions from the long rows and from all the places. -/
lemma two_mul_sum_gainAtPrime_mul_log {Φ : Type*} [Fintype Φ] [Mul Φ]
    (a m k : ℕ) (A : Finset Φ) (placeOfInt : ℤ → Φ) (weight : Φ → ℕ)
    {x₁ : ℝ} (hx : 0 < x₁) (hxa : ⌈x₁⌉₊ ≤ a)
    (hW : ∀ τ, (a : ℝ) / x₁ ≤ weight τ ∧ (weight τ : ℝ) ≤ a) :
    let g (p : ℕ) := gainAtPrime d p m k a A (fun e ↦ placeOfInt (-p ^ e)) weight
    2 * ∑ p ∈ ThetaFunction.smallNonsplitPrimes d x₁, g p * log p =
      m * ∑ τ ∈ A, weightedPrimeSum d a placeOfInt weight a τ +
        m * k * ∑ τ : Φ, weightedPrimeSum d a placeOfInt weight (weight τ) τ := by
  intro g
  have h_primes : ∑ p ∈ ThetaFunction.smallNonsplitPrimes d x₁, g p * log p =
      ∑ p ∈ range ⌈x₁⌉₊ with p.Prime, g p * log p := by
    rw [ThetaFunction.smallNonsplitPrimes, ← filter_filter]
    refine sum_filter_of_ne fun p _ h_ne h_split ↦ h_ne ?_
    simp [g, gainAtPrime, ThetaFunction.localPrimeSumTotal, ThetaFunction.localPrimeSum,
      positivePartnerExponents_of_split h_split]
  have h_sum (S : Finset Φ) (y : Φ → ℝ) (hy : ∀ τ ∈ S, y τ ≤ a) :
      ∑ τ ∈ S, weightedPrimeSum d a placeOfInt weight (y τ) τ =
        ∑ p ∈ range ⌈x₁⌉₊ with p.Prime, ∑ τ ∈ S,
          2 * ThetaFunction.localPrimeSum d p (fun e ↦ placeOfInt (-p ^ e)) weight (y τ) τ * log p :=
    (sum_congr rfl fun τ hτ ↦
      ThetaFunction.primeSum_eq_sum_localPrimeSum d placeOfInt weight hx hxa
        (fun υ ↦ (hW υ).1) le_rfl τ (hy τ hτ)).trans sum_comm
  rw [h_primes, h_sum A (fun _ ↦ a) (fun _ _ ↦ le_rfl),
    h_sum univ (fun τ ↦ weight τ) (fun τ _ ↦ (hW τ).2), mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [g, gainAtPrime, ThetaFunction.localPrimeSumTotal, ← sum_mul, ← mul_sum]
  ring

/-- The prime contributions in the direction amount and the long-row remainder
cancel against the gains. The mean term and the jet sizes then remain. -/
lemma directionAmount_sub_remainder_add_two_mul_sum_gain_eq {Φ : Type*} [Fintype Φ] [Mul Φ]
    (a m k : ℕ) (A : Finset Φ) (placeOfInt : ℤ → Φ) (weight : Φ → ℕ)
    (jetSize : ℕ → ℝ) (mean : ℝ) {x₁ : ℝ} (hx : 0 < x₁) (hxa : ⌈x₁⌉₊ ≤ a)
    (hW : ∀ τ, (a : ℝ) / x₁ ≤ weight τ ∧ (weight τ : ℝ) ≤ a) :
    let gain (p : ℕ) := gainAtPrime d p m k a A (fun e ↦ placeOfInt (-p ^ e)) weight
    m * k * ClassField.directionAmount d a placeOfInt weight jetSize -
      m * (∑ τ ∈ A, (weightedPrimeSum d a placeOfInt weight a τ - mean)) +
      2 * ∑ p ∈ ThetaFunction.smallNonsplitPrimes d x₁, gain p * log p =
      m * #A * mean + m * k * ∑ τ : Φ, jetSize (weight τ) := by
  intro gain
  rw [two_mul_sum_gainAtPrime_mul_log a m k A placeOfInt weight hx hxa hW]
  simp only [ClassField.directionAmount, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

/-- The sum over places of class `1` separates into two cutoff remainders and their main terms.
The second cutoff contributes through the places of class `-1` with the other weight. -/
lemma sum_aPlaces_primeSum (P : Parameters) (s a : ℕ) (T : Finset (P.Φ s))
    (W : P.Φ s → ℕ) {x x₁ : ℝ} (hx : x ∈ Set.Ioc 0 (a : ℝ)) (hx₁ : x₁ ∈ Set.Ioc 0 (a : ℝ))
    (hT : ∀ τ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) τ = -1)
    (hW : ∀ τ, (W τ : ℝ) = a / if τ ∈ T then x else x₁) :
    let A := univ.filter fun τ : P.Φ s ↦ P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) τ = 1
    ∑ τ ∈ A, weightedPrimeSum P.d a (P.placeOfInt s) W a τ =
      a * (#T * (LegendrePrimeSum.primeRemainder P.d P.q₀ x - LegendrePrimeSum.primeRemainder P.d P.q₀ x₁) +
        #A * LegendrePrimeSum.primeRemainder P.d 1 x₁) +
      a * (#A * (log x₁ + (LegendrePrimeSum.logDerivMean P.d 1 1).re) + #T * ((log x - log x₁) / P.q₀.totient)) := by
  intro A
  simp only [weightedPrimeSum]
  rw [sum_comm]
  apply Eq.trans (sum_congr rfl fun (n : ℕ) _ ↦
    sum_lambdaKResidueClass_mul_posPart_of_two_values (d := P.d) (q := P.q₀)
      A T W (P.placeOfInt s (-n)) n (y := a / n) (k₀ := a / x₁) (k₁ := a / x)
      (fun τ ↦ by rw [hW]; split_ifs <;> rfl) (by
        simpa [A, Parameters.placeClass_placeOfInt_eq_neg_one_iff] using
          card_filter_mul_mem_of_constant_image
            (P.placeClass (P.q₀.dvd_mul_right (towerDeg s)))
            T (-1) (P.placeOfInt s (-n)) hT))
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_lambdaKResidueClass_mul_posPart (q := 1) a hx₁.1 hx₁.2,
    sum_lambdaKResidueClass_mul_posPart (q := P.q₀) a hx.1 hx.2,
    sum_lambdaKResidueClass_mul_posPart (q := P.q₀) a hx₁.1 hx₁.2,
    Nat.totient_one, Nat.cast_one]
  ring

/-- Multiplying the main term by the number of (a)-places uses the initial weight at
every place and a correction for the places with the other weight. -/
private lemma card_mul_weightedLogMean_of_two_values {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    (A T : Finset Φ) (W : Φ → ℕ) {a x x₁ : ℝ} (ha : 0 < a) (hx : 0 < x) (hx₁ : 0 < x₁)
    (hW : ∀ τ, (W τ : ℝ) = a / if τ ∈ T then x else x₁)
    {f₀ : ℕ} (hF : Fintype.card Φ = #A * f₀) (hf : 0 < Fintype.card Φ) (c : ℝ) :
    #A * (a * (log a - (∑ τ : Φ, log (W τ)) / Fintype.card Φ + c)) =
      a * (#A * (log x₁ + c) + #T * ((log x - log x₁) / f₀)) := by
  have h_mul : (#A * f₀ : ℝ) ≠ 0 := by
    rw [← Nat.cast_mul, ← hF]
    exact_mod_cast hf.ne'
  rw [sum_log_weight_of_two_values T W ha hx hx₁ hW, hF, Nat.cast_mul]
  field [left_ne_zero_of_mul h_mul, right_ne_zero_of_mul h_mul]

/-- The two-weight main term cancels the logarithmic contribution to the sum
over places of class one, leaving only the two prime-sum remainders. -/
lemma sum_classOne_weightedPrimeSum_sub_logMean_eq (P : Parameters) (s a : ℕ)
    (T : Finset (P.Φ s)) (W : P.Φ s → ℕ) {x x₁ : ℝ}
    (hx : x ∈ Set.Ioc 0 (a : ℝ)) (hx₁ : x₁ ∈ Set.Ioc 0 (a : ℝ))
    (hT : ∀ τ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) τ = -1)
    (hW : ∀ τ, (W τ : ℝ) = a / if τ ∈ T then x else x₁) :
    let A := univ.filter fun τ : P.Φ s ↦ P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) τ = 1
    let main := a * (log a - (∑ τ : P.Φ s, log (W τ)) / Fintype.card (P.Φ s) +
      (LegendrePrimeSum.logDerivMean P.d 1 1).re)
    ∑ τ ∈ A, (weightedPrimeSum P.d a (P.placeOfInt s) W a τ - main) =
      a * (#T * (LegendrePrimeSum.primeRemainder P.d P.q₀ x - LegendrePrimeSum.primeRemainder P.d P.q₀ x₁) +
        #A * LegendrePrimeSum.primeRemainder P.d 1 x₁) := by
  intro A main
  have h_card : #A = towerDeg s :=
    Parameters.card_placeClass_eq_one_eq_towerDeg (P := P) (P.q₀.dvd_mul_right (towerDeg s))
  have h_count : Fintype.card (P.Φ s) = #A * P.q₀.totient := by
    rw [h_card]
    exact Parameters.numInfPlaces_E (P := P) s
  have h_sum := sum_aPlaces_primeSum P s a T W hx hx₁ hT hW
  have h_main := card_mul_weightedLogMean_of_two_values A T W
    (hx.1.trans_le hx.2) hx.1 hx₁.1 hW h_count Fintype.card_pos (LegendrePrimeSum.logDerivMean P.d 1 1).re
  dsimp only [main]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, h_sum, h_main, add_sub_cancel_right]

open Stirling in
/-- Subtracting the logarithmic main term from the jet size cancels the
Chowla–Selberg constant. The remaining additive term is the Stirling error. -/
lemma jetSize_sub_logMean_le (P : Parameters) (s a : ℕ) (M mean : ℝ)
    (ha : 0 < a) (hM : 0 < M) :
    (log a.factorial + a * log (M / P.bigOmega s)) -
      a * (log a - mean + (LegendrePrimeSum.logDerivMean P.d 1 1).re) ≤
      a * (mean + log (M * NumberField.rootDiscr (P.E s) / (2 * Real.pi))) + (1 + log a / 2) := by
  have ha' : 1 ≤ a := ha
  have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have stirling : log a.factorial ≤ a * log a - a + (1 + log a / 2) := by
    have h_seq : log a.factorial ≤
        1 - log 2 / 2 + a * (log a - 1) + 2⁻¹ * (log 2 + log a) := by
      simpa [log_stirlingSeq_formula, log_div, log_mul, log_sqrt, ha_ne, ha']
        using log_stirlingSeq'_antitone a.pred.zero_le
    linarith
  have period : log (M / P.bigOmega s) =
      1 + (LegendrePrimeSum.logDerivMean P.d 1 1).re + log (M * NumberField.rootDiscr (P.E s) / (2 * Real.pi)) := by
    rw [LegendrePrimeSum.re_logDerivMean_one, Parameters.bigOmega]
    simp [log_div, log_mul, hM.ne', (NumberFields.rootDiscr_pos (P.E s)).ne']
    ring
  rw [period]
  linarith

/-- The lower end of the level window cancels the term shared by the
Stirling estimate and the weighted logarithmic mean. The two residual terms
retain their separate coefficients. -/
lemma mul_jetSize_sub_logMean_sub_logLevel_le (P : Parameters) (s a m N M : ℕ)
    (W : P.Φ s → ℕ) (logB : ℝ) (ha : 0 < a) (hM : 0 < M)
    (h_level : P.logLevelMin s m W M logB ≤ log N) :
    let w : ℝ := (∑ τ : P.Φ s, log (W τ)) / Fintype.card (P.Φ s)
    let G : ℝ := log (M * NumberField.rootDiscr (P.E s) / (2 * Real.pi))
    let jet := log a.factorial + a * log (M / P.bigOmega s)
    let main := a * (log a - w + (LegendrePrimeSum.logDerivMean P.d 1 1).re)
    m * (jet - main) - a * log N ≤
      m * (1 + log a / 2) + a * (G + 15 / 2 * logB) := by
  intro w G jet main
  have level : m * (w + G) - (G + 15 / 2 * logB) ≤ log N := by
    calc
      _ = P.logLevelMin s m W M logB := by
        dsimp only [w, G, Parameters.logLevelMin]
        ring
      _ ≤ _ := h_level
  have h_jet : jet - main ≤ a * (w + G) + (1 + log a / 2) :=
    jetSize_sub_logMean_le P s a M w ha (by exact_mod_cast hM)
  calc
    _ ≤ m * (a * (w + G) + (1 + log a / 2)) -
        a * (m * (w + G) - (G + 15 / 2 * logB)) := by
      grw [h_jet, ← level]
    _ = _ := by ring

/-- The Stirling and level excess, multiplied by the number of places, is at most
`#places * (m * (1 + log a / 2) + a * (log (M * rd / (2π)) + 15/2 * logB))`. -/
lemma card_mul_jetSize_sub_logMean_sub_logLevel_le (P : Parameters) (s a m N M : ℕ)
    (W : P.Φ s → ℕ) (places : Finset (P.Φ s)) (logB : ℝ)
    (ha : 0 < a) (hM : 0 < M)
    (h_level : P.logLevelMin s m W M logB ≤ log N) :
    let mean : ℝ := (∑ τ : P.Φ s, log (W τ)) / Fintype.card (P.Φ s)
    let jet := log a.factorial + a * log (M / P.bigOmega s)
    let main := a * (log a - mean + (LegendrePrimeSum.logDerivMean P.d 1 1).re)
    (places.card : ℝ) * (m * (jet - main) - a * log N) ≤
      places.card * (m * (1 + log a / 2) +
        a * (log (M * NumberField.rootDiscr (P.E s) / (2 * Real.pi)) + 15 / 2 * logB)) :=
  mul_le_mul_of_nonneg_left (mul_jetSize_sub_logMean_sub_logLevel_le P s a m N M W logB ha hM h_level)
    (Nat.cast_nonneg _)

/-- The difference between the jet and prime sizes is at least
`weight τ * (log q - 4 * log x₁)` and at most the full jet size. -/
lemma jetRowSize_sub_weightedPrimeSum_mem_Icc {Φ : Type*} [Mul Φ]
    (d : ℕ) [Fact d.Prime] (placeOfInt : ℤ → Φ) (weight : Φ → ℕ)
    {a : ℕ} {q x₁ : ℝ} (τ : Φ) (hx : 1 ≤ x₁) (h_weight : ∀ σ, (a : ℝ) / x₁ ≤ weight σ)
    (hya : weight τ ≤ a) :
    ThetaLift.jetRowSize q (weight τ) - weightedPrimeSum d a placeOfInt weight (weight τ) τ ∈
      Set.Icc (weight τ * (log q - 4 * log x₁)) (log (weight τ).factorial + weight τ * log q) := by
  have h_jet := (ThetaLift.jetSize_mem_Icc (q := q) hya).1
  have h_prime := weightedPrimeSum_le_of_weight_lower (d := d) placeOfInt weight hx h_weight
    (Nat.cast_nonneg (weight τ)) (Nat.cast_le.2 hya) τ
  have h_nonneg : 0 ≤ weightedPrimeSum d a placeOfInt weight (weight τ) τ :=
    sum_nonneg fun n _ ↦ mul_nonneg (LegendrePrimeSum.weight_nonneg d 1 n) (posPart_nonneg _)
  constructor
  · calc
      _ = weight τ * log q - 4 * weight τ * log x₁ := by ring
      _ ≤ _ := sub_le_sub h_jet h_prime
  · exact sub_le_self _ h_nonneg

/-- The total direction amount, weighted by the number and the source rank
of the lifts. -/
abbrev _root_.ClassField.mainAmount (m k : ℕ) (direction : ℝ) : ℝ := m * k * direction

/-- The main term of the weighted prime sum. Its log-weight average is over
the infinite places, and its constant term comes from the logarithmic derivative. -/
abbrev _root_.ThetaFunction.mainPrimeSum {Φ : Type} [Fintype Φ]
    (d a f : ℕ) [Fact d.Prime] (weight : Φ → ℕ) : ℝ :=
  a * (log a - (∑ τ, log (weight τ)) / f + (LegendrePrimeSum.logDerivMean d 1 1).re)

/-- The mean over all directions is the main term plus the averaged prime-sum
remainder. Left multiplication by each integer's place permutes the directions. -/
lemma mean_weightedPrimeSum_eq_mainPrimeSum_add_mean_remainder
    {Φ : Type} [Fintype Φ] [Group Φ]
    (d a : ℕ) [Fact d.Prime]
    (placeOfInt : ℤ → Φ) (weight : Φ → ℕ)
    (ha : 0 < a) (hweight : ∀ τ, 0 < weight τ) :
    (∑ τ : Φ, ClassField.weightedPrimeSum d a placeOfInt weight a τ) / Fintype.card Φ =
      mainPrimeSum d a (Fintype.card Φ) weight +
        ((a : ℝ) / Fintype.card Φ) *
          ∑ τ : Φ, LegendrePrimeSum.primeRemainder d 1 ((a : ℝ) / weight τ) := by
  -- Re-index each inner sum by the target place `placeOfInt (-ν) * τ`.
  have h_shift : ∑ τ : Φ, weightedPrimeSum d a placeOfInt weight a τ =
      ∑ τ : Φ, ∑ ν ∈ Icc 1 a, LegendrePrimeSum.lambdaKResidueClass d 1 ν *
        ((a : ℝ) / ν - weight τ)⁺ := by
    simp only [weightedPrimeSum]
    rw [sum_comm, sum_comm (s := univ)]
    refine sum_congr rfl fun ν _ ↦ ?_
    exact Fintype.sum_equiv (Equiv.mulLeft (placeOfInt (-ν))) _ _ (fun _ ↦ rfl)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h_inner (τ : Φ) : ∑ ν ∈ Icc 1 a, LegendrePrimeSum.lambdaKResidueClass d 1 ν *
        ((a : ℝ) / ν - weight τ)⁺ =
      a * (LegendrePrimeSum.primeRemainder d 1 ((a : ℝ) / weight τ) +
        (log a - log (weight τ)) + (LegendrePrimeSum.logDerivMean d 1 1).re) := by
    have hw : (0 : ℝ) < weight τ := by exact_mod_cast hweight τ
    have hz : (0 : ℝ) < a / weight τ := div_pos ha' hw
    have hzA : (a : ℝ) / weight τ ≤ a :=
      div_le_self ha'.le (by exact_mod_cast hweight τ)
    have h := sum_lambdaKResidueClass_mul_posPart (d := d) (q := 1) a hz hzA
    rw [div_div_cancel₀ ha'.ne', Nat.totient_one, Nat.cast_one, div_one,
      log_div ha'.ne' hw.ne'] at h
    rw [h]
  have hf : (0 : ℝ) < Fintype.card Φ := by exact_mod_cast Fintype.card_pos
  rw [h_shift, sum_congr rfl fun τ _ ↦ h_inner τ, mainPrimeSum]
  simp only [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- The sum of the deviations of the weighted prime sums from their main term. -/
abbrev _root_.ThetaFunction.totalRemainder {Φ : Type} [Mul Φ] (d a : ℕ) [Fact d.Prime]
    (placeOfInt : ℤ → Φ) (weight : Φ → ℕ) (aPlaces : Finset Φ) (mainTerm : ℝ) : ℝ :=
  ∑ τ ∈ aPlaces, (weightedPrimeSum d a placeOfInt weight a τ - mainTerm)

end ThetaFunction

end
