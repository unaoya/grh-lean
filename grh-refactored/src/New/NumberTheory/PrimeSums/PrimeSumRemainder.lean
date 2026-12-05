module

public import New.NumberTheory.Sizes.ArithmeticScaleBounds
public import New.NumberTheory.Twists.TameCharacters
public import NumberTheory.ClassField.NumberTheory.Zeros.WeightedPrimeSums
public import New.NumberTheory.PrimeSums.PrimeLossBounds
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import NumberTheory.ClassField.NumberTheory.Zeros.PrimeError

/-!
# Prime sums: main amount, expected value and total remainder

For admissible data `D` this file defines the main amount (`D.mainAmount`), the expected value
`s_main` (`D.mainPrimeSum`) and the total remainder `rem` (`D.totalRemainder`). It expresses the
total remainder through the remainders `R_q` of prime sums
(`New.sum_classOne_weightedPrimeSum_sub_logMean_eq`) and bounds `s_fin`, the direction amount
and the main amount (`primeSum_le`,
`directionAmount_jetRowSize_mem_Icc`, `mainAmount_nonneg`). The modulus `q₀` is `P.q₀`.
The chain main term `chainSize`, less the level saving, is bounded by the main amount,
the remainder and the prime gains.

Notions from other files:
* `lambdaKResidueClass d q n` is `Λ_K(n) = Λ(n) (1 - chiK d n)` if `n ≡ 1` modulo `q`, and `0`
  otherwise; `Λ` is the von Mangoldt function and `chiK d` is the Legendre symbol `(·/d)`.
* `primeRemainder d q z` is `R_q(z) = ∑_{n ≤ z} λ(n) (1 / n - 1 / z) - log z / φ(q) - c_q` with
  `λ = lambdaKResidueClass d q` and `c_q = (logDerivMean d q 1).re`. The function `logDerivMean d q`
  is `(∑_ψ (L'/L(quadTwist ψ d) - L'/L(ψ)) - 1) / φ(q)`, summed over the Dirichlet characters `ψ`
  modulo `q`, where `L = entireL` is the `L`-function made entire.
* `D.Φ` is the group of the `D.f` infinite places; `D.aPlaces` (`Φ_a`, the `a`-places) are those
  `≡ 1` modulo `q₀`, and `D.bPlaces` (`Φ_b`, the `b`-places) is a set of places `≡ -1` modulo `q₀`.
  The class of a place modulo `q₀` is its image under `P.placeClass`, and `-n τ` stands for
  `D.placeOfInt (-n) * τ`. The weight `κ = D.weight` is `b = a / x` on `Φ_b` and `a / x₁` elsewhere.
* `weightedPrimeSum y τ` is `s_fin(y, τ) = ∑_{n ≤ a} Λ_K(n) (y / n - κ(-n τ))₊`.
* `D.jetSize j` is `s_∞(j) = log j! + j log (M / Ω)` with `M = D.M` and `Ω = P.bigOmega D.towerExp`,
  and the direction amount `ClassField.directionAmount` is `∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

open Real Finset

namespace New

variable {d : ℕ} [Fact d.Prime] {q : ℕ}

/-- The function `lambdaKResidueClass d q` is the restriction of `Λ_K = lambdaKResidueClass d 1` to
the integers `n ≡ 1` modulo `q`. -/
lemma lambdaKResidueClass_eq_ite (n : ℕ) :
    lambdaKResidueClass d q n = if (n : ZMod q) = 1 then lambdaKResidueClass d 1 n else 0 := by
  simp [lambdaKResidueClass, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator,
    Subsingleton.elim (n : ZMod 1) 1]

/-- For `0 < z ≤ A` with `A` an integer, the sum of `Λ_K(n) (A / n - A / z)₊` over the `n ≤ A` with
`n ≡ 1` modulo `q` equals `A (R_q(z) + log z / φ(q) + c_q)`. -/
lemma sum_lambdaKResidueClass_mul_posPart [NeZero q] (A : ℕ) {z : ℝ} (hz : 0 < z) (hzA : z ≤ A) :
    ∑ n ∈ Icc 1 A, lambdaKResidueClass d q n * (A / n - A / z : ℝ)⁺ =
      A * (primeRemainder d q z + log z / q.totient + (logDerivMean d q 1).re) := by
  have hA : (A : ℝ) ≠ 0 := (hz.trans_le hzA).ne'
  rw [primeRemainder_eq_sum A hz hzA, ← sum_div]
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
    ∑ τ ∈ S, lambdaKResidueClass d 1 n * (y - W (g * τ) : ℝ)⁺ =
      #S * (lambdaKResidueClass d 1 n * (y - k₀)⁺) +
        #T * (lambdaKResidueClass d q n * (y - k₁)⁺ - lambdaKResidueClass d q n * (y - k₀)⁺) := by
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
    lambdaKResidueClass d 1 n * (y / n - w : ℝ)⁺ ≤
      if n ∈ Ioc 0 ⌊x₁⌋₊ then 2 * y * (ArithmeticFunction.vonMangoldt n / n) else 0 := by
  split_ifs with h_mem
  · have h_part : (y / n - w : ℝ)⁺ ≤ y / n :=
      sup_le (sub_le_self _ (Nat.cast_nonneg _)) (by positivity)
    calc _ ≤ 2 * ArithmeticFunction.vonMangoldt n * (y / n) :=
          mul_le_mul (lambdaKResidueClass_le_two_mul_vonMangoldt n) h_part (posPart_nonneg _)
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

/-- The prime sum is nonnegative and is bounded by `y L` when `L ≥ 4 log x₁`. -/
private lemma weightedPrimeSum_mem_Icc_of_weight_lower {Φ : Type*} [Mul Φ]
    (placeOfInt : ℤ → Φ) (W : Φ → ℕ) {a : ℕ} {x₁ y L : ℝ}
    (hx : 1 ≤ x₁) (hW : ∀ σ, (a : ℝ) / x₁ ≤ W σ) (hL : 4 * log x₁ ≤ L)
    (hy : 0 ≤ y) (hya : y ≤ a) (τ : Φ) :
    weightedPrimeSum d a placeOfInt W y τ ∈ Set.Icc 0 (y * L) := by
  refine ⟨sum_nonneg fun n _ ↦ mul_nonneg (lambdaKResidueClass_nonneg d 1 n) (posPart_nonneg _), ?_⟩
  calc weightedPrimeSum d a placeOfInt W y τ ≤ 4 * y * log x₁ :=
      weightedPrimeSum_le_of_weight_lower placeOfInt W hx hW hy hya τ
    _ = y * (4 * log x₁) := by ring
    _ ≤ y * L := mul_le_mul_of_nonneg_left hL hy

/-- The sum of the gains at the non-split primes below the cutoff is the sum of the
prime contributions from the long rows and from all the places. -/
private lemma two_mul_sum_gainAtPrime_mul_log {Φ : Type*} [Fintype Φ] [Mul Φ]
    (a m k : ℕ) (A : Finset Φ) (placeOfInt : ℤ → Φ) (W : Φ → ℕ)
    {x₁ : ℝ} (hx : 0 < x₁) (hxa : ⌈x₁⌉₊ ≤ a)
    (hW : ∀ τ, (a : ℝ) / x₁ ≤ W τ ∧ (W τ : ℝ) ≤ a) :
    let g (p : ℕ) := gainAtPrime d p m k a A (fun e ↦ placeOfInt (-p ^ e)) W
    2 * ∑ p ∈ range ⌈x₁⌉₊ with Nat.Prime p ∧ chiK d p ≠ 1, g p * log p =
      m * ∑ τ ∈ A, weightedPrimeSum d a placeOfInt W a τ +
        m * k * ∑ τ : Φ, weightedPrimeSum d a placeOfInt W (W τ) τ := by
  intro g
  have h_primes : ∑ p ∈ range ⌈x₁⌉₊ with Nat.Prime p ∧ chiK d p ≠ 1, g p * log p =
      ∑ p ∈ range ⌈x₁⌉₊ with p.Prime, g p * log p := by
    rw [← filter_filter]
    refine sum_filter_of_ne fun p _ h_ne h_split ↦ h_ne ?_
    simp [g, gainAtPrime, ThetaFunction.localPrimeSumTotal, ThetaFunction.localPrimeSum,
      positivePartnerExponents_of_split h_split]
  have h_sum (S : Finset Φ) (y : Φ → ℝ) (hy : ∀ τ ∈ S, y τ ≤ a) :
      ∑ τ ∈ S, weightedPrimeSum d a placeOfInt W (y τ) τ =
        ∑ p ∈ range ⌈x₁⌉₊ with p.Prime, ∑ τ ∈ S,
          2 * ThetaFunction.localPrimeSum d p (fun e ↦ placeOfInt (-p ^ e)) W (y τ) τ * log p :=
    (sum_congr rfl fun τ hτ ↦
      ThetaFunction.primeSum_eq_sum_localPrimeSum d placeOfInt W hx hxa
        (fun υ ↦ (hW υ).1) le_rfl τ (hy τ hτ)).trans sum_comm
  rw [h_primes, h_sum A (fun _ ↦ a) (fun _ _ ↦ le_rfl),
    h_sum univ (fun τ ↦ W τ) (fun τ _ ↦ (hW τ).2), mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [g, gainAtPrime, ThetaFunction.localPrimeSumTotal, ← sum_mul, ← mul_sum]
  ring

/-- The prime contributions in the direction amount and the long-row remainder
cancel against the gains. The mean term and the jet sizes then remain. -/
lemma directionAmount_sub_remainder_add_two_mul_sum_gain_eq {Φ : Type*} [Fintype Φ] [Mul Φ]
    (a m k : ℕ) (A : Finset Φ) (placeOfInt : ℤ → Φ) (W : Φ → ℕ)
    (jetSize : ℕ → ℝ) (mean : ℝ) {x₁ : ℝ} (hx : 0 < x₁) (hxa : ⌈x₁⌉₊ ≤ a)
    (hW : ∀ τ, (a : ℝ) / x₁ ≤ W τ ∧ (W τ : ℝ) ≤ a) :
    let gain (p : ℕ) := gainAtPrime d p m k a A (fun e ↦ placeOfInt (-p ^ e)) W
    m * k * ClassField.directionAmount d a placeOfInt W jetSize -
      m * (∑ τ ∈ A, (weightedPrimeSum d a placeOfInt W a τ - mean)) +
      2 * ∑ p ∈ range ⌈x₁⌉₊ with Nat.Prime p ∧ chiK d p ≠ 1, gain p * log p =
      m * #A * mean + m * k * ∑ τ : Φ, jetSize (W τ) := by
  intro gain
  rw [two_mul_sum_gainAtPrime_mul_log a m k A placeOfInt W hx hxa hW]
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
      a * (#T * (primeRemainder P.d P.q₀ x - primeRemainder P.d P.q₀ x₁) +
        #A * primeRemainder P.d 1 x₁) +
      a * (#A * (log x₁ + (logDerivMean P.d 1 1).re) + #T * ((log x - log x₁) / P.q₀.totient)) := by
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
      (logDerivMean P.d 1 1).re)
    ∑ τ ∈ A, (weightedPrimeSum P.d a (P.placeOfInt s) W a τ - main) =
      a * (#T * (primeRemainder P.d P.q₀ x - primeRemainder P.d P.q₀ x₁) +
        #A * primeRemainder P.d 1 x₁) := by
  intro A main
  have h_card : #A = towerDeg s :=
    Parameters.card_placeClass_eq_one_eq_towerDeg (P := P) (P.q₀.dvd_mul_right (towerDeg s))
  have h_count : Fintype.card (P.Φ s) = #A * P.q₀.totient := by
    rw [h_card]
    exact Parameters.numInfPlaces_E (P := P) s
  have h_sum := sum_aPlaces_primeSum P s a T W hx hx₁ hT hW
  have h_main := card_mul_weightedLogMean_of_two_values A T W
    (hx.1.trans_le hx.2) hx.1 hx₁.1 hW h_count Fintype.card_pos (logDerivMean P.d 1 1).re
  dsimp only [main]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, h_sum, h_main, add_sub_cancel_right]

open Stirling in
/-- Subtracting the logarithmic main term from the jet size cancels the
Chowla–Selberg constant. The remaining additive term is the Stirling error. -/
lemma jetSize_sub_logMean_le (P : Parameters) (s a : ℕ) (M mean : ℝ)
    (ha : 0 < a) (hM : 0 < M) :
    (log a.factorial + a * log (M / P.bigOmega s)) -
      a * (log a - mean + (logDerivMean P.d 1 1).re) ≤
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
      1 + (logDerivMean P.d 1 1).re + log (M * NumberField.rootDiscr (P.E s) / (2 * Real.pi)) := by
    rw [re_logDerivMean_one, Parameters.bigOmega]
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
    let main := a * (log a - w + (logDerivMean P.d 1 1).re)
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

/-- Summing the Stirling and level excess over a set of places costs at most the
number of all places times `32 a logB`. The bound uses the window for the level,
the Stirling error bound and the bounds on the conductor-discriminant factor. -/
lemma card_mul_jetSize_sub_logMean_sub_logLevel_le (P : Parameters) (s a m N M : ℕ)
    (W : P.Φ s → ℕ) (places : Finset (P.Φ s)) (logB : ℝ)
    (ha : 0 < a) (hM : 0 < M)
    (h_level : P.logLevelMin s m W M logB ≤ log N)
    (h_stirling : m * (1 + log a / 2) ≤ a * logB)
    (h_disc_lower : 1 ≤ M * NumberField.rootDiscr (P.E s) / (2 * Real.pi))
    (h_disc_upper : M * NumberField.rootDiscr (P.E s) / (2 * Real.pi) ≤ exp logB ^ 23) :
    let mean : ℝ := (∑ τ : P.Φ s, log (W τ)) / Fintype.card (P.Φ s)
    let jet := log a.factorial + a * log (M / P.bigOmega s)
    let main := a * (log a - mean + (logDerivMean P.d 1 1).re)
    (places.card : ℝ) * (m * (jet - main) - a * log N) ≤
      32 * (Fintype.card (P.Φ s) * a * logB) := by
  intro mean jet main
  have h_excess :
      m * (jet - main) - a * log N ≤
        m * (1 + log a / 2) +
          a * (log (M * NumberField.rootDiscr (P.E s) / (2 * Real.pi)) + 15 / 2 * logB) :=
    mul_jetSize_sub_logMean_sub_logLevel_le P s a m N M W logB ha hM h_level
  have h_abs := Real.abs_log_M_mul_rootDisc_le h_disc_lower h_disc_upper
  have h_disc := le_of_abs_le h_abs
  have h_log : 0 ≤ logB := by
    linarith only [abs_nonneg (log (M * NumberField.rootDiscr (P.E s) / (2 * Real.pi))), h_abs]
  have h_card : (#places : ℝ) ≤ Fintype.card (P.Φ s) := by
    exact_mod_cast card_le_univ places
  calc
    _ ≤ #places * (32 * (a * logB)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      linarith only [h_excess, h_stirling, mul_le_mul_of_nonneg_left h_disc (Nat.cast_nonneg a),
        mul_nonneg (Nat.cast_nonneg a) h_log]
    _ ≤ Fintype.card (P.Φ s) * (32 * (a * logB)) :=
      mul_le_mul_of_nonneg_right h_card (by positivity)
    _ = _ := by ring

/-- Subtracting the prime sum leaves at least one unit of logarithmic weight
and at most the full jet size. -/
lemma jetRowSize_sub_weightedPrimeSum_mem_Icc {Φ : Type*} [Mul Φ]
    (d : ℕ) [Fact d.Prime] (placeOfInt : ℤ → Φ) (W : Φ → ℕ)
    {a : ℕ} {q x₁ L : ℝ} (τ : Φ) (hx : 1 ≤ x₁) (hW : ∀ σ, (a : ℝ) / x₁ ≤ W σ)
    (hL : 4 * log x₁ ≤ L) (hya : W τ ≤ a) (ha : (a : ℝ) ≤ exp L ^ 2)
    (h_ratio : log q ∈ Set.Icc (20 * L) (23 * L)) :
    ThetaLift.jetRowSize q (W τ) - weightedPrimeSum d a placeOfInt W (W τ) τ ∈
      Set.Icc (W τ * L) (25 * W τ * L) := by
  obtain ⟨h_jet_lower, h_jet_upper⟩ := ThetaLift.jetSize_mem_Icc hya ha h_ratio
  obtain ⟨h_prime_lower, h_prime_upper⟩ :=
    weightedPrimeSum_mem_Icc_of_weight_lower (d := d) placeOfInt W
      hx hW hL (Nat.cast_nonneg _) (Nat.cast_le.2 hya) τ
  have h_log : 0 ≤ L := (mul_nonneg (by norm_num) (log_nonneg hx)).trans hL
  constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (W τ)) h_log]

/-- The sum of the jet sizes less the corresponding weighted prime sums is nonnegative
when the logarithm of the period ratio lies in the comparison interval. -/
lemma directionAmount_jetRowSize_nonneg {Φ : Type*} [Fintype Φ] [Mul Φ]
    (d a : ℕ) [Fact d.Prime] (placeOfInt : ℤ → Φ) (W : Φ → ℕ)
    {q x₁ L : ℝ} (hx : 1 ≤ x₁) (hW : ∀ τ, (a : ℝ) / x₁ ≤ W τ)
    (hL : 4 * log x₁ ≤ L) (hya : ∀ τ, W τ ≤ a) (ha : (a : ℝ) ≤ exp L ^ 2)
    (h_ratio : log q ∈ Set.Icc (20 * L) (23 * L)) :
    0 ≤ ClassField.directionAmount d a placeOfInt W (ThetaLift.jetRowSize q) := by
  have h_log : 0 ≤ L := (mul_nonneg (by norm_num) (log_nonneg hx)).trans hL
  unfold ClassField.directionAmount
  refine sum_nonneg fun τ _ ↦ ?_
  exact (mul_nonneg (Nat.cast_nonneg (W τ)) h_log).trans
    (jetRowSize_sub_weightedPrimeSum_mem_Icc d placeOfInt W τ hx hW hL (hya τ) ha h_ratio).1

/-- Summing the difference between the jet size and the weighted prime sum gives the
lower bound from the places of weight `b` and the upper bound from all the places. -/
lemma directionAmount_jetRowSize_mem_Icc {Φ : Type*} [Fintype Φ] [Mul Φ]
    (d a : ℕ) [Fact d.Prime] (placeOfInt : ℤ → Φ) (W : Φ → ℕ) (places : Finset Φ)
    {q x₁ b L : ℝ}
    (h_on : ∀ τ ∈ places, (W τ : ℝ) = b) (h_upper : ∀ τ, (W τ : ℝ) ≤ b)
    (hx : 1 ≤ x₁) (hW : ∀ σ, (a : ℝ) / x₁ ≤ W σ) (hL : 4 * log x₁ ≤ L)
    (hya : ∀ τ, W τ ≤ a) (ha : (a : ℝ) ≤ exp L ^ 2)
    (h_ratio : log q ∈ Set.Icc (20 * L) (23 * L)) :
    ClassField.directionAmount d a placeOfInt W (ThetaLift.jetRowSize q) ∈
      Set.Icc (b * (#places * L)) (25 * Fintype.card Φ * b * L) := by
  have h_log : 0 ≤ L := (mul_nonneg (by norm_num) (log_nonneg hx)).trans hL
  have h_place (τ : Φ) := jetRowSize_sub_weightedPrimeSum_mem_Icc
    d placeOfInt W τ hx hW hL (hya τ) ha h_ratio
  constructor
  · calc
      b * (#places * L) = ∑ τ ∈ places, W τ * L := by
        simp +contextual [h_on, mul_left_comm]
      _ ≤ ∑ τ : Φ, W τ * L := sum_le_univ_sum_of_nonneg fun τ ↦ by positivity
      _ ≤ ClassField.directionAmount d a placeOfInt W (ThetaLift.jetRowSize q) :=
        sum_le_sum fun τ _ ↦ (h_place τ).1
  · calc
      ClassField.directionAmount d a placeOfInt W (ThetaLift.jetRowSize q) ≤
          ∑ τ : Φ, 25 * W τ * L :=
        sum_le_sum fun τ _ ↦ (h_place τ).2
      _ ≤ ∑ _τ : Φ, 25 * b * L := by
          gcongr with τ
          exact h_upper τ
      _ = 25 * Fintype.card Φ * b * L := by
          simp only [sum_const, card_univ, nsmul_eq_mul]
          ring

namespace Data

open Parameters

variable {P : Parameters} (D : Data P)

/-- The main amount `m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`, that is, `m k` times the direction
amount. Here `m = D.m` is the number of theta lifts in each chain; the source has rank
`k = D.k = r + 1 - m` and the target has rank `r = D.r`. -/
def mainAmount : ℝ := D.m * D.k * ClassField.directionAmount P.d D.a D.placeOfInt D.weight D.jetSize

/-- The expected value `s_main = a (log (a / κ̄) + c₁)` of the mean of the prime sums `s_fin(a, τ)`
over the `a`-places `τ`, that is, the main term of this mean (see `sum_aPlaces_primeSum` and
`card_aPlaces_mul_mainPrimeSum`). Here `log κ̄` is the mean of `log κ(τ)` over all `f` places, `κ`
is the weight, and `c₁ = (logDerivMean P.d 1 1).re`. -/
def mainPrimeSum : ℝ :=
  D.a * (log D.a - (∑ τ : D.Φ, log (D.weight τ)) / D.f + (logDerivMean P.d 1 1).re)

/-- The total remainder `rem = ∑ (s_fin(a, τ) - s_main)`, summed over the `a`-places `τ`; `s_fin` is
`weightedPrimeSum` and `s_main` is `D.mainPrimeSum`. -/
def totalRemainder : ℝ := ∑ τ ∈ D.aPlaces, (weightedPrimeSum P.d D.a D.placeOfInt D.weight D.a τ - D.mainPrimeSum)

/-- The number `f` of all places is the number of `a`-places times `φ(q₀)`. -/
lemma f_eq_card_aPlaces_mul : D.f = #D.aPlaces * P.q₀.totient := by
  have h_card : #D.aPlaces = towerDeg D.towerExp :=
    Parameters.card_placeClass_eq_one_eq_towerDeg (P := P) (P.q₀.dvd_mul_right (towerDeg D.towerExp))
  rw [h_card]
  exact numInfPlaces_E D.towerExp

end Data

end New

/-! ## The level and the main term of the chain size -/

section LevelAndChainSize

open Finset Real

namespace New.Data

open Parameters Stirling

/-- The main term `m (#Φ_a s_∞(a) + k ∑ τ, s_∞(κ(τ)))` of the size of the chain of `m` lifts, where
`s_∞ = D.jetSize`, `κ = D.weight`, `k` is the rank of the source and `Φ_a = D.aPlaces` is the set of
`a`-places, the places at which the diagrams have `a` columns of height `1`. The term
`m * #Φ_a * s_∞(a)` counts the long row over the lifts and the `a`-places. The other term counts
the `k` short rows at every place of each lift. -/
noncomputable def chainSize {P : Parameters} (D : Data P) : ℝ :=
  D.m * (#D.aPlaces * D.jetSize D.a + D.k * ∑ τ : D.Φ, D.jetSize (D.weight τ))

/-! ## Standard data -/

section DirectionAmount

variable {P : Parameters} (D : Data P)

/-- The main amount `D.mainAmount` is nonnegative. -/
lemma mainAmount_nonneg : 0 ≤ D.mainAmount := by
  have h_omega : |P.bigOmega D.towerExp| ≤ 1 := by
    simpa using (D.hasLogUpper_iff.1
      (inferInstance : D.HasLogUpper (P.bigOmega D.towerExp) 0))
  have h_ratio := Real.log_M_div_bigOmega_mem_Icc Parameters.bigOmega_pos h_omega
    D.M_mem_Icc.1 D.le_of_hasLogBound
  have h_cutoff : 4 * log D.x₁ ≤ D.logB := by
    simpa only [Data.x₁, log_exp] using (D.le_of_hasLogBound : 4 * D.logX₁ ≤ D.logB)
  unfold mainAmount
  exact mul_nonneg (by positivity) (New.directionAmount_jetRowSize_nonneg
    P.d D.a D.placeOfInt D.weight D.le_of_hasLogBound (fun σ ↦ (D.weight_mem_Icc σ).1) h_cutoff
    (fun τ ↦ by exact_mod_cast (D.le_of_hasLogBound : (D.weight τ : ℝ) ≤ D.a))
    D.le_of_hasLogBound h_ratio)

end DirectionAmount

end New.Data

end LevelAndChainSize

end
