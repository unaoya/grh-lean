module

public import AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.PredictedDivisibility

/-! # The summed deduction in the predicted divisibility -/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Finset MvPolynomial Matrix Fintype

namespace ThetaFunction

section Predicted

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (d p : ℕ) (pr : ℕ → Φ → Φ) (κ : Φ → ℕ → ℕ) (N : ℕ)

omit [Fintype Φ] in
/-- Without marked places the deduction is the cheaper cost for height-one columns, the
source's weighted count of low columns, and the cheaper cost for low boxes. -/
lemma columnBoxOverlapBound_empty (τ τ' : Φ) (e : ℕ) :
    columnBoxOverlapBound p κ N ∅ τ τ' e =
      min (heightOneColumns κ N τ / p ^ e : ℝ) (heightOneColumns κ N τ' + lowColumnCount κ N τ') +
        lowColumnCount κ N τ / p ^ e +
        min (lowBoxCount κ N τ / p ^ e : ℝ) (lowBoxCount κ N τ') := by
  simp only [columnBoxOverlapBound, eraseHeightOne_empty, add_comm]

omit [Fintype Φ] in
/-- Marking the places of `marked` has the same effect on the deduction terms as removing their
columns of height one. -/
lemma columnBoxOverlapBound_eraseHeightOne (marked : Finset Φ) (τ τ' : Φ) (e : ℕ) :
    columnBoxOverlapBound p (eraseHeightOne κ marked) N ∅ τ τ' e = columnBoxOverlapBound p κ N marked τ τ' e := by
  have h_low (σ : Φ) (h : ℕ) : (if h = 1 then 0 else eraseHeightOne κ marked σ h) =
      if h = 1 then 0 else κ σ h := by grind [eraseHeightOne]
  simp only [columnBoxOverlapBound, eraseHeightOne_empty, lowColumnCount, lowBoxCount, h_low]

lemma deductionAt_nonneg [Fact d.Prime] (e : ℕ) : 0 ≤ deductionAt d p pr κ N e := by
  simp only [deductionAt, columnBoxOverlapBound_empty]
  positivity

/-- The sums of deduction terms are summable over `e`: they are bounded by a constant times `p⁻ᵉ`.
The term `deductionAt d p pr κ N e` is the sum over `τ` of `columnBoxOverlapBound p κ N ∅ τ (pr e τ) e` if
`e ∈ partnerExponents d p` (odd if `p` is inert in `ℚ(√-d)`, arbitrary if `p = d`, none if `p`
splits), and zero otherwise. -/
lemma summable_deductionAt [Fact p.Prime] [Fact d.Prime] :
    Summable (deductionAt d p pr κ N) := by
  have hp : (1 : ℝ) < p := mod_cast Nat.Prime.one_lt Fact.out
  let c : ℝ := ∑ τ : Φ, (heightOneColumns κ N τ + lowColumnCount κ N τ + lowBoxCount κ N τ : ℝ)
  -- Term by term the count at `e` is at most `c / p ^ e`, a geometric series.
  refine ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)).mul_left c
    ).of_nonneg_of_le (deductionAt_nonneg d p pr κ N) fun e ↦ ?_
  rw [deductionAt]
  split_ifs
  · rw [inv_pow, ← div_eq_mul_inv, sum_div]
    refine sum_le_sum fun τ _ ↦ ?_
    rw [columnBoxOverlapBound_empty, add_div, add_div]
    gcongr <;> exact min_le_left _ _
  · positivity

/-- The deduction is the difference between the gain for all boxes and the predicted divisibility. -/
lemma mul_tsum_deductionAt [Fact p.Prime] [Fact d.Prime] :
    piPrimeValuation d p * ∑' e : ℕ, deductionAt d p pr κ N e =
      gammaPrime d p * boxes κ N - predictedDivisibility d p pr κ N := by
  unfold predictedDivisibility
  have h_decEq : (fun x y : Φ ↦ Classical.propDecidable (x = y)) = ‹DecidableEq Φ› := Subsingleton.elim _ _
  rw [h_decEq]
  ring

/-- In positive-part form, the gain at each positive exponent is the sum of the excesses of the
height-one columns and low boxes over the corresponding partner counts, less the weighted number of
low columns. At a ramified prime the deduction at exponent zero remains. -/
lemma predictedDivisibility_eq_posPart [Fact p.Prime] [Fact d.Prime] :
    predictedDivisibility d p pr κ N =
      let a (τ : Φ) : ℝ := heightOneColumns κ N τ
      let a' (τ : Φ) : ℝ := lowColumnCount κ N τ
      let l (τ : Φ) : ℝ := lowBoxCount κ N τ
      piPrimeValuation d p * (∑' e : ℕ, if e ∈ positivePartnerExponents d p then
          ∑ τ : Φ,
            ((a τ / p ^ e - a (pr e τ) - a' (pr e τ))⁺ + (l τ / p ^ e - l (pr e τ))⁺ - a' τ / p ^ e)
        else 0) -
      if p = d then
        1 / 2 * ∑ τ : Φ, (min (a τ) (a (pr 0 τ) + a' (pr 0 τ)) + a' τ + min (l τ) (l (pr 0 τ)))
      else 0 := by
  unfold predictedDivisibility
  have h_decEq : (fun x y : Φ ↦ Classical.propDecidable (x = y)) = ‹DecidableEq Φ› := Subsingleton.elim _ _
  rw [h_decEq]
  extract_lets a a' l
  -- `a`, `a'`, `l` count columns of height one, low columns and their boxes. `zerothTerm` is the
  -- count at `e = 0`. Term by term, `u - min (u, u') = (u - u')₊`.
  let zerothTerm : ℝ := if p = d then
    ∑ τ : Φ, (min (a τ) (a (pr 0 τ) + a' (pr 0 τ)) + a' τ + min (l τ) (l (pr 0 τ))) else 0
  have h_posPart (u u' : ℝ) : (u - u')⁺ = u - min u u' := by
    rw [posPart_def, ← max_sub_sub_left, sub_self, max_comm]
  have h_term (e : ℕ) : (if e ∈ positivePartnerExponents d p then ∑ τ : Φ,
      ((a τ / p ^ e - a (pr e τ) - a' (pr e τ))⁺ + (l τ / p ^ e - l (pr e τ))⁺ - a' τ / p ^ e)
      else 0) =
      (if e ∈ positivePartnerExponents d p then (boxes κ N / p ^ e : ℝ) else 0) +
        (if e = 0 then zerothTerm else 0) - deductionAt d p pr κ N e := by
    simp only [deductionAt, columnBoxOverlapBound_empty, boxes_eq_sum, sum_div, sub_sub, h_posPart,
      mem_positivePartnerExponents]
    obtain rfl | he := e.eq_zero_or_pos
    · simp [zerothTerm, a, a', l, mem_partnerExponents]
    · simp only [he, he.ne', true_and, ite_false, add_zero]
      split_ifs
      · rw [← sum_sub_distrib]
        exact sum_congr rfl fun τ _ ↦ by ring
      · rw [sub_zero]
  have h_sum : HasSum (fun e : ℕ ↦
      (if e ∈ positivePartnerExponents d p then (boxes κ N / p ^ e : ℝ) else 0) +
        (if e = 0 then zerothTerm else 0) - deductionAt d p pr κ N e)
      (boxes κ N * gammaPrime d p / piPrimeValuation d p + zerothTerm -
        ∑' e : ℕ, deductionAt d p pr κ N e) :=
    ((hasSum_div_pow_positivePartnerExponents d p (boxes κ N)).add (hasSum_ite_eq 0 zerothTerm)).sub
      (summable_deductionAt d p pr κ N).hasSum
  rw [tsum_congr h_term, h_sum.tsum_eq]
  simp only [zerothTerm, piPrimeValuation]
  split_ifs <;> ring

/-- Let `d` and `p` be primes, `pr e τ` the partner of the place `τ` and `κ τ h` the number of
columns of height `h` at `τ`; only heights below `N` count. The deduction for the set `marked` of
places is `v(π_p) = piPrimeValuation d p` times the sum of `columnBoxOverlapBound p κ N marked τ (pr e τ) e`
over all `τ` and the `e ≤ e₀` in `I_p° = partnerExponents d p`. It is at most `γ_p B°` less the
predicted divisibility of `κ° = eraseHeightOne κ marked`, which is `κ` without its columns of height
one at the marked places. Here `B°` is the number of boxes of `κ°` and `γ_p = gammaPrime d p`. -/
lemma mul_sum_columnBoxOverlapBound_le [Fact p.Prime] [Fact d.Prime] (marked : Finset Φ) (e₀ : ℕ) :
    piPrimeValuation d p *
        ∑ e ≤ e₀ with e ∈ partnerExponents d p, ∑ τ : Φ, columnBoxOverlapBound p κ N marked τ (pr e τ) e ≤
      gammaPrime d p * boxes (eraseHeightOne κ marked) N -
        predictedDivisibility d p pr (eraseHeightOne κ marked) N := by
  rw [← mul_tsum_deductionAt]
  refine mul_le_mul_of_nonneg_left ?_ (piPrimeValuation_pos d p).le
  calc
    _ = ∑ e ≤ e₀, deductionAt d p pr (eraseHeightOne κ marked) N e := by
      simp only [sum_filter, deductionAt, columnBoxOverlapBound_eraseHeightOne]
    _ ≤ _ := (summable_deductionAt d p pr _ N).sum_le_tsum (Iic e₀)
      fun e _ ↦ deductionAt_nonneg d p pr _ N e

end Predicted

end ThetaFunction
