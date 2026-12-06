module

public import AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeNotation

/-! # Prime valuations from weights at partner places -/

open Analysis ClassField Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups

@[expose] public section


namespace ThetaFunction

open Real Nat

variable {Φ : Type} (d p : ℕ) [Fact d.Prime] (pr : ℕ → Equiv.Perm Φ) (W : Φ → ℕ)

/-- The contribution at a place with weight `y`, obtained by comparison with its partners. -/
noncomputable def weightPrimeSum (y : ℝ) (τ : Φ) : ℝ :=
  piPrimeValuation d p * ∑' e : ℕ,
    if e ∈ positivePartnerExponents d p then (y / p ^ e - W (pr e τ) : ℝ)⁺ else 0

/-- The summed overlap of a weight with the weights at its partners. -/
noncomputable def partnerMinAt (τ : Φ) : ℝ :=
  ∑' e : ℕ, if e ∈ positivePartnerExponents d p
    then min (W τ / p ^ e : ℝ) (W (pr e τ)) else 0

variable [Fact p.Prime]

lemma summable_weightPrimeTerm (y : ℝ) (τ : Φ) :
    Summable fun e : ℕ ↦ if e ∈ positivePartnerExponents d p then
      (y / p ^ e - W (pr e τ) : ℝ)⁺ else 0 := by
  refine (hasSum_div_pow_positivePartnerExponents d p y).summable.norm.of_norm_bounded fun e ↦ ?_
  split_ifs
  · rw [Real.norm_of_nonneg (posPart_nonneg _), posPart_def]
    exact sup_le ((sub_le_self _ (cast_nonneg _)).trans (le_norm_self _)) (norm_nonneg _)
  · simp

/-- The local gain at a weight, less the overlap with its partners. -/
lemma gammaPrime_mul_weight_sub_weightPrimeSum (τ : Φ) :
    gammaPrime d p * W τ - weightPrimeSum d p pr W (W τ) τ =
      piPrimeValuation d p * partnerMinAt d p pr W τ := by
  have h_geom := hasSum_div_pow_positivePartnerExponents d p (W τ : ℝ)
  have h_sub_posPart (y z : ℝ) : y - (y - z)⁺ = min y z := by grind [posPart_def]
  have h_min : partnerMinAt d p pr W τ = W τ * gammaPrime d p / piPrimeValuation d p -
      ∑' e : ℕ, if e ∈ positivePartnerExponents d p then
        (W τ / p ^ e - W (pr e τ) : ℝ)⁺ else 0 := by
    rw [← h_geom.tsum_eq, ← h_geom.summable.tsum_sub (summable_weightPrimeTerm d p pr W _ τ)]
    exact tsum_congr fun e ↦ by simp [ite_sub_ite, h_sub_posPart]
  rw [h_min, weightPrimeSum]
  field [(piPrimeValuation_pos d p).ne']

/-- At an inert prime, the first partner supplies a lower bound for the local contribution. -/
lemma posPart_le_weightPrimeSum_of_inert (h_inert : chiK d p = -1) (τ : Φ) :
    (W τ / p - W (pr 1 τ) : ℝ)⁺ ≤ weightPrimeSum d p pr W (W τ) τ := by
  have h_ne : p ≠ d := ne_of_chiK_ne_zero (by simp [h_inert])
  let t (e : ℕ) : ℝ := if e ∈ positivePartnerExponents d p then
    (W τ / p ^ e - W (pr e τ) : ℝ)⁺ else 0
  calc _ = t 1 := by simp [t, one_mem_positivePartnerExponents, h_inert]
    _ ≤ ∑' e : ℕ, t e :=
      (summable_weightPrimeTerm d p pr W _ τ).le_tsum 1 fun e _ ↦ by positivity
    _ = _ := by rw [weightPrimeSum, piPrimeValuation_of_ne h_ne, one_mul]

end ThetaFunction
