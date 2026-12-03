module

public import AutomorphicTheory.ThetaFunction.IntegralVacuum
public import AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.IndicatorValuations
public import AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.GeneralCases

/-!
# Attaining the jet bound in a residue indicator

## Relation to the literature

Sharpness for one curve (slope `p / (p² - 1)`, attained in infinitely many degrees) is known in the
literature.

Related work: Bannai–Kobayashi, Algebraic theta functions and the p-adic interpolation of
Eisenstein–Kronecker numbers (arXiv v1), 2006; Bannai–Kobayashi–Yasuda, Radius of convergence of the
p-adic sigma function, 2017; Schneider–Teitelbaum, p-adic Fourier theory, 2001; Bannai–Kobayashi,
Integral structures on p-adic Fourier theory, 2016.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Finset MvPowerSeries ComplexConjugate Real IsUltrametricDist Fintype Nat Finsupp

namespace ThetaFunction

/-- The `p`-adic norm of a product of nonzero natural numbers is `p` to minus the sum of their
valuations. -/
lemma norm_natCast_prod_eq_rpow_neg_sum {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {X : Type}
    [Fintype X] {n : X → ℕ} (hn : ∀ x : X, n x ≠ 0) :
    ‖(ιₚ (∏ x : X, n x : ℕ) : ℂ_[p])‖ = p ^ (-∑ x : X, (padicValNat p (n x) : ℝ)) := by
  simp [norm_natCast_eq_inv_pow_padicValNat, hn, rpow_neg p.cast_nonneg, ← cast_sum,
    prod_pow_eq_pow_sum]

open CMLattice Parameters QuadField Pointwise NumberField

/-- A tight frame and the local coupling conditions give a residue-indicator coefficient.
After multiplication by the vacuum scale to the twelfth power and the product of the degree
factorials, and division by `t`, its `p`-adic norm is at least `p` to minus the total
partner-weight gain. Here `t` is the nonzero vacuum value times `M ^ (12 * card (P.Φ s))`
and the squared loss products. The vacuum bound controls the norm of `σ t` for every complex
field automorphism `σ`. -/
theorem sharpnessVacuumScale_spec_of_tightFrame
    {P : Parameters} {s M k h : ℕ} {J : Type} [Fintype J]
    (piBar : 𝓞 P.K) (hlevel : IsSharpnessLevel P s M piBar)
    (w : J → P.E s) (c : J → ℕ) (hw : IsTightFrame w c M)
    (W : P.Φ s → ℕ) (ν : P.Φ s × Unit →₀ ℕ) (hc : ∀ i, 3 * ν.degree ≤ c i)
    (hframe : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      HasUnitResolutionForm (P := P) (s := s) (p := p) w)
    (hcouplings : HasSharpnessCouplings P s k h W ν)
    (y : Fin 12 × Unit → 𝔸f (P.E s)) (hy : P.intVacuum (V₁₂ P s) (finVec y) ≠ 0) :
    let l := fun τ : P.Φ s ↦ ν (τ, ())
    let I := M ^ (12 * card (P.Φ s)) * ∏ τ, (lossProductAt h (l τ)) ^ 2
    let t := (I : ℂ) * P.intVacuum (V₁₂ P s) (finVec y)
    t ≠ 0 ∧ (∀ σ : ℂ ≃+* ℂ,
      ‖σ t‖ ≤ I * exp (P.vacuumBoundConst * P.q₁ s ^ 2) ^ 12) ∧
    ∀ 𝔪 : Modulus (P.E s), 𝔪.ideal = .span {star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) piBar)} →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ∃ (γ : P.Φ s × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
          (∀ τ, ∑ b : Fin 12, γ (τ, b, ()) = l τ) ∧
          (p : ℝ) ^ (-(∑ τ, weightPrimeSum P.d p (partnerPerm P s p) W (W τ) τ)) ≤
            ‖ιₚ (P.vacuumScale s ^ 12 / t * (∏ τ, (l τ)!) *
              coeff γ (twelveTaylorAt s piBar (indicatorDatumAt 𝔪 y₀)))‖ := by
  intro l I t
  set c₀ : ℂ := P.intVacuum (V₁₂ P s) (finVec y)
  have ht : t ≠ 0 := by
    simp [t, I, hlevel.2.1, c₀, hy, Finset.prod_eq_zero_iff, lossProductAt_ne_zero]
  refine ⟨ht, fun σ ↦ ?_, fun 𝔪 h𝔪 p hp _ ↦ ?_⟩
  · simp only [t, map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left
      (norm_ringEquiv_intVacuum_le (P := P) (V := V₁₂ P s) (x := y) σ) (Nat.cast_nonneg _)
  let Sₚ := ∑ τ, weightPrimeSum P.d p (partnerPerm P s p) W (W τ) τ
  let valLoss : ℝ := ∑ τ : P.Φ s, (padicValNat p (lossProductAt h (ν (τ, ()))) : ℝ)
  let valFactorial : ℝ := ∑ τ : P.Φ s, (padicValNat p (ν (τ, ()))! : ℝ)
  have h_leastVal : P.cmCurve.LeastValLE (p := p) (P.resolutionForms s w) c 12 ν
      (Sₚ + 2 * valLoss - valFactorial) := by
    simpa only [Sₚ, valLoss, valFactorial, sum_prod_type, Fintype.sum_unique, PUnit.default_eq_unit] using
      leastValLE_twelve_of_couplings hlevel hw (hframe p) hcouplings
  obtain ⟨γ, y₀, hγ, h_coeff⟩ :=
    exists_le_norm_coeff_indicatorDatum hlevel hw (fun i ↦ by simpa [Nat.mul_comm] using hc i) h_leastVal h𝔪 y
  refine ⟨γ, y₀, hγ, ?_⟩
  -- Multiply by `l!` and divide by `t`.
  set scaledVac : ℂ := M ^ (card (P.Φ s) * 12) * c₀ with h_scaledVac
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have h_normVac : 0 < ‖(ιₚ scaledVac : ℂ_[p])‖ := by simp [h_scaledVac, hlevel.2.1, hy]
  have h_factor :
      t =
        scaledVac * (∏ τ : P.Φ s, lossProductAt h (ν (τ, ())) : ℕ) ^ 2 := by
    dsimp [t, I, l]
    simp [h_scaledVac, c₀, Finset.prod_pow, Nat.mul_comm 12 (card (P.Φ s)), mul_right_comm]
  have h_normLoss : ‖(ιₚ (∏ τ : P.Φ s, lossProductAt h (ν (τ, ())) : ℕ) : ℂ_[p])‖ = p ^ (-valLoss) :=
    norm_natCast_prod_eq_rpow_neg_sum fun τ ↦ lossProductAt_ne_zero h _
  have h_normFactorial : ‖(ιₚ (∏ τ : P.Φ s, (ν (τ, ()))! : ℕ) : ℂ_[p])‖ = p ^ (-valFactorial) :=
    norm_natCast_prod_eq_rpow_neg_sum fun τ ↦ factorial_ne_zero _
  calc (p : ℝ) ^ (-Sₚ)
      = (‖(ιₚ scaledVac : ℂ_[p])‖ * (p ^ (-valLoss)) ^ 2)⁻¹ * p ^ (-valFactorial) *
          (p ^ (-(Sₚ + 2 * valLoss - valFactorial)) *
            ‖(ιₚ scaledVac : ℂ_[p])‖) := by
        simp only [neg_sub, rpow_sub hp_pos, rpow_add hp_pos, rpow_neg hp_pos.le, two_mul]
        field
    _ ≤ (‖(ιₚ scaledVac : ℂ_[p])‖ * (p ^ (-valLoss)) ^ 2)⁻¹ * p ^ (-valFactorial) *
          ‖ιₚ (P.vacuumScale s ^ 12 * coeff γ
            (twelveTaylorAt s piBar (indicatorDatumAt 𝔪 y₀)))‖ := by
        gcongr
    _ = _ := by
        rw [← h_normLoss, ← h_normFactorial, h_factor]
        simp only [map_mul, map_div₀, map_pow, norm_mul, norm_div, norm_pow]
        ring


end ThetaFunction
