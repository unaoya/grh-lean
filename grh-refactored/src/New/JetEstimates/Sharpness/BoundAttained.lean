module

public import New.JetEstimates.Sharpness.IndicatorValuations

/-!
# Sharpness of the valuation bound

* `New.Data.exists_le_norm_coeff_indicatorDatum`: the reduction to the curve. Some Taylor
  coefficient of degree `l` of an indicator datum, times the factor `vacuumScale ^ 12` of the
  integral vacuum, has valuation at most `val₁₂(l) + v(M ^ (12 f) c₀)`, where `c₀` is a value of the
  integral vacuum.
* `New.Data.sharpnessVacuumScale_spec`: for `κ ≤ l ≤ κ + x ^ 42`, a point `y` with nonzero integral
  vacuum gives a scalar `t = D.sharpnessVacuumScale l y` with small conjugates. At every prime some
  Taylor coefficient of degree `l` of an indicator datum, times `∏ l!` and `vacuumScale ^ 12`, has
  valuation at most `S_p + v(t)`.

The theta product times monomials in the function `y` along the forms of a tight frame is the Taylor
series of a vector with integral values, and Fourier inversion expands that vector in translates of
the vacuum. Each translate is a sum of indicator data times roots of unity.

Notions from other files:
* A tight frame of length `M` with multiplicities `c` is a family `w` of lattice vectors with
  `∑ c i Φ_σ(w i) conj(Φ_τ(w i)) = M δ_{σ τ}` (`New.IsTightFrame`). Here `M = D.M`.
* `val_n(l) ≤ r` (`CMLattice.LeastValLE`) says that some coefficient of degree `l` in some product
  over `n` copies of `H Θ` has valuation at most `r`. Here `Θ` is the theta product of the frame and
  `H` is an integral series in the functions `y` along the forms of the frame.
* `intVacuum V` is the vacuum `V.vacElem` times `vacuumScale ^ n`, where `n` is the rank of `V`.
* `π_M = D.piM` is the conjugate of the integer `π̄_M = D.piMBar` of `K`, of norm `M`.
* `D.localPrimeSumTotal p` is the forced divisibility `S_p` at the weights of `D`, the sum of
  `D.localPrimeSum p (D.weight τ) τ` over the infinite places `τ`.
* `α` is the finite idele of the Weil data of `D.E`, `𝔞₀ = E ∩ α Ô` its lattice, `finVec x` the
  adelic vector `(0, α x)` with zero part at infinity, and `D.f` the number of infinite places
  of `D.E`.

## Relation to the literature

Sharpness for one curve (slope `p / (p² - 1)`, attained in infinitely many degrees) is known in the
literature.

Related work: Bannai–Kobayashi, Algebraic theta functions and the p-adic interpolation of
Eisenstein–Kronecker numbers (arXiv v1), 2006; Bannai–Kobayashi–Yasuda, Radius of convergence of the
p-adic sigma function, 2017; Schneider–Teitelbaum, p-adic Fourier theory, 2001; Bannai–Kobayashi,
Integral structures on p-adic Fourier theory, 2016.
-/

@[expose] public section

open Finset MvPowerSeries ComplexConjugate Real IsUltrametricDist Fintype Nat Finsupp

namespace New

namespace Data

open CMLattice Parameters QuadField Pointwise

/-- The `p`-adic norm of a product of nonzero natural numbers is `p` to minus the sum of their
valuations. -/
lemma norm_natCast_prod_eq_rpow_neg_sum {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {X : Type}
    [Fintype X] {n : X → ℕ} (hn : ∀ x : X, n x ≠ 0) :
    ‖(ιₚ (∏ x : X, n x : ℕ) : ℂ_[p])‖ = p ^ (-∑ x : X, (padicValNat p (n x) : ℝ)) := by
  simp [norm_natCast_eq_inv_pow_padicValNat, hn, rpow_neg p.cast_nonneg, ← cast_sum,
    prod_pow_eq_pow_sum]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- The factor `M ^ (12 f) * (∏ τ, lossProduct (l τ) ^ 2) * intVacuum (finVec y)`
at the specified finite vacuum point. -/
noncomputable def sharpnessVacuumScale {P : Parameters} (D : Data P) (l : D.Φ → ℕ)
    (y : Fin 12 × Unit → 𝔸f D.E) : ℂ :=
  (D.M ^ (D.f * 12) * ∏ τ : D.Φ, D.lossProduct (l τ) ^ 2 : ℕ) *
    intVacuum D.twelveSpace (finVec y)

/-- Conjugate bound from the actual integer factor and the integral-vacuum estimate. -/
noncomputable def sharpnessVacuumConjugateBound {P : Parameters} (D : Data P) (l : D.Φ → ℕ) : ℝ :=
  ((D.M ^ (D.f * 12) * ∏ τ : D.Φ, D.lossProduct (l τ) ^ 2 : ℕ) : ℝ) *
    exp (P.vacuumBoundConst * P.q₁ D.towerExp ^ 2) ^ card (Fin 12 × Unit)

/-- The norm of each conjugate is bounded by the integer factor times the vacuum bound. -/
lemma norm_map_sharpnessVacuumScale_le {P : Parameters} (D : Data P) (l : D.Φ → ℕ)
    (y : Fin 12 × Unit → 𝔸f D.E) (σ : ℂ ≃+* ℂ) :
    ‖σ (D.sharpnessVacuumScale l y)‖ ≤ D.sharpnessVacuumConjugateBound l := by
  rw [sharpnessVacuumScale, map_mul, norm_mul, map_natCast, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_ringEquiv_intVacuum_le σ) (by positivity)

/-- Degrees at most `2 b` give the numerical exponential bound. -/
lemma sharpnessVacuumConjugateBound_le {P : Parameters} (D : Data P) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (l τ : ℝ) ≤ 2 * D.b) :
    D.sharpnessVacuumConjugateBound l ≤ exp (D.f * D.m / D.k * D.b) := by
  -- the vacuum and each loss product are bounded by exponentials; their exponents add up
  set lossBase : ℝ := 2 * D.b + D.lossFactorCount with h_lossBase
  have h_vac : exp (P.vacuumBoundConst * P.q₁ D.towerExp ^ 2) ^ card (Fin 12 × Unit) ≤
      exp (12 * (P.constantBound * D.q₁ ^ 2)) := by
    have h_const : (P.vacuumBoundConst : ℝ) ≤ P.constantBound := by
      rw [Parameters.constantBound, add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    grw [← exp_nat_mul, h_const]
    simp
  have h_loss (τ : D.Φ) : (D.lossProduct (l τ) : ℝ) ≤ lossBase ^ D.lossFactorCount := by
    grw [lossProduct, ascFactorial_le_pow_add, tsub_le_self, cast_pow, cast_add, hl τ]
  have h_int : ((D.M ^ (D.f * 12) * ∏ τ : D.Φ, D.lossProduct (l τ) ^ 2 : ℕ) : ℝ) ≤
      exp (12 * D.f * Real.log D.M + 2 * D.f * D.lossFactorCount * Real.log lossBase) := by
    have h_lossBase_pos : 0 < lossBase := by positivity
    calc _ ≤ (D.M : ℝ) ^ (D.f * 12) * ∏ _τ : D.Φ, (lossBase ^ D.lossFactorCount) ^ 2 := by
          push_cast
          grw [h_loss]
      _ = exp (Real.log D.M) ^ (D.f * 12) *
            (exp (Real.log lossBase) ^ D.lossFactorCount) ^ (2 * D.f) := by
          simp [exp_log, NeZero.pos D.M, h_lossBase_pos, ← pow_mul, mul_assoc]
      _ = _ := by
          simp only [← exp_nat_mul, ← exp_add]
          congr 1
          push_cast
          ring
  have h_exponent : 12 * D.f * Real.log D.M + 2 * D.f * D.lossFactorCount * Real.log lossBase +
      12 * (P.constantBound * D.q₁ ^ 2) ≤ D.f * D.m / D.k * D.b := by
    rw [h_lossBase, lossFactorCount]
    exact D.le_of_hasLogBound
  unfold sharpnessVacuumConjugateBound
  grw [h_int, h_vac, ← exp_add, h_exponent]

/-- Sharpness with explicit local degree conditions and the multiplicative conjugate bound. -/
theorem sharpnessVacuumScale_spec_of_degreeConditions {P : Parameters} (D : Data P)
    (ν : D.Φ × Unit →₀ ℕ) (hl : D.SharpnessDegreeConditions ν)
    (y : Fin 12 × Unit → 𝔸f D.E) (hy : intVacuum D.twelveSpace (finVec y) ≠ 0) :
    let l := fun τ : D.Φ ↦ ν (τ, ())
    let t := D.sharpnessVacuumScale l y
    t ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ D.sharpnessVacuumConjugateBound l) ∧
      ∀ 𝔪 : Modulus D.E, 𝔪.ideal = .span {D.piM} → ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ∃ (γ : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
          (∀ τ : D.Φ, ∑ b : Fin 12, γ (τ, b, ()) = l τ) ∧
          p ^ (-D.localPrimeSumTotal p) ≤ ‖ιₚ
            (P.vacuumScale D.towerExp ^ 12 / t * (∏ τ : D.Φ, (l τ)!) *
            coeff γ (D.twelveTaylor (D.indicatorDatum 𝔪 y₀)))‖ := by
  intro l
  -- Take `t = M ^ (12 f) c₀ ∏ B_τ ^ 2` for a nonzero value `c₀` of the integral vacuum; combine
  -- the reduction with the bound for `val₁₂(l)`.
  -- a tight frame with multiplicities at least `6 f b` and a unit linear form at every prime
  let J := D.levelFrameIndex
  let w := D.levelFrameVector
  let c := D.levelFrameCopies
  obtain ⟨hw, hc, h_unit⟩ := D.levelFrame_spec
  let intFactor : ℕ := D.M ^ (D.f * 12) * ∏ τ : D.Φ, D.lossProduct (l τ) ^ 2
  set c₀ : ℂ := intVacuum D.twelveSpace (finVec y)
  have ht : intFactor * c₀ ≠ 0 := by
    simp [intFactor, NeZero.ne D.M, hy, Finset.prod_eq_zero_iff, D.lossProduct_ne_zero]
  refine ⟨ht, D.norm_map_sharpnessVacuumScale_le l y,
    fun 𝔪 h𝔪 p hp _ ↦ ?_⟩
  let i₀ := D.levelUnitIndex p
  have hi₀ := h_unit p
  have h_degree (i : J) : ν.degree * 3 ≤ c i := by
    have h_sum : (ν.degree : ℝ) ≤ D.f * (2 * D.b) := by
      rw [degree_eq_sum, cast_sum]
      calc _ ≤ ∑ x : D.Φ × Unit, (2 * D.b) := sum_le_sum fun x _ ↦ D.le_two_mul_b hl x
        _ = _ := by simp
    rify
    linarith [hc i]
  let valLoss : ℝ := ∑ τ : D.Φ, (padicValNat p (D.lossProduct (ν (τ, ()))) : ℝ)
  let valFactorial : ℝ := ∑ τ : D.Φ, (padicValNat p (ν (τ, ()))! : ℝ)
  have h_leastVal : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 ν
      (D.localPrimeSumTotal p + 2 * valLoss - valFactorial) := by
    simpa only [sum_prod_type, Fintype.sum_unique, PUnit.default_eq_unit] using
      D.leastValLE_twelve hl hw (i₀ := i₀) fun x ↦ hi₀ x.1
  obtain ⟨γ, y₀, hγ, h_coeff⟩ := D.exists_le_norm_coeff_indicatorDatum hw h_degree h_leastVal h𝔪 y
  refine ⟨γ, y₀, hγ, ?_⟩
  -- Multiply by `l!` and divide by `t`.
  set scaledVac : ℂ := D.M ^ (D.f * 12) * c₀ with h_scaledVac
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have h_normVac : 0 < ‖(ιₚ scaledVac : ℂ_[p])‖ := by simp [h_scaledVac, NeZero.ne D.M, hy]
  have h_factor :
      D.sharpnessVacuumScale (fun τ ↦ ν (τ, ())) y =
        scaledVac * (∏ τ : D.Φ, D.lossProduct (ν (τ, ())) : ℕ) ^ 2 := by
    change (D.M ^ (D.f * 12) * ∏ τ : D.Φ, D.lossProduct (ν (τ, ())) ^ 2 : ℕ) * c₀ = _
    simp [h_scaledVac, Finset.prod_pow, mul_right_comm]
  have h_normLoss : ‖(ιₚ (∏ τ : D.Φ, D.lossProduct (ν (τ, ())) : ℕ) : ℂ_[p])‖ = p ^ (-valLoss) :=
    norm_natCast_prod_eq_rpow_neg_sum fun τ ↦ D.lossProduct_ne_zero _
  have h_normFactorial : ‖(ιₚ (∏ τ : D.Φ, (ν (τ, ()))! : ℕ) : ℂ_[p])‖ = p ^ (-valFactorial) :=
    norm_natCast_prod_eq_rpow_neg_sum fun τ ↦ factorial_ne_zero _
  calc (p : ℝ) ^ (-D.localPrimeSumTotal p)
      = (‖(ιₚ scaledVac : ℂ_[p])‖ * (p ^ (-valLoss)) ^ 2)⁻¹ * p ^ (-valFactorial) *
          (p ^ (-(D.localPrimeSumTotal p + 2 * valLoss - valFactorial)) *
            ‖(ιₚ scaledVac : ℂ_[p])‖) := by
        simp only [neg_sub, rpow_sub hp_pos, rpow_add hp_pos, rpow_neg hp_pos.le, two_mul]
        field
    _ ≤ (‖(ιₚ scaledVac : ℂ_[p])‖ * (p ^ (-valLoss)) ^ 2)⁻¹ * p ^ (-valFactorial) *
          ‖ιₚ (P.vacuumScale D.towerExp ^ 12 * coeff γ
            (D.twelveTaylor (D.indicatorDatum 𝔪 y₀)))‖ := by
        gcongr
    _ = _ := by
        rw [← h_normLoss, ← h_normFactorial, h_factor]
        simp only [map_mul, map_div₀, map_pow, norm_mul, norm_div, norm_pow]
        ring

/-- Sharpness. Let `D` be admissible data for the parameters `P`, with `K = ℚ(√-d)` for the prime
`d = P.d` and `E = D.E = P.E D.towerExp` the extension of `K` by the roots of unity of order
`q₁ = D.q₁`. For degrees `l` with `κ ≤ l ≤ κ + x ^ 42` at the weights `κ = D.weight`, the scale
`t = sharpnessVacuumScale D l y` at a nonzero vacuum value is nonzero and has all conjugates at most
`exp (f m b / k)`. At each prime `p` and embedding `ιₚ : ℂ → ℂ_[p]`, there are an exponent `γ` of
degree `l` and a class `y₀` modulo `𝔪 = (π_M)` for which the coefficient of
`twelveTaylor (indicatorDatum 𝔪 y₀)` at `γ`, times `vacuumScale ^ 12 ∏ l!`, has valuation at most
`S_p + v(t)`.

The numbers `x`, `b` are scales and `m`, `r` ranks of `D`, `k = r + 1 - m`, and `π_M = D.piM` is an
integer of `K` of norm `D.M`. -/
theorem sharpnessVacuumScale_spec {P : Parameters} (D : Data P) (l : D.Φ → ℕ)
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (y : Fin 12 × Unit → 𝔸f D.E) (hy : intVacuum D.twelveSpace (finVec y) ≠ 0) :
    let t := D.sharpnessVacuumScale l y
    t ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ exp (D.f * D.m / D.k * D.b)) ∧
      ∀ 𝔪 : Modulus D.E, 𝔪.ideal = .span {D.piM} → ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ∃ (γ : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
          (∀ τ : D.Φ, ∑ b : Fin 12, γ (τ, b, ()) = l τ) ∧
          p ^ (-D.localPrimeSumTotal p) ≤ ‖ιₚ
            (P.vacuumScale D.towerExp ^ 12 / t * (∏ τ : D.Φ, (l τ)!) *
            coeff γ (D.twelveTaylor (D.indicatorDatum 𝔪 y₀)))‖ := by
  obtain ⟨ν, rfl⟩ : ∃ ν : D.Φ × Unit →₀ ℕ, (fun τ ↦ ν (τ, ())) = l :=
    ⟨equivFunOnFinite.symm fun x ↦ l x.1, rfl⟩
  have hnear : D.IsDegreeInWeightInterval ν := ⟨fun τ ↦ (hl τ).1, fun τ ↦ (hl τ).2⟩
  have hdeg := hnear.toSharpnessDegreeConditions
  obtain ⟨hne, hnorm, hcoeff⟩ := D.sharpnessVacuumScale_spec_of_degreeConditions ν hdeg y hy
  exact ⟨hne, fun σ ↦ (hnorm σ).trans (D.sharpnessVacuumConjugateBound_le hdeg.2.1), hcoeff⟩

end Data

end New
