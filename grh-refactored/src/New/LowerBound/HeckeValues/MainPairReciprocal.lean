module

public import New.LowerBound.HeckeValues.TestFormPairings
public import New.LowerBound.HeckeValues.HeckeValueFactors
public import New.LowerBound.RegularFamily

/-!
# Normalized reciprocals of main-pair Hecke ratios

A test form from four blocks bounds the squared norm of a main-pair lift at a finite
place. The normalized reciprocal multiplies the inverse squared norm by the modulus factor,
an untwisted empty-row value and the test-form coefficient. The projection pairing bounds its
finite-place norm, and the untwisted lift and coefficient control all archimedean conjugates.

Notions from other files:
* `New.Data.CriticalPair`: An integer 1 ≤ z ≤ t and a character ν of U(1)(𝔸) of weight −c,
  z ≤ c(v) ≤ 4b, with tame part supported on the chosen places.
* `New.Data.CriticalPair.integralAlgebraicPart`: The product of
  `n_L = chosenGroupOrder * denomBound ^ 2` and the algebraic part `‖φ‖² / N(Q) ^ (2 z - 1)`
  (`New.Data.CriticalPair.algPart`); the first factor of `n_L` clears the orders of automorphism
  groups, the second the denominators of `φ`.
* `New.Data.CriticalPair.ratio`: The ratio |L(z, (νϑ^s)⁻¹)| / |L(z, ν⁻¹)| for a sign s (by default
  1), without the Euler factors at the level.

The data `D` over the parameters `P` supply the CM field `D.E`, with `f` infinite places and
`D.towerExp` its index in the tower over `K = ℚ(i√d)`, the natural numbers `m`, `k`, `r`, `t`, `M`
and `a`, and the reals `b`, `x`, `x₁` of the bounds. Here `M ^ f` is the norm of the product of the
chosen places, `x` the length of the prime sum, `projectionDenominatorLogBudget = f a log³ b / (m k)` and
`directionAmount` the sum over the infinite places `σ` of `jetSize (κ σ) - primeSum (κ σ) σ`, where
`κ = D.weight`, `jetSize` is the size of a derivative and `primeSum` measures its guaranteed
divisibility.

`P.vacuumScale D.towerExp` scales the vacuum of rank one to integral values, `P.jetScale D.towerExp`
scales Taylor series of theta functions, `modKernel` is the theta kernel given by a function on
matrices modulo an ideal and a polynomial, and `p.rowLengthSum` is `∑ τ, (p.negWeight τ - p.z)`.

## Relation to the literature

Norms of lifts of Hecke characters as L-values, their divisibility via congruences, and divisibility
at inert primes are known from the literature. Related work: Prasanna, Integrality of a ratio of
Petersson norms, 2006; Coates–Liang–Sujatha, Tate–Shafarevich group for elliptic curves with CM II,
2010 (after Katz, 1977); Y.-S. Lee, Hida family of theta lift from U(1) to definite U(2), 2024.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open Exchange

open ProductFormula

noncomputable section

namespace New.Data

open Matrix Fintype Real Finset IsUltrametricDist Rows LValueData Submodule CriticalPair Exchange
  AutChar

variable {P : Parameters} {D : Data P}

/-- The logarithmic errors for the untwisted norm, projection denominators, two auxiliary
ratios and the two conjugate test-form multipliers in the inverse ratio of one main pair. -/
def mainPairInverseRatioLogError (D : Data P) : ℝ :=
  (D.x ^ 33 + 8 * D.f) + D.projectionDenominatorLogBudget + 2 * D.x₁ +
    2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)

/-- Multiply the inverse squared main-pair norm by
`ϑ.normQ ^ (card (RankOneIndex p.z) - 1)`, the untwisted empty-row value,
and `c₀ * star c₀`. -/
noncomputable def normalizedMainPairReciprocal {j : D.LiftIndex} {p q : D.CriticalPair}
    (hp : p.IsMainPair j) (hq : q.HasEmptyRow (RankOneIndex p.z)) (c₀ : ℂ) (ϑ : D.Twist) : ℂ :=
  (ϑ.normQ ^ (card (RankOneIndex p.z) - 1) : ℕ) *
    (q.integralAlgebraicPart hq.hasLiftRank .one * (c₀ * star c₀)) /
    (‖p.normalizedPairLift hp.hasLiftRank ϑ‖ : ℂ) ^ 2

lemma normalizedMainPairReciprocal_one_eq {j : D.LiftIndex} {p q : D.CriticalPair}
    (hp : p.IsMainPair j) (hq : q.HasEmptyRow (RankOneIndex p.z)) (c₀ : ℂ) :
    normalizedMainPairReciprocal hp hq c₀ 1 =
      untwistedNormMultiplier hp hq * (c₀ * star c₀) := by
  simp [normalizedMainPairReciprocal, untwistedNormMultiplier, TameChar.normQ,
    toAutChar_one_and_toTwist_one_and_Q_one, Finset.prod_empty, div_mul_eq_mul_div]

/-- The product with the main-pair ratio equals the same product at the trivial twist. -/
lemma normalizedMainPairReciprocal_mul_ratio {j : D.LiftIndex} {p q : D.CriticalPair}
    (hp : p.IsMainPair j) (hq : q.HasEmptyRow (RankOneIndex p.z))
    (c₀ : ℂ) (ϑ : D.Twist) :
    normalizedMainPairReciprocal hp hq c₀ ϑ * p.ratio ϑ =
      normalizedMainPairReciprocal hp hq c₀ 1 := by
  have h_one : (TameChar.one : D.TameChar).normQ = 1 := by
    simp [TameChar.normQ, toAutChar_one_and_toTwist_one_and_Q_one]
  have h_value : (p.ratio ϑ)⁻¹ =
      (ϑ.normQ ^ (card (RankOneIndex p.z) - 1) : ℕ) *
        ((‖p.normalizedPairLift hp.hasLiftRank .one‖ : ℂ) ^ 2 /
          (‖p.normalizedPairLift hp.hasLiftRank ϑ‖ : ℂ) ^ 2) := by
    rw [ratio_eq_algPart_div hp.hasLiftRank, inv_div, algPart_eq_norm_sq_div hp.hasLiftRank TameChar.one,
      algPart_eq_norm_sq_div hp.hasLiftRank ϑ, h_one, Nat.cast_one, one_pow, div_one,
      div_div_eq_mul_div, Nat.cast_pow, mul_comm, mul_div_assoc]
  have h_mul : normalizedMainPairReciprocal hp hq c₀ ϑ =
      normalizedMainPairReciprocal hp hq c₀ 1 * (p.ratio ϑ)⁻¹ := by
    rw [h_value, normalizedMainPairReciprocal_one_eq, normalizedMainPairReciprocal, untwistedNormMultiplier]
    have h_ne : (‖p.normalizedPairLift hp.hasLiftRank .one‖ : ℂ) ≠ 0 := by simp
    field_simp
  rw [h_mul, mul_assoc, inv_mul_cancel₀ (p.ratio_ne_zero ϑ 1), mul_one]

lemma normalizedMainPairReciprocal_one_ne_zero {j : D.LiftIndex} {p q : D.CriticalPair}
    (hp : p.IsMainPair j) (hq : q.HasEmptyRow (RankOneIndex p.z))
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) : normalizedMainPairReciprocal hp hq c₀ 1 ≠ 0 := by
  simp [normalizedMainPairReciprocal_one_eq, untwistedNormMultiplier, hc₀]

/-- The archimedean bound for the reciprocal at the trivial twist. -/
lemma norm_map_normalizedMainPairReciprocal_one_le
    {j : D.LiftIndex} {p q : D.CriticalPair}
    (hp : p.IsMainPair j) (hq : q.HasEmptyRow (RankOneIndex p.z)) {c₀ : ℂ}
    (h_arch : ∀ σ : ℂ ≃+* ℂ, ‖σ c₀‖ ≤ exp (D.f * D.m / D.k * D.b + 3 * D.x ^ 34))
    (σ : ℂ ≃+* ℂ) :
    ‖σ (normalizedMainPairReciprocal hp hq c₀ 1)‖ ≤
      exp (D.x ^ 33 + 8 * D.f - ∑ τ : D.Φ, D.jetSize (D.weight τ) +
        2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)) := by
  rw [normalizedMainPairReciprocal_one_eq, map_mul, norm_mul, exp_add]
  have h_pair : ‖σ (c₀ * star c₀)‖ ≤ exp (2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)) := by
    rw [two_mul, exp_add, map_mul]
    exact norm_mul_le_of_le (h_arch σ) (h_arch (.trans starRingAut σ))
  exact mul_le_mul (norm_map_untwistedNormMultiplier_le hp hq σ) h_pair (norm_nonneg _) (exp_nonneg _)

/-- Use the test forms at `ι` and its conjugate, at the same twist, to bound
the normalized reciprocal at `ι`. The test forms are taken at the supplied vacuum point. -/
lemma norm_padic_normalizedMainPairReciprocal_le
    {j : D.LiftIndex} {p q q₂ : D.CriticalPair}
    (hp : p.IsMainPair j) (hq : q.HasEmptyRow (RankOneIndex p.z))
    (hq₂ : q₂.HasEmptyRow (Fin 4)) (y : Fin 12 × Unit → 𝔸f D.E)
    (hy : Parameters.intVacuum D.twelveSpace (Weil.finVec y) ≠ 0)
    (ι : PrimePadicIso) (ϑ : D.Twist) (hϑ : (ι.prime : ℕ).Coprime ϑ.normQ)
    {β' ρ : ℝ}
    (h_pairing : ∀ {Ξ Ξ' : (lValueData hp.hasLiftRank ϑ).descentPair.FormV},
      (lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm ι.prime Ξ →
      (lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm ι.prime Ξ' →
      ‖ι.iso (inner ℂ ((ℂ ∙ p.normalizedPairLift hp.hasLiftRank ϑ).starProjection Ξ)
        ((ℂ ∙ p.normalizedPairLift hp.hasLiftRank ϑ).starProjection Ξ'))‖ ≤ exp β')
    (h_ratio : ‖ι.iso (q₂.ratio ϑ)⁻¹‖ ≤ exp ρ) :
    ‖ι.iso (normalizedMainPairReciprocal hp hq (mainPairTestCoefficient hp hq₂ y) ϑ)‖ ≤
      exp (β' + 2 * ρ + 2 * (D.localPrimeSumTotal ι.prime * log ι.prime)) := by
  let c₀ := mainPairTestCoefficient hp hq₂ y
  let ζ : ℂ := q₂.ratio ϑ
  let φ := p.normalizedPairLift hp.hasLiftRank ϑ
  obtain ⟨hc₀_ne : c₀ ≠ 0, -, h_test⟩ := mainPairTestCoefficient_spec hp hq₂ y hy
  obtain ⟨Ξ, hΞ, h_le⟩ := @h_test ι.prime _ ⟨complexToCp ι.iso⟩ ϑ hϑ
  obtain ⟨Ξ', hΞ', h_le'⟩ := @h_test ι.prime _ ⟨(complexToCp ι.iso).comp starRingAut.toRingHom⟩ ϑ hϑ
  let T : ℂ := inner ℂ Ξ φ * inner ℂ φ Ξ'
  have h_both : ‖ι.iso (c₀ * star c₀ * ζ ^ 2)‖ *
      ((ι.prime : ℝ) ^ (-D.localPrimeSumTotal ι.prime)) ^ 2 ≤ ‖ι.iso T‖ := by
    have h_mul : ‖ι.iso (c₀ * ζ)‖ * (ι.prime : ℝ) ^ (-D.localPrimeSumTotal ι.prime) *
        (‖ι.iso (star c₀ * ζ)‖ * (ι.prime : ℝ) ^ (-D.localPrimeSumTotal ι.prime)) ≤
        ‖ι.iso (inner ℂ Ξ φ)‖ * ‖ι.iso (inner ℂ φ Ξ')‖ := by
      simpa [φ, ζ, star_ratio] using mul_le_mul h_le h_le' (by positivity) (norm_nonneg _)
    simp only [T, map_mul, map_pow, norm_mul, norm_pow] at h_mul ⊢
    linarith
  have hζ : ζ ≠ 0 := q₂.ratio_ne_zero ϑ 1
  have h_pos : 0 < ‖ι.iso T‖ := by
    have h_ne : ι.iso (c₀ * star c₀ * ζ ^ 2) ≠ 0 := by simp [hc₀_ne, hζ]
    exact lt_of_lt_of_le (by have := ι.prime.prop.pos; positivity) h_both
  let Q := (ϑ.normQ ^ (card (RankOneIndex p.z) - 1) : ℕ)
  let A := q.integralAlgebraicPart hq.hasLiftRank .one
  let B : ℂ := inner ℂ ((ℂ ∙ φ).starProjection Ξ) ((ℂ ∙ φ).starProjection Ξ')
  let P₀ : ℂ := (c₀ * star c₀) * (ζ ^ 2 / T)
  have h_proj : ‖ι.iso B‖ ≤ exp β' := by
    exact h_pairing hΞ hΞ'
  have h_pair : ‖ι.iso P₀‖ ≤ exp (2 * (D.localPrimeSumTotal ι.prime * log ι.prime)) := by
    have h_exp : ((ι.prime : ℝ) ^ (-D.localPrimeSumTotal ι.prime)) ^ 2 =
        (exp (2 * (D.localPrimeSumTotal ι.prime * log ι.prime)))⁻¹ := by
      rw [rpow_def_of_pos (mod_cast ι.prime.prop.pos), ← exp_nat_mul, ← Real.exp_neg]
      congr 1
      ring
    unfold P₀
    rw [← mul_div_assoc, map_div₀, norm_div, div_le_iff₀' h_pos, ← div_le_iff₀ (exp_pos _),
      div_eq_mul_inv, ← h_exp]
    exact h_both
  have hQ : ‖ι.iso (Q : ℂ)‖ ≤ 1 := by
    rw [map_natCast]
    exact norm_natCast_le_one ..
  have hA : ‖ι.iso A‖ ≤ 1 := norm_integralAlgebraicPart_one_le_one hq.hasLiftRank ι.iso
  have h_norm : B = T / (‖φ‖ : ℂ) ^ 2 := by
    unfold B T
    rw [inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.2 (starProjection_apply_mem ..), starProjection_singleton,
      inner_smul_right]
    simp [field]
  have hT : T ≠ 0 := fun h ↦ by simp [h] at h_pos
  have h_value : normalizedMainPairReciprocal hp hq (mainPairTestCoefficient hp hq₂ y) ϑ =
      (Q : ℂ) * A * B * ζ⁻¹ ^ 2 * P₀ := by
    rw [h_norm]
    simp only [Q, A, P₀, normalizedMainPairReciprocal, c₀, φ]
    field_simp
  rw [h_value]
  calc ‖ι.iso ((Q : ℂ) * A * B * ζ⁻¹ ^ 2 * P₀)‖ =
      ‖ι.iso (Q : ℂ)‖ * ‖ι.iso A‖ * ‖ι.iso B‖ * ‖ι.iso ζ⁻¹‖ ^ 2 * ‖ι.iso P₀‖ := by
        simp only [map_mul, map_pow, norm_mul, norm_pow]
    _ ≤ 1 * 1 * exp β' * (exp ρ) ^ 2 * exp (2 * (D.localPrimeSumTotal ι.prime * log ι.prime)) := by
      gcongr
    _ = _ := by
      simp only [one_mul, ← exp_nat_mul, ← exp_add, Nat.cast_ofNat]


end New.Data

end
