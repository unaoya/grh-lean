module

public import Foundations.LinearAlgebra.NumberTheory.General.PadicComplexInt
public import AutomorphicTheory.ThetaFunction.NumberTheory.Field.QuadraticPrimeValuations
public import Foundations.PowerSeries.General.Algebra.SeriesCongruences
public import AutomorphicTheory.ThetaFunction.CurveTheta.FrobeniusCongruence

/-!
# The exponent on one curve

Let `d ≡ 7` mod `8` be a prime (`PrimeSevenModEight d`), let `p` be a prime that does not split in
`ℚ(√-d)`, and let `𝒪` (`PadicComplexInt p`) be the ring of integers of `ℂ_p`; a series is integral if its
coefficients lie in `𝒪`.

* `ThetaFunction.CMLattice.exponentAtRoot_spec`: at a scale root `ϖ` of valuation `ρ_p` the series `θ(ϖ z)` is
  integral up to one exponential `exp (c_ϖ Ξ₁)`, where `c_ϖ = ϖ ^ (p + 1) / p`, the series `Ξ₁` is
  integral, and modulo `π_p` it has only terms `(z ^ p ^ e * z) ^ p ^ j` with `e ∈ I_p°`
  (`partnerExponents d p`: the odd numbers, and all numbers if `p = d`).

The proof has four steps.

1. Averaging `ζ ^ (-p - 1) g(ζ z)` over the `(q_p - 1)`-th roots of unity `ζ` replaces `g = -log θ`
   by its part `g^♭` in the degrees `≡ p + 1` mod `q_p - 1`.
2. The Frobenius congruence gives a functional equation for `Ξ₁ = -g^♭(ϖ z) / c_ϖ`.
3. The equation is solved degree by degree. With `Y = T(ϖ z) / ϖ ≡ ∑_j z ^ q_p ^ j` and a number
   `λ ∈ 𝒪` one has `Ξ₁ ≡ λ Y ^ (p + 1)` for inert `p` and `Ξ₁ ≡ λ (Y ^ 2 - z ^ 2 / 2)` for `p = d`.
   The coefficients of the terms are `λ` in the first case, and `λ / 2`, `λ` or `2 λ` in the second.
4. For inert `p` the coefficient of `z ^ (p + 1)` in `Ξ₁` is a unit, and so is `λ`.

Notions from other files:
* `chiK d p` is the Legendre symbol `(p / d)`; the prime `p` is non-split if `chiK d p ≠ 1`.
* `q_p = primeNorm d p` is the norm of a prime above `p`, `π_p = piPrime d p` is `√-d` if `p = d`
  and `p` otherwise, and `ρ_p = varpiValuation d p` is `v(π_p) / (q_p - 1)` with `v(p) = 1`.
* `C : CMLattice d` is a lattice in `ℂ` that is stable under the ring of integers of `ℚ(√-d)`, with
  a chosen point `t` of order two.
* `taylorVia ιₚ C.θ` is the Taylor series over `ℂ_p` of the theta function `θ` of `C`, along the
  embedding `ιₚ : ℂ →+* ℂ_[p]` fixed by `PadicPlace p`, and `C.negLogTheta` is `g = -log θ`.
* `C.integralSeriesRing` is the ring `𝒪[[y]] = 𝒪[[T]]`, where `y` is the Taylor series of
  `C.translatedY` and `T = C.formalParam` is the formal parameter.

## Relation to the literature

Earlier bounds for one curve at inert primes, which are not used: Bannai–Kobayashi, Algebraic theta
functions and the p-adic interpolation of Eisenstein–Kronecker numbers (first arXiv version, Theorem
4.1); Bannai–Kobayashi, Integral structures on p-adic Fourier theory; Bannai–Kobayashi–Yasuda, The
radius of convergence of the p-adic sigma function; Fujiwara, On divisibilities of special values of
real analytic Eisenstein series.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section


open PowerSeries Finset

namespace ThetaFunction

/-- The least positive degree `i₀ ≡ p + 1` mod `q_p - 1` at a non-split prime: `2` if `p = d`, and
`p + 1` if `p` is inert. The former name `leastFlatDegree` denoted the first positive degree in
the congruence part of the theta series. -/
def leastCongruentDegree (d p : ℕ) : ℕ := if p = d then 2 else p + 1

/-- Both possible least degrees, `2` and `p + 1`, are positive. -/
lemma leastCongruentDegree_pos (d p : ℕ) : 0 < leastCongruentDegree d p := by
  grind [leastCongruentDegree]

/-- The tail of the residue-class part of a power series after removing its term at degree `i`
and shifting down by `i + m`. Extracted coefficient by coefficient. -/
noncomputable def congruenceTail {R : Type*} [Semiring R] (m i : ℕ) (G : R⟦X⟧) : R⟦X⟧ :=
  mk fun k ↦ if i + m + k ≡ i [MOD m] then coeff (i + m + k) G else 0

/-- Let `G` be a series over the ring of integers `𝒪 = PadicComplexInt p` of `ℂ_p`, read over `ℂ_p` by
`seriesToCp`, and let `i < m`. The part `congruencePart m i` of `G` in the degrees `≡ i` mod `m` is
`l X ^ i + X ^ (i + m) H` with `l ∈ 𝒪` and `H ∈ 𝒪[[X]]`. -/
lemma congruencePart_eq_smul_X_pow_add {p : ℕ} [Fact p.Prime] {m i : ℕ} (hi : i < m)
    (G : (PadicComplexInt p)⟦X⟧) :
    congruencePart m i (seriesToCp G) = (coeff i G).val • X ^ i +
      X ^ (i + m) * seriesToCp (congruenceTail m i G) := by
  unfold congruenceTail
  ext n
  simp only [congruencePart, coeff_mk, map_add, coeff_smul, coeff_X_pow, coeff_X_pow_mul',
    coeff_seriesToCp, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h_large : i + m ≤ n
  · -- From the degree `i + m` on the part agrees with the shifted series.
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h_large
    rw [ite_eq_right (by omega : i + m + k ≠ i), ite_eq_left h_large, Nat.add_sub_cancel_left,
      zero_add]
    split_ifs <;> rfl
  · -- Below the degree `i + m` only the degree `i` is congruent to `i`.
    have h_iff : n ≡ i [MOD m] ↔ n = i :=
      ⟨fun h ↦ h.eq_of_abs_lt (abs_lt.2 (by omega)), fun h ↦ by rw [h]⟩
    simp only [h_iff, ite_eq_right h_large, add_zero]
    split_ifs with h_eq <;> simp [h_eq]

/-- A number of norm `p ^ r` is not zero. -/
lemma ne_zero_of_norm_eq_rpow {p : ℕ} [Fact p.Prime] {x : ℂ_[p]} {r : ℝ}
    (hx : ‖x‖ = (p : ℝ) ^ r) : x ≠ 0 := by
  rw [← norm_pos_iff, hx]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _

/-- Read the coefficients of `F` over the valuation ring when their norms are at most one. -/
noncomputable def integralCoeffSeries {p : ℕ} [Fact p.Prime] (F : ℂ_[p]⟦X⟧)
    (hF : ∀ n : ℕ, ‖coeff n F‖ ≤ 1) : (PadicComplexInt p)⟦X⟧ :=
  integralCoefficients F (mem_range_seriesToCp.2 hF)

/-- Each coefficient of `F` has norm at most one when its difference from the corresponding
integral coefficient of `G` has norm at most `‖π.val‖`. -/
lemma norm_coeff_le_one_of_congruent {p : ℕ} [Fact p.Prime] {π : PadicComplexInt p} {F : ℂ_[p]⟦X⟧}
    {G : (PadicComplexInt p)⟦X⟧} (h : ∀ n : ℕ, ‖coeff n F - (coeff n G).val‖ ≤ ‖π.val‖) (n : ℕ) :
    ‖coeff n F‖ ≤ 1 := by
  simpa using
    (IsUltrametricDist.norm_add_le_max (coeff n F - (coeff n G).val) (coeff n G).val).trans
      (max_le ((h n).trans (PadicComplexInt.mem_iff_norm_le_one.mp π.property))
        (PadicComplexInt.mem_iff_norm_le_one.mp (coeff n G).property))

/-- The integral series `Ξ` with the coefficients of `F` satisfies `seriesToCp Ξ = F` and
`C π ∣ Ξ - G` when the coefficient differences have norm at most `‖π.val‖`. -/
lemma integralCoeffSeries_congruent {p : ℕ} [Fact p.Prime] {π : PadicComplexInt p} {F : ℂ_[p]⟦X⟧}
    {G : (PadicComplexInt p)⟦X⟧} (h : ∀ n : ℕ, ‖coeff n F - (coeff n G).val‖ ≤ ‖π.val‖) :
    let Ξ := integralCoeffSeries F (norm_coeff_le_one_of_congruent h)
    seriesToCp Ξ = F ∧ C π ∣ Ξ - G := by
  constructor
  · exact integralCoefficients_spec _ _
  · refine C_dvd_iff_dvd_coeff.2 fun n ↦ dvd_iff_norm_le.2 ?_
    simpa [integralCoeffSeries, integralCoefficients] using h n

section Numbers
variable {p : ℕ} [Fact p.Prime] {d : ℕ} [PrimeSevenModEight d]

/-- At a non-split prime `p` (one with `chiK d p ≠ 1`), the degree
`i₀ = leastCongruentDegree d p` is less than `q_p - 1`, where `q_p = primeNorm d p`. -/
lemma leastCongruentDegree_lt (hp : chiK d p ≠ 1) :
    leastCongruentDegree d p < primeNorm d p - 1 := by
  rcases ramified_or_inert hp with ⟨hd, hq⟩ | ⟨hd, -, hq⟩
  · grind [leastCongruentDegree, (PrimeSevenModEight.mod_eight : d % 8 = 7)]
  · have h3 : 3 ≤ p := (Fact.out : p.Prime).two_le.lt_of_ne' (ne_two_of_chiK_ne_one hp)
    rw [leastCongruentDegree, ite_eq_right hd, hq, Nat.lt_sub_iff_add_lt]
    nlinarith

/-- At a non-split prime `p` (one with `chiK d p ≠ 1`), one has
`p + 1 ≡ i₀ = leastCongruentDegree d p` mod `q_p - 1`, where `q_p = primeNorm d p`. -/
lemma add_one_modEq_leastCongruentDegree (hp : chiK d p ≠ 1) :
    p + 1 ≡ leastCongruentDegree d p [MOD primeNorm d p - 1] := by
  rcases ramified_or_inert hp with ⟨hd, hq⟩ | ⟨hd, -, -⟩
  · have h_eq : p + 1 = p - 1 + 2 := by grind [(Fact.out : p.Prime).pos]
    rw [leastCongruentDegree, ite_eq_left hd, hq, h_eq]
    exact Nat.add_modEq_left
  · rw [leastCongruentDegree, ite_eq_right hd]

variable [PadicPlace p]

/-- Let `d ≡ 7` mod `8` be a prime and `p` a prime with Legendre symbol `chiK d p = (p / d) ≠ 1`.
The numbers `π_p = piPrime d p`, `q_p = primeNorm d p`, `i₀ = leastCongruentDegree d p` are
`√-d`, `p`, `2` if `p = d`, and `p`, `p²`, `p + 1` if `p` is inert. The embedding `ιₚ` of `π_p` in
`ℂ_p` is fixed by `PadicPlace p`. If `ϖ ≠ 0` and `‖ϖ‖ ^ (q_p - 1) = ‖π_p‖`, then
`π_p ϖ ^ i₀ / (q_p c_ϖ)` has norm one. -/
lemma norm_piPrime_mul_pow_leastCongruentDegree_div (hp : chiK d p ≠ 1) {ϖ : ℂ_[p]} (hϖ0 : ϖ ≠ 0)
    (hϖ : ‖ϖ‖ ^ (primeNorm d p - 1) = ‖ιₚ (piPrime d p)‖) :
    ‖ιₚ (piPrime d p) * ϖ ^ leastCongruentDegree d p /
      (primeNorm d p * (ϖ ^ (p + 1) / p))‖ = 1 := by
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rcases ramified_or_inert hp with ⟨hd, hq⟩ | ⟨hpd_ne, -, hq⟩
  · have h_norm : ‖ιₚ (piPrime d p)‖ = ‖ϖ ^ (p - 1)‖ := by rw [norm_pow, ← hϖ, hq]
    have h_eq : ιₚ (piPrime d p) * ϖ ^ 2 / (p * (ϖ ^ (p + 1) / p)) =
        ιₚ (piPrime d p) / ϖ ^ (p - 1) := by
      rw [pow_succ ϖ p, ← pow_sub_one_mul (Fact.out : p.Prime).ne_zero ϖ]
      field
    rw [leastCongruentDegree, ite_eq_left hd, hq, h_eq, norm_div, h_norm,
      div_self (norm_ne_zero_iff.2 (pow_ne_zero _ hϖ0))]
  · have h_eq : (p : ℂ_[p]) * ϖ ^ (p + 1) / (p ^ 2 * (ϖ ^ (p + 1) / p)) = 1 := by field
    rw [leastCongruentDegree, piPrime, ite_eq_right hpd_ne, ite_eq_right hpd_ne, hq, map_natCast,
      Nat.cast_pow, h_eq, norm_one]

end Numbers

namespace CMLattice
variable {p : ℕ} [Fact p.Prime] {d : ℕ} [PrimeSevenModEight d] (C : CMLattice d) [PadicPlace p]

/-! ## Step 1: averaging -/

/-- The series `g^♭`: the part of `g = -log θ` (`C.negLogTheta`) in the degrees `≡ p + 1` mod
`q_p - 1`, where `q_p = primeNorm d p` and `θ` is the theta function of `C`, a lattice with complex
multiplication by the ring of integers of `ℚ(√-d)`. -/
noncomputable def negLogThetaPart : ℂ_[p]⟦X⟧ :=
  congruencePart (primeNorm d p - 1) (p + 1) C.negLogTheta

/-- The exponent `Ξ₁ = -g^♭(ϖ z) / c_ϖ`, where `g^♭ = C.negLogThetaPart` and
`c_ϖ = ϖ ^ (p + 1) / p`. -/
noncomputable def exponentSeries (ϖ : ℂ_[p]) : ℂ_[p]⟦X⟧ :=
  -(ϖ ^ (p + 1) / p)⁻¹ • rescale ϖ C.negLogThetaPart

/-- The constant coefficient of the congruence part of `-log θ` is zero. -/
lemma constantCoeff_negLogThetaPart : constantCoeff C.negLogThetaPart = (0 : ℂ_[p]) := by
  rw [← coeff_zero_eq_constantCoeff_apply, negLogThetaPart, congruencePart, coeff_mk,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_negLogTheta, ite_self]

/-- Let `g = -log θ` and let `g^♭` be its part in the degrees `≡ p + 1` mod `q_p - 1`. The series
`θ exp g^♭ = exp (g^♭ - g)`, with `exp a` written `expSubst a`, lies in the ring `𝒪[[y]]` of series
with coefficients of norm at most one in the Taylor series of `y = C.translatedY`. -/
lemma expSubst_negLogThetaPart_sub_mem :
    expSubst (C.negLogThetaPart - C.negLogTheta : ℂ_[p]⟦X⟧) ∈ C.integralSeriesRing := by
  -- Its `(q_p - 1)`-th power is the product of the `exp (ζ ^ (-p - 1) g(ζ z) - g(z))` over the
  -- `(q_p - 1)`-th roots of unity `ζ`, and `q_p - 1` is prime to `p`.
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] (primeNorm d p - 1)
  let term (i : ℕ) : ℂ_[p]⟦X⟧ :=
    (ζ ^ i)⁻¹ ^ (p + 1) • rescale (ζ ^ i) C.negLogTheta - C.negLogTheta
  have h_zero : constantCoeff (C.negLogThetaPart - C.negLogTheta : ℂ_[p]⟦X⟧) = 0 := by
    simp [constantCoeff_negLogThetaPart, constantCoeff_negLogTheta]
  have h_term_zero (i : ℕ) : constantCoeff (term i) = 0 := by
    simp [term, constantCoeff_negLogTheta]
  have h_sum : ∑ _i ∈ range (primeNorm d p - 1), (C.negLogThetaPart - C.negLogTheta) =
      ∑ i ∈ range (primeNorm d p - 1), term i := by
    rw [sum_sub_distrib, sum_sub_distrib, negLogThetaPart, congruencePart_eq_sum hζ, sum_const,
      card_range, ← Nat.cast_smul_eq_nsmul ℂ_[p], smul_inv_smul₀ (NeZero.ne _)]
  have h_prod : expSubst (C.negLogThetaPart - C.negLogTheta : ℂ_[p]⟦X⟧) ^ (primeNorm d p - 1) =
      ∏ i ∈ range (primeNorm d p - 1), expSubst (term i) := by
    rw [← expSubst_sum h_term_zero, ← h_sum, expSubst_sum fun _ ↦ h_zero, prod_const, card_range]
  refine C.isSeriesGenerator_translatedY.expSubst_mem_of_pow_mem
    (coprime_primeNorm_sub_one d p) h_zero ?_
  rw [h_prod]
  exact prod_mem fun i _ ↦ C.expSubst_rescale_sub_mem_of_pow_eq_one
    (by rw [pow_right_comm, hζ.pow_eq_one, one_pow])

/-- For `ϖ ≠ 0` the exponent `Ξ₁ = C.exponentSeries ϖ` satisfies `c_ϖ Ξ₁ = -g^♭(ϖ z)`, where
`c_ϖ = ϖ ^ (p + 1) / p` and `g^♭ = C.negLogThetaPart`. -/
lemma smul_exponentSeries {ϖ : ℂ_[p]} (hϖ0 : ϖ ≠ 0) :
    (ϖ ^ (p + 1) / p) • C.exponentSeries ϖ = -rescale ϖ C.negLogThetaPart := by
  simp [exponentSeries, smul_smul, hϖ0, (Fact.out : p.Prime).ne_zero]

/-- The integral coefficients of `rescale ϖ (expSubst (g^♭ - g))`, with
`g^♭ = C.negLogThetaPart` and `g = C.negLogTheta`. -/
noncomputable def integralThetaFactor {ϖ : ℂ_[p]} (hϖ : ‖ϖ‖ ≤ p ^ (-varpiValuation d p)) :
    (PadicComplexInt p)⟦X⟧ :=
  integralCoefficients _ (C.rescale_mem_range_seriesToCp hϖ C.expSubst_negLogThetaPart_sub_mem)

/-- Let `θ` be the Taylor series of `C.θ`, the twisted translate of the sigma function of `C` by the
point `C.t` of order two, normalised to `θ(0) = 1` and read in `ℂ_p` by the embedding `ιₚ`. Let
`ϖ ≠ 0` have valuation at least `ρ_p = v(π_p) / (q_p - 1)`. Then `θ(ϖ z) = W exp (c_ϖ Ξ₁)` for a
series `W` over the integers of `ℂ_p`. -/
lemma integralThetaFactor_spec {ϖ : ℂ_[p]} (hϖ0 : ϖ ≠ 0)
    (hϖ : ‖ϖ‖ ≤ p ^ (-varpiValuation d p)) :
    rescale ϖ (taylorVia ιₚ C.θ) =
      seriesToCp (C.integralThetaFactor hϖ) * expSubst ((ϖ ^ (p + 1) / p) • C.exponentSeries ϖ) := by
  have hW := integralCoefficients_spec _ (C.rescale_mem_range_seriesToCp hϖ C.expSubst_negLogThetaPart_sub_mem)
  have h_flat_zero : constantCoeff (-C.negLogThetaPart : ℂ_[p]⟦X⟧) = 0 := by
    simp [constantCoeff_negLogThetaPart]
  have h_theta : taylorVia ιₚ C.θ = expSubst (C.negLogThetaPart - C.negLogTheta : ℂ_[p]⟦X⟧) *
      expSubst (-C.negLogThetaPart : ℂ_[p]⟦X⟧) := by
    rw [← expSubst_add _ (by simp [constantCoeff_negLogThetaPart, constantCoeff_negLogTheta])
      h_flat_zero, taylorVia_theta_eq_expSubst, ← sub_eq_add_neg, sub_sub_cancel_left]
  rw [integralThetaFactor, h_theta, map_mul, hW, smul_exponentSeries C hϖ0, rescale_subst h_flat_zero, map_neg]

/-! ## Step 2: the functional equation -/

/-- The integral series obtained from `H` by substituting `C.inverseFormalParameter`.
Its coefficients express `H` in `C.formalParam`. The former name `inParameter` referred to this
change of variable. -/
noncomputable def integralSeriesInFormalParameter {H : ℂ_[p]⟦X⟧}
    (hH : H ∈ C.integralSeriesRing) : (PadicComplexInt p)⟦X⟧ :=
  integralCoefficients _ (C.subst_inverseFormalParameter_mem_range hH)

/-- Leading coefficient in the congruence class of `i`. -/
noncomputable def classLeadingCoeff {H : ℂ_[p]⟦X⟧} (hH : H ∈ C.integralSeriesRing) (i : ℕ) :=
  coeff i (C.integralSeriesInFormalParameter hH)

/-- Remove the term of degree `i` in the congruence class and shift the remaining series
down by `i + primeNorm d p - 1`. Substitute `C.formalParam` into that tail. -/
noncomputable def classRemainder {H : ℂ_[p]⟦X⟧} (hH : H ∈ C.integralSeriesRing) (i : ℕ) :=
  subst C.formalParam
    (seriesToCp (congruenceTail (primeNorm d p - 1) i (C.integralSeriesInFormalParameter hH)))

/-- Let `T = C.formalParam` be the formal parameter, the part in the degrees `≡ 1` mod `q_p - 1` of
the Taylor series of `C.translatedY`, so that `C.integralSeriesRing = 𝒪[[T]]`. Let `i < q_p - 1`.
For `H ∈ 𝒪[[T]]` the part of `H` in the degrees `≡ i` mod `q_p - 1` has the form
`l T ^ i + T ^ (i + q_p - 1) H'` with `l ∈ 𝒪` and `H' ∈ 𝒪[[T]]`. -/
lemma classRemainder_spec {i : ℕ} (hi : i < primeNorm d p - 1)
    {H : ℂ_[p]⟦X⟧} (hH : H ∈ C.integralSeriesRing) :
    C.classRemainder hH i ∈ C.integralSeriesRing ∧
      congruencePart (primeNorm d p - 1) i H =
        (C.classLeadingCoeff hH i : ℂ_[p]) • C.formalParam ^ i +
        C.formalParam ^ (i + (primeNorm d p - 1)) * C.classRemainder hH i := by
  let G := C.integralSeriesInFormalParameter hH
  have hT : HasSubst (C.formalParam : ℂ_[p]⟦X⟧) := .of_constantCoeff_zero' C.constantCoeff_formalParam
  have hZ : HasSubst (C.inverseFormalParameter : ℂ_[p]⟦X⟧) :=
    .of_constantCoeff_zero' C.constantCoeff_inverseFormalParameter
  have h_coord : subst C.formalParam (seriesToCp G) = H := by
    rw [show seriesToCp G = subst C.inverseFormalParameter H from integralCoefficients_spec _ _,
      subst_comp_subst_apply hZ hT, C.inverseFormalParameter_subst, X_subst]
  refine ⟨C.mem_integralSeriesRing_iff_exists_subst_formalParam.2 ⟨_, rfl⟩, ?_⟩
  conv_lhs => rw [← h_coord]
  rw [congruencePart_subst_formalParam, congruencePart_eq_smul_X_pow_add hi G,
    subst_add hT, subst_smul hT, subst_mul hT, subst_pow hT, subst_pow hT, subst_X hT]
  rfl

/-- The coefficient of degree `leastCongruentDegree d p` in the Frobenius quotient
written in the formal parameter. -/
noncomputable def exponentLeadingCoeff (hp : chiK d p ≠ 1) : PadicComplexInt p :=
  C.classLeadingCoeff (C.negLogThetaFrobeniusQuotient_spec hp).1 (leastCongruentDegree d p)

/-- The part of the Frobenius quotient in degrees congruent to `leastCongruentDegree d p`
after removing that leading term and dividing by the formal parameter to the power
`leastCongruentDegree d p + (primeNorm d p - 1)`. -/
noncomputable def exponentFrobeniusTail (hp : chiK d p ≠ 1) : ℂ_[p]⟦X⟧ :=
  C.classRemainder (C.negLogThetaFrobeniusQuotient_spec hp).1 (leastCongruentDegree d p)

omit [PadicPlace p] in
/-- A congruence part commutes with subtraction of series. -/
private lemma congruencePart_sub (m r : ℕ) (f g : ℂ_[p]⟦X⟧) :
    congruencePart m r (f - g) = congruencePart m r f - congruencePart m r g := by
  ext n
  by_cases h : n ≡ r [MOD m] <;> simp [coeff_congruencePart, h]

omit [PadicPlace p] in
/-- A congruence part commutes with scalar multiplication of series. -/
private lemma congruencePart_smul (m r : ℕ) (a : ℂ_[p]) (f : ℂ_[p]⟦X⟧) :
    congruencePart m r (a • f) = a • congruencePart m r f := by
  ext n
  by_cases h : n ≡ r [MOD m] <;> simp [coeff_congruencePart, h]

/-- The Frobenius congruence for `g^♭ = C.negLogThetaPart`, the part of `g = -log θ` in the degrees
`≡ p + 1` mod `q_p - 1`. Let `d ≡ 7` mod `8` be a prime and `p` a prime that does not split in
`ℚ(√-d)`. The numbers `π_p = piPrime d p`, `q_p = primeNorm d p`, and
`i₀ = leastCongruentDegree d p` are `√-d`, `p`, `2` if `p = d`, and `p`, `p²`, `p + 1`
if `p` is inert. The formal parameter `T = C.formalParam` is the part in the degrees `≡ 1` mod
`q_p - 1` of the Taylor series of the coordinate function `y = C.translatedY`. Then
`q_p g^♭(z) - g^♭(ιₚ π_p z) = ιₚ π_p (l T ^ i₀ + T ^
(i₀ + q_p - 1) H)`, where `l = C.exponentLeadingCoeff hp` is integral and
`H = C.exponentFrobeniusTail hp` is integral in `T`. -/
lemma exponentFrobeniusTail_spec (hp : chiK d p ≠ 1) :
    let l := C.exponentLeadingCoeff hp
    let H := C.exponentFrobeniusTail hp
    H ∈ C.integralSeriesRing ∧
      (primeNorm d p : ℂ_[p]) • C.negLogThetaPart - rescale (ιₚ (piPrime d p)) C.negLogThetaPart =
        ιₚ (piPrime d p) • ((l : ℂ_[p]) • C.formalParam ^ leastCongruentDegree d p +
          C.formalParam ^ (leastCongruentDegree d p + (primeNorm d p - 1)) * H) := by
  obtain ⟨hG, h_frob⟩ := C.negLogThetaFrobeniusQuotient_spec hp
  obtain ⟨hH, h_part⟩ := C.classRemainder_spec (leastCongruentDegree_lt hp) hG
  refine ⟨hH, ?_⟩
  have h_mod (n : ℕ) :
      n ≡ p + 1 [MOD primeNorm d p - 1] ↔ n ≡ leastCongruentDegree d p [MOD primeNorm d p - 1] :=
    ⟨(·.trans (add_one_modEq_leastCongruentDegree hp)),
      (·.trans (add_one_modEq_leastCongruentDegree hp).symm)⟩
  have h_theta : congruencePart (primeNorm d p - 1) (leastCongruentDegree d p) C.negLogTheta =
      C.negLogThetaPart := by
    ext n
    simp only [negLogThetaPart, coeff_congruencePart, h_mod n]
  have h_frob_part :=
    congrArg (congruencePart (primeNorm d p - 1) (leastCongruentDegree d p)) h_frob
  rw [congruencePart_sub, congruencePart_smul, congruencePart_rescale, h_theta,
    congruencePart_smul] at h_frob_part
  exact h_frob_part.trans (congrArg (fun f : ℂ_[p]⟦X⟧ ↦ ιₚ (piPrime d p) • f) h_part)

/-- Multiply the integral lift of the rescaled Frobenius tail by `Y ^ (i₀ + q_p - 1)`,
where `i₀ = leastCongruentDegree d p` and `q_p = primeNorm d p`. -/
noncomputable def scaledExponentFrobeniusTail {ϖ : ℂ_[p]}
    (Y : (PadicComplexInt p)⟦X⟧) (hp : chiK d p ≠ 1)
    (hϖ : ‖ϖ‖ ≤ p ^ (-varpiValuation d p)) : (PadicComplexInt p)⟦X⟧ :=
  Y ^ (leastCongruentDegree d p + (primeNorm d p - 1)) *
    integralCoefficients _ (C.rescale_mem_range_seriesToCp hϖ (C.exponentFrobeniusTail_spec hp).1)

/-- The Frobenius congruence for `f(z) = g^♭(ϖ z)`. Let `p` be a prime that does not split in
`ℚ(√-d)`. The numbers `π_p = piPrime d p`, `q_p = primeNorm d p`, `i₀ = leastCongruentDegree d p`,
`ρ_p = varpiValuation d p` are `√-d`, `p`, `2`, `1 / (2 p - 2)` if `p = d`, and `p`, `p²`, `p + 1`,
`1 / (p² - 1)` if `p` is inert. If `‖ϖ‖ ≤ p ^ (-ρ_p)` and `T(ϖ z) = ϖ Y` with `Y ∈ 𝒪[[z]]`, then
`q_p f(z) - f(π_p z) = π_p ϖ ^ i₀ (λ' Y ^ i₀ + ϖ ^ (q_p - 1) R)` for some `λ' ∈ 𝒪` and
`R ∈ 𝒪[[z]]`. -/
lemma scaledExponentFrobeniusTail_spec {ϖ : ℂ_[p]} {Y : (PadicComplexInt p)⟦X⟧}
    (hp : chiK d p ≠ 1) (hϖ : ‖ϖ‖ ≤ p ^ (-varpiValuation d p))
    (hY : rescale ϖ C.formalParam = ϖ • seriesToCp Y) :
    let l := C.exponentLeadingCoeff hp
    let R := C.scaledExponentFrobeniusTail Y hp hϖ
    (primeNorm d p : ℂ_[p]) • rescale ϖ C.negLogThetaPart -
        rescale (ιₚ (piPrime d p)) (rescale ϖ C.negLogThetaPart) =
      (ιₚ (piPrime d p) * ϖ ^ leastCongruentDegree d p) •
        ((l : ℂ_[p]) • seriesToCp (Y ^ leastCongruentDegree d p) +
          ϖ ^ (primeNorm d p - 1) • seriesToCp R) := by
  set π : ℂ_[p] := ιₚ (piPrime d p)
  set q : ℕ := primeNorm d p
  set i : ℕ := leastCongruentDegree d p
  let l := C.exponentLeadingCoeff hp
  let H := C.exponentFrobeniusTail hp
  obtain ⟨hH, h_frob⟩ := C.exponentFrobeniusTail_spec hp
  change (q : ℂ_[p]) • C.negLogThetaPart - rescale π C.negLogThetaPart =
    π • ((l : ℂ_[p]) • C.formalParam ^ i + C.formalParam ^ (i + (q - 1)) * H) at h_frob
  let V := integralCoefficients _ (C.rescale_mem_range_seriesToCp hϖ hH)
  have hV : seriesToCp V = rescale ϖ H := integralCoefficients_spec _ _
  change (q : ℂ_[p]) • rescale ϖ C.negLogThetaPart -
    rescale π (rescale ϖ C.negLogThetaPart) =
      (π * ϖ ^ i) • ((l : ℂ_[p]) • seriesToCp (Y ^ i) +
        ϖ ^ (q - 1) • seriesToCp (Y ^ (i + (q - 1)) * V))
  calc
    _ = rescale ϖ ((q : ℂ_[p]) • C.negLogThetaPart - rescale π C.negLogThetaPart) := by
      rw [map_sub, rescale_smul, rescale_rescale, rescale_rescale, mul_comm]
    _ = π • ((l : ℂ_[p]) • (ϖ • seriesToCp Y) ^ i +
          (ϖ • seriesToCp Y) ^ (i + (q - 1)) * seriesToCp V) := by
      simp only [h_frob, map_mul, map_add, map_pow, rescale_smul, hY, hV]
    _ = _ := by
      simp only [map_mul, map_pow, smul_pow, smul_mul_assoc]
      module

/-- The leading coefficient of the Frobenius quotient multiplied by the unit
`-π_p * ϖ ^ i₀ / (q_p * (ϖ ^ (p + 1) / p))`, with `i₀ = leastCongruentDegree d p`. -/
noncomputable def exponentCongruenceCoeff {ϖ : ℂ_[p]} (hp : chiK d p ≠ 1)
    (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p)) : PadicComplexInt p :=
  let u : ℂ_[p] := -(ιₚ (piPrime d p) * ϖ ^ leastCongruentDegree d p /
    ((primeNorm d p : ℂ_[p]) * (ϖ ^ (p + 1) / p)))
  let hu : ‖u‖ = 1 :=
    (norm_neg _).trans (norm_piPrime_mul_pow_leastCongruentDegree_div hp
      (ne_zero_of_norm_eq_rpow hϖ) (by rw [hϖ, norm_piPrime_eq_rpow_pow]))
  ⟨u, PadicComplexInt.mem_iff_norm_le_one.mpr hu.le⟩ * C.exponentLeadingCoeff hp

/-- The functional equation, modulo `π_p`, for the exponent `Ξ₁`. Let `p` be a prime that does not
split in `ℚ(√-d)`. The numbers `π_p = piPrime d p`, `q_p = primeNorm d p`,
`i₀ = leastCongruentDegree d p`, `ρ_p = varpiValuation d p` are `√-d`, `p`, `2`, `1 / (2 p - 2)` if
`p = d`, and `p`, `p²`, `p + 1`, `1 / (p² - 1)` if `p` is inert. If `‖ϖ‖ = p ^ (-ρ_p)` and
`T(ϖ z) = ϖ Y` with `Y ∈ 𝒪[[z]]`, then
`(1 - π_p ^ n / q_p) [z ^ n] Ξ₁ ≡ λ [z ^ n] Y ^ i₀` modulo `π_p 𝒪` for all `n`,
with `λ = C.exponentCongruenceCoeff hp hϖ`. -/
lemma exponentCongruenceCoeff_spec {ϖ : ℂ_[p]} {Y : (PadicComplexInt p)⟦X⟧}
    (hp : chiK d p ≠ 1) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hY : rescale ϖ C.formalParam = ϖ • seriesToCp Y) :
    let l := C.exponentCongruenceCoeff hp hϖ
    ∀ n : ℕ,
      ‖(1 - ιₚ (piPrime d p) ^ n / primeNorm d p) * coeff n (C.exponentSeries ϖ) -
        (l * coeff n (Y ^ leastCongruentDegree d p)).val‖ ≤ ‖ιₚ (piPrime d p)‖ := by
  -- Divide the Frobenius congruence for `g^♭(ϖ z)` by `-q c_ϖ`. On the right a unit `u` appears,
  -- and the second term has the factor `ϖ ^ (q - 1)`, of norm `‖π‖`.
  set π : ℂ_[p] := ιₚ (piPrime d p)
  set q : ℕ := primeNorm d p
  set i : ℕ := leastCongruentDegree d p
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hq0 : (q : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (one_lt_primeNorm d p).ne_bot
  have hϖ0 : ϖ ≠ 0 := ne_zero_of_norm_eq_rpow hϖ
  have hϖπ : ‖ϖ‖ ^ (q - 1) = ‖π‖ := by rw [hϖ, norm_piPrime_eq_rpow_pow]
  let l := C.exponentLeadingCoeff hp
  let R := C.scaledExponentFrobeniusTail Y hp hϖ.le
  have h_scaled : (q : ℂ_[p]) • rescale ϖ C.negLogThetaPart - rescale π (rescale ϖ C.negLogThetaPart) =
      (π * ϖ ^ i) • ((l : ℂ_[p]) • seriesToCp (Y ^ i) + ϖ ^ (q - 1) • seriesToCp R) :=
    C.scaledExponentFrobeniusTail_spec hp hϖ.le hY
  let u : ℂ_[p] := -(π * ϖ ^ i / (q * (ϖ ^ (p + 1) / p)))
  have hu : ‖u‖ = 1 := (norm_neg _).trans (norm_piPrime_mul_pow_leastCongruentDegree_div hp hϖ0 hϖπ)
  dsimp only
  intro n
  have h_scaled_coeff : q * coeff n (rescale ϖ C.negLogThetaPart) -
      π ^ n * coeff n (rescale ϖ C.negLogThetaPart) =
        π * ϖ ^ i * (l * (coeff n (Y ^ i)).val + ϖ ^ (q - 1) * (coeff n R).val) := by
    simpa only [map_sub, map_add, coeff_smul, coeff_rescale _ π, smul_eq_mul, coeff_seriesToCp]
      using congrArg (coeff n) h_scaled
  have h_coeff : (1 - π ^ n / q) * coeff n (C.exponentSeries ϖ) - u * l * (coeff n (Y ^ i)).val =
      u * ϖ ^ (q - 1) * (coeff n R).val := by
    simp only [exponentSeries, coeff_smul, smul_eq_mul, u]
    rw [← mul_right_inj' hq0]
    linear_combination (norm := field) -(ϖ ^ (p + 1) / p)⁻¹ * h_scaled_coeff
  calc ‖(1 - π ^ n / q) * coeff n (C.exponentSeries ϖ) - u * l * (coeff n (Y ^ i)).val‖
    _ = ‖π‖ * ‖(coeff n R).val‖ := by
      rw [h_coeff, norm_mul, norm_mul, hu, one_mul, norm_pow, hϖπ]
    _ ≤ ‖π‖ := mul_le_of_le_one_right (norm_nonneg π) (PadicComplexInt.mem_iff_norm_le_one.mp (coeff n R).property)

/-! ## Step 3: solving the functional equation -/

/-- Let `p` be non-split in `ℚ(√-d)`, that is, `chiK d p ≠ 1`, and `q_p = primeNorm d p`. For any
`ϖ`, the exponent `Ξ₁ = C.exponentSeries ϖ` has no terms below the degree
`i₀ = leastCongruentDegree d p`, the least positive degree congruent to `p + 1` mod `q_p - 1`. -/
lemma coeff_exponentSeries_eq_zero_of_lt {ϖ : ℂ_[p]} (hp : chiK d p ≠ 1) {n : ℕ}
    (hn : n < leastCongruentDegree d p) :
    coeff n (C.exponentSeries ϖ) = 0 := by
  have h_degree_lt : leastCongruentDegree d p < primeNorm d p - 1 := leastCongruentDegree_lt hp
  have h_not : ¬n ≡ p + 1 [MOD primeNorm d p - 1] := fun h ↦ by
    have h_modEq : n ≡ leastCongruentDegree d p [MOD primeNorm d p - 1] :=
      h.trans (add_one_modEq_leastCongruentDegree hp)
    exact hn.ne (h_modEq.eq_of_lt_of_lt (hn.trans h_degree_lt) h_degree_lt)
  simp [exponentSeries, negLogThetaPart, congruencePart, h_not]

/-- Let `p` be non-split (`chiK d p ≠ 1`), `π_p = piPrime d p`, `q_p = primeNorm d p`, and let
`a ∈ PadicComplexInt p` satisfy `(1 - π_p ^ n / q_p) [z ^ n] Ξ₁ ≡ a` modulo `π_p` (through `ιₚ`) for the
exponent `Ξ₁ = C.exponentSeries ϖ`. Then `[z ^ n] Ξ₁ ≡ a` if `n > 2`, where the factor is `≡ 1`, and
if `n < leastCongruentDegree d p`, where `Ξ₁` has no term of degree `n`. -/
lemma norm_coeff_exponentSeries_sub_le {ϖ : ℂ_[p]} (hp : chiK d p ≠ 1) {n : ℕ}
    (hn : n < leastCongruentDegree d p ∨ 2 < n) {a : PadicComplexInt p}
    (h_eq : ‖(1 - ιₚ (piPrime d p) ^ n / primeNorm d p) * coeff n (C.exponentSeries ϖ) - a.val‖ ≤
      ‖ιₚ (piPrime d p)‖) :
    ‖coeff n (C.exponentSeries ϖ) - a.val‖ ≤ ‖ιₚ (piPrime d p)‖ := by
  rcases hn with hn | hn
  · simpa only [C.coeff_exponentSeries_eq_zero_of_lt hp hn, mul_zero] using h_eq
  · exact norm_sub_le_of_norm_one_sub_mul_sub_le (norm_piPrime_lt_one d)
      (norm_piPrime_pow_div_le hp hn) (PadicComplexInt.mem_iff_norm_le_one.mp a.property) h_eq

/-- Let `p` be inert in `ℚ(√-d)`, that is, `chiK d p = (p / d) = -1`, so that `π_p = piPrimeInt d`
is `p`, `q_p = primeNorm d p` is `p²` and `ρ_p = varpiValuation d p` is `1 / (p² - 1)`. If
`‖ϖ‖ = p ^ (-ρ_p)` and `T(ϖ z) = ϖ Y` with `Y ∈ 𝒪[[z]]`, then `Ξ₁` comes from a series `Ξ ∈ 𝒪[[z]]`
by the inclusion `seriesToCp`, and `Ξ ≡ λ Y ^ (p + 1)` modulo `π_p` for some `λ ∈ 𝒪`. -/
lemma norm_coeff_exponentSeries_sub_le_of_inert {ϖ : ℂ_[p]} {Y : (PadicComplexInt p)⟦X⟧}
    (h_inert : chiK d p = -1) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hY : rescale ϖ C.formalParam = ϖ • seriesToCp Y) (n : ℕ) :
    let l := C.exponentCongruenceCoeff (by simp [h_inert]) hϖ
    ‖coeff n (C.exponentSeries ϖ) - (coeff n (l • Y ^ (p + 1))).val‖ ≤ ‖ιₚ (piPrime d p)‖ := by
  have hp : chiK d p ≠ 1 := by simp [h_inert]
  have hpd_ne : p ≠ d := fun hd ↦ by simp [chiK_eq_zero_of_ramified hd] at h_inert
  have hp_two_le : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h_degree : leastCongruentDegree d p = p + 1 := ite_eq_right hpd_ne
  let l := C.exponentCongruenceCoeff hp hϖ
  have hl := C.exponentCongruenceCoeff_spec hp hϖ hY
  change ‖coeff n (C.exponentSeries ϖ) - (coeff n (l • Y ^ (p + 1))).val‖ ≤ ‖ιₚ (piPrime d p)‖
  exact C.norm_coeff_exponentSeries_sub_le hp (by omega)
    (by simpa only [h_degree, coeff_smul, smul_eq_mul] using hl n)

/-- At an inert prime, read `exponentSeries ϖ` over the valuation ring.
Its residue is `λ • Y ^ (p + 1)`, as in `integralExponentOfInert_spec`. -/
noncomputable def integralExponentOfInert {ϖ : ℂ_[p]} {Y : (PadicComplexInt p)⟦X⟧}
    (h_inert : chiK d p = -1) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hY : rescale ϖ C.formalParam = ϖ • seriesToCp Y) : (PadicComplexInt p)⟦X⟧ :=
  integralCoeffSeries _ (norm_coeff_le_one_of_congruent (π := piPrimeInt d)
    (C.norm_coeff_exponentSeries_sub_le_of_inert h_inert hϖ hY))

/-- The integral exponent at an inert prime recovers the exponent and has the stated residue. -/
lemma integralExponentOfInert_spec {ϖ : ℂ_[p]} {Y : (PadicComplexInt p)⟦X⟧}
    (h_inert : chiK d p = -1) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hY : rescale ϖ C.formalParam = ϖ • seriesToCp Y) :
    let Ξ := C.integralExponentOfInert h_inert hϖ hY
    let l := C.exponentCongruenceCoeff (by simp [h_inert]) hϖ
    seriesToCp Ξ = C.exponentSeries ϖ ∧ PowerSeries.C (piPrimeInt d) ∣ Ξ - l • Y ^ (p + 1) :=
  integralCoeffSeries_congruent (π := piPrimeInt d)
    (C.norm_coeff_exponentSeries_sub_le_of_inert h_inert hϖ hY)

/-- Let `p = d`, so that `π_p = piPrimeInt d` is `√-d`, `q_p = primeNorm d p` is `p` and
`ρ_p = varpiValuation d p` is `1 / (2 p - 2)`. Let `‖ϖ‖ = p ^ (-ρ_p)` and `T(ϖ z) = ϖ Y` with
`Y ∈ 𝒪[[z]]` and `[z ^ 2] Y ^ 2 ≡ 1` modulo `π_p`, and let `half` be the inverse of `2` in `𝒪`. Then
`Ξ₁` comes from a series `Ξ ∈ 𝒪[[z]]` by the inclusion `seriesToCp`, and `Ξ ≡ λ (Y ^ 2 - z ^ 2 / 2)`
modulo `π_p` for some `λ ∈ 𝒪`. -/
lemma norm_coeff_exponentSeries_sub_le_of_ramified {ϖ : ℂ_[p]} {Y : (PadicComplexInt p)⟦X⟧}
    (hd : p = d) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hY : rescale ϖ C.formalParam = ϖ • seriesToCp Y)
    (hY_two : piPrimeInt d ∣ 1 - coeff 2 (Y ^ 2)) {half : PadicComplexInt p} (h_half : 2 * half = 1) (n : ℕ) :
    let l := C.exponentCongruenceCoeff (by simp [chiK_eq_zero_of_ramified hd]) hϖ
    ‖coeff n (C.exponentSeries ϖ) - (coeff n (l • (Y ^ 2 - half • X ^ 2))).val‖ ≤
      ‖ιₚ (piPrime d p)‖ := by
  have h_chi : chiK d p = 0 := chiK_eq_zero_of_ramified hd
  have hp : chiK d p ≠ 1 := by simp [h_chi]
  have hq : primeNorm d p = p := by simp [primeNorm, h_chi]
  have h_degree : leastCongruentDegree d p = 2 := ite_eq_left hd
  let l := C.exponentCongruenceCoeff hp hϖ
  have hl (n : ℕ) :
      ‖(1 - ιₚ (piPrime d p) ^ n / primeNorm d p) * coeff n (C.exponentSeries ϖ) -
        (l * coeff n (Y ^ 2)).val‖ ≤ ‖ιₚ (piPrime d p)‖ := by
    simpa only [h_degree] using C.exponentCongruenceCoeff_spec hp hϖ hY n
  change ‖coeff n (C.exponentSeries ϖ) - (coeff n (l • (Y ^ 2 - half • X ^ 2))).val‖ ≤
    ‖ιₚ (piPrime d p)‖
  rw [coeff_smul, map_sub, coeff_smul, coeff_X_pow, smul_eq_mul, smul_eq_mul]
  obtain rfl | hn := eq_or_ne n 2
  · -- In degree `2` the factor is `2`: from `2 x ≡ λ c` and `c ≡ 1` follows `x ≡ λ (c - 1 / 2)`.
    rw [ite_eq_left rfl, mul_one]
    set x : ℂ_[p] := coeff 2 (C.exponentSeries ϖ)
    set c : PadicComplexInt p := coeff 2 (Y ^ 2)
    have h_factor : 1 - ιₚ (piPrime d p) ^ 2 / primeNorm d p = 2 := by
      rw [hq, piPrime_sq_of_ramified hd, neg_div, div_self (NeZero.ne _), sub_neg_eq_add,
        one_add_one_eq_two]
    have h_double : ‖2 * x - (l * c).val‖ ≤ ‖ιₚ (piPrime d p)‖ := by
      simpa only [h_factor] using hl 2
    have h_one : ‖(l * (1 - c)).val‖ ≤ ‖ιₚ (piPrime d p)‖ := dvd_iff_norm_le.1 (hY_two.mul_left l)
    have h_eq : x - (l * (c - half)).val =
        half.val * ((2 * x - (l * c).val) + (l * (1 - c)).val) := by
      have h_coe : 2 * half.val = 1 := congrArg Subtype.val h_half
      push_cast
      linear_combination -(x - l * c) * h_coe
    rw [h_eq, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicComplexInt.mem_iff_norm_le_one.mp half.property)).trans
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h_double h_one))
  · rw [ite_eq_right hn, mul_zero, sub_zero]
    exact C.norm_coeff_exponentSeries_sub_le hp (by omega) (hl n)

/-- At a ramified prime, read `exponentSeries ϖ` over the valuation ring.
Its residue is `λ • (Y ^ 2 - half • X ^ 2)`, as in `integralExponentOfRamified_spec`. -/
noncomputable def integralExponentOfRamified {ϖ : ℂ_[p]} {Y : (PadicComplexInt p)⟦X⟧}
    (hd : p = d) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hY : rescale ϖ C.formalParam = ϖ • seriesToCp Y)
    (hY_two : piPrimeInt d ∣ 1 - coeff 2 (Y ^ 2)) {half : PadicComplexInt p} (h_half : 2 * half = 1) :
    (PadicComplexInt p)⟦X⟧ :=
  integralCoeffSeries _ (norm_coeff_le_one_of_congruent (π := piPrimeInt d)
    (C.norm_coeff_exponentSeries_sub_le_of_ramified hd hϖ hY hY_two h_half))

/-- The integral exponent at the ramified prime recovers the exponent and has the stated residue. -/
lemma integralExponentOfRamified_spec {ϖ : ℂ_[p]} {Y : (PadicComplexInt p)⟦X⟧}
    (hd : p = d) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hY : rescale ϖ C.formalParam = ϖ • seriesToCp Y)
    (hY_two : piPrimeInt d ∣ 1 - coeff 2 (Y ^ 2)) {half : PadicComplexInt p} (h_half : 2 * half = 1) :
    let Ξ := C.integralExponentOfRamified hd hϖ hY hY_two h_half
    let l := C.exponentCongruenceCoeff (by simp [chiK_eq_zero_of_ramified hd]) hϖ
    seriesToCp Ξ = C.exponentSeries ϖ ∧
      PowerSeries.C (piPrimeInt d) ∣ Ξ - l • (Y ^ 2 - half • X ^ 2) :=
  integralCoeffSeries_congruent (π := piPrimeInt d)
    (C.norm_coeff_exponentSeries_sub_le_of_ramified hd hϖ hY hY_two h_half)

end CMLattice

section Reduction
variable {p : ℕ} [Fact p.Prime] {d : ℕ} [PrimeSevenModEight d] [PadicPlace p]

/-- Two power series agree modulo `a` coefficient by coefficient exactly when `C a` divides
their difference. -/
lemma map_quotient_span_singleton_eq_iff {R : Type*} [CommRing R] (a : R) (F G : R⟦X⟧) :
    F.map (Ideal.Quotient.mk (Ideal.span {a})) = G.map (Ideal.Quotient.mk (Ideal.span {a})) ↔
      C a ∣ F - G := by
  simp only [PowerSeries.ext_iff, coeff_map, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    C_dvd_iff_dvd_coeff, map_sub]

/-- Reduction modulo `π_p` of two series agrees if and only if their difference is divisible by
the constant series `C π_p`. -/
lemma map_reducePiPrime_eq_iff {F G : (PadicComplexInt p)⟦X⟧} :
    F.map (reducePiPrime d) = G.map (reducePiPrime d) ↔ C (piPrimeInt d) ∣ F - G :=
  map_quotient_span_singleton_eq_iff (piPrimeInt d) F G

open scoped Classical in
/-- Let `Y ≡ ∑_j z ^ q_p ^ j` modulo `π_p`, where `q_p = primeNorm d p` and `π_p = piPrimeInt d`.
If the powers of `q_p` are the `p ^ i` with `i ∈ I`, then `Y` reduces to `∑_{i ∈ I} z ^ p ^ i`. -/
lemma map_reducePiPrime_eq_primePowerSeries {Y : (PadicComplexInt p)⟦X⟧}
    (hY : ∀ n : ℕ, piPrimeInt d ∣ coeff n Y - if ∃ j : ℕ, n = primeNorm d p ^ j then 1 else 0)
    {I : Set ℕ} (hI : ∀ n : ℕ, (∃ j : ℕ, n = primeNorm d p ^ j) ↔ ∃ i ∈ I, n = p ^ i) :
    Y.map (reducePiPrime d) = primePowerSeries (PadicComplexInt p ⧸ Ideal.span {piPrimeInt d}) p I := by
  ext n
  rw [coeff_map, reducePiPrime_eq_iff.2 (hY n), primePowerSeries, coeff_mk,
    apply_ite (reducePiPrime d), map_one, map_zero]
  exact if_congr (hI n) rfl rfl

open scoped Classical in
/-- Let `Y ≡ ∑_j z ^ q_p ^ j` modulo `π_p`, where `q_p = primeNorm d p` and `π_p = piPrimeInt d`.
If `q_p = p ^ 2`, as for inert `p`, then `Y ^ p Y` is congruent to the product of
`∑_{i odd} z ^ p ^ i` and `∑_{i even} z ^ p ^ i`. -/
lemma C_dvd_pow_sub_primePowerSeries_odd_mul_even {Y : (PadicComplexInt p)⟦X⟧}
    (hY : ∀ n : ℕ, piPrimeInt d ∣ coeff n Y - if ∃ j : ℕ, n = primeNorm d p ^ j then 1 else 0)
    (hq : primeNorm d p = p ^ 2) :
    C (piPrimeInt d) ∣ Y ^ (p + 1) - primePowerSeries (PadicComplexInt p) p {i : ℕ | Odd i} *
      primePowerSeries (PadicComplexInt p) p {i : ℕ | Even i} := by
  have h_powers (n : ℕ) :
      (∃ j : ℕ, n = primeNorm d p ^ j) ↔ ∃ i ∈ {i : ℕ | Even i}, n = p ^ i := by
    simp [hq, ← pow_mul, even_iff_exists_two_mul]
  rw [← map_reducePiPrime_eq_iff, map_pow, map_reducePiPrime_eq_primePowerSeries hY h_powers,
    pow_succ, primePowerSeries_even_pow, map_mul, map_primePowerSeries, map_primePowerSeries]

open scoped Classical in
/-- Let `Y ≡ ∑_j z ^ q_p ^ j` modulo `π_p`, where `q_p = primeNorm d p` and `π_p = piPrimeInt d`.
If `q_p = p`, as for `p = d`, then `Y ^ 2` is congruent to the square of `∑_i z ^ p ^ i`. -/
lemma C_dvd_sq_sub_primePowerSeries_univ_sq {Y : (PadicComplexInt p)⟦X⟧}
    (hY : ∀ n : ℕ, piPrimeInt d ∣ coeff n Y - if ∃ j : ℕ, n = primeNorm d p ^ j then 1 else 0)
    (hq : primeNorm d p = p) :
    C (piPrimeInt d) ∣ Y ^ 2 - primePowerSeries (PadicComplexInt p) p Set.univ ^ 2 := by
  rw [← map_reducePiPrime_eq_iff, map_pow, map_pow, map_primePowerSeries,
    map_reducePiPrime_eq_primePowerSeries (I := Set.univ) hY fun n ↦ by simp [hq]]

/-!
## Step 4: the unit

The coefficient of `z ^ (p + 1)` in `Ξ₁` is a unit multiple of that of `z ^ (p - 1)` in `x`, which
is a unit by `ThetaFunction.CMLattice.norm_coeff_taylorVia_translatedX_eq_one`.
-/

/-- Let `d ≡ 7` mod `8` be a prime, `C` a lattice stable under the ring of integers of `ℚ(√-d)`, and
`p` a prime that is inert there. For `ϖ ≠ 0` the coefficient of `z ^ (p + 1)` in
`Ξ₁ = C.exponentSeries ϖ = -(p / ϖ ^ (p + 1)) g^♭(ϖ z)` has norm one. -/
lemma CMLattice.norm_coeff_exponentSeries_eq_one {p : ℕ} [Fact p.Prime] {d : ℕ}
    [PrimeSevenModEight d] (C : CMLattice d) [PadicPlace p] {ϖ : ℂ_[p]}
    (h_inert : chiK d p = -1) (hϖ0 : ϖ ≠ 0) :
    ‖coeff (p + 1) (C.exponentSeries ϖ)‖ = 1 := by
  have h_exponent : coeff (p + 1) (C.exponentSeries ϖ) = -(p * coeff (p + 1) C.negLogTheta) := by
    rw [exponentSeries, coeff_smul, coeff_rescale, negLogThetaPart, congruencePart, coeff_mk,
      ite_eq_left (Nat.ModEq.refl _), smul_eq_mul]
    field
  -- Up to its constant term, `x` is the second derivative of `g`.
  have h_deriv : coeff (p - 1) (taylorVia ιₚ C.translatedX) =
      p * coeff (p + 1) C.negLogTheta * (p + 1 : ℕ) := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := Nat.exists_eq_add_of_le' (Fact.out : p.Prime).two_le
    simp only [Nat.add_one_sub_one, ← C.coeff_succ_succ_succ_negLogTheta_mul]
    push_cast
    ring
  have h_unit : ‖((p + 1 : ℕ) : ℂ_[p])‖ = 1 :=
    (Nat.coprime_self_add_right.2 (Nat.coprime_one_right p)).norm_natCast_eq_one ℂ_[p]
  calc ‖coeff (p + 1) (C.exponentSeries ϖ)‖
    _ = ‖p * coeff (p + 1) C.negLogTheta * ((p + 1 : ℕ) : ℂ_[p])‖ := by
      rw [h_exponent, norm_neg, norm_mul _ ((p + 1 : ℕ) : ℂ_[p]), h_unit, mul_one]
    _ = 1 := by rw [← h_deriv, C.norm_coeff_taylorVia_translatedX_eq_one h_inert]

end Reduction

open WithPiTopology

variable {p : ℕ} [Fact p.Prime]

/-- For any set `S` of exponents and any coefficients `λ_{e j}` in the valuation ring of `ℂ_p`, the
family `λ_{e j} (X ^ p ^ e X) ^ p ^ j` over `e ∈ S` and `j ∈ ℕ` is summable in the topology of
coefficientwise convergence. -/
lemma summable_smul_X_pow_mul_X_pow (S : Set ℕ) (l : ℕ → ℕ → PadicComplexInt p) :
    Summable fun x : S × ℕ ↦
      l x.1 x.2 • (X ^ p ^ (x.1 : ℕ) * X : (PadicComplexInt p)⟦X⟧) ^ p ^ x.2 := by
  have h_order (e : ℕ) :
      ((p ^ e + 1 : ℕ) : ℕ∞) ≤ MvPowerSeries.order (X ^ p ^ e * X : (PadicComplexInt p)⟦X⟧) := by
    rw [← pow_succ]
    exact MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero _ constantCoeff_X
  exact summable_smul_pow_pow (Fact.out : p.Prime).one_lt h_order S l

variable {d : ℕ} [PrimeSevenModEight d] (C : CMLattice d) [PadicPlace p]

open scoped Classical in
/-- The exponent modulo `π_p` at an inert prime. Let `p` be inert in `ℚ(√-d)`, that is,
`chiK d p = (p / d) = -1`, so that `π_p = piPrimeInt d` is `p`, `q_p = primeNorm d p` is `p²` and
`ρ_p = varpiValuation d p` is `1 / (p² - 1)`. Let `‖ϖ‖ = p ^ (-ρ_p)` and `T(ϖ z) = ϖ Y` with
`Y ∈ 𝒪[[z]]` and `Y ≡ ∑_j z ^ q_p ^ j` modulo `π_p`. Then `Ξ₁` comes from a series `Ξ ∈ 𝒪[[z]]` by
the inclusion `seriesToCp`, and `Ξ ≡ ∑_{e odd} ∑_j λ (z ^ p ^ e z) ^ p ^ j` modulo `π_p` for a unit
`λ` of `𝒪`. -/
lemma CMLattice.inertExponentTsum_spec {ϖ : ℂ_[p]} {Y : (PadicComplexInt p)⟦X⟧}
    (h_inert : chiK d p = -1) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hTY : rescale ϖ C.formalParam = ϖ • seriesToCp Y)
    (hY : ∀ n : ℕ, piPrimeInt d ∣ coeff n Y - if ∃ j : ℕ, n = primeNorm d p ^ j then 1 else 0) :
    let Ξ := C.integralExponentOfInert h_inert hϖ hTY
    let l := C.exponentCongruenceCoeff (by simp [h_inert]) hϖ
    seriesToCp Ξ = C.exponentSeries ϖ ∧
      PowerSeries.C (piPrimeInt d) ∣
        Ξ - ∑' x : {e : ℕ | Odd e} × ℕ, l • (X ^ p ^ (x.1 : ℕ) * X) ^ p ^ x.2 ∧
      IsUnit l := by
  have hp_ne_two : p ≠ 2 := ne_two_of_chiK_ne_one (d := d) (by simp [h_inert])
  let Ξ := C.integralExponentOfInert h_inert hϖ hTY
  let l := C.exponentCongruenceCoeff (by simp [h_inert]) hϖ
  obtain ⟨hΞ, hΞ_congr⟩ := C.integralExponentOfInert_spec h_inert hϖ hTY
  set P : (PadicComplexInt p)⟦X⟧ := primePowerSeries (PadicComplexInt p) p {i : ℕ | Odd i} *
    primePowerSeries (PadicComplexInt p) p {i : ℕ | Even i}
  have hY_pow_congr : PowerSeries.C (piPrimeInt d) ∣ Y ^ (p + 1) - P :=
    C_dvd_pow_sub_primePowerSeries_odd_mul_even hY (by rw [primeNorm, ite_eq_left h_inert])
  have h_dvd : PowerSeries.C (piPrimeInt d) ∣ Ξ - l • P :=
    dvd_sub_smul_of_dvd_sub hΞ_congr hY_pow_congr
  refine ⟨hΞ, ?_, ?_⟩
  · rwa [(hasSum_primePowerSeries_odd_mul_even hp_ne_two l).tsum_eq]
  · -- The number `λ` is congruent to the coefficient of `z ^ (p + 1)` in `Ξ`.
    have h_coeff : coeff (p + 1) P = 1 := by
      simpa using coeff_primePowerSeries_odd_mul_even (R := PadicComplexInt p) hp_ne_two odd_one 0
    have h_unit : IsUnit (coeff (p + 1) Ξ) := by
      rw [isUnit_integer_iff_norm_eq_one, ← coeff_seriesToCp, hΞ]
      exact C.norm_coeff_exponentSeries_eq_one h_inert (ne_zero_of_norm_eq_rpow hϖ)
    refine isUnit_of_piPrimeInt_dvd_sub (d := d) h_unit ?_
    simpa only [map_sub, coeff_smul, h_coeff, smul_eq_mul, mul_one]
      using C_dvd_iff_dvd_coeff.1 h_dvd (p + 1)

open scoped Classical in
/-- At a ramified prime the congruence `Y ≡ ∑ⱼ X^(p^j)` modulo `π_p` gives
`Y² ≡ (∑ⱼ X^(p^j))²` modulo `π_p`. -/
lemma ramifiedFormalSeries_sq_congruent {Y : (PadicComplexInt p)⟦X⟧} (hd : p = d)
    (hY : ∀ n : ℕ, piPrimeInt d ∣ coeff n Y - if ∃ j : ℕ, n = primeNorm d p ^ j then 1 else 0) :
    PowerSeries.C (piPrimeInt d) ∣ Y ^ 2 - primePowerSeries (PadicComplexInt p) p Set.univ ^ 2 := by
  have hq : primeNorm d p = p := by simp [primeNorm, chiK_eq_zero_of_ramified hd]
  exact C_dvd_sq_sub_primePowerSeries_univ_sq hY hq

open scoped Classical in
/-- At a ramified prime, `coeff 2 (Y ^ 2) ≡ 1` modulo `π_p`. -/
lemma ramifiedFormalSeries_coeff_two {Y : (PadicComplexInt p)⟦X⟧} (hd : p = d)
    (hY : ∀ n : ℕ, piPrimeInt d ∣ coeff n Y - if ∃ j : ℕ, n = primeNorm d p ^ j then 1 else 0) :
    piPrimeInt d ∣ 1 - coeff 2 (Y ^ 2) := by
  have hp_ne_two : p ≠ 2 := ne_two_of_chiK_ne_one (d := d) (by simp [chiK_eq_zero_of_ramified hd])
  have h_coeff : coeff 2 (primePowerSeries (PadicComplexInt p) p Set.univ ^ 2) = 1 := by
    simpa using coeff_primePowerSeries_univ_sq (R := PadicComplexInt p) hp_ne_two 0 0
  rw [dvd_sub_comm, ← h_coeff, ← map_sub]
  exact C_dvd_iff_dvd_coeff.1 (ramifiedFormalSeries_sq_congruent hd hY) 2

open scoped Classical in
/-- The exponent modulo `π_p` at the ramified prime. Let `p = d`, so that `π_p = piPrimeInt d` is
`√-d`, `q_p = primeNorm d p` is `p` and `ρ_p = varpiValuation d p` is `1 / (2 p - 2)`. Let
`‖ϖ‖ = p ^ (-ρ_p)` and `T(ϖ z) = ϖ Y` with `Y ∈ 𝒪[[z]]` and `Y ≡ ∑_j z ^ q_p ^ j` modulo `π_p`, and
let `half` be the inverse of `2` in `𝒪`. Then `Ξ₁` comes from a series `Ξ ∈ 𝒪[[z]]` by the inclusion
`seriesToCp`, and there is `λ ∈ 𝒪` with `Ξ ≡ ∑_e ∑_j λ_{e j} (z ^ p ^ e z) ^ p ^ j` modulo `π_p`,
where `λ_{0 0} = λ / 2`, `λ_{0 j} = λ` for `j ≥ 1`, and `λ_{e j} = 2 λ` for `e ≥ 1`. -/
lemma CMLattice.ramifiedExponentTsum_spec {ϖ : ℂ_[p]} {Y : (PadicComplexInt p)⟦X⟧}
    (hd : p = d) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hTY : rescale ϖ C.formalParam = ϖ • seriesToCp Y)
    (hY : ∀ n : ℕ, piPrimeInt d ∣ coeff n Y - if ∃ j : ℕ, n = primeNorm d p ^ j then 1 else 0)
    {half : PadicComplexInt p} (h_half : 2 * half = 1) :
    let Ξ := C.integralExponentOfRamified hd hϖ hTY (ramifiedFormalSeries_coeff_two hd hY) h_half
    let l := C.exponentCongruenceCoeff (by simp [chiK_eq_zero_of_ramified hd]) hϖ
    seriesToCp Ξ = C.exponentSeries ϖ ∧
      PowerSeries.C (piPrimeInt d) ∣ Ξ - ∑' x : ↥(Set.univ : Set ℕ) × ℕ,
        (if (x.1 : ℕ) = 0 then if x.2 = 0 then l * half else l else 2 * l) •
          (X ^ p ^ (x.1 : ℕ) * X) ^ p ^ x.2 := by
  have hp_ne_two : p ≠ 2 := ne_two_of_chiK_ne_one (d := d) (by simp [chiK_eq_zero_of_ramified hd])
  have hY_sq_congr := ramifiedFormalSeries_sq_congruent hd hY
  obtain ⟨hΞ, hΞ_congr⟩ :=
    C.integralExponentOfRamified_spec hd hϖ hTY (ramifiedFormalSeries_coeff_two hd hY) h_half
  let l := C.exponentCongruenceCoeff (by simp [chiK_eq_zero_of_ramified hd]) hϖ
  refine ⟨hΞ, ?_⟩
  rw [(hasSum_primePowerSeries_univ_sq_sub hp_ne_two h_half l).tsum_eq]
  exact dvd_sub_smul_of_dvd_sub hΞ_congr (by rwa [sub_sub_sub_cancel_right])

/-- The element `2⁻¹` of the valuation ring at an odd prime.
It satisfies `2 * integralHalfOfOddPrime hp = 1`. -/
noncomputable def integralHalfOfOddPrime (hp : p ≠ 2) : PadicComplexInt p :=
  ⟨(2 : ℂ_[p])⁻¹, by
    have h_coprime : p.Coprime 2 := (Nat.coprime_primes Fact.out Nat.prime_two).2 hp
    have h_norm : ‖(2 : ℂ_[p])‖ = 1 := by exact_mod_cast h_coprime.norm_natCast_eq_one ℂ_[p]
    simp [norm_inv, h_norm]⟩

omit [PadicPlace p] in
/-- Multiplying the inverse by two recovers one. -/
lemma two_mul_integralHalfOfOddPrime (hp : p ≠ 2) : 2 * integralHalfOfOddPrime hp = 1 := by
  apply Subtype.ext
  change 2 * (2 : ℂ_[p])⁻¹ = 1
  exact mul_inv_cancel₀ (by norm_num)

/-- The integral lift of the exponent series at the scale root `ϖ`, using
`integralExponentOfRamified` for `p = d` and `integralExponentOfInert` otherwise. -/
noncomputable def CMLattice.integralExponentAtRoot {ϖ : ℂ_[p]} (hp : chiK d p ≠ 1)
    (h_root : ϖ ^ (primeNorm d p - 1) = (piPrimeInt d * -C.piPrimeLeadingUnit⁻¹ : PadicComplexInt p)) :
    (PadicComplexInt p)⟦X⟧ :=
  let h := C.scaledFormalSeries_spec h_root
  if hd : p = d then
    C.integralExponentOfRamified hd h.1 h.2.1 (ramifiedFormalSeries_coeff_two hd h.2.2.2)
      (two_mul_integralHalfOfOddPrime (ne_two_of_chiK_ne_one hp))
  else
    C.integralExponentOfInert ((ramified_or_inert hp).resolve_left (fun h_eq ↦ hd h_eq.1)).2.1 h.1 h.2.1

/-- At an inert prime each coupling coefficient is `λ = exponentCongruenceCoeff hp hϖ`.
At a ramified prime it is `λ / 2` for `(e, j) = (0, 0)`, `λ` for `e = 0 < j`,
and `2 * λ` for `e > 0`. -/
noncomputable def CMLattice.exponentCouplingCoefficient {ϖ : ℂ_[p]} (hp : chiK d p ≠ 1)
    (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p)) (e j : ℕ) : PadicComplexInt p :=
  let l := C.exponentCongruenceCoeff hp hϖ
  if p = d then
    if e = 0 then if j = 0 then l * integralHalfOfOddPrime (ne_two_of_chiK_ne_one hp) else l
    else 2 * l
  else l

/-- At the scale root `ϖ`, the rescaled theta series is `W * exp(c_ϖ Ξ)`, with `W` and `Ξ`
integral and `c_ϖ = ϖ ^ (p + 1) / p`. Modulo `π_p`, `Ξ` is the sum of the coupling terms
`(X ^ p ^ e * X) ^ p ^ j`. For inert `p`, the coefficients of the terms with odd `e` and `j = 0`
are units. -/
theorem CMLattice.exponentAtRoot_spec {ϖ : ℂ_[p]} (hp : chiK d p ≠ 1)
    (h_root : ϖ ^ (primeNorm d p - 1) = (piPrimeInt d * -C.piPrimeLeadingUnit⁻¹ : PadicComplexInt p)) :
    let hϖ := (C.scaledFormalSeries_spec h_root).1
    let Ξ := C.integralExponentAtRoot hp h_root
    let W := C.integralThetaFactor hϖ.le
    let l := C.exponentCouplingCoefficient hp hϖ
    ‖ϖ‖ = p ^ (-varpiValuation d p) ∧
      constantCoeff Ξ = 0 ∧
      rescale ϖ (taylorVia ιₚ C.θ) = seriesToCp W * expSubst ((ϖ ^ (p + 1) / p) • seriesToCp Ξ) ∧
      PowerSeries.C (piPrimeInt d) ∣ Ξ - ∑' x : partnerExponents d p × ℕ,
        l x.1 x.2 • (X ^ p ^ (x.1 : ℕ) * X) ^ p ^ x.2 ∧
      (chiK d p = -1 → ∀ e : ℕ, Odd e → IsUnit (l e 0)) := by
  obtain ⟨hϖ, hTY, -, hY⟩ := C.scaledFormalSeries_spec h_root
  have hW := C.integralThetaFactor_spec (ne_zero_of_norm_eq_rpow hϖ) hϖ.le
  have h_zero {Ξ : (PadicComplexInt p)⟦X⟧} (hΞ : seriesToCp Ξ = C.exponentSeries ϖ) :
      constantCoeff Ξ = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← ZeroMemClass.coe_eq_zero, ← coeff_seriesToCp, hΞ,
      C.coeff_exponentSeries_eq_zero_of_lt hp (leastCongruentDegree_pos d p)]
  by_cases hd : p = d
  · have h_all : partnerExponents d p = Set.univ := by simp [partnerExponents, hd]
    have h_not_inert : chiK d p ≠ -1 := by simp [chiK_eq_zero_of_ramified hd]
    let h_half := two_mul_integralHalfOfOddPrime (ne_two_of_chiK_ne_one hp)
    obtain ⟨hΞ, h_dvd⟩ := C.ramifiedExponentTsum_spec hd hϖ hTY hY h_half
    have h_series : seriesToCp (C.integralExponentAtRoot hp h_root) = C.exponentSeries ϖ := by
      simpa only [integralExponentAtRoot, dite_eq_left hd] using hΞ
    refine ⟨hϖ, h_zero h_series, ?_, ?_, fun h_inert ↦ absurd h_inert h_not_inert⟩
    · rw [h_series]
      exact hW
    · rw [h_all]
      simpa only [integralExponentAtRoot, dite_eq_left hd, exponentCouplingCoefficient,
        ite_eq_left hd] using h_dvd
  · have h_inert := ((ramified_or_inert hp).resolve_left (fun h_eq ↦ hd h_eq.1)).2.1
    obtain ⟨hΞ, h_dvd, h_unit⟩ := C.inertExponentTsum_spec h_inert hϖ hTY hY
    have h_series : seriesToCp (C.integralExponentAtRoot hp h_root) = C.exponentSeries ϖ := by
      simpa only [integralExponentAtRoot, dite_eq_right hd] using hΞ
    refine ⟨hϖ, h_zero h_series, ?_, ?_, ?_⟩
    · rw [h_series]
      exact hW
    · rw [partnerExponents_of_inert h_inert]
      simpa only [integralExponentAtRoot, dite_eq_right hd, exponentCouplingCoefficient,
        ite_eq_right hd] using h_dvd
    · intro _ e _
      simpa only [exponentCouplingCoefficient, ite_eq_right hd] using h_unit

end ThetaFunction
