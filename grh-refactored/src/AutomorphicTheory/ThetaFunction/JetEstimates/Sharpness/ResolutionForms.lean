module

public import Foundations.LinearAlgebra.NumberTheory.General.PadicComplexInt
public import AutomorphicTheory.ThetaFunction.ThetaProducts.Resolution
public import AutomorphicTheory.ThetaFunction.LeastValuation
public import AutomorphicTheory.ThetaFunction.Bridge.Scale -- shake: keep
public import AutomorphicTheory.ThetaFunction.SpaceTheta.ResolutionProducts

/-!
# Valuations along a tight frame at non-split primes

A prime that does not split in `K` does not divide `q₁ M`, as required by the level condition.
Dividing a tight frame with frame bound `M` by an integer of `K` of norm `M` gives a resolution
of the identity. At an inert prime the theta product along the frame has a normal form with unit
leading coefficients, giving a least valuation at most zero along six copies in every degree.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace CyclotomicTower.Parameters
end CyclotomicTower.Parameters

@[expose] public section


section SharpnessFrame

open MvPowerSeries Finset Nat ComplexConjugate NumberField

namespace ThetaFunction
variable {p : ℕ} [Fact p.Prime]

variable [PadicPlace p] {J : Type} [Fintype J]

open CyclotomicTower.Parameters in
/-- For a family `w` in the field `E = P.E s`, the linear forms `μ_i z = ∑ μ_(i τ) z_τ` with the
coefficients `μ_(i τ) = periodFactor * conj (τ (w i))` at the places `τ`, read in `ℂ_p` by the
homomorphism `ιₚ : ℂ → ℂ_p`. The complex number `periodFactor = P.periodFactor s` normalises the
Taylor series of theta functions. If `w` has frame bound `M` and `piBar` has norm `M`, these
forms are `𝔰 u_i† z = 𝔰 ∑ τ, conj (τ (u i)) * z_τ` for the resolution `u i = w i / piBar`,
where `𝔰 = periodFactor * conj piBar`. -/
noncomputable def _root_.CyclotomicTower.Parameters.resolutionForms (P : Parameters) (s : ℕ) (w : J → P.E s) (i : J)
    (x : P.Φ s × Unit) : ℂ_[p] :=
  ιₚ (Parameters.resolutionFormCoeff (P.periodFactor s) w (i, ()) x)

open Parameters

/-- The level condition requires `piBar * star piBar = M ≠ 0` and no nonsplit prime dividing
`P.q₁ s * M`. -/
def IsSharpnessLevel (P : Parameters) (s M : ℕ) (piBar : 𝓞 P.K) : Prop :=
  piBar * star piBar = M ∧ M ≠ 0 ∧
  ∀ (p : ℕ) [Fact p.Prime], chiK P.d p ≠ 1 → ¬p ∣ P.q₁ s * M

variable {P : Parameters} {s M : ℕ} {piBar : 𝓞 P.K}

/-- The normalized vectors of the resolution, obtained by dividing by the integer `piBar`. -/
noncomputable def divPiMBarVectors (piBar : 𝓞 P.K) (w : J → P.E s) (i : J) (_ : Unit) : P.E s :=
  w i / algebraMap P.K (P.E s) piBar

/-- The Taylor scale `periodFactor * conj piBar` read in the chosen p-adic embedding. -/
noncomputable def taylorScaleAt (s : ℕ) (piBar : 𝓞 P.K) : ℂ_[p] :=
  ιₚ (P.periodFactor s * conj (piBar : ℂ))

omit [Fintype J] in
lemma phi_divPiMBarVectors {w : J → P.E s} (τ : P.Φ s) (i : J) :
    NumberFields.Φ τ (divPiMBarVectors piBar w i ()) = NumberFields.Φ τ (w i) / piBar := by
  rw [divPiMBarVectors, map_div₀, P.phi_algebraMap]

namespace IsSharpnessLevel

/-- A generator whose norm is the product of two completely split level primes satisfies the
sharpness level condition. -/
lemma of_split_levelPrimes {P : Parameters} {s : ℕ} {piBar : 𝓞 P.K}
    (levelPrime : Fin 2 → ℕ) (h_prime : ∀ i, (levelPrime i).Prime)
    (h_mod : ∀ i, levelPrime i ≡ 1 [MOD P.q₁ s * P.d])
    (h_norm : piBar * star piBar = levelPrime 0 * levelPrime 1) :
    IsSharpnessLevel P s (levelPrime 0 * levelPrime 1) piBar := by
  refine ⟨by simpa only [Nat.cast_mul] using h_norm,
    mul_ne_zero (h_prime 0).ne_zero (h_prime 1).ne_zero, ?_⟩
  intro p _ h_nonsplit
  have hp : p.Prime := Fact.out
  have h_level (i : Fin 2) : ¬p ∣ levelPrime i := fun h_dvd ↦ by
    obtain rfl : p = levelPrime i := (prime_dvd_prime_iff_eq hp (h_prime i)).1 h_dvd
    exact h_nonsplit (Parameters.chiK_eq_one_of_modEq_one (h_mod i))
  exact hp.not_dvd_mul (fun h_dvd ↦ h_nonsplit (P.chiK_eq_one_of_dvd hp h_dvd))
    (hp.not_dvd_mul (h_level 0) (h_level 1))

variable (hlevel : IsSharpnessLevel P s M piBar)

include hlevel in
lemma mul_conj : piBar * conj (piBar : ℂ) = M := by
  simpa using congrArg (fun z : 𝓞 P.K ↦ (z : ℂ)) hlevel.1

include hlevel in
lemma coe_ne_zero : (piBar : ℂ) ≠ 0 :=
  left_ne_zero_of_mul (hlevel.mul_conj.trans_ne (cast_ne_zero.2 hlevel.2.1))

include hlevel in
/-- A tight frame divided by the integer of norm `M` resolves the identity. -/
lemma isResolution_divPiMBarVectors {w : J → P.E s} {c : J → ℕ}
    (hw : IsTightFrame w c M) : IsResolution (divPiMBarVectors piBar w) c := by
  rintro ⟨σ, ⟨⟩⟩ ⟨τ, ⟨⟩⟩
  have h_gram : ∑ i : J, c i * (NumberFields.Φ σ (w i) * conj (NumberFields.Φ τ (w i))) =
      if σ = τ then (M : ℂ) else 0 := hw.sum_mul_conj σ τ
  calc ∑ i : J, c i * (NumberFields.Φ σ (divPiMBarVectors piBar w i ()) * dagger (divPiMBarVectors piBar w i)
         (τ, ()))
      = (∑ i : J, c i * (NumberFields.Φ σ (w i) * conj (NumberFields.Φ τ (w i)))) / M := by
        simp only [sum_div, dagger, phi_divPiMBarVectors, map_div₀, _root_.div_mul_div_comm,
          hlevel.mul_conj, mul_div_assoc]
    _ = if (σ, ()) = (τ, ()) then 1 else 0 := by simp [h_gram, ite_div, hlevel.2.1]

omit [Fintype J] in
include hlevel in
/-- The frame forms are the Taylor scale times the forms of the normalized resolution. -/
lemma resolutionForms_eq_smul {w : J → P.E s} :
    P.resolutionForms s w = (taylorScaleAt s piBar : ℂ_[p]) • daggerForms
      (divPiMBarVectors piBar w) := by
  ext i ⟨τ, ⟨⟩⟩
  simp only [Parameters.resolutionForms, Parameters.resolutionFormCoeff, ite_true,
    taylorScaleAt, daggerForms, dagger, Pi.smul_apply, smul_eq_mul,
    phi_divPiMBarVectors, ← map_mul ιₚ, map_div₀ (starRingEnd ℂ)]
  rw [mul_assoc, mul_div_cancel₀ _ ((map_ne_zero _).2 hlevel.coe_ne_zero)]

omit [PadicPlace p] in
include hlevel in
/-- The normalized vectors are integral above each nonsplit prime. -/
lemma isIntegralAbove_divPiMBarVectors {w : J → P.E s} {c : J → ℕ}
    (hw : IsTightFrame w c M) (h_nonsplit : chiK P.d p ≠ 1) (i : J) (x : Unit) :
    IsIntegralAbove p (divPiMBarVectors piBar w i x) := by
  cases x
  -- `q₁ M u = (q₁ w) π_M`, and `q₁ w` is an integer because `q₁ 𝔞₀ ⊆ 𝓞 E`
  refine isIntegralAbove_of_isIntegral_mul (hlevel.2.2 p h_nonsplit) ?_
  have h_int : IsIntegral ℤ ((P.q₁ s) * w i) := by
    refine algebraMap_mem_Ô.1 ?_
    have h_mem_Ô : ((P.q₁ s) : 𝔸f (P.E s)) * P.α s * finiteImage w i ∈ Ô (P.E s) :=
      mul_mem P.q₁_mul_alpha_mem (hw.finiteImage_mem i)
    -- `finiteImage w i = α⁻¹ w_i`, so the idele `α` of `𝔞₀` cancels
    simpa [mul_assoc, finiteImage, WeilData.α] using h_mem_Ô
  have h_eq : ((P.q₁ s) * M : ℕ) * divPiMBarVectors piBar w i () =
      (P.q₁ s) * w i * algebraMap P.K (P.E s) (star piBar : 𝓞 P.K) := by
    apply (NumberFields.Φ (1 : P.Φ s)).injective
    simp only [map_mul, map_natCast, cast_mul (P.q₁ s), phi_divPiMBarVectors, P.phi_algebraMap,
      coe_star_ringOfIntegers, QuadField.coe_star_eq_conj, ← hlevel.mul_conj]
    field [hlevel.coe_ne_zero]
  rw [h_eq]
  exact h_int.mul (RingOfIntegers.isIntegral_coe (star piBar)).algebraMap

omit [Fintype J] in
include hlevel in
/-- The Taylor scale has unit norm when the prime does not divide `q₁ M`. -/
lemma norm_taylorScale_eq_one_of_not_dvd (h_not_dvd : ¬p ∣ (P.q₁ s) * M) :
    ‖(taylorScaleAt s piBar : ℂ_[p])‖ = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨hN₁, hM⟩ : ¬p ∣ (P.q₁ s) ∧ ¬p ∣ M := not_or.1 (mt hp.dvd_mul.2 h_not_dvd)
  -- `π_M` and `piBar_M` are integers whose product `M` is a unit
  have h_prod : ‖ιₚ (piBar : ℂ)‖ * ‖ιₚ (conj (piBar : ℂ))‖ = 1 := by
    rw [← norm_mul, ← map_mul, hlevel.mul_conj, map_natCast]
    exact (hp.coprime_iff_not_dvd.2 hM).norm_natCast_eq_one _
  have h_le : ‖ιₚ (piBar : ℂ)‖ ≤ 1 := norm_ringOfIntegers_le (ιₚ.comp P.K.subtype) piBar
  have h_conj : ‖ιₚ (conj (piBar : ℂ))‖ = 1 :=
    (norm_ringOfIntegers_le (ιₚ.comp ((starRingEnd ℂ).comp P.K.subtype)) piBar).antisymm
      (h_prod.ge.trans (mul_le_of_le_one_left (norm_nonneg _) h_le))
  rw [taylorScaleAt, map_mul, norm_mul, P.norm_iota_periodFactor_eq_one _ hN₁, h_conj, one_mul]

omit [Fintype J] in
include hlevel in
/-- The Taylor scale has unit norm at every nonsplit prime. -/
lemma norm_taylorScale (h_nonsplit : chiK P.d p ≠ 1) :
    ‖(taylorScaleAt s piBar : ℂ_[p])‖ = 1 :=
  hlevel.norm_taylorScale_eq_one_of_not_dvd (hlevel.2.2 p h_nonsplit)

include hlevel in
/-- At an inert prime the linear forms of the resolution span integrally, giving valuation at most zero in six copies. -/
lemma leastValLE_six_zero_of_inert {w : J → P.E s} {c : J → ℕ}
    (hw : IsTightFrame w c M) (h_inert : chiK P.d p = -1) (ν : P.Φ s × Unit →₀ ℕ) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms s w) c 6 ν 0 := by
  have h_nonsplit : chiK P.d p ≠ 1 := by norm_num [h_inert]
  -- `∑ c_i τ(u_i) 𝔰 u_i† z = 𝔰 z_τ`, with integral coefficients `c_i τ(u_i)`
  let a (x : P.Φ s × Unit) (i : J) : PadicComplexInt p :=
    c i * ⟨ιₚ (NumberFields.Φ x.1 (divPiMBarVectors piBar w i x.2)),
      PadicComplexInt.mem_iff_norm_le_one.mpr
        ((hlevel.isIntegralAbove_divPiMBarVectors hw h_nonsplit i x.2).norm_le_one
          (ιₚ.comp (NumberFields.Φ x.1)))⟩
  refine P.cmCurve.leastValLE_zero_of_span c (hlevel.norm_taylorScale h_nonsplit) (a := a)
    (fun x y ↦ ?_) ν
  calc ∑ i, (a x i : ℂ_[p]) * P.resolutionForms s w i y
      = taylorScaleAt s piBar * ιₚ (∑ i, c i *
          (NumberFields.Φ x.1 (divPiMBarVectors piBar w i x.2) * dagger (divPiMBarVectors piBar w i) y)) := by
        simp [a, hlevel.resolutionForms_eq_smul, daggerForms, mul_sum, mul_assoc, mul_left_comm]
    _ = if x = y then taylorScaleAt s piBar else 0 := by
        simp [hlevel.isResolution_divPiMBarVectors hw x y, apply_ite ιₚ]

/-- At an inert prime the theta product of the frame has the coupling normal form, with unit coefficients at each odd exponent. -/
lemma hasNormalForm_resolutionForms_atRoot {w : J → P.E s} {c : J → ℕ}
    (hw : IsTightFrame w c M) (h_inert : chiK P.d p = -1) {ϖ : ℂ_[p]}
    (h_root : ϖ ^ (primeNorm P.d p - 1) = (piPrimeInt P.d * -P.cmCurve.piPrimeLeadingUnit⁻¹ : PadicComplexInt p)) :
    let hp : chiK P.d p ≠ 1 := by norm_num [h_inert]
    let hϖ := (P.cmCurve.scaledFormalSeries_spec h_root).1
    let scale : PadicComplexInt p := ⟨taylorScaleAt s piBar, PadicComplexInt.mem_iff_norm_le_one.mpr ((hlevel.norm_taylorScale hp).le)⟩
    let lam (e j : ℕ) := scale ^ ((p ^ e + 1) * p ^ j) * P.cmCurve.exponentCouplingCoefficient hp hϖ e j
    ‖ϖ‖ = p ^ (-varpiValuation P.d p) ∧
      (∀ e : ℕ, Odd e → IsUnit (lam e 0)) ∧
      HasNormalForm (partnerExponents P.d p) (P.partner s p) ϖ lam
        (P.cmCurve.thetaProd (P.resolutionForms s w) c) := by
  have h_nonsplit : chiK P.d p ≠ 1 := by norm_num [h_inert]
  obtain ⟨hϖ, h_lam_unit, h_form⟩ := P.hasNormalForm_atRoot s h_nonsplit h_root
  let lam := P.cmCurve.exponentCouplingCoefficient h_nonsplit hϖ
  have hΘ : HasNormalForm (partnerExponents P.d p) (P.partner s p) ϖ lam
      (P.cmCurve.thetaProd (daggerForms (divPiMBarVectors piBar w)) c) := by
    simpa only [mul_one] using h_form (divPiMBarVectors piBar w) c
      (hlevel.isResolution_divPiMBarVectors hw)
      (hlevel.isIntegralAbove_divPiMBarVectors hw h_nonsplit) 1 (one_mem _)
  -- the scale `𝔰` is a unit, so it keeps the `λ_(e 0)` units
  let 𝔰 : PadicComplexInt p := ⟨taylorScaleAt s piBar, PadicComplexInt.mem_iff_norm_le_one.mpr ((hlevel.norm_taylorScale h_nonsplit).le)⟩
  have h𝔰 : IsUnit 𝔰 := isUnit_integer_iff_norm_eq_one.2 (hlevel.norm_taylorScale h_nonsplit)
  refine ⟨hϖ, fun e he ↦ (h𝔰.pow _).mul (h_lam_unit h_inert e he), ?_⟩
  rw [hlevel.resolutionForms_eq_smul, CMLattice.thetaProd_smul]
  exact hΘ.rescale 𝔰

end IsSharpnessLevel

/-- Each coefficient of the forms of a tight frame has p-adic norm at most one. -/
lemma norm_resolutionForms_le_one_of_tightFrame {w : J → P.E s} {c : J → ℕ}
    (hw : IsTightFrame w c M) (i : J) (x : P.Φ s × Unit) :
    ‖(P.resolutionForms s w i x : ℂ_[p])‖ ≤ 1 :=
  Parameters.norm_periodFactor_mul_conj_le_one (hw.finiteImage_mem i) x.1


end ThetaFunction

end SharpnessFrame
