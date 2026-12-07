module

public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.Reproduction
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms
public import AutomorphicTheory.Weil.DualPair.KernelLaws
public import Foundations.PowerSeries.General.Algebra.PolynomialOperators

/-!
# Conjugating class sums and invariant Fock coefficients

## Relation to the literature

Source: new. Conjugation of class sums on standard definite spaces and invariant Fock coefficients,
shown for this proof.
-/

open Analysis AutomorphicForm ClassField DiscreteSeries FormalSeries MatrixAlgebra NumberFields ThetaLift UnitaryGroups Weil

@[expose] public section

open Weil

open ThetaLift

open Exchange

open Exchange Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange


noncomputable section

namespace Exchange
open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

section Conjugation

open Matrix MeasureTheory WeilData Rows Space Pi
open NumberField (InfinitePlace)

variable (E : Type) [Field E] [CMType E] [WeilData E]

/-- Conjugation phase of the pair of standard spaces. -/
noncomputable def stdClassSumNegPhase (m : ℕ) : ℂ :=
  thetaNegSourcePhase (stdSpace E (Fin m)) (stdSpace E (Fin m))

/-- Let `E` be a CM field, `m > 0`, `I_m` the standard definite space of rank `m` and
`I_m⁻ = (stdSpace E (Fin m)).neg` the same space with its form negated. There is a number `n` of
norm 1 such that the following holds for every modulus `𝔪`, character `c` of `U(1)(𝔸)`, character
`χ` of the residue ring of `𝔪` and number `γ`. If `γ` times the class sum on `I_m`, at the integral
level `stdLevel`, of the theta kernel of `(I_m, I_m)` with characters `c⁻¹, c⁻¹` and function
`χ⁻¹ ∘ det` is the constant 1, then so is the conjugate of `γ` times `n / χ(η) ^ m` times the class
sum of the kernel of `(I_m⁻, I_m)` with characters `c υ ^ m, c υ ^ m` and function `χ ∘ det`. Here
`υ = upsilonU1` is the splitting character of `WeilData E` on the norm-one ideles, and
`η = 𝔪.normNegOne` is the unit mod 𝔪 that is the reduction of a chosen element of norm -1. -/
lemma stdClassSumNegPhase_spec {m : ℕ} :
    let n := stdClassSumNegPhase E m
    ‖n‖ = 1 ∧ ∀ (𝔪 : Modulus E) (c : AutChar E) (χ : MulChar 𝔪.ResidueRing ℂ) (γ : ℂ),
      (∀ g : G E (1 : Fin m → ℤˣ), γ * stdClassSum (stdLevel E (Fin m))
        (modKernelStdSpace (stdSpace E (Fin m)) c⁻¹ c⁻¹ 𝔪
          (fun z : Matrix (Fin m) (Fin m) 𝔪.ResidueRing ↦ χ⁻¹ z.det) 1 g) = 1) →
      ∀ y : G E (-1 : Fin m → ℤˣ), star γ * stdClassSum (stdLevel E (Fin m))
        (fun h : Gf E (Fin m) ↦ n * (χ 𝔪.normNegOne ^ m)⁻¹ *
          modKernelStdSpace (stdSpace E (Fin m)).neg (c * upsilonU1 ^ m) (c * upsilonU1 ^ m) 𝔪
            (fun z : Matrix (Fin m) (Fin m) 𝔪.ResidueRing ↦ χ z.det) 1 y h) = 1 := by
  intro n
  obtain ⟨hn, h_conj⟩ := conj_modKernel_eq_mul_modKernel_neg (stdSpace E (Fin m))
    (stdSpace E (Fin m))
  refine ⟨hn, fun 𝔪 c χ γ h_sum y ↦ ?_⟩
  -- Conjugation scales `χ ∘ det` by `(χ η ^ m)⁻¹`, and kernels are linear in the function.
  have h_star : star γ * stdClassSum (stdLevel E (Fin m)) (fun h ↦
      n * modKernelStdSpace (stdSpace E (Fin m)).neg (c * upsilonU1 ^ m) (c * upsilonU1 ^ m) 𝔪
        (fun z ↦ (χ 𝔪.normNegOne ^ m)⁻¹ * χ z.det) 1 y h) = 1 := by
    simpa [n, stdClassSumNegPhase, map_classSum, h_conj, Units.smul_def, ← χ.star_apply'] using
      star_inj.2 (h_sum (G.neg.symm y))
  simpa [← smul_eq_mul, ← smul_def, ← modKernelBilin_apply, ← smul_assoc] using h_star

variable {E} in
/-- Combine the two exchange coefficients for the carrier class sum, with the conjugation phase
of the standard spaces and the correction at the residue of norm `-1`. -/
def carrierClassSumFactor (m : ℕ) {𝔪 : Modulus E} (χ : MulChar 𝔪.ResidueRing ℂ)
    (γ₁ γ₂ : ℂ) : ℂ :=
  γ₂ * star γ₁ * stdClassSumNegPhase E m / χ 𝔪.normNegOne ^ m

variable {E} in
/-- The phase and the residue character have norm one, so the squared norms of the two exchange
coefficients multiply. -/
lemma norm_carrierClassSumFactor_sq (m : ℕ) {𝔪 : Modulus E}
    (χ : MulChar 𝔪.ResidueRing ℂ) (γ₁ γ₂ : ℂ) :
    ‖carrierClassSumFactor m χ γ₁ γ₂‖ ^ 2 = ‖γ₂‖ ^ 2 * ‖γ₁‖ ^ 2 := by
  have h_phase : ‖stdClassSumNegPhase E m‖ = 1 := (stdClassSumNegPhase_spec E (m := m)).1
  have h_eta : ‖χ 𝔪.normNegOne‖ = 1 :=
    (χ.isOfFinOrder 𝔪.normNegOne.isUnit.isOfFinOrder).norm_eq_one
  simp [carrierClassSumFactor, h_phase, h_eta, mul_pow]

end Conjugation

section FockCoefficient

open Rows Matrix Function MeasureTheory SiegelWeil Finset Sum Heisenberg.IsVacuum Space
open NumberField (InfinitePlace RingOfIntegers)

variable {E : Type} [Field.{0} E] [CMType E] [WeilData E]

omit [WeilData E] in
/-- Let `E` be a CM field and `m > 0`. In the Fock space `PairFock` of the pair
`(U(0, m), U(2m, m))`, let `v` be the vector of the polynomial `∏_τ det (y⁻_τ) ^ (2m)`, where `τ`
runs over the infinite places and `y⁻_τ` is the `m × m` block of variables in the negative rows of
`U(2m, m)`. Then `⟨v, Ω(u, 1) v⟩ = ⟨v, v⟩` for every `u` in `GInf E (-1)`, the product over `τ` of
copies of the compact group `U(0, m)`.
Here `Ω = realPairWeil 0 0` is the real Weil representation of the pair with both weights `0`, and
`⟨·, ·⟩ = Fock.fockInner` is the sesquilinear form of the Fock space. -/
lemma fockInner_realPairWeil_variableMinor_pow_eq_self {m : ℕ}
    (u : GInf E (-1 : Fin m → ℤˣ)) :
    let v : PairFock E (-1 : Fin m → ℤˣ) (1 ⊕ᵥ -1 : Fin (2 * m) ⊕ Fin m → ℤˣ) :=
      Fock.polyVector (realSigns E (homSigns (-1) (1 ⊕ᵥ -1)))
        (∏ τ : InfinitePlace E, variableMinor τ inr id ^ (2 * m))
    Fock.fockInner v (realPairWeil 0 0 (u, 1) v) = Fock.fockInner v v := by
  intro v
  let negMinorPoly : MvPolynomial (InfinitePlace E × (Fin (2 * m) ⊕ Fin m) × Fin m) ℂ :=
    ∏ τ, variableMinor τ inr id ^ (2 * m)
  -- every variable of a minor in the rows `inr` has sign 1
  have h_supp : negMinorPoly ∈
      MvPolynomial.supported ℂ {p | realSigns E (homSigns (-1) (1 ⊕ᵥ -1)) p = 1} := by
    refine prod_mem fun τ _ ↦ pow_mem ?_ (2 * m)
    rw [variableMinor, det_apply']
    refine sum_mem fun σ _ ↦ mul_mem (intCast_mem _ _) (prod_mem fun k _ ↦ ?_)
    simp [pairSign]
  -- each `g` scales `negMinorPoly` by the `2m`-th powers of its determinants
  have h_scale (g : GInf E (-1 : Fin m → ℤˣ)) :
      linSubst (Fock.complexLinearPart (pairHomInf (s' := 1 ⊕ᵥ -1) (g⁻¹, 1))) negMinorPoly =
        (∏ τ, principalMinor (g τ) (fun k ↦ (-1 : Fin m → ℤˣ) k = -1) ^ (2 * m)) •
          negMinorPoly := by
    simp [negMinorPoly, linSubst_variableMinor (κ := -1) (elim_inr _ _) injective_id, smul_pow,
      prod_smul]
  let μ : ℂ := holMinorsPi (-1) (fun _ _ ↦ 3 * m) u
  have h_coeff : polyMatrixCoeff (-1) (1 ⊕ᵥ -1) 0 0 negMinorPoly u 1 =
      polyMatrixCoeff (-1) (1 ⊕ᵥ -1) 0 0 negMinorPoly 1 1 * μ * starRingEnd ℂ μ := by
    have h_three : (2 * m + m : ℤ) = 3 * m := by ring
    simpa [h_three] using polyMatrixCoeff_eq_holMinorsPi_mul_conj (-1) (1 ⊕ᵥ -1) negMinorPoly h_supp
      (ν := 0) (c := fun _ ↦ 2 * m) 0 0 (by simpa using h_scale) u
  -- `μ` is a product of powers of determinants of unitary matrices
  have h_unit : μ * starRingEnd ℂ μ = 1 := by
    simp [μ, holMinorsPi, holMinors, ← prod_mul_distrib, ← mul_zpow, Complex.mul_conj',
      GeneralLinearGroup.det_ne_zero]
  simpa [v, negMinorPoly, polyMatrixCoeff, mul_assoc, h_unit, Prod.mk_one_one] using h_coeff

end FockCoefficient

end Exchange

end
