module

public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.RationalPoints
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.RationalCoordinates
public import AutomorphicTheory.Weil.Construction.FiniteCocycle
public import AutomorphicTheory.Weil.Fock.Basic
public import NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings
public import AutomorphicTheory.Weil.Construction.AdelicWeilAction

/-!
# Existence and uniqueness of theta functionals

Fourier analysis on the quotient of the adelic vector space by its rational lattice gives the
rationally invariant theta functional and its uniqueness.

## Relation to the literature

Source: undetermined.
-/

open Analysis ClassField CyclotomicTower Existence MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section


noncomputable section

/-!
## Existence and uniqueness of theta functionals

The tool is Fourier analysis on the compact quotient of `𝔸^n` by `Λ = V.ratVectors`, whose
characters are `x ↦ β x (V.vecAtPoint γ) ^ 2`, `γ ∈ E^n` (`UnitaryGroups.Space.isDualFamily_beta_sq`).
-/

namespace Weil
end Weil
namespace UnitaryGroups.Space
open Weil

open Matrix WeilData Function MeasureTheory ComplexConjugate ComplexOrder Heisenberg IsVacuum

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) (ℓ ℓ' θ : Model (adelicHeisenberg E s) →L[ℂ] ℂ)

omit [WeilData E] in
/-- An adelic vector `y` is a rational vector of `V` exactly when `V.x *ᵥ y` has rational
coordinates. -/
lemma mem_ratVectors_iff {y : n → 𝔸 E} : y ∈ V.ratVectors ↔ V.x *ᵥ y ∈ NumberFields.ratVectors E n :=
  exists_congr fun _ ↦ inv_smul_eq_iff (g := V.x)

instance : CompactSpace ((n → 𝔸 E) ⧸ V.ratVectors) := by
  -- Multiplication by `V.x⁻¹` carries the lattice `ratVectors E n`, which is cocompact, onto
  -- `V.ratVectors`.
  have e : ((n → 𝔸 E) ⧸ NumberFields.ratVectors E n) ≃ₜ ((n → 𝔸 E) ⧸ V.ratVectors) := by
    refine Homeomorph.Quotient.congr (.smul V.x⁻¹) ?_
    simp [QuotientAddGroup.leftRel_eq, mem_ratVectors_iff, mulVec_neg, Units.smul_def, mulVec_add]
  exact e.compactSpace

/-- The rational points of V are isotropic: the bicharacter β of `adelicHeisenberg E s` is `1` on
pairs of them. -/
lemma beta_vecAtPoint_eq_one (x y : n → E) :
    (adelicHeisenberg E s).β (V.vecAtPoint x) (V.vecAtPoint y) = 1 := by
  simp [adelicHeisenberg, stdForm_vecAtPoint, ← map_mul]

/-! ### Invariant functionals and the summation formula -/

/-- A bounded functional ℓ on `Model (adelicHeisenberg E s)` is invariant under the rational
Heisenberg operators: ℓ(ρ(γ)v) = ℓ(v) for all v and all γ in `V.ratVectors`, where ρ(γ) =
`heisenbergOp γ` is the Heisenberg operator of γ. -/
def IsRatInvariant : Prop :=
  ∀ᵉ (γ ∈ V.ratVectors) (v : Model (adelicHeisenberg E s)), ℓ (heisenbergOp γ v) = ℓ v

/-- A theta functional of V: a bounded functional θ on `Model (adelicHeisenberg E s)` such that
(1) θ is invariant under the rational Heisenberg operators (`IsRatInvariant`), and
(2) the mean of |θ(ρ(x) vac)|² over x in 𝔸^n modulo `V.ratVectors` (`quotMean`, for the Haar
probability measure of the quotient) is 1. -/
def IsThetaFunctional : Prop :=
  V.IsRatInvariant θ ∧
  quotMean V.ratVectors (fun x : n → 𝔸 E ↦
    θ (heisenbergOp x IsVacuum.vacElem) * conj (θ (heisenbergOp x IsVacuum.vacElem))) = 1

variable {V ℓ ℓ' θ}

private lemma IsThetaFunctional.isRatInvariant (h : V.IsThetaFunctional θ) : V.IsRatInvariant θ := h.1

/-- For a theta functional θ, the mean of |θ(ρ(x) vac)|² over 𝔸^n modulo the rational points
is 1. -/
private lemma IsThetaFunctional.quotMean_eq_one (h : V.IsThetaFunctional θ) :
    quotMean V.ratVectors (fun x : n → 𝔸 E ↦
      θ (heisenbergOp x IsVacuum.vacElem) * conj (θ (heisenbergOp x IsVacuum.vacElem))) = 1 :=
  h.2

/-- Self-duality of the rational points: let β(x, y) = ψ(½ȷ h(y, x)) be the bicharacter of
`adelicHeisenberg E s`, with h the hermitian form of matrix `stdForm E s`, and let
`V.vecAtPoint γ = x⁻¹γ` for the point `x` of V. Then `γ ↦ (x ↦ β x (V.vecAtPoint γ) ^ 2)` is an
injective homomorphism from `E^n` to the unitary characters of `𝔸^n` trivial on `V.ratVectors`, and
the common kernel of these characters lies in `V.ratVectors`. The square removes the factor `1 / 2`
in `β`. -/
lemma isDualFamily_beta_sq :
    IsDualFamily V.ratVectors fun (γ : n → E) (x : n → 𝔸 E) ↦
      (adelicHeisenberg E s).β x (V.vecAtPoint γ) ^ 2 := by
  -- Throughout, `β x y ^ 2 = stdAddChar (j * star y ⬝ᵥ stdForm *ᵥ x)`.
  have β_sq (x y : n → 𝔸 E) :
      (adelicHeisenberg E s).β x y ^ 2 = stdAddChar E (toAdele j * star y ⬝ᵥ stdForm E s *ᵥ x) := by
    simp [adelicHeisenberg, sq, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← add_mul, ← map_add]
  refine
    { periodic := fun γ ↦ ⟨(adelicHeisenberg E s).cont.curry_left.pow 2, ?_⟩
      add_left := fun γ δ x ↦ by simp [mul_pow, add_right]
      add_right := fun γ x y ↦ by simp [mul_pow, add_left]
      norm_eq_one := fun γ x ↦ by simp [norm_eq_one]
      mem_of_forall_eq_one := fun x hx ↦ ?_
      eq_zero_of_forall_eq_one := fun γ hγ ↦ ?_ }
  · -- Periodicity holds since `V.ratVectors` is isotropic for `β`.
    simp [Space.ratVectors, beta_vecAtPoint_eq_one, add_left]
  · -- Separation: the character of `γ = J⁻¹ *ᵥ single i (star (j⁻¹ * a))` takes the value
    -- `stdAddChar (a * (V.x *ᵥ x) i)` at `x`, so every coordinate of `V.x *ᵥ x` is rational.
    refine V.mem_ratVectors_iff.mpr (mem_ratVectors.mpr fun i ↦
      mem_ratAdeles_of_stdAddChar_eq_one fun a ↦ ?_)
    have h_arg : toAdele j * star (V.vecAtPoint (V.J⁻¹ *ᵥ Pi.single i (star (j⁻¹ * a)))) ⬝ᵥ
        stdForm E s *ᵥ x = toAdele a * (V.x *ᵥ x) i := by
      -- `-mulVec_single` keeps `V.J⁻¹ *ᵥ Pi.single i _` whole, so that `map_J_inv` applies.
      simp [vecAtPoint, comp_def, ← map_mul, ← mul_assoc (toAdele j), j_ne_zero, mul_assoc,
        map_J_inv, star_mulVec_dotProduct, RingHom.map_mulVec, -mulVec_single,
        Pi.apply_single fun _ ↦ toAdele (E := E)]
    have h_test := hx (V.J⁻¹ *ᵥ Pi.single i (star (j⁻¹ * a)))
    rw [β_sq, h_arg] at h_test
    simpa [Circle.ext_iff] using h_test
  · -- Injectivity: testing on `x = stdForm *ᵥ j⁻¹ u w` gives
    -- `stdAddChar (u * star (V.vecAtPoint γ) ⬝ᵥ w) = 1` for all `u`, so `star (V.vecAtPoint γ)` is
    -- orthogonal to all `w`.
    have h_zero : star (V.vecAtPoint γ) = 0 := by
      refine dotProduct_eq_zero _ fun w ↦ eq_zero_of_forall_stdAddChar_eq_one fun u ↦ ?_
      simpa [β_sq, Circle.ext_iff, ← map_mul, ← mul_assoc (toAdele j), j_ne_zero]
        using hγ (stdForm E s *ᵥ toAdele (j⁻¹ : E) • u • w)
    exact V.vecAtPoint_injective (by simpa using h_zero)

/-- For f', f in the model, the series of ⟨f', ρ(x⁻¹γ) f⟩ over the rational vectors γ ∈ E^n is
summable. -/
private lemma summable_modelInner (f' f : Model (adelicHeisenberg E s)) :
    Summable fun γ : n → E ↦ modelInner f' (heisenbergOp (V.vecAtPoint γ) f) := by
  -- Superpose `f` from translates of the vacuum; the coefficients of `f'` on these are values of
  -- `f'`, and their sums over translates of the rational points are bounded. `wiener_bound` does
  -- both steps: the sum is at most `M * ‖f‖` times the number of rational points in a compact set
  -- `B`, which is finite.
  have h_vac_ne : (IsVacuum.vacElem : Model (adelicHeisenberg E s)) 0 ≠ 0 := by simp [vacuumFn]
  have h_int : Integrable f' vacuumMeasure := f'.prop.left
  -- The coefficient of `f'` on a translate of the vacuum is a value of `f'`.
  have h_norm (z x : n → 𝔸 E) :
      ‖modelInner f' (heisenbergOp (z + ContinuousAddMonoidHom.id (n → 𝔸 E) x) IsVacuum.vacElem)‖ₑ =
        ‖f' (id z + x)‖ₑ := by
    rw [← conj_modelInner, modelInner_heisenbergOp_vacElem, RCLike.enorm_conj]
    simp only [ContinuousAddMonoidHom.id_toFun, id_eq]
  obtain ⟨B, hB, M, hM⟩ :=
    wiener_bound (modelInner f') h_vac_ne (ContinuousAddMonoidHom.id (n → 𝔸 E)) h_int id h_norm
  -- Wiener's bound, with the rational points `E ^ n` as index group, at `f`.
  have h_bound : ∑' γ : n → E, ‖modelInner f' (heisenbergOp (V.vecAtPoint γ) f)‖ₑ ≤
      (V.vecAtPoint ⁻¹' B).encard * M * ‖f‖ₑ :=
    hM V.vecAtPoint.toAddMonoidHom f
  have h_fin : (V.vecAtPoint ⁻¹' B).Finite :=
    isCovolOneLattice_ratVectors.finite_preimage (hB.preimage_smul V.x⁻¹)
  rw [← h_fin.cast_ncard_eq] at h_bound
  exact .of_enorm (ne_top_of_le_ne_top (by simp [ENNReal.mul_ne_top]) h_bound)

namespace IsRatInvariant

/-- For rationally invariant functionals ℓ', ℓ, the function x ↦ ℓ(ρ(x) f) · conj(ℓ'(ρ(x) f')) is
continuous and periodic under `V.ratVectors`. -/
lemma isContPeriodic (hℓ' : V.IsRatInvariant ℓ') (hℓ : V.IsRatInvariant ℓ)
    (f' f : Model (adelicHeisenberg E s)) :
    IsContPeriodic V.ratVectors fun x : n → 𝔸 E ↦
      ℓ (heisenbergOp x f) * conj (ℓ' (heisenbergOp x f')) := by
  refine ⟨by fun_prop, fun γ hγ x ↦ ?_⟩
  -- `heisenbergOp (γ + x)` is `heisenbergOp γ ∘ heisenbergOp x` up to a factor of modulus one,
  -- which cancels against its conjugate.
  have h_inv (v w : Model (adelicHeisenberg E s)) :
      ℓ (heisenbergOp γ v) * conj (ℓ' (heisenbergOp γ w)) = ℓ v * conj (ℓ' w) := by
    rw [hℓ γ hγ, hℓ' γ hγ]
  simpa [mul_mul_mul_comm, Rep.mul] using h_inv (heisenbergOp x f) (heisenbergOp x f')

/-- For rationally invariant functionals `ℓ'`, `ℓ`, the mean of `ℓ (ρ x f) * conj (ℓ' (ρ x f'))`
over `x` modulo the rational points is `c ⟨f', f⟩`, where `c` is the same mean for
`f' = f = vacElem`. -/
lemma quotMean_eq_mul_modelInner (hℓ' : V.IsRatInvariant ℓ') (hℓ : V.IsRatInvariant ℓ) {c : ℂ}
    (hc : quotMean V.ratVectors (fun x : n → 𝔸 E ↦
      ℓ (heisenbergOp x IsVacuum.vacElem) * conj (ℓ' (heisenbergOp x IsVacuum.vacElem))) = c)
    (f' f : Model (adelicHeisenberg E s)) :
    quotMean V.ratVectors (fun x : n → 𝔸 E ↦ ℓ (heisenbergOp x f) * conj (ℓ' (heisenbergOp x f'))) =
      c * modelInner f' f := by
  -- Apply the uniqueness of the invariant form (`integral_form_eq_mul_modelInner`) to the mean of
  -- the sesquilinear forms `(f', f) ↦ conj (ℓ' (heisenbergOp z f')) * ℓ (heisenbergOp z f)`.
  subst hc
  refine integral_form_eq_mul_modelInner
    (fun z : (n → 𝔸 E) ⧸ V.ratVectors ↦
      (innerSL ℂ).bilinearComp (ℓ' ∘L heisenbergOp z.out) (ℓ ∘L heisenbergOp z.out))
    (fun v w ↦ (hℓ'.isContPeriodic hℓ v w).integrable_out) (fun x v w ↦ ?_) f' f
  -- Invariance: the factors of β have modulus one and cancel, and the mean is translation
  -- invariant.
  simpa [quotMean, mul_mul_mul_comm, Rep.mul] using quotMean_translate (hℓ'.isContPeriodic hℓ v w) x

/-- The summation formula. For rationally invariant functionals `ℓ'`, `ℓ`, let `c` be the mean of
`ℓ (ρ x vacElem) * conj (ℓ' (ρ x vacElem))` over `x` modulo the rational points. Then the series of
`c ⟨f', ρ (V.vecAtPoint γ) f⟩` over `γ ∈ E^n` converges to `ℓ f * conj (ℓ' f')`. -/
lemma hasSum_modelInner (hℓ' : V.IsRatInvariant ℓ') (hℓ : V.IsRatInvariant ℓ) {c : ℂ}
    (hc : quotMean V.ratVectors (fun x : n → 𝔸 E ↦
      ℓ (heisenbergOp x IsVacuum.vacElem) * conj (ℓ' (heisenbergOp x IsVacuum.vacElem))) = c)
    (f' f : Model (adelicHeisenberg E s)) :
    HasSum (fun γ : n → E ↦ c * modelInner f' (heisenbergOp (V.vecAtPoint γ) f))
      (ℓ f * conj (ℓ' f')) := by
  -- Fourier inversion at `0` for the periodic function of `isContPeriodic`. Its Fourier
  -- coefficients come from `quotMean_eq_mul_modelInner` for the pair `f'`, `heisenbergOp γ f`:
  -- commuting `heisenbergOp γ` past `heisenbergOp x` gives the factor `β x γ ^ 2`, and `ℓ` absorbs
  -- `heisenbergOp γ`.
  have h_coeff (γ : n → E) :
      c * modelInner f' (heisenbergOp (V.vecAtPoint γ) f) = quotMean V.ratVectors fun x : n → 𝔸 E ↦
      (adelicHeisenberg E s).β x (V.vecAtPoint γ) ^ 2 *
        (ℓ (heisenbergOp x f) * conj (ℓ' (heisenbergOp x f'))) := by
    rw [← hℓ'.quotMean_eq_mul_modelInner hℓ hc]
    congr with x
    simp [← hℓ (V.vecAtPoint γ) ⟨γ, rfl⟩ (heisenbergOp x f), add_comm, field, mul_assoc, Rep.mul]
  simpa using
    isDualFamily_beta_sq.fourier_inversion (hℓ'.isContPeriodic hℓ f' f)
      ((summable_modelInner f' f).mul_left c) h_coeff 0

end IsRatInvariant

/-- For u in the model, the partial sums of the functionals `f ↦ ⟨u, ρ (V.vecAtPoint γ) f⟩` over
finite sets of γ ∈ E^n converge pointwise to the full series. -/
private lemma tendsto_sum_modelInner_heisenbergOp (V : Space E n s)
    (u : Model (adelicHeisenberg E s)) :
    Filter.Tendsto
      (fun (S : Finset (n → E)) (f : Model (adelicHeisenberg E s)) ↦
        (∑ γ ∈ S, modelInner u ∘L heisenbergOp (V.vecAtPoint γ)) f)
      Filter.atTop (nhds fun f : Model (adelicHeisenberg E s) ↦
        ∑' γ : n → E, modelInner u (heisenbergOp (V.vecAtPoint γ) f)) := by
  -- `HasSum` is, by definition, the convergence of the partial sums over finite sets.
  refine tendsto_pi_nhds.2 fun f ↦ ?_
  simpa [HasSum] using (summable_modelInner u f).hasSum

/-- For u in the model, the bounded functional `f ↦ ∑' γ, ⟨u, ρ (V.vecAtPoint γ) f⟩`, a sum over the
rational vectors γ ∈ E^n. -/
private noncomputable def ratSum (V : Space E n s) (u : Model (adelicHeisenberg E s)) :
    Model (adelicHeisenberg E s) →L[ℂ] ℂ :=
  continuousLinearMapOfTendsto
    (fun S : Finset (n → E) ↦ ∑ γ ∈ S, modelInner u ∘L heisenbergOp (V.vecAtPoint γ))
    (tendsto_sum_modelInner_heisenbergOp V u)

private lemma ratSum_apply (V : Space E n s) (u f : Model (adelicHeisenberg E s)) :
    V.ratSum u f = ∑' γ : n → E, modelInner u (heisenbergOp (V.vecAtPoint γ) f) :=
  rfl

/-- The functional `V.ratSum u` is rationally invariant: translating by a rational vector
reindexes the series, and the factors of β are `1` on rational vectors. -/
private lemma isRatInvariant_ratSum (V : Space E n s) (u : Model (adelicHeisenberg E s)) :
    V.IsRatInvariant (V.ratSum u) := by
  rintro _ ⟨γ, rfl⟩ f
  simpa [ratSum_apply, beta_vecAtPoint_eq_one, Rep.mul] using
    (Equiv.addRight γ).tsum_eq fun δ ↦ modelInner u (heisenbergOp (V.vecAtPoint δ) f)

/-- Every space V has a theta functional: a bounded functional θ on `Model (adelicHeisenberg E s)`,
invariant under the rational Heisenberg operators, with |θ(ρ(x)vac)|² of mean 1 over 𝔸^n modulo the
rational points. -/
lemma exists_isThetaFunctional : ∃ θ : Model (adelicHeisenberg E s) →L[ℂ] ℂ,
  V.IsThetaFunctional θ := by
  -- If no theta functional existed, no invariant functional could be normalised, so all would
  -- vanish. But summing `modelInner u` over the rational points gives an invariant functional
  -- `V.ratSum u`, and `V.ratSum u u` for `u = heisenbergOp (-a) vacElem` has mean `1` in `a`.
  by_contra! h_none
  have h_zero (ℓ : Model (adelicHeisenberg E s) →L[ℂ] ℂ) (hℓ : V.IsRatInvariant ℓ)
      (u : Model (adelicHeisenberg E s)) : ℓ u = 0 := by
    -- The mean that normalises `ℓ` is nonnegative, so it is `r * star r` for some `r`.
    have h_mean_nonneg : 0 ≤ quotMean V.ratVectors
        (fun x : n → 𝔸 E ↦ ℓ (heisenbergOp x IsVacuum.vacElem) * conj
          (ℓ (heisenbergOp x IsVacuum.vacElem))) :=
      integral_nonneg fun q ↦ mul_star_self_nonneg (ℓ (heisenbergOp q.out IsVacuum.vacElem))
    obtain ⟨r, hr⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp h_mean_nonneg
    by_cases hr0 : r = 0
    · -- By the summation formula with constant `0`, `ℓ u * conj (ℓ u) = 0`.
      simpa [hr0] using ((hℓ.hasSum_modelInner hℓ hr u u).tsum_eq).symm
    · -- Otherwise `r⁻¹ • ℓ` is a theta functional.
      have h_mean_scaled :
          quotMean V.ratVectors (fun x : n → 𝔸 E ↦
            (r⁻¹ • ℓ) (heisenbergOp x IsVacuum.vacElem) *
              conj ((r⁻¹ • ℓ) (heisenbergOp x IsVacuum.vacElem))) = 1 := by
        simpa [mul_mul_mul_comm r⁻¹, hr, field] using hr0
      exact (h_none (r⁻¹ • ℓ) ⟨fun γ hγ f ↦ by simp [hℓ γ hγ f], h_mean_scaled⟩).elim
  -- `c γ` is the coefficient of the vacuum on its translate by the rational point `γ`.
  let c (γ : n → E) : ℂ :=
    modelInner (H := adelicHeisenberg E s) IsVacuum.vacElem
      (heisenbergOp (V.vecAtPoint γ) IsVacuum.vacElem)
  -- `V.ratSum u` for `u = heisenbergOp (-a) vacElem`, applied to `u`, is a Fourier series in `a`.
  have h_series (a : n → 𝔸 E) :
      ∑' γ : n → E, (adelicHeisenberg E s).β a (V.vecAtPoint γ) ^ 2 * c γ = 0 := by
    have h_term (γ : n → E) :
        (adelicHeisenberg E s).β a (V.vecAtPoint γ) ^ 2 * c γ =
          modelInner (H := adelicHeisenberg E s) (heisenbergOp (-a) IsVacuum.vacElem)
            (heisenbergOp (V.vecAtPoint γ) (heisenbergOp (-a) IsVacuum.vacElem)) := by
      simp [c, field, Rep.mul, add_right, self_eq_one]
    rw [tsum_congr h_term, ← ratSum_apply]
    exact h_zero _ (V.isRatInvariant_ratSum _) _
  -- The mean of this series over `a` is its term at `γ = 0`
  -- (`IsDualFamily.tsum_coeff_eq_quotMean`), which is `modelInner vacElem vacElem = 1`.
  have h_mean : ∑' γ : ({0} : Set (n → E)), c γ = quotMean V.ratVectors
      fun a : n → 𝔸 E ↦ ∑' γ : n → E, (adelicHeisenberg E s).β a (V.vecAtPoint γ) ^ 2 * c γ :=
    isDualFamily_beta_sq.tsum_coeff_eq_quotMean id (fun γ ↦ Set.mem_singleton_iff.symm)
      (summable_modelInner IsVacuum.vacElem IsVacuum.vacElem)
  -- So the mean is 1; but the series vanishes, so it is also 0.
  simp only [h_series, quotMean_const] at h_mean
  simp [c, vacuumFn] at h_mean

namespace IsThetaFunctional

/-! ### Uniqueness of the theta functional -/

/-- The mixed vacuum mean of an invariant functional and a normalized theta functional. -/
noncomputable def thetaCoefficient (V : Space E n s) (θ ℓ : Model (adelicHeisenberg E s) →L[ℂ] ℂ) :
    ℂ := quotMean V.ratVectors (fun x : n → 𝔸 E ↦
      ℓ (heisenbergOp x IsVacuum.vacElem) * conj (θ (heisenbergOp x IsVacuum.vacElem)))

/-- Normalization gives a test vector for proving identities of invariant functionals. -/
lemma exists_apply_eq_one (hθ : V.IsThetaFunctional θ) :
    ∃ u : Model (adelicHeisenberg E s), θ u = 1 := by
  -- `θ` is not zero, since `|θ (heisenbergOp x vacElem)|²` has mean `1`; take `u` with `θ u = 1`.
  have h_ne : θ.toLinearMap ≠ 0 := fun h_zero ↦ by
    have h_θ_zero : ∀ v : Model (adelicHeisenberg E s), θ v = 0 := LinearMap.congr_fun h_zero
    simpa [h_θ_zero] using hθ.quotMean_eq_one
  exact θ.toLinearMap.surjective_of_ne_zero h_ne 1

/-- An invariant functional is the mixed vacuum mean times the theta functional. -/
lemma eq_smul (hθ : V.IsThetaFunctional θ) (hℓ : V.IsRatInvariant ℓ) :
    ℓ = thetaCoefficient V θ ℓ • θ := by
  obtain ⟨u, hu⟩ := hθ.exists_apply_eq_one
  apply ContinuousLinearMap.ext
  intro f
  unfold thetaCoefficient
  -- The summation formula for the pairs `ℓ, θ` and `θ, θ` gives the same series up to the mean
  -- `c` of `ℓ (ρ x vacElem) * conj (θ (ρ x vacElem))`.
  generalize hc : quotMean V.ratVectors (fun x : n → 𝔸 E ↦
    ℓ (heisenbergOp x IsVacuum.vacElem) * conj (θ (heisenbergOp x IsVacuum.vacElem))) = c
  have h_apply_mul (g : Model (adelicHeisenberg E s)) :
      ℓ g * conj (θ u) = c * (θ g * conj (θ u)) := by
    have h_sum_θ : HasSum (fun γ : n → E ↦ c * modelInner u (heisenbergOp (V.vecAtPoint γ) g))
        (c * (θ g * conj (θ u))) := by
      simpa only [one_mul] using
        (hθ.isRatInvariant.hasSum_modelInner hθ.isRatInvariant hθ.quotMean_eq_one u g).mul_left c
    exact (hθ.isRatInvariant.hasSum_modelInner hℓ hc u g).unique h_sum_θ
  simpa [hu] using h_apply_mul f

/-- Evaluation on any normalized test vector gives the same coefficient. -/
lemma eq_apply_smul_of_apply_eq_one (hθ : V.IsThetaFunctional θ) (hℓ : V.IsRatInvariant ℓ)
    {u : Model (adelicHeisenberg E s)} (hu : θ u = 1) : ℓ = ℓ u • θ := by
  have he := hθ.eq_smul hℓ
  have hc := DFunLike.congr_fun he u
  change ℓ u = thetaCoefficient V θ ℓ * θ u at hc
  rw [hu, mul_one] at hc
  exact he.trans (congrArg (· • θ) hc.symm)

/-- If θ is a theta functional of V, a vector `f` of the model is determined by its theta function
`x ↦ θ (ρ x f)` on `𝔸^n`. -/
lemma injective_apply_heisenbergOp (hθ : V.IsThetaFunctional θ) :
    Injective fun (f : Model (adelicHeisenberg E s)) (x : n → 𝔸 E) ↦ θ (heisenbergOp x f) := by
  refine fun f₁ f₂ h_eq ↦ eq_of_sub_eq_zero (eq_zero_of_modelInner_self ?_)
  -- By `IsRatInvariant.quotMean_eq_mul_modelInner` the square norm of `f₁ - f₂` is the mean of
  -- `|θ (heisenbergOp x (f₁ - f₂))|² = 0`.
  have h_vanish (x : n → 𝔸 E) : θ (heisenbergOp x (f₁ - f₂)) = 0 := by simp [congr_fun h_eq x]
  simpa only [h_vanish, zero_mul, quotMean_const, one_mul] using
    (hθ.isRatInvariant.quotMean_eq_mul_modelInner hθ.isRatInvariant hθ.quotMean_eq_one (f₁ - f₂)
      (f₁ - f₂)).symm

end IsThetaFunctional

end UnitaryGroups.Space
namespace Weil
end Weil

end
