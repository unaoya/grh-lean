module

public import AutomorphicTheory.Weil.Construction.ProductsAndTransport
public import AutomorphicTheory.ThetaFunction.Shimura.ComplexTheta.AppellHumbertData

/-!
# Real theta functions of Weil data

For Weil data `f`, the real theta function is `f (realVec y) / realVac y`.
The file gives its integral formula and the inner product of integrated Fock vectors.

## Main definitions and results

* `UnitaryGroups.Space.eq_zero_of_apply_realVec_eq_zero`: f is determined by its values on real vectors, by
  strong approximation and quasi-periodicity under rational vectors.
* `UnitaryGroups.Space.entireTheta`: the function Θ_f(y) = f(y) exp(|y|²/2).
* `UnitaryGroups.Space.entireTheta_eq_integral`, `UnitaryGroups.Space.differentiable_entireTheta`: if all signs are +1
  and inserting the Gaussian as real vector (`UnitaryGroups.Space.projReal`) fixes f, then Θ_f is an integral
  against the kernel exp(∑ y_p conj w_p), hence entire.
* `UnitaryGroups.Space.theta_integrated_polyVector_eq_integral_entireTheta`: if all signs are +1, the theta
  value of v_P ⊗ f for a polynomial vector v_P is ∫ P(conj y) Θ_f(y) exp(−|y|²) dy.
-/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


namespace Weil
end Weil
namespace UnitaryGroups.Space
open Weil

/-! ## Inner products and theta values of real data -/

section RealData

open Fock Heisenberg Rep

variable {E n : Type*}
  {s : n → ℤˣ} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  (V : Space E n s) (v w : IsVacuum.Model (realHeisenberg (realSigns E s))) (f f' : 𝒮 V)

/-- For v in the Fock space, f in 𝒮(V) and a bounded linear map T from 𝒮(V) to a Banach space,
T(v ⊗ f) = ∫ v(y) T(ϱ(y) f) dy, with y over real vectors in Fock coordinates (`Weil.realVec`). -/
lemma map_integrated_eq_integral_realVec {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] (T : 𝒮 V →L[ℂ] Y) :
    T (V.integrated v f) = ∫ y : NumberField.InfinitePlace E × n → ℂ,
      v y • T (V.ϱ (realVec y) f) ∂normalizedVolume (NumberField.InfinitePlace E × n) := by
  simp [integrated, map_integrated_eq_integral]

/-- For v, w in the Fock space and f, f′ in 𝒮(V), ⟨v ⊗ f, w ⊗ f′⟩ = ⟨v, w⟩ · ⟨Pf, Pf′⟩, where
v ⊗ f = ∫ v(y) ϱ(y) f dy over real vectors y and P is the real vacuum projection. -/
lemma dataInner_integrated :
    V.dataInner (V.integrated v f) (V.integrated w f') =
      fockInner v w * V.dataInner (V.projReal f) (V.projReal f') := by
  -- With the restriction `r` to the finite coordinates, `u ⊗ f` is the product of `u` and `r f`,
  -- and the inner product of two products is the product of the inner products.
  obtain ⟨r, -, hr_integrated⟩ := (adelicSum E s).exists_restriction
  have h_tmul (u : fockSpace (realSigns E s)) (g : 𝒮 V) :
      V.integrated u g = (adelicSum E s).tmul u (r g) :=
    hr_integrated u g
  have h_product (u u' : fockSpace (realSigns E s)) :
      V.dataInner (V.integrated u f) (V.integrated u' f') =
        fockInner u u' * IsVacuum.modelInner (r f) (r f') := by
    rw [h_tmul, h_tmul]
    exact (adelicSum E s).modelInner_tmul u u' (r f) (r f')
  -- `Pf = vac ⊗ f`, and the vacuum is a unit vector.
  have h_vac : fockInner (Fock.vacVector : fockSpace (realSigns E s)) Fock.vacVector = 1 := by
    simp [realVac]
  have h_proj : V.dataInner (V.projReal f) (V.projReal f') = IsVacuum.modelInner (r f) (r f') :=
    (h_product Fock.vacVector Fock.vacVector).trans (by rw [h_vac, one_mul])
  rw [h_product, h_proj]

/-- If v ⊗ f = 0 for v in the Fock space and f in 𝒮(V) with Pf ≠ 0, then v = 0. Here
v ⊗ f = ∫ v(y) ϱ(y) f dy over real vectors y and P is the real vacuum projection. -/
lemma eq_zero_of_integrated_eq_zero (hf : V.projReal f ≠ 0) (h_zero : V.integrated v f = 0) :
    v = 0 := by
  have h_norm : fockInner v v * V.dataInner (V.projReal f) (V.projReal f) = 0 := by
    rw [← dataInner_integrated, h_zero, map_zero]
  exact IsVacuum.eq_zero_of_modelInner_self
    ((mul_eq_zero_iff_right fun h_self ↦ hf (V.eq_zero_of_dataInner_self h_self)).1 h_norm)

/-- For `v` in the Fock space and `f` in 𝒮(V), `θ(v ⊗ f) = ∫ v(y) f(realVec y) dy`, where
`v ⊗ f = ∫ v(y) ϱ(y)f dy` is `UnitaryGroups.Space.integrated` and `f(x) = θ(ϱ(x)f)`. Here `y` runs over
complex vectors indexed by (infinite place, coordinate) with the measure
`Analysis.Fock.normalizedVolume`, and `realVec` turns `y` into an adelic vector by scaling the
coordinates at `τ` by `(2π Im τ(ȷ))^(−1/2)`, with zero at the finite places. -/
lemma theta_integrated :
    V.θ (V.integrated v f) = ∫ y : NumberField.InfinitePlace E × n → ℂ,
      v y * f (realVec y) ∂normalizedVolume (NumberField.InfinitePlace E × n) := by
  simp [map_integrated_eq_integral_realVec]

end RealData

/-!
## The theta function on real vectors

A datum f in `Weil.𝒮` V is applied to an adelic vector x as f(x) = θ(ϱ(x)f), θ the theta functional
of V. Here this function is restricted to real vectors, `Weil.realVec` y, with y in complex Fock
coordinates and finite part zero.
-/

section EntireTheta

open MeasureTheory Matrix ComplexConjugate Fock Complex Finset Prod

variable {E : Type _} [Field E] [CMType E] [WeilData E] {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} (f : 𝒮 V)

omit [Fintype n] [DecidableEq n] in
@[fun_prop]
lemma continuous_realVec :
    Continuous (realVec : (NumberField.InfinitePlace E × n → ℂ) → n → 𝔸 E) := by
  exact continuous_pi fun i ↦
    (continuous_pi fun v ↦ continuous_const.mul (continuous_apply (v, i))).prodMk continuous_const

/-- For f in 𝒮(V), the function Θ_f(y) = θ(ϱ(y)f)·exp(|y|²/2) of a real vector y in Fock
coordinates, placed in the adelic vectors with finite part zero. -/
noncomputable def entireTheta (y : NumberField.InfinitePlace E × n → ℂ) : ℂ :=
  f (realVec y) / realVac y

variable {f}

/-- An element f of 𝒮(V) whose values f(y) = θ(ϱ(y)f) vanish at all adelic vectors y with finite
part zero is zero. -/
lemma eq_zero_of_apply_realVec_eq_zero
    (h_vanish : ∀ y : NumberField.InfinitePlace E × n → ℂ, f (realVec y) = 0) :
    f = 0 := by
  -- By strong approximation the vectors `y` with rational finite part are dense, so it suffices
  -- to show that `f` vanishes at `V.x⁻¹ • y` for these. Translating by a rational vector changes
  -- `f` by a factor only, and removes the finite part.
  let emb : (n → (NumberField.InfinitePlace E → ℂ) × E) → n → 𝔸 E :=
    Pi.map fun _ ↦ Prod.map id (algebraMap E (𝔸f E))
  have h_dense : DenseRange emb :=
    .piMap fun _ ↦ denseRange_id.prodMap denseRange_algebraMap_finAdele
  have h_real (y : n → 𝔸 E) (hy : ∀ i, (y i).2 = 0) : f y = 0 := by
    rw [← realVec_realCoord_add y]
    simp [hy, ← Prod.zero_eq_mk, ← Pi.zero_def, h_vanish]
  -- At `V.x⁻¹ • emb a`, adding the vector of the rational `-(a i).2` removes the finite part.
  have h_on_range (a : n → (NumberField.InfinitePlace E → ℂ) × E) : f (V.x⁻¹ • emb a) = 0 := by
    have h_finite (i : n) : ((V.vecAtPoint (-snd ∘ a) + V.x⁻¹ • emb a) i).2 = 0 := by
      simp [vecAtPoint, Units.smul_def, emb, mulVec_eq_sum, snd_sum]
    rw [← V.apply_vecAtPoint_add f (-snd ∘ a), h_real _ h_finite]
    simp
  have h_translate (z : n → 𝔸 E) : f (V.x⁻¹ • z) = 0 :=
    h_dense.eq (f := fun z ↦ f (V.x⁻¹ • z)) (g := fun _ ↦ 0) h_on_range (x := z)
  refine V.data_ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := MulAction.surjective V.x⁻¹ x
  simpa using h_translate z

/-- If all signs are +1 and inserting the Gaussian as real vector fixes f, then
Θ_f(y) = ∫ exp(∑_p y_p conj w_p) exp(−|w|²/2) f(w) dw, over real vectors w with Lebesgue
measure divided by π to the number of coordinates. -/
lemma entireTheta_eq_integral (hs : s = 1) (h_projReal : V.projReal f = f)
    (y : NumberField.InfinitePlace E × n → ℂ) :
    entireTheta f y = ∫ w : NumberField.InfinitePlace E × n → ℂ,
      Complex.exp (∑ p : NumberField.InfinitePlace E × n, y p * conj (w p)) *
        (realVac w * f (realVec w)) ∂normalizedVolume (NumberField.InfinitePlace E × n) := by
  -- As `f` is `V.integrated vacVector f`, its value at `realVec y` is an integral against the
  -- translated vacuum.
  have h_value : f (realVec y) = ∫ w, realHeisenbergOp y (Fock.vacVector (ε := realSigns E s)) w *
      f (realVec w) ∂normalizedVolume _ := by
    rw [← theta_integrated, integrated_realHeisenbergOp, h_projReal, theta_rho]
  -- By `beta_mul_realVac` the translated vacuum at `w` is `realVac w * realVac y` times the
  -- exponential.
  have h_translate (w : NumberField.InfinitePlace E × n → ℂ) :
      realHeisenbergOp y (Fock.vacVector (ε := realSigns E s)) w =
        realVac w * realVac y * exp (∑ p, y p * conj (w p)) := by
    simp [hs, beta_mul_realVac, holomorphicCoord_eq, dotProduct]
  have h_ne : realVac y ≠ 0 := exp_ne_zero _
  simp_rw [entireTheta, h_value, h_translate, ← integral_div]
  congr with w
  field_simp

/-- Suppose all signs `s` are +1 and `f` is fixed by the real vacuum projection
`f ↦ ∫ exp(−|y|²/2) ϱ(y)f dy` (`projReal`). Then `Θ_f(y) = θ(ϱ(y)f)·exp(|y|²/2)` is complex
differentiable everywhere as a function of the complex vector `y`, indexed by (infinite place,
coordinate), that gives a real vector in Fock coordinates. -/
@[fun_prop]
lemma differentiable_entireTheta (hs : s = 1) (h_projReal : V.projReal f = f) :
    Differentiable ℂ (entireTheta f) := by
  -- Differentiate the integral formula `entireTheta_eq_integral` under the integral sign.
  rw [funext (entireTheta_eq_integral hs h_projReal)]
  intro y
  -- For `‖z‖ < ‖y‖ + 1` the integrand is dominated by one integrable function of `w`.
  let C : ℝ := ∑ _p : NumberField.InfinitePlace E × n, (‖y‖ + 1)
  have h_dominated : ∀ᶠ z in nhds y, ∀ w : NumberField.InfinitePlace E × n → ℂ,
      DifferentiableAt ℂ (fun z' ↦ (∑ p, z' p * conj (w p)).exp * (realVac w * f (realVec w))) z ∧
        ‖(∑ p, z p * conj (w p)).exp * (realVac w * f (realVec w))‖ ≤
          (C * ‖w‖).exp * ‖realVac w‖ * (‖V.θ‖ * ‖f‖) := by
    filter_upwards [tendsto_norm.eventually_lt_const (lt_add_one ‖y‖)] with z hz w
    refine ⟨by fun_prop, ?_⟩
    have h_exponent : ‖∑ p, z p * conj (w p)‖ ≤ C * ‖w‖ := by
      refine (norm_sum_le_of_le _ fun p _ ↦ ?_).trans_eq (sum_mul univ (fun _ ↦ ‖y‖ + 1) ‖w‖).symm
      grw [norm_mul, norm_conj, norm_le_pi_norm z, hz, norm_le_pi_norm w]
    rw [norm_mul, norm_mul, ← mul_assoc]
    grw [norm_exp_le_exp_norm, h_exponent, norm_apply_le]
  exact (eventually_differentiableAt_integral ((integrable_exp_mul_realVac C).mul_const _)
    (fun z ↦ by fun_prop [realVac]) h_dominated).self_of_nhds

/-- Let all signs be +1, let `P` be a complex polynomial in the Fock coordinates, and let `f` be an
element of 𝒮(V). Then `θ(v_P ⊗ f) = ∫ P(conj y) Θ_f(y) exp(−|y|²) dy`, where
`v_P(x) = P(ζ(x))·exp(−|x|²/2)`, with ζ the holomorphic coordinates (`holomorphicCoord`), here
ζ(x) = conj x since all signs are +1, is the polynomial vector (`Weil.Fock.polyVector`) and
`v ⊗ f = ∫ v(y) ϱ(y)f dy` (`UnitaryGroups.Space.integrated`). Here `Θ_f(y) = θ(ϱ(y)f)·exp(|y|²/2)`
(`entireTheta`), and `y` runs over complex vectors indexed by (infinite place, coordinate) with the
measure `Analysis.Fock.normalizedVolume`. -/
lemma theta_integrated_polyVector_eq_integral_entireTheta (hs : s = 1)
    (P : MvPolynomial (NumberField.InfinitePlace E × n) ℂ) (f : 𝒮 V) :
    V.θ (V.integrated (polyVector (realSigns E s) P) f) = ∫ y : NumberField.InfinitePlace E × n → ℂ,
      MvPolynomial.eval (star y) P * entireTheta f y * Complex.exp (-(star y ⬝ᵥ y))
        ∂normalizedVolume (NumberField.InfinitePlace E × n) := by
  -- By `theta_integrated` the theta value is ∫ v_P(y) f(y) dy; compare the integrands.
  rw [theta_integrated]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  -- With all signs +1 the polynomial is evaluated at the conjugate vector.
  have h_hol : holomorphicCoord (realSigns E s) y = star y := by
    simp [funext_iff, hs, holomorphicCoord_eq, realSigns]
  have h_value : f (realVec y) = entireTheta f y * realVac y := by
    rw [entireTheta, realVac, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  have h_square : realVac y * realVac y = Complex.exp (-(star y ⬝ᵥ y)) := by
    rw [realVac, ← Complex.exp_add]
    ring_nf
  calc polyVector (realSigns E s) P y * f (realVec y)
      = MvPolynomial.eval (star y) P * realVac y * (entireTheta f y * realVac y) := by
        rw [polyVector_apply, h_hol, h_value]
    _ = _ := by
        simp only [← h_square]
        ring
end EntireTheta

end UnitaryGroups.Space
namespace Weil
end Weil
