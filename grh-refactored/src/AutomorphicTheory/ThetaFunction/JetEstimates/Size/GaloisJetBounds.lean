module

public import AutomorphicTheory.ThetaFunction.GaloisConjugation
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumCombinations
public import AutomorphicTheory.ThetaFunction.JetScale.SchurJets
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurMatrix

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

namespace CyclotomicTower.Parameters
end CyclotomicTower.Parameters

@[expose] public section

open Weil


/-!
# Archimedean bounds for jets

`UnitaryGroups.Space.jetSeries V c f` is the Taylor series of the theta function of `f` at scale `c`.
`FormalSeries.jet ℂ Q` applies the differential operator `Q(∂)` at `0`.

## Relation to the literature

The Galois law for theta functions is used in the form recorded in
`ThetaFunction.Vacuum.GaloisConjugation`. The estimates here use the rescaled jets of
the finite Weil translates and express their conjugates by Gaussian integrals.
-/

namespace ThetaFunction

open Matrix Fintype Finset Real MvPolynomial MeasureTheory Space Fock NumberField InfinitePlace
  Seesaw

variable (P : Parameters) {s : ℕ} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n']

/-- `HasConjugateGrowth σ Q T L w A` says that the values of `Q`, conjugated by `σ`, grow at most
exponentially: `‖σ Q(z)‖ ≤ A * exp (w + L R)` whenever `∑ ‖σ z_i‖ ^ 2 ≤ T (2 L + 2) R`. For an
automorphism `σ`, `Q` homogeneous of degree `L`, `T > 0` and `A ≥ 0` it says that `A * exp w` bounds
`T ^ (L / 2) * ‖(σ Q)(y)‖ * exp (-L |y|² / (2 L + 2))` for all `y`: put `σ z = √T y`. -/
def HasConjugateGrowth {ι : Type*} [Fintype ι] (σ : ℂ → ℂ) (Q : MvPolynomial ι ℂ) (T : ℝ) (L : ℕ)
    (w A : ℝ) : Prop :=
  ∀ (z : ι → ℂ) (R : ℝ),
    ∑ i : ι, ‖σ (z i)‖ ^ 2 ≤ T * (2 * L + 2) * R → ‖σ (eval z Q)‖ ≤ A * exp (w + L * R)

/-- Against `normalizedVolume ι`, which is Lebesgue measure on `ι → ℂ` divided by `π ^ card ι`, the
Gaussian `exp (-|y|² / a)` has integral `a ^ card ι`. -/
lemma integral_exp_neg_inv_mul_normalizedVolume {ι : Type} [Fintype ι] {a : ℝ}
    (ha : 0 < a) :
    ∫ y : ι → ℂ, exp (-a⁻¹ * ∑ i : ι, ‖y i‖ ^ 2) ∂normalizedVolume ι = a ^ card ι := by
  rw [normalizedVolume, integral_smul_nnreal_measure,
    HasGaussianIntegral.integral_exp_eq (by positivity)]
  simp [NNReal.smul_def, mul_pow, pi_ne_zero]

/-- If the norm of a function on `ι → ℂ` is bounded by `C * exp (-|y|² / a)` for `a > 0`,
the norm of its integral against `normalizedVolume ι` is at most `C * a ^ card ι`. -/
lemma norm_integral_normalizedVolume_le {ι : Type} [Fintype ι] {a C : ℝ}
    (ha : 0 < a) {f : (ι → ℂ) → ℂ} (hf : ∀ y : ι → ℂ, ‖f y‖ ≤ C * exp (-a⁻¹ * ∑ i : ι, ‖y i‖ ^ 2)) :
    ‖∫ y : ι → ℂ, f y ∂normalizedVolume ι‖ ≤ C * a ^ card ι := by
  rw [← integral_exp_neg_inv_mul_normalizedVolume ha, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (.const_mul ?_ C) (.of_forall hf)
  -- The Gaussian is integrable because its integral is not zero.
  exact .of_integral_ne_zero ((integral_exp_neg_inv_mul_normalizedVolume ha).trans_ne
    (by positivity))

/-- The vacuum `realVac y` has modulus `exp (-|y|² / 2)`. -/
lemma norm_realVac {ι : Type} [Fintype ι] (y : ι → ℂ) :
    ‖realVac y‖ = exp (-(∑ i : ι, ‖y i‖ ^ 2) / 2) := by
  rw [realVac, star_dotProduct_self_eq_sum, Complex.norm_exp]
  norm_cast

open CyclotomicTower.Parameters in
/-- A factor `c` in the scale of the Taylor series can be moved into the differential operator: the
jet along `Q` at scale `c * a` is the jet along `Q (c z)` at scale `a`. Here the jet `jet ℂ Q G` of
a power series `G` along a polynomial `Q` is `Q(∂) G` at `0`, and `V.jetSeries a F` is the Taylor
series at scale `a` of the theta function of `F`, a vector of the space `𝒮 V` on which the Weil
representation acts. -/
lemma _root_.CyclotomicTower.Parameters.jet_jetSeries_mul (V : Space (P.E s) (n' × n) (homSigns 1 1)) (c a : ℂ)
    (Q : MvPolynomial (P.Φ s × n' × n) ℂ) (F : 𝒮 V) :
    jet ℂ Q (V.jetSeries (c * a) F) = jet ℂ (aeval (c • X) Q) (V.jetSeries a F) := by
  have h_scale : bind₁ (fun i ↦ (c * a) • X i) Q = bind₁ (fun i ↦ a • X i) (aeval (c • X) Q) := by
    rw [Q.as_sum]
    simp [monomial_eq, ← C_mul', mul_assoc]
  rw [jet_jetSeries_eq_theta, jet_jetSeries_eq_theta, aeval_eq_bind₁, aeval_eq_bind₁, h_scale]

open CyclotomicTower.Parameters in
/-- Conjugates of jets as Gaussian integrals, on a space `V` whose signs `homSigns 1 1` are all
`+1`. Suppose that `σ` takes the Taylor series of `F` at scale `P.jetScale s` to that of `F'` at
scale `t`, up to the permutation `placePerm s σ` that `σ` induces on the infinite places `P.Φ s` of
`P.E s`. Then the conjugate of the jet of `F` along `Q` is the integral, for Lebesgue measure
divided by `π` in each complex coordinate, of the values of `F'` at `realVec y` against the vacuum
`realVac y = exp (-|y|² / 2)` and the polynomial `Q`, with conjugated coefficients and permuted
places, evaluated at `t ȳ`. -/
lemma _root_.CyclotomicTower.Parameters.map_jet_eq_integral {V : Space (P.E s) (n' × n) (homSigns 1 1)} {σ : Gal(ℂ/P.K)}
    {t : ℂ} {F F' : 𝒮 V} (h_conj : IsJetConjugate σ (placePerm s σ) (P.jetScale s) t F F')
    (Q : MvPolynomial (P.Φ s × n' × n) ℂ) :
    σ (jet ℂ Q (V.jetSeries (P.jetScale s) F)) =
      ∫ y : P.Φ s × n' × n → ℂ,
        eval (t • star y) (rename (Prod.map (placePerm s σ) id) (Q.map (σ : ℂ →+* ℂ))) *
          realVac y * F' (realVec y) ∂normalizedVolume (P.Φ s × n' × n) := by
  set Q' := rename (Prod.map (placePerm s σ) id) (Q.map (σ : ℂ →+* ℂ))
  have h_rename : rename (Prod.map (placePerm s σ).symm id) Q' = Q.map (σ : ℂ →+* ℂ) := by
    simp [Q', Prod.map_comp_map]
  have h_jet : σ (jet ℂ Q (V.jetSeries (P.jetScale s) F)) = jet ℂ Q' (V.jetSeries t F') :=
    calc _ = jet ℂ (Q.map (σ : ℂ →+* ℂ))
            ((V.jetSeries t F').rename (Prod.map (placePerm s σ).symm id)) := by
          rw [← h_conj]
          exact map_jet (σ : ℂ →+* ℂ) _ _
      _ = jet ℂ Q' (V.jetSeries t F') :=
          jet_rename ((placePerm s σ).symm.prodCongr 1).toEmbedding h_rename _
  rw [h_jet, jet_jetSeries_eq_theta, theta_integrated]
  congr! 2 with y
  have h_coords :
      holomorphicCoord (realSigns (P.E s) (homSigns (1 : n → ℤˣ) (1 : n' → ℤˣ))) y = star y := by
    ext i
    simp [holomorphicCoord_eq, realSigns, pairSign]
  have h_eval : eval (star y) (aeval (fun i ↦ t • X i) Q') = eval (t • star y) Q' := by
    simpa only [MvPolynomial.aeval_eq_eval, MvPolynomial.smul_eq_C_mul, map_mul, eval_C,
      eval_X, Pi.smul_def, smul_eq_mul] using
      MvPolynomial.comp_aeval_apply (fun i ↦ t • X i) (aeval (star y)) Q'
  rw [polyVector_apply, h_coords, h_eval]

open CyclotomicTower.Parameters in
/-- Cauchy's estimate for the jets of one finite translate `ϱ(x) ω(g) (intVacuum V)` of the integral
vacuum `intVacuum V` of a standard space `V` (all signs `+1`, the point the identity matrix), at
scale `c * P.jetScale s`. If `‖σ c‖ ^ 2 / P.bigOmega s ≤ T` and
`‖σ Q(z)‖ ≤ A * exp (w + L R)` whenever `∑ ‖σ z_i‖ ^ 2 ≤ T (2 L + 2) R`, then the conjugate by `σ`
of the jet along `Q` has norm at most `exp (P.vacuumConjugateExponent s (card (n' × n)) +
w) * (2 L + 2) ^ card (P.Φ s × n' × n)` times `A`. -/
lemma _root_.CyclotomicTower.Parameters.norm_jet_translate_le (V : Space (P.E s) (n' × n) (homSigns 1 1)) [V.IsStd]
    (σ : Gal(ℂ/P.K)) {c : ℂ} {Q : MvPolynomial (P.Φ s × n' × n) ℂ} {L : ℕ} {w A T : ℝ}
    (hT : ‖σ c‖ ^ 2 / P.bigOmega s ≤ T) (hQ : HasConjugateGrowth σ Q T L w A)
    (x : n' × n → 𝔸f (P.E s)) (g : Gf (P.E s) (n' × n)) :
    ‖σ (jet ℂ Q (V.jetSeries (c * P.jetScale s) (V.ϱ (finVec x) (V.ω (1, g) (intVacuum V)))))‖ ≤
      exp (P.vacuumConjugateExponent s (card (n' × n)) + w) *
        (2 * L + 2) ^ card (P.Φ s × n' × n) * A := by
  -- The conjugate jet is a Gaussian integral of a conjugate of `Q` against a bounded function.
  set F : 𝒮 V := V.ϱ (finVec x) (V.ω (1, g) (intVacuum V))
  set M : ℝ := P.vacuumConjugateExponent s (card (n' × n))
  have hF : F ∈ V.finitePart := rho_finVec_mem_finitePart x
    (omega_mem_finitePart g (Submodule.smul_mem _ _ vacElem_mem_finitePart))
  -- The `σ`-semilinear map `Λ` conjugates jets, and `Λ F` is bounded by `exp M`.
  obtain ⟨t, b, Λ, hΛ⟩ := exists_isJetConjugation V σ
  let Q' : MvPolynomial (P.Φ s × n' × n) ℂ :=
    rename (Prod.map (placePerm s σ) id) (MvPolynomial.map (σ : ℂ →+* ℂ) (aeval (c • X) Q))
  -- The integrand is bounded by a Gaussian: with `R = |y|² / (2 L + 2)` the growth `exp (L R)` of
  -- the polynomial and the vacuum `exp (-|y|² / 2)` multiply to `exp (-R)`.
  have h_integrand (y : P.Φ s × n' × n → ℂ) :
      ‖eval (t • star y) Q' * realVac y * Λ F (realVec y)‖ ≤
        A * exp (M + w) * exp (-(2 * L + 2 : ℝ)⁻¹ * ∑ i, ‖y i‖ ^ 2) := by
    let e : P.Φ s × n' × n ≃ P.Φ s × n' × n := (placePerm s σ).prodCongr 1
    let z : P.Φ s × n' × n → ℂ := c • σ.symm ∘ (t • star y) ∘ e
    set N : ℝ := ∑ i, ‖y i‖ ^ 2
    have h_eval : eval (t • star y) Q' = σ (eval z Q) := by
      unfold Q'
      rw [Q.as_sum]
      simp [z, e, monomial_eq, ← C_mul']
    have hz : ∑ i, ‖σ (z i)‖ ^ 2 ≤ T * (2 * L + 2) * (N / (2 * L + 2)) :=
      calc ∑ i, ‖σ (z i)‖ ^ 2 = ‖σ c‖ ^ 2 / P.bigOmega s * ∑ i, ‖y (e i)‖ ^ 2 := by
            simp [z, mul_sum, mul_pow, hΛ.norm_scale_sq, div_eq_mul_inv, mul_assoc]
        _ ≤ T * N := by grw [e.sum_comp fun i ↦ ‖y i‖ ^ 2, hT]
        _ = T * (2 * L + 2) * (N / (2 * L + 2)) := by field
    calc ‖eval (t • star y) Q' * realVac y * Λ F (realVec y)‖
      _ ≤ A * exp (w + L * (N / (2 * L + 2))) * exp (-N / 2) * exp M := by
          grw [norm_mul₃_le, hΛ.norm_map_intVacuum_le x g, h_eval, hQ z _ hz, norm_realVac]
      _ = A * exp (M + w) * exp (-(2 * L + 2 : ℝ)⁻¹ * N) := by
          simp only [mul_assoc, ← exp_add]
          congr 2
          field
  calc ‖σ (jet ℂ Q (V.jetSeries (c * P.jetScale s) F))‖
    _ = ‖∫ y : P.Φ s × n' × n → ℂ, eval (t • star y) Q' * realVac y * Λ F (realVec y)
          ∂normalizedVolume (P.Φ s × n' × n)‖ := by
        rw [P.jet_jetSeries_mul, P.map_jet_eq_integral (hΛ.isJetConjugate F hF)]
    _ ≤ A * exp (M + w) * (2 * L + 2) ^ card (P.Φ s × n' × n) :=
        norm_integral_normalizedVolume_le (by positivity) h_integrand
    _ = exp (M + w) * (2 * L + 2) ^ card (P.Φ s × n' × n) * A := by ring

open CyclotomicTower.Parameters in
/-- The factor in the size bounds for the jets of a combination of translates of the integral vacuum
whose coefficients have total size `B`, for a growth rate `L` and an extra exponent `w`. It equals
`B * exp (P.vacuumConjugateExponent s (card (n' × n))) * exp w` times
`(2 L + 2) ^ card (P.Φ s × n' × n)`. -/
noncomputable def _root_.CyclotomicTower.Parameters.jetSizeBound (s : ℕ) (n n' : Type*) [Fintype n] [Fintype n'] (B : ℝ)
    (L : ℕ) (w : ℝ) : ℝ :=
  B * exp (P.vacuumConjugateExponent s (card (n' × n)) +
    card (P.Φ s × n' × n) * log (2 * L + 2) + w)

open CyclotomicTower.Parameters in
/-- Let `a` and `b` be automorphic characters of the norm-one adeles that have a weight: on points
`u` with integral finite part, `a u = ∏ u_v ^ ea v * ∏ ψ w (u mod w)`, over the infinite places `v`
and the finite places `w`, and the same for `b` with `eb` and `ψ'`. Then the conjugates over `P.K`
of the value `a(det h) b(det g)⁻¹` of `pairChar a b` at finite points `g` and `h` have norm one. -/
lemma _root_.CyclotomicTower.Parameters.norm_map_pairChar {ea eb : P.Φ s → ℤ} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a ea ψ] [AutChar.HasWeight b eb ψ']
    (σ : Gal(ℂ/P.K)) (g : Gf (P.E s) n) (h : Gf (P.E s) n') :
    ‖σ (pairChar a b (((1, g), (1, h)) : G (P.E s) 1 × G (P.E s) 1))‖ = 1 := by
  simp [pairChar_apply, AutChar.HasWeight.norm_map_eq_one, funext_iff]

open CyclotomicTower.Parameters in
/-- Size of jets. Let `f = ∑ r x • (translate by x of the integral vacuum)` be a finite combination,
on the space of maps between the standard hermitian spaces of ranks `n` and `n'` over `P.E s`, with
`∑ ‖τ (r x)‖ ≤ B` for every automorphism `τ` of `ℂ`. Move it by the points `g` and `h` of the finite
adelic unitary groups under the Weil representation `pairWeil` of the dual pair, twisted by
automorphic characters `a` and `b`, and take the Taylor series of its theta function at scale
`c * P.jetScale s`. The jet along `Q` is `Q(∂)` of this series at `0`. If
`‖σ c‖ ^ 2 / P.bigOmega s ≤ T`, and `‖σ Q(z)‖ ≤ A * exp (w + L R)` whenever
`∑ ‖σ z_i‖ ^ 2 ≤ T (2 L + 2) R`, then the conjugate by `σ` of the jet has norm at most
`P.jetSizeBound s n n' B L w * A`. -/
lemma _root_.CyclotomicTower.Parameters.norm_jet_le_of_isVacuumCombination
    {ea eb : P.Φ s → ℤ} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a ea ψ] [hb : AutChar.HasWeight b eb ψ']
    {B : ℝ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    (hf : P.IsVacuumCombination ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) B f)
    {σ : ℂ ≃+* ℂ} {c : ℂ} (g : Gf (P.E s) n) (h : Gf (P.E s) n')
    {Q : MvPolynomial (P.Φ s × n' × n) ℂ} {L : ℕ} {w A T : ℝ}
    (hT : ‖σ c‖ ^ 2 / P.bigOmega s ≤ T) (hQ : HasConjugateGrowth σ Q T L w A) :
    ‖σ (jet ℂ Q (jetSeries ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) (c * P.jetScale s)
        (pairWeil (stdSpace (P.E s) n) (stdSpace (P.E s) n') a b ((1, g), 1, h) f)))‖ ≤
      P.jetSizeBound s n n' B L w * A := by
  -- Expand `f` as a sum of translates of the integral vacuum and bound each one, replacing `σ` by
  -- an automorphism `σ'` over `P.K` that gives the same norms.
  let σ' := P.normPreservingAut σ
  have hσ' := P.normPreservingAut_spec σ
  obtain ⟨r, h_size, rfl⟩ := hf
  set V : Space (P.E s) (n' × n) (homSigns 1 1) := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
  set p : G (P.E s) (1 : n → ℤˣ) × G (P.E s) (1 : n' → ℤˣ) := ((1, g), 1, h) with hp
  set W : 𝒮 V →L[ℂ] 𝒮 V := pairWeil (stdSpace (P.E s) n) (stdSpace (P.E s) n') a b p with hW
  let C : ℝ := exp (P.vacuumConjugateExponent s (card (n' × n)) + w) *
    (2 * L + 2) ^ card (P.Φ s × n' × n)
  have hT' : ‖σ' c‖ ^ 2 / P.bigOmega s ≤ T := by rwa [← hσ' c]
  have hQ' : HasConjugateGrowth σ' Q T L w A := by simpa only [HasConjugateGrowth, hσ'] using hQ
  have h_term (x : n' × n → 𝔸f (P.E s)) :
      ‖σ (jet ℂ Q (V.jetSeries (c * P.jetScale s) (W (V.finHeisenbergOp x (intVacuum V)))))‖ ≤
        C * A := by
    -- `W` is a scalar times `ω` at a finite point `k`, and `ω(k)` moves past the translation.
    -- The conjugates of the scalars have norm one.
    let k : Gf (P.E s) (n' × n) := (G.onHom p).2
    let ζ := stdLattice.semichar (k.val.val *ᵥ x)
    have hζ := stdLattice.isOfFinOrder_semichar (k.val.val *ᵥ x)
    have h_move : W (V.finHeisenbergOp x (intVacuum V)) =
        (pairChar a b p * ζ) • V.ϱ (finVec (k.val.val *ᵥ x)) (V.ω (1, k) (intVacuum V)) := by
      rw [hW, pairWeil_apply, hp, G.onHom_fin, omega_finHeisenbergOp, finHeisenbergOp, mul_smul]
      rfl
    have h_unit : ‖σ' (pairChar a b p * ζ)‖ = 1 := by
      rw [map_mul, norm_mul, P.norm_map_pairChar σ' g h, one_mul]
      exact (MonoidHom.isOfFinOrder (σ' : ℂ →* ℂ) hζ).norm_eq_one
    rw [hσ', h_move, map_smul, map_smul, smul_eq_mul, map_mul, norm_mul, h_unit, one_mul]
    exact P.norm_jet_translate_le V σ' hT' hQ' _ k
  calc _ = ‖∑ x ∈ r.support, σ (r x) *
          σ (jet ℂ Q (V.jetSeries (c * P.jetScale s)
            (W (V.finHeisenbergOp x (intVacuum V)))))‖ := by
        simp only [map_sum, map_smul, smul_eq_mul, map_mul]
    _ ≤ ∑ x ∈ r.support, ‖σ (r x)‖ * (C * A) :=
        norm_sum_le_of_le _ fun x _ ↦ by grw [norm_mul, h_term]
    _ ≤ B * (C * A) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (h_size σ) ((norm_nonneg _).trans (h_term 0))
    _ = P.jetSizeBound s n n' B L w * A := by
        have h_growth_pos : 0 < (2 * L + 2 : ℝ) := by positivity
        simp only [C, jetSizeBound, exp_add, exp_nat_mul, exp_log h_growth_pos]
        ring

/-- On a finite set, if the nonnegative numbers `ρ i` have sum at most `exp u * (2 L + 2) * R`,
with `L > 0`, then `√(∏ ρ i ^ l i) ≤ exp (w + L R)` for natural exponents `l i` and
`2 w = ∑ (l i / L + log (l i)! + l i * u)`. -/
lemma sqrt_prod_pow_le_exp {ι : Type*} (I : Finset ι) (ρ : ι → NNReal)
    (l : ι → ℕ) {L u R : ℝ} (hL : 0 < L)
    (h_sum : ∑ i ∈ I, (ρ i : ℝ) ≤ exp u * (2 * L + 2) * R) :
    √(∏ i ∈ I, (ρ i : ℝ) ^ l i) ≤
      exp ((∑ i ∈ I, (l i / L + log (l i).factorial + l i * u)) / 2 + L * R) := by
  -- Bound `ρ ^ l` by `l! exp (l v + ρ exp (-v))` with `v = u + 1 / L`. The terms `ρ exp (-v)` add
  -- up to at most `(2 L + 2) R / (1 / L + 1) = 2 L R`, as `exp (1 / L) ≥ 1 / L + 1`.
  set S : ℝ := ∑ i ∈ I, (ρ i : ℝ) with hS
  have h_tail : S / exp (u + L⁻¹) ≤ 2 * (L * R) :=
    calc _ ≤ exp u * (2 * L + 2) * R / (exp u * (L⁻¹ + 1)) := by
          grw [exp_add, ← add_one_le_exp L⁻¹, h_sum]
      _ = 2 * (L * R) := by field
  set w : ℝ := ∑ i ∈ I, (l i / L + log (l i).factorial + l i * u) with hw
  have h_prod : ∏ i ∈ I, (ρ i : ℝ) ^ l i ≤ exp (w + S / exp (u + L⁻¹)) :=
    calc _ ≤ ∏ i ∈ I,
            exp (log (l i).factorial + l i * (u + L⁻¹) + ρ i / exp (u + L⁻¹)) := by
          gcongr with i _
          exact pow_le_exp_log_factorial_add _ _ _
      _ = exp (w + S / exp (u + L⁻¹)) := by
          simp only [hw, hS, ← exp_sum, sum_div, ← sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  grw [h_prod, h_tail, ← exp_half, add_div, mul_div_cancel_left₀ _ two_ne_zero]

/-- The exponent `∑ (l / L + log l! + l * u) / 2` in the growth bound for Schur matrices. Here
`κ τ h` counts the columns of height `h` at the place `τ`, and `l` runs over the lengths of the
first `card n` rows, at all places, of the diagram formed by the columns of height below
`card n'`. The bound `rankAt (fun _ ↦ n')` is `card n'` at every place, so the length of row `i` at
`τ`, a value of `diagramWeight`, is the sum of `κ τ h` over `i < h < card n'`. -/
noncomputable def schurGrowthExponent (n n' : Type) [Fintype n] [Fintype n'] {Φ : Type} [Fintype Φ]
    (κ : Φ → ℕ → ℕ) (L : ℕ) (u : ℝ) : ℝ :=
  (∑ τ : Φ, ∑ i ∈ range (card n),
    (diagramWeight (rankAt fun _ : Φ ↦ n') κ (τ, i) / L +
      log (diagramWeight (rankAt fun _ : Φ ↦ n') κ (τ, i)).factorial +
      diagramWeight (rankAt fun _ : Φ ↦ n') κ (τ, i) * u)) / 2

omit [DecidableEq n'] in
open CyclotomicTower.Parameters in
omit [DecidableEq n'] [DecidableEq n] in
/-- Growth of the matrix coefficients `z ↦ y ⬝ᵥ schur κ z *ᵥ ξ` of the Schur matrix of a lift weight
`κ`. If the conjugate by `σ` of the covector `y` has dual norm at most one for the Gram norm
`√(weylNormSq ·)`, the conjugated values are at most that norm of the conjugate of `ξ` times
`exp (w + L R)` whenever `∑ ‖σ z_i‖ ^ 2 ≤ exp u * (2 L + 2) * R`, where
`w = schurGrowthExponent n n' κ L u` is half the sum of `l / L + log l! + l * u` over the row
lengths `l`. Here `κ τ h` counts the columns of height `h` at the place `τ`, and
`IsLiftWeight n n' κ eb e` says that `card n < card n'`, that no column has height strictly between
these ranks, and that `e τ = eb τ + κ τ (card n)`. -/
lemma _root_.CyclotomicTower.Parameters.hasConjugateGrowth_schurCoeffPoly {κ : P.Φ s → ℕ → ℕ} {eb e : P.Φ s → ℤ}
    (hκ : IsLiftWeight n n' κ eb e) {σ : ℂ ≃+* ℂ} {y : WeylIndex n' κ → ℂ}
    (hy : ∀ η : WeylIndex n' κ → ℂ, ‖σ (y ⬝ᵥ η)‖ ≤ √(weylNormSq (σ ∘ η)))
    (ξ : WeylIndex n κ → ℂ) (L : ℕ+) (u : ℝ) :
    HasConjugateGrowth σ (schurCoeffPoly y ξ) (exp u) L (schurGrowthExponent n n' κ L u)
      √(weylNormSq (σ ∘ ξ)) := by
  intro z R hz
  have h_fits : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ := hκ.1
  set l : P.Φ s × ℕ →₀ ℕ := diagramWeight (rankAt fun _ : P.Φ s ↦ n') κ
  let Z : P.Φ s → Matrix n' n ℂ := fun τ ↦ of fun j i ↦ z (τ, j, i)
  -- The Schur matrix of `σ z` has squared norm at most `∏ ρ ^ l` with `∑ ρ ≤ ∑ ‖σ (z i)‖ ^ 2`.
  obtain ⟨ρ, h_row, h_op⟩ : ∃ ρ : P.Φ s → ℕ → NNReal,
      (∀ τ : P.Φ s, ∑ i ∈ range (card n), (ρ τ i : ℝ) ≤ ∑ j : n', ∑ i : n, ‖σ (z (τ, j, i))‖ ^ 2) ∧
      ∀ η : WeylIndex n κ → ℂ, weylNormSq (schur κ (fun τ ↦ (Z τ).map σ) *ᵥ η) ≤
        (∏ τ : P.Φ s, ∏ i ∈ range (card n), (ρ τ i : ℝ) ^ l (τ, i)) * weylNormSq η := by
    simpa [Z] using weylNormSq_schur_le h_fits fun τ ↦ (Z τ).map σ
  have h_sum : ∑ τ : P.Φ s, ∑ i ∈ range (card n), (ρ τ i : ℝ) ≤ exp u * (2 * L + 2) * R :=
    (Finset.sum_le_sum fun τ _ ↦ h_row τ).trans (by simpa [sum_prod_type] using hz)
  have h_prod := sqrt_prod_pow_le_exp (univ ×ˢ range (card n)) (fun a ↦ ρ a.1 a.2) l
    (Nat.cast_pos.2 L.pos) (by simpa only [Finset.sum_product] using h_sum)
  simp only [Finset.prod_product, Finset.sum_product] at h_prod
  have h_map : σ ∘ (schur κ Z *ᵥ ξ) = schur κ (fun τ ↦ (Z τ).map σ) *ᵥ (σ ∘ ξ) := by
    rw [schur_map h_fits]
    exact funext ((σ : ℂ →+* ℂ).map_mulVec _ ξ)
  calc ‖σ (eval z (schurCoeffPoly y ξ))‖
    _ ≤ √(weylNormSq (schur κ (fun τ ↦ (Z τ).map σ) *ᵥ (σ ∘ ξ))) := by
        grw [eval_schurCoeffPoly hκ, hy, h_map]
    _ ≤ √(weylNormSq (σ ∘ ξ)) * exp (schurGrowthExponent n n' κ L u + L * R) := by
        grw [h_op, sqrt_mul (by positivity),
          h_prod, mul_comm, schurGrowthExponent]

open CyclotomicTower.Parameters in
/-- Size of Schur jets. Let `f = ∑ r x • (translate by x of the integral vacuum)` be a finite
combination with `∑ ‖τ (r x)‖ ≤ B` for every automorphism `τ` of `ℂ`. It lies in the space `𝒮` of
the Weil representation `pairWeil` of the dual pair of the standard hermitian spaces `stdSpace`
(form and point the identity matrix) of ranks `n` and `n'` over `E = P.E s`. This representation is
twisted by automorphic characters `a` and `b` of weights `ea`, `eb` (an exponent for each infinite
place) and tame parts `ψ`, `ψ'` (a character of each residue field). Move `f` by the points `g` and
`h` of the finite adelic unitary groups `Gf`, and let `F` be the Taylor series of its theta function
at scale `c * P.jetScale s`, where `P.jetScale s = P.periodFactor s * √(2π / √d) / Ω₀` is a nonzero
number and `Ω₀` is the period of `K = ℚ(√-d)`. Let `κ` be a lift weight and `t = ‖σ c‖ ^ 2 / Ω`,
where `Ω = P.bigOmega s = exp (γ - Re L'/L(1, χ_K)) * 2π / rd_E`, with `γ` Euler's constant, `χ_K`
the quadratic character of `K` and `rd_E` the root discriminant of `E`.

Let `schurJet κ F` be the matrix whose entries are `Q(∂) F` at `0`, for `Q` the polynomial entries
of the Schur matrix `schur κ z`. For every positive integer `L`, it multiplies the Gram norm
`√(weylNormSq ·)` of the conjugate of `ξ` by at most `P.jetSizeBound s n n' B L w`, where
`w = schurGrowthExponent n n' κ L (log t)` is half the sum of `l / L + log l! + l * log t` over the
row lengths `l`. This factor is `B * exp w` times `(2 L + 2) ^ card (P.Φ s × n' × n)` times a
constant that depends only on `P`, `s` and the ranks. A lift weight
(`IsLiftWeight`) has `card n < card n'`, no column of height strictly between the ranks, and
determinant exponent `e τ = eb τ + κ τ (card n)`. -/
lemma _root_.CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination
    {ea eb : P.Φ s → ℤ} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a ea ψ] [hb : AutChar.HasWeight b eb ψ']
    {B : ℝ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    (hf : P.IsVacuumCombination ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) B f)
    {σ : ℂ ≃+* ℂ} {c : ℂ} (g : Gf (P.E s) n) (h : Gf (P.E s) n') (L : ℕ+)
    {κ : P.Φ s → ℕ → ℕ} {e : P.Φ s → ℤ} (hκ : IsLiftWeight n n' κ eb e) (ξ : WeylIndex n κ → ℂ) :
    √(weylNormSq (σ ∘ (P.normalizedSchurJet κ c
        (pairWeil (stdSpace (P.E s) n) (stdSpace (P.E s) n') a b ((1, g), 1, h) f) *ᵥ ξ))) ≤
      P.jetSizeBound s n n' B L (schurGrowthExponent n n' κ L (log (‖σ c‖ ^ 2 / P.bigOmega s))) *
        √(weylNormSq (σ ∘ ξ)) := by
  -- By duality, apply the bound for jets to the polynomials `schurCoeffPoly y ξ`, where the
  -- conjugate of the covector `y` has norm at most one.
  refine sqrt_weylNormSq_le_of_dual σ fun y hy ↦ ?_
  rw [normalizedSchurJet, LinearMap.comp_apply, dotProduct_schurJet_mulVec]
  exact P.norm_jet_le_of_isVacuumCombination hf g h (le_exp_log _)
    (P.hasConjugateGrowth_schurCoeffPoly hκ hy ξ L _)

end ThetaFunction
