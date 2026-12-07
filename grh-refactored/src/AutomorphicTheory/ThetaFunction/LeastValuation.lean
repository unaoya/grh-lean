module

public import AutomorphicTheory.ThetaFunction.LeastValuation.Couplings

/-!
# Least valuations for products of integral theta expansions

The three estimates concern a family of couplings, a form with unit coefficients, and
a family of forms that spans the coordinates over the valuation ring.
-/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


namespace ThetaFunction.CMLattice

open MvPowerSeries Finset Nat

section Couplings

variable {d : ℕ} [PrimeSevenModEight d] (C : CMLattice d) {p : ℕ} [Fact p.Prime]

-- Keeps definitional checks from unfolding the finite sums.
/-- Couplings. Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, let `θ` be the series over `ℂ_[p]`
of its normalized theta function `C.θ`, let `p > 2` be inert in `ℚ(√-d)`, let the linear forms `μ`
be integral, and let the theta product `Θ = C.thetaProd μ m = ∏ θ(μ_i z) ^ m i` have the normal form
`Θ(ϖ z) = W exp (ϖ ^ (p + 1) / p * ∑ l a b • Γ_a ^ p ^ b)` with `W` integral, `a` odd in the sum,
`Γ_a` the sum of all `z_τ ^ p ^ a * z_(pr a τ)`, `v(ϖ) = ρ_p = varpiValuation d p` and `l a 0` a
unit for odd `a`. For a coupling family (odd `e τ`, each coupling `z_τ ^ p ^ e τ * z_(τ⁺)`,
`τ ∈ Φ₀`, `τ⁺ = pr (e τ) τ`, of strictly lowest degree among those with the partner `τ⁺`) let `ν'`
and `ν''` be the degrees of `∏ z_τ ^ (p ^ e τ * j τ)` and `∏ z_(τ⁺) ^ j τ`, and `ν = ν' + ν''`. Let
`val₆(ν)` be the least valuation of a coefficient of degree `ν` in a product `∏ (H_c Θ)(z_c)` over
six copies, with `H_c` in the ring `C.multiSeriesRing μ` of integral series in the `y(μ_i z)`, where
`y` is the series of `C.translatedY`. Then `val₆(ν) ≤ -|j|` and
`v(ν'! ν''!) + val₆(ν) ≤ γ_p |ν| - |j|`, where `|j| = ∑ j τ` and
`γ_p = gammaPrime d p = 1 / (p - 1) - ρ_p = p / (p² - 1)`. -/
lemma leastValLE_six_of_isCouplingFamily [PadicPlace p] {J Φ : Type}
    [Fintype J] [Fintype Φ] {μ : J → Φ × Unit → ℂ_[p]} {m : J → ℕ} {pr : ℕ → Φ → Φ} {ϖ : ℂ_[p]}
    {l : ℕ → ℕ → PadicComplexInt p} {Φ₀ : Finset Φ} {e : Φ → ℕ} (h_inert : chiK d p = -1) (hp : 2 < p)
    (hμ : ∀ (i : J) (x : Φ × Unit), ‖μ i x‖ ≤ 1) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hl : ∀ a : ℕ, Odd a → IsUnit (l a 0))
    (hΘ : HasNormalForm (partnerExponents d p) pr ϖ l (C.thetaProd μ m))
    (he : IsCouplingFamily pr Φ₀ e) (j : Φ → ℕ) :
    C.LeastValLE μ m 6 (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j) (-∑ τ ∈ Φ₀, (j τ : ℝ)) ∧
    C.LeastValLE μ m 6 (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j)
      (gammaPrime d p * (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j).degree -
        ∑ τ ∈ Φ₀, (j τ : ℝ) -
        ∑ x : Φ × Unit, (padicValNat p (powerDegree p Φ₀ e j x)! : ℝ) -
        ∑ x : Φ × Unit, (padicValNat p (partnerDegree pr Φ₀ e j x)! : ℝ)) := by
  set ν' : Φ × Unit →₀ ℕ := powerDegree p Φ₀ e j
  set ν'' : Φ × Unit →₀ ℕ := partnerDegree pr Φ₀ e j
  set ρ : ℝ := varpiValuation d p
  set sumJ : ℝ := ∑ τ ∈ Φ₀, (j τ : ℝ) with h_sumJ
  have h_val : C.LeastValLE μ m 6 (ν' + ν'') (sumJ / (p - 1) - sumJ - ρ * (ν' + ν'').degree -
      ∑ x : Φ × Unit, (padicValNat p (ν'' x)! : ℝ)) :=
    C.leastValLE_partnerDegree_of_isCouplingFamily h_inert hp hμ hϖ hl hΘ he j
  have h_degree : ((ν' + ν'').degree : ℝ) = ν'.degree + sumJ := by
    simp [ν'', sumJ, degree_partnerDegree]
  refine ⟨h_val.mono ?_, h_val.mono ?_⟩
  · -- `|ν| ≥ (p + 1) |j|` and `ρ_p (p + 1) = 1 / (p - 1)`
    have h_power : p * sumJ ≤ ν'.degree := by
      rw [degree_powerDegree, cast_sum, h_sumJ, mul_sum]
      exact sum_le_sum fun τ hτ ↦
        mod_cast Nat.mul_le_mul_right (j τ) (le_self_pow (he.odd τ hτ).pos.ne' p)
    have h_scale : sumJ / (p - 1) ≤ ρ * (ν' + ν'').degree := by
      rw [h_degree, ← one_div_mul_eq_div, ← varpiValuation_mul_add_one_of_inert h_inert, mul_assoc,
        _root_.add_one_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add_left h_power _) (varpiValuation_nonneg d p)
    linarith [show 0 ≤ ∑ x : Φ × Unit, (padicValNat p (ν'' x)! : ℝ) by positivity]
  · -- `v(ν'!) ≤ |ν'| / (p - 1)` and `|ν| = |ν'| + |j|`
    have h_legendre : ∑ x : Φ × Unit, (padicValNat p (ν' x)! : ℝ) ≤ ν'.degree / (p - 1) := by
      rw [Finsupp.degree_eq_sum, cast_sum, Finset.sum_div]
      exact sum_le_sum fun x _ ↦ (padicValNat_factorial_mem_Icc (Nat.lt_pow_self (by lia))).2
    rw [gammaPrime, sub_mul, one_div_mul_eq_div, h_degree, add_div]
    linarith

end Couplings

section Coefficients

variable {d : ℕ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {J X : Type} [Fintype J] [Fintype X]
variable [PrimeSevenModEight d]

/-- If one of the forms `μ_j` has unit coefficients, then `val₆(ν) ≤ γ_p |ν| - v(ν!)`: some
coefficient of degree `ν` in some product `∏ (H_c Θ)(z_c)` over six copies `z_c` of the variables,
with `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j` and `H_c ∈ C.multiSeriesRing μ`, has valuation at most
`γ_p |ν| - v(ν!)`. The letter `v` is the `p`-adic valuation, `ν! = ∏ (ν x)!`, and
`γ_p = gammaPrime d p` is `0`, `p / (p² - 1)`, `1 / (2 p - 2)` when `p` is split, inert, ramified in
`ℚ(√-d)`. -/
lemma leastValLE_of_unit_coefficients (C : CMLattice d) {μ : J → X → ℂ_[p]} (m : J → ℕ) {i₀ : J}
    (h_unit : ∀ x : X, ‖μ i₀ x‖ = 1) (ν : X →₀ ℕ) :
    C.LeastValLE μ m 6 ν
      (gammaPrime d p * ν.degree - ∑ x : X, (padicValNat p (ν x)! : ℝ)) := by
  have hp : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  let g : PowerSeries ℂ_[p] := taylorVia ιₚ C.translatedY ^ C.maxDerivPower (p := p) ν.degree
  have hg : g ∈ C.integralSeriesRing := pow_mem C.isSeriesGenerator_translatedY.generator_mem _
  have hg_deriv := C.katz_divisibility_bound (p := p) ν.degree
  -- `δ 0 = 1`, and `V` is an inverse of `∏ Θ(δ_c z)` in `C.multiSeriesRing μ`
  obtain ⟨a, ha⟩ := padicInt_neg_one_sum_four_squares (p := p)
  let δ := sixSquareScales a
  have hδ₀ : δ 0 = 1 := sixSquareScales_zero a
  have hV := C.scaledThetaProdInverse_mem μ m (sum_sq_sixSquareScales ha)
  let V := C.scaledThetaProdInverse μ m δ
  have hV_inv : C.scaledThetaProd μ m δ * V = 1 := C.scaledThetaProd_mul_inverse μ m δ
  let G : MvPowerSeries X ℂ_[p] := g.subst (linearSeries (μ i₀))
  -- `H 0` is `G = g(μ_(i₀) z)` divided by the unit `∏ Θ(δ_c z)`, and `H c = 1` for `c ≠ 0`
  let H : Fin 6 → MvPowerSeries X ℂ_[p] := Fin.cons (G * V) 1
  have hH (c : Fin 6) : H c ∈ C.multiSeriesRing μ :=
    c.cases (mul_mem (subst_mem_multiSeriesRing μ hg i₀) hV) fun _ ↦ one_mem _
  have h_prod :
      ∏ c, (H c * C.thetaProd μ m).rescale (fun _ ↦ algebraMap ℚ_[p] ℂ_[p] (δ c)) = G := by
    simp only [map_mul, prod_mul_distrib]
    rw [← scaledThetaProd]
    -- only `H 0` contributes, as `G * V`
    simp [H, Fin.prod_univ_succ, hδ₀, ← Pi.one_def, mul_assoc, mul_comm V, hV_inv]
  refine leastValLE_of_rescale (δ := fun c ↦ algebraMap ℚ_[p] ℂ_[p] (δ c))
    (fun c ↦ by simpa using (δ c).norm_le_one) hH ?_
  rw [h_prod]
  set vFactorial : ℝ := ∑ x : X, (padicValNat p (ν x)! : ℝ) with hv_factorial
  calc (p : ℝ) ^ (-(gammaPrime d p * ν.degree - vFactorial))
      = ((p : ℝ) ^ (-gammaPrime d p)) ^ ν.degree * p ^ vFactorial := by
        rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
        ring_nf
    _ ≤ ‖(ν.degree ! * g.coeff ν.degree : ℂ_[p])‖ * p ^ vFactorial := by grw [hg_deriv]
    _ = ‖coeff ν G‖ := by
        -- the coefficient is a unit times the `|ν|`-th derivative of `g` at `0`, divided by `ν!`
        simp [G, hv_factorial, coeff_subst_linearSeries, h_unit,
          norm_natCast_eq_inv_pow_padicValNat, factorial_ne_zero, prod_pow_eq_pow_sum, ← cast_sum,
          div_eq_mul_inv]

omit [PrimeSevenModEight d] in
/-- If each coordinate `z_x`, up to a unit `s`, is a combination `∑ a x j • μ_j z` with coefficients
in the ring `PadicComplexInt p` of integers of `ℂ_p`, then `val₆(ν) ≤ 0` in every degree `ν`: some
coefficient of degree `ν` in some product `∏ (H_c Θ)(z_c)` over six copies `z_c` of the variables,
with `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j` and `H_c ∈ C.multiSeriesRing μ`, has `p`-adic
valuation at most `0`. -/
lemma leastValLE_zero_of_span [DecidableEq X] (C : CMLattice d) {μ : J → X → ℂ_[p]}
    (m : J → ℕ) {a : X → J → PadicComplexInt p} {s : ℂ_[p]} (hs : ‖s‖ = 1)
    (ha : ∀ x x' : X, ∑ i : J, (a x i : ℂ_[p]) * μ i x' = if x = x' then s else 0) (ν : X →₀ ℕ) :
    C.LeastValLE μ m 6 ν 0 := by
  let y : PowerSeries ℂ_[p] := taylorVia ιₚ C.translatedY
  have hy_const : y.constantCoeff = 0 := C.isSeriesGenerator_translatedY.constantCoeff_eq_zero
  have hy_linear : y.coeff 1 = 1 := C.isSeriesGenerator_translatedY.coeff_one
  -- the series `G x = ∑ a x i • y(μ_i z)` begins with `∑ a x i • μ_i z = s z_x`
  let G (x : X) : MvPowerSeries X ℂ_[p] := ∑ i, (a x i : ℂ_[p]) • y.subst (linearSeries (μ i))
  have hG_mem (x : X) : G x ∈ C.multiSeriesRing μ := sum_mem fun i _ ↦ by
    -- by definition, the ring contains the constants of the valuation ring
    have h_const : MvPowerSeries.C (a x i : ℂ_[p]) ∈ C.multiSeriesRing μ := ⟨.C (a x i), by simp⟩
    rw [smul_eq_C_mul]
    exact mul_mem h_const
      (subst_mem_multiSeriesRing μ C.isSeriesGenerator_translatedY.generator_mem i)
  have hG_low (x : X) : IsLowestTerm (fun _ ↦ 1) (G x) (.single x 1) s := by
    intro β hβ
    obtain h_zero | h_one := le_one_iff_eq_zero_or_eq_one.1
      (by simpa [← Finsupp.degree_eq_weight_one] using hβ : β.degree ≤ 1)
    · obtain rfl : β = 0 := β.degree_eq_zero_iff.1 h_zero
      simp [G, hy_const, coeff_monomial, eq_comm]
    · obtain ⟨x', rfl⟩ : ∃ x', β = .single x' 1 := (Finsupp.sum_eq_one_iff β).1 h_one
      -- by `ha`, the linear term of `G x` is `s z_x`
      simp [G, coeff_subst_linearSeries, hy_linear, coeff_monomial, Finsupp.single_apply, ha,
        Finsupp.single_left_inj, eq_comm, apply_ite factorial]
  have h_low : IsLowestTerm (fun _ ↦ 1) ((∏ x, G x ^ ν x) * C.thetaProd μ m) ν (∏ x, s ^ ν x) := by
    simpa using (IsLowestTerm.prod (s := univ) fun x _ ↦ (hG_low x).pow (ν x)).mul
      (C.isLowestTerm_thetaProd μ m)
  -- one copy has a unit coefficient at `ν`; the other five are taken in degree `0`
  have h_one_copy : C.LeastValLE μ m 1 ν 0 := ⟨fun _ ↦ ∏ x, G x ^ ν x,
    fun _ ↦ prod_mem fun x _ ↦ pow_mem (hG_mem x) _, fun _ ↦ ν, by simp,
    by simp [h_low ν le_rfl, hs]⟩
  simpa using h_one_copy.add (leastValLE_zero (n := 5))

end Coefficients

end ThetaFunction.CMLattice
