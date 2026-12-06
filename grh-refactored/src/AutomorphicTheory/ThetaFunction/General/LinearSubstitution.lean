module

public import Foundations.PowerSeries.General.Algebra.IntegralPowerSeries
public import NumberTheory.NumberFields.General.NumberTheory.PadicLimitsValuation

/-! # Linear substitutions and operations on integral power series -/

open FormalSeries MatrixAlgebra NumberFields

@[expose] public section


section Rescale

open MvPowerSeries

namespace ThetaFunction

variable {R X : Type} [CommRing R]

/-- Applying a ring homomorphism `φ` to the coefficients turns a scaling of the variables by `a`
into a scaling by `φ a`. -/
lemma map_rescale {S : Type} [CommRing S] (φ : R →+* S) (a : R) (F : MvPowerSeries X R) :
    map φ (rescale (fun _ : X ↦ a) F) = rescale (fun _ : X ↦ φ a) (map φ F) := by
  ext α
  simp [Finsupp.prod]

end ThetaFunction

end Rescale

section LinearForm

open Finset MvPowerSeries Nat Finsupp

namespace ThetaFunction

variable {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X]

open MvPolynomial

/-- The coefficient of `z ^ D` in `g(∑ c_x z_x)` is `c ^ D g⁽ⁿ⁾(0) / D!` with `n = |D|`, where
`c ^ D = ∏ c_x ^ D_x`, `D! = ∏ D_x!` and `g⁽ⁿ⁾(0)` is `n!` times the `n`-th coefficient of `g`. -/
@[simp] lemma coeff_subst_linearSeries {D : X →₀ ℕ} (c : X → ℂ_[p]) (g : PowerSeries ℂ_[p]) :
    (g.subst (linearSeries c)).coeff D =
      (∏ x : X, c x ^ D x) * (D.degree ! * g.coeff D.degree) / ∏ x : X, ((D x)! : ℂ_[p]) := by
  -- Apply the chain rule to the jet along the monomial `z ^ D`, and evaluate both jets.
  have h_monomial : linSubst (fun _ : Unit ↦ c) (monomial D 1) =
      (∏ x : X, c x ^ D x) • MvPolynomial.X () ^ D.degree := by
    simp only [linSubst, aeval_monomial]
    simp [prod_fintype, smul_pow, prod_smul, prod_pow_eq_pow_sum, degree_eq_sum]
  have h_chain : jet ℂ_[p] (monomial D 1) (g.subst (linearSeries c)) =
      jet ℂ_[p] (linSubst (fun _ : Unit ↦ c) (monomial D 1)) g :=
    jet_subst_linearSeries (fun _ : Unit ↦ c) (monomial D 1) g
  rw [h_monomial, X_pow_eq_monomial, map_smul, LinearMap.smul_apply, jet_monomial,
    jet_monomial] at h_chain
  rw [eq_div_iff (Finset.prod_ne_zero_iff.2 fun x _ ↦ mod_cast factorial_ne_zero (D x)), mul_comm]
  simpa [prod_fintype, PowerSeries.coeff] using h_chain

/-- Scaling all variables of `g(∑ c_x z_x)` by `a` is scaling the variable of `g` by `a`. -/
@[simp] lemma rescale_subst_linearSeries {a : ℂ_[p]} (c : X → ℂ_[p]) (g : PowerSeries ℂ_[p]) :
    rescale (fun _ : X ↦ a) (g.subst (linearSeries c)) = (g.rescale a).subst (linearSeries c) := by
  ext D
  simp [coeff_subst_linearSeries, prod_pow_eq_pow_sum, degree_eq_sum, field,
    -subst_rescale_eq_subst_smul]

/-- For a series `g` without constant term, `exp (n g) = exp(g) ^ n`. -/
lemma expSubst_nsmul {σ : Type} {g : MvPowerSeries σ ℂ_[p]} (hg : constantCoeff g = 0) (n : ℕ) :
    expSubst (n • g) = expSubst g ^ n := by
  simpa using expSubst_sum (t := Finset.range n) (a := fun _ ↦ g) fun _ ↦ hg

/-- For a linear form `L = ∑ ν_x z_x` with integral coefficients, `g(L)` at `ϖ z` is the series
`g(ϖ t)` at `t = L`. -/
lemma rescale_subst_linearSeries_coe {X : Type} [Fintype X] (ϖ : ℂ_[p]) (g : PowerSeries ℂ_[p])
    (ν : X → valRingCp p) :
    (g.subst (linearSeries fun x : X ↦ (ν x : ℂ_[p]))).rescale (fun _ : X ↦ ϖ) =
      (g.rescale ϖ).subst (seriesToCp (linearSeries ν)) := by
  rw [rescale_subst_linearSeries]
  simp [linearSeries]

/-- The inclusion `seriesToCp` of integral series commutes with substituting a series `L` without
constant term into a series `G` in one variable. -/
lemma seriesToCp_subst {X : Type} {L : MvPowerSeries X (valRingCp p)} (hL : constantCoeff L = 0)
    (G : PowerSeries (valRingCp p)) :
    seriesToCp (G.subst L) = PowerSeries.subst (seriesToCp L) (seriesToCp G) :=
  PowerSeries.map_subst (.of_constantCoeff_zero hL) G

end ThetaFunction

end LinearForm
