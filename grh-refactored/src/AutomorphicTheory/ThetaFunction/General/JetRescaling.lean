module

public import Foundations.PowerSeries.General.Algebra.FockPolynomialOperations
public import Foundations.PowerSeries.General.Algebra.PolynomialOperators

/-! # Rescaling of a homogeneous derivative -/

open FormalSeries MatrixAlgebra

@[expose] public section


open MvPolynomial

namespace ThetaFunction

/-- Scaling all variables of a power series `F` by `a` multiplies the derivative `jet R Q F` at
zero along a homogeneous polynomial `Q` of degree `l` by `a ^ l`. -/
lemma jet_rescale {R X : Type} [CommRing R] {Q : MvPolynomial X R} {l : ℕ}
    (hQ : Q.IsHomogeneous l) (a : R) (F : MvPowerSeries X R) :
    jet R Q (MvPowerSeries.rescale (fun (_ : X) ↦ a) F) = a ^ l * jet R Q F := by
  rw [jet_eq_sum, jet_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [MvPowerSeries.coeff_rescale, hQ.degree_eq_sum_deg_support hα,
    ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod]
  ring

end ThetaFunction
