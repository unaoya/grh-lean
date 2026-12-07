module

public import AutomorphicTheory.ThetaFunction.CM.Sigma.Basic
public import NumberTheory.NumberFields.General.NumberTheory.ImaginaryQuadraticField
public import AutomorphicTheory.ThetaFunction.Shimura.ComplexTheta.DimensionFormula
public import Foundations.PowerSeries.General.Analysis.MeanValueAndTaylor
public import Foundations.PowerSeries.General.Algebra.IntegralPowerSeries

section Basic

open Analysis FormalSeries MatrixAlgebra NumberFields ThetaFunction Weil

@[expose] public section

noncomputable section

section SigmaFunction

open Complex ComplexConjugate Module Basis PeriodPair Submodule AddSubgroup Set IsAppellHumbert

variable (L : PeriodPair) {m : ℕ} {χ f g : ℂ → ℂ}

namespace ThetaFunction

variable {L}

/-- Let `(H, χ)` be Appell–Humbert data with `H = L.hermitianForm` (see `ThetaFunction.IsAppellHumbert`) and
`f ≠ 0` a theta function for them with `f 0 = 0`. The theorem combines three facts: the zeros of `f`
are the lattice points, they are simple, and `℘ f²` and `f²` span the theta functions for
`(2 H, χ²)`. -/
lemma IsAppellHumbert.thetaSpace_two_eq_span [IsAppellHumbert L.hermitianForm χ]
    (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_ne : f ≠ 0) (hf_zero : f 0 = 0) :
    (∀ z : ℂ, f z = 0 ↔ z ∈ L.lattice) ∧
    (∀ z ∈ L.lattice, deriv f z ≠ 0) ∧
    (2 • L.hermitianForm).thetaSpace (χ ^ 2) = span ℂ {L.weierstrassPMulSq f, f ^ 2} :=
  ⟨fun _ ↦ theta_eq_zero_iff_mem_lattice hf hf_ne hf_zero,
    fun _ ↦ deriv_theta_ne_zero hf hf_ne hf_zero, thetaSpace_two_eq_span_pair hf hf_ne hf_zero⟩

end ThetaFunction

end SigmaFunction

end
end

end Basic
