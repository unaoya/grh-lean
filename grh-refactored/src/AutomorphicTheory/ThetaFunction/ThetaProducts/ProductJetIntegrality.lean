module

public import AutomorphicTheory.ThetaFunction.ThetaProducts.JetRing

/-! # Integrality of derivatives of theta products -/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


section ProductJetIntegrality

open MvPowerSeries

namespace ThetaFunction

/-- Over a normed field `K` with an ultrametric, let `S` be a ring of power series that is preserved by partial derivatives and whose elements
have integral constant terms, and let `φ : R →+* K` have integral values. Then the jet
`(φ(Q)(∂) F)(0)` is integral for `F` in `S` and every polynomial `Q` over `R`. -/
lemma norm_jet_le_one_of_pderiv_mem {X K : Type} [NormedField K] [IsUltrametricDist K]
    {S : Subring (MvPowerSeries X K)} (h_const : ∀ F ∈ S, ‖constantCoeff F‖ ≤ 1)
    (h_deriv : ∀ F ∈ S, ∀ x : X, pderiv x F ∈ S)
    {R : Type} [CommRing R] {φ : R →+* K} (hφ : ∀ a : R, ‖φ a‖ ≤ 1) (Q : MvPolynomial X R)
    {F : MvPowerSeries X K} (hF : F ∈ S) : ‖jet K (Q.map φ) F‖ ≤ 1 := by
  induction Q using MvPolynomial.induction_on generalizing F with
  | C a =>
    simpa [← MvPolynomial.monomial_zero', jet_monomial] using
      (mul_le_of_le_one_left (norm_nonneg _) (hφ a)).trans (h_const F hF)
  | add Q Q' hQ hQ' =>
    rw [map_add, map_add, LinearMap.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hQ hF) (hQ' hF))
  | mul_X Q x hQ =>
    rw [map_mul, MvPolynomial.map_X, jet_mul_X]
    exact hQ (h_deriv F hF x)

namespace CMLattice

variable {p : ℕ} [Fact p.Prime] {I X : Type} [Fintype I] [Fintype X]
  {d : ℕ} (C : CMLattice d) [PadicPlace p] [PrimeSevenModEight d]

/-- Let `C` be a CM lattice for a prime `d ≡ 7` modulo `8`, with `2`-torsion point `t`. Let `θ` and
`y` be the Taylor series at `0`, read in `ℂ_[p]` through `ιₚ`, of `C.θ` and of `C.translatedY`. Let
the linear forms `μ_i = d ν_i` be `d` times forms `ν_i` with integral coefficients, and let `H` be
an integral series in the `y(μ_i z)`. If `φ : R →+* ℂ_[p]` has integral values, then the jet
`(φ(Q)(∂) F)(0)` of `F = (∏ θ(μ_i z) ^ m i) ^ N * H` is integral for every polynomial `Q` over
`R`. -/
lemma norm_jet_thetaProd_pow_mul_le_one {ν : I → X → ℂ_[p]}
    (hν : ∀ (i : I) (x : X), ‖ν i x‖ ≤ 1) (m : I → ℕ) (N : ℕ)
    {H : MvPowerSeries X ℂ_[p]} (hH : H ∈ C.multiSeriesRing ((d : ℂ_[p]) • ν))
    {R : Type} [CommRing R] {φ : R →+* ℂ_[p]} (hφ : ∀ a : R, ‖φ a‖ ≤ 1) (Q : MvPolynomial X R) :
    ‖jet ℂ_[p] (Q.map φ) (C.thetaProd ((d : ℂ_[p]) • ν) m ^ N * H)‖ ≤ 1 :=
  norm_jet_le_one_of_pderiv_mem (fun _ ↦ C.norm_constantCoeff_le_of_mem_jetRing)
    (fun _ ↦ C.pderiv_mem_jetRing hν) hφ Q
    (mul_mem (pow_mem (C.thetaProd_mem_jetRing m) N) (C.mem_jetRing_of_mem_multiSeriesRing hH))

end CMLattice

end ThetaFunction

end ProductJetIntegrality
