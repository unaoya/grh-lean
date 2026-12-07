module

public import KeyTheorems.PoincareMap.Abstract.SieveSystem
public import KeyTheorems.PoincareMap.RealPlace.Basic.BesselBasic
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups

/-!
# The local sieve bounds of a cut Bessel function

The local forms descend by integration. Their top form is the Gram pairing
of normalized orbital integrals.

## Relation to the literature

Source: new. The local sieve bounds of a cut Bessel function, shown for this proof.
-/

open Analysis DiscreteSeries MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

namespace PoincareMap

open MeasureTheory Matrix ComplexConjugate Real Fintype Set Norms.L2Operator Floors.FloorGroups
  RealPlace

variable {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I]

/-- Local bounds for given forms J_i(p, q) on tuples of nonzero complex numbers, with n = ϱ + 1 and
k = |κ|: (a) J is a system `PoincareMap.SieveSystem`, in which each J_i (i < n) is the integral of J_(i+1)
over a common entry and the integrals twisted by the character e^(c − c̄) are bounded, with
|J_0| ≤ (1 + b^(−10))/deg, weights `PoincareMap.headWeight` with exponent n⁶ that vanish unless the products
of the first entries have modulus at most b^(60n²), and decay Θ b^(2000n⁹) ℓ_{k−n⁷}(1/|ξ|), where
Θ = `MatrixAlgebra.Shape.scaledVolumeRatio` and ℓ_j(r) = r^j min(1, r)⁶ (`PoincareMap.dampedPower`); (b) if σ fixes
the hyperbolic basis vectors (σ in `floorGroup ϱ`) and the last entries p_ϱ, q_ϱ both equal h(z,
σz), then J_n(p, q) is the inner product of the tensors `PoincareMap.normalizedOrbitalIntegral` of W and σ
at p and at q. -/
def HasLocalBounds (b : ℝ) (W : 𝔰.G₁ → EuclideanSpace ℂ I) (deg : ℝ)
    (J : ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ) : Prop :=
  -- (a) `J` is a system over `ℂ` with the character `wave` and these bounds
  SieveSystem unitOrOne (fun z ↦ z⁻¹.1) 𝔰.ϱ J wave ((1 + b⁻¹ ^ 10) / deg)
    (headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6))
    (fun ξ ↦ 𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7) ‖ξ‖⁻¹) ∧
  -- (b) its top form is an inner product of values of `normalizedOrbitalIntegral σ`, if both last
  -- entries are `h(z, σ z)`
  ∀ σ ∈ floorGroup 𝔰.ϱ, ∀ p q : ℕ → ℂˣ,
    realFrameGram σ 𝔰.top 𝔰.top = p 𝔰.ϱ →
    q 𝔰.ϱ = p 𝔰.ϱ →
    J 𝔰.n p q = inner ℂ (normalizedOrbitalIntegral σ W p) (normalizedOrbitalIntegral σ W q)

end PoincareMap
