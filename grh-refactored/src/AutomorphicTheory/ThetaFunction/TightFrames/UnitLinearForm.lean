module

public import AutomorphicTheory.ThetaFunction.NumberTheory.Field.CyclotomicFrames
public import AutomorphicTheory.ThetaFunction.JetScale.Periods

/-! # A unit linear form for the cyclotomic frame at a p-adic embedding -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


open ComplexConjugate NumberField

namespace ThetaFunction
end ThetaFunction
namespace CyclotomicTower.Parameters
open ThetaFunction

/-- `periodFactor * conj (Φ τ y)` has absolute value 1 at the embedding `ιₚ : ℂ →+* ℂ_[p]` (the
instance `PadicPlace p`) for all `τ` in the CM type. These numbers are the coefficients of the
linear form `z ↦ periodFactor * ∑ τ, conj (Φ τ y) * Φ τ z`. -/
def HasUnitLinearForm (P : Parameters) (s p : ℕ) [Fact p.Prime] [PadicPlace p] (y : P.E s) :
    Prop :=
  ∀ τ : InfinitePlace (P.E s), ‖(ιₚ (P.periodFactor s * conj (Φ τ y)) : ℂ_[p])‖ = 1

/-- Put `f = φ(q₁)` and `β = (1 + √-d) / 2`, and let `j` be the least integer with `2 ^ j ≥ q₁`. The
vector `e = dualVector (f - 1)` is `conj β ^ j / P'(ζ)`. For every prime `p` and embedding
`ιₚ : ℂ →+* ℂ_[p]`, one of the vectors `y = 1` and `y = ζ e` has the property that
`periodFactor * conj (τ(y))` has absolute value 1 at `ιₚ` for all `τ` in the CM type. -/
lemma unitLinearVector_spec (P : Parameters) (s p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let y := P.unitLinearVector s p
    (y = 1 ∨ y = P.ζ s * P.dualVector s ((P.q₁ s).totient - 1)) ∧
      P.HasUnitLinearForm s p y := by
  have h_emb (τ : P.Φ s) (y : P.E s) : weightEmbedding ιₚ τ y = ιₚ (conj (Φ τ y)) :=
    congrArg ιₚ (map_star_complex _ y)
  have h_place (τ : P.Φ s) : P.betaKInE s ∈ (placeOfEmb (weightEmbedding ιₚ τ)).asIdeal ↔
      ‖ιₚ (conj (quadGen P.d))‖ < 1 := by
    rw [mem_placeOfEmb, h_emb, phi_betaKInE]
  rcases le_or_gt 1 ‖ιₚ (conj (quadGen P.d))‖ with hβ | hβ
  · -- Here `conj β` is a unit, so `periodFactor` is a unit, and `y = 1`.
    simp only [unitLinearVector, ite_eq_left hβ]
    refine ⟨.inl trivial, fun τ ↦ ?_⟩
    have h_factor : ‖ιₚ (P.periodFactor s)‖ = 1 := by
      rw [norm_iota_periodFactor τ, adeleExtension_alpha, ite_eq_right (mt (h_place τ).1 hβ.not_gt),
        norm_one, inv_one]
    rw [map_one, map_one, mul_one, h_factor]
  · -- Otherwise the prime of each `weightEmbedding ιₚ τ` contains `β`, and `y = ζ e (f - 1)`.
    simp only [unitLinearVector, ite_eq_right hβ.not_ge]
    refine ⟨.inr trivial, fun τ ↦ ?_⟩
    let φ : P.E s →+* ℂ_[p] := weightEmbedding ιₚ τ
    have hβ_mem : P.betaKInE s ∈ (placeOfEmb φ).asIdeal := (h_place τ).2 hβ
    have h_factor : ‖ιₚ (P.periodFactor s)‖ = ‖φ (P.relDifferentGen s)‖ := by
      rw [norm_iota_periodFactor τ, adeleExtension_alpha, ite_eq_left hβ_mem, norm_inv, inv_inv]
    rw [map_mul, norm_mul, ← h_emb, h_factor, norm_map_zeta_mul_dualVector hβ_mem,
      mul_one_div_cancel (by simp)]

end CyclotomicTower.Parameters
namespace ThetaFunction
end ThetaFunction
