module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur

/-!
# Gauge bounds for restrictions of algebraic automorphic forms

## Relation to the literature

Source: new.
-/

open MatrixAlgebra NumberFields SchurModule UnitaryGroups

@[expose] public section


namespace AutomorphicForm

open Matrix NumberField

/-- Restriction along a homomorphism of finite adelic unitary groups preserves a gauge bound
when the values are obtained with an integral branching matrix. The scalar in the restriction
and the scalar in the branching identity at the inverse points must have the same p-adic norm. -/
lemma GaugeLe.of_branching_restriction
    {E n m : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {c : ℝ} {d : Gf E n} {d' : Gf E m}
    {φ : AlgForm n κ e} {ψ : AlgForm m κ' e'}
    (incl : Gf E m →* Gf E n)
    (br : Matrix (WeylIndex m κ') (WeylIndex n κ) ℤ) (a : ℂ) (s : Gf E m → ℂ_[p]ˣ)
    (h_eval : ∀ g, ψ.val g = a • (br.map (↑) *ᵥ φ.val (incl g)))
    (h_intertwine : ∀ g, br.map (↑) * weylRep κ e (fun τ ↦
        GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (incl g * d)⁻¹.val) =
      s g • (weylRep κ' e' (fun τ ↦
        GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (g * d')⁻¹.val) *
          br.map (↑)))
    (h_scalar : ∀ g, ‖ιₚ a‖ = ‖(s g : ℂ_[p])‖) (hφ : GaugeLe d c φ) : GaugeLe d' c ψ := by
  have h_integral (ξ : WeylIndex n κ → ℂ_[p]) : ‖br.map (↑) *ᵥ ξ‖ ≤ ‖ξ‖ := by
    simpa using MatrixAlgebra.norm_mulVec_le (c := 1) (by simp [IsUltrametricDist.norm_intCast_le_one]) ξ
  intro g
  have h_comp : ιₚ ∘ (br.map (↑) *ᵥ φ.val (incl g)) =
      br.map (↑) *ᵥ (ιₚ ∘ φ.val (incl g)) := funext (by simp [mulVec_eq_sum])
  have h_eq : weylGauge κ' e' (g * d') (ψ.val g) =
      ‖br.map (↑) *ᵥ weylRep κ e (fun τ ↦
        GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (incl g * d)⁻¹.val) *ᵥ
          (ιₚ ∘ φ.val (incl g))‖ := by
    rw [h_eval g, weylGauge_smul, mulVec_mulVec]
    erw [h_intertwine g, smul_mulVec, ← mulVec_mulVec, Units.smul_def, norm_smul]
    rw [h_scalar g, weylGauge, h_comp]
  rw [h_eq]
  exact (h_integral _).trans (hφ (incl g))

end AutomorphicForm

end
