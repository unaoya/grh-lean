module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.RestrictionGauge
public import NumberTheory.NumberFields.Adelic.AdelicMatrixSpaces.MatrixConstructions
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur

/-! # Gauge bounds for diagonal block restrictions -/

open AutomorphicForm MatrixAlgebra NumberFields SchurModule UnitaryGroups

@[expose] public section


open Exchange

noncomputable section

/-! ## Gauge bounds for the restriction of forms -/

section RestrictionGauge

open Matrix Finset Valued WithZero Gf NeZero Fintype

namespace AutomorphicForm

/-- The gauge of a branching restriction is bounded by the gauge at a diagonal base point
when its last entries have the same absolute values as the generator under the weight
embeddings. The branching rule cancels the generator scale of the restricted form. -/
theorem GaugeLe.of_diagonal_block_restriction
    {E n r : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {κ κ' : NumberField.InfinitePlace E → ℕ → ℕ} {e e' : NumberField.InfinitePlace E → ℤ}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {bound : ℝ} {d : Gf E (r ⊕ Unit)}
    {φ : AlgForm (r ⊕ Unit) κ e} {ψ : AlgForm n κ' e'}
    (number : n ≃ r) (br : Matrix (WeylIndex n κ') (WeylIndex (r ⊕ Unit) κ) ℤ)
    (π : E) (exponent : NumberField.InfinitePlace E → ℤ)
    {u : NumberField.InfinitePlace E → ℂ_[p]ˣ}
    (h_diag : ∀ τ, GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) d.val =
      diagGL fun i : r ⊕ Unit ↦ if i.isLeft then 1 else u τ)
    (h_norm : ∀ τ, ‖weightEmbedding ιₚ τ π‖ = ‖(u τ : ℂ_[p])‖)
    (h_branch : ∀ (g : NumberField.InfinitePlace E → GL n ℂ_[p])
      (s : NumberField.InfinitePlace E → ℂ_[p]ˣ)
      (y : NumberField.InfinitePlace E → GL (r ⊕ Unit) ℂ_[p]),
      (∀ τ, (y τ).val = GL.blockScalar (fun _ ↦ number.sumCongr (.refl Unit))
        (fun τ ↦ (g τ).val) (fun τ ↦ (s τ).val) τ) →
      br.map ((↑) : ℤ → ℂ_[p]) * weylRep κ e y =
        (∏ τ, s τ ^ exponent τ) • (weylRep κ' e' g * br.map ((↑) : ℤ → ℂ_[p]))) :
    let incl := (U.block (R := 𝔸f E) (number.sumCongr (Equiv.refl Unit))).comp
      (MonoidHom.inl (U 1) (U (1 : Matrix Unit Unit (𝔸f E))))
    let a : ℂ := ∏ τ, NumberFields.Φ τ (star π) ^ (-exponent τ)
    (∀ g, ψ.val g = a • (br.map (↑) *ᵥ φ.val (incl g))) →
    GaugeLe d bound φ → GaugeLe 1 bound ψ := by
  intro incl a h_eval hφ
  let s (τ : NumberField.InfinitePlace E) : ℂ_[p]ˣ :=
    (d.val.map (adeleExtension (weightEmbedding ιₚ τ))).det⁻¹
  have h_intertwine (g : Gf E n) :
      br.map (↑) * weylRep κ e (fun τ ↦
        GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (incl g * d)⁻¹.val) =
      (∏ τ, s τ ^ exponent τ) • (weylRep κ' e' (fun τ ↦
          GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (g * 1)⁻¹.val) *
        br.map (↑)) := by
    refine h_branch _ _ _ fun τ ↦ ?_
    simp [s, ← map_inv, ← ext_iff, incl, GL.blockScalar, map_inv _ d.val, h_diag]
  have h_prod : ∏ τ, ‖weightEmbedding ιₚ τ π‖ ^ exponent τ =
      ∏ τ, ‖(u τ : ℂ_[p])‖ ^ exponent τ :=
    prod_congr rfl fun τ _ ↦ congrArg (· ^ exponent τ) (h_norm τ)
  have h_scalar : ‖ιₚ a‖ = ‖((∏ τ, s τ ^ exponent τ : ℂ_[p]ˣ) : ℂ_[p])‖ := by
    simpa [a, s, h_diag, starRingEnd_apply (R := E)] using h_prod
  exact GaugeLe.of_branching_restriction incl br a
    (fun _ ↦ ∏ τ, s τ ^ exponent τ) h_eval h_intertwine (fun _ ↦ h_scalar) hφ

end AutomorphicForm

end RestrictionGauge

end
