module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.DiagonalPoints
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ResidueTranslations
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues

/-! # Norms of determinant characters at split-level diagonal points -/

open ClassField MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section


open Exchange

namespace AutomorphicForm.IsSplitLevel

open Finset Matrix NumberField

open scoped Classical in
/-- The norm of the determinant character on a split-level diagonal point is
bounded by the product of the indicated powers of the level prime. -/
theorem norm_detCharAt_diagN_le_of_hasWeight
    {E I : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    {N : ℕ} [Fact N.Prime] [PadicPlace N] {places : Finset (FinPlace E)} [IsSplitLevel places N]
    {μ : AutChar E} {weight : NumberField.InfinitePlace E → ℕ}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hμ : μ.HasWeight (fun τ ↦ -weight τ) ψ) (k : ℕ) (S : Finset (FinPlace E))
    (h_places : ∀ τ : NumberField.InfinitePlace E, placeOfEmb (weightEmbedding ιₚ τ) ∈ places) :
    ‖ιₚ (detCharAt μ.baseChange k (diagN (P := places) I S))‖ ≤
      ∏ τ : NumberField.InfinitePlace E, (N : ℝ) ^ (if placeOfEmb (weightEmbedding ιₚ τ) ∈ S then weight τ else 0) := by
  have h_place (τ : NumberField.InfinitePlace E) :
      ‖adeleExtension (ιₚ.comp (Φ τ)) (G.det (s := 1) (1, levelDiagonalPoint places I S)).1.2‖ ^
        (weight τ : ℤ) =
        (N : ℝ) ^ (if placeOfEmb (weightEmbedding ιₚ τ) ∈ S then weight τ else 0) := by
    have h_det : adeleExtension (ιₚ.comp (Φ τ)) (G.det (s := 1) (1, levelDiagonalPoint places I S)).1.2 =
        ((diagGL fun l : I ⊕ Unit ↦ if l.isLeft then 1
          else if placeOfEmb (weightEmbedding ιₚ τ) ∈ S then .mk0 ↑N NeZero.out else 1)⁻¹).1.det := by
      erw [G.det_snd, ← star_star (det _), adeleExtension_star, ← det_conjTranspose,
        ← U.inv_val_eq_conjTranspose, RingHom.map_det]
      exact congrArg (fun g : GL (I ⊕ Unit) ℂ_[N] ↦ g⁻¹.1.det)
        (map_adeleExtension_levelDiagonalPoint places I S _ (h_places τ))
    rw [h_det]
    split <;> simp [norm_p_eq_inv]
  grw [norm_detCharAt_diagN_anti (n' := I) bot_le, ← atPlaces_embedGL (diagN ..)]
  suffices ‖ιₚ (μ.baseChange.1 (detOn places (levelDiagonalPoint places I S).1))‖ ≤
      ∏ τ : NumberField.InfinitePlace E, (N : ℝ) ^ (if placeOfEmb (weightEmbedding ιₚ τ) ∈ S then weight τ else 0) by
    simpa [detCharAt, -atPlaces_embedGL] using this
  erw [hμ.norm_padic_eq_prod ιₚ _ (unitary _).one_mem.2,
    ← G.detFin_of_mem_supportedOn (s := 1) isConjDisjoint (embedGL_mem_supportedOn _)]
  exact (prod_congr rfl fun τ _ ↦ by simpa using h_place τ).le

end AutomorphicForm.IsSplitLevel
