module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms
public import AutomorphicTheory.ThetaLift.DescentPair.LevelResidues
public import Foundations.LinearAlgebra.WeightedTriangleChains

/-! # The terminal Gram form of a weighted theta-lift chain -/

@[expose] public section


open Exchange


namespace AutomorphicForm.LevelPlaces

open _root_.DiscreteSeries MatrixAlgebra NumberFields SchurModule UnitaryGroups

/-- When a terminal algebraic form is obtained from a chain whose steps are scaled
by principal-level indices, its pairing is that of the chain weighted by the
residue general linear group orders, multiplied by the terminal level index
and the Weyl dimension. -/
theorem LevelForm.inner_eq_mul_inner_of_weightedChain
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (V : Space E n s) [V.IsStd]
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
    {l : NumberField.InfinitePlace E → n → ℤ} (h_param : IsHCParam κ e l)
    {S : LevelPlaces E}
    {H : Subgroup ((i : S.ChosenIndex ⊕ S.TwistIndex) → GL n (ResField (S.placeAt i)))}
    {χ : H →* ℂ}
    {F : ℕ → Type} [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℂ (F j)]
    (R : ℕ → Type) [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
    (a : ∀ j, F j →ₗ[ℂ] F (j + 1)) (steps : ℕ)
    (toForm : F steps →ₗ[ℂ] V.Form (FormKernel.ofWeight V κ e h_param))
    {x y : F 0} {φ ψ : S.LevelForm H χ κ e}
    (hx : V.toAlgForm h_param (toForm (compUpTo
      (fun j ↦ (stdLevelIndex (levelOf (n := R j) S.placeAt ⊥) : ℂ) • a j) steps x)) = φ.val)
    (hy : V.toAlgForm h_param (toForm (compUpTo
      (fun j ↦ (stdLevelIndex (levelOf (n := R j) S.placeAt ⊥) : ℂ) • a j) steps y)) = ψ.val) :
    let chain := MatrixAlgebra.Exchange.weightedChain (F := fun _ ↦ F)
      (fun (_ : Unit) j ↦ Fintype.card (GL (R j) (S.levelModulus 1).ResidueRing))
      (fun _ _ ↦ a) () 0 steps
    inner ℂ φ ψ = stdLevelIndex (levelOf S.placeAt H) * Fintype.card (WeylIndex n κ) *
      inner ℂ (toForm (chain x)) (toForm (chain y)) := by
  simp only [MatrixAlgebra.Exchange.weightedChain, card_GL_levelModulus]
  rw [LevelForm.inner_eq_petersson V h_param φ ψ, ← hx, ← hy,
    Space.ofAlgForm_toAlgForm h_param, Space.ofAlgForm_toAlgForm h_param, Space.inner_eq_petersson]

end AutomorphicForm.LevelPlaces
