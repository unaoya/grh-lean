module

public import Foundations.LinearAlgebra.General.Groups.BesselGroups
public import Representations.UnitaryGroups.Adelic.Unitary.ResidueData
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus

/-!
# Block triangular levels and characters
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New

open Matrix Units

/-- The group of residual matrices that are trivial at the selected places and block upper
triangular at the twist places. -/
def blockParabolicResidueLevel {E n I J B : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [LinearOrder B]
    (w : I ⊕ J → FinPlace E) (block : n → B) :
    Subgroup (∀ i, GL n (ResField (w i))) :=
  Subgroup.pi Set.univ fun
    | Sum.inl _ => ⊥
    | Sum.inr _ => parabolic block

/-- Every component of the residual level lies in the parabolic for the indicated blocks. -/
lemma mem_parabolic_of_mem_blockParabolicResidueLevel {E n I J B : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [LinearOrder B]
    {w : I ⊕ J → FinPlace E} {block : n → B} {g : ∀ i, GL n (ResField (w i))}
    (hg : g ∈ blockParabolicResidueLevel w block) (i : I ⊕ J) :
    g i ∈ parabolic block := by
  simp only [blockParabolicResidueLevel, Subgroup.mem_pi, Set.mem_univ, forall_const] at hg
  have h := hg i
  cases i with
  | inl i =>
    rw [Subgroup.mem_bot.mp h]
    exact one_mem _
  | inr i => exact h

/-- The product of tame characters on the indicated diagonal determinants of upper triangular
block matrices. -/
def blockDiagonalDetChar {E n I B L : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [LinearOrder B] [Fintype I] [Fintype L]
    (w : I → FinPlace E) (block : n → B) (selected : L → B)
    (ψ : ∀ i : I, L → MulChar (ResField (w i)) ℂ)
    {S : Subgroup (∀ i : I, GL n (ResField (w i)))}
    (hS : ∀ g ∈ S, ∀ i, g i ∈ parabolic block) : S →* ℂ :=
  ∏ i : I, ∏ l : L, (ψ i l).toMonoidHom.comp
    (detMonoidHom.comp ((coeHom _).comp ((blockHom block (selected l)).comp
      ((Pi.evalMonoidHom _ i).restrict fun _ hg ↦ hS _ hg i))))

/-- Evaluate the residual character as the product of its block determinant values. -/
lemma blockDiagonalDetChar_apply {E n I B L : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [LinearOrder B] [Fintype I] [Fintype L]
    (w : I → FinPlace E) (block : n → B) (selected : L → B)
    (ψ : ∀ i : I, L → MulChar (ResField (w i)) ℂ)
    {S : Subgroup (∀ i : I, GL n (ResField (w i)))}
    (hS : ∀ g ∈ S, ∀ i, g i ∈ parabolic block) (g : S) :
    blockDiagonalDetChar w block selected ψ hS g =
      ∏ i : I, ∏ l : L, ψ i l ((g.val i).val.toSquareBlock block (selected l)).det := by
  simp only [blockDiagonalDetChar, MonoidHom.finsetProd_apply]
  rfl

end New

end
