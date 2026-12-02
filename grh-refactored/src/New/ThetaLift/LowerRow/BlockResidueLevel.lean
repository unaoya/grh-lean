module

public import Lib.General.Groups.BesselGroups
public import Lib.Adelic.Unitary.ResidueData
public import Lib.ClassField.HeckeCharacter.TameModulus

/-!
# Block triangular levels and characters
-/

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

/-- The character obtained by applying the given tame characters to the determinants of
the indicated diagonal blocks. -/
def blockDiagonalDetChar {E n I J B L : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [LinearOrder B] [Fintype I] [Fintype J] [Fintype L]
    (w : I ⊕ J → FinPlace E) (block : n → B) (selected : L → B)
    (ψ : ∀ (i : I ⊕ J), L → MulChar (ResField (w i)) ℂ) :
    blockParabolicResidueLevel w block →* ℂ :=
  ∏ i : I ⊕ J, ∏ l : L, (ψ i l).toMonoidHom.comp
    (detMonoidHom.comp ((coeHom _).comp ((blockHom block (selected l)).comp
      ((Pi.evalMonoidHom _ i).restrict fun _ hg ↦ mem_parabolic_of_mem_blockParabolicResidueLevel hg i))))

/-- Evaluate the residual character as the product of its block determinant values. -/
lemma blockDiagonalDetChar_apply {E n I J B L : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [LinearOrder B] [Fintype I] [Fintype J] [Fintype L]
    (w : I ⊕ J → FinPlace E) (block : n → B) (selected : L → B)
    (ψ : ∀ (i : I ⊕ J), L → MulChar (ResField (w i)) ℂ)
    (g : blockParabolicResidueLevel w block) :
    blockDiagonalDetChar w block selected ψ g =
      ∏ i : I ⊕ J, ∏ l : L, ψ i l ((g.val i).val.toSquareBlock block (selected l)).det := by
  simp only [blockDiagonalDetChar, MonoidHom.finsetProd_apply]
  rfl

end New

end
