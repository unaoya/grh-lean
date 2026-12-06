module

public import Foundations.LinearAlgebra.General.Groups.BesselGroups
public import Representations.UnitaryGroups.Adelic.Unitary.ResidueData
public import Mathlib.NumberTheory.MulChar.Basic
public import NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings

/-!
# Block triangular levels and characters

## Relation to the literature

Source: undetermined.
-/

open MatrixAlgebra NumberFields

@[expose] public section


noncomputable section

namespace AutomorphicForm

open Matrix Units

/-- The group of residual matrices that are trivial at the selected places and block upper
triangular at the twist places. The previous name `AdmissibleData.lastResidueLevel` referred to the
reductions that cut out the terminal level of the lower theta chain. -/
def blockParabolicResidueLevel {E n I J B : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [LinearOrder B]
    (w : I ⊕ J → FinPlace E) (block : n → B) :
    Subgroup (∀ i, GL n (ResField (w i))) :=
  Subgroup.pi Set.univ fun
    | Sum.inl _ => ⊥
    | Sum.inr _ => parabolic block

/-- Membership in the residual level is triviality at the chosen places together with
membership in the parabolic at the twist places. -/
lemma mem_blockParabolicResidueLevel {E n I J B : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [LinearOrder B]
    {w : I ⊕ J → FinPlace E} {block : n → B} {g : ∀ i, GL n (ResField (w i))} :
    g ∈ blockParabolicResidueLevel w block ↔
      (∀ i : I, g (Sum.inl i) = 1) ∧ ∀ j : J, g (Sum.inr j) ∈ parabolic block := by
  simp only [blockParabolicResidueLevel, Subgroup.mem_pi, Set.mem_univ,
    forall_const, Sum.forall, Subgroup.mem_bot]

/-- With no twist places, the residual level is trivial at every place. -/
lemma blockParabolicResidueLevel_eq_bot_of_isEmpty {E n I J B : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [LinearOrder B] [IsEmpty J]
    (w : I ⊕ J → FinPlace E) (block : n → B) :
    blockParabolicResidueLevel w block = ⊥ := by
  ext g
  rw [mem_blockParabolicResidueLevel, Subgroup.mem_bot]
  refine ⟨fun h ↦ funext fun i ↦ ?_, ?_⟩
  · cases i with
    | inl i => exact h.1 i
    | inr j => exact isEmptyElim j
  · rintro rfl
    exact ⟨fun _ ↦ rfl, fun _ ↦ one_mem _⟩

/-- Every component of the residual level lies in the parabolic for the indicated blocks. -/
lemma mem_parabolic_of_mem_blockParabolicResidueLevel {E n I J B : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [LinearOrder B]
    {w : I ⊕ J → FinPlace E} {block : n → B} {g : ∀ i, GL n (ResField (w i))}
    (hg : g ∈ blockParabolicResidueLevel w block) (i : I ⊕ J) :
    g i ∈ parabolic block := by
  obtain ⟨h_chosen, h_twist⟩ := mem_blockParabolicResidueLevel.1 hg
  cases i with
  | inl i =>
    rw [h_chosen i]
    exact one_mem _
  | inr i => exact h_twist i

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


/-- The product of the block parabolic subgroups at all the indicated residue places. -/
abbrev parabolicResidueGroup {E n I B : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [LinearOrder B]
    (w : I → FinPlace E) (block : n → B) : Subgroup (∀ i, GL n (ResField (w i))) :=
  Subgroup.pi Set.univ fun _ ↦ parabolic block

/-- The character given by the selected diagonal determinants on the product of parabolics. -/
def blockParabolicDetChar {E n I B L : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [LinearOrder B] [Fintype I] [Fintype L]
    (w : I → FinPlace E) (block : n → B) (selected : L → B)
    (ψ : ∀ i : I, L → MulChar (ResField (w i)) ℂ) : parabolicResidueGroup w block →* ℂ :=
  blockDiagonalDetChar w block selected ψ
    (fun _ hg i ↦ (Subgroup.mem_pi Set.univ).1 hg i (Set.mem_univ i))

section ResidualDeterminantCharacter

variable {E n I J B L : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] [LinearOrder B] [Fintype I] [Fintype J] [Fintype L]

/-- Restrict the product of the diagonal determinant characters to the residual level, where the
chosen components are trivial and the twist components are block upper triangular.
The previous name `AdmissibleData.lastLevelChar` referred to the character at the terminal level
of the lower theta chain. -/
def blockParabolicResidueDetChar (w : I ⊕ J → FinPlace E)
    (block : n → B) (selected : L → B)
    (χ : ∀ i : I ⊕ J, L → MulChar (ResField (w i)) ℂ) :
    blockParabolicResidueLevel w block →* ℂ :=
  (blockParabolicDetChar w block selected χ).comp
    (Subgroup.inclusion fun _ hg ↦ (Subgroup.mem_pi Set.univ).2
      fun i _ ↦ mem_parabolic_of_mem_blockParabolicResidueLevel hg i)

/-- Evaluate the residual character by taking the selected diagonal determinants at each place. -/
lemma blockParabolicResidueDetChar_apply (w : I ⊕ J → FinPlace E)
    (block : n → B) (selected : L → B)
    (χ : ∀ i : I ⊕ J, L → MulChar (ResField (w i)) ℂ)
    (g : blockParabolicResidueLevel w block) :
    blockParabolicResidueDetChar w block selected χ g =
      ∏ i, ∏ l, χ i l ((g.val i).val.toSquareBlock block (selected l)).det := by
  rw [blockParabolicResidueDetChar, MonoidHom.comp_apply,
    blockParabolicDetChar, blockDiagonalDetChar_apply]
  rfl

end ResidualDeterminantCharacter

end AutomorphicForm

end
